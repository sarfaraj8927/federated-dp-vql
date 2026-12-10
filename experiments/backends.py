"""Backend abstraction: one variational circuit, three simulators.

The experiments in `run_experiments.py` are written against a single interface,

    backend.expval(theta, feature) -> float in [-1, 1]        # <Z_0>
    backend.expval_shots(theta, feature, shots, rng) -> float # sampled estimate

so that the *same* federated / differentially private learning loop can be run on

  * ``ReferenceBackend`` -- the dependency-free exact state-vector simulator in ``vqc.py``
    (always available; this is what produced the numbers in ``EXPERIMENTS.md``);
  * ``PennyLaneBackend`` -- ``default.qubit`` (or ``lightning.qubit``), with analytic
    parameter-shift gradients;
  * ``QiskitBackend``    -- ``qiskit.quantum_info.Statevector`` / ``StatevectorEstimator``.

The point of having all three is *cross-validation*: ``compare_backends.py`` checks that they
agree to machine precision on random inputs before any of them is trusted to produce a curve.
See ``SIMULATION_PLAN.md`` for which one to use when.

Conventions (shared by all three, and matching `RequestProject/QML/Circuit.lean`):

  * ``qubits``      -- number of wires ``q``;
  * ``gates``       -- list of ``(kind, wire)`` with ``kind`` in ``{"rx","ry","rz"}``, one
                       trainable angle each; a ring of CNOTs ``(i -> i+1 mod q)`` is inserted
                       after every ``q`` rotations;
  * data encoding   -- ``RY(x[i mod len(x)])`` on wire ``i``, before the trainable part;
  * rotation sign   -- ``RY(t) = exp(-i t Y / 2)``, i.e. the PennyLane / Qiskit convention;
  * wire ordering   -- wire 0 is the *most significant* index of the state vector, as in
                       PennyLane.  The Qiskit backend reverses the wires internally
                       (Qiskit is little-endian) so that its output matches the other two;
  * observable      -- ``Z`` on wire 0.

Only ``ReferenceBackend`` has been executed in the environment where this file was written;
the other two are provided so the study can be reproduced on the standard stacks, and
``compare_backends.py`` is the script that certifies them when those packages are installed.
"""

import math

import vqc


# ---------------------------------------------------------------------------
# reference: the dependency-free state-vector simulator
# ---------------------------------------------------------------------------


class ReferenceBackend:
    """Exact state-vector simulation, pure Python, no dependencies.

    When NumPy is installed the state-vector arithmetic runs on it and
    ``grad_batch`` uses reverse-mode (adjoint) differentiation: one forward and
    one backward sweep give all ``T`` gradient coordinates at once, instead of
    the ``2T`` forward sweeps of parameter shift.  Without NumPy everything
    falls back to the pure-Python implementation in ``vqc.py``.
    """

    name = "reference"

    def __init__(self, qubits, gates, entangle=True):
        self.circ = vqc.Circuit(qubits, gates, entangle=entangle)

    @property
    def n_params(self):
        return self.circ.n_params

    def expval(self, theta, feature):
        theta, feature = list(theta), list(feature)
        if vqc.HAVE_NUMPY:
            return vqc.np_model_output(self.circ, theta, feature)
        return vqc.model_output(self.circ, theta, feature)

    def expval_shots(self, theta, feature, shots, rng):
        return vqc.sample_output(self.circ, list(theta), list(feature), shots, rng)

    def grad(self, theta, feature):
        """Exact gradient of <Z_0> by parameter shift (always available)."""
        theta = list(theta)
        grad = []
        for k in range(len(theta)):
            tp, tm = list(theta), list(theta)
            tp[k] += math.pi / 2
            tm[k] -= math.pi / 2
            grad.append(0.5 * (self.expval(tp, feature) - self.expval(tm, feature)))
        return grad

    def grad_batch(self, theta, features):
        """Per-record gradients of <Z_0>, all parameters at once.

        Batched adjoint sweep when NumPy is available, parameter shift otherwise.
        Checked against the exact parameter-shift rule by
        `vqc.check_adjoint_batch_vs_param_shift`.
        """
        theta = list(theta)
        if vqc.HAVE_NUMPY:
            return vqc.adjoint_gradients_batch(self.circ, theta, [list(x) for x in features])
        return [self.grad(theta, x) for x in features]


# ---------------------------------------------------------------------------
# PennyLane
# ---------------------------------------------------------------------------


class PennyLaneBackend:
    """The same circuit on a PennyLane device.

    ``device`` may be ``"default.qubit"`` (pure Python/NumPy) or ``"lightning.qubit"``
    (the C++ simulator; same interface, faster above ~12 qubits).
    """

    name = "pennylane"

    def __init__(self, qubits, gates, entangle=True, device="default.qubit", shots=None):
        import pennylane as qml  # noqa: F401  (imported lazily so the module stays optional)

        self.qml = qml
        self.qubits = qubits
        self.gates = gates
        self.entangle = entangle
        self.dev = qml.device(device, wires=qubits, shots=shots)

        rot = {"rx": qml.RX, "ry": qml.RY, "rz": qml.RZ}

        def circuit(theta, feature):
            for i in range(qubits):
                qml.RY(feature[i % len(feature)], wires=i)
            for k, (kind, wire) in enumerate(gates):
                rot[kind](theta[k], wires=wire)
                if entangle and (k + 1) % qubits == 0:
                    for i in range(qubits):
                        qml.CNOT(wires=[i, (i + 1) % qubits])
            return qml.expval(qml.PauliZ(0))

        self.qnode = qml.QNode(circuit, self.dev, diff_method="parameter-shift")

    @property
    def n_params(self):
        return len(self.gates)

    def expval(self, theta, feature):
        return float(self.qnode(list(theta), list(feature)))

    def expval_shots(self, theta, feature, shots, rng):
        """Finite-shot estimate.

        Binomial resampling of the analytic value is used rather than a shot-based device, so
        that the shot randomness is driven by the experiment's own ``rng`` and runs are exactly
        reproducible; ``qml.device(..., shots=N)`` gives the same distribution.
        """
        mu = self.expval(theta, feature)
        p = (1.0 + mu) / 2.0
        ones = sum(1 for _ in range(shots) if rng.random() < p)
        return 2.0 * ones / shots - 1.0

    def grad(self, theta, feature):
        """Exact parameter-shift gradient (PennyLane computes it, we do not approximate)."""
        qml = self.qml
        return [float(g) for g in qml.grad(self.qnode, argnum=0)(list(theta), list(feature))]


# ---------------------------------------------------------------------------
# Qiskit
# ---------------------------------------------------------------------------


class QiskitBackend:
    """The same circuit in Qiskit (>= 1.0), evaluated with ``Statevector``.

    Qiskit is little-endian: its qubit 0 is the least significant index of the state vector,
    the opposite of the convention used here and by PennyLane.  Wire ``i`` of the abstract
    circuit is therefore placed on Qiskit qubit ``q - 1 - i``, and the observable is the Pauli
    string ``"Z" + "I" * (q - 1)`` (leftmost label = highest Qiskit index = wire 0).
    """

    name = "qiskit"

    def __init__(self, qubits, gates, entangle=True):
        from qiskit import QuantumCircuit  # noqa: F401
        from qiskit.quantum_info import SparsePauliOp

        self.QuantumCircuit = QuantumCircuit
        self.qubits = qubits
        self.gates = gates
        self.entangle = entangle
        self.observable = SparsePauliOp("Z" + "I" * (qubits - 1))

    @property
    def n_params(self):
        return len(self.gates)

    def _wire(self, i):
        return self.qubits - 1 - i

    def _build(self, theta, feature):
        qc = self.QuantumCircuit(self.qubits)
        for i in range(self.qubits):
            qc.ry(feature[i % len(feature)], self._wire(i))
        for k, (kind, wire) in enumerate(self.gates):
            getattr(qc, kind)(theta[k], self._wire(wire))
            if self.entangle and (k + 1) % self.qubits == 0:
                for i in range(self.qubits):
                    qc.cx(self._wire(i), self._wire((i + 1) % self.qubits))
        return qc

    def expval(self, theta, feature):
        from qiskit.quantum_info import Statevector

        state = Statevector.from_instruction(self._build(list(theta), list(feature)))
        return float(state.expectation_value(self.observable).real)

    def expval_shots(self, theta, feature, shots, rng):
        mu = self.expval(theta, feature)
        p = (1.0 + mu) / 2.0
        ones = sum(1 for _ in range(shots) if rng.random() < p)
        return 2.0 * ones / shots - 1.0


# ---------------------------------------------------------------------------
# construction helper
# ---------------------------------------------------------------------------


AVAILABLE = {
    "reference": ReferenceBackend,
    "pennylane": PennyLaneBackend,
    "qiskit": QiskitBackend,
}


def make_backend(name, qubits, gates, entangle=True):
    if name not in AVAILABLE:
        raise ValueError("unknown backend %r; choose from %s" % (name, sorted(AVAILABLE)))
    return AVAILABLE[name](qubits, gates, entangle=entangle)


def parameter_shift_gradient(backend, theta, feature):
    """Exact gradient of ``<Z_0>`` by the parameter-shift rule, valid on any backend.

    ``d/dθ_k <Z_0> = (f(θ_k + π/2) − f(θ_k − π/2)) / 2`` for the single-Pauli generators used
    here; this is `QML.paramShift_eq` in `RequestProject/QML/ParamShift.lean`.
    """
    theta = list(theta)
    grad = []
    for k in range(len(theta)):
        plus = list(theta)
        plus[k] += math.pi / 2
        minus = list(theta)
        minus[k] -= math.pi / 2
        grad.append(0.5 * (backend.expval(plus, feature) - backend.expval(minus, feature)))
    return grad
