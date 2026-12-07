"""GPU backends for the same variational circuit: CUDA-Q, PennyLane-Lightning-GPU, Aer-GPU.

These implement the interface of ``backends.py`` --

    expval(theta, feature) -> float
    expval_shots(theta, feature, shots, rng) -> float

-- plus two methods that only a GPU stack makes worthwhile and that the private learners in this
repository actually need:

    expval_batch(thetas, features) -> list[float]      one launch, many circuits
    grad_batch(theta, features)    -> list[list[float]]  per-record parameter-shift gradients

``grad_batch`` is the operation that dominates DP-SGD: a differentially private step needs the
gradient *of each record separately* (so that it can be clipped before averaging), which is
`2 * T * n` circuit evaluations per round.  Batching them into one device call is the whole
reason to move to a GPU; see ``NVIDIA_STACK.md`` for the cost model and for which target to pick.

**None of the classes in this file has been executed in the environment where it was written**
(there is no GPU and no CUDA-Q/PennyLane/Qiskit installation here).  They are written against the
documented APIs, and ``compare_backends.py`` is the script that certifies any of them against the
dependency-free reference simulator before it is trusted to produce a number: agreement to ~1e-9
on random inputs, plus the parameter-shift-versus-finite-difference and unbiasedness checks.

Conventions are those of ``backends.py``: wire 0 carries the observable `Z`, features are angle
encoded with `RY(x[i mod len(x)])`, a ring of CNOTs follows every `q` rotations, and rotations
are `exp(-i t P / 2)`.
"""

import math


# ---------------------------------------------------------------------------
# CUDA-Q
# ---------------------------------------------------------------------------


class CudaQBackend:
    """The circuit on a CUDA-Q simulation target.

    ``target`` selects the simulator:

      ``"qpp-cpu"``                CPU state vector (useful for a like-for-like check);
      ``"nvidia"``                 single-GPU state vector (cuStateVec), fp32 or fp64;
      ``("nvidia", "mgpu")``       state vector distributed over several GPUs -- the option to
                                   use past ~32 qubits, where one device's memory runs out;
      ``("nvidia", "mqpu")``       one simulated QPU per GPU, with asynchronous submission: the
                                   right target for *many independent small circuits*, which is
                                   what per-record gradients and per-party training are;
      ``"tensornet"``/``"tensornet-mps"``  cuTensorNet contraction, for shallow or low-entangle-
                                   ment circuits at high qubit count.  Note the MPS variant is
                                   *approximate*: its samples are not exactly `|psi|^2`, so it
                                   must not be used for the shot-noise privacy experiment.

    The kernel is built with the CUDA-Q builder API so that the gate list can be a Python
    variable rather than baked into a decorated kernel.
    """

    name = "cudaq"

    def __init__(self, qubits, gates, entangle=True, target="nvidia", precision="fp64"):
        import cudaq

        self.cudaq = cudaq
        if isinstance(target, tuple):
            cudaq.set_target(target[0], option=target[1])
        else:
            cudaq.set_target(target)
        if precision == "fp64":
            try:                                   # newer releases expose this switch
                cudaq.set_target(target if isinstance(target, str) else target[0],
                                 option="fp64")
            except Exception:                      # noqa: BLE001 - optional, target-dependent
                pass
        self.qubits = qubits
        self.gates = gates
        self.entangle = entangle
        self.observable = cudaq.spin.z(0)

        kernel, thetas, feats = cudaq.make_kernel(list, list)
        qreg = kernel.qalloc(qubits)
        for i in range(qubits):
            kernel.ry(feats[i], qreg[i])
        for k, (kind, wire) in enumerate(gates):
            getattr(kernel, kind)(thetas[k], qreg[wire])
            if entangle and (k + 1) % qubits == 0:
                for i in range(qubits):
                    kernel.cx(qreg[i], qreg[(i + 1) % qubits])
        self.kernel = kernel

    @property
    def n_params(self):
        return len(self.gates)

    def _feature(self, feature):
        return [feature[i % len(feature)] for i in range(self.qubits)]

    def expval(self, theta, feature):
        res = self.cudaq.observe(self.kernel, self.observable, list(theta),
                                 self._feature(feature))
        return float(res.expectation())

    def expval_batch(self, thetas, features):
        """One broadcast call over a batch of (parameter, feature) pairs."""
        res = self.cudaq.observe(self.kernel, self.observable,
                                 [list(t) for t in thetas],
                                 [self._feature(f) for f in features])
        return [float(r.expectation()) for r in res]

    def expval_shots(self, theta, feature, shots, rng=None):
        """A genuine finite-shot estimate produced by the simulator's sampler.

        Unlike the reference backend, this does *not* resample the analytic value: the device
        draws `shots` outcomes from `|psi|^2`.  That is the distribution the shot-noise privacy
        theorem is stated for, so this is the call the privacy experiment must use on a GPU.
        """
        res = self.cudaq.observe(self.kernel, self.observable, list(theta),
                                 self._feature(feature), shots_count=shots)
        return float(res.expectation())

    def grad_batch(self, theta, features, shift=math.pi / 2):
        """Per-record parameter-shift gradients of `<Z_0>`, in a single broadcast call.

        Builds the `2 * T * len(features)` shifted evaluations, submits them as one batch and
        reassembles the gradients.  On the ``mqpu`` target replace ``observe`` by
        ``observe_async(..., qpu_id=i)`` round-robin over the devices and collect the futures.
        """
        T = len(theta)
        thetas, feats = [], []
        for f in features:
            for k in range(T):
                for s in (+shift, -shift):
                    t = list(theta)
                    t[k] += s
                    thetas.append(t)
                    feats.append(f)
        flat = self.expval_batch(thetas, feats)
        out, idx = [], 0
        for _ in features:
            g = []
            for _ in range(T):
                plus, minus = flat[idx], flat[idx + 1]
                idx += 2
                g.append(0.5 * (plus - minus))
            out.append(g)
        return out


# ---------------------------------------------------------------------------
# PennyLane on lightning.gpu (cuStateVec under the hood)
# ---------------------------------------------------------------------------


class LightningGPUBackend:
    """``lightning.gpu``: the cuQuantum-backed PennyLane device.

    Use ``diff_method="adjoint"`` for speed (one backward pass instead of `2T` evaluations) and
    ``diff_method="parameter-shift"`` when the point is to reproduce what hardware would do.
    The two give the same gradient up to numerics on an exact simulator, and the privacy
    accounting is unaffected either way -- the sensitivity that calibrates the noise is a
    property of the loss, not of how the derivative is computed.
    """

    name = "lightning.gpu"

    def __init__(self, qubits, gates, entangle=True, diff_method="adjoint", batch_obs=True):
        import pennylane as qml

        self.qml = qml
        self.qubits = qubits
        self.gates = gates
        self.dev = qml.device("lightning.gpu", wires=qubits, batch_obs=batch_obs)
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

        self.qnode = qml.QNode(circuit, self.dev, diff_method=diff_method)

    @property
    def n_params(self):
        return len(self.gates)

    def expval(self, theta, feature):
        return float(self.qnode(list(theta), list(feature)))

    def expval_batch(self, thetas, features):
        return [self.expval(t, f) for t, f in zip(thetas, features)]

    def grad_batch(self, theta, features):
        """Per-record gradients.

        With the JAX interface this is ``jax.vmap`` over the feature axis and a single device
        call; the loop below is the dependency-free fallback and is what should be replaced when
        JAX is available, since per-record gradients are the bottleneck of DP-SGD.
        """
        g = self.qml.grad(self.qnode, argnum=0)
        return [[float(v) for v in g(list(theta), list(f))] for f in features]


# ---------------------------------------------------------------------------
# Qiskit Aer on GPU
# ---------------------------------------------------------------------------


class AerGPUBackend:
    """``AerSimulator(method="statevector", device="GPU")`` -- cuStateVec through Qiskit.

    Qiskit is little-endian, so wire ``i`` is placed on Qiskit qubit ``q - 1 - i`` and the
    observable is ``"Z" + "I"*(q-1)``, exactly as in ``backends.QiskitBackend``.
    """

    name = "aer.gpu"

    def __init__(self, qubits, gates, entangle=True, cuStateVec=True):
        from qiskit import QuantumCircuit
        from qiskit.quantum_info import SparsePauliOp
        from qiskit_aer import AerSimulator
        from qiskit_aer.primitives import EstimatorV2

        self.QuantumCircuit = QuantumCircuit
        self.qubits = qubits
        self.gates = gates
        self.entangle = entangle
        self.observable = SparsePauliOp("Z" + "I" * (qubits - 1))
        self.backend = AerSimulator(method="statevector", device="GPU",
                                    cuStateVec_enable=cuStateVec)
        self.estimator = EstimatorV2.from_backend(self.backend)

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
        job = self.estimator.run([(self._build(list(theta), list(feature)), self.observable)])
        return float(job.result()[0].data.evs)

    def expval_batch(self, thetas, features):
        pubs = [(self._build(list(t), list(f)), self.observable)
                for t, f in zip(thetas, features)]
        res = self.estimator.run(pubs).result()
        return [float(r.data.evs) for r in res]


AVAILABLE_GPU = {
    "cudaq": CudaQBackend,
    "lightning.gpu": LightningGPUBackend,
    "aer.gpu": AerGPUBackend,
}


def make_gpu_backend(name, qubits, gates, entangle=True, **kw):
    if name not in AVAILABLE_GPU:
        raise ValueError("unknown GPU backend %r; choose from %s"
                         % (name, sorted(AVAILABLE_GPU)))
    return AVAILABLE_GPU[name](qubits, gates, entangle=entangle, **kw)
