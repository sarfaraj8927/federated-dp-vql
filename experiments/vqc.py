"""A tiny dependency-free state-vector simulator for variational quantum circuits.

Everything is exact (no sampling) unless a shot count is supplied, in which case the
measurement outcome is drawn from the binomial distribution the device would produce.

Conventions match the Lean development (`RequestProject/QML/Circuit.lean`):
a circuit is a product of layers, each layer being a fixed unitary followed by a
parametrised rotation `exp(i θ_k G_k / 2)` with a Pauli generator `G_k`, and the model output
is the expectation value of an observable in the resulting state.
"""

import cmath
import math
import random

# ---------------------------------------------------------------------------
# state vectors
# ---------------------------------------------------------------------------


def zero_state(q):
    """|0...0> on `q` qubits."""
    v = [0j] * (2 ** q)
    v[0] = 1 + 0j
    return v


def apply_1q(state, q, target, mat):
    """Apply a 2x2 matrix `mat` to `target` (qubit 0 = most significant bit)."""
    n = 2 ** q
    step = 1 << (q - 1 - target)
    a, b, c, d = mat
    out = list(state)
    for i in range(n):
        if i & step:
            continue
        j = i | step
        x, y = state[i], state[j]
        out[i] = a * x + b * y
        out[j] = c * x + d * y
    return out


def apply_cnot(state, q, control, target):
    n = 2 ** q
    cs = 1 << (q - 1 - control)
    ts = 1 << (q - 1 - target)
    out = list(state)
    for i in range(n):
        if (i & cs) and not (i & ts):
            j = i | ts
            out[i], out[j] = state[j], state[i]
    return out


def ry(theta):
    c, s = math.cos(theta / 2), math.sin(theta / 2)
    return (c + 0j, -s + 0j, s + 0j, c + 0j)


def rz(theta):
    e = cmath.exp(-1j * theta / 2)
    return (e, 0j, 0j, e.conjugate())


def rx(theta):
    c, s = math.cos(theta / 2), math.sin(theta / 2)
    return (c + 0j, -1j * s, -1j * s, c + 0j)


ROT = {"ry": ry, "rz": rz, "rx": rx}


# ---------------------------------------------------------------------------
# circuits
# ---------------------------------------------------------------------------


class Circuit:
    """A hardware-efficient ansatz.

    `gates` is a list of (kind, qubit) for the trainable rotations; entanglers are
    inserted after every `qubits` rotations.  `entangle` may be

      * ``False``    -- no entanglers (the circuit factorizes over the wires);
      * ``True``     -- a *ring* of CNOTs ``i -> (i+1) mod q``, applied in order;
      * ``"chain"``  -- a *linear chain* ``i -> i+1`` for ``i < q-1``, which is the
        interesting case for the light cone: the causal cone of an observable on wire 0 then
        grows by one wire per entangling layer instead of closing over the register at once.
    """

    def __init__(self, qubits, gates, entangle=True):
        self.qubits = qubits
        self.gates = gates
        self.entangle = entangle

    @property
    def n_params(self):
        return len(self.gates)

    def run(self, theta, feature=None):
        q = self.qubits
        state = zero_state(q)
        if feature is not None:  # angle encoding of the data point
            for i in range(q):
                state = apply_1q(state, q, i, ry(feature[i % len(feature)]))
        for k, (kind, target) in enumerate(self.gates):
            state = apply_1q(state, q, target, ROT[kind](theta[k]))
            if self.entangle and (k + 1) % q == 0:
                for i in self.entangler_pairs():
                    state = apply_cnot(state, q, i[0], i[1])
        return state

    def entangler_pairs(self):
        """The (control, target) pairs of one entangling layer, in application order."""
        q = self.qubits
        if self.entangle == "chain":
            return [(i, i + 1) for i in range(q - 1)]
        if self.entangle:
            return [(i, (i + 1) % q) for i in range(q)]
        return []


def expectation_z(state, q, target):
    """<Z_target> in `state`."""
    step = 1 << (q - 1 - target)
    tot = 0.0
    for i, amp in enumerate(state):
        p = abs(amp) ** 2
        tot += p if not (i & step) else -p
    return tot


def model_output(circ, theta, feature, obs_qubit=0):
    return expectation_z(circ.run(theta, feature), circ.qubits, obs_qubit)


def sample_output(circ, theta, feature, shots, rng, obs_qubit=0):
    """`shots` measurements of the +-1 observable; returns the empirical mean."""
    mu = model_output(circ, theta, feature, obs_qubit)
    p = (1.0 + mu) / 2.0
    ones = sum(1 for _ in range(shots) if rng.random() < p)
    return (2.0 * ones) / shots - 1.0
