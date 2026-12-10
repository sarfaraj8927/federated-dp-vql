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


# ---------------------------------------------------------------------------
# optional NumPy fast path and reverse-mode (adjoint) gradients
# ---------------------------------------------------------------------------
#
# The pure-Python code above stays authoritative: everything here is optional,
# is used only when NumPy is installed, and is checked against the code above
# by `check_adjoint_vs_param_shift`.  The adjoint sweep costs one forward and
# one backward pass for *all* T gradient coordinates, instead of the 2T forward
# passes of the parameter-shift rule -- an O(T) saving that is what makes the
# larger benchmark presets reachable on a CPU.

try:
    import numpy as _np
except ImportError:                                        # pragma: no cover
    _np = None

HAVE_NUMPY = _np is not None


def _require_numpy():
    if _np is None:
        raise RuntimeError("this fast path needs NumPy; the pure-Python "
                           "implementation is used when it is not installed")


def _np_rot(state, q, target, kind, angle):
    """Apply a 1-qubit rotation to `state` in place (wire 0 = most significant)."""
    _require_numpy()
    v = state.reshape(1 << target, 2, 1 << (q - 1 - target))
    a, b, c, d = ROT[kind](angle)
    v0 = v[:, 0, :].copy()
    v1 = v[:, 1, :].copy()
    v[:, 0, :] = a * v0 + b * v1
    v[:, 1, :] = c * v0 + d * v1
    return state


def _np_cnot(state, q, control, target):
    """Apply a CNOT to `state` in place."""
    _require_numpy()
    if control < target:
        v = state.reshape(1 << control, 2, 1 << (target - control - 1),
                          2, 1 << (q - 1 - target))
        tmp = v[:, 1, :, 0, :].copy()
        v[:, 1, :, 0, :] = v[:, 1, :, 1, :]
        v[:, 1, :, 1, :] = tmp
    else:
        v = state.reshape(1 << target, 2, 1 << (control - target - 1),
                          2, 1 << (q - 1 - control))
        tmp = v[:, 0, :, 1, :].copy()
        v[:, 0, :, 1, :] = v[:, 1, :, 1, :]
        v[:, 1, :, 1, :] = tmp
    return state


def _np_trace(circ, theta, feature, trace=True):
    """Forward pass on NumPy.

    Returns ``(final_state, ops, after)`` where ``ops`` is the applied-gate list
    (``("rot", param_index, wire, kind)`` or ``("cnot", control, target)``) and,
    when ``trace`` is set, ``after[j]`` is a copy of the state right after
    ``ops[j]`` (what the adjoint sweep needs).
    """
    _require_numpy()
    q = circ.qubits
    st = _np.zeros(2 ** q, dtype=_np.complex128)
    st[0] = 1.0
    if feature is not None:
        for i in range(q):
            _np_rot(st, q, i, "ry", feature[i % len(feature)])
    ops, after = [], []
    for k, (kind, target) in enumerate(circ.gates):
        _np_rot(st, q, target, kind, theta[k])
        ops.append(("rot", k, target, kind))
        if trace:
            after.append(st.copy())
        if circ.entangle and (k + 1) % q == 0:
            for c, t in circ.entangler_pairs():
                _np_cnot(st, q, c, t)
                ops.append(("cnot", c, t))
                if trace:
                    after.append(st.copy())
    return st, ops, after


def np_expectation_z(state, q, target):
    """<Z_target> in `state` (NumPy path)."""
    _require_numpy()
    v = state.reshape(1 << target, 2, 1 << (q - 1 - target))
    return float(_np.sum(_np.abs(v[:, 0, :]) ** 2) - _np.sum(_np.abs(v[:, 1, :]) ** 2))


def np_model_output(circ, theta, feature, obs_qubit=0):
    """Same as `model_output`, on the NumPy path."""
    _require_numpy()
    final, _, _ = _np_trace(circ, list(theta), list(feature), trace=False)
    return np_expectation_z(final, circ.qubits, obs_qubit)


def _np_generator_expect(chi, phi, q, wire, kind):
    """Im(<chi| G_wire |phi>) for G the Pauli generator of the rotation kind."""
    c = chi.reshape(1 << wire, 2, 1 << (q - 1 - wire))
    p = phi.reshape(1 << wire, 2, 1 << (q - 1 - wire))
    if kind == "rz":
        val = (_np.sum(_np.conj(c[:, 0, :]) * p[:, 0, :])
               - _np.sum(_np.conj(c[:, 1, :]) * p[:, 1, :]))
    elif kind == "rx":
        val = (_np.sum(_np.conj(c[:, 0, :]) * p[:, 1, :])
               + _np.sum(_np.conj(c[:, 1, :]) * p[:, 0, :]))
    else:                                                  # ry
        val = (-1j * _np.sum(_np.conj(c[:, 0, :]) * p[:, 1, :])
               + 1j * _np.sum(_np.conj(c[:, 1, :]) * p[:, 0, :]))
    return float(_np.imag(val))


def adjoint_gradient(circ, theta, feature, obs_qubit=0):
    """d<Z_obs>/dtheta_k for every k, by reverse-mode differentiation.

    One forward pass (recording the state after each gate) and one backward
    sweep of the costate ``chi = Z_obs |final>``; for each rotation the
    derivative is ``Im(<chi| G |phi>)`` with ``G`` the Pauli generator, and the
    costate is then propagated through the inverse gate.  Costs O(1) circuit
    passes instead of the 2T of parameter shift.
    """
    _require_numpy()
    q = circ.qubits
    final, ops, after = _np_trace(circ, list(theta), list(feature))
    grad = [0.0] * circ.n_params
    step0 = 1 << (q - 1 - obs_qubit)
    idx = _np.arange(final.size)
    chi = _np.where((idx & step0) != 0, -final, final).astype(_np.complex128)
    for j in range(len(ops) - 1, -1, -1):
        op = ops[j]
        if op[0] == "rot":
            _, k, wire, kind = op
            grad[k] = _np_generator_expect(chi, after[j], q, wire, kind)
            _np_rot(chi, q, wire, kind, -theta[k])
        else:
            _, c, t = op
            _np_cnot(chi, q, c, t)
    return grad


def check_adjoint_vs_param_shift(seed=0):
    """Max |adjoint - parameter shift| over random circuits; the certification
    that the fast gradient is the same object as the exact one."""
    _require_numpy()
    rng = random.Random(seed)
    worst = 0.0
    for q in (3, 5):
        gates = [("ry" if k % 2 == 0 else "rz", k % q) for k in range(2 * q)]
        circ = Circuit(q, gates)
        theta = [rng.uniform(-3.0, 3.0) for _ in gates]
        feature = [rng.uniform(-3.0, 3.0) for _ in range(q)]
        adj = adjoint_gradient(circ, theta, feature)
        for k in range(len(theta)):
            tp, tm = list(theta), list(theta)
            tp[k] += math.pi / 2
            tm[k] -= math.pi / 2
            ps = 0.5 * (model_output(circ, tp, feature) - model_output(circ, tm, feature))
            worst = max(worst, abs(adj[k] - ps))
    return worst


# ---------------------------------------------------------------------------
# batched adjoint: the whole record block in one forward and one backward sweep
# ---------------------------------------------------------------------------


def _np_rot_batch(states, q, target, kind, angles):
    """Apply 1-qubit rotations to every row of `states` (R, 2^q) in place.

    `angles` is a scalar (the same rotation on every row, the trainable case) or
    a length-R sequence (the encoding case, where the data differs per record).
    """
    _require_numpy()
    R = states.shape[0]
    ang = _np.broadcast_to(_np.asarray(angles, dtype=float), (R,))
    v = states.reshape(R, 1 << target, 2, 1 << (q - 1 - target))
    if kind == "ry":
        c = _np.cos(ang / 2)[:, None, None]
        s = _np.sin(ang / 2)[:, None, None]
        a, b, cc, d = c, -s, s, c
    elif kind == "rz":
        e = _np.exp(-0.5j * ang)[:, None, None]
        a, b, cc, d = e, 0.0, 0.0, e.conj()
    else:                                                  # rx
        c = _np.cos(ang / 2)[:, None, None]
        s = _np.sin(ang / 2)[:, None, None]
        a, b, cc, d = c, -1j * s, -1j * s, c
    v0 = v[:, :, 0, :].copy()
    v1 = v[:, :, 1, :].copy()
    v[:, :, 0, :] = a * v0 + b * v1
    v[:, :, 1, :] = cc * v0 + d * v1
    return states


def _np_cnot_batch(states, q, control, target):
    """Apply a CNOT to every row of `states` (R, 2^q) in place."""
    _require_numpy()
    R = states.shape[0]
    if control < target:
        v = states.reshape(R, 1 << control, 2, 1 << (target - control - 1),
                           2, 1 << (q - 1 - target))
        tmp = v[:, :, 1, :, 0, :].copy()
        v[:, :, 1, :, 0, :] = v[:, :, 1, :, 1, :]
        v[:, :, 1, :, 1, :] = tmp
    else:
        v = states.reshape(R, 1 << target, 2, 1 << (control - target - 1),
                           2, 1 << (q - 1 - control))
        tmp = v[:, :, 0, :, 1, :].copy()
        v[:, :, 0, :, 1, :] = v[:, :, 1, :, 1, :]
        v[:, :, 1, :, 1, :] = tmp
    return states


def _np_generator_expect_batch(chi, phi, q, wire, kind):
    """Im(<chi_r| G_wire |phi_r>) for every row, as an array of length R."""
    R = chi.shape[0]
    c = chi.reshape(R, 1 << wire, 2, 1 << (q - 1 - wire))
    p = phi.reshape(R, 1 << wire, 2, 1 << (q - 1 - wire))
    if kind == "rz":
        val = (_np.sum(_np.conj(c[:, :, 0, :]) * p[:, :, 0, :], axis=(1, 2))
               - _np.sum(_np.conj(c[:, :, 1, :]) * p[:, :, 1, :], axis=(1, 2)))
    elif kind == "rx":
        val = (_np.sum(_np.conj(c[:, :, 0, :]) * p[:, :, 1, :], axis=(1, 2))
               + _np.sum(_np.conj(c[:, :, 1, :]) * p[:, :, 0, :], axis=(1, 2)))
    else:                                                  # ry
        val = (-1j * _np.sum(_np.conj(c[:, :, 0, :]) * p[:, :, 1, :], axis=(1, 2))
               + 1j * _np.sum(_np.conj(c[:, :, 1, :]) * p[:, :, 0, :], axis=(1, 2)))
    return _np.imag(val)


def adjoint_gradients_batch(circ, theta, features, obs_qubit=0, chunk=128):
    """Per-record gradients of <Z_obs>: a list of R gradient lists.

    Same mathematics as `adjoint_gradient`, batched over records: every record in
    the chunk shares the gate sequence (only the encoding differs), so one
    forward sweep and one backward sweep produce the full R x T gradient block,
    and NumPy's per-call overhead is amortised over the chunk.  Chunking bounds
    the memory of the stored intermediate states.
    """
    _require_numpy()
    q = circ.qubits
    theta = list(theta)
    out = []
    for start in range(0, len(features), chunk):
        fs = [list(x) for x in features[start:start + chunk]]
        R = len(fs)
        st = _np.zeros((R, 2 ** q), dtype=_np.complex128)
        st[:, 0] = 1.0
        for i in range(q):
            _np_rot_batch(st, q, i, "ry", [x[i % len(x)] for x in fs])
        ops = []
        for k, (kind, target) in enumerate(circ.gates):
            _np_rot_batch(st, q, target, kind, theta[k])
            ops.append(("rot", k, target, kind, st.copy()))
            if circ.entangle and (k + 1) % q == 0:
                for c, t in circ.entangler_pairs():
                    _np_cnot_batch(st, q, c, t)
                    ops.append(("cnot", c, t))

        grads = _np.zeros((R, circ.n_params))
        chi = st.copy()
        chi = chi.reshape(R, 1 << obs_qubit, 2, 1 << (q - 1 - obs_qubit))
        chi[:, :, 1, :] *= -1
        chi = chi.reshape(R, 2 ** q)
        for j in range(len(ops) - 1, -1, -1):
            op = ops[j]
            if op[0] == "rot":
                _, k, wire, kind, phi = op
                grads[:, k] = _np_generator_expect_batch(chi, phi, q, wire, kind)
                _np_rot_batch(chi, q, wire, kind, -theta[k])
            else:
                _, c, t = op
                _np_cnot_batch(chi, q, c, t)
        out.extend([[float(g) for g in row] for row in grads])
    return out


def check_adjoint_batch_vs_param_shift(seed=0):
    """Max |batched adjoint - parameter shift| over random circuits and records."""
    _require_numpy()
    rng = random.Random(seed)
    worst = 0.0
    for q in (3, 5):
        gates = [("ry" if k % 2 == 0 else "rz", k % q) for k in range(2 * q)]
        circ = Circuit(q, gates)
        theta = [rng.uniform(-3.0, 3.0) for _ in gates]
        features = [[rng.uniform(-3.0, 3.0) for _ in range(q)] for _ in range(4)]
        batch = adjoint_gradients_batch(circ, theta, features, chunk=3)
        for r, x in enumerate(features):
            for k in range(len(theta)):
                tp, tm = list(theta), list(theta)
                tp[k] += math.pi / 2
                tm[k] -= math.pi / 2
                ps = 0.5 * (model_output(circ, tp, x) - model_output(circ, tm, x))
                worst = max(worst, abs(batch[r][k] - ps))
    return worst
