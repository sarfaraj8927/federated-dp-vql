"""The hard family of `PrivateMinimax.lean` / `StatMinimax.lean`, and private learners on it.

Everything here is an exact transcription of the Lean objects, so that a measured number and a
proved bound refer to the same thing.

*The model* (`RequestProject/QML/QubitModel.lean`).  The register has basis states `|k,b>` with
`k` a gate index in `Fin T` and `b` a label bit; the `j`-th trainable gate is
`exp(i theta_j G_j)` with `G_j = 1 - P_j + Y_j` (`G_j^2 = 1`), and the observable is the `Z` of
the label qubit.  `QML.qubitOutput_eq` proves the closed form

    <Z> on the record (k, b)  =  lsign(b) * cos(2 theta_k),      lsign(false) = +1, lsign(true) = -1,

and `QML.qubitLoss_eq` the loss `(1 - lsign(b) cos(2 theta_k)) / 2`, which lies in `[0,1]`.
Both the state-vector simulator (`register_output`) and the closed form (`model_output`) are
implemented below and `check_simulator_matches_closed_form` verifies they agree; the closed form
is what the sweeps use, because it is the same number at a thousandth of the cost.

*The data* (`QML.hardDist`).  A record is a uniform gate index `k` together with a label that
equals the hidden bit `w k` with probability `(1 + gamma)/2`.  The population risk is
`(1/T) sum_k (1 - gamma * lsign(w k) * cos(2 theta_k)) / 2`, minimised at `(1 - gamma)/2` by
`optParam w` (`QML.expect_hardDist_optParam`), so the *excess* population risk of a parameter is

    excess(theta) = (gamma / (2T)) * sum_k (1 - lsign(w k) * cos(2 theta_k))                 (*)

which is `0` at the optimum and `gamma` if every gate is maximally wrong.  (*) is the quantity
the two lower bounds bound from below and the upper bound from above.

*The learners.*  Four genuinely `eps`-differentially private algorithms:

  ``dpsgd``      -- DP-SGD: full-batch parameter-shift gradients, per-record clipping to `l1`
                    norm `C`, Laplace noise calibrated to the replace-one sensitivity `2C/n`,
                    per-round budget `eps/K` (basic composition, `QML.DP.isDP_adaptiveDist`);
  ``output_pert``-- output perturbation: Laplace noise on the per-gate label tallies (each record
                    touches one gate, so parallel composition gives the whole release `eps`-DP),
                    then the induced parameter;
  ``rr_majority``-- per-gate majority vote privatized by randomized response;
  ``expmech``    -- the exponential mechanism `QML.privateERM` over the parameter grid, i.e. the
                    algorithm the upper-bound theorem is about; on this family its Gibbs measure
                    factorizes over the coordinates, so it can be sampled exactly instead of over
                    the `(2m+1)^T` grid points.

The privacy of all four is an instance of a mechanism proved private in the Lean development;
none of them is a heuristic.
"""

import bisect
import math
import random

PI = math.pi


# ---------------------------------------------------------------------------
# the model
# ---------------------------------------------------------------------------


def lsign(b):
    """`+1` for the label bit `False`, `-1` for `True` (Lean: `QML.lsign`)."""
    return -1.0 if b else 1.0


def model_output(theta, k, b):
    """`<Z>` on the record `(k, b)`: the closed form proved by `QML.qubitOutput_eq`."""
    return lsign(b) * math.cos(2.0 * theta[k])


def qubit_loss(theta, k, b):
    """`QML.qubitLoss_eq`: `(1 - lsign(b) cos 2 theta_k) / 2`, a `[0,1]`-valued loss."""
    return (1.0 - model_output(theta, k, b)) / 2.0


def register_output(theta, k, b):
    """The same number from an *exact state-vector simulation* of the `2T`-dimensional register.

    The state is indexed by `(j, c)`; gate `j` at angle `t` acts as `cos t + i sin t G_j`, with
    `G_j |k,c> = |k,c>` for `k != j` and `G_j |j,c> = (c ? -i : +i) |j, !c>`.  The observable is
    `+1` on `c = False` and `-1` on `c = True`.  This is the literal circuit of
    `QML.modelU` / `QML.obs`; it exists to certify the closed form, not for speed.
    """
    T = len(theta)
    # state[(j, c)] as a flat list of complex numbers, index 2*j + (1 if c else 0)
    state = [0j] * (2 * T)
    state[2 * k + (1 if b else 0)] = 1 + 0j
    for j in range(T):
        t = theta[j]
        c, s = math.cos(t), math.sin(t)
        a0, a1 = state[2 * j], state[2 * j + 1]      # amplitudes of |j,False>, |j,True>
        # G_j acts as the identity off the block j, so those amplitudes pick up cos t + i sin t
        phase = complex(c, s)
        new = [phase * amp for amp in state]
        # G_j |j,False> = +i |j,True>,  G_j |j,True> = -i |j,False>
        new[2 * j] = c * a0 + 1j * s * (-1j * a1)
        new[2 * j + 1] = c * a1 + 1j * s * (1j * a0)
        state = new
    tot = 0.0
    for idx, amp in enumerate(state):
        p = abs(amp) ** 2
        tot += -p if idx % 2 else p
    return tot


def check_simulator_matches_closed_form(T=6, trials=200, seed=11):
    """Largest discrepancy between the state-vector simulator and `QML.qubitOutput_eq`."""
    rng = random.Random(seed)
    worst = 0.0
    for _ in range(trials):
        theta = [rng.uniform(-PI, PI) for _ in range(T)]
        k = rng.randrange(T)
        b = rng.random() < 0.5
        worst = max(worst, abs(register_output(theta, k, b) - model_output(theta, k, b)))
    return worst


# ---------------------------------------------------------------------------
# the hard distribution and its risks
# ---------------------------------------------------------------------------


def opt_param(w):
    """`QML.optParam`: `pi/2` where the hidden bit is `True`, `0` where it is `False`."""
    return [PI / 2 if wk else 0.0 for wk in w]


def excess_risk(theta, w, gamma):
    """Excess population risk (*) under `hardDist T gamma w`."""
    T = len(w)
    tot = 0.0
    for k in range(T):
        tot += 1.0 - lsign(w[k]) * math.cos(2.0 * theta[k])
    return gamma * tot / (2.0 * T)


def population_risk(theta, w, gamma):
    return (1.0 - gamma) / 2.0 + excess_risk(theta, w, gamma)


def sample_hard(T, n, gamma, w, rng):
    """`n` i.i.d. draws from `hardDist T gamma w`, returned as per-gate tallies.

    ``counts[k]`` is the number of records on gate `k` and ``tally[k]`` the sum of `+1` for a
    `True` label and `-1` for a `False` label.  The tallies are a sufficient statistic for every
    learner below, and each record contributes to exactly one gate -- which is what makes the
    per-gate releases amenable to parallel composition.
    """
    counts = [0] * T
    tally = [0] * T
    p = (1.0 + gamma) / 2.0
    for _ in range(n):
        k = rng.randrange(T)
        label = w[k] if rng.random() < p else (not w[k])
        counts[k] += 1
        tally[k] += 1 if label else -1
    return counts, tally


def sample_hard_records(T, n, gamma, w, rng):
    """The same sample as an explicit list of records, for the honest per-record code path."""
    p = (1.0 + gamma) / 2.0
    out = []
    for _ in range(n):
        k = rng.randrange(T)
        label = w[k] if rng.random() < p else (not w[k])
        out.append((k, label))
    return out


def laplace(rng, scale):
    u = rng.random() - 0.5
    return -scale * math.copysign(1.0, u) * math.log(1.0 - 2.0 * abs(u))


# ---------------------------------------------------------------------------
# learner 1: DP-SGD with parameter-shift gradients
# ---------------------------------------------------------------------------


def param_shift_loss_grad(theta, k, b, shift=PI / 4):
    """Exact parameter-shift derivative of the loss in the coordinate `k`.

    For this model the measured value is `lsign(b) cos(2 theta_k)`, whose generator has spectral
    gap `2`, so the exact rule uses the shift `pi/4`:
    `d loss / d theta_k = loss(theta + (pi/4) e_k) - loss(theta - (pi/4) e_k)`.
    Two circuit evaluations, exactly as on hardware.  Only the coordinate `k` is touched by the
    record `(k, b)`, so the whole gradient costs two evaluations, not `2T`.
    """
    tp = list(theta)
    tm = list(theta)
    tp[k] += shift
    tm[k] -= shift
    return qubit_loss(tp, k, b) - qubit_loss(tm, k, b)


def clip_scalar(g, C):
    return max(-C, min(C, g))


def dpsgd_records(records, T, eps, rounds, lr, clip=1.0, B=PI, rng=None, theta0=None):
    """DP-SGD, written out record by record with parameter-shift gradients (the honest path).

    Per-record gradients are clipped to `l1` norm `clip`, averaged over the *pooled* sample, and
    perturbed with Laplace noise of scale `2*clip/(n*eps_round)`: replacing one record moves the
    average by at most `2*clip/n` in `l1`, and `eps_round = eps/rounds` is basic composition
    over the rounds.  `eps=None` means no privatization.
    """
    rng = rng or random.Random(0)
    n = len(records)
    theta = list(theta0) if theta0 is not None else [rng.uniform(-0.2, 0.2) for _ in range(T)]
    eps_round = None if eps is None else eps / rounds
    for _ in range(rounds):
        grad = [0.0] * T
        for (k, b) in records:
            grad[k] += clip_scalar(param_shift_loss_grad(theta, k, b), clip)
        grad = [g / n for g in grad]
        if eps_round is not None:
            scale = 2.0 * clip / (n * eps_round)
            grad = [g + laplace(rng, scale) for g in grad]
        theta = [max(-B, min(B, theta[k] - lr * grad[k])) for k in range(T)]
    return theta


def dpsgd_sufficient(counts, tally, T, n, eps, rounds, lr, clip=1.0, B=PI, rng=None,
                     theta0=None):
    """The identical algorithm evaluated through the sufficient statistics.

    For a record `(k, b)` the parameter-shift gradient in coordinate `k` is
    `lsign(b) * sin(2 theta_k)`, whose magnitude does not depend on the record, so the sum of
    the clipped per-record gradients over the records on gate `k` equals
    `tally_sign * min(|sin 2 theta_k|, clip) * (sum of lsign over those records)`.
    `test_fast_path_matches` checks this against `dpsgd_records` to machine precision.
    """
    rng = rng or random.Random(0)
    theta = list(theta0) if theta0 is not None else [rng.uniform(-0.2, 0.2) for _ in range(T)]
    eps_round = None if eps is None else eps / rounds
    # sum of lsign(b) over the records on gate k:  #False - #True = -tally[k]
    lsum = [-t for t in tally]
    for _ in range(rounds):
        grad = [0.0] * T
        for k in range(T):
            s = math.sin(2.0 * theta[k])
            mag = min(abs(s), clip)
            grad[k] = math.copysign(mag, s) * lsum[k] / n
        if eps_round is not None:
            scale = 2.0 * clip / (n * eps_round)
            grad = [g + laplace(rng, scale) for g in grad]
        theta = [max(-B, min(B, theta[k] - lr * grad[k])) for k in range(T)]
    return theta


def test_fast_path_matches(T=6, n=200, gamma=0.3, eps=1.0, rounds=8, lr=2.0, seed=5):
    """Largest coordinate discrepancy between the per-record and sufficient-statistic paths."""
    rng = random.Random(seed)
    w = [rng.random() < 0.5 for _ in range(T)]
    records = sample_hard_records(T, n, gamma, w, rng)
    counts = [0] * T
    tally = [0] * T
    for (k, b) in records:
        counts[k] += 1
        tally[k] += 1 if b else -1
    theta0 = [rng.uniform(-0.2, 0.2) for _ in range(T)]
    a = dpsgd_records(records, T, eps, rounds, lr, rng=random.Random(99), theta0=theta0)
    b_ = dpsgd_sufficient(counts, tally, T, n, eps, rounds, lr, rng=random.Random(99),
                          theta0=theta0)
    return max(abs(x - y) for x, y in zip(a, b_))


# ---------------------------------------------------------------------------
# learner 2: output perturbation
# ---------------------------------------------------------------------------


def output_perturbation(tally, T, eps, rng):
    """Laplace noise on the per-gate tallies, then the induced parameter.

    Each record contributes to one gate, so the tallies of different gates are functions of
    disjoint blocks: parallel composition (`QML.DP.isDP_pi_of_local`) makes the release `eps`-DP as
    soon as each block release is, and one tally has replace-one sensitivity `2`.
    """
    guess = []
    for k in range(T):
        noisy = tally[k] + laplace(rng, 2.0 / eps)
        guess.append(noisy > 0)          # `True` = the hidden bit is `True`
    return opt_param(guess)


# ---------------------------------------------------------------------------
# learner 3: randomized-response majority
# ---------------------------------------------------------------------------


def rr_majority(tally, T, eps, rng):
    """Per-gate majority vote, privatized by randomized response."""
    keep = 1.0 / (1.0 + math.exp(-min(eps, 700.0)))
    guess = []
    for k in range(T):
        if tally[k] > 0:
            g = True
        elif tally[k] < 0:
            g = False
        else:
            g = rng.random() < 0.5
        if rng.random() >= keep:
            g = not g
        guess.append(g)
    return opt_param(guess)


# ---------------------------------------------------------------------------
# learner 4: the exponential mechanism of the upper-bound theorem
# ---------------------------------------------------------------------------

_GRID_CACHE = {}
_DIST_CACHE = {}


def _grid(m, B):
    """`QML.gridParam`: the values `(j - m) B / m` for `j = 0 .. 2m`, and their `cos 2 .` table."""
    key = (m, B)
    if key not in _GRID_CACHE:
        vals = [(j - m) * B / m for j in range(2 * m + 1)]
        _GRID_CACHE[key] = (vals, [math.cos(2.0 * v) for v in vals])
    return _GRID_CACHE[key]


def _coord_cdf(lsum, eps, m, B):
    """The exponential mechanism's marginal on one coordinate, as a cumulative table.

    `privateERM` is `expMech` with utility `-empRisk` and inverse temperature `eps n / 2`
    (`RequestProject/QML/PrivateERM.lean`).  On this family
    `empRisk(theta) = 1/2 - (1/2n) sum_k lsum_k cos 2 theta_k`, so the Gibbs weight of a grid
    point factorizes over the coordinates with per-coordinate weight
    `exp((eps/4) * lsum_k * cos 2 theta_k)` -- the mechanism can therefore be sampled exactly,
    coordinate by coordinate, instead of over the `(2m+1)^T` grid points.
    """
    key = (lsum, eps, m, B)
    cached = _DIST_CACHE.get(key)
    if cached is not None:
        return cached
    _, costab = _grid(m, B)
    c = eps * lsum / 4.0
    mx = max(c * ct for ct in costab)
    tot = 0.0
    cdf = []
    for ct in costab:
        tot += math.exp(c * ct - mx)
        cdf.append(tot)
    cdf = [v / tot for v in cdf]
    if len(_DIST_CACHE) < 20000:
        _DIST_CACHE[key] = cdf
    return cdf


def exp_mechanism(tally, T, eps, m, B, rng):
    """An exact sample from `privateERM` (the algorithm of `federated_private_excess_risk`)."""
    vals, _ = _grid(m, B)
    theta = []
    for k in range(T):
        cdf = _coord_cdf(-tally[k], eps, m, B)
        theta.append(vals[bisect.bisect_left(cdf, rng.random())])
    return theta


LEARNERS = ("expmech", "dpsgd", "output_pert", "rr_majority", "nonprivate_erm")


def release(name, counts, tally, T, n, gamma, eps, rng, rounds=30, lr=None, clip=1.0,
            grid_m=None):
    """Run one private learner on an already-drawn sample (given by its sufficient statistics).

    Separating this from the sampling lets a single draw be released by every learner at every
    budget, which is both cheaper and a paired comparison.
    """
    if name == "dpsgd":
        # Step size set from the *public* scale of the task: the population gradient in the
        # coordinate k has magnitude gamma/T, so lr ~ T/gamma makes an O(1) move per round.
        # No private data enters the choice.
        lr = lr if lr is not None else 0.5 * T / max(gamma, 1e-9)
        theta = dpsgd_sufficient(counts, tally, T, n, eps, rounds, lr, clip=clip, rng=rng,
                                 theta0=[0.25 * PI] * T)
    elif name == "expmech":
        # grid resolution `m = n` is the choice under which the proved bound reads
        # O~(sqrt(T/n)) + O~(T/(eps n))
        theta = exp_mechanism(tally, T, eps, n if grid_m is None else grid_m, PI, rng)
    elif name == "output_pert":
        theta = output_perturbation(tally, T, eps, rng)
    elif name == "rr_majority":
        theta = rr_majority(tally, T, eps, rng)
    elif name == "nonprivate_erm":
        theta = opt_param([tally[k] > 0 if tally[k] != 0 else (rng.random() < 0.5)
                           for k in range(T)])
    else:
        raise ValueError("unknown learner %r" % name)
    return theta


def run_learner(name, T, n, gamma, eps, w, rng, **kw):
    """One run: draw a sample from `hardDist T gamma w`, release a parameter, return its
    excess population risk (*)."""
    counts, tally = sample_hard(T, n, gamma, w, rng)
    theta = release(name, counts, tally, T, n, gamma, eps, rng, **kw)
    return excess_risk(theta, w, gamma)


def measure(name, T, n, gamma, eps, reps, seed, **kw):
    """Mean and standard error of the excess risk over `reps` independent (w, sample) draws."""
    rng = random.Random(seed)
    vals = []
    for _ in range(reps):
        w = [rng.random() < 0.5 for _ in range(T)]
        vals.append(run_learner(name, T, n, gamma, eps, w, rng, **kw))
    m = sum(vals) / len(vals)
    var = sum((v - m) ** 2 for v in vals) / max(len(vals) - 1, 1)
    return m, math.sqrt(var / len(vals))


# ---------------------------------------------------------------------------
# the proved bounds
# ---------------------------------------------------------------------------


def lower_bound_privacy(T, n, eps):
    """`QML.vqc_private_iid_minimax_explicit`: `T / (8 eps n)` for every `eps`-DP learner."""
    return T / (8.0 * eps * n)


def lower_bound_statistical(T, n):
    """`QML.vqc_statistical_iid_minimax_explicit`: `(3/40) sqrt(T/n)` for *every* learner."""
    return (3.0 / 40.0) * math.sqrt(T / n)


def lower_bound_combined(T, n, eps):
    """The best of the two proved lower bounds (each holds separately)."""
    return max(lower_bound_privacy(T, n, eps), lower_bound_statistical(T, n))


def upper_bound_explicit(T, n, eps, m=None, delta=0.05, beta=None, L=1.0, B=PI):
    """`QML.federated_private_excess_risk`, evaluated with all constants.

    `2 sqrt(log(2(2m+1)^T/delta)/(2n)) + 5 L T B/m + 2 log((2m+1)^T/beta)/(eps n) + beta`.
    The default grid resolution is `m = n` and `beta = 1/n`, the choice under which the bound
    reads `O~(sqrt(T/n)) + O~(T/(eps n))`.
    """
    m = m if m is not None else n
    beta = beta if beta is not None else 1.0 / n
    log_grid = T * math.log(2 * m + 1)
    stat = 2.0 * math.sqrt((math.log(2.0 / delta) + log_grid) / (2.0 * n))
    disc = 5.0 * L * T * B / m
    priv = 2.0 * (log_grid + math.log(1.0 / beta)) / (eps * n)
    return stat + disc + priv + beta


def upper_bound_rate(T, n, eps, c_stat=1.0, c_priv=1.0):
    """The rate form `c_stat sqrt(T/n) + c_priv T/(eps n)` of the same bound, with the
    logarithmic factors dropped -- what the *slope* comparison is against."""
    return c_stat * math.sqrt(T / n) + c_priv * T / (eps * n)
