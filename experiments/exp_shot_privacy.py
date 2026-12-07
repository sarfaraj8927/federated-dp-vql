"""Experiment 3: shot-noise privacy on the actual estimator.

`QML.DP.isDP_shotMechanism` proves that releasing the raw `N`-shot count of an observable whose
single-shot probability lies in `[mu, 1-mu]` and moves by at most `Delta` between neighbouring
data sets is `N log(1 + Delta/mu)`-differentially private, and
`QML.DP.shotNoise_free_privacy_federated` specializes this to the federated estimator, whose
per-record sensitivity is exactly `Delta = 1/n`: a device may take up to `N <= eps mu n` shots
per released number and be `eps`-differentially private *for free*, with no artificial noise.

The same inequality says that shots buy privacy and cost accuracy.  This script sweeps `N`
through the free-privacy threshold and measures both sides at once:

  * the **empirical privacy loss** of the released count, computed exactly as
    `max_k |log Binom(N,p)(k) - log Binom(N,p')(k)|` over neighbouring `p, p' = p +- 1/n`
    and maximised over a grid of `p in [mu, 1-mu]` -- this is the exact `eps` the release
    satisfies, not an estimate;
  * the **test error** of a variational classifier trained with exactly that release: every
    number the optimiser sees is an `N`-shot estimate of the pooled observable, no exact
    expectation values anywhere in the loop, and no artificial noise either.

Because both quantities are functions of `N`, they can be put on one axis and the crossing point
-- the largest `N` whose accumulated privacy loss is still within the target budget -- read off.
The accumulated budget uses basic composition over the `2 T` parameter-shift releases per round
and over the rounds (`QML.DP.isDP_adaptiveDist`).

The circuit is the 4-qubit hardware-efficient ansatz of `vqc.py` (`RY`/`RZ` rotations, a ring of
CNOTs after every layer, angle-encoded features, observable `Z_0`).
"""

import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from plotting import ascii_plot, table                        # noqa: E402
from vqc import Circuit, model_output                         # noqa: E402

QUBITS = 4
PI = math.pi


# ---------------------------------------------------------------------------
# exact privacy loss of a binomial shot count
# ---------------------------------------------------------------------------


def binom_logpmf(N, k, p):
    return (math.lgamma(N + 1) - math.lgamma(k + 1) - math.lgamma(N - k + 1)
            + k * math.log(p) + (N - k) * math.log(1 - p))


def shot_privacy_loss(N, p, p2):
    """Exact `max_k |log P_p(k) - log P_{p'}(k)|` -- the privacy loss of the released count."""
    return max(abs(binom_logpmf(N, k, p) - binom_logpmf(N, k, p2)) for k in range(N + 1))


def worst_privacy_loss(N, mu, delta, grid=9):
    """Worst case over `p in [mu, 1-mu]` of the exact privacy loss at sensitivity `delta`."""
    worst = 0.0
    for i in range(grid):
        p = mu + (1 - 2 * mu) * i / (grid - 1)
        for q in (p + delta, p - delta):
            if mu <= q <= 1 - mu:
                worst = max(worst, shot_privacy_loss(N, p, q))
    return worst


# ---------------------------------------------------------------------------
# training with shot-based releases only
# ---------------------------------------------------------------------------


def make_circuit(n_gates, entangle=True):
    gates = [("ry" if k % 2 == 0 else "rz", k % QUBITS) for k in range(n_gates)]
    return Circuit(QUBITS, gates, entangle=entangle)


def make_dataset(circ, teacher, n, rng):
    data = []
    for _ in range(n):
        x = [rng.uniform(-PI, PI) for _ in range(QUBITS)]
        y = 1 if model_output(circ, teacher, x) >= 0 else -1
        data.append((x, y))
    return data


def pooled_loss(circ, theta, data):
    """The pooled loss `(1/n) sum (1 - y f(x))/2`, in `[0,1]`: the quantity that is released."""
    tot = 0.0
    for x, y in data:
        tot += (1.0 - y * model_output(circ, theta, x)) / 2.0
    return tot / len(data)


def shot_release(value, N, rng, mu=0.0):
    """An `N`-shot estimate of a quantity in `[0,1]`, i.e. `Binom(N, value)/N`.

    `mu` clips the success probability into `[mu, 1-mu]`, exactly the hypothesis under which
    `QML.DP.isDP_shotMechanism` gives the privacy guarantee.
    """
    p = min(max(value, mu), 1.0 - mu)
    ones = sum(1 for _ in range(N) if rng.random() < p)
    return ones / N


def train_with_shots(circ, data, N, rounds, lr, rng, mu, B=PI):
    """Parameter-shift training in which every released number is an `N`-shot count.

    Per round and per coordinate the two shifted pooled losses are estimated from `N` shots
    each; nothing else is disclosed and no artificial noise is added.  Returns the parameter and
    the number of releases consumed.
    """
    T = circ.n_params
    theta = [rng.uniform(-0.5, 0.5) for _ in range(T)]
    releases = 0
    for _ in range(rounds):
        grad = []
        for k in range(T):
            tp, tm = list(theta), list(theta)
            tp[k] += PI / 2
            tm[k] -= PI / 2
            lp = shot_release(pooled_loss(circ, tp, data), N, rng, mu)
            lm = shot_release(pooled_loss(circ, tm, data), N, rng, mu)
            releases += 2
            grad.append((lp - lm) / 2.0)
        theta = [max(-B, min(B, theta[k] - lr * grad[k])) for k in range(T)]
    return theta, releases


def error_rate(circ, theta, data):
    wrong = 0
    for x, y in data:
        pred = 1 if model_output(circ, theta, x) >= 0 else -1
        wrong += (pred != y)
    return wrong / len(data)


# ---------------------------------------------------------------------------


def run(seed=17, T=6, n=200, n_test=500, rounds=15, reps=5, mu=0.25, eps_target=1.0,
        shot_grid=(1, 2, 5, 10, 25, 50, 100, 200, 500, 1000)):
    rng = random.Random(seed)
    circ = make_circuit(T)
    teacher = [rng.uniform(-PI, PI) for _ in range(T)]
    train = make_dataset(circ, teacher, n, rng)
    test = make_dataset(circ, teacher, n_test, rng)
    delta = 1.0 / n
    free_threshold = eps_target * mu * n          # QML.DP.shotNoise_free_privacy_federated

    rows = []
    for N in shot_grid:
        exact = worst_privacy_loss(min(N, 400), mu, delta)
        if N > 400:                # the exact maximisation is O(N); extrapolate linearly in N
            exact = exact * N / 400.0
        proved = N * math.log(1 + delta / mu)
        errs, risks = [], []
        for rep in range(reps):
            theta, releases = train_with_shots(
                circ, train, N, rounds, lr=4.0, rng=random.Random(1000 * rep + seed), mu=mu)
            errs.append(error_rate(circ, theta, test))
            risks.append(pooled_loss(circ, theta, test))
        releases = 2 * T * rounds
        rows.append({
            "shots": N,
            "exact_privacy_loss_per_release": exact,
            "proved_bound_per_release": proved,
            "releases": releases,
            "total_eps_basic": exact * releases,
            "test_error": sum(errs) / len(errs),
            "test_risk": sum(risks) / len(risks),
            "within_free_threshold": N <= free_threshold,
            "extrapolated": N > 400,
        })
    return {"setting": {"T": T, "n": n, "n_test": n_test, "rounds": rounds, "reps": reps,
                        "mu": mu, "eps_target": eps_target, "sensitivity": delta,
                        "free_shot_threshold": free_threshold,
                        "releases_per_run": 2 * T * rounds},
            "rows": rows}


def crossing(res):
    """The largest shot count whose *per-release* loss is within the target budget, and the
    largest whose *accumulated* budget is -- the two readings of the same inequality."""
    eps = res["setting"]["eps_target"]
    per, tot = None, None
    for r in res["rows"]:
        if r["exact_privacy_loss_per_release"] <= eps:
            per = r["shots"]
        if r["total_eps_basic"] <= eps:
            tot = r["shots"]
    return per, tot


def admissible_shots(eps_total, K, mu, n, delta_dp=1e-5):
    """How many shots per release a total budget of `eps_total` over `K` releases allows.

    Under basic composition the per-release budget is `eps_total/K`; under advanced composition
    (`QML.DP.advanced_composition_sqrt`, valid while `eps_r sqrt(K) <= sqrt(2 log(1/delta))`)
    it is the largest `eps_r` with `eps_r sqrt(2 K log(1/delta)) + 1.5 K eps_r^2 <= eps_total`.
    A release of `N` shots costs `N log(1 + 1/(mu n))`, so the admissible shot count is that
    budget divided by `log(1 + 1/(mu n))`.
    """
    cost = math.log(1 + 1.0 / (mu * n))
    basic = eps_total / K
    Lg = math.log(1.0 / delta_dp)
    lo, hi = 0.0, eps_total
    for _ in range(200):                      # bisection on the monotone advanced bound
        mid = (lo + hi) / 2
        val = mid * math.sqrt(2 * K * Lg) + 1.5 * K * mid * mid
        if val <= eps_total:
            lo = mid
        else:
            hi = mid
    adv = lo
    return {"releases": K, "eps_basic_per_release": basic, "eps_advanced_per_release": adv,
            "shots_basic": basic / cost, "shots_advanced": adv / cost,
            "advanced_regime_holds": adv * math.sqrt(K) <= math.sqrt(2 * Lg)}


def report(res):
    s = res["setting"]
    L = []
    L.append("Shot noise as the privacy mechanism: exact privacy loss and test error versus N")
    L.append("   circuit: %d qubits, %d trainable gates; n = %d pooled records, %d test points,"
             % (QUBITS, s["T"], s["n"], s["n_test"]))
    L.append("   %d rounds, %d releases per run, mu = %.2f, sensitivity Delta = 1/n = %.4f,"
             % (s["rounds"], s["releases_per_run"], s["mu"], s["sensitivity"]))
    L.append("   free-privacy threshold of QML.DP.shotNoise_free_privacy_federated at "
             "eps = %.1f:  N <= eps*mu*n = %.0f shots." % (s["eps_target"], s["free_shot_threshold"]))
    L.append("")
    hdr = ["N (shots)", "exact eps per release", "proved N log(1+D/mu)", "total eps (basic)",
           "test error", "test risk", "N <= eps mu n"]
    rows = [[r["shots"], r["exact_privacy_loss_per_release"], r["proved_bound_per_release"],
             r["total_eps_basic"], r["test_error"], r["test_risk"],
             "yes" if r["within_free_threshold"] else "no"] for r in res["rows"]]
    L.append(table(hdr, rows, ["%d", "%.4f", "%.4f", "%.3f", "%.4f", "%.4f", "%s"]))
    per, tot = crossing(res)
    L.append("")
    L.append("   crossing points at the target eps = %.1f:" % s["eps_target"])
    L.append("     largest N with per-release loss   <= eps : %s" % per)
    L.append("     largest N with accumulated budget <= eps : %s" % tot)
    L.append("   (the second is the honest one: %d releases are made, and basic composition"
             % s["releases_per_run"])
    L.append("    multiplies the per-release loss by that count.)")
    L.append("")
    L.append("   How many shots per release a *total* budget of eps = %.1f actually buys, as a"
             % s["eps_target"])
    L.append("   function of the number of released numbers (delta = 1e-5 for the advanced bound):")
    hdr = ["releases K", "eps/release (basic)", "shots (basic)", "eps/release (advanced)",
           "shots (advanced)", "advanced regime valid"]
    rows = []
    for K in (12, 60, s["releases_per_run"], 600, 1800):
        acc = admissible_shots(s["eps_target"], K, s["mu"], s["n"])
        rows.append([K, acc["eps_basic_per_release"], acc["shots_basic"],
                     acc["eps_advanced_per_release"], acc["shots_advanced"],
                     "yes" if acc["advanced_regime_holds"] else "no"])
    L.append(table(hdr, rows, ["%d", "%.5f", "%.2f", "%.5f", "%.2f", "%s"]))
    L.append("")
    L.append("   The same quantity as the pooled sample grows (K = %d releases, eps = %.1f):"
             % (s["releases_per_run"], s["eps_target"]))
    hdr = ["n", "free threshold eps*mu*n (one release)", "shots/release (basic, K releases)",
           "shots/release (advanced)"]
    rows = []
    for nn in (200, 1000, 10 ** 4, 10 ** 5, 10 ** 6):
        acc = admissible_shots(s["eps_target"], s["releases_per_run"], s["mu"], nn)
        rows.append([nn, s["eps_target"] * s["mu"] * nn, acc["shots_basic"],
                     acc["shots_advanced"]])
    L.append(table(hdr, rows, ["%d", "%.0f", "%.1f", "%.1f"]))
    L.append("")
    L.append(ascii_plot(
        [("test error", "x", [r["shots"] for r in res["rows"]],
          [r["test_error"] for r in res["rows"]]),
         ("exact eps per release", "e", [r["shots"] for r in res["rows"]],
          [r["exact_privacy_loss_per_release"] for r in res["rows"]]),
         ("accumulated eps", "A", [r["shots"] for r in res["rows"]],
          [r["total_eps_basic"] for r in res["rows"]]),
         ("target eps", "-", [r["shots"] for r in res["rows"]],
          [s["eps_target"] for _ in res["rows"]])],
        xlabel="shots N", ylabel="test error / privacy loss",
        title="   accuracy and privacy against the shot count (same axes)"))
    return "\n".join(L)


def main():
    res = run()
    res["accounting"] = [admissible_shots(res["setting"]["eps_target"], K,
                                          res["setting"]["mu"], res["setting"]["n"])
                         for K in (12, 60, res["setting"]["releases_per_run"], 600, 1800)]
    print(report(res))
    return res


if __name__ == "__main__":
    main()
