"""Experiment 5: composition inside a real training run.

The abstract composition curves (`EXPERIMENTS.md` §5) say where advanced composition beats basic.
This script asks the question that matters for a practitioner: at a *fixed total budget*, how many
rounds of DP-SGD can be afforded under each accounting, and what accuracy does that buy?

Accountings, all proved in the development:

  basic     `eps_total = K eps_r`                                   `QML.DP.isDP_adaptiveDist`
  advanced  `eps_total = eps_r sqrt(2 K log(1/delta)) + 1.5 K eps_r^2`
                                                             `QML.DP.advanced_composition_sqrt`
  Renyi     `eps_total = K a^2 eps_r^2 / (2(a-1)) + log(1/delta)/(a-1)`, minimised over the
            order `a > 1`                    `QML.DP.IsDP.isRDP`, `QML.DP.advanced_composition`

Each is inverted for the per-round budget `eps_r` that a given `(eps_total, K, delta)` allows;
DP-SGD is then *actually run* for `K` rounds at that per-round budget on the hard family of
`PrivateMinimax.lean`, and the excess population risk is measured.  The learner is the same
`dpsgd` of `hardfamily.py`: parameter-shift gradients, per-record clipping, Laplace noise.

The output is the round-budget curve (accumulated `eps` against the round index, which is what a
practitioner watches during training) and the accuracy-against-rounds curve at fixed total budget
under the three accountings, whose maxima sit at different `K`.
"""

import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import hardfamily as H                                       # noqa: E402
from plotting import ascii_plot, table                       # noqa: E402


def eps_round_basic(eps_total, K):
    return eps_total / K


def eps_round_advanced(eps_total, K, delta=1e-5):
    Lg = math.log(1.0 / delta)
    lo, hi = 0.0, eps_total
    for _ in range(200):
        mid = (lo + hi) / 2
        if mid * math.sqrt(2 * K * Lg) + 1.5 * K * mid * mid <= eps_total:
            lo = mid
        else:
            hi = mid
    return lo


def eps_round_renyi(eps_total, K, delta=1e-5, orders=None):
    """Largest per-round `eps_r` such that some Renyi order certifies the total budget."""
    Lg = math.log(1.0 / delta)
    orders = orders or [1.0 + 10 ** (-2 + 6 * i / 300.0) for i in range(301)]
    best = 0.0
    for a in orders:
        slack = eps_total - Lg / (a - 1.0)
        if slack <= 0:
            continue
        # K a^2 eps_r^2 / (2 (a-1)) <= slack
        val = math.sqrt(slack * 2.0 * (a - 1.0) / (K * a * a))
        best = max(best, val)
    return best


def accumulated(eps_r, K, delta=1e-5):
    """Accumulated budget after each round under the three accountings."""
    Lg = math.log(1.0 / delta)
    basic, adv, ren = [], [], []
    for k in range(1, K + 1):
        basic.append(k * eps_r)
        adv.append(eps_r * math.sqrt(2 * k * Lg) + 1.5 * k * eps_r ** 2)
        best = float("inf")
        for i in range(301):
            a = 1.0 + 10 ** (-2 + 6 * i / 300.0)
            best = min(best, k * a * a * eps_r ** 2 / (2 * (a - 1)) + Lg / (a - 1))
        ren.append(best)
    return basic, adv, ren


def measure_dpsgd(T, n, gamma, eps_round, rounds, reps, seed, lr=None):
    """Mean excess population risk of DP-SGD run for `rounds` rounds at budget `eps_round`."""
    if eps_round <= 0:
        return float("nan")          # this accounting certifies nothing at this (eps_total, K)
    rng = random.Random(seed)
    tot = 0.0
    for _ in range(reps):
        w = [rng.random() < 0.5 for _ in range(T)]
        counts, tally = H.sample_hard(T, n, gamma, w, rng)
        theta = H.dpsgd_sufficient(counts, tally, T, n, eps_round * rounds, rounds,
                                   lr if lr is not None else 0.5 * T / gamma,
                                   rng=rng, theta0=[0.25 * math.pi] * T)
        tot += H.excess_risk(theta, w, gamma)
    return tot / reps


def run(T=8, n=4000, gamma=0.05, eps_totals=(0.5, 1.0, 3.0), delta=1e-5,
        round_grid=(1, 2, 5, 10, 20, 50, 100, 200), reps=120, seed=77):
    rows = []
    for eps_total in eps_totals:
        for K in round_grid:
            entry = {"eps_total": eps_total, "rounds": K, "delta": delta}
            for label, fn in (("basic", eps_round_basic),
                              ("advanced", lambda e, k: eps_round_advanced(e, k, delta)),
                              ("renyi", lambda e, k: eps_round_renyi(e, k, delta))):
                eps_r = fn(eps_total, K)
                entry[label + "_eps_round"] = eps_r
                entry[label + "_excess"] = measure_dpsgd(T, n, gamma, eps_r, K, reps,
                                                         seed + K + int(1000 * eps_total))
            rows.append(entry)
    nonprivate = measure_dpsgd(T, n, gamma, 10 ** 9, 20, reps, seed)
    acc = accumulated(0.05, 200, delta)
    return {"setting": {"T": T, "n": n, "gamma": gamma, "delta": delta, "reps": reps,
                        "nonprivate_excess": nonprivate},
            "rows": rows,
            "accumulated_example": {"eps_per_round": 0.05, "rounds": 200,
                                    "basic": acc[0], "advanced": acc[1], "renyi": acc[2]}}


def report(res):
    s = res["setting"]
    L = []
    L.append("Composition inside a real training run (hard family, T = %d, n = %d, gamma = %.2f)"
             % (s["T"], s["n"], s["gamma"]))
    L.append("   DP-SGD is run for K rounds at the per-round budget each accounting allows for the")
    L.append("   given total; the excess population risk is measured (%d repetitions, delta = %g)."
             % (s["reps"], s["delta"]))
    L.append("   Non-private reference (same learner, no noise): excess risk %.5f."
             % s["nonprivate_excess"])
    L.append("")
    hdr = ["eps total", "rounds K", "eps/round basic", "excess", "eps/round advanced", "excess",
           "eps/round Renyi", "excess", "best accounting"]
    rows = []
    for r in res["rows"]:
        best = min((r["basic_excess"], "basic"), (r["advanced_excess"], "advanced"),
                   (r["renyi_excess"], "renyi"))[1]
        rows.append([r["eps_total"], r["rounds"], r["basic_eps_round"], r["basic_excess"],
                     r["advanced_eps_round"], r["advanced_excess"],
                     r["renyi_eps_round"], r["renyi_excess"], best])
    L.append(table(hdr, rows, ["%.1f", "%d", "%.4f", "%.5f", "%.4f", "%.5f", "%.4f", "%.5f",
                               "%s"]))
    L.append("")
    L.append("   Best achievable excess risk at each total budget, and the round count and")
    L.append("   accounting that achieve it:")
    hdr = ["eps total", "best excess", "at K rounds", "accounting",
           "best under basic only", "at K"]
    rows = []
    for eps_total in sorted({r["eps_total"] for r in res["rows"]}):
        sub = [r for r in res["rows"] if r["eps_total"] == eps_total]
        cands = [(r[a + "_excess"], r["rounds"], a) for r in sub
                 for a in ("basic", "advanced", "renyi")]
        v, k, a = min(cands)
        vb, kb, _ = min([c for c in cands if c[2] == "basic"])
        rows.append([eps_total, v, k, a, vb, kb])
    L.append(table(hdr, rows, ["%.1f", "%.5f", "%d", "%s", "%.5f", "%d"]))
    L.append("")
    acc = res["accumulated_example"]
    L.append("   Accumulated budget during a run at eps/round = %.2f (the curve a practitioner"
             % acc["eps_per_round"])
    L.append("   watches; delta = %g):" % s["delta"])
    hdr = ["round", "basic", "advanced", "Renyi (optimised order)"]
    rows = [[k, acc["basic"][k - 1], acc["advanced"][k - 1], acc["renyi"][k - 1]]
            for k in (1, 2, 5, 10, 25, 50, 100, 200)]
    L.append(table(hdr, rows, ["%d", "%.3f", "%.3f", "%.3f"]))
    L.append("")
    L.append("   Caveat on the comparison: basic composition certifies *pure* eps-DP, while the")
    L.append("   advanced and Renyi rows certify (eps, delta)-DP with delta = %g.  They are"
             % s["delta"])
    L.append("   therefore not the same guarantee, and a run that is only feasible under the")
    L.append("   advanced accounting has bought its extra rounds with that delta.")
    L.append("")
    ks = list(range(1, acc["rounds"] + 1))
    L.append(ascii_plot(
        [("basic", "b", ks, acc["basic"]),
         ("advanced", "a", ks, acc["advanced"]),
         ("Renyi", "r", ks, acc["renyi"])],
        xlabel="round", ylabel="accumulated eps",
        title="   accumulated privacy budget against the round index"))
    return "\n".join(L)


def main():
    res = run()
    print(report(res))
    return res


if __name__ == "__main__":
    main()
