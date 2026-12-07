"""The shot-budget frontier: privacy priced in shots rather than in samples.

The manuscript's privacy term is written ``T/(eps n)``.  When the epsilon comes from measurement
shot noise, the composed budget is a function of the *total number of shots* ``S = M N`` and
nothing else, because basic composition over ``M`` releases of ``N`` shots gives

    eps_total = M * N * log(1 + 1/(mu n)) = S * log(1 + 1/(mu n)).

Substituting this into the proved lower bound ``T/(8 eps n)`` turns the sample-based statement into
a shot-based one,

    excess >= T / (8 n S log(1 + 1/(mu n)))  >=  T mu / (8 S),

which is independent of ``n``.  This script tabulates the frontier: for a target privacy budget,
the largest total shot count that fits, the excess risk that the lower bound then forces, and how
tight the closed-form shot budget is against the exact binomial privacy loss.

    python3 experiments/exp_shot_frontier.py            # table + experiments/shot_frontier.json
"""

import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from exp_shot_privacy import worst_privacy_loss          # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))

MU = 0.25
T = 40
N_PER_RELEASE_GRID = [10, 50, 100, 500, 1000]


def shot_budget(n, eps):
    """Largest total shot count ``S`` that is still ``eps``-DP, and the closed form."""
    log_factor = math.log1p(1.0 / (MU * n))
    s_formula = eps / log_factor
    # the Lean free-privacy threshold, S <= eps mu n, is the first-order form of the same bound
    s_simple = eps * MU * n
    return s_formula, s_simple, log_factor


def excess_lower(n, eps):
    """`T/(8 eps n)`, the proved privacy lower bound."""
    return T / (8.0 * eps * n)


def frontier(ns, epsilons, releases):
    rows = []
    for n in ns:
        for eps in epsilons:
            s_formula, s_simple, log_factor = shot_budget(n, eps)
            per_release = s_formula / releases
            lower = excess_lower(n, eps)
            lower_shot = T * MU / (8.0 * s_formula)
            rows.append({
                "n": n,
                "epsilon": eps,
                "log_factor": log_factor,
                "total_shots": s_formula,
                "free_threshold_shots": s_simple,
                "shots_per_release": per_release,
                "releases": releases,
                "excess_lower_bound": lower,
                "excess_lower_bound_shot_form": lower_shot,
                "statistical_term": math.sqrt(T / n),
            })
    return rows


def tightness(n):
    """Exact binomial privacy loss against the closed form `N log(1 + 1/(mu n))`."""
    out = []
    for N in N_PER_RELEASE_GRID:
        exact = worst_privacy_loss(N, MU, 1.0 / n)
        bound = N * math.log1p(1.0 / (MU * n))
        out.append({"n": n, "shots": N, "exact": exact, "bound": bound,
                    "ratio": exact / bound})
    return out


def fmt(x):
    if x >= 100:
        return f"{x:,.0f}"
    if x >= 1:
        return f"{x:.2f}"
    return f"{x:.3g}"


def main():
    ns = [200, 1000, 10_000, 100_000]
    epsilons = [0.1, 1.0, 10.0]
    releases = 2 * T * 100            # 2 parameter-shift evaluations per gate, 100 rounds

    rows = frontier(ns, epsilons, releases)
    checks = [c for n in (200, 1000) for c in tightness(n)]

    lines = []
    lines.append("Shot-budget frontier (T = %d, mu = %.2f, %d releases per run)"
                 % (T, MU, releases))
    lines.append("")
    hdr = ["n", "eps", "max total shots", "shots/release", "excess >= T/(8 eps n)",
           "shot form T mu/(8S)", "statistical sqrt(T/n)"]
    widths = [8, 5, 16, 14, 22, 20, 20]
    lines.append("".join(h.ljust(w) for h, w in zip(hdr, widths)))
    for r in rows:
        lines.append("".join(fmt(v).ljust(w) for v, w in zip(
            [r["n"], r["epsilon"], r["total_shots"], r["shots_per_release"],
             r["excess_lower_bound"], r["excess_lower_bound_shot_form"],
             r["statistical_term"]], widths)))
    lines.append("")
    lines.append("Closed form vs exact binomial privacy loss, per release")
    lines.append("")
    hdr2 = ["n", "N", "exact eps", "N log(1+1/(mu n))", "ratio"]
    w2 = [8, 6, 12, 20, 8]
    lines.append("".join(h.ljust(w) for h, w in zip(hdr2, w2)))
    for c in checks:
        lines.append("".join(fmt(v).ljust(w) for v, w in zip(
            [c["n"], c["shots"], c["exact"], c["bound"], c["ratio"]], w2)))

    text = "\n".join(lines)
    print(text)
    json.dump({"settings": {"T": T, "mu": MU, "releases": releases},
               "frontier": rows, "tightness": checks},
              open(os.path.join(HERE, "shot_frontier.json"), "w"), indent=1)
    return 0


if __name__ == "__main__":
    sys.exit(main())
