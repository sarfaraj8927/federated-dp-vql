"""Rate comparison for the one-release shadow mechanism (item 1A, option 2).

A shadow release is `M` one-shot snapshots in random Pauli bases.  With per-shot privacy loss
`L = log(1 + 1/(mu n))`, basic composition gives `eps = M L`, so a budget `eps` buys
`M = eps / L ~ eps mu n` snapshots.  Shadow estimation error for a bounded observable is
`O(1/sqrt(M))`, hence an excess-risk term `~ sqrt(T/(eps mu n))`.

The paper's additive mechanism costs `T/(eps n)` instead.  This script tabulates the two, and the
ratio, so the crossover is explicit: shadows are preferable only when
`sqrt(T/(eps mu n)) < T/(eps n)`, i.e. `n < T/(eps mu)` -- which is exactly the regime where the
additive bound exceeds 1 and is vacuous.

    python3 experiments/exp_shadow_rate.py
"""

import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
T = 40
MU = 0.25


def additive(n, eps):
    """The proved privacy lower bound `T/(8 eps n)`."""
    return T / (8.0 * eps * n)


def shadow(n, eps):
    """Shadow estimation error at `M = eps mu n` snapshots, up to the constant."""
    return math.sqrt(T / (eps * MU * n))


def crossover(eps):
    """Sample size above which the additive rate is the smaller of the two."""
    return T / (eps * MU)


def main():
    ns = [100, 1_000, 10_000, 1_000_000]
    epsilons = [0.1, 1.0, 10.0]
    rows = []
    for n in ns:
        for eps in epsilons:
            a, s = additive(n, eps), shadow(n, eps)
            rows.append({"n": n, "epsilon": eps, "additive": a, "shadow": s,
                         "shadow_over_additive": s / a,
                         "additive_is_vacuous": a > 1.0})
    print(f"T = {T}, mu = {MU}")
    print(f"{'n':>8} {'eps':>5} {'T/(8 eps n)':>14} {'sqrt(T/(eps mu n))':>20} "
          f"{'shadow/additive':>16}")
    for r in rows:
        print(f"{r['n']:>8} {r['epsilon']:>5} {r['additive']:>14.4g} "
              f"{r['shadow']:>20.4g} {r['shadow_over_additive']:>16.1f}")
    print("\ncrossover n = T/(eps mu), above which the additive bound is smaller:")
    for eps in epsilons:
        print(f"  eps = {eps:<5} n = {crossover(eps):,.0f}")
    json.dump({"T": T, "mu": MU, "rows": rows,
               "crossover": {str(e): crossover(e) for e in epsilons}},
              open(os.path.join(HERE, "shadow_rate.json"), "w"), indent=1)
    return 0


if __name__ == "__main__":
    sys.exit(main())
