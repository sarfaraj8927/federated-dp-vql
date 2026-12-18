#!/usr/bin/env python3
"""Step-0 sanity checks for N2 (client-level lower bound), stdlib only.

WARNING (repo hazard): this script writes ONLY experiments/results_client_level.json.
It never touches results_v2.json / REPORT.txt (run_all.py overwrites those).

Checks:
 1. Closed form for E[#parties whose block differs] under the paper's hard family:
      i.i.d. records:  m * (1 - (1 - gamma/T)^b)         (b = n/m records per party)
      correlated:      m * gamma / T                     (one super-record per party)
    verified by Monte Carlo simulation of the maximal per-record coupling.
 2. Optimized Assouad-style lower-bound functions B(gamma) for record DP,
    client DP (i.i.d.), and client DP (correlated), over a gamma grid.
    B(gamma) = (gamma/2) * max(0, 1 - eps * E[differing units]),
    with units = records (n) for record DP, parties (differing blocks) for client DP.
"""
import json
import math
import random
import sys
from pathlib import Path

rng = random.Random(20261218)


def bound(gamma, eps, expected_units):
    return 0.5 * gamma * max(0.0, 1.0 - eps * expected_units)


def opt_bound(T, eps, expected_fn, lo=1e-6, hi=1.0, steps=20000):
    best = (0.0, None)
    for i in range(steps + 1):
        g = lo + (hi - lo) * i / steps
        v = bound(g, eps, expected_fn(g))
        if v > best[0]:
            best = (v, g)
    return best


def mc_party_differ_prob(T, gamma, b, trials=40000):
    """Monte Carlo: P(one party block differs) under maximal per-record coupling.

    Per record: gate uniform in [T]; with prob 1/T gate == flipped coordinate,
    then labels couple to differ with prob gamma; otherwise records equal.
    So per-record differ prob = gamma/T, block differ prob = 1-(1-gamma/T)^b.
    """
    hits = 0
    for _ in range(trials):
        differ = False
        for _ in range(b):
            # direct simulation of the coupled label pair for the flipped gate:
            if rng.random() < 1.0 / T:
                # labels: Bern((1+gamma)/2) vs Bern((1-gamma)/2); maximal coupling
                u = rng.random()
                y1 = 1 if u < (1 + gamma) / 2 else 0
                y2 = 1 if u < (1 - gamma) / 2 else 0
                if y1 != y2:
                    differ = True
                    break
        hits += differ
    return hits / trials


def main():
    out = {"scenarios": [], "monte_carlo": []}

    # --- Monte Carlo check of the block-differ formula ---
    for (T, gamma, b) in [(8, 0.4, 1), (8, 0.4, 10), (8, 0.4, 50), (40, 0.2, 100)]:
        formula = 1 - (1 - gamma / T) ** b
        mc = mc_party_differ_prob(T, gamma, b)
        out["monte_carlo"].append(
            {"T": T, "gamma": gamma, "b": b, "formula": formula, "monte_carlo": mc,
             "abs_err": abs(formula - mc)})
        print(f"MC T={T} gamma={gamma} b={b}: formula={formula:.4f} mc={mc:.4f}")

    # --- Optimized bounds in representative regimes ---
    scenarios = [
        # name, T, n, m, eps
        ("A big blocks, strong client privacy", 8, 100000, 10, 0.01),
        ("B many parties, eps=1", 8, 10000, 100, 1.0),
        ("C many gates, small blocks", 100, 10000, 100, 0.1),
        ("D correlated check m=100", 8, 10000, 100, 1.0),
    ]
    for name, T, n, m, eps in scenarios:
        assert n % m == 0
        b = n // m
        rec = opt_bound(T, eps, lambda g: n * g / T)
        iid = opt_bound(T, eps, lambda g: m * (1 - (1 - g / T) ** b))
        cor = opt_bound(T, eps, lambda g: m * g / T)
        explicit_rec = T / (8 * eps * n) if T <= 2 * eps * n else None
        explicit_cor = T / (8 * eps * m) if T <= 2 * eps * m else None
        gamma1_iid = bound(1.0, eps, m * (1 - (1 - 1.0 / T) ** b)) if T >= 1 else None
        row = {
            "name": name, "T": T, "n": n, "m": m, "b": b, "eps": eps,
            "record_opt": rec, "client_iid_opt": iid, "client_corr_opt": cor,
            "explicit_record_T_over_8epsn": explicit_rec,
            "explicit_corr_T_over_8epsm": explicit_cor,
            "client_iid_at_gamma1": gamma1_iid,
        }
        out["scenarios"].append(row)
        print(f"\n{name}: T={T} n={n} m={m} b={b} eps={eps}")
        print(f"  record DP   opt={rec[0]:.4f} at gamma={rec[1]:.4f}  (explicit T/(8epsn)={explicit_rec})")
        print(f"  client iid  opt={iid[0]:.4f} at gamma={iid[1]:.4f}  (gamma=1 value={gamma1_iid:.4f})")
        print(f"  client corr opt={cor[0]:.4f} at gamma={cor[1]:.4f}  (explicit T/(8epsm)={explicit_cor})")

    path = Path(__file__).with_name("results_client_level.json")
    path.write_text(json.dumps(out, indent=2))
    print(f"\nwrote {path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
