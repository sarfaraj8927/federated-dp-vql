"""Week-1 computation for the dense (eps,delta) question (docs/DENSE_EPS_DELTA.md).

Family (route (a) of the audit): one-qubit data re-uploading with all rotations about
the Y axis, so the measured expectation of the X observable is sin(<theta, x>/sqrt(T))
for x in {+-1}^T uniform, theta in [-1,1]^T.  (The Z observable would give cos, an even
function of x, hence population risk identically 1/2 against signed labels: the odd
observable is essential.)  Patterns w in {+-1}^T; the label is sign(<w, x>) with
probability (1+gamma)/2 and flipped otherwise, so E[y|x] = gamma * sign(s) with
s = <w, x>/T.  By symmetry fix w = (+1,...,+1); write r_k = w_k x_k (Rademacher) and
S = sum r_k, so s = S/T and sqrt(T) s has the usual CLT scaling.

Computed exactly from the binomial law (no Monte Carlo) for each T:
  p_T   one-record label-disagreement probability at gamma=1 (exp_dense_coupling),
  m_T   per-coordinate label correlation E[sign(s) r_1],
  G_T   endpoint gap E[sign(s) sin(sqrt(T) s)] and its maximum over the scale c in
        E[sign(s) sin(c sqrt(T) s)] (theta = c w),
  D_T   per-coordinate output separation E|sin(sqrt(T) s) - sin(sqrt(T) s')| for a
        one-coordinate pattern flip s'.

    python3 experiments/exp_dense_risk.py
"""

import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp_dense_coupling as dc  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))


def sign(v):
    return 1.0 if v >= 0 else -1.0


def dist_S(T):
    """[(S, prob)] for S = sum of T Rademachers."""
    scale = math.ldexp(1.0, -T)
    return [(2 * m - T, math.comb(T, m) * scale) for m in range(T + 1)]


def quantities(T):
    dist = dist_S(T)
    sqrtT = math.sqrt(T)
    # m_T = E[sign(s) r_1]; condition on r_1, rest ~ sum of T-1 Rademachers
    scale = math.ldexp(1.0, -(T - 1))
    mT = 0.0
    for r1 in (1, -1):
        inner = 0.0
        for j in range(T):
            rest = 2 * j - (T - 1)
            S = r1 + rest
            inner += math.comb(T - 1, j) * scale * sign(S / T)
        mT += 0.5 * r1 * inner
    # endpoint gaps
    def G(c):
        return sum(p * sign(S / T) * math.sin(c * sqrtT * (S / T)) for S, p in dist)
    cs = [i / 20 for i in range(21)]
    vals = [(G(c), c) for c in cs]
    gstar, cstar = max(vals)
    g1 = G(1.0)
    # per-coordinate output separation at theta = w
    DT = 0.0
    for r1 in (1, -1):
        inner = 0.0
        for j in range(T):
            rest = 2 * j - (T - 1)
            s = (r1 + rest) / T
            sp = (rest - r1) / T
            inner += math.comb(T - 1, j) * scale * abs(
                math.sin(sqrtT * s) - math.sin(sqrtT * sp))
        DT += 0.5 * inner
    return {
        "T": T,
        "p_times_sqrtT": dc.dense_prob(T, 1.0) * sqrtT,
        "m_times_sqrtT": mT * sqrtT,
        "D_times_sqrtT": DT * sqrtT,
        "G_at_c1": g1,
        "c_star": cstar,
        "G_star": gstar,
    }


def run():
    Ts = [4, 8, 16, 32, 64, 128, 256]
    rows = [quantities(T) for T in Ts]
    fits = {
        "p_exponent": dc.fit_exponent(Ts, [dc.dense_prob(T, 1.0) for T in Ts]),
        "m_exponent": dc.fit_exponent(Ts, [r["m_times_sqrtT"] / math.sqrt(T) for T, r in zip(Ts, rows)]),
        "D_exponent": dc.fit_exponent(Ts, [r["D_times_sqrtT"] / math.sqrt(T) for T, r in zip(Ts, rows)]),
        "G1_exponent": dc.fit_exponent(Ts, [r["G_at_c1"] for r in rows]),
    }
    return {"rows": rows, "fits": fits,
            "notes": "sign(0)=+1; p from exp_dense_coupling (its tie convention differs by O(1/T))"}


def main():
    res = run()
    print(f"{'T':>5} {'p*sqrtT':>9} {'m*sqrtT':>9} {'D*sqrtT':>9} {'G(1)':>8} {'c*':>5} {'G*':>8}")
    for r in res["rows"]:
        print(f"{r['T']:>5} {r['p_times_sqrtT']:>9.3f} {r['m_times_sqrtT']:>9.3f} "
              f"{r['D_times_sqrtT']:>9.3f} {r['G_at_c1']:>8.3f} {r['c_star']:>5.2f} {r['G_star']:>8.3f}")
    print("\nfitted exponents (expected: p,m,D ~ T^-1/2; G ~ T^0):")
    for k, v in res["fits"].items():
        print(f"  {k}: {v:.3f}")
    json.dump(res, open(os.path.join(HERE, "dense_risk.json"), "w"), indent=1)
    return 0


if __name__ == "__main__":
    sys.exit(main())
