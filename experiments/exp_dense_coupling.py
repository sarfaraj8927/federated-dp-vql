"""Coupling scaling for the sparse and dense hard families (item 2, week 1).

The approximate-DP lower bound in the manuscript rests on a two-point coupling.  If `p` is the
probability that one record's label differs under two neighbouring patterns `w`, `w'`, then the
expected Hamming distance over `n` records is `n p`, and the Assouad step gives

    excess  >=  (gamma / 2) * (1 - epsilon * n * p).

Optimising in `gamma` gives `gamma* = 1 / (2 epsilon n p)` and excess `1 / (8 epsilon n p)`.  So the
privacy term is `(1/p) / (epsilon n)`, and its exponent in `T` is minus the exponent of `p` in `T`.

Two families:

* sparse (`QML.hardDist`): a record is one gate index `k` plus a tilted label, so flipping `w_k`
  changes the record only when the record picks `k`: `p = gamma / T`, hence `T/(eps n)`.
* dense: a record carries a feature `x` with all `T` entries non-zero.  With `x` uniform on
  `{+-1/sqrt(T)}^T`, `w` uniform on `{+-1/sqrt(T)}^T`, and label `sign(<w, x>)`, flipping one
  coordinate of `w` shifts `<w, x>` by `2/T`, while `<w, x>` has standard deviation `1/sqrt(T)`.
  The sign therefore changes with probability `Theta(1/sqrt(T))`, i.e. `p = Theta(gamma/sqrt(T))`,
  hence `sqrt(T)/(eps n)`.

The dense probability is computed exactly from the binomial law of `m = #{k : x_k = +1/sqrt(T)}`,
with no floating-point tie handling and no Monte Carlo.  The script checks the two exponents; it
does *not* check the risk normalisation, which is the open step recorded in
`docs/DENSE_EPS_DELTA.md`.

    python3 experiments/exp_dense_coupling.py
"""

import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
GAMMA = 0.1


def sparse_prob(T, gamma=GAMMA):
    """P(label differs) for one record under a one-coordinate flip of the pattern."""
    return gamma / T


def dense_prob(T, gamma=GAMMA):
    """Exact P(label differs) for the dense sign family.

    With `w_k = 1/sqrt(T)`, `s = <w, x> = (2m - T)/T` where `m ~ Binomial(T, 1/2)` is the number of
    `+1/sqrt(T)` entries of `x`.  Flipping `w_0` shifts `s` by `-2/T` when `x_0 = +1/sqrt(T)`
    (probability `m/T`) and by `+2/T` otherwise.  The sign changes exactly in the four lattice
    cases below.
    """
    total = 0.0
    scale = math.ldexp(1.0, -T)
    for m in range(T + 1):
        d = 2 * m - T
        pmf = math.comb(T, m) * scale
        if d in (1, 2):
            total += pmf * (m / T)
        if d in (-2, -1):
            total += pmf * ((T - m) / T)
    return gamma * total


def fit_exponent(Ts, vals):
    x = [math.log(T) for T in Ts]
    y = [math.log(v) for v in vals]
    mx = sum(x) / len(x)
    my = sum(y) / len(y)
    num = sum((a - mx) * (b - my) for a, b in zip(x, y))
    den = sum((a - mx) ** 2 for a in x)
    return num / den


def run():
    Ts = [4, 8, 16, 32, 64, 128, 256, 512, 1024]
    rows = []
    for T in Ts:
        ps = sparse_prob(T)
        pd = dense_prob(T)
        rows.append({
            "T": T,
            "sparse_p": ps,
            "dense_p": pd,
            "sparse_p_times_T_over_gamma": ps * T / GAMMA,
            "dense_p_times_sqrtT_over_gamma": pd * math.sqrt(T) / GAMMA,
        })
    return {"gamma": GAMMA, "rows": rows,
            "sparse_exponent": fit_exponent(Ts, [r["sparse_p"] for r in rows]),
            "dense_exponent": fit_exponent(Ts, [r["dense_p"] for r in rows]),
            "dense_asymptote": 2.0 / math.sqrt(2.0 * math.pi),
            "predicted": {"sparse_exponent": -1.0, "dense_exponent": -0.5}}


def main():
    res = run()
    print(f"gamma = {res['gamma']}; p = P(one record's label differs)")
    print(f"{'T':>6} {'sparse p':>12} {'p*T/gamma':>10} {'dense p':>12} "
          f"{'p*sqrt(T)/gamma':>17}")
    for r in res["rows"]:
        print(f"{r['T']:>6} {r['sparse_p']:>12.4g} "
              f"{r['sparse_p_times_T_over_gamma']:>10.3f} {r['dense_p']:>12.4g} "
              f"{r['dense_p_times_sqrtT_over_gamma']:>17.3f}")
    print()
    print(f"fitted exponent in T: sparse {res['sparse_exponent']:.3f} "
          f"(predicted {res['predicted']['sparse_exponent']}), "
          f"dense {res['dense_exponent']:.3f} "
          f"(predicted {res['predicted']['dense_exponent']})")
    print(f"dense asymptote for p*sqrt(T)/gamma: "
          f"{res['dense_asymptote']:.3f} (2/sqrt(2*pi))")
    print("implied privacy term (1/p)/(eps n): T/(eps n) vs sqrt(T)/(eps n)")
    json.dump(res, open(os.path.join(HERE, "dense_coupling.json"), "w"), indent=1)
    return 0


if __name__ == "__main__":
    sys.exit(main())
