"""Independent float recomputation of every proved numeric instance in the claim map.

This is the adapted Phase-1 sanity gate of ``docs/RIGOR_AUDIT.md``: before trusting a
Lean numeric instance, recompute its statement here in plain floating point and check
the same inequality. It proves nothing -- the Lean theorems in ``VERIFICATION.md``
(axioms-audited in CI) are the proofs -- but it catches transcription drift between
the Lean statement, the manuscript prose, and the Python experiment scripts, which
is exactly the failure mode a hand-maintained constants table suffers from.

Each check transcribes one Lean theorem statement at its proved instance:

* ``excess_risk_bound_nonvacuous`` (``QML.Numerics``), at ``L = B = 1``;
* ``shotCount_design_numeric`` / ``testSetSize_design_numeric``
  (``QML.SimulationDesign``);
* ``hardware_shot_budget_numeric`` / ``hardware_testSetSize_numeric``
  (``QML.HardwareBudget``);
* ``advanced_composition_numeric`` / ``..._regime_numeric``
  (``QML.DP.CompositionNumerics``);
* client-level saturation value ``(gamma/2)(1 - eps*m)`` at ``gamma = 1``
  (``QML.vqc_client_private_iid_minimax_saturating``);
* federated free-privacy threshold ``N <= eps*mu*n`` implying
  ``N log(1 + Delta/mu) <= eps`` (``QML.DP.shotNoise_free_privacy_federated``);
* exact endpoint pair loss for two binomial laws (enumeration vs. closed form,
  the finite-``N`` fact behind ``QML.DP.shotMechanism_privacy_exact``);
* lower-bound regime boundaries ``T = 2 eps n`` / ``T = 4n`` from the manuscript
  provisos (constants evaluated, no proof attempted).

    python3 experiments/check_instances.py

Exit code 0 iff every recomputed inequality holds. Standard library only.
"""

import math
import random
import sys


def log40_le(total_points_times_t2_rhs):
    """log(2/delta) <= 2 * M * t^2 at delta = 1/20, for precomputed RHS factor."""
    return math.log(40.0) <= total_points_times_t2_rhs


def excess_bound(T, n, m, delta, eps, beta):
    """Left-hand side of QML.excess_risk_bound_nonvacuous at L = B = 1 (verbatim shape)."""
    grid = float((2 * m + 1) ** T)
    term_stat = 2.0 * math.sqrt(math.log(2.0 * grid / delta) / (2.0 * n))
    term_disc = 5.0 * T / m
    term_priv = 2.0 * math.log(grid / beta) / (eps * n)
    return term_stat + term_disc + term_priv + 1.0 / n


def advanced_composition_value(eps, K, delta):
    """eps*sqrt(2 K log(1/delta)) + (3/2) K eps^2 (QML.DP.advanced_composition_sqrt form)."""
    return eps * math.sqrt(2.0 * K * math.log(1.0 / delta)) + 1.5 * K * eps * eps


def endpoint_pair_loss_closed(n, p, q):
    return max(abs(n * math.log(q / p)), abs(n * math.log((1.0 - q) / (1.0 - p))))


def endpoint_pair_loss_enum(n, p, q):
    return max(
        abs(k * math.log(q / p) + (n - k) * math.log((1.0 - q) / (1.0 - p)))
        for k in range(n + 1)
    )


def run_checks():
    rows = []  # (name, detail, ok)

    def record(name, ok, detail):
        rows.append((name, bool(ok), detail))

    # 1. End-to-end bound non-vacuous at the proved instance (T=10, n=m=10^6,
    #    delta=1/20, eps=1, beta=10^-6): LHS <= 1/20.
    lhs = excess_bound(T=10, n=1_000_000, m=1_000_000, delta=1 / 20, eps=1.0, beta=1e-6)
    record("excess_risk_bound_nonvacuous", lhs <= 1 / 20,
           f"LHS={lhs:.6f} <= 0.05")

    # 2-5. Design-rule numeric instances: log(2/delta) <= 2 * (points) * t^2.
    record("shotCount_design_numeric", log40_le(2 * (1000 * 20) * (1 / 100) ** 2),
           f"log40={math.log(40):.6f} <= {2 * (1000 * 20) * (1 / 100) ** 2:.6f}")
    record("testSetSize_design_numeric", log40_le(2 * 20000 * (1 / 100) ** 2),
           f"log40={math.log(40):.6f} <= {2 * 20000 * (1 / 100) ** 2:.6f}")
    record("hardware_shot_budget_numeric", log40_le(2 * (500 * 10) * (1 / 50) ** 2),
           f"log40={math.log(40):.6f} <= {2 * (500 * 10) * (1 / 50) ** 2:.6f}")
    record("hardware_testSetSize_numeric", log40_le(2 * 5000 * (1 / 50) ** 2),
           f"log40={math.log(40):.6f} <= {2 * 5000 * (1 / 50) ** 2:.6f}")

    # 6. Advanced composition at K=100, eps=1/20, delta=10^-5: value <= 3 < K*eps=5,
    #    and the regime hypothesis eps*sqrt(K) <= sqrt(2 log(1/delta)).
    eps, K, delta = 1 / 20, 100, 1e-5
    val = advanced_composition_value(eps, K, delta)
    record("advanced_composition_numeric", val <= 3 and 3 < K * eps,
           f"value={val:.6f} <= 3 < {K * eps:.6f}")
    record("advanced_composition_regime_numeric",
           eps * math.sqrt(K) <= math.sqrt(2 * math.log(1.0 / delta)),
           f"{eps * math.sqrt(K):.6f} <= {math.sqrt(2 * math.log(1.0 / delta)):.6f}")

    # 7. Client saturation value (gamma/2)(1 - eps*m) at gamma=1: equals 1/2 at
    #    eps*m=0, decreases linearly, stays in [0, 1/2] on eps*m in [0,1].
    sat_ok = True
    for eps_m in (0.0, 0.1, 0.5, 0.9, 1.0):
        v = 0.5 * (1.0 - eps_m)
        sat_ok = sat_ok and (0.0 <= v <= 0.5)
    record("client_saturation_value_range", sat_ok,
           "0.5*(1-eps*m) in [0, 0.5] for eps*m in [0,1]; 0.45 at eps*m=0.1")

    # 8. Free-privacy threshold: N <= eps*mu*n  =>  N*log(1+Delta/mu) <= eps,
    #    Delta=1/n. Boundary and interior points; also one N above threshold
    #    where the bound exceeds eps (the threshold is not decorative).
    mu, n, eps_t = 0.25, 200, 1.0
    Delta = 1.0 / n
    thr = eps_t * mu * n
    free_ok = all(
        (N * math.log(1.0 + Delta / mu) <= eps_t) for N in (1, 8, 32, int(thr))
    ) and (int(thr) * math.log(1.0 + Delta / mu) > 0.9)
    above = (2 * int(thr)) * math.log(1.0 + Delta / mu)
    record("federated_free_privacy_threshold", free_ok and above > eps_t,
           f"threshold N={thr:.0f}: {thr * math.log(1 + Delta / mu):.6f} <= {eps_t}; "
           f"at 2N: {above:.6f} > {eps_t}")

    # 9. Exact endpoint pair loss: enumeration over k agrees with closed form
    #    (log-likelihood ratio linear in k, maxima at k=0/N).
    rng = random.Random(20261228)
    enum_ok = True
    worst = 0.0
    for _ in range(200):
        N = rng.randint(1, 60)
        p = rng.uniform(0.05, 0.9)
        q = min(0.95, max(0.02, p + rng.uniform(-0.1, 0.1)))
        if abs(p - q) < 1e-9:
            continue
        closed = endpoint_pair_loss_closed(N, p, q)
        enum = endpoint_pair_loss_enum(N, p, q)
        worst = max(worst, abs(closed - enum))
        enum_ok = enum_ok and abs(closed - enum) <= 1e-9 * max(1.0, closed)
    record("binomial_endpoint_loss_exact", enum_ok,
           f"max |closed-enumerated| over sampled (N,p,q): {worst:.3e}")

    # 10. Lower-bound provisos at their boundaries stay on the trivial-risk scale
    #     (constants only; the bounds themselves are Lean theorems).
    #     Private: T/(8 eps n) at T = 2 eps n  ->  1/4.
    #     Statistical: (3/40) sqrt(T/n) at T = 4n -> 3/20.
    #     Approximate: T/(24 eps n) at T = 6 eps n -> 1/4.
    priv_bnd = 1 / 4
    stat_bnd = (3 / 40) * math.sqrt(4)
    approx_bnd = 1 / 4
    record("lower_bound_regime_boundaries",
           priv_bnd <= 0.5 and stat_bnd <= 0.5 and approx_bnd <= 0.5,
           f"T/(8epsn)|boundary={priv_bnd:.4f}, (3/40)sqrt(T/n)|boundary={stat_bnd:.4f}, "
           f"T/(24epsn)|boundary={approx_bnd:.4f}, all <= 1/2")

    return rows


def main():
    rows = run_checks()
    failed = 0
    for name, ok, detail in rows:
        print(f"{'PASS' if ok else 'FAIL'}  {name}: {detail}")
        if not ok:
            failed += 1
    print(f"{len(rows) - failed}/{len(rows)} concrete-instance recomputations hold")
    print("note: float recomputation only; the proofs are the Lean theorems (CI-audited)")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
