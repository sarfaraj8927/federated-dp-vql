"""Experiment 1: the two-sided rate, measured.

The headline claim of the paper is that the excess population risk of federated private training
of the explicit variational class obeys

    O~(sqrt(T/n)) + O~(T/(eps n))          upper bound, `QML.federated_private_excess_risk`
    >= T / (8 eps n)                       lower bound, `QML.vqc_private_iid_minimax_explicit`
    >= (3/40) sqrt(T/n)                    lower bound, `QML.vqc_statistical_iid_minimax_explicit`

on one and the same hypothesis class and one and the same family of distributions.  This script
measures it.

What is measured.  Both lower bounds are *minimax* statements: they say that for every learner
there is a member of the family on which it does badly.  The corresponding measured quantity is
therefore, for each `(T, n, eps)` and each learner, the worst case over the family:

    worst(T, n, eps) = max over gamma in the swept grid of  E[ excess population risk ],

with the hidden pattern `w` and the sample redrawn on every repetition.  The margins swept are
multiples of the reference margin `max(T/(2 eps n), sqrt(T/n)/4)` -- the two margins at which the
two lower bounds are proved -- capped at `gamma = 1`.

Four learners, all `eps`-differentially private by a theorem in the development, plus a
non-private baseline:

    expmech        the exponential mechanism `QML.privateERM` -- the algorithm the upper bound
                   is proved for, sampled exactly (its Gibbs measure factorizes on this family);
    dpsgd          DP-SGD with exact parameter-shift gradients and Laplace noise;
    output_pert    output perturbation (Laplace on the per-gate sufficient statistics);
    rr_majority    randomized response on the per-gate majority vote;
    nonprivate_erm the empirical risk minimiser, `eps = infinity`.

Three outputs:
  A. the sandwich table -- measured worst case against both lower bounds and the upper bound;
  B. the privacy crossover -- excess risk against `1/(eps n)` at fixed `T, n`, with the fitted
     log-log exponent (predicted: 1);
  C. the statistical crossover -- excess risk against `sqrt(T/n)` at large `eps`, with the fitted
     log-log exponent (predicted: 1).
"""

import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import hardfamily as H                                       # noqa: E402
from fitting import loglog_fit                               # noqa: E402
from plotting import ascii_plot, table                       # noqa: E402

PI = math.pi


def margin_privacy(T, n, eps):
    """`gamma* = T/(2 eps n)`, the margin at which `QML.vqc_private_iid_minimax` is optimised."""
    return min(1.0, T / (2.0 * eps * n))


def margin_statistical(T, n):
    """`gamma = sqrt(T/n)/4`, the margin of `QML.vqc_statistical_iid_minimax_explicit`."""
    return min(1.0, math.sqrt(T / n) / 4.0)


def margin_grid(T, n, eps, multipliers=(0.25, 0.5, 1.0, 2.0, 4.0, 8.0)):
    """Margins at which the family is probed: multiples of *both* reference margins, so that
    the two margins the theorems single out are themselves grid points."""
    refs = (margin_privacy(T, n, eps), margin_statistical(T, n))
    return sorted({min(1.0, c * r) for c in multipliers for r in refs})


def sweep(T, n, epsilons, learners, reps, seed, gammas=None, rounds=30, grid_m=None):
    """Mean excess risk for every (learner, eps, gamma), sharing one sample across releases."""
    rng = random.Random(seed)
    gset = gammas
    if gset is None:
        gset = sorted({g for e in epsilons for g in margin_grid(T, n, e)})
    acc = {}
    for gamma in gset:
        for _ in range(reps):
            w = [rng.random() < 0.5 for _ in range(T)]
            counts, tally = H.sample_hard(T, n, gamma, w, rng)
            for eps in epsilons:
                for name in learners:
                    theta = H.release(name, counts, tally, T, n, gamma, eps, rng,
                                      rounds=rounds, grid_m=grid_m)
                    key = (name, eps, gamma)
                    v = H.excess_risk(theta, w, gamma)
                    s = acc.setdefault(key, [0.0, 0.0, 0])
                    s[0] += v
                    s[1] += v * v
                    s[2] += 1
    out = {}
    for key, (s1, s2, cnt) in acc.items():
        m = s1 / cnt
        var = max(s2 / cnt - m * m, 0.0) * cnt / max(cnt - 1, 1)
        out[key] = (m, math.sqrt(var / cnt))
    return out, gset


def worst_case(res, name, eps, gammas):
    """max over the swept margins of the measured mean, and the margin attaining it."""
    best, bg, bse = -1.0, None, 0.0
    for g in gammas:
        m, se = res.get((name, eps, g), (None, None))
        if m is not None and m > best:
            best, bg, bse = m, g, se
    return best, bg, bse


# ---------------------------------------------------------------------------
# A. the sandwich
# ---------------------------------------------------------------------------


def part_a(reps=120, seed=1001):
    T = 8
    rows = []
    plots = {}
    for n in (500, 1000, 2000, 4000):
        eps_list = (0.05, 0.1, 0.2, 0.5, 1.0, 2.0, 5.0, 10.0)
        res, gset = sweep(T, n, eps_list, H.LEARNERS, reps, seed + n)
        for eps in eps_list:
            gp, gs = margin_privacy(T, n, eps), margin_statistical(T, n)
            entry = {"T": T, "n": n, "eps": eps,
                     "lower_privacy": H.lower_bound_privacy(T, n, eps),
                     "lower_statistical": H.lower_bound_statistical(T, n),
                     "lower_combined": H.lower_bound_combined(T, n, eps),
                     "upper_explicit": H.upper_bound_explicit(T, n, eps),
                     "margin_privacy": gp, "margin_statistical": gs,
                     "learners": {}}
            for name in H.LEARNERS:
                m, g, se = worst_case(res, name, eps, gset)
                entry["learners"][name] = {
                    "worst_excess": m, "at_margin": g, "stderr": se,
                    "at_margin_privacy": res[(name, eps, gp)][0],
                    "at_margin_statistical": res[(name, eps, gs)][0]}
            rows.append(entry)
        plots[n] = (res, gset)
    return rows, plots


# ---------------------------------------------------------------------------
# B. the privacy crossover: excess risk versus 1/(eps n) at fixed T, n
# ---------------------------------------------------------------------------


def part_b(reps=200, seed=2002):
    T, n = 8, 2000
    eps_list = tuple(round(0.02 * (10 ** (i / 4.0)), 5) for i in range(13))   # 0.02 .. 20
    learners = ("expmech", "output_pert", "rr_majority", "dpsgd")
    res, gset = sweep(T, n, eps_list + (10 ** 6,), learners, reps, seed)
    out = {"T": T, "n": n, "epsilons": eps_list, "series": {}, "fits": {}}
    for name in learners:
        base, _, _ = worst_case(res, name, 10 ** 6, gset)      # the eps -> infinity floor
        xs, ys, ys_raw, ses = [], [], [], []
        for eps in eps_list:
            m, g, se = worst_case(res, name, eps, gset)
            xs.append(1.0 / (eps * n))
            ys.append(max(m - base, 0.0))
            ys_raw.append(m)
            ses.append(se)
        out["series"][name] = {"inv_eps_n": xs, "excess": ys_raw,
                               "privacy_attributable": ys, "stderr": ses,
                               "nonprivate_floor": base}
        # fit only where the privacy term dominates: measured at least 50% above the floor
        sel = [(x, y) for x, y, r in zip(xs, ys, ys_raw) if r > 1.5 * base and y > 0]
        if len(sel) >= 3:
            out["fits"][name] = loglog_fit([p[0] for p in sel], [p[1] for p in sel])
            out["fits"][name]["n_points_in_regime"] = len(sel)
    out["lower_bound"] = [H.lower_bound_privacy(T, n, e) for e in eps_list]
    out["upper_explicit"] = [H.upper_bound_explicit(T, n, e) for e in eps_list]
    return out


# ---------------------------------------------------------------------------
# C. the statistical crossover: excess risk versus sqrt(T/n) at large eps
# ---------------------------------------------------------------------------


def part_c(reps=200, seed=3003):
    T = 8
    ns = (250, 500, 1000, 2000, 4000, 8000)
    learners = ("expmech", "nonprivate_erm")
    eps_big = 10 ** 6
    series = {name: {"sqrt_T_over_n": [], "excess": [], "stderr": []} for name in learners}
    for n in ns:
        res, gset = sweep(T, n, (eps_big,), learners, reps, seed + n)
        for name in learners:
            m, g, se = worst_case(res, name, eps_big, gset)
            series[name]["sqrt_T_over_n"].append(math.sqrt(T / n))
            series[name]["excess"].append(m)
            series[name]["stderr"].append(se)
    fits = {name: loglog_fit(series[name]["sqrt_T_over_n"], series[name]["excess"])
            for name in learners}
    return {"T": T, "ns": ns, "series": series, "fits": fits,
            "lower_bound": [H.lower_bound_statistical(T, n) for n in ns]}


# ---------------------------------------------------------------------------


def report(results):
    L = []
    a, b, c = results["A"], results["B"], results["C"]
    L.append("A. Sandwich: measured worst case over the family against the proved bounds")
    L.append("   (T = 8; 'worst' = max over the swept margins of the mean excess population risk)")
    L.append("")
    hdr = ["n", "eps", "T/(8 eps n)", "(3/40)sqrt(T/n)", "expmech", "dpsgd", "output_pert",
           "rr_majority", "nonprivate", "upper (explicit)", "sandwiched?"]
    rows = []
    for r in a:
        lw = r["lower_combined"]
        vals = {k: v["worst_excess"] for k, v in r["learners"].items()}
        ok = all(v >= lw - 3e-4 for k, v in vals.items() if k != "nonprivate_erm") and \
            vals["expmech"] <= r["upper_explicit"]
        rows.append([r["n"], r["eps"], r["lower_privacy"], r["lower_statistical"],
                     vals["expmech"], vals["dpsgd"], vals["output_pert"], vals["rr_majority"],
                     vals["nonprivate_erm"], r["upper_explicit"], "yes" if ok else "NO"])
    L.append(table(hdr, rows,
                   ["%d", "%.2f", "%.4f", "%.4f", "%.4f", "%.4f", "%.4f", "%.4f", "%.4f",
                    "%.3f", "%s"]))
    L.append("")
    L.append("A'. The same measurement at the two margins the theorems single out, rather than")
    L.append("    at the worst point of the swept grid (the grid maximum is grid-dependent; these")
    L.append("    two columns are not).  Left block: gamma = T/(2 eps n), the margin of the")
    L.append("    privacy lower bound.  Right block: gamma = sqrt(T/n)/4, the statistical one.")
    L.append("")
    hdr = ["n", "eps", "gamma_priv", "expmech", "output_pert", "rr_majority", "dpsgd",
           "T/(8 eps n)", "gamma_stat", "expmech", "nonprivate", "(3/40)sqrt(T/n)"]
    rows = []
    for r in a:
        lp = r["learners"]
        rows.append([r["n"], r["eps"], r["margin_privacy"],
                     lp["expmech"]["at_margin_privacy"],
                     lp["output_pert"]["at_margin_privacy"],
                     lp["rr_majority"]["at_margin_privacy"],
                     lp["dpsgd"]["at_margin_privacy"],
                     r["lower_privacy"], r["margin_statistical"],
                     lp["expmech"]["at_margin_statistical"],
                     lp["nonprivate_erm"]["at_margin_statistical"],
                     r["lower_statistical"]])
    L.append(table(hdr, rows, ["%d", "%.2f", "%.4f", "%.4f", "%.4f", "%.4f", "%.4f", "%.4f",
                               "%.4f", "%.4f", "%.4f", "%.4f"]))
    L.append("")
    L.append("B. Privacy crossover at T = 8, n = 2000: excess risk versus 1/(eps n)")
    L.append("")
    hdr = ["eps", "1/(eps n)", "T/(8 eps n)", "expmech", "output_pert", "rr_majority", "dpsgd"]
    rows = []
    for i, eps in enumerate(b["epsilons"]):
        rows.append([eps, 1.0 / (eps * b["n"]), b["lower_bound"][i]]
                    + [b["series"][k]["excess"][i]
                       for k in ("expmech", "output_pert", "rr_majority", "dpsgd")])
    L.append(table(hdr, rows, ["%.3f", "%.2e", "%.5f", "%.5f", "%.5f", "%.5f", "%.5f"]))
    L.append("")
    L.append("   fitted log-log exponent of (excess - non-private floor) against 1/(eps n),")
    L.append("   restricted to the privacy-dominated regime; the prediction is 1.")
    hdr = ["learner", "points", "exponent", "std err", "R^2", "proved slope tolerance", "constant"]
    rows = [[k, f["n_points_in_regime"], f["exponent"], f["stderr"], f["r2"],
             f["proved_slope_tolerance"], f["constant"]]
            for k, f in b["fits"].items()]
    L.append(table(hdr, rows, ["%s", "%d", "%.3f", "%.3f", "%.4f", "%.3f", "%.3f"]))
    L.append("")
    L.append(ascii_plot(
        [("lower bound T/(8 eps n)", "-", [1.0 / (e * b["n"]) for e in b["epsilons"]],
          b["lower_bound"])] +
        [(k, mk, b["series"][k]["inv_eps_n"], b["series"][k]["excess"])
         for k, mk in (("expmech", "E"), ("output_pert", "O"), ("rr_majority", "R"),
                       ("dpsgd", "S"))],
        xlabel="1/(eps n)", ylabel="excess population risk",
        title="   measured excess risk versus 1/(eps n)  (T = 8, n = 2000)"))
    L.append("")
    L.append("C. Statistical crossover at eps = 10^6 (effectively non-private): "
             "excess risk versus sqrt(T/n)")
    L.append("")
    hdr = ["n", "sqrt(T/n)", "(3/40)sqrt(T/n)", "expmech", "nonprivate_erm"]
    rows = []
    for i, n in enumerate(c["ns"]):
        rows.append([n, math.sqrt(c["T"] / n), c["lower_bound"][i],
                     c["series"]["expmech"]["excess"][i],
                     c["series"]["nonprivate_erm"]["excess"][i]])
    L.append(table(hdr, rows, ["%d", "%.4f", "%.5f", "%.5f", "%.5f"]))
    L.append("")
    L.append("   fitted log-log exponent against sqrt(T/n); the prediction is 1.")
    hdr = ["learner", "exponent", "std err", "R^2", "proved slope tolerance", "constant"]
    rows = [[k, f["exponent"], f["stderr"], f["r2"], f["proved_slope_tolerance"], f["constant"]]
            for k, f in c["fits"].items()]
    L.append(table(hdr, rows, ["%s", "%.3f", "%.3f", "%.4f", "%.3f", "%.3f"]))
    L.append("")
    L.append(ascii_plot(
        [("lower bound (3/40)sqrt(T/n)", "-",
          c["series"]["expmech"]["sqrt_T_over_n"], c["lower_bound"])] +
        [(k, mk, c["series"][k]["sqrt_T_over_n"], c["series"][k]["excess"])
         for k, mk in (("expmech", "E"), ("nonprivate_erm", "N"))],
        xlabel="sqrt(T/n)", ylabel="excess population risk",
        title="   measured excess risk versus sqrt(T/n)  (T = 8, eps = 10^6)"))
    return "\n".join(L)


def main(quick=False):
    reps = 30 if quick else 120
    results = {"A": part_a(reps=reps)[0],
               "B": part_b(reps=reps if quick else 200),
               "C": part_c(reps=reps if quick else 200)}
    print(report(results))
    return results


if __name__ == "__main__":
    main(quick="--quick" in sys.argv)
