"""Reconcile the numbers printed in the manuscript against a fresh run of the experiments.

The manuscript hard-codes three tables (``tab:margin``, ``tab:slopes``, ``tab:shots``).  Those
numbers come from ``experiments/results_v2.json``; this script re-derives each cell from the JSON
and compares it with the source text, so that a stale table is caught mechanically rather than by
eye.

    python3 experiments/reconcile.py                 # check, write experiments/RECONCILIATION.md
    python3 experiments/reconcile.py --strict        # also fail on missing / unmapped rows

Exit status is non-zero if any printed number disagrees with the JSON beyond its rounding
tolerance.
"""

import argparse
import json
import math
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
TEX = os.path.join(ROOT, "manuscript", "main.tex")
JSON = os.path.join(HERE, "results_v2.json")
OUT = os.path.join(HERE, "RECONCILIATION.md")


# ---------------------------------------------------------------------------
# LaTeX table extraction
# ---------------------------------------------------------------------------


def _clean(cell):
    cell = cell.strip()
    cell = cell.replace("$", "").replace("\\,", "").replace("\\ ", " ")
    cell = cell.replace("{", "").replace("}", "")
    return cell.strip()


def parse_table(tex, label):
    """Return the body rows (list of list of strings) of the tabular carrying ``label``."""
    pos = tex.find("\\label{%s}" % label)
    if pos < 0:
        raise KeyError("label %s not found in manuscript" % label)
    start = tex.find("\\begin{tabular}", pos)
    end = tex.find("\\end{tabular}", start)
    if start < 0 or end < 0:
        raise KeyError("tabular around %s not found" % label)
    block = tex[start:end].splitlines()
    rows = []
    in_body = False
    for line in block:
        line = line.strip()
        if "\\midrule" in line:                      # header lives above the rule
            in_body = True
            continue
        if "\\bottomrule" in line or "\\end{tabular}" in line:
            break
        if not in_body or "\\\\" not in line or "&" not in line:
            continue
        line = line[: line.rindex("\\\\")]
        rows.append([_clean(c) for c in line.split("&")])
    return [r for r in rows if len(r) > 1]


def as_float(cell):
    m = re.search(r"-?\d+(?:\.\d+)?", cell)
    return float(m.group(0)) if m else None


# ---------------------------------------------------------------------------
# recomputation from the JSON
# ---------------------------------------------------------------------------


def privacy_margin_rows(res):
    """Recompute ``tab:margin``: (n, eps, gamma, expmech, out_pert, rr, T/(8 eps n))."""
    out = []
    for r in res["experiment_1_two_sided"]["A"]:
        if r["n"] != 1000 or r["eps"] not in (0.05, 0.20, 1.00):
            continue
        L = r["learners"]
        out.append([
            r["n"], r["eps"], r["margin_privacy"],
            L["expmech"]["at_margin_privacy"],
            L["output_pert"]["at_margin_privacy"],
            L["rr_majority"]["at_margin_privacy"],
            r["lower_privacy"],
        ])
    return out


def slope_rows(res):
    """Recompute ``tab:slopes``: (axis, learner, exponent, s.e., R^2, tolerance)."""
    e1 = res["experiment_1_two_sided"]
    out = []
    for name, label in (("expmech", "exp. mech."), ("output_pert", "out. pert.")):
        f = e1["B"]["fits"][name]
        out.append([r"$1/(\varepsilon n)$", label, f["exponent"], f["stderr"],
                    f["r2"], f["proved_slope_tolerance"]])
    for name, label in (("expmech", "exp. mech."), ("nonprivate_erm", "non-private ERM")):
        f = e1["C"]["fits"][name]
        out.append([r"$\sqrt{T/n}$", label, f["exponent"], f["stderr"],
                    f["r2"], f["proved_slope_tolerance"]])
    return out


def shot_rows(res):
    """Recompute ``tab:shots``: (N, exact eps, proved bound, accumulated eps, test error)."""
    keep = {10, 50, 100, 500}
    return [[r["shots"], r["exact_privacy_loss_per_release"], r["proved_bound_per_release"],
             r["total_eps_basic"], r["test_error"]]
            for r in res["experiment_3_shot_privacy"]["rows"] if r["shots"] in keep]


# ---------------------------------------------------------------------------
# comparison
# ---------------------------------------------------------------------------


def tol(cell):
    """Half a unit in the last printed decimal place."""
    m = re.search(r"\.(\d+)", cell)
    return 0.5 * 10 ** (-len(m.group(1))) if m else 0.5


def compare(name, printed, recomputed):
    checks = []
    for i, (prow, rrow) in enumerate(zip(printed, recomputed)):
        for j, (pc, rv) in enumerate(zip(prow, rrow)):
            pv = as_float(pc)
            if pv is None or not isinstance(rv, (int, float)):
                if _clean(pc) != _clean(str(rv)):
                    checks.append((name, i, j, pc, rv, None, "label"))
                continue
            d = abs(pv - float(rv))
            t = tol(pc)
            checks.append((name, i, j, pv, float(rv), d,
                           "ok" if d <= t + 1e-12 else "MISMATCH"))
    return checks


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--strict", action="store_true")
    args = ap.parse_args()

    tex = open(TEX, encoding="utf-8").read()
    res = json.load(open(JSON, encoding="utf-8"))

    specs = [
        ("tab:margin", privacy_margin_rows(res),
         ["n", "$\\varepsilon$", "$\\gamma$", "exp. mech.", "out. pert.", "rand. resp.",
          "$T/(8\\varepsilon n)$"]),
        ("tab:slopes", slope_rows(res),
         ["axis", "learner", "exp.", "s.e.", "$R^2$", "tol."]),
        ("tab:shots", shot_rows(res),
         ["$N$", "exact", "bound", "accum.", "test err."]),
    ]

    all_checks = []
    sections = []
    for label, recomputed, header in specs:
        printed = parse_table(tex, label)
        checks = compare(label, printed, recomputed)
        all_checks.extend(checks)
        bad = [c for c in checks if c[6] == "MISMATCH"]
        n_rows = min(len(printed), len(recomputed))
        lines = [f"## `{label}`", "",
                 f"{n_rows} rows compared, **{len(bad)} mismatch(es)**.", ""]
        if bad:
            lines += ["| row | col | manuscript | recomputed | delta |", "|---|---|---|---|---|"]
            for _, i, j, pv, rv, d, _s in bad:
                lines.append(f"| {i} | {j} | {pv} | {rv:.6g} | {d:.2g} |")
            lines.append("")
        sections.append("\n".join(lines))

    mismatches = sum(1 for c in all_checks if c[6] == "MISMATCH")
    missing = sum(1 for c in all_checks if c[6] == "label")
    total = len(all_checks)

    head = [
        "# Reconciliation of manuscript numbers against `results_v2.json`",
        "",
        "Generated by `experiments/reconcile.py`. Each cell of the three hard-coded tables in",
        "`manuscript/main.tex` is re-derived from the raw results and compared at the precision",
        "printed in the manuscript.",
        "",
        f"- cells compared: **{total}**",
        f"- mismatches: **{mismatches}**",
        f"- label mismatches: **{missing}**",
        "",
        "A mismatch means the manuscript shows a number the current experiment run does not",
        "produce. Regenerate the table from the JSON, do not edit the JSON.",
        "",
    ]
    open(OUT, "w", encoding="utf-8").write("\n".join(head + sections) + "\n")

    print("\n".join(head))
    for s in sections:
        print(s)
    if mismatches or (args.strict and missing):
        print("FAILED")
        return 1
    print("OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
