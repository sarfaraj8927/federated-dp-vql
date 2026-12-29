"""Vector figures for the hardware-validation subsection, from results/*.json.

    python hardware/iqm/make_hardware_figures.py

Writes hardware/iqm/figures/fig_h2_damping.pdf and fig_h4_privacy.pdf.
All numbers are read from the committed device-run JSONs; nothing is
hard-coded except the run order.
"""

import json
import math
import os
import statistics

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")
OUT = os.path.join(HERE, "figures")

plt.rcParams.update({
    "font.size": 8,
    "axes.labelsize": 8,
    "legend.fontsize": 7,
    "axes.linewidth": 0.6,
    "lines.linewidth": 1.2,
    "figure.dpi": 150,
})

RUNS = [
    ("L2 ring\n opt0", "h2_iqm_quick.json"),
    ("L1 ring\n opt0", "h2_iqm_L1_quick.json"),
    ("L2 ring\n opt2", "h2_iqm_L2_opt2_quick.json"),
    ("L1 ring\n opt2", "h2_iqm_L1_opt2_quick.json"),
    ("L1 chain\n opt2", "h2_iqm_L1_opt2_chain_quick.json"),
    ("L1 chain opt2\n best quartet", "h2_iqm_L1_opt2_chain_bestq_quick.json"),
    ("q=2 chain\n opt2", "h2_iqm_q2_chain_quick.json"),
]


def load(name):
    with open(os.path.join(RES, name), encoding="utf-8") as fh:
        return json.load(fh)


def slope_corr(pv):
    xs = [v["exact_z"] for v in pv]
    ys = [v["est_z_raw"] for v in pv]
    mx, my = statistics.mean(xs), statistics.mean(ys)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    return sxy / sxx, sxy / math.sqrt(sxx * syy)


def save(fig, name):
    os.makedirs(OUT, exist_ok=True)
    path = os.path.join(OUT, name)
    fig.savefig(path, bbox_inches="tight")
    plt.close(fig)
    print("written: %s" % path)


def fig_h2():
    slopes, bhats, runs = [], [], []
    for label, fname in RUNS:
        d = load(fname)
        pv = d["analysis"]["per_vector"]
        s, c = slope_corr(pv)
        b = d["analysis"]["verdict"]["b_hat_raw"]
        slopes.append(s)
        bhats.append(b)
        runs.append((label, s, c, b, pv))
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.6, 2.6))
    x = range(len(runs))
    ax1.bar(x, slopes, width=0.62)
    ax1.axhline(1.0, color="k", lw=0.8, ls="--", label="ideal (slope 1)")
    for xi, s in zip(x, slopes):
        ax1.text(xi, s + 0.02, "%.2f" % s, ha="center", fontsize=7)
    ax1.set_xticks(list(x))
    ax1.set_xticklabels([r[0] for r in runs], fontsize=6.5)
    ax1.set_ylim(0, 1.15)
    ax1.set_ylabel("damping slope")
    ax1.set_title("H2: device signal vs exact simulator value", fontsize=8)
    ax1.legend(frameon=False, loc="lower right")

    lims = [-1.05, 1.05]
    ax2.plot(lims, lims, "k--", lw=0.8, label="identity")
    for label, fname in (("L2 ring opt0", "h2_iqm_quick.json"),
                         ("L1 chain opt2, best quartet",
                          "h2_iqm_L1_opt2_chain_bestq_quick.json")):
        d = load(fname)
        pv = d["analysis"]["per_vector"]
        s, c = slope_corr(pv)
        xs = [v["exact_z"] for v in pv]
        ys = [v["est_z_raw"] for v in pv]
        ax2.plot(xs, ys, "o", markersize=3, label="%s (slope %.2f)" % (label, s))
        ax2.plot(lims, [s * v for v in lims], lw=0.8)
    ax2.set_xlim(lims)
    ax2.set_ylim(lims)
    ax2.set_xlabel("exact $\\langle Z_0\\rangle$ (simulator)")
    ax2.set_ylabel("device estimate")
    ax2.legend(frameon=False, loc="upper left")
    fig.tight_layout()
    save(fig, "fig_h2_damping.pdf")


def fig_h4():
    d = load("h4_iqm_quick.json")
    rows = d["analysis"]["privacy_comparison"]
    cal = d["analysis"]["calibration"]["pooled"]
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.6, 2.6))
    ns = [r["N"] for r in rows]
    ax1.plot(ns, [r["theorem_bound_readout"] for r in rows], "k--", lw=0.9,
             label="proved bound $N\\log(1+\\Delta_r/\\mu_r)$")
    emp = [r["empirical_endpoint_loss_from_pooled_p_hats"] for r in rows]
    lo = [r["empirical_endpoint_loss_bootstrap_ci95"][0] for r in rows]
    hi = [r["empirical_endpoint_loss_bootstrap_ci95"][1] for r in rows]
    yerr = [[max(e - l, 1e-9) for e, l in zip(emp, lo)],
            [max(h - e, 1e-9) for e, h in zip(emp, hi)]]
    ax1.errorbar(ns, emp, yerr=yerr, marker="o", markersize=3, capsize=1.5,
                 label="empirical (pooled $\\hat p_A,\\hat p_B$)")
    ax1.set_xscale("log")
    ax1.set_yscale("log")
    ax1.set_xlabel("shots per release $N$")
    ax1.set_ylabel("privacy loss $\\varepsilon$")
    ax1.legend(frameon=False, loc="upper left")

    labels = ["$r_0=P(1|0)$", "$r_1=P(0|1)$"]
    vals = [cal["r0_P1given0"], cal["r1_P0given1"]]
    errs = [[vals[0] - cal["r0_wilson_ci95"][0], vals[1] - cal["r1_wilson_ci95"][0]],
            [cal["r0_wilson_ci95"][1] - vals[0], cal["r1_wilson_ci95"][1] - vals[1]]]
    ax2.bar([0, 1], vals, width=0.5, yerr=errs, capsize=2)
    ax2.axhline(cal["r_sym"], color="k", lw=0.9, ls="--",
                label="$r_{\\mathrm{sym}}$ (pooled average)")
    ax2.set_xticks([0, 1])
    ax2.set_xticklabels(labels)
    ax2.set_ylabel("flip rate")
    ax2.set_title("Readout calibration (pooled, 2000 shots each)", fontsize=8)
    ax2.legend(frameon=False, loc="upper left")
    fig.tight_layout()
    save(fig, "fig_h4_privacy.pdf")


if __name__ == "__main__":
    fig_h2()
    fig_h4()
