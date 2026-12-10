"""Vector figures for the manuscript, from ``results_v2.json``.

The experiment suite itself renders ASCII tables (no plotting dependency); a
submission needs real figures.  This script is the one place matplotlib is used.
It reads the same machine-readable results and writes PDFs to ``figures/``:

    fig1_privacy_rate.pdf    excess risk vs 1/(eps n) against the T/(8 eps n) lower bound
    fig2_statistical_rate.pdf excess risk vs sqrt(T/n) against the (3/40) sqrt(T/n) bound
    fig3_shots.pdf           shot-noise privacy: test error and privacy loss vs shots
    fig4_benchmark.pdf       the cpu8 benchmark (only if results_benchmark_cpu8.json exists)

Run with

    python3 experiments/make_figures.py
"""

import json
import os

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt                                   # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "figures")

plt.rcParams.update({
    "font.size": 8,
    "axes.labelsize": 8,
    "legend.fontsize": 7,
    "axes.linewidth": 0.6,
    "lines.linewidth": 1.2,
    "figure.dpi": 150,
})


def load_results(name="results_v2.json"):
    with open(os.path.join(HERE, name)) as f:
        return json.load(f)


def save(fig, name):
    os.makedirs(OUT, exist_ok=True)
    path = os.path.join(OUT, name)
    fig.savefig(path, bbox_inches="tight")
    plt.close(fig)
    print("written: %s" % path)


def fig_privacy_rate(res):
    B = res["experiment_1_two_sided"]["B"]
    fig, ax = plt.subplots(figsize=(3.3, 2.5))
    for name, label, marker in (("expmech", "exp. mechanism", "o"),
                               ("output_pert", "output perturbation", "s")):
        s = B["series"][name]
        ax.errorbar(s["inv_eps_n"], s["excess"], yerr=s["stderr"], marker=marker,
                    markersize=3, capsize=1.5, label=label)
    ax.plot(B["lower_bound"], B["lower_bound"], "k--", label="lower bound $T/(8\\varepsilon n)$")
    ax.axhline(B["series"]["expmech"]["nonprivate_floor"], color="0.6", lw=0.8,
               label="non-private floor")
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlabel("$1/(\\varepsilon n)$")
    ax.set_ylabel("excess population risk")
    ax.legend(frameon=False, loc="lower right")
    save(fig, "fig1_privacy_rate.pdf")


def fig_statistical_rate(res):
    C = res["experiment_1_two_sided"]["C"]
    fig, ax = plt.subplots(figsize=(3.3, 2.5))
    for name, label, marker in (("expmech", "exp. mechanism", "o"),
                               ("nonprivate_erm", "non-private ERM", "s")):
        s = C["series"][name]
        ax.errorbar(s["sqrt_T_over_n"], s["excess"], yerr=s["stderr"], marker=marker,
                    markersize=3, capsize=1.5, label=label)
    ax.plot(C["series"]["expmech"]["sqrt_T_over_n"],
            C["lower_bound"], "k--", label="lower bound $(3/40)\\sqrt{T/n}$")
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlabel("$\\sqrt{T/n}$")
    ax.set_ylabel("excess population risk")
    ax.legend(frameon=False, loc="upper left")
    save(fig, "fig2_statistical_rate.pdf")


def fig_shots(res):
    rows = [r for r in res["experiment_3_shot_privacy"]["rows"] if not r.get("extrapolated")]
    shots = [r["shots"] for r in rows]
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.6, 2.5))
    ax1.plot(shots, [r["test_error"] for r in rows], marker="o", markersize=3)
    ax1.set_xscale("log")
    ax1.set_xlabel("shots $N$")
    ax1.set_ylabel("test error")
    ax2.plot(shots, [r["exact_privacy_loss_per_release"] for r in rows], marker="o",
             markersize=3, label="exact $\\varepsilon$ per release")
    ax2.plot(shots, [r["proved_bound_per_release"] for r in rows], "k--", lw=0.8,
             label="proved $N\\log(1+\\Delta/\\mu)$")
    ax2.plot(shots, [r["total_eps_basic"] for r in rows], marker="s", markersize=2.5,
             label="accumulated (basic)")
    ax2.set_xscale("log")
    ax2.set_yscale("log")
    ax2.set_xlabel("shots $N$")
    ax2.set_ylabel("privacy loss")
    ax2.legend(frameon=False, loc="lower right")
    fig.tight_layout()
    save(fig, "fig3_shots.pdf")


def fig_benchmark():
    path = os.path.join(HERE, "results_benchmark_cpu8.json")
    if not os.path.exists(path):
        return
    with open(path) as f:
        res = json.load(f)
    rows = res["rows"]
    fin = [r for r in rows if r["epsilon"] is not None]
    base = [r for r in rows if r["epsilon"] is None][0]
    fig, ax = plt.subplots(figsize=(3.3, 2.5))
    ax.plot([r["epsilon"] for r in fin], [r["test_error"] for r in fin],
            marker="o", markersize=3, label="DP-SGD")
    ax.axhline(base["test_error"], color="0.6", lw=0.8, ls="--",
               label="non-private ($\\varepsilon=\\infty$)")
    ax.axhline(0.5, color="k", lw=0.6, ls=":",
               label="chance")
    ax.set_xscale("log")
    ax.set_xlabel("$\\varepsilon$ (total)")
    ax.set_ylabel("test error")
    cfg = res["config"]
    ax.set_title("%d qubits, $T=%d$, $n=%d$" % (cfg["qubits"], cfg["T"], cfg["n"]),
                 fontsize=8)
    ax.legend(frameon=False, loc="upper right")
    save(fig, "fig4_benchmark.pdf")


def main():
    res = load_results()
    fig_privacy_rate(res)
    fig_statistical_rate(res)
    fig_shots(res)
    fig_benchmark()


if __name__ == "__main__":
    main()
