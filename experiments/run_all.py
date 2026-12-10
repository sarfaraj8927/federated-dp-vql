"""Run the whole experimental programme and write the report and the raw results.

    python3 experiments/run_all.py            # full run (about ten minutes on one core)
    python3 experiments/run_all.py --quick    # reduced repetition counts, for a smoke test

Writes ``experiments/REPORT.txt`` (the tables and plain-text plots that ``EXPERIMENTS.md``
quotes) and ``experiments/results_v2.json`` (every number, machine-readable).

The programme covers, in the numbering of the research plan:

  1. the two-sided rate on the hard family, with the fitted exponents      exp_two_sided.py
  2. a non-adversarial task (smoke scale here; GPU presets provided)       exp_benchmark.py
  3. shot noise as the privacy mechanism, on the actual estimator          exp_shot_privacy.py
  4. non-i.i.d. parties: client drift and the heterogeneity term           exp_noniid.py
  5. composition inside a real training run                                exp_composition.py
  6. ablations isolating the quantum structure                             exp_ablations.py

Experiment 1 is the one that can be done properly at this scale (it needs sampling from a
discrete family, not circuit simulation); experiment 2 cannot -- see ``NVIDIA_STACK.md``.
"""

import argparse
import json
import os
import sys
import time

if hasattr(sys.stdout, "reconfigure"):        # Windows consoles default to cp1252
    sys.stdout.reconfigure(encoding="utf-8")

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import exp_ablations                                          # noqa: E402
import exp_benchmark                                          # noqa: E402
import exp_composition                                        # noqa: E402
import exp_noniid                                             # noqa: E402
import exp_shot_privacy                                       # noqa: E402
import exp_two_sided                                          # noqa: E402
import hardfamily                                             # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))


def self_checks():
    """Consistency checks that must pass before any number below means anything."""
    return {
        "state_vector_vs_closed_form_max_abs_diff":
            hardfamily.check_simulator_matches_closed_form(),
        "dpsgd_per_record_vs_sufficient_statistics_max_abs_diff":
            hardfamily.test_fast_path_matches(),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    args = ap.parse_args()
    q = args.quick

    out, sections = {}, []
    t0 = time.time()

    checks = self_checks()
    out["self_checks"] = checks
    sections.append(
        "0. Self-checks\n"
        "   exact state-vector simulation of the model register against the closed form proved\n"
        "   by QML.qubitOutput_eq:                      max |difference| = %.3e\n"
        "   DP-SGD written out record by record against its sufficient-statistic form:\n"
        "                                               max |difference| = %.3e"
        % (checks["state_vector_vs_closed_form_max_abs_diff"],
           checks["dpsgd_per_record_vs_sufficient_statistics_max_abs_diff"]))

    print("[1/6] two-sided rate ...", file=sys.stderr)
    r1 = {"A": exp_two_sided.part_a(reps=30 if q else 120)[0],
          "B": exp_two_sided.part_b(reps=30 if q else 200),
          "C": exp_two_sided.part_c(reps=30 if q else 200)}
    out["experiment_1_two_sided"] = r1
    sections.append("1. The two-sided rate, measured\n\n" + exp_two_sided.report(r1))

    print("[2/6] non-adversarial task (smoke) ...", file=sys.stderr)
    r2 = exp_benchmark.run(preset="smoke")
    out["experiment_2_benchmark_smoke"] = r2
    sections.append("2. A non-adversarial task\n\n" + exp_benchmark.report(r2))

    print("[3/6] shot-noise privacy ...", file=sys.stderr)
    r3 = exp_shot_privacy.run(reps=2 if q else 5)
    r3["accounting"] = [exp_shot_privacy.admissible_shots(
        r3["setting"]["eps_target"], K, r3["setting"]["mu"], r3["setting"]["n"])
        for K in (12, 60, r3["setting"]["releases_per_run"], 600, 1800)]
    out["experiment_3_shot_privacy"] = r3
    sections.append("3. Shot-noise privacy on the actual estimator\n\n"
                    + exp_shot_privacy.report(r3))

    print("[4/6] non-i.i.d. parties ...", file=sys.stderr)
    r4 = exp_noniid.run(skews=(0.0, 0.6) if q else (0.0, 0.3, 0.6, 0.9))
    out["experiment_4_noniid"] = r4
    sections.append("4. Non-i.i.d. parties: client drift and heterogeneity\n\n"
                    + exp_noniid.report(r4))

    print("[5/6] composition in a real run ...", file=sys.stderr)
    r5 = exp_composition.run(reps=30 if q else 120,
                             round_grid=(1, 5, 20, 100) if q else (1, 2, 5, 10, 20, 50, 100, 200))
    out["experiment_5_composition"] = r5
    sections.append("5. Composition inside a real training run\n\n" + exp_composition.report(r5))

    print("[6/6] ablations ...", file=sys.stderr)
    r6 = {"light_cone": exp_ablations.part_light_cone(trials=100 if q else 400),
          "barren": exp_ablations.part_barren(samples=100 if q else 300)}
    out["experiment_6_ablations"] = r6
    sections.append("6. Ablations isolating the quantum structure\n\n"
                    + exp_ablations.report(r6))

    elapsed = time.time() - t0
    out["wall_clock_seconds"] = elapsed
    header = ("Numerical programme accompanying the formal development\n"
              "=======================================================\n"
              "Everything below is empirical: it checks and probes the theorems in\n"
              "RequestProject/QML/, it does not prove anything.  Reproduce with\n"
              "    python3 experiments/run_all.py%s\n"
              "(wall clock for this run: %.0f s%s)\n"
              % ("  --quick" if q else "", elapsed, ", reduced repetitions" if q else ""))
    text = header + "\n\n" + ("\n\n" + "-" * 78 + "\n\n").join(sections) + "\n"

    with open(os.path.join(HERE, "REPORT.txt"), "w", encoding="utf-8") as f:
        f.write(text)
    with open(os.path.join(HERE, "results_v2.json"), "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2, default=str)
    print(text)
    print("written: experiments/REPORT.txt, experiments/results_v2.json", file=sys.stderr)


if __name__ == "__main__":
    main()
