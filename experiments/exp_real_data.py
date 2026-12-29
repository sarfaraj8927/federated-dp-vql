"""Real-data CPU benchmark: federated DP-SGD privacy/utility curves on public datasets.

Protocol (fixed before running; see docs/EXPERIMENTS.md section 8):

* Datasets: UCI Iris (virginica vs rest), Wine (class 1 vs rest), Breast
  Cancer Wisconsin diagnostic (malignant vs benign), Banknote Authentication
  (class 1 vs 0), Ionosphere (good vs bad) -- all public, embedded with
  provenance hashes (public_iris in hardware/iqm/, public_wine.py,
  public_breast_cancer.py, public_banknote.py, public_ionosphere.py here).
  Banknote (four wavelet features) and Ionosphere (radar returns with an
  effectively binary first attribute and a constant second) are included as
  deliberately peculiar cases; no cleaning beyond the common scaling.
* Features min-max scaled to [-pi, pi] per column (H3 convention); angle
  encoding as in experiments/vqc.py (wire i uses feature i mod d, so q=4
  uses the first four features).
* Stratified seeded 70/30 train/test split (seed 7). Test sizes are small
  (45/53/170), so the certified resolution is reported per dataset as the
  generalization gap term sqrt(log(2/delta)/(2 n_test)) at delta=0.05, and
  all degradation claims carry paired bootstrap confidence intervals.
* Model: q=4, T=8 (ring), federated DP-SGD exactly as exp_benchmark.py
  (per-record L1 clipping, pooled average, host float64 Laplace noise,
  basic composition eps/rounds), 30 rounds, lr=8, 4 parties.
* Epsilon grid {0.5, 1, 3, inf} x 10 seeds, paired across epsilon (same seed
  gives the same initialization and the same noise uniforms). Primary
  endpoint: test-risk degradation vs the paired non-private run.
* Negative control: label-shuffled training (eps=inf, 3 seeds) must stay near
  the majority-class baseline. Exception, kept and reported as-is: on
  Ionosphere the control reaches the non-private error (~0.24) because the
  majority-biased shuffled gradient still follows the predictive mean
  direction of the encoding; the control does not fit its shuffled labels
  (train error 0.41) yet generalizes to the true labels. The encoding's mean
  direction separates this dataset's classes on its own.

Writes experiments/results_real_data.json. Never touches results_v2.json.
"""

import argparse
import importlib.util
import json
import math
import os
import random
import statistics
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)

import backends          # noqa: E402
import exp_benchmark     # noqa: E402
import public_banknote   # noqa: E402
import public_breast_cancer  # noqa: E402
import public_ionosphere     # noqa: E402
import public_wine       # noqa: E402


def _load_iris_module():
    path = os.path.join(ROOT, "hardware", "iqm", "public_iris.py")
    spec = importlib.util.spec_from_file_location("public_iris", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def scale_features(X):
    d = len(X[0])
    mins = [min(row[j] for row in X) for j in range(d)]
    maxs = [max(row[j] for row in X) for j in range(d)]
    return [[(-math.pi + 2.0 * math.pi * (row[j] - mins[j]) / (maxs[j] - mins[j]))
             if maxs[j] > mins[j] else 0.0 for j in range(d)] for row in X]


def stratified_split(data, seed=7, train_frac=0.7):
    rng = random.Random(seed)
    by_label = {}
    for idx, (_, y) in enumerate(data):
        by_label.setdefault(y, []).append(idx)
    train_idx, test_idx = [], []
    for y in sorted(by_label):
        idxs = by_label[y][:]
        rng.shuffle(idxs)
        k = int(round(train_frac * len(idxs)))
        train_idx += idxs[:k]
        test_idx += idxs[k:]
    rng.shuffle(train_idx)
    rng.shuffle(test_idx)
    return [data[i] for i in train_idx], [data[i] for i in test_idx]


def bootstrap_ci95(diffs, seed=12345, reps=2000):
    if not diffs:
        return [None, None]
    rng = random.Random(seed)
    n = len(diffs)
    means = []
    for _ in range(reps):
        means.append(sum(diffs[rng.randrange(n)] for _ in range(n)) / n)
    means.sort()
    return [means[int(0.025 * reps)], means[int(0.975 * reps) - 1]]


def run_dataset(name, X, labels, positive, backend, epsilons, seeds, rounds, lr):
    y = [1 if lab == positive else -1 for lab in labels]
    data = list(zip(scale_features(X), y))
    train, test = stratified_split(data)
    parties = 4
    blocks = [train[i::parties] for i in range(parties)]
    # majority-class baseline on the test split
    n_pos = sum(1 for _, yy in test if yy == 1)
    majority_err = min(n_pos, len(test) - n_pos) / len(test)
    gap = math.sqrt(math.log(2 / 0.05) / (2 * len(test)))

    per_eps = {}
    for eps in epsilons:
        errs, risks = [], []
        for s in seeds:
            theta = exp_benchmark.federated_dpsgd(
                backend, blocks, eps, rounds, lr, random.Random(s))
            errs.append(exp_benchmark.error_rate(backend, theta, test))
            risks.append(exp_benchmark.risk(backend, theta, test))
        per_eps[eps] = {"errors": errs, "risks": risks}

    base_risks = per_eps[None]["risks"]
    rows = []
    for eps in epsilons:
        diffs = [r - b for r, b in zip(per_eps[eps]["risks"], base_risks)]
        rows.append({
            "epsilon": eps,
            "mean_error": statistics.mean(per_eps[eps]["errors"]),
            "sd_error": statistics.pstdev(per_eps[eps]["errors"]) if len(seeds) > 1 else 0.0,
            "mean_risk": statistics.mean(per_eps[eps]["risks"]),
            "mean_degradation_vs_nonprivate": statistics.mean(diffs),
            "degradation_ci95": bootstrap_ci95(diffs),
            "errors": per_eps[eps]["errors"],
            "risks": per_eps[eps]["risks"],
        })

    # negative control: shuffled training labels, non-private
    rng = random.Random(999)
    shuffled = list(train)
    ys = [yy for _, yy in shuffled]
    rng.shuffle(ys)
    shuffled = [(x, yy) for (x, _), yy in zip(shuffled, ys)]
    sblocks = [shuffled[i::parties] for i in range(parties)]
    ctrl_errs = []
    for s in (2000, 2001, 2002):
        th = exp_benchmark.federated_dpsgd(backend, sblocks, None, rounds, lr,
                                           random.Random(s))
        ctrl_errs.append(exp_benchmark.error_rate(backend, th, test))

    return {
        "dataset": name, "positive_class": positive,
        "n_train": len(train), "n_test": len(test),
        "gap_resolution_95": gap,
        "majority_baseline_error": majority_err,
        "rows": rows,
        "negative_control_shuffled_errors": ctrl_errs,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--rounds", type=int, default=30)
    ap.add_argument("--lr", type=float, default=8.0)
    ap.add_argument("--seeds", type=int, default=10)
    ap.add_argument("--out", default=os.path.join(HERE, "results_real_data.json"))
    args = ap.parse_args()

    iris = _load_iris_module()
    datasets = [
        ("Iris (virginica vs rest)", iris.IRIS_FEATURES, iris.IRIS_LABELS, "virginica"),
        ("Wine (class 1 vs rest)", public_wine.FEATURES, public_wine.LABELS, "1"),
        ("Breast Cancer (malignant vs benign)",
         public_breast_cancer.FEATURES, public_breast_cancer.LABELS, "M"),
        ("Banknote (class 1 vs 0)",
         public_banknote.FEATURES, public_banknote.LABELS, "1"),
        ("Ionosphere (good vs bad)",
         public_ionosphere.FEATURES, public_ionosphere.LABELS, "good"),
    ]
    q, T = 4, 8
    gates = [("ry" if k % 2 == 0 else "rz", k % q) for k in range(T)]
    backend = backends.ReferenceBackend(q, gates, entangle=True)
    epsilons = [0.5, 1.0, 3.0, None]
    seeds = [1000 + s for s in range(args.seeds)]

    results = {}
    for name, X, labels, positive in datasets:
        print("== %s ==" % name, flush=True)
        res = run_dataset(name, X, labels, positive, backend, epsilons, seeds,
                          args.rounds, args.lr)
        results[name] = res
        print("  n_train=%d n_test=%d majority_err=%.3f gap95=%.3f"
              % (res["n_train"], res["n_test"], res["majority_baseline_error"],
                 res["gap_resolution_95"]))
        for row in res["rows"]:
            print("  eps=%-5s err=%.3f±%.3f risk=%.3f degradation=%.3f CI95=%s"
                  % (row["epsilon"], row["mean_error"], row["sd_error"],
                     row["mean_risk"], row["mean_degradation_vs_nonprivate"],
                     ["%.3f" % v for v in row["degradation_ci95"]]))
        print("  shuffled-label control errors: %s"
              % ["%.3f" % e for e in res["negative_control_shuffled_errors"]])

    out = {
        "protocol": {
            "model": "q=4, T=8 ring, federated DP-SGD as exp_benchmark.py",
            "rounds": args.rounds, "lr": args.lr, "clip": 1.0, "parties": 4,
            "seeds": seeds, "split": "stratified 70/30, seed 7",
            "scaling": "per-feature min-max to [-pi, pi]",
            "primary_endpoint": "paired test-risk degradation vs non-private",
            "ci": "percentile bootstrap over seeds (2000 reps, seed 12345)",
        },
        "datasets": results,
    }
    with open(args.out, "w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=2)
    print("wrote %s" % args.out)


if __name__ == "__main__":
    main()
