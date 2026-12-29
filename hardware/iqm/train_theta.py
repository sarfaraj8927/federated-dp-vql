"""Train theta for H3 in simulation: federated DP-SGD on public Iris.

Produces the {"theta": [...], "epsilon": ...} JSON that exp_h3_device_eval.py
consumes via --theta-file, for a chosen ansatz configuration. Training is the
same simulator DP-SGD as experiments/exp_benchmark.py (per-record clipping,
pooled average, Laplace noise, basic composition), on the public UCI Iris
data set (public_iris.py) with H3's exact scaling and angle encoding, so the
device evaluation in H3 compares like with like.

Threat model: route (iii) when epsilon is recorded (the theta is privatized in
simulation; evaluating it on public data spends no budget). Private records
are never involved.

Examples:
  python hardware/iqm/train_theta.py --qubits 4 --layers 1 --entangle chain \
      --eps 1.0 --out hardware/iqm/thetas/theta_q4_L1_chain_eps1.json
  python hardware/iqm/train_theta.py --qubits 2 --layers 1 --entangle chain \
      --eps 1.0 --out hardware/iqm/thetas/theta_q2_L1_chain_eps1.json
"""

import argparse
import json
import math
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "experiments"))

import public_iris          # noqa: E402
import backends             # noqa: E402
import exp_benchmark        # noqa: E402


def scale_features(X):
    """Identical to exp_h3_device_eval.scale_features (min-max to [-pi, pi])."""
    d = len(X[0])
    mins = [min(row[j] for row in X) for j in range(d)]
    maxs = [max(row[j] for row in X) for j in range(d)]
    scaled = []
    for row in X:
        scaled.append([
            (-math.pi + 2.0 * math.pi * (row[j] - mins[j]) / (maxs[j] - mins[j]))
            if maxs[j] > mins[j] else 0.0
            for j in range(d)])
    return scaled


def load_iris(positive_class):
    X = [list(map(float, row)) for row in public_iris.IRIS_FEATURES]
    y = [1 if lab == positive_class else -1 for lab in public_iris.IRIS_LABELS]
    return list(zip(scale_features(X), y))


def make_gates(q, layers):
    return [("ry" if k % 2 == 0 else "rz", k % q) for k in range(2 * q * layers)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--qubits", type=int, default=4)
    ap.add_argument("--layers", type=int, default=1)
    ap.add_argument("--entangle", choices=["ring", "chain", "none"], default="chain")
    ap.add_argument("--eps", default="1.0", help="total epsilon, or 'inf' for non-private")
    ap.add_argument("--rounds", type=int, default=60)
    ap.add_argument("--lr", type=float, default=8.0)
    ap.add_argument("--clip", type=float, default=1.0)
    ap.add_argument("--parties", type=int, default=4)
    ap.add_argument("--seed", type=int, default=17)
    ap.add_argument("--positive-class", default="virginica")
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    q, layers = args.qubits, args.layers
    T = 2 * q * layers
    gates = make_gates(q, layers)
    ent = {"ring": True, "chain": "chain", "none": False}[args.entangle]
    backend = backends.ReferenceBackend(q, gates, entangle=ent)
    data = load_iris(args.positive_class)
    blocks = [data[i::args.parties] for i in range(args.parties)]
    eps = None if args.eps.lower() in ("inf", "none") else float(args.eps)

    theta = exp_benchmark.federated_dpsgd(
        backend, blocks, eps, args.rounds, args.lr,
        random.Random(args.seed), clip=args.clip)
    err = exp_benchmark.error_rate(backend, theta, data)
    risk = exp_benchmark.risk(backend, theta, data)

    theta_np = exp_benchmark.federated_dpsgd(
        backend, blocks, None, args.rounds, args.lr,
        random.Random(args.seed), clip=args.clip)
    err_np = exp_benchmark.error_rate(backend, theta_np, data)

    out = {
        "theta": theta,
        "epsilon": eps,
        "source": "hardware/iqm/train_theta.py (simulator DP-SGD, public Iris)",
        "config": {
            "qubits": q, "layers": layers, "entangle": args.entangle, "T": T,
            "rounds": args.rounds, "lr": args.lr, "clip": args.clip,
            "parties": args.parties, "seed": args.seed,
            "positive_class": args.positive_class,
            "uci_file_sha256": public_iris.UCI_FILE_SHA256,
        },
        "simulator_error": err,
        "simulator_risk": risk,
        "simulator_error_nonprivate_baseline": err_np,
    }
    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    with open(args.out, "w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=2)
    print("q=%d layers=%d entangle=%s T=%d eps=%s" % (q, layers, args.entangle, T, eps))
    print("simulator Iris error (DP theta)      : %.4f" % err)
    print("simulator Iris risk  (DP theta)      : %.4f" % risk)
    print("simulator Iris error (non-private)   : %.4f" % err_np)
    print("wrote %s" % args.out)


if __name__ == "__main__":
    main()
