"""Experiment 2: federated DP training on a non-adversarial task (GPU-targeted).

The hard family of experiment 1 is adversarial by construction: it shows the rates are tight, not
that they are relevant.  This script is the second track -- a standard-shaped QML benchmark
(downscaled image-like classification with an entangling hardware-efficient ansatz, data split
across parties) trained with the same DP-SGD, so that the *measured* degradation can be compared
with the `T/(eps n)` privacy term even though the constants will be far apart.

**Scale.**  Anything a quantum venue would call realistic -- 20+ qubits, a real dataset, many
seeds -- needs a GPU simulator; on a pure-Python CPU state vector the binding constraint is the
parameter-shift cost `2 T n 2^q` per epoch.  The script therefore takes a ``--backend`` flag:

    reference     the dependency-free simulator (default; usable to about 12 qubits)
    cudaq         CUDA-Q, target ``nvidia`` / ``nvidia-mgpu`` / ``nvidia-mqpu``
    lightning.gpu PennyLane on cuQuantum
    aer.gpu       Qiskit Aer on GPU

and ``--preset smoke|small|paper``.  Only ``smoke`` has been run in the environment where this
file was written, and its numbers are a smoke test of the code path, **not** evidence about the
theory: 4 qubits, a few hundred points and a handful of seeds cannot speak to hardware-scale
behaviour, and are labelled as such wherever they are reported.  ``paper`` is the configuration
that should be run on a GPU machine (see ``NVIDIA_STACK.md`` for the cost model and the expected
wall-clock).

**Data.**  Two synthetic, non-adversarial tasks:

* ``boundary`` (default): `d`-dimensional points on a downscaled grid ("images"), two classes
  separated by a smooth nonlinear boundary, with label noise.  This boundary is classical and the
  ansatz may not be able to express it, which is why the learning itself has to be checked;
* ``teacher``: labels `sign<Z_0>` of a fixed teacher circuit with the *same* ansatz, so the target
  is realizable (this is the task the 4-qubit demo in ``run_experiments.py`` used, and it is what
  the ``cpu8`` preset trains on).

``load_features`` is the single hook to replace with MNIST/FashionMNIST pixels downscaled to `d`
dimensions; ``teacher_loader`` is the realizable alternative.
"""

import argparse
import json
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from plotting import table                                    # noqa: E402
import vqc                                                    # noqa: E402

PI = math.pi

PRESETS = {
    # qubits, gates T, n train, n test, parties, rounds, seeds
    "smoke": dict(qubits=4, T=8, n=240, n_test=240, parties=4, rounds=6, seeds=3),
    # CPU-scale preset for the reference simulator with adjoint gradients:
    # n_test = 4612 certifies t = 0.02 at 95% (QML.testSetSize_design); the teacher
    # task makes the target realizable so that learning itself is not the bottleneck.
    "cpu8": dict(qubits=8, T=16, n=1200, n_test=4612, parties=4, rounds=40, seeds=3,
                 task="teacher"),
    "small": dict(qubits=8, T=16, n=1000, n_test=1000, parties=10, rounds=20, seeds=5),
    "paper": dict(qubits=20, T=40, n=8000, n_test=4000, parties=20, rounds=100, seeds=10),
}


def load_features(n, d, rng):
    """Synthetic 'downscaled image' features in `[-pi, pi]^d`, with a smooth class boundary.

    Replace this function -- and nothing else -- to run on a real dataset: return a list of
    `(x, y)` with `x` a `d`-vector of angles and `y` in `{-1, +1}`.
    """
    data = []
    centre = [0.4 * math.sin(1.7 * j) for j in range(d)]
    for _ in range(n):
        x = [rng.gauss(0.0, 1.0) for _ in range(d)]
        s = sum(xi * ci for xi, ci in zip(x, centre)) + 0.35 * sum(
            math.sin(xi) * math.cos(x[(j + 1) % d]) for j, xi in enumerate(x))
        y = 1 if s > 0 else -1
        if rng.random() < 0.05:                     # label noise: the task is not realizable
            y = -y
        data.append(([max(-PI, min(PI, 0.9 * xi)) for xi in x], y))
    return data


def teacher_loader(circ, teacher):
    """Labels `sign<Z_0>` of a fixed teacher circuit with the same ansatz: a realizable task.

    Returns a `load(n, d, rng)` function with the same signature as `load_features`.
    """
    def load(n, d, rng):
        data = []
        for _ in range(n):
            x = [rng.gauss(0.0, 1.0) for _ in range(d)]
            x = [max(-PI, min(PI, 0.9 * xi)) for xi in x]
            y = 1 if vqc.model_output(circ, teacher, x) >= 0 else -1
            data.append((x, y))
        return data
    return load


def make_backend(name, qubits, gates):
    if name == "reference":
        import backends
        return backends.ReferenceBackend(qubits, gates)
    import nvidia_backends
    return nvidia_backends.make_gpu_backend(name, qubits, gates)


def loss_of(backend, theta, z):
    x, y = z
    return (1.0 - y * backend.expval(theta, x)) / 2.0


def risk(backend, theta, data):
    return sum(loss_of(backend, theta, z) for z in data) / len(data)


def error_rate(backend, theta, data):
    wrong = 0
    for x, y in data:
        wrong += ((1 if backend.expval(theta, x) >= 0 else -1) != y)
    return wrong / len(data)


def per_record_grads(backend, theta, block):
    """Per-record parameter-shift gradients of the loss, batched when the backend allows it."""
    T = backend.n_params
    if hasattr(backend, "grad_batch"):
        raw = backend.grad_batch(theta, [x for x, _ in block])
        return [[-y * g / 2.0 for g in gr] for gr, (_, y) in zip(raw, block)]
    out = []
    for (x, y) in block:
        g = []
        for k in range(T):
            tp, tm = list(theta), list(theta)
            tp[k] += PI / 2
            tm[k] -= PI / 2
            g.append(-y * (backend.expval(tp, x) - backend.expval(tm, x)) / 4.0)
        out.append(g)
    return out


def clip_l1(g, C):
    nrm = sum(abs(v) for v in g)
    if nrm <= C or nrm == 0.0:
        return g
    return [v * C / nrm for v in g]


def laplace(rng, scale):
    u = rng.random() - 0.5
    return -scale * math.copysign(1.0, u) * math.log(1 - 2 * abs(u))


def federated_dpsgd(backend, blocks, eps_total, rounds, lr, rng, clip=1.0, B=PI):
    """Federated DP-SGD: per-record clipping, pooled average, Laplace noise, basic composition."""
    T = backend.n_params
    n = sum(len(b) for b in blocks)
    theta = [rng.uniform(-0.3, 0.3) for _ in range(T)]
    eps_round = None if eps_total is None else eps_total / rounds
    for _ in range(rounds):
        agg = [0.0] * T
        for blk in blocks:
            for g in per_record_grads(backend, theta, blk):
                gc = clip_l1(g, clip)
                for k in range(T):
                    agg[k] += gc[k]
        grad = [g / n for g in agg]
        if eps_round is not None:
            scale = 2.0 * clip / (n * eps_round)
            grad = [g + laplace(rng, scale) for g in grad]
        theta = [max(-B, min(B, theta[k] - lr * grad[k])) for k in range(T)]
    return theta


def run(preset="smoke", backend_name="reference", epsilons=(0.1, 0.3, 1.0, 3.0, 10.0, None),
        lr=None, seed=101):
    cfg = PRESETS[preset]
    q, T = cfg["qubits"], cfg["T"]
    gates = [("ry" if k % 2 == 0 else "rz", k % q) for k in range(T)]
    backend = make_backend(backend_name, q, gates)
    rng = random.Random(seed)
    task = cfg.get("task", "boundary")
    if task == "teacher":
        trng = random.Random(seed * 7919 + 13)
        teacher = [trng.uniform(-PI, PI) for _ in gates]
        load = teacher_loader(vqc.Circuit(q, gates), teacher)
    else:
        load = load_features
    train = load(cfg["n"], q, rng)
    test = load(cfg["n_test"], q, rng)
    blocks = [train[i::cfg["parties"]] for i in range(cfg["parties"])]
    lr = lr if lr is not None else 8.0
    rows = []
    for eps in epsilons:
        errs, risks = [], []
        for s in range(cfg["seeds"]):
            theta = federated_dpsgd(backend, blocks, eps, cfg["rounds"], lr,
                                    random.Random(1000 * s + seed))
            errs.append(error_rate(backend, theta, test))
            risks.append(risk(backend, theta, test))
        rows.append({"epsilon": eps,
                     "test_error": sum(errs) / len(errs),
                     "test_risk": sum(risks) / len(risks),
                     "seeds": cfg["seeds"]})
    base = [r for r in rows if r["epsilon"] is None][0]
    for r in rows:
        r["degradation"] = r["test_risk"] - base["test_risk"]
        r["privacy_term_T_over_eps_n"] = (None if r["epsilon"] is None
                                          else T / (r["epsilon"] * cfg["n"]))
    return {"preset": preset, "backend": backend_name, "task": task, "config": cfg, "rows": rows}


def report(res):
    cfg = res["config"]
    L = []
    L.append("Federated DP-SGD on a non-adversarial task -- preset '%s', backend '%s'"
             % (res["preset"], res["backend"]))
    L.append("   %d qubits, %d gates, n = %d across %d parties, %d rounds, %d seeds."
             % (cfg["qubits"], cfg["T"], cfg["n"], cfg["parties"], cfg["rounds"], cfg["seeds"]))
    L.append("   task: %s" % ("teacher circuit (realizable)"
                              if res.get("task") == "teacher" else "classical boundary"))
    if res["preset"] == "smoke":
        L.append("   THIS IS A SMOKE TEST OF THE CODE PATH, NOT EVIDENCE ABOUT THE THEORY.")
        L.append("   At this scale the numbers below say nothing about hardware-scale behaviour;")
        L.append("   the 'paper' preset on a GPU simulator is what would.")
    L.append("")
    hdr = ["eps", "test error", "test risk", "degradation vs non-private", "T/(eps n)",
           "ratio degradation / (T/(eps n))"]
    rows = []
    for r in res["rows"]:
        pt = r["privacy_term_T_over_eps_n"]
        rows.append(["inf" if r["epsilon"] is None else "%.2f" % r["epsilon"],
                     r["test_error"], r["test_risk"], r["degradation"], pt,
                     None if not pt else r["degradation"] / pt])
    L.append(table(hdr, rows, ["%s", "%.4f", "%.4f", "%.4f", "%.5f", "%.3f"]))
    L.append("")
    L.append("   The useful reading is the last column: if the privacy term of the upper bound")
    L.append("   tracks the measured degradation, the ratio is roughly constant across eps even")
    L.append("   though the constant itself is far from 1.")
    return "\n".join(L)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--preset", default="smoke", choices=sorted(PRESETS))
    ap.add_argument("--backend", default="reference")
    ap.add_argument("--eps", default=None,
                    help="comma-separated epsilon grid, 'inf' for the non-private run "
                         "(default: the script's own grid)")
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    kwargs = {}
    if args.eps:
        kwargs["epsilons"] = [None if e.strip().lower() in ("inf", "none") else float(e)
                              for e in args.eps.split(",")]
    res = run(preset=args.preset, backend_name=args.backend, **kwargs)
    print(report(res))
    if args.out:
        with open(args.out, "w") as f:
            json.dump(res, f, indent=2)
    return res


if __name__ == "__main__":
    main()
