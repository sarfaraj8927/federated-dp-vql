"""Backend-agnostic federated DP training, to demonstrate the switch.

    python3 experiments/backend_demo.py                     # reference simulator, analytic
    python3 experiments/backend_demo.py --backend pennylane # same run on PennyLane
    python3 experiments/backend_demo.py --backend qiskit    # same run on Qiskit
    python3 experiments/backend_demo.py --shots 20          # sampled evaluation of the metrics

The point of the script is that the learning loop below never mentions a simulator: it talks to
`backends.py`, so the choice of PennyLane / Qiskit / the dependency-free reference is a command
line flag rather than a design decision (see `SIMULATION_PLAN.md`).

The reported risks come with the error bar that `QML.simulation_design` licenses:
`t = sqrt(log(2/δ) / (2 · executions))`, where `executions` is the total number of circuit
evaluations behind the estimate (`n_test` analytically, `n_test · shots` when sampling).
"""

import argparse
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import backends  # noqa: E402

QUBITS = 4
DELTA = 0.05


def make_gates(n_gates):
    return [("ry" if k % 2 == 0 else "rz", k % QUBITS) for k in range(n_gates)]


def make_dataset(backend, teacher, n, rng):
    data = []
    for _ in range(n):
        x = [rng.uniform(-math.pi, math.pi) for _ in range(QUBITS)]
        y = 1 if backend.expval(teacher, x) >= 0 else -1
        data.append((x, y))
    return data


def loss(backend, theta, z, shots=None, rng=None):
    """(1 − y·f(x))/2 ∈ [0,1]."""
    x, y = z
    f = backend.expval(theta, x) if shots is None else backend.expval_shots(theta, x, shots, rng)
    return (1.0 - y * f) / 2.0


def risk(backend, theta, data, shots=None, rng=None):
    return sum(loss(backend, theta, z, shots, rng) for z in data) / len(data)


def per_record_grad(backend, theta, z):
    """Parameter-shift gradient of the loss at one record (the per-example gradient DP needs)."""
    g = []
    for k in range(len(theta)):
        tp, tm = list(theta), list(theta)
        tp[k] += math.pi / 2
        tm[k] -= math.pi / 2
        g.append((loss(backend, tp, z) - loss(backend, tm, z)) / 2.0)
    return g


def federated_dp_train(backend, data, parties, rounds, lr, eps_total, rng, B=math.pi):
    """Per-record gradients, averaged per party, Laplace noise per round, basic composition."""
    n = len(data)
    n_params = backend.n_params
    theta = [rng.uniform(-0.5, 0.5) for _ in range(n_params)]
    blocks = [data[i::parties] for i in range(parties)]
    eps_round = None if eps_total is None else eps_total / rounds
    sens = 2.0 / n  # per-record sensitivity of the averaged coordinate; see QML.grad_sensitivity
    for _ in range(rounds):
        total = [0.0] * n_params
        for block in blocks:
            for z in block:
                g = per_record_grad(backend, theta, z)
                for k in range(n_params):
                    total[k] += g[k]
        avg = [t / n for t in total]
        if eps_round is not None:
            scale = sens / eps_round
            avg = [a + laplace(rng, scale) for a in avg]
        theta = [max(-B, min(B, theta[k] - lr * avg[k])) for k in range(n_params)]
    return theta


def laplace(rng, scale):
    u = rng.random() - 0.5
    return -scale * math.copysign(1.0, u) * math.log(1 - 2 * abs(u))


def resolution(executions, delta=DELTA):
    """The accuracy at which a measured risk may be compared with a bound (QML.simulation_design)."""
    return math.sqrt(math.log(2.0 / delta) / (2.0 * executions))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--backend", default="reference", choices=sorted(backends.AVAILABLE))
    ap.add_argument("--gates", type=int, default=6)
    ap.add_argument("--train", type=int, default=200)
    ap.add_argument("--test", type=int, default=400)
    ap.add_argument("--parties", type=int, default=5)
    ap.add_argument("--rounds", type=int, default=3)
    ap.add_argument("--lr", type=float, default=2.0)
    ap.add_argument("--eps", type=float, default=1.0, help="total privacy budget; 0 = no privacy")
    ap.add_argument("--shots", type=int, default=0, help="shots per point when evaluating; 0 = exact")
    ap.add_argument("--seed", type=int, default=7)
    args = ap.parse_args()

    rng = random.Random(args.seed)
    gates = make_gates(args.gates)
    try:
        backend = backends.make_backend(args.backend, QUBITS, gates)
    except ImportError as exc:
        print("backend %r needs the %r package, which is not installed."
              % (args.backend, exc.name))
        print("Install it, or run with --backend reference.")
        return 1

    teacher = [rng.uniform(-math.pi, math.pi) for _ in gates]
    train = make_dataset(backend, teacher, args.train, rng)
    test = make_dataset(backend, teacher, args.test, rng)

    eps = None if args.eps == 0 else args.eps
    theta = federated_dp_train(backend, train, args.parties, args.rounds, args.lr, eps, rng)

    shots = args.shots or None
    r_train = risk(backend, theta, train, shots, rng)
    r_test = risk(backend, theta, test, shots, rng)
    executions = args.test * (args.shots if args.shots else 1)
    t = resolution(executions) if args.shots else 0.0
    t_sample = resolution(args.test)

    print("backend            : %s" % backend.name)
    print("gates / parties    : %d / %d" % (args.gates, args.parties))
    print("train / test size  : %d / %d" % (args.train, args.test))
    print("privacy budget eps : %s" % ("infinity (no privacy)" if eps is None else eps))
    print("evaluation         : %s" % ("exact expectation values"
                                       if not args.shots else "%d shots per point" % args.shots))
    print()
    print("empirical risk     : %.4f" % r_train)
    print("test risk          : %.4f" % r_test)
    print("measured gap       : %.4f" % (r_test - r_train))
    print()
    print("resolution of the reported test risk, at 95% confidence:")
    print("  shot error       : %.4f  (%d circuit executions)" % (t, executions))
    print("  test-set error   : %.4f  (%d held-out points)" % (t_sample, args.test))
    print("  total (t + gap)  : %.4f  -- compare with any bound at this resolution, no finer"
          % (t + t_sample))
    return 0


if __name__ == "__main__":
    sys.exit(main())
