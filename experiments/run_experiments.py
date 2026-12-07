"""Numerical experiments accompanying the formal development.

Everything here is an *empirical* check: it illustrates and stress-tests the theorems proved in
`RequestProject/QML/`, it does not prove anything.  The proofs are the Lean files.

Experiments
  1. federated differentially private training of a variational quantum circuit: measured
     generalization gap versus the proved uniform bound;
  2. the privacy/utility trade-off as the budget epsilon varies;
  3. measurement shot noise as a differential-privacy mechanism: the exact worst-case privacy
     loss of a binomial shot count versus the proved bound N log(1 + delta/mu);
  4. the light cone: gates outside the causal cone of the observable are numerically irrelevant,
     and the capacity that matters is the cone size, not the gate count;
  5. basic versus advanced composition over training rounds;
  6. the i.i.d. minimax hard family: a concrete eps-DP learner run on the hard distributions of
     `PrivateMinimax.lean`, with its measured excess risk compared against the proved lower bound.

Run with:  python3 experiments/run_experiments.py
"""

import json
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from vqc import Circuit, model_output, sample_output  # noqa: E402

RESULTS = {}

# ---------------------------------------------------------------------------
# data and losses
# ---------------------------------------------------------------------------

QUBITS = 4


def make_circuit(n_gates, entangle=True):
    gates = []
    for k in range(n_gates):
        kind = "ry" if k % 2 == 0 else "rz"
        gates.append((kind, k % QUBITS))
    return Circuit(QUBITS, gates, entangle=entangle)


def make_dataset(circ, teacher, n, rng):
    """Angle-encoded features with labels produced by a fixed teacher parameter vector."""
    data = []
    for _ in range(n):
        x = [rng.uniform(-math.pi, math.pi) for _ in range(QUBITS)]
        y = 1 if model_output(circ, teacher, x) >= 0 else -1
        data.append((x, y))
    return data


def loss(circ, theta, z):
    """(1 - y * f(x)) / 2, a [0,1]-valued, 1/2-Lipschitz-in-output loss."""
    x, y = z
    return (1.0 - y * model_output(circ, theta, x)) / 2.0


def risk(circ, theta, data):
    return sum(loss(circ, theta, z) for z in data) / len(data)


def zero_one_risk(circ, theta, data):
    wrong = 0
    for x, y in data:
        pred = 1 if model_output(circ, theta, x) >= 0 else -1
        if pred != y:
            wrong += 1
    return wrong / len(data)


def param_shift_grad(circ, theta, z):
    """Exact parameter-shift gradient of the loss at the data point z."""
    g = []
    for k in range(circ.n_params):
        tp = list(theta)
        tm = list(theta)
        tp[k] += math.pi / 2
        tm[k] -= math.pi / 2
        g.append((loss(circ, tp, z) - loss(circ, tm, z)) / 2.0)
    return g


def clip_to_cube(theta, B):
    return [max(-B, min(B, t)) for t in theta]


# ---------------------------------------------------------------------------
# experiment 1 and 2: federated DP training
# ---------------------------------------------------------------------------


def federated_dp_train(circ, train_data, parties, rounds, lr, eps_total, rng, B=math.pi):
    """Federated training with per-round Laplace noise on the averaged gradient.

    Per-record sensitivity of the averaged per-coordinate gradient is <= 2/n (the loss is
    [0,1]-valued and the parameter-shift gradient is a difference of two losses divided by 2),
    matching `QML.grad_sensitivity` in the Lean development.  The per-round budget is
    eps_total / rounds (basic composition).
    """
    n = len(train_data)
    theta = [rng.uniform(-0.5, 0.5) for _ in range(circ.n_params)]
    blocks = [train_data[i::parties] for i in range(parties)]
    eps_round = None if eps_total is None else eps_total / rounds
    sens = 2.0 / n
    for _ in range(rounds):
        agg = [0.0] * circ.n_params
        for blk in blocks:
            gb = [0.0] * circ.n_params
            for z in blk:
                gz = param_shift_grad(circ, theta, z)
                for k in range(circ.n_params):
                    gb[k] += gz[k]
            for k in range(circ.n_params):
                agg[k] += gb[k]
        grad = [g / n for g in agg]
        if eps_round is not None:
            scale = sens * circ.n_params / eps_round  # l1 sensitivity over all coordinates
            grad = [g + rng.gauss(0.0, 0.0) + laplace(rng, scale) for g in grad]
        theta = clip_to_cube([theta[k] - lr * grad[k] for k in range(circ.n_params)], B)
    return theta


def laplace(rng, scale):
    u = rng.random() - 0.5
    return -scale * math.copysign(1.0, u) * math.log(1 - 2 * abs(u))


def uniform_bound(T, n, m, delta, L, B):
    """The proved bound of QML.federated_vqc_generalization."""
    log_term = math.log(2.0 / delta) + T * math.log(2 * m + 1)
    return math.sqrt(log_term / (2 * n)) + 2 * L * T * B / m


def experiment_1_and_2(seed=0, reps=5):
    rng = random.Random(seed)
    T = 6
    circ = make_circuit(T)
    teacher = [rng.uniform(-math.pi, math.pi) for _ in range(T)]
    n_train, n_test = 1000, 1000
    train = make_dataset(circ, teacher, n_train, rng)
    test = make_dataset(circ, teacher, n_test, rng)

    delta, B = 0.05, math.pi
    # L: Lipschitz constant of the loss in the l1 parameter distance.
    # loss = (1 - y f)/2 with f 1-Lipschitz per parameter (|d f / d theta_k| <= 1), so L = 1/2.
    L = 0.5
    rounds, parties, lr = 5, 5, 1.0
    rows = []
    for eps in [0.1, 0.3, 1.0, 3.0, 10.0, None]:
        emp, pop, err, gaps = [], [], [], []
        for rep in range(reps):
            theta = federated_dp_train(circ, train, parties=parties, rounds=rounds, lr=lr,
                                       eps_total=eps, rng=random.Random(1000 * rep + 7))
            r_emp = risk(circ, theta, train)
            r_pop = risk(circ, theta, test)
            emp.append(r_emp)
            pop.append(r_pop)
            gaps.append(r_pop - r_emp)
            err.append(zero_one_risk(circ, theta, test))
        mean = lambda a: sum(a) / len(a)
        rows.append({
            "epsilon": eps,
            "empirical_risk": mean(emp),
            "test_risk": mean(pop),
            "generalization_gap": mean(gaps),
            "max_abs_gap": max(abs(g) for g in gaps),
            "test_error_rate": mean(err),
        })
    bound = uniform_bound(T, n_train, m=n_train, delta=delta, L=L, B=B)
    RESULTS["experiment_1_2"] = {
        "setting": {"qubits": QUBITS, "gates": T, "n_train": n_train, "n_test": n_test,
                    "parties": parties, "rounds": rounds, "learning_rate": lr,
                    "repetitions": reps, "delta": delta, "B": B, "L": L},
        "uniform_bound": bound,
        "runs": rows,
        "bound_respected": all(r["max_abs_gap"] <= bound for r in rows),
    }
    return rows, bound


# ---------------------------------------------------------------------------
# experiment 3: shot noise is a DP mechanism
# ---------------------------------------------------------------------------


def binom_logpmf(N, k, p):
    return (math.lgamma(N + 1) - math.lgamma(k + 1) - math.lgamma(N - k + 1)
            + k * math.log(p) + (N - k) * math.log(1 - p))


def shot_privacy_loss(N, p, p2):
    """max_k |log P_p(k) - log P_p2(k)| for binomial counts: the exact privacy loss."""
    return max(abs(binom_logpmf(N, k, p) - binom_logpmf(N, k, p2)) for k in range(N + 1))


def experiment_3():
    rows = []
    for n in [100, 1000, 10000]:
        for N in [10, 100, 1000]:
            for mu in [0.1, 0.25]:
                delta_sens = 1.0 / n            # per-record sensitivity of the mean estimator
                p = mu + 0.5 * (1 - 2 * mu)     # a probability inside [mu, 1-mu]
                p2 = min(1 - mu, p + delta_sens)
                exact = shot_privacy_loss(N, p, p2)
                proved = N * math.log(1 + delta_sens / mu)
                linear = N * delta_sens / mu
                rows.append({"n": n, "shots": N, "mu": mu,
                             "exact_privacy_loss": exact,
                             "proved_bound_N_log": proved,
                             "linearised_bound": linear,
                             "bound_respected": exact <= proved + 1e-12})
    free = []
    for eps in [0.1, 1.0]:
        for mu in [0.1, 0.25]:
            for n in [1000, 10000]:
                free.append({"epsilon": eps, "mu": mu, "n": n,
                             "max_free_shots": math.floor(eps * mu * n)})
    RESULTS["experiment_3"] = {"privacy_loss": rows, "free_shot_budget": free,
                               "all_bounds_respected": all(r["bound_respected"] for r in rows)}
    return rows


# ---------------------------------------------------------------------------
# experiment 4: the light cone
# ---------------------------------------------------------------------------


def experiment_4(seed=3):
    """Gates acting on qubits that are never coupled to the measured qubit are irrelevant."""
    rng = random.Random(seed)
    # no entanglers: the light cone of Z_0 consists exactly of the gates acting on qubit 0
    T = 12
    circ = make_circuit(T, entangle=False)
    cone = [k for k, (_, tgt) in enumerate(circ.gates) if tgt == 0]
    outside = [k for k in range(T) if k not in cone]
    theta = [rng.uniform(-math.pi, math.pi) for _ in range(T)]
    x = [rng.uniform(-math.pi, math.pi) for _ in range(QUBITS)]
    base = model_output(circ, theta, x)
    worst = 0.0
    for _ in range(200):
        theta2 = list(theta)
        for k in outside:
            theta2[k] = rng.uniform(-math.pi, math.pi)
        worst = max(worst, abs(model_output(circ, theta2, x) - base))
    # in-cone parameters do move the output
    moved = 0.0
    for _ in range(200):
        theta3 = list(theta)
        for k in cone:
            theta3[k] = rng.uniform(-math.pi, math.pi)
        moved = max(moved, abs(model_output(circ, theta3, x) - base))
    n, delta, L, B = 200, 0.05, 0.5, math.pi
    RESULTS["experiment_4"] = {
        "gates": T, "cone": cone, "outside_cone": outside,
        "max_output_change_outside_cone": worst,
        "max_output_change_inside_cone": moved,
        "bound_with_gate_count": uniform_bound(T, n, n, delta, L, B),
        "bound_with_cone_size": uniform_bound(len(cone), n, n, delta, L, B),
    }
    return RESULTS["experiment_4"]


# ---------------------------------------------------------------------------
# experiment 5: basic versus advanced composition
# ---------------------------------------------------------------------------


def experiment_5():
    rows = []
    delta = 1e-5
    Lg = math.log(1 / delta)
    for eps in [0.05, 0.1]:
        for K in [1, 5, 10, 25, 50, 100, 200]:
            basic = K * eps
            advanced = eps * math.sqrt(2 * K * Lg) + 1.5 * K * eps ** 2
            rows.append({"epsilon_per_round": eps, "rounds": K, "delta": delta,
                         "basic_composition": basic,
                         "advanced_composition": advanced,
                         "regime_condition_holds": eps * math.sqrt(K) <= math.sqrt(2 * Lg),
                         "advanced_better": advanced < basic})
    RESULTS["experiment_5"] = rows
    return rows


# ---------------------------------------------------------------------------
# experiment 6: the i.i.d. minimax hard family
# ---------------------------------------------------------------------------


def hard_family_trial(T, n, gamma, eps, rng):
    """One run of a concrete eps-DP learner on the hard family of `PrivateMinimax.lean`.

    Data: `n` i.i.d. records `(gate index, label)`, the gate index uniform on `T` gates and the
    label agreeing with the hidden bit of that gate with probability `(1+gamma)/2`.
    Learner: per-gate majority vote, privatized by randomized response.  The blocks of records
    belonging to different gates are disjoint, so parallel composition makes the whole release
    `eps`-differentially private.
    Returned: the excess population risk `(gamma/T) * #{wrong bits}` of the released pattern,
    which is exactly the quantity the theorem lower-bounds.
    """
    w = [rng.random() < 0.5 for _ in range(T)]
    tally = [0] * T          # (# labels equal to True) - (# labels equal to False)
    for _ in range(n):
        k = rng.randrange(T)
        label = w[k] if rng.random() < (1 + gamma) / 2 else (not w[k])
        tally[k] += 1 if label else -1
    keep = math.exp(eps) / (1 + math.exp(eps))
    wrong = 0
    for k in range(T):
        if tally[k] > 0:
            guess = True
        elif tally[k] < 0:
            guess = False
        else:
            guess = rng.random() < 0.5
        if rng.random() >= keep:      # randomized response
            guess = not guess
        if guess != w[k]:
            wrong += 1
    return (gamma / T) * wrong


def experiment_6(seed=7, trials=400):
    rng = random.Random(seed)
    rows = []
    for T, n, eps in [(8, 200, 0.5), (8, 200, 1.0), (8, 1000, 0.5), (16, 2000, 1.0)]:
        gamma_star = min(1.0, T / (2 * eps * n))
        for gamma in [gamma_star, min(1.0, 2 * gamma_star)]:
            measured = sum(hard_family_trial(T, n, gamma, eps, rng)
                           for _ in range(trials)) / trials
            lower = (gamma / 2) * (1 - eps * n * gamma / T)
            rows.append({
                "gates": T, "n": n, "epsilon": eps, "margin_gamma": gamma,
                "measured_excess_risk": measured,
                "proved_lower_bound": lower,
                "optimal_margin_bound_T_over_8_eps_n": T / (8 * eps * n),
                "lower_bound_respected": measured >= lower - 1e-12,
            })
    RESULTS["experiment_6"] = rows
    return rows


# ---------------------------------------------------------------------------


def main():
    print("=" * 78)
    print("Experiment 1 & 2: federated DP training of a variational quantum circuit")
    print("=" * 78)
    rows, bound = experiment_1_and_2()
    st = RESULTS["experiment_1_2"]["setting"]
    print(f"proved uniform generalization bound (T={st['gates']}, n={st['n_train']}, "
          f"delta={st['delta']}): {bound:.4f}")
    print(f"{'epsilon':>10} {'emp risk':>10} {'test risk':>10} {'gap':>10} {'test err':>10}")
    for r in rows:
        e = "inf" if r["epsilon"] is None else f"{r['epsilon']:.1f}"
        print(f"{e:>10} {r['empirical_risk']:>10.4f} {r['test_risk']:>10.4f} "
              f"{r['generalization_gap']:>10.4f} {r['test_error_rate']:>10.4f}")
    print(f"all measured gaps within the proved bound: "
          f"{RESULTS['experiment_1_2']['bound_respected']}")

    print()
    print("=" * 78)
    print("Experiment 3: measurement shot noise as a DP mechanism")
    print("=" * 78)
    print(f"{'n':>7} {'shots':>7} {'mu':>6} {'exact loss':>12} {'proved bound':>13} {'ok':>4}")
    for r in experiment_3():
        print(f"{r['n']:>7} {r['shots']:>7} {r['mu']:>6} {r['exact_privacy_loss']:>12.5f} "
              f"{r['proved_bound_N_log']:>13.5f} {str(r['bound_respected']):>4}")

    print()
    print("=" * 78)
    print("Experiment 4: the light cone")
    print("=" * 78)
    e4 = experiment_4()
    print(f"gates: {e4['gates']}, cone: {e4['cone']}, outside: {e4['outside_cone']}")
    print(f"max |output change| when randomising gates OUTSIDE the cone: "
          f"{e4['max_output_change_outside_cone']:.3e}")
    print(f"max |output change| when randomising gates INSIDE  the cone: "
          f"{e4['max_output_change_inside_cone']:.3e}")
    print(f"confidence radius with all {e4['gates']} gates : "
          f"{e4['bound_with_gate_count']:.4f}")
    print(f"confidence radius with cone size {len(e4['cone'])}    : "
          f"{e4['bound_with_cone_size']:.4f}")

    print()
    print("=" * 78)
    print("Experiment 5: basic versus advanced composition")
    print("=" * 78)
    print(f"{'eps':>6} {'K':>5} {'basic K*eps':>13} {'advanced':>10} {'better?':>8}")
    for r in experiment_5():
        print(f"{r['epsilon_per_round']:>6} {r['rounds']:>5} {r['basic_composition']:>13.4f} "
              f"{r['advanced_composition']:>10.4f} {str(r['advanced_better']):>8}")

    print()
    print("=" * 78)
    print("Experiment 6: the i.i.d. minimax hard family, measured against the proved bound")
    print("=" * 78)
    print(f"{'T':>4} {'n':>6} {'eps':>5} {'gamma':>8} {'measured':>10} {'lower bd':>10} "
          f"{'ok':>5}")
    for r in experiment_6():
        print(f"{r['gates']:>4} {r['n']:>6} {r['epsilon']:>5} {r['margin_gamma']:>8.4f} "
              f"{r['measured_excess_risk']:>10.4f} {r['proved_lower_bound']:>10.4f} "
              f"{str(r['lower_bound_respected']):>5}")

    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")
    with open(out, "w") as f:
        json.dump(RESULTS, f, indent=2)
    print()
    print(f"results written to {out}")


if __name__ == "__main__":
    main()
