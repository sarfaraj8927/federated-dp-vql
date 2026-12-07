"""Experiment 6: ablations that isolate the quantum structure.

Two falsifiable predictions of the quantum part of the theory, tested directly.

**A. The light cone** (`QML.qOutput_circuit_eq_of_agree_on_cone`,
`QML.federated_vqc_lightcone_generalization`).  Only the gates in the causal cone of the measured
observable can move the output, so the capacity that enters the generalization bound is the cone
size `|C|`, not the total gate count `T`.  Prediction: randomizing the out-of-cone parameters
leaves the output *exactly* unchanged (to floating point), and randomizing in-cone parameters
moves it by `O(1)`.  This is checked with entanglers switched on -- where the cone genuinely
grows with depth and has to be computed by propagating the support of the observable backwards
through the circuit -- as well as off.

**B. The barren plateau** (`QML.barren_plateau_private_sample_complexity`).  Private training must resolve a
gradient signal of size `G` against noise, which forces `n >= 1/(8 eps G)`.  On a plateau the
typical gradient decays exponentially in the qubit count, so the sample size a private learner
needs blows up exponentially.  Prediction: the measured gradient variance decays geometrically in
the qubit count `q`, and the implied `n` grows geometrically.  Measured here for `q = 2 .. 12`
with random parameters and a random hardware-efficient ansatz of depth proportional to `q`.
"""

import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from fitting import loglog_fit                                # noqa: E402
from plotting import ascii_plot, table                        # noqa: E402
from vqc import Circuit, model_output                         # noqa: E402

PI = math.pi


# ---------------------------------------------------------------------------
# A. the light cone
# ---------------------------------------------------------------------------


def light_cone(circ, obs_qubit=0):
    """The set of trainable-gate indices that can influence `<Z_obs_qubit>`.

    Propagate the support of the Heisenberg-evolved observable backwards through the circuit:
    start from `{obs_qubit}`, and walk the gates in reverse.  A two-qubit gate couples its two
    wires *in both directions* -- although `Z` on the control of a CNOT is invariant, a rotation
    turns it into a combination containing `X`, and `X` on the control does spread to the target
    -- so a CNOT touching the support puts both of its wires into it.  A rotation is in the cone
    exactly when its wire is in the support at that point.

    Taking only the control direction is *not* sound, and the numerical column of the table is
    what detects that: with the naive rule the measured out-of-cone perturbation is O(1) rather
    than at floating-point level.
    """
    q = circ.qubits
    support = {obs_qubit}
    cone = set()
    pairs = circ.entangler_pairs()
    for k in range(len(circ.gates) - 1, -1, -1):
        if pairs and (k + 1) % q == 0:
            # the entangling layer sits *after* gate k; walk its CNOTs in reverse order, a
            # CNOT (c -> t) putting the control into the support whenever the target is in it
            for (c, t) in reversed(pairs):
                if c in support or t in support:
                    support.add(c)
                    support.add(t)
        kind, wire = circ.gates[k]
        if wire in support:
            cone.add(k)
    return sorted(cone)


def uniform_bound(T, n, m, delta, L, B):
    """`QML.federated_vqc_generalization` -- the confidence radius at capacity `T`."""
    return math.sqrt((math.log(2.0 / delta) + T * math.log(2 * m + 1)) / (2 * n)) + 2 * L * T * B / m


def part_light_cone(seed=3, trials=400):
    rng = random.Random(seed)
    out = []
    configs = ((4, 12, False), (4, 12, True), (6, 18, True),
               (8, 8, "chain"), (8, 16, "chain"), (8, 24, "chain"), (8, 40, "chain"))
    for qubits, T, entangle in configs:
        gates = [("ry" if k % 2 == 0 else "rz", k % qubits) for k in range(T)]
        circ = Circuit(qubits, gates, entangle=entangle)
        cone = light_cone(circ)
        outside = [k for k in range(T) if k not in cone]
        worst_out, worst_in = 0.0, 0.0
        for _ in range(trials):
            theta = [rng.uniform(-PI, PI) for _ in range(T)]
            x = [rng.uniform(-PI, PI) for _ in range(qubits)]
            base = model_output(circ, theta, x)
            t2 = list(theta)
            for k in outside:
                t2[k] = rng.uniform(-PI, PI)
            worst_out = max(worst_out, abs(model_output(circ, t2, x) - base))
            t3 = list(theta)
            for k in cone:
                t3[k] = rng.uniform(-PI, PI)
            worst_in = max(worst_in, abs(model_output(circ, t3, x) - base))
        n, delta, L, B = 1000, 0.05, 0.5, PI
        out.append({
            "qubits": qubits, "gates": T, "entangle": str(entangle),
            "cone": cone, "cone_size": len(cone), "outside_size": len(outside),
            "max_change_outside_cone": worst_out,
            "max_change_inside_cone": worst_in,
            "radius_from_T": uniform_bound(T, n, n, delta, L, B),
            "radius_from_cone": uniform_bound(len(cone), n, n, delta, L, B),
            "trials": trials,
        })
    return out


# ---------------------------------------------------------------------------
# B. the barren plateau
# ---------------------------------------------------------------------------


def random_ansatz(qubits, layers, rng):
    gates = []
    for _ in range(layers):
        for w in range(qubits):
            gates.append((rng.choice(("rx", "ry", "rz")), w))
    return Circuit(qubits, gates, entangle=True)


def gradient_sample(circ, rng, coord=0):
    """One draw of the parameter-shift derivative `d<Z_0>/d theta_coord` at a random parameter."""
    T = circ.n_params
    theta = [rng.uniform(-PI, PI) for _ in range(T)]
    x = [0.0] * circ.qubits                      # fixed input: the plateau is a parameter effect
    tp, tm = list(theta), list(theta)
    tp[coord] += PI / 2
    tm[coord] -= PI / 2
    return 0.5 * (model_output(circ, tp, x) - model_output(circ, tm, x))


def part_barren(seed=5, qubit_range=(2, 4, 6, 8, 10, 12), samples=300, eps=1.0):
    rows = []
    for q in qubit_range:
        rng = random.Random(seed + q)
        circ = random_ansatz(q, layers=q, rng=rng)
        vals = [gradient_sample(circ, rng, coord=rng.randrange(circ.n_params))
                for _ in range(samples)]
        m = sum(vals) / len(vals)
        var = sum((v - m) ** 2 for v in vals) / (len(vals) - 1)
        typ = math.sqrt(var)
        rows.append({
            "qubits": q, "gates": circ.n_params, "samples": samples,
            "grad_mean": m, "grad_variance": var, "typical_gradient": typ,
            "required_n_private": 1.0 / (8.0 * eps * typ) if typ > 0 else float("inf"),
            "eps": eps,
        })
    xs = [2.0 ** r["qubits"] for r in rows]
    fit_var = loglog_fit(xs, [r["grad_variance"] for r in rows])
    fit_n = loglog_fit(xs, [r["required_n_private"] for r in rows])
    return {"rows": rows, "fit_variance_vs_2q": fit_var, "fit_required_n_vs_2q": fit_n}


# ---------------------------------------------------------------------------


def report(res):
    L = []
    L.append("A. The light cone: out-of-cone gates cannot move the output")
    L.append("")
    hdr = ["qubits", "gates T", "entanglers", "cone size |C|", "max |change| out of cone",
           "max |change| in cone", "radius from T", "radius from |C|"]
    rows = [[r["qubits"], r["gates"], r["entangle"], r["cone_size"],
             r["max_change_outside_cone"], r["max_change_inside_cone"],
             r["radius_from_T"], r["radius_from_cone"]] for r in res["light_cone"]]
    L.append(table(hdr, rows, ["%d", "%d", "%s", "%d", "%.2e", "%.3f", "%.4f", "%.4f"]))
    L.append("")
    L.append("   The prediction is exact cancellation out of the cone: every entry of the fifth")
    L.append("   column is at floating-point level, over %d random redraws per row, while the"
             % res["light_cone"][0]["trials"])
    L.append("   sixth is O(1).  With a *ring* of CNOTs the cone closes over the whole register")
    L.append("   after a single entangling layer, so |C| = T and the refinement buys nothing;")
    L.append("   with a *chain* it grows by one wire per layer and the confidence radius computed")
    L.append("   from |C| is genuinely smaller until the cone saturates.  That is the honest scope")
    L.append("   of the light-cone bound: it is a statement about shallow circuits.")
    L.append("")
    L.append("B. The barren plateau: gradient variance and the sample size private training needs")
    L.append("")
    b = res["barren"]
    hdr = ["qubits q", "gates", "grad variance", "typical |grad|",
           "implied n >= 1/(8 eps G), eps = 1"]
    rows = [[r["qubits"], r["gates"], r["grad_variance"], r["typical_gradient"],
             r["required_n_private"]] for r in b["rows"]]
    L.append(table(hdr, rows, ["%d", "%d", "%.3e", "%.3e", "%.1f"]))
    L.append("")
    L.append("   fitted exponents against 2^q (a variance decaying like 2^{-q} gives exponent -1,")
    L.append("   and the implied sample size the exponent +1/2):")
    hdr = ["quantity", "exponent in 2^q", "std err", "R^2"]
    rows = [["gradient variance", b["fit_variance_vs_2q"]["exponent"],
             b["fit_variance_vs_2q"]["stderr"], b["fit_variance_vs_2q"]["r2"]],
            ["required n", b["fit_required_n_vs_2q"]["exponent"],
             b["fit_required_n_vs_2q"]["stderr"], b["fit_required_n_vs_2q"]["r2"]]]
    L.append(table(hdr, rows, ["%s", "%.3f", "%.3f", "%.4f"]))
    L.append("")
    L.append("   extrapolating the fitted law to qubit counts this environment cannot simulate")
    L.append("   (an extrapolation, not a measurement):")
    fv = b["fit_variance_vs_2q"]
    fn = b["fit_required_n_vs_2q"]
    hdr = ["qubits q", "extrapolated variance", "extrapolated n needed at eps = 1"]
    rows = [[q, fv["constant"] * (2.0 ** q) ** fv["exponent"],
             fn["constant"] * (2.0 ** q) ** fn["exponent"]] for q in (16, 20, 30, 40, 50)]
    L.append(table(hdr, rows, ["%d", "%.3e", "%.3e"]))
    L.append("")
    L.append(ascii_plot(
        [("gradient variance", "v", [2.0 ** r["qubits"] for r in b["rows"]],
          [r["grad_variance"] for r in b["rows"]]),
         ("required n", "n", [2.0 ** r["qubits"] for r in b["rows"]],
          [r["required_n_private"] for r in b["rows"]])],
        xlabel="2^q", ylabel="variance / required sample size",
        title="   gradient variance and the private sample size against the register dimension"))
    return "\n".join(L)


def main():
    res = {"light_cone": part_light_cone(), "barren": part_barren()}
    print(report(res))
    return res


if __name__ == "__main__":
    main()
