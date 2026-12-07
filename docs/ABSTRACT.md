# Abstract

**How well does a privately, collaboratively trained quantum model perform on unseen data? A two-sided excess-risk theory for federated differentially private variational quantum learning**

Several parties hold private data and want to train one variational quantum circuit together under
a differential-privacy (DP) constraint. How well should the released model be expected to do on
data it has never seen? Existing generalization bounds for variational models account for circuit
capacity but not for privacy. Private-learning theory accounts for privacy but has no quantum
structure. The federated quantum machine learning papers that combine the two are empirical and
give no population-risk guarantee. We answer the question from both sides for one explicit
variational hypothesis class.

Take a circuit with `T` trainable gates and parameters in `[-B,B]^T`, trained on `n` pooled records
split among parties that each privatize their own block. **Upper bound:** we give an `ε`-DP
algorithm and prove, assuming no convexity, that with probability `1-δ` its excess population risk
against *every* parameter in the cube is at most

`2√((T log(2m+1) + log(2/δ))/(2n)) + 5LTB/m + 2(T log(2m+1) + log(1/β))/(εn) + β`,

which is `Õ(√(T/n)) + Õ(T/(εn))` when `m = n` and `β = 1/n`.

**Lower bounds:** in the same hypothesis class, with i.i.d. data (the minimax setting), we prove:

- every `ε`-DP learner has excess risk at least `T/(8εn)`;
- every learner, private or not, has excess risk at least `(3/40)√(T/n)`;
- under approximate `(ε,δ)`-DP with `0 < ε ≤ 1` and `δ ≤ ε`, every learner has excess risk at least
  `T/(24εn)`. If also `T ≤ 4n`, one worst-case statement over a single hard family gives at least
  `½((3/40)√(T/n) + T/(24εn))`.

So the rate `Θ̃(√(T/n) + T/(εn))` is tight up to logarithmic factors for pure privacy, and for
approximate privacy when `δ ≤ ε`. The key technical step is **group privacy under a coupling**. For
a DP mechanism and a test function with values in `[0,M]`, the expected outputs on two coupled
samples differ by at most `Mε` (or `M(e^ε − 1 + δ)` under approximate DP) times the *expected*
number of differing records. Standard group privacy instead gives a factor of `e^{nε}`, which is
useless for i.i.d. data.

**Two results specific to quantum hardware:**

- **Shot noise is a privacy mechanism.** Suppose an observable's single-shot probability stays in
  `[μ, 1−μ]` and changes by at most `Δ` when one record changes. Then releasing its raw `N`-shot
  count is exactly `N log(1+Δ/μ)`-DP, and our experiments show this bound is attained. With the
  federated sensitivity `Δ = 1/n`, no added noise is needed when `N ≤ εμn`. The same `N` also sets
  the estimation error of the measured risk, so the shot count appears twice in a single
  population-risk inequality, once on each side of a shots–privacy–accuracy trade-off.
- **Barren-plateau obstruction.** The sensitivity of the parameter-shift gradient depends on the
  observable's norm, not on the size of the gradient. Resolving a gradient signal of size `G`
  privately therefore needs `n ≥ 1/(8εG)` records, which is exponential in the number of qubits on
  a plateau.

The work also covers the privacy accounting needed in practice:

- `(ε,δ)`-DP and Rényi accounting with advanced composition;
- amplification by subsampling;
- client-level privacy;
- a quantitative local-versus-central separation;
- privacy for quantum messages exchanged between parties.

Every theorem is machine-checked in Lean 4, with no unproved steps and no added axioms. A
simulation study calibrates the constants on the hard family. Four different private learners
(exponential mechanism, DP-SGD with parameter-shift gradients, output perturbation and randomized
response) all measure within a factor of two of the proved lower bound. The explicit upper bound,
however, is numerically vacuous at the sample sizes we can simulate (a few thousand records).

**Open problems:**

- whether dense circuits, where every record affects every gate, reach the `√T/(εn)` rate that
  approximate DP usually allows;
- sharper constants through chaining;
- composition when the parties share entanglement.
