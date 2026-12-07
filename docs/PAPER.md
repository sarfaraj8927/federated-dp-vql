# Federated differentially private variational quantum learning: a two-sided excess-risk theory

*A theory paper draft whose every stated theorem is machine-checked in Lean 4
(`RequestProject/QML/`, builds with no `sorry`, standard axioms only).*

---

## Abstract

When several parties collaboratively train a quantum model under a privacy constraint, how
accurately can the result be expected to perform on unseen data? We answer this with a two-sided
excess population-risk theory for federated differentially private training of variational quantum
circuits (VQCs), formalized end to end.

For a circuit with `T` trainable gates and parameters in the cube `[-B,B]^T`, trained on `n`
pooled records split among parties that each privatize their own block, we exhibit a concrete
`ε`-differentially private algorithm and prove that, with probability `1-δ`, its expected
population risk exceeds that of *every* parameter of the cube by

  `2 √( (T log(2m+1) + log(2/δ)) / (2n) ) + 5 L T B / m + 2 (T log(2m+1) + log(1/β)) / (ε n) + β`,

i.e. `Õ(√(T/n)) + Õ(T/(ε n))` at `m = n`, `β = 1/n`, with no convexity of the training landscape
assumed. Matching impossibility results are proved for the *same* explicit variational model
class and — the main new result of this version — in the genuine **i.i.d. minimax** setting, where
the learner receives `n` records drawn i.i.d. from a hard distribution rather than a fixed data
set: `Ω(T/(ε n))` for every `ε`-differentially private learner, and `Ω(√(T/n))` for every learner
at all, both inside one and the same hard family, so that the rate `Θ̃(√(T/n)) + Θ̃(T/(ε n))` is
closed from both sides for one learning problem. The tool that makes the i.i.d.
statement possible is *group privacy under a coupling*: an `ε`-DP mechanism's expectations of a
`[0,M]`-valued test function on two coupled samples differ by at most `M ε` times the **expected**
Hamming distance, replacing the vacuous worst-case factor `e^{n ε}`.

Two results are quantum-specific. Measurement **shot noise is itself a DP mechanism**: reporting
the raw `N`-shot count of an observable whose single-shot probability has per-record sensitivity
`Δ` and stays in `[μ, 1-μ]` is exactly `N log(1+Δ/μ)`-DP, so with the federated sensitivity
`Δ = 1/n` no artificial noise at all is needed whenever `N ≤ ε μ n`; and since the same `N`
controls the estimation error of the risk the experimenter can actually measure, the shot count
enters one population-risk inequality twice, with opposite signs — a shots–privacy–accuracy
budget. Second, a **barren-plateau obstruction**: because the parameter-shift gradient's
sensitivity is set by `‖O‖` and not by the gradient magnitude `G`, private training needs
`n ≥ 1/(8 ε G)` records, i.e. `2^{Ω(q)}/ε` on a plateau.

Around this core the development carries a realistic privacy model — `(ε,δ)`-DP with generalization
(`gap ≤ e^ε - 1 + δ`), Rényi accounting and advanced composition `ε√(2K log(1/δ)) + (3/2)Kε²`,
amplification by subsampling, client-level privacy with its exact conversion factor, a quantitative
`√n` local-versus-central separation, and privacy for quantum messages defined by a C\*-algebraic
likelihood ratio — an efficient (runnable) output-perturbation mechanism to replace the grid
enumeration, and verified numerics showing the bounds are non-vacuous at the circuit sizes people
run.

---

## 1. Introduction

### 1.1 The question

Federated quantum machine learning is usually studied empirically: parties hold private data, a
variational circuit is trained by a protocol that privatizes each party's contribution, and test
accuracy is measured. The theoretical question behind it is an excess-risk question. Fix a model
class and a privacy budget; how much worse than the best model in the class must a private
federated learner be, as a function of the number of trainable gates `T`, the sample size `n` and
the budget `ε`? An answer has to come in two halves — an algorithm with a guarantee, and a proof
that no algorithm does better.

### 1.2 What this development contributes

The defensible core, in the order we would defend it:

1. **A two-sided rate inside one variational model class.** `QubitModel.lean` fixes an explicit
   `T`-gate circuit whose measured value is `± cos 2θ_k` in closed form; the upper bounds of §3 and
   the lower bounds of §4 are then statements about that same hypothesis class rather than about a
   generic class and an unrelated mean-estimation problem. The private lower bound comes in a
   fixed-design form (§4.4) and, new here, in an **i.i.d. minimax** form (§4.5); the statistical
   `Ω(√(T/n))` bound is proved in the same i.i.d. family (§4.6), so both halves of the rate are
   lower bounds for one and the same learning problem.
2. **Group privacy under a coupling** (§4.5), the technique behind that minimax bound. It is
   generic — any finite alphabet, any mechanism — and is what lets an Assouad argument survive the
   passage from a fixed hard data set to i.i.d. sampling.
3. **The shots–privacy–accuracy budget** (§5.2): one population-risk inequality in which the shot
   count appears both as the source of the privacy guarantee and as the estimation error of the
   measurable risk. With it, exact finite-`N` binomial privacy and the exact `1/n` per-record
   sensitivity of the federated observable estimator (§5.1).
4. **The artifact.** Everything stated is machine-checked, with explicit constants: no `sorry`, no
   added axioms, and the numerical instances of §7 are proved rather than evaluated.

Section 8 states carefully, against the literature review in `RELATED_WORK.md`, which of the
remaining results are quantum analogues of known classical theorems and which are recombinations;
§9 lists the limitations, and §10 what is still open.

---

## 2. Setting and threat model

`m` parties hold disjoint blocks of a pooled sample `S = (z_1,…,z_n)` drawn i.i.d. from `D`. The
model is a variational circuit `U(θ) = Π_k V_k exp(i θ_k G_k)` with `T` trainable gates and a
measured observable `O`; the loss `ℓ_θ(z) ∈ [0,1]` compares `⟨O⟩_θ` with the label in `z` through a
`λ`-Lipschitz comparison function.

**Trust model.** All statements are in the *central* model unless said otherwise: each party
applies its own mechanism to its own records and the server post-processes. This is exactly the
hypothesis of parallel composition (`QML.DP.isDP_pi_of_local`): the budget does not accumulate over
parties. The *local* model is strictly stronger and implies the central guarantee with the same
`ε` (`QML.DP.isDP_localModel`, the finest-partition instance); §6.5 quantifies how much is lost by
insisting on it.

**Neighbouring** data sets differ in one record (`QML.DP.Neighbouring`); privacy is with respect to
the entire transcript, including all `K` rounds (`QML.DP.adaptiveDist`). Client-level privacy —
hiding the participation of a whole party — is treated in §6.4.

**Circuit continuity** (`Circuit.lean`). `‖exp(i s G) − exp(i t G)‖ ≤ ‖G‖|s−t|`, a telescoping
bound `‖U(θ)−U(θ′)‖ ≤ Σ_k‖G_k‖|θ_k−θ′_k|` for the layered circuit, and `2‖O‖`-Lipschitz dependence
of the measured expectation value, in an arbitrary unital C\*-algebra — so the constants never
depend on the Hilbert-space dimension, only on the number of trainable gates.

---

## 3. Upper bounds

### 3.1 Capacity: uniform convergence over the parameter cube

`Covering.lean` builds the grid net of `[-B,B]^T`: `(2m+1)^T` points with `ℓ¹` covering radius
`T B/m`. Hoeffding plus a union bound over the net (`Concentration.lean`) and the Lipschitz
property of §2 give `QML.federated_vqc_generalization`: with probability at least `1-δ` over the
pooled sample, *every* parameter vector — in particular the one returned by an arbitrary
collaborative protocol, with any privatization, aggregation, number of rounds and internal
randomness — satisfies

  `population risk ≤ empirical risk + √(log(2(2m+1)^T/δ)/(2n)) + 2 L T B/m`,

which at `m = n` is `Õ(√(T log n / n))`. Accuracy on unseen data is governed by the **number of
trainable gates, not the dimension of the Hilbert space**.

The capacity term is intrinsic to the class, not an artifact of the net: `QML.paramCube_net_card_lower`
shows every `γ`-net of `[-B,B]^T` in `ℓ¹` with `2γ < B/m` has at least `(2m+1)^T` points.
`Rademacher.lean` re-derives the same term without a union bound: the empirical Rademacher
complexity is developed from scratch — the exact Rademacher mgf `∏ 2 cosh a_i`
(`QML.sum_exp_radSign`), its sub-Gaussian bound, and hence **Massart's finite class lemma**
`QML.massart_finite_class`, `Rad_n(F) ≤ M √(2 log|F|/n)` — and `QML.empRad_gridNet_le` gives
`Rad_n ≤ M √(2T log(2m+1)/n)`.

### 3.2 Privacy itself implies generalization

`QML.DP.federated_dp_generalization`: if each party privatizes its own block with an `ε`-DP
mechanism and the server aggregates arbitrarily, the expected generalization gap of the released
model is at most `e^ε − 1 ≈ ε` — no dependence on the number of parties, the model size or the
sample size. The proof is the resampling/exchangeability argument. Two strengthenings:

* **Approximate DP** (`ApproxDP.lean`). `QML.DP.IsApproxDP` is `(ε,δ)`-DP in expectation form
  (equivalent to the event form on finite alphabets; `QML.DP.IsApproxDP.event` gives one
  direction), with post-processing and adaptive two-fold composition; the substantive part is
  `QML.DP.approxDP_expected_generalization_le`, expected gap `≤ e^ε − 1 + δ`.
* **Client level** (`ClientLevel.lean`). `QML.DP.clientDP_expected_generalization_le` gives the
  same `e^ε − 1` bound under the stronger client-level threat model of §6.4.

So privacy noise can only affect the empirical risk that is achieved, never the gap; the two
mechanisms of §3.1 and §3.2 are complementary, and `Unified.lean` states them in one probability
space: `QML.unified_expected_generalization_le`, for a finite alphabet and any learner whose output
decodes into the parameter cube,

  `expected gap ≤ min (rad + δ, e^ε − 1)`,

`rad` the uniform-convergence radius, `δ` the mass of the bad-sample event, the second term only if
the learner is `ε`-DP. (Bridging the settings needs `QML.FinDist.toMeasure` and
`QML.FinDist.integral_sampleMeasure_eq_expect`; before it, reading the two bounds as a minimum was
an informal synthesis.)

### 3.3 The algorithm and the end-to-end excess-risk theorem

`QML.privateERM` (`PrivateERM.lean`, `ExpMech.lean`): the exponential mechanism with utility
`-R̂_S(θ)` and inverse temperature `η = ε n/2`, over the `(2m+1)^T` grid points of the cube. Two
lemmas make the constants exact:

* **Sensitivity** (`QML.empRisk_sensitivity`): for a `[0,1]`-valued loss and neighbouring `S, S'`,
  `|R̂_S(θ) − R̂_{S'}(θ)| ≤ 1/n`. Exactly `1/n`, no hidden constants.
* **Privacy** (`QML.isDP_privateERM`): hence `privateERM` is exactly `ε`-DP, for *any* loss
  landscape, convex or not.

Its utility (`QML.privateERM_excess_empRisk`) is, for every sample and every grid point `j₀`,
`E[R̂_S(θ̂)] ≤ R̂_S(θ(j₀)) + 2 log((2m+1)^T/β)/(ε n) + β`: the `Õ(T/(ε n))` price of pure `ε`-DP.
Combining with §3.1 through the decomposition `QML.excess_popRisk_le_of_uniform` gives the headline
theorem `QML.federated_private_excess_risk`: with probability at least `1-δ`, for every
`θ* ∈ [-B,B]^T`,

  `E[R_D(θ̂)] ≤ R_D(θ*) + 2√(log(2(2m+1)^T/δ)/(2n)) + 5 L T B/m + 2 log((2m+1)^T/β)/(ε n) + β.`

With `m = n`, `β = 1/n`: **excess population risk `≲ Õ(√(T/n)) + Õ(T/(ε n))`**, and *privacy is
free* — the privacy term is dominated by the statistical term — as soon as `ε ≳ √(T/n)·log(...)`,
in particular for constant `ε` and moderate `T`.

**The gradient algorithm, honestly** (`Optimization.lean`). Practitioners run noisy gradient
descent on a non-convex landscape. We prove only what is true: the exact per-step descent
inequality (`QML.noisyGD_descent`), convergence to a stationary point
`min_{t<K} ‖∇R̂(θ_t)‖² ≤ 2 L_s (R̂(θ_0) − R̂_inf)/K + ζ²` (`QML.noisyGD_stationary`), and, *under a
local Polyak–Łojasiewicz condition only*, linear convergence to an `ζ²/(2μ)` neighbourhood
(`QML.noisyGD_PL`). No claim of convergence to a global minimum is made, and the theorem above
does not rely on any of this.

### 3.4 An efficient mechanism (`DiscreteLaplace.lean`, `EfficientMechanism.lean`)

The exponential mechanism must enumerate `(2m+1)^T` grid points, so nobody can run it. The
algorithm people do run is output perturbation: train, then release the parameter vector with
independent noise on each coordinate — `O(T)` work on top of training.

* `QML.DP.dlap` — the **circular (wrapped) discrete Laplace distribution** on `ZMod M`. Wrapping
  makes the normalizing constant independent of the centre, so the mechanism is exactly, not
  approximately, private on a finite alphabet (a truncated two-sided geometric is not);
  `QML.DP.dlap_prob_le` is the shift bound `e^{α d}`.
* `QML.DP.paramDist_minimizer_le` — **stability of the regularized minimizer**: under a quadratic
  growth condition of modulus `lam`, two samples differing in one record have minimizers at `ℓ^∞`
  distance at most `2L/(lam·n)`. Only the growth inequality is used — no differentiability, no
  convexity.
* `QML.DP.isDP_outputPerturb`, `QML.DP.isDP_effMech` — the coordinate-wise mechanism is exactly
  `αΔ`-DP for `Δ` the `ℓ¹` sensitivity of the encoded parameter, hence `α(Δp/h + T)`-DP for the
  encoding with step `h`; `QML.DP.isRDP_effMech` gives the Rényi bound.
* `QML.DP.effMech_excess_empRisk`, `QML.DP.effMech_excess_popRisk` — **utility**: with probability
  at least `1 − T·M·e^{-α t}` the released parameter has empirical risk at most that of any
  reference parameter plus its regularizer plus the optimization error `L h T (t + 1/2)`, and
  population risk at most the same plus `2·gap`. Unlike the exponential mechanism this needs the
  growth assumption — the standard trade-off in the private-ERM literature.

### 3.5 Removing the idealizations

* **No hard parameter constraint** (`WeightDecay.lean`). Real pipelines add an `ℓ²` penalty rather
  than a box. For `J_λ(θ) = R̂_S(θ) + (λ/2)‖θ‖²` and a `[0,1]`-valued loss, any `θ̂` with
  `J_λ(θ̂) ≤ J_λ(0) + s` satisfies `‖θ̂‖² ≤ 2(1+s)/λ` (`QML.weightDecay_sqNorm_le`) — no convexity,
  smoothness or optimality used, and a privatized protocol only has to meet the inequality with `s`
  the slack its noise costs. Hence `QML.weightDecay_mem_paramCube`, and
  `QML.federated_weightDecay_generalization`: for **unconstrained** federated training,
  `population risk ≤ empirical risk + √(log(2(2m+1)^T/δ)/(2n)) + 2 L T √(2(1+s)/λ)/m`.
* **Unbounded losses** (`SubGaussian.lean`). `QML.SubGaussianLoss D g v` requires only a
  `v`-sub-Gaussian tail around the mean (a `[0,1]` loss is `1/4`-sub-Gaussian). The whole chain
  survives — tail bound `2exp(−n t²/(2v))`, union bound, and
  `QML.federated_subGaussian_generalization`: with probability `1-δ` every parameter of the cube has
  gap at most `√(2 v log(2(2m+1)^T/δ)/n) + 2 L T B/m`. The `√(T/n)` rate is unchanged; only the
  range of the loss is replaced by its sub-Gaussian scale.
* **Light cones** (`LightCone.lean`). `QML.LightCone` is the algebraic form of "gate `k` is outside
  the causal cone of `O`": `G_k` commutes with the observable pulled back to just before that gate.
  Under it `QML.qOutput_circuit_eq_of_agree_on_cone` shows the measured value depends on the
  parameters only through the cone, and `QML.federated_vqc_lightcone_generalization` replaces `T`
  by the cone size `|C|`: `√(log(2(2m+1)^{|C|}/δ)/(2n)) + 2 L |C| B/m`. For a local observable and
  a shallow circuit `|C| ≪ T`, an improvement exponential in the depth saved.
* **Non-identical parties** (`Heterogeneous.lean`). `QML.DP.popRisk_target_le_mixture`: the risk on
  the deployment distribution exceeds the weighted risk of the parties by at most
  `Σ_j w_j TV(D_j, D_target)` — an additive bias no amount of data removes.
* **Client drift** (`ClientDrift.lean`). That is a distribution-shift statement; the optimization
  pathology is separate. For local gradient descent with step `η`, gradient dissimilarity `ζ` and
  smoothness `Ls`: `QML.localGD_drift_le` gives `‖x_i^k − y^k‖ ≤ (ζ/Ls)((1 + ηLs)^k − 1)`,
  `QML.localGD_drift_le_of_small_step` gives `≤ 3ηζτ` in the usual regime `η Ls τ ≤ 1`, and
  `QML.popRisk_localGD_le` prices it: the population risk of the drifted local model exceeds the
  centralized one by at most `L` times the drift.

---

## 4. Lower bounds

Throughout this section the target is the same quantity the upper bounds control: expected excess
risk of whatever the protocol releases, after an arbitrary decoding into circuit parameters.

### 4.1 Statistical: `Ω(1/√n)` and `Ω(√(T/n))`

`StatLowerBound.lean`: a Le Cam two-point construction with `Bernoulli(1/2 ± 1/(16√n))`, `χ²`
tensorization (`QML.DP.chiSq_sampleDist`) and Cauchy–Schwarz gives overlap `≥ 0.86`, hence
`QML.DP.stat_lower_bound_sqrt_n`: every learner suffers expected excess risk `≥ 1/(20√n)` on one of
the two distributions.

`Assouad.lean` upgrades this to the right `T`-dependence. A `T`-parameter model encodes `T`
independent binary decisions; give the learner `m = n/T` records per decision, so decision `k` is
supported by only `n/T` records and at separation `a ≍ 1/√m` it is undecidable. Averaging over the
`2^T` sign vectors (`QML.DP.assouad_average_lower`, Assouad's lemma, proved from a generic two-point
inequality `QML.DP.two_point_generic` and the single-block overlap identity
`QML.DP.overlap_pi_of_eq_off`) gives `QML.DP.assouad_lower_bound_sqrt_T_div_n`: every learner
suffers expected excess risk `≥ (1/20)√(T/n)`, and `QML.DP.assouadTestRisk_sub` certifies that the
quantity bounded really is the excess `0-1` risk. This matches the statistical term of §3.3 in both
`n` and `T`.

### 4.2 Privacy: `Ω(1/(εn))` and `Ω(T/(εn))`

`LowerBounds.lean`: group privacy (`QML.DP.IsDP.group`) and a packing argument (`QML.DP.dp_packing`:
`M β ≤ e^{kε}` for `M` disjoint targets at Hamming distance `k`) give
`QML.DP.dp_mean_estimation_lower`: any `ε`-DP estimator of the mean of `n` bits that is
`α`-accurate with probability `2/3` has `α ≥ 1/(16 ε n)` for `1/n ≤ ε ≤ 1/8`.

`DimensionLower.lean` supplies the dimension. Take the `2^T` data sets `blockData n t T w` indexed
by `w ∈ {0,1}^T`: they agree outside a common block of `t` records, and their empirical mean vectors
`QML.DP.dataMean_blockData` are the `2^T` well-separated points `(t/n)·w`. Group privacy across the
`t` differing records forces `2^T β ≤ exp(t ε)` (`QML.DP.dp_mean_vector_packing`), so an `ε`-DP
mechanism estimating the mean vector to `ℓ^∞` accuracy `α` with confidence `β` must have
`t/n ≤ 2α` for every admissible radius; choosing `t ≈ (T log 2 + log β)/ε` gives
`QML.DP.dp_mean_vector_lower_explicit`, `α ≥ ((T log 2 + log β)/ε − 1)/(2n) = Ω(T/(εn))`.

### 4.3 The explicit model class (`QubitModel.lean`)

The bounds so far are about mean estimation; to compare them with §3 they must hold for the same
hypothesis class. `QubitModel.lean` builds one inside `vqcLoss`:

* `QML.exp_smul_of_sq_eq_one` — in any complete normed `ℂ`-algebra, `exp(z g) = cosh z + sinh z·g`
  when `g² = 1`, proved by transporting the exponential along the homomorphism determined by the
  spectral idempotents `(1 ± g)/2`; hence `gate_eq_of_sq_eq_one`, `exp(i t G) = cos t + i sin t G`.
* `QML.qubitOutput_eq` — for the controlled-rotation architecture on `QReg T = ℂ^{Fin T × Bool}`
  (a `T`-level index register plus a data qubit), the measured expectation value on the
  basis-encoded record `(k,b)` is `± cos(2θ_k)`, the sign being the label bit; hence
  `QML.qubitLoss_eq`, `qubitLoss_unitLoss` (values in `[0,1]`) and `qubitLoss_paramLipschitz`
  (`1`-Lipschitz), so **the upper bounds of §3 apply verbatim to this class**.

### 4.4 A private lower bound inside that class, fixed design (`VQCLowerBound.lean`)

* `QML.packSample` — the hard family: `T` blocks of `p` records, block `k` naming gate `k`, labels
  balanced up to a margin `2t/p` whose direction is a hidden bit `w k`. Flipping one hidden bit
  changes exactly `2t` records (`QML.diffCount_packSample_flip`), and `QML.empRisk_packSample`
  computes the empirical risk exactly as `(1 − margin)/2` plus a sum of per-coordinate costs that
  cannot be small for a bit and its flip simultaneously; `(1 − margin)/2` is attained inside the
  cube by `QML.optParam`.
* `QML.vqc_private_excess_lower` — **Assouad plus group privacy**: for every `ε`-DP mechanism and
  every decoding, some hidden pattern forces expected excess empirical risk `≥ margin/(1 + e^{2tε})`.
* `QML.vqc_private_excess_lower_explicit` — at `t = ⌈1/(2ε)⌉` and `n = Tp` records this is
  `1/((1 + e³)εp) = T/((1 + e³)εn)`, matching the `Õ(T/(εn))` upper bounds of §3.3 and §3.4 up to
  the constant `1 + e³`, for one and the same model class.
* `QML.packDist`, `QML.expect_packDist_eq_empRisk`, `QML.vqc_private_population_lower` — the hard
  data set is the *exact* empirical distribution of a distribution on the alphabet (uniform gate
  index, biased label), so the bound also reads as a lower bound on the expected **population**
  risk of the released model.

The caveat is that the mechanism is handed one deterministic data set: this is a fixed-design
statement, not a minimax one over i.i.d. samples.

### 4.5 The i.i.d. private minimax bound (`PrivateMinimax.lean`)

This section removes that caveat.

**The obstacle.** Under i.i.d. sampling the learner sees `S ~ P_w^n`. Two hidden patterns `w`, `w'`
differing in one bit give product distributions whose supports contain pairs of samples at Hamming
distance `n`, so the worst-case group-privacy factor `e^{n ε}` is vacuous and the argument of §4.4
does not transfer.

**The tool: group privacy under a coupling.** Two generic lemmas, for any finite alphabet and any
mechanism:

* `QML.DP.IsDP.expect_diff_le_of_diffCount` — for an `ε`-DP mechanism `A`, a test function with
  values in `[0,M]` and data sets at Hamming distance `≤ k`,
  `E_{A(S)}f − E_{A(S')}f ≤ M(1 − e^{-kε}) ≤ M k ε`. The intermediate form is the
  total-variation version of group privacy, and it is what stays meaningful when `k ε` is small
  even though `e^{k ε}` is large.
* `QML.DP.IsDP.expect_diff_le_coupling` — averaging over any coupling `C` (a distribution on a
  common randomness space and two readings `X`, `Y` of it),

  `E_C E_{A(X)}f − E_C E_{A(Y)}f ≤ M ε · E_C[ Hamming(X, Y) ]`,

  the **expected** Hamming distance, not the worst case.

**The hard family, in distributional form.** `QML.hardDist T γ w` draws a uniform gate index `k`
and a label agreeing with the hidden bit `w k` with probability `(1+γ)/2`. It is presented as the
pushforward of a common randomness source `QML.noiseDist T γ` on triples (gate, fallback label,
tilt flag) along a decoding map `QML.encode w`, and that presentation *is* the coupling: two
patterns differing in one bit decode differently only when the tilt flag fires on the flipped gate,
an event of probability `γ/T` (`QML.expect_noiseDist_disagree`). Two supporting lemmas make the
i.i.d. structure work: `QML.DP.expect_sampleDist_map` (an i.i.d. sample from a pushforward is the
coordinatewise pushforward of an i.i.d. sample — this is what turns a coupling of single draws into
a coupling of whole samples) and `QML.DP.expect_sampleDist_apply`. Together they give
`QML.expect_diffCount_coupled`: the expected Hamming distance between the two coupled samples is
exactly `n γ / T`.

**The risk.** `QML.expect_hardDist_qubitLoss` computes the population risk of any parameter under
`hardDist` exactly as `(1−γ)/2 + Σ_k coordCost`, the same per-coordinate Assouad costs as in §4.4;
`(1−γ)/2` is the optimum (`QML.expect_hardDist_ge`) and is attained inside the parameter cube by
`QML.optParam w` (`QML.expect_hardDist_optParam`).

**The theorem.** `QML.vqc_private_iid_minimax`: for every `ε`-DP mechanism `A` receiving `n`
records drawn i.i.d. from `hardDist T γ w` and every decoding `dec`, there is a hidden pattern `w`
with

  `E_{S ~ hardDist_w^n} E_{o ~ A(S)} [ risk_w(dec o) ] − (1−γ)/2 ≥ (γ/2)(1 − ε n γ / T)`,

the expectation over the i.i.d. sample **and** the mechanism's randomness. Optimizing the margin at
`γ = T/(2εn)` (legitimate once `T ≤ 2εn`) gives `QML.vqc_private_iid_minimax_explicit`:

  **`excess population risk ≥ T / (8 ε n)`.**

Together with §3.3 this pins the price of privacy for this variational class down to a constant
factor in the genuine minimax sense: `Θ̃(T/(εn))`, upper and lower bound in the same i.i.d. setting
and the same hypothesis class.

### 4.6 The i.i.d. statistical minimax bound in the same family (`StatMinimax.lean`)

The statistical `Ω(√(T/n))` bound of §4.1 lives in a different construction (a blocked design for a
mean-estimation problem). This section proves it for the *same* i.i.d. hard family, so that both
halves of the rate are lower bounds for one and the same learning problem. The Assouad averaging
step `QML.exists_pattern_sum_ge` is shared with §4.5; only the two-point step changes: instead of
group privacy, the two hypotheses are indistinguishable because the two `n`-fold product
distributions overlap (`QML.DP.two_point_generic`).

The overlap is controlled by an exact `χ²` computation, `QML.chiSq_hardDist`:

  `∑_z P_w(z)² / P_{w'}(z) = 1 + 4γ² / (T(1 - γ²))`   for `w' = flipPat k w`,

— a single record carries information of order `γ²/T` about the flipped bit, because it names gate
`k` only with probability `1/T`. Tensorizing (`QML.DP.chiSq_sampleDist`) and applying
Cauchy–Schwarz (`QML.DP.sum_abs_le_sqrt_chiSq`) gives `QML.overlap_hardDist_ge`: as long as
`16 n γ² ≤ T`, the two `n`-fold products still share at least `3/5` of their mass. Assouad then
yields `QML.vqc_statistical_iid_minimax`, and at the optimal margin `γ = √(T/n)/4`
(`QML.vqc_statistical_iid_minimax_explicit`):

  **`excess population risk ≥ (3/40)·√(T/n)` for every learner, private or not.**

So inside one explicit variational model class, with the learner receiving `n` i.i.d. records, the
excess population risk of federated private training is

  `Θ̃(√(T/n)) + Θ̃(T/(ε n))`,

the upper bound from §3.3 and the two lower bounds from §4.5 and §4.6.

### 4.7 The lower bounds under approximate `(ε,δ)`-DP (`ApproxMinimax.lean`)

The coupling lemma of §4.5 now has an approximate-privacy version.
`QML.DP.IsApproxDP.expect_diff_le_coupling`: for an `(ε,δ)`-DP mechanism and a `[0,M]`-valued test
function, the two coupled expectations differ by at most `M (e^ε − 1 + δ) · E_C[Hamming distance]`.
This rests on the total-variation form of group privacy, which is linear in the distance `k` with no
`e^{kε}` inflation of `δ` (`IsApproxDP.expect_diff_le_of_diffCount`). Running the Assouad argument
of §4.5 with this lemma gives:

* `QML.vqc_approxDP_iid_minimax`: excess risk `≥ (γ/2)(1 − (e^ε − 1 + δ) n γ / T)` for every margin;
* `QML.vqc_approxDP_iid_minimax_explicit`: for `0 < ε ≤ 1`, `0 ≤ δ ≤ ε` and `T ≤ 6εn`, every
  `(ε,δ)`-DP learner has **expected excess population risk `≥ T/(24 ε n)`** on some hidden pattern;
* `QML.vqc_approxDP_two_sided_minimax`: for `T ≤ 4n` as well, every `(ε,δ)`-DP learner is forced,
  somewhere in the one hard family, to excess risk `≥ ½((3/40)√(T/n) + T/(24εn))`.

Pure ε-DP implies `(ε,δ)`-DP (`IsDP.isApproxDP`), so the §3.3 upper bound applies unchanged. The
two-sided rate `Θ̃(√(T/n)) + Θ̃(T/(εn))` therefore also holds for approximate privacy when
`δ ≤ ε`. In this class each record touches only one gate, so parallel composition prevents the
`√T` saving that `(ε,δ)`-privacy gives for dense problems. Whether dense circuits, where each record
moves every gate, reach `√T/(εn)` is still open (§10, item 2).

---

## 5. Quantum content

### 5.1 Shot noise is intrinsic privacy (`ShotNoise.lean`)

A device returns `N` samples of a `±1` outcome, i.e. a `Binomial(N, p_S)` count, not an expectation
value. `QML.DP.isDP_shotMechanism`: if `p_S ∈ [μ, 1-μ]` and neighbouring data sets move `p` by at
most `Δ`, releasing the raw count is `N log(1+Δ/μ)`-DP, hence `≤ NΔ/μ`-DP
(`QML.DP.isDP_shotMechanism_le`). For the federated estimator `p_S = (1 + n^{-1}Σ_i f(z_i))/2` of an
observable with `‖O‖ ≤ 1` the sensitivity is exactly `Δ = 1/n`
(`QML.DP.avgExpectation_sensitivity`), so

  **`N` shots give `ε_shot ≤ N/(μ n)` for free, and no artificial noise is needed when
  `N ≤ ε μ n`** (`QML.DP.shotNoise_free_privacy_federated`).

Composed with §3.2 this is a generalization guarantee that follows purely from the physics of
measurement. There is no classical analogue: a classical party can report its statistic exactly.

### 5.2 The shots–privacy–accuracy budget (`FiniteShot.lean`)

The same `N` also controls an estimation error, since the empirical risk is not observable — only
its shot estimate is.

* `QML.measureReal_shotSum_ge_le`, `QML.measureReal_abs_shotAvg_ge_le` — Hoeffding's inequality for
  **independent, not identically distributed** `[0,1]`-valued outcomes.
* `QML.shotEmpRisk`, `QML.measureReal_abs_shotEmpRisk_sub_empRisk_ge_le` — the shot-estimated
  empirical risk over the `nN` shot outcomes and its deviation from the ideal empirical risk.
* `QML.shots_privacy_accuracy_budget` — **the three-way budget**: on the intersection of the
  uniform-convergence event (over the sample, radius `gap`) and the shot event (over the device's
  randomness), of probability at least `1 − 2e^{-2nNt²}`,

  `population risk ≤ measured shot risk + t + gap`,

  while `N ≤ εμn` shots already give `ε`-DP for free. The shot count therefore appears twice, with
  opposite signs, in one inequality.
* `QML.free_privacy_shot_error` — in that free-privacy regime the shot error cannot be smaller than
  `(1/n)√(log(2/β)/(2εμ))`: measurement noise buys `ε`-DP at an accuracy cost decaying like `1/n`,
  rather than the `T/(εn)` of an additive classical mechanism.

### 5.3 The parameter-shift rule and the barren-plateau obstruction

Along one parameter the expectation value is a degree-one trigonometric polynomial; `ParamShift.lean`
proves the exact shift rule `QML.paramShift_deriv`, `g'(t) = g(t+π/4) − g(t−π/4)`. A gradient is
therefore a *difference of two expectation values*, whence `|∂_k| ≤ 2‖O‖`
(`QML.abs_paramShift_deriv_le`), per-record `ℓ^∞` sensitivity `4‖O‖/n` (`QML.grad_sensitivity`) and
`ℓ²` sensitivity `4‖O‖√T/n` (`QML.grad_l2_sensitivity`) — set by the *range of the observable*, not
by any generic Lipschitz constant, and in particular **not** by the size of the gradient.

That last point is the obstruction. `QML.DP.barren_plateau_private_sample_complexity`: an `ε`-DP
mechanism whose released quantity must resolve a signal of size `G` to relative error `1/2` requires
`n ≥ 1/(8 ε G)`. In a barren plateau `G = 2^{-Ω(q)}`, so private training requires `n = 2^{Ω(q)}/ε`
records: *the regime of vanishing gradients is exactly the regime in which privacy noise swamps the
signal*. This is a statement about gradient release calibrated to `‖O‖`, proved as a corollary of
the packing bound.

### 5.4 Quantum messages between the parties (`QuantumChannel.lean`)

What if a party sends a *quantum state* rather than a classical message? A message is a state
`QML.Quantum.QState` on the unital C\*-algebra of observables — a normalized functional, nonnegative
on positive observables, so no dimension is fixed and any qubit count is covered — and privacy is
defined operationally by an `e^ε` bound on the likelihood ratio of *every* positive observable
(`QML.Quantum.IsQuantumDP`). Then:

* `QML.Quantum.isDP_measDist`: for **every** POVM the Born-rule outcome distribution is classically
  `ε`-DP in the sense of `Privacy.lean` — no measurement the server can choose extracts more about a
  single record than the quantum budget allows;
* `QML.Quantum.IsQuantumDP.comp`: an arbitrary quantum channel, in the Heisenberg picture a positive
  unital map on observables, preserves the guarantee exactly — the quantum analogue of classical
  post-processing, so a quantum link needs no separate accounting;
* `QML.Quantum.quantum_message_generalization`: consequently the expected generalization gap of a
  model decoded from the measured quantum transcript is still at most `e^ε − 1`;
* `QML.Quantum.isQuantumDP_depolarizing`: a concrete mechanism meeting the definition — mixing the
  message with the maximally mixed state with probability `p` is `ε`-quantum-private with
  `e^ε = ((1−p)d + p)/p` when the reference state dominates the message by a factor `d`.

The answer is therefore negative in the useful sense: quantum communication neither weakens nor
improves the budget that governs generalization. This is a single-release statement; see §9.

---

## 6. The privacy accounting

### 6.1 Rényi accounting and advanced composition (`RenyiDP.lean`)

Basic composition charges `Kε` for `K` rounds, vacuous for the `K = 100` rounds a federated run
takes. Rényi DP is developed inside the same finite-distribution framework:

* `QML.DP.renyiMoment a P Q = ∑ₓ P(x)^a Q(x)^{1-a}`, and `QML.DP.IsRDP A a ρ` (absolute continuity
  plus `renyiMoment ≤ exp((a−1)ρ)`).
* **Pure DP ⟹ RDP** (`QML.DP.IsDP.isRDP`): an `ε`-DP mechanism is `(a, a²ε²/(2(a−1)))`-RDP; the
  privacy loss lies in `[-ε,ε]` with nonpositive mean under the second distribution, so its mgf is
  at most `cosh(aε) ≤ exp(a²ε²/2)`.
* **Adaptive composition is additive** (`QML.DP.isRDP_adaptiveDist`): `K` rounds of `(a,ρ)`-RDP give
  `(a, Kρ)`-RDP, with no `δ` inflation, for the full adaptive transcript.
* **Conversion** (`QML.DP.IsRDP.approxDP_event`): `(a,ρ)`-RDP implies the
  `(ρ + log(1/δ)/(a−1), δ)` event bound.
* **Advanced composition** (`QML.DP.advanced_composition`, `..._sqrt`): optimizing the order, in the
  regime `ε√K ≤ √(2 log(1/δ))`, `ε_total ≤ ε√(2K log(1/δ)) + (3/2)Kε²` — a `√K` rather than a `K`
  growth. `QML.DP.advanced_composition_numeric` verifies `K = 100`, `ε = 1/20`, `δ = 10⁻⁵`: total
  budget `≤ 3` against `5` for basic composition.

Round-by-round accounting itself is `Composition.lean`: `QML.DP.adaptiveDist` is the `K`-round
transcript distribution with round `t` chosen as a function of the first `t` messages, and
`QML.DP.isDP_adaptiveDist` gives `ε_total = Kε`.

### 6.2 Continuous mechanisms and the Gaussian mechanism (`GaussianMechanism.lean`, `GaussianDP.lean`)

`QML.DP.integral_gaussian_renyiMoment` computes the Rényi moment of two Gaussians of common variance
exactly, `∫ p_{m₁}^a p_{m₂}^{1-a} = exp(a(a−1)(m₁−m₂)²/(2v))`, so `QML.DP.gaussianMechanism_renyi_le`:
sensitivity `Δ` with noise variance `σ²` costs `ρ = aΔ²/(2σ²)` at order `a`;
`QML.DP.gaussianMechanism_grad_renyi` instantiates it at the parameter-shift sensitivity `4‖O‖/n`.

`QML.DP.renyi_to_approxDP_density` proves the RDP-to-`(ε,δ)` conversion at the level of densities
with respect to any measure — no finiteness of the output alphabet — so it applies to continuous
mechanisms, and `QML.DP.gaussianMechanism_approxDP` (also `QML.DP.gaussian_calibration`) gives the
familiar calibration

  `ε = Δ √(2 log(1/δ))/σ + Δ²/(2σ²)`.

### 6.3 Amplification by subsampling (`Amplification.lean`)

With the add/remove neighbouring relation (data sets are vectors of `Option Z`, `none` marking an
absent record) and Poisson subsampling at rate `q`, `QML.DP.isRemovalDP_poissonSub`: a base `ε`-DP
mechanism becomes `log(1 + q(e^ε − 1))`-DP, and `QML.DP.amplified_le` gives
`log(1 + q(e^ε − 1)) ≤ q(e^ε − 1) ≈ qε`. Combined with §6.1 this is what makes the `T/(εn)` terms
competitive with practice, where each round touches a minibatch.

### 6.4 Client-level privacy (`ClientLevel.lean`)

The rest of the development is record-level; federated venues expect the client-level model, where
the adversary must not learn whether a whole party took part.

* `QML.DP.ClientNeighbouring`, `QML.DP.IsClientDP` — two data sets are client-neighbours when they
  agree outside the block of one party.
* `QML.DP.IsClientDP.isDP` — client-level privacy implies record-level privacy with the same `ε`.
* `QML.DP.IsDP.group_finset` — group privacy for an arbitrary set of changed records.
* `QML.DP.IsDP.isClientDP` — conversely, a record-level `ε`-DP mechanism is client-level
  `bε`-private when no party holds more than `b` records: `b` is the exact price of the stronger
  threat model.
* `QML.DP.isClientDP_pi_of_local` — **client-level parallel composition**: the budget still does not
  accumulate over parties.
* `QML.DP.clientDP_expected_generalization_le` — and generalization still follows, with `e^ε − 1`.

### 6.5 Local versus central, quantitatively (`LocalModel.lean`)

`QML.DP.IsLDP R ε` is an `ε`-local randomizer. The key inequality `QML.DP.chiSq_mix_le_of_ldp` is a
strong data-processing bound: two data distributions at total-variation distance `2a` produce
messages whose `χ²` divergence is at most `4a²(e^ε−1)²` — the signal is attenuated by
`(e^ε−1) ≈ ε`. Tensorizing over the `n` users and applying Le Cam gives
`QML.DP.local_dp_lower_bound_explicit`: every `ε`-locally private protocol suffers expected excess
risk `≥ 1/(9(e^ε − 1)√n) ≍ 1/(ε√n)`, whereas the central-model mechanism of §3.3 attains
`O(log|Ω|/(εn))`. **The local model is worse by a factor `≍ √n`.**

---

## 7. Numbers

### 7.1 Verified non-vacuity (`Numerics.lean`)

`QML.excess_risk_bound_nonvacuous` is a *proved* numerical instance: at `T = 10`, `n = m = 10^6`,
`δ = 1/20`, `ε = 1`, `β = 10^{-6}`, `L = B = 1`, the total overhead of §3.3 is `≤ 1/20`.
Floating-point evaluations (illustrative, not verified):

| `T` | `n` | `ε` | statistical term | privacy term |
|-----|-----|-----|------------------|--------------|
| 10 | 10^6 | 1 | 0.0173 | 0.00032 |
| 100 | 10^5 | 1 | 0.156 | 0.0246 |
| 100 | 10^5 | 0.1 | 0.156 | 0.246 |

So the bound is informative at the circuit sizes people actually run: privacy is essentially free at
`ε = 1`, while at `ε = 0.1`, `T = 100`, `n = 10^5` the privacy term dominates — the trade-off the
theory predicts.

### 7.2 Simulations (`EXPERIMENTS.md`, `experiments/`)

A dependency-free exact state-vector simulator of a 4-qubit variational circuit simulates federated
DP training with parameter-shift gradients and Laplace noise. All measured generalization gaps lie
inside the proved uniform bound; the gap is essentially independent of `ε` (as §3.2 predicts) while
the test error degrades only below `ε ≈ 1`; the exact binomial privacy loss of a shot count respects
`N log(1+Δ/μ)` in all 18 configurations tested; randomizing out-of-cone gates changes the model
output by `≤ 10⁻¹⁵`; and advanced composition overtakes basic composition near `K ≈ 2log(1/δ)/ε`.
A sixth experiment runs a concrete `ε`-DP learner (per-gate majority vote privatized by
randomized response) on the i.i.d. hard family of §4.5 and compares its measured excess population
risk with the proved lower bound `(γ/2)(1 − εnγ/T)`: the bound holds in every configuration
tested and, at the optimal margin, the measured risk is within about a factor of two of it, so the
`Ω(T/(εn))` rate is close to attained by a mechanism one would actually run.

These are simulations, not proofs — the proofs are the Lean files, and the headline composition
instance is separately machine-checked. Their scale is a limitation (§9).

#### 7.2b The measurement programme (`EXPERIMENTS.md` Part II, `experiments/run_all.py`)

A second, larger campaign is organised around the paper's claims rather than around individual
lemmas; `experiments/REPORT.txt` holds every table. Four findings deserve to be in the paper.

1. **The two-sided rate is sandwiched, and the privacy constant is tight to a factor two.** Four
   `ε`-DP learners — the exponential mechanism of §3.3 (sampled exactly, since its Gibbs measure
   factorizes on the hard family), DP-SGD with parameter-shift gradients, output perturbation and
   randomized response — are run on the family of §4.5 across 32 configurations. All stay inside
   the band, and at the theorem's own margin `γ = T/(2εn)` every one of them measures at almost
   exactly `2 · T/(8εn)`. Fitted log-log exponents: `1.15 ± 0.05` against `1/(εn)` and
   `1.075 ± 0.011` against `√(T/n)`, both slightly above the predicted `1` in the direction the
   logarithmic factors dictate. The estimator's own error is proved, not assumed
   (`SlopeFit.lean`).
2. **The shot-noise bound `N log(1+Δ/μ)` is exactly tight**, not loose by a factor 2–5 as §7.2
   reported: the earlier number evaluated the privacy loss at the midpoint `p = 1/2`, whereas the
   theorem's worst case over `p ∈ [μ, 1−μ]` is attained at the boundary and agrees with the bound
   to four decimals. But free shot privacy is a *per-release* statement: a 15-round run releases
   `2TK = 180` numbers, and a total budget of `ε = 1` then buys 0.28 shots per release under basic
   composition, 0.74 under advanced. It becomes real only at large pooled `n` (139 shots per
   release at `n = 10⁵`).
3. **The client-drift bound is close to tight** (measured drift is 85–95% of
   `(ζ/L_s)((1+ηL_s)^τ − 1)`), while the total-variation heterogeneity term is valid but two orders
   of magnitude pessimistic — as a worst case over all losses must be.
4. **The barren-plateau prediction is quantitative**: gradient variance decays as `2^{−q}` with a
   fitted exponent `−0.995 ± 0.014`, so the sample size `n ≥ 1/(8εG)` of §5.2 grows as `2^{q/2}`.

The honest negative: the *explicit* upper bound of §3.3 is numerically vacuous at these sample
sizes (it exceeds `1/2` for `n` of a few thousand). The rate is right; the constants and log
factors are an artefact of proving uniform convergence over an explicit grid net, and improving
them is an open problem (§10). A second track on a non-adversarial benchmark at 20+ qubits is
implemented but cannot be run at a meaningful scale in a pure-Python CPU environment;
`NVIDIA_STACK.md` gives the cost model and the GPU recipe for it.

### 7.3 How large must a simulation be? (`SimulationDesign.lean`, `SIMULATION_PLAN.md`)

A simulated curve is only evidence about a bound at the resolution the simulation can resolve, and
that resolution is now proved rather than assumed. Write `t` for the target accuracy of a reported
risk and `1−δ` for the confidence. `QML.testSetSize_design`: `n_test ≥ log(2/δ)/(2t²)` held-out
points suffice. `QML.shotCount_design`: a *total* of `nN ≥ log(2/δ)/(2t²)` circuit executions
suffice — only the product appears, so at fixed accuracy for the reported risk it is irrelevant how
the shot budget is split between data points and repetitions. `QML.simulation_design` combines the
two: what a sampling simulator prints is within `t + gap` of the population risk except with
probability `δ`. `QML.shotCount_design_numeric` and `QML.testSetSize_design_numeric` are the proved
instance `t = 0.01`, `δ = 0.05`: `20 000` held-out points, and `20` shots on each of `1000` training
points.

The asymmetry this exposes decides the design of the numerical programme. A reported *risk* at `1%`
accuracy costs `≈ 2·10⁴` circuit executions in total, because shot errors average over the test
set; a single *gradient coordinate* at `1%` accuracy costs `≈ 2·10⁴` shots per data point per
parameter-shift evaluation, because they do not. Hence: exact state-vector expectation values
inside the optimizer, sampling only for the reported metrics and for the experiment in which shot
noise is itself the object of study (§5.1). `SIMULATION_PLAN.md` develops this into a full protocol
and compares the candidate simulation stacks.

---

## 8. What is new, what is a quantum analogue, what is a recombination

*Corrected by the literature check of `RELATED_WORK.md`, whose §9 is the authoritative novelty
table; several claims made in earlier versions of this section have been withdrawn there.*

**New, to our knowledge (search-limited claims, see `RELATED_WORK.md` §10).**
* The **i.i.d. minimax bounds inside an explicit variational class** — private (§4.5) and
  statistical (§4.6) — and with them the coupling form of group privacy used to prove the first. Couplings are standard in the private-minimax
  literature; realizing one inside a variational model class, with the two-sided rate closing
  against the upper bound for the same class, is the contribution.
* The **shots–privacy–accuracy budget** (§5.2): one population-risk inequality in which the shot
  count appears both as the source of the privacy guarantee and as the estimation error of the risk
  the experimenter can measure.
* The **exact finite-`N`** binomial shot-noise budget `N log(1+Δ/μ)` together with the exact `1/n`
  per-record sensitivity of the federated observable estimator, hence the clean sufficient condition
  `N ≤ εμn` (§5.1). *The phenomenon itself is not new* — see `RELATED_WORK.md` §4 — only the
  exactness and the federated constants.
* Upper and lower bounds realized **inside one variational model class** (§4.3–4.5); the packing and
  Assouad techniques themselves are standard.
* The barren-plateau/DP incompatibility as a sample-complexity lower bound `n ≥ 1/(8εG)` (§5.3).
* Weight decay as a *substitute* for the hard parameter constraint in a privatized protocol, with the
  slack `s` of the noisy optimizer entering the radius as `√(2(1+s)/λ)` (§3.5).
* The formulation of privacy for quantum messages by an observable likelihood ratio, with POVM
  measurement classically `ε`-DP and channels free post-processing (§5.4) — as a *single-release*
  statement; no general composition is claimed.
* The artifact: a machine-checked development of privacy *and* generalization for a quantum model
  class. Mechanized DP foundations and mechanized learning theory both already exist separately.

**Quantum analogues of known classical results.**
* Exponential-mechanism private ERM and its `log|Ω|/(εn)` utility (McSherry–Talwar) instantiated on a
  VQC parameter grid.
* Group privacy and the packing lower bound `Ω(1/(εn))` (Hardt–Talwar style), instantiated so as to
  bound VQC excess risk.
* Le Cam's two-point method for `Ω(1/√n)`; Assouad for `Ω(√(T/n))`; the `2^T` packing for the
  dimension-dependent `Ω(T/(εn))` privacy rate.
* Massart's finite class lemma; the Rényi-to-`(ε,δ)` conversion for densities with the Gaussian
  mechanism as its instance; amplification by subsampling.
* Noisy gradient descent to a stationary point / under PL.

**Recombinations of known ingredients.**
* Covering-number capacity bound for VQCs (`T log(1/γ)` metric entropy) and the resulting uniform
  convergence — known in the VQC generalization literature.
* DP implies generalization (Dwork–Feldman–Hardt–Pitassi–Reingold–Roth style), here in the
  multiplicative `e^ε` form and its `(ε,δ)` extension.
* Parallel, basic and adaptive composition; client-level conversion.

**Withdrawn claims.** Earlier versions listed "privacy implies generalization", the uniform `√(T/n)`
VQC bound, and the `Õ(√(T/n)) + Õ(T/(εn))` private-ERM shape as new. They are not: they are,
respectively, the Dwork et al. adaptive-data-analysis argument (and, quantumly, Dasgupta et al.),
the Caro et al. covering-number rate, and the CMS/BST private-ERM shape. What is ours in each case
is the mechanism-agnostic federated phrasing, the explicit constants, and the verification. See
`RELATED_WORK.md` §9.

**Positioning.** The VQC generalization literature bounds capacity (covering numbers, effective
dimension, gate counts) but does not price privacy; the DP-learning literature has excess-risk
theory but no quantum structure; existing federated-QML-with-DP work is overwhelmingly empirical and
states no population-risk bound. The contribution is the combination made quantitative and
machine-checked, plus the quantum-specific results of §5.

---

## 9. Limitations

`RELATED_WORK.md` is the full literature review; this section records the limitations that follow
from it and from the scope of the formalization.

1. **Uniform convergence can be vacuous for the models people train.** Gil-Fuster, Eisert and
   Bravo-Prieto show that variational models can memorize random labels, so a covering-number bound,
   though valid, may be far from the observed behaviour. The §3.1 bound inherits this; the privacy
   bound of §3.2 does not, since it does not go through capacity.
2. **The lower-bound instances are a chosen architecture.** §4.3 uses a controlled-rotation family
   whose expectation values are closed-form. It is a legitimate member of the class the upper bounds
   cover, but whether such instances are representative of the circuits practitioners train is a
   fair question we do not answer.
3. **The quantum-message definition is single-release.** §5.4 proves post-processing and measurement
   statements, plus parallel composition across parties, but claims no general composition theorem —
   in the approximate case such a theorem is known to fail.
4. **Priority.** "Privacy implies generalization", also in quantum form, and "measurement noise gives
   privacy" both predate this work; see §4 and §9 of `RELATED_WORK.md`. The contribution to those
   items is exact constants in the federated setting, and machine-checking.
5. **Search-limited claims.** All "to our knowledge" statements are scoped to the arXiv/Crossref
   search described in `RELATED_WORK.md` §10, which read abstracts rather than full texts for several
   of the load-bearing references.
6. **Mechanisms, not programs.** Everything is proved about distributions; sampling, floating point
   and side channels are out of scope.
7. **Experiments are small.** §7.2 is a 4-qubit simulator on synthetic data, used as a sanity check
   on the constants, not as evidence about hardware-scale training.

---

## 10. Open problems

1. **Chaining and fast rates.** `Rademacher.lean` proves Massart's lemma and instantiates it at the
   grid net, which is one net, not a chain. Dudley's entropy integral, localization, and fast rates
   under a Bernstein condition are not formalized.
2. **`(ε,δ)`-DP dimension lower bound for dense circuits.** *Partly resolved (§4.7).* The coupling
   lemma now holds for `(ε,δ)`-DP, and the `Ω(T/(εn))` i.i.d. minimax bound holds for every
   `(ε,δ)`-DP learner with `δ ≤ ε` in the sparse hard family. Still open: the fingerprinting-code
   argument giving `Ω(√T/(εn))` for *dense* instances, and a matching dense `(ε,δ)` upper bound.
3. **A single instance carrying both rates.** *Partly resolved (§4.7).*
   `vqc_approxDP_two_sided_minimax` is one worst-case statement over one family, with a bound
   `≥ ½(√(T/n)·3/40 + T/(24εn))`. The worst-case margin still depends on which term dominates. A
   single fixed distribution that forces both terms at once is not formalized.
4. **Tightness of the light cone** and data-dependent (rather than worst-case) capacity.
5. **Entangled messages.** §5.4 accounts for a quantum message per party; a model in which the
   parties share entanglement across the transcript, and the corresponding composition theorem, is
   not formalized. Since general composition for POVM-based approximate quantum DP is known to fail
   (`RELATED_WORK.md` §4), what is needed is the right restricted composition statement.
6. **Verified samplers.** The mechanisms are specified as distributions, not as programs;
   instantiating them with verified discrete samplers would close the gap to an implementation.

---

## 11. Map of the formalization

| File | Contents |
|------|----------|
| `Circuit.lean` | Lipschitz continuity of circuits, dimension-free |
| `Risk.lean`, `Covering.lean`, `Concentration.lean` | risks, grid nets, Hoeffding + union bound |
| `UniformConvergence.lean`, `Federated.lean` | uniform generalization bound; VQC instance |
| `Privacy.lean` | `ε`-DP, post-processing, parallel/basic composition, randomized response, DP ⇒ generalization |
| `ApproxDP.lean` | `(ε,δ)`-DP, adaptive two-fold composition, DP ⇒ generalization with `δ` |
| `ApproxMinimax.lean` | `(ε,δ)` coupling lemma; **`(ε,δ)` i.i.d. minimax `≥ T/(24εn)`**; both rates in one lower bound |
| `Composition.lean` | `K`-round adaptive transcript, `Kε`; local ⇒ central |
| `ExpMech.lean` | exponential mechanism: privacy and utility |
| `PrivateERM.lean` | sensitivity `1/n`, the private training algorithm, **end-to-end excess risk** |
| `Optimization.lean` | noisy GD: descent, stationarity, PL; excess-risk decomposition |
| `ParamShift.lean` | parameter-shift rule; gradient sensitivities `4‖O‖/n`, `4‖O‖√T/n` |
| `ShotNoise.lean` | binomial shot noise as a DP mechanism; free-privacy regime |
| `FiniteShot.lean` | Hoeffding for non-identical outcomes; **shots–privacy–accuracy budget** |
| `LowerBounds.lean` | group privacy, packing, `Ω(1/(εn))`, barren plateaus, net-cardinality bound |
| `StatLowerBound.lean` | `χ²` tensorization, Le Cam, `Ω(1/√n)` |
| `Assouad.lean` | `T`-fold Assouad construction, **`Ω(√(T/n))` lower bound** |
| `DimensionLower.lean` | `2^T` packing, **`Ω(T/(εn))` privacy lower bound** |
| `QubitModel.lean` | an explicit `T`-gate circuit inside `vqcLoss`; `±cos 2θ_k` in closed form |
| `VQCLowerBound.lean` | Assouad + group privacy **inside the model class**: `Ω(T/(εn))`, fixed design |
| `PrivateMinimax.lean` | group privacy **under a coupling**; the **i.i.d. private minimax** `Ω(T/(εn))` |
| `StatMinimax.lean` | exact `χ²` of the hard family; the **i.i.d. statistical minimax** `Ω(√(T/n))` |
| `RenyiDP.lean` | Rényi DP, moments accounting, **advanced composition** |
| `CompositionNumerics.lean` | verified numerics for advanced composition |
| `GaussianMechanism.lean` | exact Rényi divergence of Gaussians; noise calibration |
| `GaussianDP.lean` | Rényi ⇒ `(ε,δ)` for densities; **Gaussian mechanism is `(ε,δ)`-DP** |
| `Amplification.lean` | Poisson subsampling: `log(1+q(e^ε-1))` **amplification** |
| `ClientLevel.lean` | client-level DP: conversion factor `b`, parallel composition, generalization |
| `LocalModel.lean` | strong data processing for local DP; the `√n` local-vs-central separation |
| `LightCone.lean` | Heisenberg picture, light cone, generalization with the cone size |
| `SubGaussian.lean` | unbounded (sub-Gaussian) losses: tails, union bound, uniform convergence |
| `WeightDecay.lean` | weight decay ⇒ implicit cube; **generalization without a hard constraint** |
| `Rademacher.lean` | empirical Rademacher complexity, **Massart's finite class lemma** |
| `DiscreteLaplace.lean` | circular discrete Laplace on `ZMod M`: exact privacy on a finite alphabet |
| `EfficientMechanism.lean` | output perturbation: minimizer stability, `O(T)` mechanism, **excess risk** |
| `QuantumChannel.lean` | quantum messages: POVM measurement is DP, channels are free post-processing |
| `Heterogeneous.lean` | total-variation heterogeneity bias |
| `ClientDrift.lean` | local vs centralized GD: **client-drift bound** and its risk cost |
| `Unified.lean` | one probability space: `gap ≤ min(rad+δ, e^ε-1)` |
| `Numerics.lean` | verified non-vacuity at realistic parameters |
| `SimulationDesign.lean` | **shot and test-set budgets**: how large a simulation must be to certify a claimed accuracy |
| `SIMULATION_PLAN.md` | which simulator for which experiment; conventions, costs, and the protocol |
| `RELATED_WORK.md` | literature review, honest scorecard, revised novelty table |
| `SlopeFit.lean` | **what a measured exponent certifies**: least-squares slopes are exact on power laws and stable under measurement error |
| `experiments/`, `EXPERIMENTS.md` | simulations (not proofs): DP-VQC training, shot noise, cones; Part II is the measurement programme (`run_all.py` → `REPORT.txt`) |
| `NVIDIA_STACK.md`, `experiments/nvidia_backends.py` | where a GPU stack (CUDA-Q, cuQuantum, `lightning.gpu`, Aer-GPU) helps, what it cannot change, and the code |
