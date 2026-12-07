# How accurately can privacy-preserving collaborative quantum machine learning generalize?

A research sketch, together with a machine-checked formalization of its core.

> **Note.** This sketch has been superseded by **`PAPER.md`**, which develops the full theory.
> Several items listed below as conjectural in Part III are now proved theorems: shot noise as an
> intrinsic DP mechanism, the `Ω(1/(εn))` privacy price and the `Ω(1/√n)` statistical lower bound,
> approximate `(ε,δ)`-DP generalization, adaptive `K`-round composition, the parameter-shift
> gradient sensitivities, noisy-gradient-descent convergence, the barren-plateau obstruction to
> private training, and the end-to-end excess population-risk theorem. See `PAPER.md` §8 for what
> genuinely remains open (the section numbering of `PAPER.md` has since changed; the open-problem
> list is now §10).
>
> Also proved since: advanced composition with a Rényi/moments accounting, the `Ω(√(T/n))`
> statistical lower bound (Assouad), the light-cone refinement of the capacity term, generalization
> for unbounded sub-Gaussian losses, the Gaussian mechanism in the continuous setting, the
> quantitative local-vs-central separation, the dimension-dependent privacy lower bound
> `Ω(T/(εn))`, Massart's finite class lemma / Rademacher complexity, weight decay in place of the
> hard parameter constraint, the privacy accounting for quantum communication between the parties,
> client-level privacy, amplification by subsampling, an efficient (runnable) mechanism, the
> shots–privacy–accuracy budget, and — closing the last lower-bound gap — the **i.i.d. private
> minimax bound** `Ω(T/(εn))` inside an explicit variational model class, proved via group privacy
> under a coupling. Numerical experiments are in `EXPERIMENTS.md`.

Everything in **Part II** is formally proved in Lean 4 in `RequestProject/QML/` (the project builds
with no `sorry` and uses only the standard logical axioms). **Part III** lists conjectures and
research directions that are *not* proved here and are explicitly marked as open.

---

## Part I. The question and the setting

*m* parties (hospitals, banks, labs) hold private data. They want to jointly train a
**variational quantum model**

  f_θ(x) = ⟨ψ(x)| U(θ)† O U(θ) |ψ(x)⟩ ,  U(θ) = Π_k V_k · exp(i θ_k G_k),

with `T` trainable gates, generators `G_k` (Pauli strings, ‖G_k‖ = 1), and a measured observable
`O`. Each party privatizes what it sends (gradients, parameter updates, or measurement
statistics) with a differentially private mechanism; a server aggregates the messages.

The question: **how well does the resulting model perform on data nobody has seen?**

Formally, with the pooled sample S = (z_1,…,z_n) drawn i.i.d. from the data distribution D, a
`[0,1]`-valued loss ℓ, empirical risk `R̂_S(θ)` and population risk `R_D(θ)`, we want to bound the
generalization gap `R_D(θ̂) − R̂_S(θ̂)` for the parameter θ̂ produced by the protocol.

Three effects compete:

1. **Capacity.** The model class {f_θ} has to be small enough to generalize. A naive count would
   involve the dimension `2^q` of the Hilbert space of `q` qubits — hopeless. The right count is
   the number `T` of trainable gates.
2. **Privacy noise.** Privatization perturbs the optimization; intuitively it should *hurt* the
   empirical fit but it cannot hurt the generalization gap.
3. **Privacy as regularization.** Differential privacy is itself a stability property, and
   stability implies generalization. So privacy should *help* generalization, and the more noise
   the better.

---

## Part II. What is proved (machine-checked)

### II.1 The quantum model class is Lipschitz — capacity is `T`, not `2^q`

*(`RequestProject/QML/Circuit.lean`)*

Working in an arbitrary unital C\*-algebra `A` (so the results cover matrices of any dimension,
i.e. any number of qubits, and infinite-dimensional settings alike):

* `norm_expUnitary_sub_one_le` : ‖exp(i x) − 1‖ ≤ ‖x‖ for selfadjoint `x`;
* `norm_gate_sub_gate_le` : ‖exp(i s G) − exp(i t G)‖ ≤ ‖G‖ · |s − t|;
* `norm_circuit_sub_circuit_le` : for the layered circuit `U(θ)`,

  ‖U(θ) − U(θ′)‖ ≤ Σ_k ‖G_k‖ · |θ_k − θ′_k|   (telescoping over the layers);

* `abs_qOutput_sub_le` : |⟨O⟩_U − ⟨O⟩_{U′}| ≤ 2‖O‖ · ‖U − U′‖ for any state functional;
* `abs_qOutput_circuit_sub_le` : hence θ ↦ ⟨O⟩_θ is `2‖O‖c`-Lipschitz in the ℓ¹ parameter
  distance, where `c = max_k ‖G_k‖` (`c = 1` for Pauli generators).

**No dimension appears anywhere in these constants.** This is the precise sense in which the
capacity of a variational quantum model is set by its gate count.

### II.2 Uniform convergence over the parameter cube

*(`RequestProject/QML/Concentration.lean`, `Covering.lean`, `UniformConvergence.lean`)*

* Hoeffding's inequality for the i.i.d. product measure `D^n`
  (`measureReal_abs_empRisk_sub_popRisk_ge_le`): `P[ |R̂_S(g) − R_D(g)| ≥ t ] ≤ 2 e^{−2nt²}`;
* an explicit grid net of the cube `[−B,B]^T` with `(2m+1)^T` points and covering radius
  `TB/m` in ℓ¹ (`gridNet_isNet`, `gridNet_card_le`);
* combining them (`exists_good_event_uniform_bound`): there is a measurable event of probability
  ≥ 1 − δ on which **simultaneously for every** θ ∈ [−B,B]^T

  |R̂_S(θ) − R_D(θ)| ≤ √( log(2(2m+1)^T/δ) / (2n) ) + 2 L T B / m .

  With `m = n` the bound is √((T log(2n+1) + log(2/δ))/(2n)) + 2LTB/n = **Õ(√(T/n))**
  (`log_grid_bound` makes this rewriting explicit).

### II.3 Answer 1 — privacy cannot hurt this bound

*(`RequestProject/QML/Federated.lean`, `federated_vqc_generalization`,
`federated_vqc_circuit_generalization`)*

Because the bound of II.2 is uniform over the cube, it applies to the output of *any* training
procedure `train : sample → randomness → parameters` whose output lies in the cube. That covers,
with no further hypotheses: local privatization at each party, secure aggregation, any number of
communication rounds, adaptive protocols, and arbitrary post-processing.

> With probability ≥ 1 − δ over the pooled sample, for every realization of the protocol's
> internal randomness,
> `R_D(θ̂) ≤ R̂_S(θ̂) + √(log(2(2m+1)^T/δ)/(2n)) + 2LTB/m`.

For an actual circuit, `L = lam · 2‖O‖c` where `lam` is the Lipschitz constant of the
loss-vs-output comparison function.

The price of privacy is therefore paid **entirely on the empirical side**: privacy noise can only
make `R̂_S(θ̂)` larger; it cannot enlarge the gap.

### II.4 Answer 2 — privacy actively *helps* generalization

*(`RequestProject/QML/Privacy.lean`, `Federated.lean`)*

In a finite-alphabet model of mechanisms (the realistic model for released messages: discretised
gradients, finitely many measurement outcomes):

* **post-processing** (`IsDP.map`) and **basic composition** (`IsDP.prod`);
* **parallel composition** (`isDP_pi_of_local`): if the records are partitioned between the
  parties and each party's ε-DP mechanism reads only its own block, the joint release is again
  ε-DP — the budget does *not* accumulate across parties. This is the formal statement of why
  federation is cheap in privacy terms;
* **privacy implies generalization** (`dp_expected_popRisk_le`,
  `dp_expected_generalization_le`): for an ε-DP learner with `[0,1]`-valued loss,

  E[R_D(θ̂)] ≤ e^ε · E[R̂_S(θ̂)],  hence  E[R_D(θ̂) − R̂_S(θ̂)] ≤ e^ε − 1 ≈ ε.

  The proof is the resampling/exchangeability argument: swapping the i-th training record with a
  fresh independent draw is measure preserving, and the DP likelihood-ratio bound converts the
  fresh-point risk into the training-point risk. The bound involves **neither the number of
  parameters nor the sample size**.

* **randomized response** (`isDP_randomizedResponse`): a concrete mechanism inhabiting the
  definition — answering a binary query truthfully with probability `p ∈ [1/2,1)` is
  `log(p/(1−p))`-DP for *any* query;
* the two combine (`federated_dp_generalization`): parties with local ε-DP mechanisms + arbitrary
  aggregation ⟹ expected generalization gap of the released model ≤ e^ε − 1.

### II.5 The synthesis

The two answers are proved in slightly different probabilistic settings (a general measure space
for Answer 1, a finite alphabet for Answer 2), so the following combination is an informal reading
of the two formal statements rather than a single theorem. Taken together, the accuracy on unseen
data of a collaboratively and privately
trained variational quantum model satisfies

  generalization gap ≲ min { Õ(√(T log n / n)) ,  e^ε − 1 }

— the first term when the model is small relative to the pooled data, the second when the privacy
requirement is strong. Both are dimension-free. The privacy budget appears only in the second
term and in the achievable empirical risk.

---

## Part III. The research programme (not proved here)

These are the directions the formal core is designed to support. They are **conjectural**.

1. **The price of privacy on the empirical side.** Complete the picture with a matching
   optimization bound for a concrete privatized quantum training loop (e.g. DP parameter-shift
   gradient descent with Gaussian noise of scale σ ∝ Δ√(T log(1/δ))/ε). The expected shape is
   an excess empirical risk of order `L B √(T log(1/δ)) / (ε n)`, giving a total excess
   population risk `Õ(√(T/n) + √(T)/(εn))` and a **"privacy for free" regime** ε ≳ √(T/n) in
   which the privacy term is dominated by the statistical term.
2. **Shot noise as an intrinsic privacy resource.** A quantum device never returns an expectation
   value, only `N_shots` samples of a ±1 observable. This binomial noise is a randomized response
   mechanism in disguise. Quantifying the ε it already provides — and thus the privacy budget one
   gets for free from finite sampling — looks like the most distinctively quantum question here.
   A plausible target: single-shot readout of a Pauli observable is ε-DP with ε = O(Δ), where Δ
   is the observable's sensitivity to one record, with no added noise at all.
3. **Beyond pure DP.** Extend `dp_expected_generalization_le` to (ε,δ)-DP and to Rényi/concentrated
   DP, where the expected form should become ≈ ε + δ and the high-probability form should follow
   from the standard monitor argument.
4. **Lower bounds.** Is the √(T/n) dependence tight for variational quantum classes? A packing
   argument inside the cube using the parameter-shift structure of `f_θ` seems within reach and
   would show the covering bound is not lossy in `T`.
5. **Locality of the generators.** For circuits whose generators act on few qubits and whose
   observable is local, light-cone arguments should replace `Σ_k ‖G_k‖` by a much smaller
   effective sum, sharpening `L` and hence the bound of II.3.
6. **Data-dependent capacity.** Replace the worst-case grid net by an empirical Rademacher
   complexity of the circuit class; the Lipschitz estimate of II.1 already gives the contraction
   step needed for such a refinement.
7. **Heterogeneous parties.** Parallel composition assumes disjoint records and a common
   distribution. Non-i.i.d. parties (different D_j) require a distribution-shift version of II.2,
   with the gap controlled by a divergence between the local distributions and the target.

---

## Map of the formalization

| File | Contents |
| --- | --- |
| `RequestProject/QML/Risk.lean` | empirical and population risk, `[0,1]`-valued losses |
| `RequestProject/QML/Concentration.lean` | Hoeffding for i.i.d. samples, union bound |
| `RequestProject/QML/Covering.lean` | ℓ¹ parameter distance, Lipschitz classes, explicit grid net |
| `RequestProject/QML/UniformConvergence.lean` | uniform bound over the parameter cube |
| `RequestProject/QML/Circuit.lean` | variational circuits in a C\*-algebra, Lipschitz bounds |
| `RequestProject/QML/Privacy.lean` | ε-DP, composition, privacy ⟹ generalization |
| `RequestProject/QML/Federated.lean` | the two answers, and their combination |
