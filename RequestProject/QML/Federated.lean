import RequestProject.QML.UniformConvergence
import RequestProject.QML.Privacy
import RequestProject.QML.Circuit

/-!
# How accurately does a privacy-preserving collaborative quantum learner generalize?

This file assembles the three ingredients developed in this directory into answers to the
question: *if several parties jointly train a variational quantum model under differential
privacy, how well does the trained model perform on unseen data?*

Two complementary answers are proved.

1. `federated_vqc_generalization` (a *uniform-convergence* answer).  For a variational circuit
   with `T` trainable gates and parameters restricted to the cube `[-B,B]^T`, with probability
   at least `1 - δ` over the draw of the pooled `n`-point sample, **every** parameter vector — in
   particular the one returned by *any* collaborative protocol, however it privatizes and
   aggregates its messages, and using any internal randomness — has

   `population risk ≤ empirical risk + √(log (2 (2m+1)^T / δ) / (2n)) + 2 L T B / m`.

   Taking the grid resolution `m = n` this is `Õ(√(T log n / n))`: the accuracy on unseen data is
   governed by the *number of trainable gates*, not by the dimension `2^q` of the Hilbert space,
   and privacy noise cannot degrade it (it only affects the empirical risk that is achieved).

2. `federated_dp_generalization` (a *privacy-based* answer).  If each party privatizes its own
   block of records with an `ε`-differentially private mechanism and the server aggregates the
   messages arbitrarily, then the expected generalization gap of the released model is at most
   `exp ε - 1 ≈ ε`, with no dependence on the model class at all.

Together: the expected excess risk on unseen data is bounded by the *minimum* of a capacity term
`Õ(√(T log n / n))` and a privacy term `≈ ε`; privacy is "free" for generalization, and in fact
*helps* it, while the price of privacy is paid on the empirical (optimization) side.
-/

namespace QML

open MeasureTheory

/-! ### The loss of a variational quantum model -/

section VQCLoss

variable {A : Type*} [CStarAlgebra A] [Nontrivial A] {Z : Type*} {T : ℕ}

/-- The loss of the variational circuit with parameters `θ` on the data point `z`: the circuit is
run on the input state `state z`, the observable `O` is measured, and the outcome is compared with
the label information contained in `z` by the comparison function `cmp z`. -/
noncomputable def vqcLoss (V : ℕ → unitary A) (G : ℕ → selfAdjoint A)
    (state : Z → (A →L[ℂ] ℂ)) (O : A) (cmp : Z → ℝ → ℝ) (θ : Fin T → ℝ) (z : Z) : ℝ :=
  cmp z (qOutput (state z) O (circuit V G (extendParam θ) T))

variable {V : ℕ → unitary A} {G : ℕ → selfAdjoint A} {state : Z → (A →L[ℂ] ℂ)} {O : A}
  {cmp : Z → ℝ → ℝ}

omit [Nontrivial A] in
lemma vqcLoss_unitLoss (hcmp : ∀ z y, cmp z y ∈ Set.Icc (0 : ℝ) 1) (θ : Fin T → ℝ) :
    UnitLoss (vqcLoss (T := T) V G state O cmp θ) := fun z => hcmp z _

/-- **The variational quantum model class is Lipschitz in its parameters.**  Its Lipschitz
constant `lam * (2 ‖O‖ * c)` involves only the norm of the measured observable, the norms of the
gate generators and the Lipschitz constant of the comparison function. -/
lemma vqcLoss_paramLipschitz {c lam : ℝ} (hc : ∀ k, ‖G k‖ ≤ c) (hlam : 0 ≤ lam)
    (hstate : ∀ z, ‖state z‖ ≤ 1)
    (hcmpLip : ∀ z y y', |cmp z y - cmp z y'| ≤ lam * |y - y'|) :
    ParamLipschitz (vqcLoss (T := T) V G state O cmp) (lam * (2 * ‖O‖ * c)) := by
  intro θ θ' z
  calc |vqcLoss V G state O cmp θ z - vqcLoss V G state O cmp θ' z|
      ≤ lam * |qOutput (state z) O (circuit V G (extendParam θ) T) -
          qOutput (state z) O (circuit V G (extendParam θ') T)| := hcmpLip _ _ _
    _ ≤ lam * ((2 * ‖O‖ * c) * paramDist θ θ') := by
        exact mul_le_mul_of_nonneg_left
          (abs_qOutput_circuit_sub_le V G hc (hstate z) O θ θ') hlam
    _ = lam * (2 * ‖O‖ * c) * paramDist θ θ' := by ring

end VQCLoss

/-! ### Answer 1: a uniform bound valid for every collaborative protocol -/

section Uniform

variable {Z : Type*} [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D] {T : ℕ}

/-- **Generalization of a collaboratively trained variational quantum model.**

`train S r` is the parameter vector returned by an arbitrary collaborative training protocol run
on the pooled sample `S` with internal randomness `r` (this covers local privatization, secure
aggregation, any number of communication rounds, and arbitrary post-processing: no structure of
the protocol is used, only that it returns a parameter in the cube `[-B,B]^T`).

With probability at least `1 - δ` over the sample, the population risk of the returned model
exceeds its empirical risk by at most
`√(log (2 (2m+1)^T / δ) / (2n)) + 2 L T B / m`. -/
theorem federated_vqc_generalization {ℓ : (Fin T → ℝ) → Z → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ParamLipschitz ℓ L) (hℓm : ∀ θ, Measurable (ℓ θ)) (hℓ : ∀ θ, UnitLoss (ℓ θ))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {R : Type*} (train : (Fin n → Z) → R → (Fin T → ℝ))
    (htrain : ∀ S r, train S r ∈ paramCube T B) :
    ∃ E : Set (Fin n → Z), MeasurableSet E ∧ 1 - δ ≤ (sampleMeasure D n).real E ∧
      ∀ S ∈ E, ∀ r : R,
        popRisk D (ℓ (train S r)) ≤ empRisk S (ℓ (train S r)) +
          (Real.sqrt (Real.log (2 * ((2 * m + 1) ^ T : ℕ) / δ) / (2 * n)) +
            2 * L * ((T : ℝ) * B / m)) := by
  obtain ⟨E, hEmeas, hEprob, hEbound⟩ :=
    exists_good_event_uniform_bound D hL0 hLip hℓm hℓ hn hm hB hδ hδ1
  refine ⟨E, hEmeas, hEprob, fun S hS r => ?_⟩
  have h := hEbound S hS (train S r) (htrain S r)
  have := (abs_le.1 h).2
  linarith [neg_abs_le (empRisk S (ℓ (train S r)) - popRisk D (ℓ (train S r))),
    (abs_le.1 h).1]

/-- The confidence radius in `federated_vqc_generalization`, made explicit for the choice
`m = n` of grid resolution: it equals `√((T log (2n+1) + log (2/δ)) / (2n)) + 2 L T B / n`,
i.e. `Õ(√(T / n))` for a circuit with `T` trainable gates. -/
lemma log_grid_bound {n T : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    Real.log (2 * ((2 * n + 1) ^ T : ℕ) / δ) = T * Real.log (2 * n + 1) + Real.log (2 / δ) := by
  have hpos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) ^ T := by positivity
  have h2 : (2 : ℝ) * (((2 * n + 1) ^ T : ℕ) : ℝ) / δ
      = (((2 * n + 1 : ℕ) : ℝ) ^ T) * (2 / δ) := by
    push_cast
    ring
  rw [h2, Real.log_mul (ne_of_gt hpos) (by positivity), Real.log_pow]
  push_cast
  ring

/-- **The bound of `federated_vqc_generalization`, instantiated at an actual quantum circuit.**

For a `T`-gate variational circuit with generators of norm at most `c`, observable `O`, input
states `state z` and a `lam`-Lipschitz `[0,1]`-valued comparison function, the model trained by an
arbitrary collaborative (and arbitrarily privatized) protocol satisfies, with probability at least
`1 - δ` over the pooled sample,

`population risk ≤ empirical risk + √(log (2 (2m+1)^T / δ) / (2n)) + 2 lam (2‖O‖c) T B / m`. -/
theorem federated_vqc_circuit_generalization {A : Type*} [CStarAlgebra A] [Nontrivial A]
    (V : ℕ → unitary A) (G : ℕ → selfAdjoint A) (state : Z → (A →L[ℂ] ℂ)) (O : A)
    (cmp : Z → ℝ → ℝ) {c lam : ℝ} (hc : ∀ k, ‖G k‖ ≤ c) (hlam : 0 ≤ lam)
    (hstate : ∀ z, ‖state z‖ ≤ 1) (hcmp : ∀ z y, cmp z y ∈ Set.Icc (0 : ℝ) 1)
    (hcmpLip : ∀ z y y', |cmp z y - cmp z y'| ≤ lam * |y - y'|)
    (hmeas : ∀ θ : Fin T → ℝ, Measurable (vqcLoss V G state O cmp θ))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {R : Type*} (train : (Fin n → Z) → R → (Fin T → ℝ))
    (htrain : ∀ S r, train S r ∈ paramCube T B) :
    ∃ E : Set (Fin n → Z), MeasurableSet E ∧ 1 - δ ≤ (sampleMeasure D n).real E ∧
      ∀ S ∈ E, ∀ r : R,
        popRisk D (vqcLoss V G state O cmp (train S r)) ≤
          empRisk S (vqcLoss V G state O cmp (train S r)) +
            (Real.sqrt (Real.log (2 * ((2 * m + 1) ^ T : ℕ) / δ) / (2 * n)) +
              2 * (lam * (2 * ‖O‖ * c)) * ((T : ℝ) * B / m)) := by
  have hc0 : 0 ≤ c := le_trans (norm_nonneg (G 0)) (hc 0)
  have hL0 : 0 ≤ lam * (2 * ‖O‖ * c) := by positivity
  exact federated_vqc_generalization D hL0
    (vqcLoss_paramLipschitz hc hlam hstate hcmpLip) hmeas
    (fun θ => vqcLoss_unitLoss hcmp θ) hn hm hB hδ hδ1 train htrain

end Uniform

/-! ### Answer 2: a privacy-based bound, independent of the model class -/

namespace DP

open FinDist

variable {Z : Type*} [Fintype Z]

/-- **Generalization of a differentially private federated learner.**

The `n` records are partitioned between `m` parties by `part`.  Party `j` runs its own
`ε`-differentially private mechanism `A j` on its own records only, and the server aggregates the
`m` messages into a hypothesis by an arbitrary (deterministic) function `aggregate` — for instance
into a parameter vector of a variational quantum circuit taken from a finite grid.

Then the expected population risk of the released hypothesis exceeds its expected empirical risk
by at most `exp ε - 1`.  Neither the number of parties, nor the number of parameters of the model,
nor the sample size enters this bound. -/
theorem federated_dp_generalization {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω']
    {n m : ℕ} (hn : 0 < n) (D : FinDist Z) (part : Fin n → Fin m)
    {Ω : Fin m → Type*} [∀ j, Fintype (Ω j)] (A : ∀ j : Fin m, (Fin n → Z) → FinDist (Ω j))
    (hloc : ∀ j, LocalTo part j (A j)) {ε : ℝ} (hε : 0 ≤ ε) (hA : ∀ j, IsDP (A j) ε)
    (aggregate : (∀ j, Ω j) → Ω') (ℓ : Ω' → Z → ℝ) (hℓ : ∀ o, UnitLoss (ℓ o)) :
    (sampleDist D n).expect
        (fun S => ((FinDist.pi fun j => A j S).map aggregate).expect fun o => D.expect (ℓ o))
      - (sampleDist D n).expect
        (fun S => ((FinDist.pi fun j => A j S).map aggregate).expect fun o => empRisk S (ℓ o))
      ≤ Real.exp ε - 1 :=
  dp_expected_generalization_le D _ ℓ hn hε
    ((isDP_pi_of_local part A hloc hA).map aggregate) hℓ

end DP

end QML
