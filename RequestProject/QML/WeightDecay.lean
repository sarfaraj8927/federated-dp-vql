import RequestProject.QML.Federated

/-!
# Weight decay in place of a hard parameter constraint

Every generalization bound proved so far (`QML.federated_vqc_generalization` and its
instances) assumes that the trained parameter lies in the cube `[-B,B]^T`, i.e. that the
collaborative protocol *projects* its iterates onto a bounded set.  Real training pipelines
instead add an `ℓ²` penalty (*weight decay*) and optimize over all of `ℝ^T`.

This file removes the hard constraint.  The observation is that the penalty enforces a
constraint by itself: if the returned parameter is an `s`-approximate minimizer of the
regularized empirical objective

`J_λ(θ) = R̂_S(θ) + (λ/2) ‖θ‖²`,

in the weak sense `J_λ(θ̂) ≤ J_λ(0) + s` — which any descent method started at the origin
guarantees, and which a *privatized* protocol only has to satisfy with the slack `s` that its
noise costs — then, because the loss is `[0,1]`-valued,

`‖θ̂‖² ≤ 2 (1 + s) / λ`,

so `θ̂` lies automatically in the cube of half-width `√(2(1+s)/λ)`.  Feeding this into the
uniform bound gives a generalization guarantee for unconstrained, weight-decayed federated
training, with the explicit radius `B = √(2(1+s)/λ)` in place of an assumed one.

* `QML.sqNorm`, `QML.regRisk` : the squared Euclidean norm and the regularized empirical risk;
* `QML.weightDecay_sqNorm_le` : the implicit norm bound `‖θ̂‖² ≤ 2(1+s)/λ`;
* `QML.weightDecay_mem_paramCube` : the resulting implicit cube constraint;
* `QML.federated_weightDecay_generalization` : **generalization for unconstrained weight-decayed
  federated training**, with no cube hypothesis on the protocol.
-/

namespace QML

open MeasureTheory ProbabilityTheory

variable {Z : Type*} [MeasurableSpace Z] {T : ℕ}

/-- The squared Euclidean norm of a parameter vector. -/
noncomputable def sqNorm (θ : Fin T → ℝ) : ℝ := ∑ k, θ k ^ 2

lemma sqNorm_nonneg (θ : Fin T → ℝ) : 0 ≤ sqNorm θ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

@[simp] lemma sqNorm_zero : sqNorm (fun _ : Fin T => (0 : ℝ)) = 0 := by
  simp [sqNorm]

lemma sq_le_sqNorm (θ : Fin T → ℝ) (k : Fin T) : θ k ^ 2 ≤ sqNorm θ :=
  Finset.single_le_sum (f := fun j => θ j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)

/-- The `ℓ²`-regularized empirical risk (empirical risk plus weight decay). -/
noncomputable def regRisk {n : ℕ} (S : Fin n → Z) (ℓ : (Fin T → ℝ) → Z → ℝ) (lam : ℝ)
    (θ : Fin T → ℝ) : ℝ :=
  empRisk S (ℓ θ) + lam / 2 * sqNorm θ

omit [MeasurableSpace Z] in
/-- **Weight decay implies a norm bound.**  For a `[0,1]`-valued loss, any parameter whose
regularized empirical risk is within `s` of the value at the origin has squared norm at most
`2 (1 + s) / λ`.  No optimality, convexity or smoothness is used: only the inequality
`J_λ(θ̂) ≤ J_λ(0) + s`. -/
theorem weightDecay_sqNorm_le {n : ℕ} (S : Fin n → Z) {ℓ : (Fin T → ℝ) → Z → ℝ}
    (hℓ : ∀ θ, UnitLoss (ℓ θ)) {lam s : ℝ} (hlam : 0 < lam)
    {θ : Fin T → ℝ} (hθ : regRisk S ℓ lam θ ≤ regRisk S ℓ lam (fun _ => 0) + s) :
    sqNorm θ ≤ 2 * (1 + s) / lam := by
  have hzero : regRisk S ℓ lam (fun _ => 0) = empRisk S (ℓ fun _ => 0) := by
    simp [regRisk]
  have h0 : empRisk S (ℓ fun _ => 0) ≤ 1 := empRisk_le_one S (hℓ _)
  have hpos : 0 ≤ empRisk S (ℓ θ) := empRisk_nonneg S (hℓ θ)
  have hθ' : empRisk S (ℓ θ) + lam / 2 * sqNorm θ ≤ empRisk S (ℓ fun _ => 0) + s := by
    rw [hzero] at hθ
    simpa [regRisk] using hθ
  rw [le_div_iff₀ hlam]
  linarith

omit [MeasurableSpace Z] in
/-- **Weight decay implies an implicit cube constraint.**  Under the hypothesis of
`weightDecay_sqNorm_le`, the parameter lies in the cube of half-width `√(2(1+s)/λ)`. -/
theorem weightDecay_mem_paramCube {n : ℕ} (S : Fin n → Z) {ℓ : (Fin T → ℝ) → Z → ℝ}
    (hℓ : ∀ θ, UnitLoss (ℓ θ)) {lam s : ℝ} (hlam : 0 < lam)
    {θ : Fin T → ℝ} (hθ : regRisk S ℓ lam θ ≤ regRisk S ℓ lam (fun _ => 0) + s) :
    θ ∈ paramCube T (Real.sqrt (2 * (1 + s) / lam)) := by
  intro k
  have hsq := weightDecay_sqNorm_le S hℓ hlam hθ
  have h1 : θ k ^ 2 ≤ 2 * (1 + s) / lam := le_trans (sq_le_sqNorm θ k) hsq
  have h2 : Real.sqrt (θ k ^ 2) ≤ Real.sqrt (2 * (1 + s) / lam) := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq_eq_abs] at h2

section

variable (D : Measure Z) [IsProbabilityMeasure D]

/-- **Generalization for unconstrained, weight-decayed federated training.**

`train S r` is the parameter returned by an arbitrary collaborative protocol (any privatization,
aggregation, number of rounds and internal randomness) run on the pooled sample `S`.  *No* bound
on the returned parameter is assumed; the only hypothesis is that the protocol does not increase
the regularized objective by more than its noise budget `s`, i.e.
`J_λ(train S r) ≤ J_λ(0) + s`.

Then with probability at least `1 - δ` over the sample, for every internal randomness,

`population risk ≤ empirical risk + √(log (2 (2m+1)^T / δ) / (2n)) + 2 L T √(2(1+s)/λ) / m`,

so the hard cube constraint of `federated_vqc_generalization` can be traded for weight decay, at
the price of the explicit radius `√(2(1+s)/λ)`. -/
theorem federated_weightDecay_generalization {ℓ : (Fin T → ℝ) → Z → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ParamLipschitz ℓ L) (hℓm : ∀ θ, Measurable (ℓ θ)) (hℓ : ∀ θ, UnitLoss (ℓ θ))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {lam s δ : ℝ} (hlam : 0 < lam) (hs : 0 ≤ s)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {R : Type*} (train : (Fin n → Z) → R → (Fin T → ℝ))
    (htrain : ∀ S r, regRisk S ℓ lam (train S r) ≤ regRisk S ℓ lam (fun _ => 0) + s) :
    ∃ E : Set (Fin n → Z), MeasurableSet E ∧ 1 - δ ≤ (sampleMeasure D n).real E ∧
      ∀ S ∈ E, ∀ r : R,
        popRisk D (ℓ (train S r)) ≤ empRisk S (ℓ (train S r)) +
          (Real.sqrt (Real.log (2 * ((2 * m + 1) ^ T : ℕ) / δ) / (2 * n)) +
            2 * L * ((T : ℝ) * Real.sqrt (2 * (1 + s) / lam) / m)) := by
  have hB : 0 < Real.sqrt (2 * (1 + s) / lam) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨E, hEmeas, hEprob, hEbound⟩ :=
    exists_good_event_uniform_bound D hL0 hLip hℓm hℓ hn hm hB hδ hδ1
  refine ⟨E, hEmeas, hEprob, fun S hS r => ?_⟩
  have hmem : train S r ∈ paramCube T (Real.sqrt (2 * (1 + s) / lam)) :=
    weightDecay_mem_paramCube S hℓ hlam (htrain S r)
  have h := hEbound S hS (train S r) hmem
  linarith [(abs_le.1 h).1, (abs_le.1 h).2]

end

end QML
