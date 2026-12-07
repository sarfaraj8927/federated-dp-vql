import RequestProject.QML.Privacy

/-!
# Approximate `(ε, δ)`-differential privacy

Pure `ε`-differential privacy, as formalized in `RequestProject.QML.Privacy`, is a strong
requirement: no practical mechanism (Gaussian noise, sub-sampled stochastic gradient descent,
finite-shot quantum measurement with a heavy tail) satisfies it exactly.  This file develops the
approximate variant `(ε, δ)`-DP that practical federated protocols actually satisfy.

We use the *expectation form* of the definition,

`𝔼[f(A S)] ≤ exp ε * 𝔼[f(A S')] + δ`  for every `f : Ω → [0,1]`,

which for finite output alphabets is the standard event form
`P[A S ∈ E] ≤ exp ε * P[A S' ∈ E] + δ` in disguise: `IsApproxDP.event` derives the event form by
taking `f` to be an indicator, and the converse is the usual layer-cake argument.  We take the
expectation form as the definition because it is the form that composes and post-processes
smoothly, and it is what the generalization argument consumes.

Main results.

* `IsDP.isApproxDP` : pure DP is the special case `δ = 0`.
* `IsApproxDP.event` : the event form `P[A S ∈ E] ≤ exp ε P[A S' ∈ E] + δ`.
* `IsApproxDP.map` : post-processing.
* `IsApproxDP.bindPair` : **adaptive two-fold composition** — running a second mechanism whose
  choice may depend on the output of the first costs `(ε₁+ε₂, exp ε₂ * δ₁ + δ₂)`.
* `approxDP_expected_generalization_le` : **approximate privacy still implies generalization** —
  the expected generalization gap is at most `exp ε - 1 + δ`.
-/

namespace QML

namespace FinDist

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The joint distribution of a first draw from `q` and a second draw from `r a`, where the
second mechanism may depend adaptively on the outcome `a` of the first. -/
def bindPair (q : FinDist α) (r : α → FinDist β) : FinDist (α × β) where
  prob p := q.prob p.1 * (r p.1).prob p.2
  prob_nonneg p := mul_nonneg (q.prob_nonneg _) ((r p.1).prob_nonneg _)
  prob_sum := by
    rw [Fintype.sum_prod_type]
    have : ∀ a, ∑ b, q.prob a * (r a).prob b = q.prob a := by
      intro a; rw [← Finset.mul_sum, (r a).prob_sum, mul_one]
    simp_rw [this]
    exact q.prob_sum

lemma expect_bindPair (q : FinDist α) (r : α → FinDist β) (f : α × β → ℝ) :
    (q.bindPair r).expect f = ∑ a, q.prob a * ((r a).expect fun b => f (a, b)) := by
  rw [FinDist.expect, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [FinDist.expect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by simp [FinDist.bindPair, mul_assoc]

lemma expect_map [DecidableEq β] (q : FinDist α) (φ : α → β) (f : β → ℝ) :
    (q.map φ).expect f = q.expect (f ∘ φ) := by
  classical
  simp only [FinDist.expect, FinDist.map, Function.comp_apply]
  rw [← Finset.sum_fiberwise (g := φ) (f := fun a => q.prob a * f (φ a)) (s := Finset.univ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [Finset.mem_filter] at ha
  rw [ha.2]

end FinDist

namespace DP

open Finset FinDist

variable {Z Ω : Type*} [Fintype Ω]

/-- `A` is `(ε, δ)`-differentially private (expectation form). -/
def IsApproxDP {n : ℕ} (A : (Fin n → Z) → FinDist Ω) (ε δ : ℝ) : Prop :=
  ∀ S S' : Fin n → Z, Neighbouring S S' → ∀ f : Ω → ℝ, (∀ o, 0 ≤ f o) → (∀ o, f o ≤ 1) →
    (A S).expect f ≤ Real.exp ε * (A S').expect f + δ

/-- Pure `ε`-DP is `(ε, 0)`-DP. -/
theorem IsDP.isApproxDP {n : ℕ} {A : (Fin n → Z) → FinDist Ω} {ε δ : ℝ} (hA : IsDP A ε)
    (hδ : 0 ≤ δ) : IsApproxDP A ε δ := by
  intro S S' h f hf0 _
  have := hA.expect_le h hf0
  linarith

/-- The event form of approximate differential privacy. -/
theorem IsApproxDP.event {n : ℕ} {A : (Fin n → Z) → FinDist Ω} {ε δ : ℝ} [DecidableEq Ω]
    (hA : IsApproxDP A ε δ) (S S' : Fin n → Z) (h : Neighbouring S S') (E : Finset Ω) :
    ∑ o ∈ E, (A S).prob o ≤ Real.exp ε * ∑ o ∈ E, (A S').prob o + δ := by
  have hind : ∀ q : FinDist Ω, q.expect (fun o => if o ∈ E then (1 : ℝ) else 0)
      = ∑ o ∈ E, q.prob o := by
    intro q
    simp [FinDist.expect, Finset.sum_ite_mem]
  have := hA S S' h (fun o => if o ∈ E then (1 : ℝ) else 0)
    (fun o => by by_cases ho : o ∈ E <;> simp [ho]) (fun o => by by_cases ho : o ∈ E <;> simp [ho])
  rwa [hind, hind] at this

/-- **Post-processing** preserves approximate differential privacy. -/
theorem IsApproxDP.map {n : ℕ} {A : (Fin n → Z) → FinDist Ω} {ε δ : ℝ} (hA : IsApproxDP A ε δ)
    {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] (φ : Ω → Ω') :
    IsApproxDP (fun S => (A S).map φ) ε δ := by
  intro S S' h f hf0 hf1
  simpa only [FinDist.expect_map] using hA S S' h (f ∘ φ) (fun o => hf0 _) (fun o => hf1 _)

/-- **Adaptive two-fold composition.**  The second mechanism may be chosen as a function of the
output of the first; the privacy parameters add (with an `exp ε₂` inflation of the first `δ`,
which is harmless in the regime `ε₂ = O(1)`). -/
theorem IsApproxDP.bindPair {n : ℕ} {Ω₂ : Type*} [Fintype Ω₂]
    {A₁ : (Fin n → Z) → FinDist Ω} {A₂ : Ω → (Fin n → Z) → FinDist Ω₂}
    {ε₁ δ₁ ε₂ δ₂ : ℝ} (h₁ : IsApproxDP A₁ ε₁ δ₁) (h₂ : ∀ o, IsApproxDP (A₂ o) ε₂ δ₂) :
    IsApproxDP (fun S => (A₁ S).bindPair fun o => A₂ o S) (ε₁ + ε₂)
      (Real.exp ε₂ * δ₁ + δ₂) := by
  intro S S' hnb f hf0 hf1
  set g : Ω → ℝ := fun o => (A₂ o S).expect fun b => f (o, b) with hgdef
  set g' : Ω → ℝ := fun o => (A₂ o S').expect fun b => f (o, b) with hg'def
  have hg'0 : ∀ o, 0 ≤ g' o := fun o => (A₂ o S').expect_nonneg fun b => hf0 _
  have hg'1 : ∀ o, g' o ≤ 1 := fun o => (A₂ o S').expect_le_of_le fun b => hf1 _
  have hstep2 : ∀ o, g o ≤ Real.exp ε₂ * g' o + δ₂ :=
    fun o => h₂ o S S' hnb (fun b => f (o, b)) (fun b => hf0 _) (fun b => hf1 _)
  have hexp₂ : (0 : ℝ) < Real.exp ε₂ := Real.exp_pos _
  have hfirst : (A₁ S).expect g ≤ Real.exp ε₂ * (A₁ S).expect g' + δ₂ := by
    calc (A₁ S).expect g ≤ (A₁ S).expect (fun o => Real.exp ε₂ * g' o + δ₂) :=
          (A₁ S).expect_mono hstep2
      _ = Real.exp ε₂ * (A₁ S).expect g' + δ₂ := by
          simp only [FinDist.expect, mul_add]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, (A₁ S).prob_sum, one_mul,
            Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun o _ => by ring
  have hsecond : (A₁ S).expect g' ≤ Real.exp ε₁ * (A₁ S').expect g' + δ₁ :=
    h₁ S S' hnb g' hg'0 hg'1
  have hcomb : (A₁ S).expect g ≤
      Real.exp (ε₁ + ε₂) * (A₁ S').expect g' + (Real.exp ε₂ * δ₁ + δ₂) := by
    have := mul_le_mul_of_nonneg_left hsecond hexp₂.le
    rw [Real.exp_add]
    nlinarith [hfirst, this]
  have hgoal1 : ((A₁ S).bindPair fun o => A₂ o S).expect f = (A₁ S).expect g := by
    rw [FinDist.expect_bindPair]; rfl
  have hgoal2 : ((A₁ S').bindPair fun o => A₂ o S').expect f = (A₁ S').expect g' := by
    rw [FinDist.expect_bindPair]; rfl
  show ((A₁ S).bindPair fun o => A₂ o S).expect f ≤
    Real.exp (ε₁ + ε₂) * ((A₁ S').bindPair fun o => A₂ o S').expect f + (Real.exp ε₂ * δ₁ + δ₂)
  rw [hgoal1, hgoal2]
  exact hcomb

/-! ### Approximate privacy still implies generalization -/

variable [Fintype Z]

section

variable (D : FinDist Z) {n : ℕ} (A : (Fin n → Z) → FinDist Ω) (ℓ : Ω → Z → ℝ)

/-- The exchangeability step under approximate privacy. -/
lemma sum_fresh_le_exp_mul_sum_train_approx {ε δ : ℝ} (hA : IsApproxDP A ε δ)
    (hℓ : ∀ o, UnitLoss (ℓ o)) (i : Fin n) :
    ∑ p : (Fin n → Z) × Z, pairWeight D p * outLoss A ℓ p.1 p.2
      ≤ Real.exp ε * (∑ p : (Fin n → Z) × Z, pairWeight D p * outLoss A ℓ p.1 (p.1 i)) + δ := by
  classical
  have hweight : ∑ p : (Fin n → Z) × Z, pairWeight D p = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [pairWeight]
    rw [← (sampleDist D n).prob_sum]
    exact Finset.sum_congr rfl fun S _ => by rw [← Finset.mul_sum, D.prob_sum, mul_one]
  have hswap : ∑ p : (Fin n → Z) × Z, pairWeight D p * outLoss A ℓ p.1 p.2
      = ∑ p : (Fin n → Z) × Z,
          pairWeight D p * outLoss A ℓ (Function.update p.1 i p.2) (p.1 i) := by
    refine Fintype.sum_equiv (swapEquiv (Z := Z) i) _ _ ?_
    rintro ⟨S, z⟩
    have hupd : Function.update (Function.update S i z) i (S i) = S := by
      rw [Function.update_idem, Function.update_eq_self]
    simp only [swapEquiv, Equiv.coe_fn_mk]
    rw [hupd, Function.update_self, pairWeight_swap]
  rw [hswap]
  have hterm : ∀ p : (Fin n → Z) × Z,
      pairWeight D p * outLoss A ℓ (Function.update p.1 i p.2) (p.1 i)
        ≤ pairWeight D p * (Real.exp ε * outLoss A ℓ p.1 (p.1 i) + δ) := by
    intro p
    have hdp : outLoss A ℓ (Function.update p.1 i p.2) (p.1 i)
        ≤ Real.exp ε * outLoss A ℓ p.1 (p.1 i) + δ :=
      hA _ _ (neighbouring_update p.1 i p.2) (fun o => ℓ o (p.1 i))
        (fun o => (hℓ o).nonneg _) (fun o => (hℓ o).le_one _)
    exact mul_le_mul_of_nonneg_left hdp (pairWeight_nonneg D p)
  calc ∑ p : (Fin n → Z) × Z, pairWeight D p * outLoss A ℓ (Function.update p.1 i p.2) (p.1 i)
      ≤ ∑ p : (Fin n → Z) × Z, pairWeight D p * (Real.exp ε * outLoss A ℓ p.1 (p.1 i) + δ) :=
        Finset.sum_le_sum fun p _ => hterm p
    _ = Real.exp ε * (∑ p : (Fin n → Z) × Z, pairWeight D p * outLoss A ℓ p.1 (p.1 i)) + δ := by
        have hterm2 : ∀ p : (Fin n → Z) × Z,
            pairWeight D p * (Real.exp ε * outLoss A ℓ p.1 (p.1 i) + δ)
              = Real.exp ε * (pairWeight D p * outLoss A ℓ p.1 (p.1 i)) + δ * pairWeight D p :=
          fun p => by ring
        rw [Finset.sum_congr rfl (fun p _ => hterm2 p), Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, hweight, mul_one]

/-- **Approximate differential privacy implies generalization (multiplicative form).** -/
theorem approxDP_expected_popRisk_le (hn : 0 < n) {ε δ : ℝ} (hA : IsApproxDP A ε δ)
    (hℓ : ∀ o, UnitLoss (ℓ o)) :
    (sampleDist D n).expect (fun S => (A S).expect fun o => D.expect (ℓ o)) ≤
      Real.exp ε *
        (sampleDist D n).expect (fun S => (A S).expect fun o => empRisk S (ℓ o)) + δ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set LHS := ∑ p : (Fin n → Z) × Z, pairWeight D p * outLoss A ℓ p.1 p.2 with hLHS
  have hstep : ∀ i : Fin n,
      LHS ≤ Real.exp ε * (∑ S : Fin n → Z, (sampleDist D n).prob S * outLoss A ℓ S (S i)) + δ := by
    intro i
    have h := sum_fresh_le_exp_mul_sum_train_approx D A ℓ hA hℓ i
    rwa [sum_pairWeight_eq D A ℓ i] at h
  have hsum : (n : ℝ) * LHS ≤ Real.exp ε * (∑ i : Fin n, ∑ S : Fin n → Z,
      (sampleDist D n).prob S * outLoss A ℓ S (S i)) + (n : ℝ) * δ := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hstep i)
    rw [Finset.sum_const, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const] at h
    simpa [nsmul_eq_mul] using h
  rw [expect_popRisk_eq D A ℓ, expect_empRisk_eq D A ℓ, ← hLHS]
  have hfinal : LHS ≤ (n : ℝ)⁻¹ * (Real.exp ε * (∑ i : Fin n, ∑ S : Fin n → Z,
      (sampleDist D n).prob S * outLoss A ℓ S (S i)) + (n : ℝ) * δ) := by
    calc LHS = (n : ℝ)⁻¹ * ((n : ℝ) * LHS) := by field_simp
      _ ≤ (n : ℝ)⁻¹ * (Real.exp ε * (∑ i : Fin n, ∑ S : Fin n → Z,
            (sampleDist D n).prob S * outLoss A ℓ S (S i)) + (n : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
  have hexpand : (n : ℝ)⁻¹ * (Real.exp ε * (∑ i : Fin n, ∑ S : Fin n → Z,
      (sampleDist D n).prob S * outLoss A ℓ S (S i)) + (n : ℝ) * δ)
      = Real.exp ε * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∑ S : Fin n → Z,
          (sampleDist D n).prob S * outLoss A ℓ S (S i)) + δ := by
    field_simp
  linarith [hfinal, hexpand.le, hexpand.ge]

/-- **Approximate differential privacy implies generalization (additive form).**

The expected generalization gap of an `(ε, δ)`-differentially private learner with `[0,1]`-valued
loss is at most `exp ε - 1 + δ ≈ ε + δ`.  As in the pure case the bound involves neither the
number of parameters of the model nor the sample size. -/
theorem approxDP_expected_generalization_le (hn : 0 < n) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hA : IsApproxDP A ε δ) (hℓ : ∀ o, UnitLoss (ℓ o)) :
    (sampleDist D n).expect (fun S => (A S).expect fun o => D.expect (ℓ o))
      - (sampleDist D n).expect (fun S => (A S).expect fun o => empRisk S (ℓ o))
      ≤ Real.exp ε - 1 + δ := by
  set R := (sampleDist D n).expect (fun S => (A S).expect fun o => empRisk S (ℓ o)) with hR
  have hmul := approxDP_expected_popRisk_le D A ℓ hn hA hℓ
  have hR0 : 0 ≤ R := by
    refine (sampleDist D n).expect_nonneg fun S => ?_
    exact (A S).expect_nonneg fun o => empRisk_nonneg S (hℓ o)
  have hR1 : R ≤ 1 := by
    refine (sampleDist D n).expect_le_of_le fun S => ?_
    exact (A S).expect_le_of_le fun o => empRisk_le_one S (hℓ o)
  have hexp : 1 ≤ Real.exp ε := Real.one_le_exp hε
  nlinarith [hmul, hR0, hR1, hexp]

end

end DP

end QML
