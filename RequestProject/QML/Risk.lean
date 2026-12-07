import Mathlib

/-!
# Risks of a hypothesis

Basic vocabulary for statistical learning: the empirical risk of a (loss) function on a finite
sample, and its population risk with respect to a data distribution.

Throughout the development a *hypothesis* is identified with the function
`z ↦ ℓ(hypothesis, z)` measuring its loss on a data point `z`, and all losses are assumed to take
values in `[0,1]` (any bounded loss can be rescaled to this range).
-/

namespace QML

open MeasureTheory

variable {Z : Type*}

/-- The empirical risk of the loss function `g` on the sample `S = (S 0, …, S (n-1))`. -/
noncomputable def empRisk {n : ℕ} (S : Fin n → Z) (g : Z → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, g (S i)

/-- The population risk (true risk) of the loss function `g` under the data distribution `D`. -/
noncomputable def popRisk [MeasurableSpace Z] (D : Measure Z) (g : Z → ℝ) : ℝ :=
  ∫ z, g z ∂D

/-- A loss function takes values in `[0,1]`. -/
def UnitLoss (g : Z → ℝ) : Prop := ∀ z, g z ∈ Set.Icc (0 : ℝ) 1

lemma UnitLoss.nonneg {g : Z → ℝ} (hg : UnitLoss g) (z : Z) : 0 ≤ g z := (hg z).1

lemma UnitLoss.le_one {g : Z → ℝ} (hg : UnitLoss g) (z : Z) : g z ≤ 1 := (hg z).2

lemma empRisk_nonneg {n : ℕ} (S : Fin n → Z) {g : Z → ℝ} (hg : UnitLoss g) :
    0 ≤ empRisk S g := by
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hg.nonneg _)

lemma empRisk_le_one {n : ℕ} (S : Fin n → Z) {g : Z → ℝ} (hg : UnitLoss g) :
    empRisk S g ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [empRisk]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : ∑ i, g (S i) ≤ (n : ℝ) := by
    calc ∑ i : Fin n, g (S i) ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => hg.le_one _
      _ = (n : ℝ) := by simp
  rw [empRisk, inv_mul_le_iff₀ hn']
  simpa using this

lemma popRisk_nonneg [MeasurableSpace Z] (D : Measure Z) {g : Z → ℝ} (hg : UnitLoss g) :
    0 ≤ popRisk D g :=
  integral_nonneg fun z => hg.nonneg z

lemma popRisk_le_one [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D]
    {g : Z → ℝ} (hgm : AEStronglyMeasurable g D) (hg : UnitLoss g) :
    popRisk D g ≤ 1 := by
  have hint : Integrable g D := by
    refine ⟨hgm, ?_⟩
    refine (hasFiniteIntegral_const (1 : ℝ)).mono ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg z)]
    simpa using hg.le_one z
  calc popRisk D g ≤ ∫ _z, (1 : ℝ) ∂D := by
        exact integral_mono hint (integrable_const 1) fun z => hg.le_one z
    _ = 1 := by simp

end QML
