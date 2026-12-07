import RequestProject.QML.Risk

/-!
# Hoeffding-type concentration for i.i.d. samples

The sample space of an i.i.d. sample of size `n` drawn from the data distribution `D` is the
product measure `D^n` on `Fin n → Z`.  We record the two-sided Hoeffding bound

`D^n {S | t ≤ |empRisk S g - popRisk D g|} ≤ 2 * exp (-2 * n * t ^ 2)`

for a `[0,1]`-valued loss `g`, together with a union bound over a finite family of hypotheses.
-/

namespace QML

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Z : Type*} [MeasurableSpace Z]

/-- The distribution of an i.i.d. sample of size `n` drawn from `D`. -/
noncomputable def sampleMeasure (D : Measure Z) (n : ℕ) : Measure (Fin n → Z) :=
  Measure.pi fun _ : Fin n => D

instance sampleMeasure_isProbabilityMeasure (D : Measure Z) [IsProbabilityMeasure D] (n : ℕ) :
    IsProbabilityMeasure (sampleMeasure D n) := by
  unfold sampleMeasure; infer_instance

section

variable (D : Measure Z) [IsProbabilityMeasure D]

/-- Hoeffding's inequality, one-sided version: the empirical risk of a `[0,1]`-valued loss
exceeds its population risk by `t` with probability at most `exp (-2 n t ^ 2)`. -/
theorem measureReal_empRisk_sub_popRisk_ge_le {n : ℕ} (hn : 0 < n) {g : Z → ℝ}
    (hgm : Measurable g) (hg : UnitLoss g) {t : ℝ} (ht : 0 ≤ t) :
    (sampleMeasure D n).real {S | t ≤ empRisk S g - popRisk D g} ≤
      Real.exp (-2 * n * t ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set μ : Measure (Fin n → Z) := sampleMeasure D n with hμ
  set c : ℝ := popRisk D g with hc
  set X : Fin n → (Fin n → Z) → ℝ := fun i S => g (S i) - c with hXdef
  have hmp : ∀ i : Fin n, MeasurePreserving (fun S : Fin n → Z => S i) μ D := fun i =>
    measurePreserving_eval (fun _ : Fin n => D) i
  have hmarg : ∀ i : Fin n, ∫ S, g (S i) ∂μ = c := by
    intro i
    rw [hc, popRisk, ← (hmp i).map_eq, integral_map (measurable_pi_apply i).aemeasurable hgm.aestronglyMeasurable]
  have hindep : iIndepFun X μ :=
    iIndepFun_pi (X := fun (_ : Fin n) (z : Z) => g z - c)
      (fun _ => (hgm.sub_const c).aemeasurable)
  have hsub : ∀ i : Fin n, HasSubgaussianMGF (X i) ((1 : ℝ≥0) / 4) μ := by
    intro i
    have hb : ∀ᵐ S ∂μ, g (S i) ∈ Set.Icc (0 : ℝ) 1 := ae_of_all _ fun S => hg (S i)
    have := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := fun S => g (S i))
      ((hgm.comp (measurable_pi_apply i)).aemeasurable) hb
    rw [hmarg i] at this
    have hcoe : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 : ℝ≥0) / 4 := by
      rw [show ((1 : ℝ) - 0) = 1 by ring]
      simp only [nnnorm_one]
      rw [div_pow]
      norm_num
    rwa [hcoe] at this
  have key := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep (s := Finset.univ)
    (c := fun _ => (1 : ℝ≥0) / 4) (fun i _ => hsub i) (ε := (n : ℝ) * t)
    (by positivity)
  have hset : {S : Fin n → Z | t ≤ empRisk S g - popRisk D g}
      = {S | (n : ℝ) * t ≤ ∑ i, X i S} := by
    ext S
    have hsum : ∑ i, X i S = (∑ i, g (S i)) - n * c := by
      simp [hXdef, Finset.sum_sub_distrib]
    simp only [Set.mem_setOf_eq, hsum, empRisk, ← hc]
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_left h (le_of_lt hn')
      calc (n : ℝ) * t ≤ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, g (S i) - c) := this
        _ = (∑ i, g (S i)) - n * c := by field_simp
    · intro h
      have h2 : (n : ℝ)⁻¹ * ((n : ℝ) * t) ≤ (n : ℝ)⁻¹ * ((∑ i, g (S i)) - n * c) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      calc t = (n : ℝ)⁻¹ * ((n : ℝ) * t) := by field_simp
        _ ≤ (n : ℝ)⁻¹ * ((∑ i, g (S i)) - n * c) := h2
        _ = (n : ℝ)⁻¹ * ∑ i, g (S i) - c := by field_simp
  rw [hset]
  refine key.trans (le_of_eq ?_)
  congr 1
  have hsc : ((∑ _i : Fin n, ((1 : ℝ≥0) / 4) : ℝ≥0) : ℝ) = (n : ℝ) / 4 := by
    push_cast
    simp
    ring
  rw [hsc]
  field_simp
  ring

/-- Hoeffding's inequality, two-sided version. -/
theorem measureReal_abs_empRisk_sub_popRisk_ge_le {n : ℕ} (hn : 0 < n) {g : Z → ℝ}
    (hgm : Measurable g) (hg : UnitLoss g) {t : ℝ} (ht : 0 ≤ t) :
    (sampleMeasure D n).real {S | t ≤ |empRisk S g - popRisk D g|} ≤
      2 * Real.exp (-2 * n * t ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set h : Z → ℝ := fun z => 1 - g z with hh
  have hhm : Measurable h := measurable_const.sub hgm
  have hhu : UnitLoss h := by
    intro z
    constructor
    · simpa [hh] using hg.le_one z
    · simpa [hh] using hg.nonneg z
  have hint : Integrable g D := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    refine (hasFiniteIntegral_const (1 : ℝ)).mono ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg z)]
    simpa using hg.le_one z
  have hpop : popRisk D h = 1 - popRisk D g := by
    simp only [hh, popRisk]
    rw [integral_sub (integrable_const 1) hint]
    simp
  have hemp : ∀ S : Fin n → Z, empRisk S h = 1 - empRisk S g := by
    intro S
    simp only [hh, empRisk, Finset.sum_sub_distrib]
    rw [show (∑ _i : Fin n, (1 : ℝ)) = (n : ℝ) by simp]
    field_simp
  have hsubset : {S : Fin n → Z | t ≤ |empRisk S g - popRisk D g|} ⊆
      {S | t ≤ empRisk S g - popRisk D g} ∪ {S | t ≤ empRisk S h - popRisk D h} := by
    intro S hS
    simp only [Set.mem_setOf_eq] at hS
    rcases abs_cases (empRisk S g - popRisk D g) with ⟨he, _⟩ | ⟨he, _⟩
    · exact Or.inl (by simpa [he] using hS)
    · refine Or.inr ?_
      simp only [Set.mem_setOf_eq, hemp, hpop]
      have : t ≤ -(empRisk S g - popRisk D g) := by simpa [he] using hS
      linarith
  calc (sampleMeasure D n).real {S | t ≤ |empRisk S g - popRisk D g|}
      ≤ (sampleMeasure D n).real
          ({S | t ≤ empRisk S g - popRisk D g} ∪ {S | t ≤ empRisk S h - popRisk D h}) :=
        measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ (sampleMeasure D n).real {S | t ≤ empRisk S g - popRisk D g} +
          (sampleMeasure D n).real {S | t ≤ empRisk S h - popRisk D h} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * n * t ^ 2) + Real.exp (-2 * n * t ^ 2) := by
        gcongr
        · exact measureReal_empRisk_sub_popRisk_ge_le D hn hgm hg ht
        · exact measureReal_empRisk_sub_popRisk_ge_le D hn hhm hhu ht
    _ = 2 * Real.exp (-2 * n * t ^ 2) := by ring

/-- Union bound: uniform deviation over a finite family of hypotheses. -/
theorem measureReal_exists_abs_dev_ge_le {Θ : Type*} (N : Finset Θ) (ℓ : Θ → Z → ℝ)
    (hℓm : ∀ θ, Measurable (ℓ θ)) (hℓ : ∀ θ, UnitLoss (ℓ θ)) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 ≤ t) :
    (sampleMeasure D n).real {S | ∃ θ ∈ N, t ≤ |empRisk S (ℓ θ) - popRisk D (ℓ θ)|} ≤
      2 * N.card * Real.exp (-2 * n * t ^ 2) := by
  have hset : {S : Fin n → Z | ∃ θ ∈ N, t ≤ |empRisk S (ℓ θ) - popRisk D (ℓ θ)|}
      = ⋃ θ ∈ N, {S : Fin n → Z | t ≤ |empRisk S (ℓ θ) - popRisk D (ℓ θ)|} := by
    ext S; simp
  rw [hset]
  calc (sampleMeasure D n).real (⋃ θ ∈ N, {S : Fin n → Z | t ≤ |empRisk S (ℓ θ) - popRisk D (ℓ θ)|})
      ≤ ∑ θ ∈ N, (sampleMeasure D n).real {S | t ≤ |empRisk S (ℓ θ) - popRisk D (ℓ θ)|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _θ ∈ N, 2 * Real.exp (-2 * n * t ^ 2) :=
        Finset.sum_le_sum fun θ _ =>
          measureReal_abs_empRisk_sub_popRisk_ge_le D hn (hℓm θ) (hℓ θ) ht
    _ = 2 * N.card * Real.exp (-2 * n * t ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

end

end QML
