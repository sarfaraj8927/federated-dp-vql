import RequestProject.QML.Concentration
import RequestProject.QML.ShotNoise
import RequestProject.QML.UniformConvergence

/-!
# Shots, privacy and accuracy in one budget

On hardware the empirical risk is not observable: what the learner sees is a **shot estimate**, the
average of `N` measurement outcomes per data point.  Elsewhere in this development the shot count
`N` appears only as a *privacy* resource (`RequestProject.QML.ShotNoise`: `N ≤ ε μ n` shots already
make the released observable `ε`-differentially private, with no artificial noise).  That was gap
#6 of the review: the same `N` also controls an *estimation error*, and the two effects have to be
traded off inside one bound.

This file closes that loop.

* `QML.measureReal_shotSum_ge_le` — Hoeffding's inequality for **independent, not identically
  distributed** `[0,1]`-valued outcomes;
* `QML.measureReal_abs_shotAvg_ge_le` — its two-sided form, in average form;
* `QML.shotEmpRisk`, `QML.measureReal_abs_shotEmpRisk_sub_empRisk_ge_le` — the shot-estimated
  empirical risk of a variational model and its deviation from the ideal empirical risk, over the
  `n N` shot outcomes;
* `QML.shots_privacy_accuracy_budget` — **the three-way budget**: on the intersection of the
  uniform-convergence event (over the data sample) and the shot event (over the device's
  randomness), the population risk of *every* parameter of the cube is at most its **observable**
  shot risk plus the shot error plus the statistical gap.
-/

namespace QML

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

/-! ### Hoeffding for independent, non-identically distributed bounded outcomes -/

section Hetero

variable {ι : Type*} [Fintype ι] [Nonempty ι] (ν : ι → Measure ℝ)
  [∀ i, IsProbabilityMeasure (ν i)]

/-- One-sided Hoeffding bound for independent outcomes: `φ i (ω i)` takes values in `[0,1]` and has
mean `c i` under `ν i`; the sum of the centred outcomes exceeds `|ι| t` with probability at most
`exp (−2 |ι| t²)`.  Unlike `QML.measureReal_empRisk_sub_popRisk_ge_le`, the coordinates need not be
identically distributed — which is what the shot model requires, since each data point has its own
success probability. -/
theorem measureReal_shotSum_ge_le (φ : ι → ℝ → ℝ) (hφm : ∀ i, Measurable (φ i))
    (hb : ∀ i, ∀ᵐ x ∂(ν i), φ i x ∈ Set.Icc (0 : ℝ) 1)
    (c : ι → ℝ) (hc : ∀ i, ∫ x, φ i x ∂(ν i) = c i) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi ν).real {ω : ι → ℝ | (Fintype.card ι : ℝ) * t ≤ ∑ i, (φ i (ω i) - c i)}
      ≤ Real.exp (-2 * Fintype.card ι * t ^ 2) := by
  classical
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set μ : Measure (ι → ℝ) := Measure.pi ν with hμ
  set X : ι → (ι → ℝ) → ℝ := fun i ω => φ i (ω i) - c i with hX
  have hindep : iIndepFun X μ :=
    iIndepFun_pi (X := fun (i : ι) (x : ℝ) => φ i x - c i)
      (fun i => ((hφm i).sub_const (c i)).aemeasurable)
  have hsub : ∀ i : ι, HasSubgaussianMGF (X i) ((1 : ℝ≥0) / 4) μ := by
    intro i
    have hmp : MeasurePreserving (fun ω : ι → ℝ => ω i) μ (ν i) := measurePreserving_eval ν i
    have hbi : ∀ᵐ ω ∂μ, (fun ω : ι → ℝ => φ i (ω i)) ω ∈ Set.Icc (0 : ℝ) 1 :=
      hmp.quasiMeasurePreserving.ae (hb i)
    have hmean : ∫ ω, (fun ω : ι → ℝ => φ i (ω i)) ω ∂μ = c i := by
      rw [← hc i, ← hmp.map_eq,
        integral_map (measurable_pi_apply i).aemeasurable (hφm i).aestronglyMeasurable]
    have hgen := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := fun ω : ι → ℝ => φ i (ω i))
      (((hφm i).comp (measurable_pi_apply i)).aemeasurable) hbi
    rw [hmean] at hgen
    have hcoe : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 : ℝ≥0) / 4 := by
      rw [show ((1 : ℝ) - 0) = 1 by ring]
      simp only [nnnorm_one]
      rw [div_pow]
      norm_num
    rwa [hcoe] at hgen
  have key := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep (s := Finset.univ)
    (c := fun _ => (1 : ℝ≥0) / 4) (fun i _ => hsub i) (ε := (Fintype.card ι : ℝ) * t)
    (by positivity)
  refine key.trans (le_of_eq ?_)
  congr 1
  have hsc : ((∑ _i : ι, ((1 : ℝ≥0) / 4) : ℝ≥0) : ℝ) = (Fintype.card ι : ℝ) / 4 := by
    push_cast
    simp [Finset.card_univ]
    ring
  rw [hsc]
  field_simp
  ring

/-- **Two-sided Hoeffding bound for the shot average.**  The average of `|ι|` independent
`[0,1]`-valued outcomes deviates from the average of their means by at least `t` with probability
at most `2 exp (−2 |ι| t²)`. -/
theorem measureReal_abs_shotAvg_ge_le
    (hb : ∀ i, ∀ᵐ x ∂(ν i), x ∈ Set.Icc (0 : ℝ) 1) (c : ι → ℝ) (hc : ∀ i, ∫ x, x ∂(ν i) = c i)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi ν).real
        {ω : ι → ℝ | t ≤ |(Fintype.card ι : ℝ)⁻¹ * ∑ i, ω i - (Fintype.card ι : ℝ)⁻¹ * ∑ i, c i|}
      ≤ 2 * Real.exp (-2 * Fintype.card ι * t ^ 2) := by
  classical
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  -- the upper tail
  have hup := measureReal_shotSum_ge_le ν (fun _ x => x) (fun _ => measurable_id) hb c hc ht
  -- the lower tail, via the reflected outcomes `1 - x`
  have hlow := measureReal_shotSum_ge_le ν (fun _ x => 1 - x)
    (fun _ => measurable_const.sub measurable_id)
    (fun i => by
      filter_upwards [hb i] with x hx
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (fun i => 1 - c i)
    (fun i => by
      have hint : Integrable (fun x : ℝ => x) (ν i) := by
        refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
        refine (hasFiniteIntegral_const (1 : ℝ)).mono ?_
        filter_upwards [hb i] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
        simpa using hx.2
      rw [integral_sub (integrable_const 1) hint, hc i]
      simp) ht
  have hsubset :
      {ω : ι → ℝ | t ≤ |(Fintype.card ι : ℝ)⁻¹ * ∑ i, ω i - (Fintype.card ι : ℝ)⁻¹ * ∑ i, c i|}
        ⊆ {ω : ι → ℝ | (Fintype.card ι : ℝ) * t ≤ ∑ i, (ω i - c i)}
          ∪ {ω : ι → ℝ | (Fintype.card ι : ℝ) * t ≤ ∑ i, ((1 - ω i) - (1 - c i))} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    have hsum : (Fintype.card ι : ℝ)⁻¹ * ∑ i, ω i - (Fintype.card ι : ℝ)⁻¹ * ∑ i, c i
        = (Fintype.card ι : ℝ)⁻¹ * ∑ i, (ω i - c i) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [hsum] at hω
    have hrefl : ∑ i, ((1 - ω i) - (1 - c i)) = -∑ i, (ω i - c i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rcases abs_cases ((Fintype.card ι : ℝ)⁻¹ * ∑ i, (ω i - c i)) with ⟨he, _⟩ | ⟨he, _⟩
    · left
      simp only [Set.mem_setOf_eq]
      rw [he] at hω
      have := mul_le_mul_of_nonneg_left hω hcard.le
      calc (Fintype.card ι : ℝ) * t ≤ (Fintype.card ι : ℝ) *
            ((Fintype.card ι : ℝ)⁻¹ * ∑ i, (ω i - c i)) := this
        _ = ∑ i, (ω i - c i) := by field_simp
    · right
      simp only [Set.mem_setOf_eq, hrefl]
      rw [he] at hω
      have := mul_le_mul_of_nonneg_left hω hcard.le
      calc (Fintype.card ι : ℝ) * t
          ≤ (Fintype.card ι : ℝ) * -((Fintype.card ι : ℝ)⁻¹ * ∑ i, (ω i - c i)) := this
        _ = -∑ i, (ω i - c i) := by field_simp
  calc (Measure.pi ν).real
        {ω : ι → ℝ | t ≤ |(Fintype.card ι : ℝ)⁻¹ * ∑ i, ω i - (Fintype.card ι : ℝ)⁻¹ * ∑ i, c i|}
      ≤ (Measure.pi ν).real
          ({ω : ι → ℝ | (Fintype.card ι : ℝ) * t ≤ ∑ i, (ω i - c i)}
            ∪ {ω : ι → ℝ | (Fintype.card ι : ℝ) * t ≤ ∑ i, ((1 - ω i) - (1 - c i))}) :=
        measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ (Measure.pi ν).real {ω : ι → ℝ | (Fintype.card ι : ℝ) * t ≤ ∑ i, (ω i - c i)}
        + (Measure.pi ν).real
            {ω : ι → ℝ | (Fintype.card ι : ℝ) * t ≤ ∑ i, ((1 - ω i) - (1 - c i))} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * Fintype.card ι * t ^ 2) + Real.exp (-2 * Fintype.card ι * t ^ 2) := by
        gcongr
    _ = 2 * Real.exp (-2 * Fintype.card ι * t ^ 2) := by ring

end Hetero

/-! ### The shot-estimated empirical risk -/

section Shots

variable {Z : Type*} [MeasurableSpace Z] {T : ℕ}

/-- The **shot-estimated empirical risk**: the average of the `n N` measurement outcomes, `N` shots
for each of the `n` data points.  This is the quantity a hardware experiment can actually
evaluate; `QML.empRisk` is its idealised `N → ∞` limit. -/
noncomputable def shotEmpRisk {n N : ℕ} (ω : Fin n × Fin N → ℝ) : ℝ :=
  ((n * N : ℕ) : ℝ)⁻¹ * ∑ p, ω p

omit [MeasurableSpace Z] in
/-- **The shot estimate concentrates on the empirical risk.**  If the device returns independent
outcomes in `[0,1]` whose mean on data point `i` is the ideal loss `g (S i)`, the shot-estimated
empirical risk deviates from the ideal empirical risk by `t` with probability at most
`2 exp (−2 n N t²)`. -/
theorem measureReal_abs_shotEmpRisk_sub_empRisk_ge_le {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (ν : Fin n × Fin N → Measure ℝ) [∀ p, IsProbabilityMeasure (ν p)]
    (hb : ∀ p, ∀ᵐ x ∂(ν p), x ∈ Set.Icc (0 : ℝ) 1)
    (g : Z → ℝ) (S : Fin n → Z) (hmean : ∀ p, ∫ x, x ∂(ν p) = g (S p.1)) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi ν).real {ω : Fin n × Fin N → ℝ | t ≤ |shotEmpRisk ω - empRisk S g|}
      ≤ 2 * Real.exp (-2 * (n * N : ℕ) * t ^ 2) := by
  classical
  have hne : Nonempty (Fin n × Fin N) := ⟨⟨⟨0, hn⟩, ⟨0, hN⟩⟩⟩
  have hcard : Fintype.card (Fin n × Fin N) = n * N := by simp
  have hcard' : ((Fintype.card (Fin n × Fin N) : ℕ) : ℝ) = ((n * N : ℕ) : ℝ) := by
    rw [hcard]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- the average of the means is exactly the empirical risk
  have hmeans : (Fintype.card (Fin n × Fin N) : ℝ)⁻¹ * ∑ p : Fin n × Fin N, g (S p.1)
      = empRisk S g := by
    have hsum : ∑ p : Fin n × Fin N, g (S p.1) = (N : ℝ) * ∑ i, g (S i) := by
      rw [Fintype.sum_prod_type]
      simp [Finset.sum_const, Finset.mul_sum, mul_comm]
    rw [hcard', hsum]
    simp only [empRisk]
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    push_cast
    field_simp
  have hkey := measureReal_abs_shotAvg_ge_le ν hb (fun p => g (S p.1)) hmean ht
  rw [hmeans] at hkey
  have hset : {ω : Fin n × Fin N → ℝ | t ≤ |shotEmpRisk ω - empRisk S g|}
      = {ω : Fin n × Fin N → ℝ |
          t ≤ |(Fintype.card (Fin n × Fin N) : ℝ)⁻¹ * ∑ p, ω p - empRisk S g|} := by
    ext ω
    simp only [Set.mem_setOf_eq, shotEmpRisk, hcard']
  rw [hset]
  refine hkey.trans (le_of_eq ?_)
  rw [hcard']

/-- **The three-way budget: shots, privacy and accuracy.**

Fix a sample on which uniform convergence holds with radius `gap` (the statistical error, which the
privacy mechanism cannot spoil, by `QML.federated_vqc_generalization`), and a parameter `θ` in the
cube.  Then with probability at least `1 − 2 e^{−2 n N t²}` over the *device's* randomness, the
population risk of `θ` is bounded by the quantity the experimenter can actually measure — the shot
risk — plus the shot error `t` plus `gap`.

Combined with `QML.shotNoise_free_privacy_federated` (`N ≤ ε μ n` shots already give `ε`-DP with no
artificial noise) this is a single budget in which the shot count buys privacy and costs accuracy.
-/
theorem shots_privacy_accuracy_budget {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (D : Measure Z) (ν : Fin n × Fin N → Measure ℝ) [∀ p, IsProbabilityMeasure (ν p)]
    (hb : ∀ p, ∀ᵐ x ∂(ν p), x ∈ Set.Icc (0 : ℝ) 1)
    {ℓ : (Fin T → ℝ) → Z → ℝ} {B gap : ℝ} (S : Fin n → Z)
    (huc : ∀ θ ∈ paramCube T B, |empRisk S (ℓ θ) - popRisk D (ℓ θ)| ≤ gap)
    {θ : Fin T → ℝ} (hθ : θ ∈ paramCube T B)
    (hmean : ∀ p, ∫ x, x ∂(ν p) = ℓ θ (S p.1)) {t : ℝ} (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-2 * (n * N : ℕ) * t ^ 2)
      ≤ (Measure.pi ν).real
          {ω : Fin n × Fin N → ℝ | popRisk D (ℓ θ) ≤ shotEmpRisk ω + t + gap} := by
  classical
  have hdev := measureReal_abs_shotEmpRisk_sub_empRisk_ge_le hn hN ν hb (ℓ θ) S hmean ht
  set Bad : Set (Fin n × Fin N → ℝ) :=
    {ω : Fin n × Fin N → ℝ | t ≤ |shotEmpRisk ω - empRisk S (ℓ θ)|} with hBad
  set Good : Set (Fin n × Fin N → ℝ) :=
    {ω : Fin n × Fin N → ℝ | popRisk D (ℓ θ) ≤ shotEmpRisk ω + t + gap} with hGood
  have hsubset : Badᶜ ⊆ Good := by
    intro ω hω
    have hlt : |shotEmpRisk ω - empRisk S (ℓ θ)| < t := by
      by_contra hcon
      exact hω (by simpa [hBad, Set.mem_setOf_eq] using not_lt.1 hcon)
    have h1 := abs_le.1 (le_of_lt hlt)
    have h2 := abs_le.1 (huc θ hθ)
    simp only [hGood, Set.mem_setOf_eq]
    linarith [h1.1, h1.2, h2.1, h2.2]
  have hmono : (Measure.pi ν).real Badᶜ ≤ (Measure.pi ν).real Good :=
    measureReal_mono hsubset (measure_ne_top _ _)
  have hcompl : (Measure.pi ν).real Badᶜ = 1 - (Measure.pi ν).real Bad := by
    have hmeas : MeasurableSet Bad := by
      simp only [hBad]
      exact measurableSet_le measurable_const
        ((measurable_const.mul (Finset.measurable_sum _ fun p _ => measurable_pi_apply p)).sub_const
          _).abs
    rw [measureReal_compl hmeas]
    simp
  have : 1 - 2 * Real.exp (-2 * (n * N : ℕ) * t ^ 2) ≤ (Measure.pi ν).real Badᶜ := by
    rw [hcompl]
    linarith [hdev]
  exact this.trans hmono

/-- **The accuracy price of "privacy for free".**  In the shot-noise privacy regime `N ≤ ε μ n` of
`QML.shotNoise_free_privacy_federated`, the shot error at confidence `β` cannot be smaller than
`(1/n) √(log(2/β) / (2 ε μ))`: quantum measurement noise buys `ε`-differential privacy at an
accuracy cost that decays like `1/n`, rather than the `T/(ε n)` of an additive classical
mechanism.  (For `N = ε μ n` the two sides are equal.) -/
theorem free_privacy_shot_error {n N : ℕ} (hn : 0 < n) {ε μ Lg : ℝ} (hε : 0 < ε) (hμ : 0 < μ)
    (hLg : 0 ≤ Lg) (hN : (N : ℝ) ≤ ε * μ * n) :
    (1 / (n : ℝ)) * Real.sqrt (Lg / (2 * ε * μ)) ≤ Real.sqrt (Lg / (2 * (n * N : ℕ))) ∨
      (N : ℝ) = 0 := by
  rcases eq_or_lt_of_le (Nat.cast_nonneg N : (0:ℝ) ≤ N) with h0 | hNpos
  · exact Or.inr h0.symm
  refine Or.inl ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hprod : ((n * N : ℕ) : ℝ) = (n : ℝ) * N := by push_cast; ring
  have hkey : Lg / (2 * ε * μ) / (n : ℝ) ^ 2 ≤ Lg / (2 * ((n : ℝ) * N)) := by
    rw [div_div]
    refine div_le_div_of_nonneg_left hLg (by positivity) ?_
    have : (n : ℝ) * N ≤ (n : ℝ) * (ε * μ * n) := by
      exact mul_le_mul_of_nonneg_left hN hn'.le
    nlinarith [this]
  calc (1 / (n : ℝ)) * Real.sqrt (Lg / (2 * ε * μ))
      = Real.sqrt (Lg / (2 * ε * μ) / (n : ℝ) ^ 2) := by
        rw [show Lg / (2 * ε * μ) / (n : ℝ) ^ 2 = (Lg / (2 * ε * μ)) * (1 / (n : ℝ)) ^ 2 by
          field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        ring
    _ ≤ Real.sqrt (Lg / (2 * ((n : ℝ) * N))) := Real.sqrt_le_sqrt hkey
    _ = Real.sqrt (Lg / (2 * (n * N : ℕ))) := by rw [hprod]

end Shots

end QML
