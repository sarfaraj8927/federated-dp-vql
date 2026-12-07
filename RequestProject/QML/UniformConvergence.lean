import RequestProject.QML.Concentration
import RequestProject.QML.Covering

/-!
# Uniform convergence for variational quantum models

Combining the Hoeffding bound of `RequestProject.QML.Concentration` with the explicit parameter
net of `RequestProject.QML.Covering` we obtain a bound on the generalization gap that holds
*simultaneously for every parameter in the cube* `[-B,B]^T`.

The point of a uniform bound in the privacy-preserving setting is that it applies to *whatever*
parameter the (possibly randomized, possibly privatized) training procedure returns: no property
of the learning algorithm is used, only that its output lies in the parameter cube.  In particular
it survives arbitrary post-processing of privatized messages exchanged between the parties.
-/

namespace QML

open MeasureTheory ProbabilityTheory

variable {Z : Type*} [MeasurableSpace Z] {T : ℕ}

section

variable (D : Measure Z) [IsProbabilityMeasure D]

/-- The deviation over the whole cube is controlled by the deviation over the grid net, up to
the Lipschitz error `2 * L * γ` with `γ = T * B / m`. -/
theorem measureReal_exists_cube_dev_ge_le {ℓ : (Fin T → ℝ) → Z → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ParamLipschitz ℓ L) (hℓm : ∀ θ, Measurable (ℓ θ)) (hℓ : ∀ θ, UnitLoss (ℓ θ))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {B t : ℝ} (hB : 0 < B) (ht : 0 ≤ t) :
    (sampleMeasure D n).real
        {S | ∃ θ ∈ paramCube T B,
          t + 2 * L * ((T : ℝ) * B / m) ≤ |empRisk S (ℓ θ) - popRisk D (ℓ θ)|} ≤
      2 * ((2 * m + 1) ^ T : ℕ) * Real.exp (-2 * n * t ^ 2) := by
  classical
  set γ : ℝ := (T : ℝ) * B / m with hγ
  have hnet := gridNet_isNet (T := T) hB hm
  have hsubset : {S : Fin n → Z | ∃ θ ∈ paramCube T B,
        t + 2 * L * γ ≤ |empRisk S (ℓ θ) - popRisk D (ℓ θ)|} ⊆
      {S | ∃ p ∈ gridNet T B m, t ≤ |empRisk S (ℓ p) - popRisk D (ℓ p)|} := by
    intro S hS
    obtain ⟨θ, hθ, hdev⟩ := hS
    obtain ⟨p, hp, hdist⟩ := hnet θ hθ
    refine ⟨p, hp, ?_⟩
    have h1 : |empRisk S (ℓ θ) - empRisk S (ℓ p)| ≤ L * γ :=
      le_trans (abs_empRisk_sub_empRisk_le hL0 hLip S θ p)
        (by exact mul_le_mul_of_nonneg_left hdist hL0)
    have h2 : |popRisk D (ℓ θ) - popRisk D (ℓ p)| ≤ L * γ :=
      le_trans (abs_popRisk_sub_popRisk_le D hLip hℓm hℓ θ p)
        (by exact mul_le_mul_of_nonneg_left hdist hL0)
    have h3 : |empRisk S (ℓ θ) - popRisk D (ℓ θ)| ≤
        |empRisk S (ℓ p) - popRisk D (ℓ p)| + 2 * (L * γ) := by
      have := abs_sub_abs_le_abs_sub (empRisk S (ℓ θ) - popRisk D (ℓ θ))
        (empRisk S (ℓ p) - popRisk D (ℓ p))
      have habs : |(empRisk S (ℓ θ) - popRisk D (ℓ θ)) - (empRisk S (ℓ p) - popRisk D (ℓ p))| ≤
          2 * (L * γ) := by
        have hsplit : (empRisk S (ℓ θ) - popRisk D (ℓ θ)) - (empRisk S (ℓ p) - popRisk D (ℓ p))
            = (empRisk S (ℓ θ) - empRisk S (ℓ p)) - (popRisk D (ℓ θ) - popRisk D (ℓ p)) := by
          ring
        rw [hsplit]
        calc |(empRisk S (ℓ θ) - empRisk S (ℓ p)) - (popRisk D (ℓ θ) - popRisk D (ℓ p))|
            ≤ |empRisk S (ℓ θ) - empRisk S (ℓ p)| + |popRisk D (ℓ θ) - popRisk D (ℓ p)| :=
              abs_sub _ _
          _ ≤ L * γ + L * γ := by gcongr
          _ = 2 * (L * γ) := by ring
      linarith
    linarith
  calc (sampleMeasure D n).real {S | ∃ θ ∈ paramCube T B,
          t + 2 * L * γ ≤ |empRisk S (ℓ θ) - popRisk D (ℓ θ)|}
      ≤ (sampleMeasure D n).real
          {S | ∃ p ∈ gridNet T B m, t ≤ |empRisk S (ℓ p) - popRisk D (ℓ p)|} :=
        measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ 2 * (gridNet T B m).card * Real.exp (-2 * n * t ^ 2) :=
        measureReal_exists_abs_dev_ge_le D _ ℓ hℓm hℓ hn ht
    _ ≤ 2 * ((2 * m + 1) ^ T : ℕ) * Real.exp (-2 * n * t ^ 2) := by
        have : ((gridNet T B m).card : ℝ) ≤ (((2 * m + 1) ^ T : ℕ) : ℝ) := by
          exact_mod_cast gridNet_card_le T B m
        have hpos : (0 : ℝ) ≤ Real.exp (-2 * n * t ^ 2) := (Real.exp_pos _).le
        nlinarith [this, hpos]

/-- **Uniform generalization bound for a variational quantum model.**

With probability at least `1 - δ` over the draw of an i.i.d. sample of size `n`, *every*
parameter `θ` in the cube `[-B,B]^T` has generalization gap at most

`sqrt (log (2 (2m+1)^T / δ) / (2n)) + 2 L T B / m`.

Choosing the grid resolution `m` large makes the second term negligible while the first grows
only like `sqrt (T log m / n)`: the sample complexity is governed by the number `T` of trainable
gates, not by the dimension of the Hilbert space. -/
theorem exists_good_event_uniform_bound {ℓ : (Fin T → ℝ) → Z → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ParamLipschitz ℓ L) (hℓm : ∀ θ, Measurable (ℓ θ)) (hℓ : ∀ θ, UnitLoss (ℓ θ))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ E : Set (Fin n → Z), MeasurableSet E ∧
      1 - δ ≤ (sampleMeasure D n).real E ∧
      ∀ S ∈ E, ∀ θ ∈ paramCube T B,
        |empRisk S (ℓ θ) - popRisk D (ℓ θ)| ≤
          Real.sqrt (Real.log (2 * ((2 * m + 1) ^ T : ℕ) / δ) / (2 * n)) +
            2 * L * ((T : ℝ) * B / m) := by
  classical
  set N : ℝ := (((2 * m + 1) ^ T : ℕ) : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by
    rw [hN]
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set t : ℝ := Real.sqrt (Real.log (2 * N / δ) / (2 * n)) with ht
  have hlog : 0 ≤ Real.log (2 * N / δ) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hδ]
    nlinarith
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hsq : t ^ 2 = Real.log (2 * N / δ) / (2 * n) := by
    rw [ht, Real.sq_sqrt (by positivity)]
  -- the bad event, restricted to the finite net, is measurable
  set bad : Set (Fin n → Z) :=
    ⋃ p ∈ gridNet T B m, {S : Fin n → Z | t ≤ |empRisk S (ℓ p) - popRisk D (ℓ p)|} with hbad
  have hmeas_dev : ∀ p : Fin T → ℝ,
      Measurable fun S : Fin n → Z => |empRisk S (ℓ p) - popRisk D (ℓ p)| := by
    intro p
    have : Measurable fun S : Fin n → Z => empRisk S (ℓ p) := by
      unfold empRisk
      exact measurable_const.mul
        (Finset.measurable_sum _ fun i _ => (hℓm p).comp (measurable_pi_apply i))
    exact (this.sub measurable_const).abs
  have hbadmeas : MeasurableSet bad := by
    rw [hbad]
    exact MeasurableSet.biUnion (gridNet T B m).countable_toSet fun p _ =>
      measurableSet_le measurable_const (hmeas_dev p)
  refine ⟨badᶜ, hbadmeas.compl, ?_, ?_⟩
  · have hle : (sampleMeasure D n).real bad ≤ δ := by
      have h1 : (sampleMeasure D n).real bad ≤ 2 * (gridNet T B m).card *
          Real.exp (-2 * n * t ^ 2) := by
        have hset : bad = {S : Fin n → Z | ∃ p ∈ gridNet T B m,
            t ≤ |empRisk S (ℓ p) - popRisk D (ℓ p)|} := by
          rw [hbad]; ext S; simp
        rw [hset]
        exact measureReal_exists_abs_dev_ge_le D _ ℓ hℓm hℓ hn ht0
      have hexp : Real.exp (-2 * n * t ^ 2) = δ / (2 * N) := by
        rw [hsq]
        have : -2 * (n : ℝ) * (Real.log (2 * N / δ) / (2 * n)) = -Real.log (2 * N / δ) := by
          field_simp
        rw [this, Real.exp_neg, Real.exp_log (by positivity), inv_div]
      have hcard : ((gridNet T B m).card : ℝ) ≤ N := by
        rw [hN]; exact_mod_cast gridNet_card_le T B m
      have h2 : 2 * ((gridNet T B m).card : ℝ) * Real.exp (-2 * n * t ^ 2) ≤ 2 * N * (δ / (2 * N)) := by
        rw [hexp]
        have : (0:ℝ) ≤ δ / (2 * N) := by positivity
        nlinarith
      have h3 : 2 * N * (δ / (2 * N)) = δ := by field_simp
      linarith [h1, h2, h3.le, h3.ge]
    have : (sampleMeasure D n).real badᶜ = 1 - (sampleMeasure D n).real bad := by
      rw [measureReal_compl hbadmeas]
      simp
    rw [this]
    linarith
  · intro S hS θ hθ
    by_contra hcon
    push_neg at hcon
    have : S ∈ {S : Fin n → Z | ∃ θ ∈ paramCube T B,
        t + 2 * L * ((T : ℝ) * B / m) ≤ |empRisk S (ℓ θ) - popRisk D (ℓ θ)|} := by
      exact ⟨θ, hθ, le_of_lt (by linarith)⟩
    -- transfer to the net, contradicting `S ∈ badᶜ`
    obtain ⟨θ', hθ', hdev⟩ := this
    obtain ⟨p, hp, hdist⟩ := gridNet_isNet (T := T) hB hm θ' hθ'
    have h1 : |empRisk S (ℓ θ') - empRisk S (ℓ p)| ≤ L * ((T : ℝ) * B / m) :=
      le_trans (abs_empRisk_sub_empRisk_le hL0 hLip S θ' p)
        (mul_le_mul_of_nonneg_left hdist hL0)
    have h2 : |popRisk D (ℓ θ') - popRisk D (ℓ p)| ≤ L * ((T : ℝ) * B / m) :=
      le_trans (abs_popRisk_sub_popRisk_le D hLip hℓm hℓ θ' p)
        (mul_le_mul_of_nonneg_left hdist hL0)
    have h3 : t ≤ |empRisk S (ℓ p) - popRisk D (ℓ p)| := by
      have hsplit : |(empRisk S (ℓ θ') - popRisk D (ℓ θ')) - (empRisk S (ℓ p) - popRisk D (ℓ p))|
          ≤ 2 * (L * ((T : ℝ) * B / m)) := by
        have he : (empRisk S (ℓ θ') - popRisk D (ℓ θ')) - (empRisk S (ℓ p) - popRisk D (ℓ p))
            = (empRisk S (ℓ θ') - empRisk S (ℓ p)) - (popRisk D (ℓ θ') - popRisk D (ℓ p)) := by
          ring
        rw [he]
        calc |(empRisk S (ℓ θ') - empRisk S (ℓ p)) - (popRisk D (ℓ θ') - popRisk D (ℓ p))|
            ≤ |empRisk S (ℓ θ') - empRisk S (ℓ p)| + |popRisk D (ℓ θ') - popRisk D (ℓ p)| :=
              abs_sub _ _
          _ ≤ 2 * (L * ((T : ℝ) * B / m)) := by linarith
      have := abs_sub_abs_le_abs_sub (empRisk S (ℓ θ') - popRisk D (ℓ θ'))
        (empRisk S (ℓ p) - popRisk D (ℓ p))
      linarith
    exact hS (by rw [hbad]; exact Set.mem_biUnion hp h3)

end

end QML
