import RequestProject.QML.UniformConvergence

/-!
# Unbounded losses: generalization under a sub-Gaussian tail assumption

All the generalization bounds of `RequestProject.QML.UniformConvergence` assume a `[0,1]`-valued
loss.  Real training objectives (squared error against a real-valued label, log-likelihood, …) are
unbounded, and dropping the boundedness assumption was listed as an open problem in the first
version of this development.  This file removes it: boundedness is replaced by the much weaker
requirement that the loss have a sub-Gaussian tail around its mean, and the whole chain
— Hoeffding-type tail bound, union bound over the parameter net, uniform convergence over the
cube — goes through with `1/4` (the sub-Gaussian constant of a `[0,1]` variable) replaced by the
sub-Gaussian variance proxy `v`.

Main results.

* `QML.SubGaussianLoss` : the loss is `v`-sub-Gaussian around its population risk.
* `QML.measureReal_empRisk_sub_popRisk_ge_le_subGaussian` : `P[R̂ - R ≥ t] ≤ exp(-n t²/(2v))`.
* `QML.measureReal_exists_abs_dev_ge_le_subGaussian` : the union bound over a finite family.
* `QML.exists_good_event_uniform_bound_subGaussian` : with probability `1 - δ`, *every* parameter
  of the cube `[-B,B]^T` has generalization gap at most
  `√(2 v (T log(2m+1) + log(2/δ)) / n) + 2 L T B / m`,
  i.e. the same `Õ(√(T/n))` rate as in the bounded case, with the range of the loss replaced by
  its sub-Gaussian scale.
* `QML.federated_subGaussian_generalization` : the corresponding statement for the output of an
  arbitrary collaborative (privatized) training protocol.
-/

namespace QML

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Z : Type*} [MeasurableSpace Z] {T : ℕ}

section

variable (D : Measure Z) [IsProbabilityMeasure D]

/-- The loss `g` is `v`-sub-Gaussian under `D`: its deviation from the population risk has a
Gaussian-type moment generating function with variance proxy `v`.  A `[0,1]`-valued loss is
`1/4`-sub-Gaussian (Hoeffding's lemma), so this generalizes the bounded case. -/
def SubGaussianLoss (g : Z → ℝ) (v : ℝ≥0) : Prop :=
  HasSubgaussianMGF (fun z => g z - popRisk D g) v D

section

variable {D}

lemma SubGaussianLoss.integrable {g : Z → ℝ} {v : ℝ≥0} (h : SubGaussianLoss D g v) :
    Integrable g D := by
  have h1 : MemLp (fun z => g z - popRisk D g) 1 D := by
    simpa using h.memLp 1
  have h2 : Integrable (fun z => g z - popRisk D g) D := by
    simpa using h1.integrable le_rfl
  have h3 := h2.add (integrable_const (popRisk D g))
  refine h3.congr ?_
  filter_upwards with z
  simp

/-- Sub-Gaussianity of a single record transfers to the `i`-th coordinate of an i.i.d. sample. -/
lemma SubGaussianLoss.eval {g : Z → ℝ} {v : ℝ≥0} (h : SubGaussianLoss D g v) {n : ℕ}
    (i : Fin n) :
    HasSubgaussianMGF (fun S : Fin n → Z => g (S i) - popRisk D g) v (sampleMeasure D n) := by
  have hmp : MeasurePreserving (fun S : Fin n → Z => S i) (sampleMeasure D n) D :=
    measurePreserving_eval (fun _ : Fin n => D) i
  have hmap : HasSubgaussianMGF (fun z => g z - popRisk D g) v
      (Measure.map (fun S : Fin n → Z => S i) (sampleMeasure D n)) := by
    rw [hmp.map_eq]; exact h
  exact HasSubgaussianMGF.of_map (Y := fun S : Fin n → Z => S i) (μ := sampleMeasure D n)
    ((measurable_pi_apply i).aemeasurable) hmap

end

/-- **One-sided tail bound for a sub-Gaussian loss.** -/
theorem measureReal_empRisk_sub_popRisk_ge_le_subGaussian {n : ℕ} (hn : 0 < n) {g : Z → ℝ}
    (hgm : Measurable g) {v : ℝ≥0} (hv : 0 < v) (hsg : SubGaussianLoss D g v) {t : ℝ}
    (ht : 0 ≤ t) :
    (sampleMeasure D n).real {S | t ≤ empRisk S g - popRisk D g} ≤
      Real.exp (-((n : ℝ) * t ^ 2) / (2 * v)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set c : ℝ := popRisk D g with hc
  set X : Fin n → (Fin n → Z) → ℝ := fun i S => g (S i) - c with hXdef
  have hindep : iIndepFun X (sampleMeasure D n) :=
    iIndepFun_pi (X := fun (_ : Fin n) (z : Z) => g z - c)
      (fun _ => (hgm.sub_const c).aemeasurable)
  have hsub : ∀ i : Fin n, HasSubgaussianMGF (X i) v (sampleMeasure D n) := fun i => hsg.eval i
  have key := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep (s := Finset.univ)
    (c := fun _ => v) (fun i _ => hsub i) (ε := (n : ℝ) * t) (by positivity)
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
  have hsc : ((∑ _i : Fin n, v : ℝ≥0) : ℝ) = (n : ℝ) * v := by
    push_cast
    simp
  rw [hsc]
  have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  field_simp

/-- **Two-sided tail bound for a sub-Gaussian loss.** -/
theorem measureReal_abs_empRisk_sub_popRisk_ge_le_subGaussian {n : ℕ} (hn : 0 < n) {g : Z → ℝ}
    (hgm : Measurable g) {v : ℝ≥0} (hv : 0 < v) (hsg : SubGaussianLoss D g v) {t : ℝ}
    (ht : 0 ≤ t) :
    (sampleMeasure D n).real {S | t ≤ |empRisk S g - popRisk D g|} ≤
      2 * Real.exp (-((n : ℝ) * t ^ 2) / (2 * v)) := by
  set h : Z → ℝ := fun z => -g z with hh
  have hhm : Measurable h := hgm.neg
  have hint : Integrable g D := hsg.integrable
  have hpop : popRisk D h = -popRisk D g := by
    simp only [hh, popRisk]
    rw [integral_neg]
  have hemp : ∀ S : Fin n → Z, empRisk S h = -empRisk S g := by
    intro S
    simp only [hh, empRisk, Finset.sum_neg_distrib]
    ring
  have hpop' : popRisk D (fun z => -g z) = -popRisk D g := hpop
  have hsgh : SubGaussianLoss D h v := by
    have hneg := hsg.neg
    refine HasSubgaussianMGF.congr hneg ?_
    filter_upwards with z
    simp only [hh, Pi.neg_apply, hpop']
    ring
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
    _ ≤ Real.exp (-((n : ℝ) * t ^ 2) / (2 * v)) + Real.exp (-((n : ℝ) * t ^ 2) / (2 * v)) := by
        gcongr
        · exact measureReal_empRisk_sub_popRisk_ge_le_subGaussian D hn hgm hv hsg ht
        · exact measureReal_empRisk_sub_popRisk_ge_le_subGaussian D hn hhm hv hsgh ht
    _ = 2 * Real.exp (-((n : ℝ) * t ^ 2) / (2 * v)) := by ring

/-- Union bound over a finite family of sub-Gaussian hypotheses. -/
theorem measureReal_exists_abs_dev_ge_le_subGaussian {Θ : Type*} (N : Finset Θ) (ℓ : Θ → Z → ℝ)
    (hℓm : ∀ θ, Measurable (ℓ θ)) {v : ℝ≥0} (hv : 0 < v)
    (hsg : ∀ θ, SubGaussianLoss D (ℓ θ) v) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (sampleMeasure D n).real {S | ∃ θ ∈ N, t ≤ |empRisk S (ℓ θ) - popRisk D (ℓ θ)|} ≤
      2 * N.card * Real.exp (-((n : ℝ) * t ^ 2) / (2 * v)) := by
  have hset : {S : Fin n → Z | ∃ θ ∈ N, t ≤ |empRisk S (ℓ θ) - popRisk D (ℓ θ)|}
      = ⋃ θ ∈ N, {S : Fin n → Z | t ≤ |empRisk S (ℓ θ) - popRisk D (ℓ θ)|} := by
    ext S; simp
  rw [hset]
  calc (sampleMeasure D n).real
        (⋃ θ ∈ N, {S : Fin n → Z | t ≤ |empRisk S (ℓ θ) - popRisk D (ℓ θ)|})
      ≤ ∑ θ ∈ N, (sampleMeasure D n).real {S | t ≤ |empRisk S (ℓ θ) - popRisk D (ℓ θ)|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _θ ∈ N, 2 * Real.exp (-((n : ℝ) * t ^ 2) / (2 * v)) :=
        Finset.sum_le_sum fun θ _ =>
          measureReal_abs_empRisk_sub_popRisk_ge_le_subGaussian D hn (hℓm θ) hv (hsg θ) ht
    _ = 2 * N.card * Real.exp (-((n : ℝ) * t ^ 2) / (2 * v)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- The population risk is Lipschitz in the parameters for any integrable Lipschitz loss family
(the bounded-loss hypothesis of `abs_popRisk_sub_popRisk_le` is not needed). -/
lemma abs_popRisk_sub_popRisk_le_of_integrable {ℓ : (Fin T → ℝ) → Z → ℝ} {L : ℝ}
    (hLip : ParamLipschitz ℓ L) (hint : ∀ θ, Integrable (ℓ θ) D) (θ θ' : Fin T → ℝ) :
    |popRisk D (ℓ θ) - popRisk D (ℓ θ')| ≤ L * paramDist θ θ' := by
  rw [popRisk, popRisk, ← integral_sub (hint θ) (hint θ')]
  refine le_trans (abs_integral_le_integral_abs) ?_
  calc ∫ z, |ℓ θ z - ℓ θ' z| ∂D ≤ ∫ _z, L * paramDist θ θ' ∂D := by
        refine integral_mono ?_ (integrable_const _) fun z => hLip θ θ' z
        exact ((hint θ).sub (hint θ')).abs
    _ = L * paramDist θ θ' := by simp

/-- **Uniform convergence for an unbounded, sub-Gaussian loss.**  With probability at least
`1 - δ` over the sample, *every* parameter of the cube `[-B,B]^T` satisfies

`|empirical risk - population risk| ≤ √(2 v log(2 (2m+1)^T / δ) / n) + 2 L T B / m`.

The `√(T/n)` rate of the bounded case survives; only the constant changes, from the range of the
loss to its sub-Gaussian scale `√v`. -/
theorem exists_good_event_uniform_bound_subGaussian {ℓ : (Fin T → ℝ) → Z → ℝ} {L : ℝ}
    (hL0 : 0 ≤ L) (hLip : ParamLipschitz ℓ L) (hℓm : ∀ θ, Measurable (ℓ θ))
    {v : ℝ≥0} (hv : 0 < v) (hsg : ∀ θ, SubGaussianLoss D (ℓ θ) v)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ E : Set (Fin n → Z), MeasurableSet E ∧
      1 - δ ≤ (sampleMeasure D n).real E ∧
      ∀ S ∈ E, ∀ θ ∈ paramCube T B,
        |empRisk S (ℓ θ) - popRisk D (ℓ θ)| ≤
          Real.sqrt (2 * v * Real.log (2 * ((2 * m + 1) ^ T : ℕ) / δ) / n) +
            2 * L * ((T : ℝ) * B / m) := by
  classical
  set N : ℝ := (((2 * m + 1) ^ T : ℕ) : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by
    rw [hN]
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  set t : ℝ := Real.sqrt (2 * v * Real.log (2 * N / δ) / n) with ht
  have hlog : 0 ≤ Real.log (2 * N / δ) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hδ]
    nlinarith
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hsq : t ^ 2 = 2 * v * Real.log (2 * N / δ) / n := by
    rw [ht, Real.sq_sqrt (by positivity)]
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
          Real.exp (-((n : ℝ) * t ^ 2) / (2 * v)) := by
        have hset : bad = {S : Fin n → Z | ∃ p ∈ gridNet T B m,
            t ≤ |empRisk S (ℓ p) - popRisk D (ℓ p)|} := by
          rw [hbad]; ext S; simp
        rw [hset]
        exact measureReal_exists_abs_dev_ge_le_subGaussian D _ ℓ hℓm hv hsg hn ht0
      have hexp : Real.exp (-((n : ℝ) * t ^ 2) / (2 * v)) = δ / (2 * N) := by
        rw [hsq]
        have hstep : -((n : ℝ) * (2 * v * Real.log (2 * N / δ) / n)) / (2 * v)
            = -Real.log (2 * N / δ) := by
          field_simp
        rw [hstep, Real.exp_neg, Real.exp_log (by positivity), inv_div]
      have hcard : ((gridNet T B m).card : ℝ) ≤ N := by
        rw [hN]; exact_mod_cast gridNet_card_le T B m
      have h2 : 2 * ((gridNet T B m).card : ℝ) * Real.exp (-((n : ℝ) * t ^ 2) / (2 * v))
          ≤ 2 * N * (δ / (2 * N)) := by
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
    obtain ⟨p, hp, hdist⟩ := gridNet_isNet (T := T) hB hm θ hθ
    have hint : ∀ ψ : Fin T → ℝ, Integrable (ℓ ψ) D := fun ψ => (hsg ψ).integrable
    have h1 : |empRisk S (ℓ θ) - empRisk S (ℓ p)| ≤ L * ((T : ℝ) * B / m) :=
      le_trans (abs_empRisk_sub_empRisk_le hL0 hLip S θ p)
        (mul_le_mul_of_nonneg_left hdist hL0)
    have h2 : |popRisk D (ℓ θ) - popRisk D (ℓ p)| ≤ L * ((T : ℝ) * B / m) :=
      le_trans (abs_popRisk_sub_popRisk_le_of_integrable D hLip hint θ p)
        (mul_le_mul_of_nonneg_left hdist hL0)
    have h3 : t ≤ |empRisk S (ℓ p) - popRisk D (ℓ p)| := by
      have hsplit : |(empRisk S (ℓ θ) - popRisk D (ℓ θ)) - (empRisk S (ℓ p) - popRisk D (ℓ p))|
          ≤ 2 * (L * ((T : ℝ) * B / m)) := by
        have he : (empRisk S (ℓ θ) - popRisk D (ℓ θ)) - (empRisk S (ℓ p) - popRisk D (ℓ p))
            = (empRisk S (ℓ θ) - empRisk S (ℓ p)) - (popRisk D (ℓ θ) - popRisk D (ℓ p)) := by
          ring
        rw [he]
        calc |(empRisk S (ℓ θ) - empRisk S (ℓ p)) - (popRisk D (ℓ θ) - popRisk D (ℓ p))|
            ≤ |empRisk S (ℓ θ) - empRisk S (ℓ p)| + |popRisk D (ℓ θ) - popRisk D (ℓ p)| :=
              abs_sub _ _
          _ ≤ 2 * (L * ((T : ℝ) * B / m)) := by linarith
      have := abs_sub_abs_le_abs_sub (empRisk S (ℓ θ) - popRisk D (ℓ θ))
        (empRisk S (ℓ p) - popRisk D (ℓ p))
      linarith
    exact hS (by rw [hbad]; exact Set.mem_biUnion hp h3)

/-- **Generalization of a collaboratively trained model with an unbounded loss.**  Exactly the
statement of `federated_vqc_generalization` with the `[0,1]`-boundedness of the loss replaced by
`v`-sub-Gaussianity. -/
theorem federated_subGaussian_generalization {ℓ : (Fin T → ℝ) → Z → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ParamLipschitz ℓ L) (hℓm : ∀ θ, Measurable (ℓ θ)) {v : ℝ≥0} (hv : 0 < v)
    (hsg : ∀ θ, SubGaussianLoss D (ℓ θ) v)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {R : Type*} (train : (Fin n → Z) → R → (Fin T → ℝ))
    (htrain : ∀ S r, train S r ∈ paramCube T B) :
    ∃ E : Set (Fin n → Z), MeasurableSet E ∧ 1 - δ ≤ (sampleMeasure D n).real E ∧
      ∀ S ∈ E, ∀ r : R,
        popRisk D (ℓ (train S r)) ≤ empRisk S (ℓ (train S r)) +
          (Real.sqrt (2 * v * Real.log (2 * ((2 * m + 1) ^ T : ℕ) / δ) / n) +
            2 * L * ((T : ℝ) * B / m)) := by
  obtain ⟨E, hEmeas, hEprob, hEbound⟩ :=
    exists_good_event_uniform_bound_subGaussian D hL0 hLip hℓm hv hsg hn hm hB hδ hδ1
  refine ⟨E, hEmeas, hEprob, fun S hS r => ?_⟩
  have h := hEbound S hS (train S r) (htrain S r)
  have := (abs_le.1 h).2
  linarith [neg_abs_le (empRisk S (ℓ (train S r)) - popRisk D (ℓ (train S r))),
    (abs_le.1 h).1]

end

end QML
