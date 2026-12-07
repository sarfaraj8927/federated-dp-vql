import RequestProject.QML.UniformConvergence
import RequestProject.QML.Privacy

/-!
# One setting for both bounds

The two headline bounds of this development were proved in different probabilistic settings: the
uniform-convergence bound (`QML.exists_good_event_uniform_bound`) over a general measure space, and
the privacy bound (`QML.DP.dp_expected_generalization_le`) over a finite alphabet with a
finitely-supported distribution.  Reading them as "the gap is at most the minimum of the two" was
therefore an informal synthesis — gap #7 of the review.  This file removes the gap by bridging the
two settings and stating a single theorem.

* `QML.FinDist.toMeasure` — the measure on a finite alphabet induced by a finite distribution, with
  `QML.FinDist.toMeasure_singleton`, `QML.FinDist.popRisk_toMeasure` and
  `QML.FinDist.integral_sampleMeasure_eq_expect` (the `n`-fold product measure computes the same
  expectations as `QML.DP.sampleDist`);
* `QML.unified_expected_generalization_le` — **one statement, both bounds**: for a finite alphabet
  the expected generalization gap of *any* learner whose output lies in the parameter cube is at
  most the uniform-convergence radius plus the failure probability `δ`, and if in addition the
  learner is `ε`-differentially private the gap is at most `e^ε − 1`; hence it is at most the
  minimum of the two.
-/

namespace QML

open MeasureTheory Finset

namespace FinDist

variable {Z : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]

/-- The measure on a finite alphabet induced by a finite distribution. -/
noncomputable def toMeasure (D : FinDist Z) : Measure Z :=
  Measure.sum fun z => (ENNReal.ofReal (D.prob z)) • Measure.dirac z

@[simp] lemma toMeasure_singleton (D : FinDist Z) (z : Z) :
    D.toMeasure {z} = ENNReal.ofReal (D.prob z) := by
  classical
  simp only [toMeasure, Measure.sum_apply _ (measurableSet_singleton z)]
  simp [Set.indicator_apply, tsum_fintype, Finset.sum_ite_eq']

lemma toMeasure_real_singleton (D : FinDist Z) (z : Z) :
    D.toMeasure.real {z} = D.prob z := by
  rw [Measure.real, toMeasure_singleton, ENNReal.toReal_ofReal (D.prob_nonneg z)]

instance (D : FinDist Z) : IsFiniteMeasure D.toMeasure := by
  constructor
  have : D.toMeasure Set.univ = ∑ z : Z, ENNReal.ofReal (D.prob z) := by
    classical
    rw [← Finset.sum_congr rfl (fun z (_ : z ∈ (Finset.univ : Finset Z)) =>
      (toMeasure_singleton D z))]
    rw [← measure_biUnion_finset (by simp [Set.PairwiseDisjoint, Set.Pairwise])
      (fun z _ => measurableSet_singleton z)]
    congr 1
    ext z
    simp
  rw [this]
  exact ENNReal.sum_lt_top.2 fun z _ => ENNReal.ofReal_lt_top

instance (D : FinDist Z) : IsProbabilityMeasure D.toMeasure := by
  classical
  constructor
  have hun : (Set.univ : Set Z) = ⋃ z ∈ (Finset.univ : Finset Z), ({z} : Set Z) := by
    ext z; simp
  rw [hun, measure_biUnion_finset (by simp [Set.PairwiseDisjoint, Set.Pairwise])
      (fun z _ => measurableSet_singleton z)]
  have : ∀ z : Z, D.toMeasure {z} = ENNReal.ofReal (D.prob z) := toMeasure_singleton D
  simp only [this]
  rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => D.prob_nonneg z, D.prob_sum]
  simp

/-- Expectations under `toMeasure` are the finite sums of `FinDist.expect`. -/
lemma integral_toMeasure_eq_expect (D : FinDist Z) (f : Z → ℝ) :
    ∫ z, f z ∂D.toMeasure = D.expect f := by
  classical
  rw [integral_fintype _ (Integrable.of_finite)]
  simp only [toMeasure_real_singleton, smul_eq_mul, FinDist.expect]

/-- The population risk under `toMeasure` is the finite-distribution expectation. -/
lemma popRisk_toMeasure (D : FinDist Z) (g : Z → ℝ) :
    popRisk D.toMeasure g = D.expect g := integral_toMeasure_eq_expect D g

/-- The `n`-fold product measure agrees with the sample distribution on singletons. -/
lemma sampleMeasure_singleton (D : FinDist Z) (n : ℕ) (S : Fin n → Z) :
    sampleMeasure D.toMeasure n {S} = ENNReal.ofReal ((DP.sampleDist D n).prob S) := by
  classical
  have hbox : ({S} : Set (Fin n → Z)) = Set.univ.pi fun i => ({S i} : Set Z) := by
    ext ω
    constructor
    · rintro rfl i _; simp
    · intro h
      funext i
      simpa using h i (Set.mem_univ i)
  rw [sampleMeasure, hbox, Measure.pi_pi]
  simp only [toMeasure_singleton]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => D.prob_nonneg (S i)]
  rfl

/-- Integrals against the `n`-fold product measure are the finite sums of `FinDist.expect`. -/
lemma integral_sampleMeasure_eq_expect (D : FinDist Z) (n : ℕ) (f : (Fin n → Z) → ℝ) :
    ∫ S, f S ∂(sampleMeasure D.toMeasure n) = (DP.sampleDist D n).expect f := by
  classical
  rw [integral_fintype _ (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Measure.real, sampleMeasure_singleton D n S,
    ENNReal.toReal_ofReal ((DP.sampleDist D n).prob_nonneg S)]
  simp

end FinDist

/-! ### The unified statement -/

/-- Linearity of `FinDist.expect` in the integrand. -/
lemma FinDist.expect_sub {α : Type*} [Fintype α] (q : FinDist α) (f g : α → ℝ) :
    q.expect f - q.expect g = q.expect fun a => f a - g a := by
  simp only [FinDist.expect, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

variable {Z : Type*} [Fintype Z] [DecidableEq Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
  {T : ℕ}

omit [MeasurableSpace Z] [MeasurableSingletonClass Z] in
/-- **Both bounds in one setting.**

Let the data alphabet be finite, let the loss be `[0,1]`-valued, and let `A` be *any* federated
protocol releasing a message `o` decoded to a parameter `dec o` in the cube `[-B,B]^T`.  Let `G` be
the set of samples on which uniform convergence holds with radius `rad` (by
`QML.exists_good_event_uniform_bound` its complement has mass at most `δ`).

1. *(capacity)* Whatever `A` does, its expected generalization gap is at most `rad + δ`.
2. *(privacy)* If in addition `A` is `ε`-differentially private, the gap is at most `e^ε − 1`.

Hence the gap is at most `min (rad + δ) (e^ε − 1)` — a single formal statement over one
probability space, rather than an informal synthesis of two bounds proved in different settings.
The bridge lemmas above (`QML.FinDist.integral_sampleMeasure_eq_expect`) identify the finite-sum
expectations used here with the integrals against the product measure used in
`RequestProject.QML.UniformConvergence`. -/
theorem unified_expected_generalization_le {Ω : Type*} [Fintype Ω] {n : ℕ} (hn : 0 < n)
    (D : FinDist Z) (A : (Fin n → Z) → FinDist Ω) (dec : Ω → Fin T → ℝ)
    {ℓ : (Fin T → ℝ) → Z → ℝ} (hℓ : ∀ θ, UnitLoss (ℓ θ))
    {rad δ ε : ℝ} (hrad : 0 ≤ rad) (hε : 0 ≤ ε)
    (G : Finset (Fin n → Z))
    (hGgood : ∀ S ∈ G, ∀ θ ∈ paramCube T B, |empRisk S (ℓ θ) - D.expect (ℓ θ)| ≤ rad)
    (hGmass : ∑ S ∈ Finset.univ \ G, (DP.sampleDist D n).prob S ≤ δ)
    (hdec : ∀ o, dec o ∈ paramCube T B)
    (hA : DP.IsDP A ε) :
    (DP.sampleDist D n).expect
        (fun S => (A S).expect fun o => D.expect (ℓ (dec o)))
      - (DP.sampleDist D n).expect (fun S => (A S).expect fun o => empRisk S (ℓ (dec o)))
      ≤ min (rad + δ) (Real.exp ε - 1) := by
  classical
  set ℓ' : Ω → Z → ℝ := fun o => ℓ (dec o) with hℓ'
  have hℓ'unit : ∀ o, UnitLoss (ℓ' o) := fun o => hℓ (dec o)
  set F : (Fin n → Z) → ℝ := fun S =>
    ((A S).expect fun o => D.expect (ℓ' o)) - ((A S).expect fun o => empRisk S (ℓ' o)) with hF
  have hlin : (DP.sampleDist D n).expect F
      = (DP.sampleDist D n).expect (fun S => (A S).expect fun o => D.expect (ℓ' o))
        - (DP.sampleDist D n).expect (fun S => (A S).expect fun o => empRisk S (ℓ' o)) :=
    ((DP.sampleDist D n).expect_sub _ _).symm
  refine le_min ?_ ?_
  · -- capacity bound
    have hFgood : ∀ S ∈ G, F S ≤ rad := by
      intro S hS
      have hdiff : F S = (A S).expect fun o => D.expect (ℓ' o) - empRisk S (ℓ' o) :=
        (A S).expect_sub _ _
      rw [hdiff]
      refine (A S).expect_le_of_le fun o => ?_
      have := abs_le.1 (hGgood S hS (dec o) (hdec o))
      linarith [this.1, this.2]
    have hFbad : ∀ S, F S ≤ 1 := by
      intro S
      have h1 : ((A S).expect fun o => D.expect (ℓ' o)) ≤ 1 :=
        (A S).expect_le_of_le fun o => D.expect_le_of_le fun z => (hℓ'unit o).le_one z
      have h2 : 0 ≤ (A S).expect fun o => empRisk S (ℓ' o) :=
        (A S).expect_nonneg fun o => empRisk_nonneg S (hℓ'unit o)
      simp only [hF]
      linarith
    have hsplit : (DP.sampleDist D n).expect F
        = ∑ S ∈ G, (DP.sampleDist D n).prob S * F S
          + ∑ S ∈ Finset.univ \ G, (DP.sampleDist D n).prob S * F S := by
      rw [FinDist.expect, ← Finset.sum_sdiff (Finset.subset_univ G)]
      ring
    have hG1 : ∑ S ∈ G, (DP.sampleDist D n).prob S * F S
        ≤ ∑ S ∈ G, (DP.sampleDist D n).prob S * rad :=
      Finset.sum_le_sum fun S hS =>
        mul_le_mul_of_nonneg_left (hFgood S hS) ((DP.sampleDist D n).prob_nonneg S)
    have hG1' : ∑ S ∈ G, (DP.sampleDist D n).prob S * rad ≤ rad := by
      rw [← Finset.sum_mul]
      have hle : ∑ S ∈ G, (DP.sampleDist D n).prob S ≤ 1 := by
        have htot := (DP.sampleDist D n).prob_sum
        have hnn : 0 ≤ ∑ S ∈ Finset.univ \ G, (DP.sampleDist D n).prob S :=
          Finset.sum_nonneg fun S _ => (DP.sampleDist D n).prob_nonneg S
        have hsum := Finset.sum_sdiff (f := (DP.sampleDist D n).prob) (Finset.subset_univ G)
        rw [← hsum] at htot
        linarith
      nlinarith [Finset.sum_nonneg (fun S (_ : S ∈ G) => (DP.sampleDist D n).prob_nonneg S)]
    have hG2 : ∑ S ∈ Finset.univ \ G, (DP.sampleDist D n).prob S * F S ≤ δ := by
      calc ∑ S ∈ Finset.univ \ G, (DP.sampleDist D n).prob S * F S
          ≤ ∑ S ∈ Finset.univ \ G, (DP.sampleDist D n).prob S * 1 :=
            Finset.sum_le_sum fun S _ =>
              mul_le_mul_of_nonneg_left (hFbad S) ((DP.sampleDist D n).prob_nonneg S)
        _ = ∑ S ∈ Finset.univ \ G, (DP.sampleDist D n).prob S := by simp
        _ ≤ δ := hGmass
    rw [← hlin, hsplit]
    linarith [hG1, hG1', hG2]
  · exact DP.dp_expected_generalization_le D A ℓ' hn hε hA hℓ'unit

end QML
