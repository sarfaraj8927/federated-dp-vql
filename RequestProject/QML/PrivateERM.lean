import RequestProject.QML.ExpMech
import RequestProject.QML.UniformConvergence

/-!
# Private empirical risk minimization for a variational quantum model, end to end

This file closes the loop that the generalization bound of `RequestProject.QML.Federated` leaves
open.  There, `R_D(θ̂) - R̂_S(θ̂)` is bounded for an *arbitrary* protocol output `θ̂`; here we fix a
concrete `ε`-differentially private training algorithm and bound the quantity that actually
matters,

`R_D(θ̂) - min_{θ ∈ [-B,B]^T} R_D(θ)`.

The algorithm is the exponential mechanism run over the `(2m+1)^T`-point parameter grid
`gridParam` with utility `-R̂_S(·)`; because the loss is `[0,1]`-valued, the per-record
sensitivity of the empirical risk is exactly `1/n`, so inverse temperature `η = ε n / 2` gives
exactly `ε`-differential privacy.  No convexity of the training landscape is used anywhere:
the exponential mechanism optimizes globally over the grid, which is what makes an honest
end-to-end statement possible for a non-convex variational landscape.

Main result: `federated_private_excess_risk`.  With probability at least `1 - δ` over the pooled
sample, for every `θ*` in the cube,

`𝔼[R_D(θ̂)] ≤ R_D(θ*) + 2 √(log(2(2m+1)^T/δ)/(2n)) + 5 L T B / m + 2 log((2m+1)^T/β)/(ε n) + β`.

With `m = n` and `β = 1/n` this is

`R_D(θ*) + Õ(√(T log n / n)) + Õ(T log n / (ε n))`,

i.e. the statistical price `√(T/n)` plus the privacy price `T/(ε n)`; privacy is free whenever
`ε ≳ √(T/n)`.
-/

namespace QML

open MeasureTheory Finset DP FinDist

variable {Z : Type*} {T : ℕ}

/-! ### The parameter grid, indexed by a finite type -/

/-- The grid point of the cube `[-B,B]^T` indexed by `j : Fin T → Fin (2m+1)`. -/
noncomputable def gridParam (T : ℕ) (B : ℝ) (m : ℕ) (j : Fin T → Fin (2 * m + 1)) : Fin T → ℝ :=
  fun k => ((j k : ℝ) - m) * B / m

lemma gridParam_mem_cube {B : ℝ} (hB : 0 ≤ B) {m : ℕ} (hm : 0 < m)
    (j : Fin T → Fin (2 * m + 1)) : gridParam T B m j ∈ paramCube T B := by
  intro k
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlt := (j k).isLt
  have hjk : ((j k : ℕ) : ℝ) ≤ 2 * m := by
    have : (j k : ℕ) ≤ 2 * m := by omega
    exact_mod_cast this
  have hjk0 : (0 : ℝ) ≤ ((j k : ℕ) : ℝ) := Nat.cast_nonneg _
  have habs : |((j k : ℕ) : ℝ) - m| ≤ m := by
    rw [abs_le]; constructor <;> linarith
  simp only [gridParam]
  rw [abs_div, abs_mul, abs_of_nonneg hB, abs_of_pos hm', div_le_iff₀ hm']
  nlinarith [abs_nonneg (((j k : ℕ) : ℝ) - m)]

/-- Every point of the cube is within `ℓ¹`-distance `T B / m` of a grid point. -/
lemma exists_gridParam_close {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 0 < m)
    {θ : Fin T → ℝ} (hθ : θ ∈ paramCube T B) :
    ∃ j : Fin T → Fin (2 * m + 1), paramDist θ (gridParam T B m j) ≤ (T : ℝ) * B / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ∀ k : Fin T, ∃ jk : Fin (2 * m + 1),
      |θ k - (((jk : ℕ) : ℝ) - m) * B / m| ≤ B / m := by
    intro k
    have hk : |θ k| ≤ B := hθ k
    set z : ℤ := ⌊θ k * m / B⌋ with hz
    have h1 : -(m : ℝ) ≤ θ k * m / B := by
      rw [le_div_iff₀ hB]
      have : -B ≤ θ k := neg_le_of_abs_le hk
      nlinarith
    have h2 : θ k * m / B ≤ (m : ℝ) := by
      rw [div_le_iff₀ hB]
      have : θ k ≤ B := le_of_abs_le hk
      nlinarith
    have hz1 : -(m : ℤ) ≤ z := Int.le_floor.2 (by push_cast; linarith)
    have hz2 : z ≤ (m : ℤ) := by
      have := Int.floor_le_floor h2
      simpa using this
    refine ⟨⟨(z + m).toNat, by omega⟩, ?_⟩
    have hcast : (((z + m).toNat : ℕ) : ℝ) - m = (z : ℝ) := by
      have h : ((z + m).toNat : ℤ) = z + m := Int.toNat_of_nonneg (by omega)
      have : (((z + m).toNat : ℕ) : ℝ) = ((z : ℝ) + m) := by exact_mod_cast congrArg (fun i : ℤ => (i : ℝ)) h
      rw [this]; ring
    rw [show ((((⟨(z + m).toNat, by omega⟩ : Fin (2 * m + 1)) : ℕ) : ℝ)) = (((z + m).toNat : ℕ) : ℝ)
      from rfl, hcast]
    have hfl := Int.floor_le (θ k * m / B)
    have hfl' := Int.lt_floor_add_one (θ k * m / B)
    have hx : θ k - (z : ℝ) * B / m = (B / m) * (θ k * m / B - (z : ℝ)) := by
      field_simp
    rw [hx, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ B / m)]
    have hle1 : |θ k * m / B - (z : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor <;> [linarith [hfl']; linarith [hfl]]
    nlinarith [div_nonneg hB.le hm'.le]
  choose j hj using key
  refine ⟨j, ?_⟩
  calc paramDist θ (gridParam T B m j) = ∑ k, |θ k - gridParam T B m j k| := rfl
    _ ≤ ∑ _k : Fin T, B / m := Finset.sum_le_sum fun k _ => hj k
    _ = (T : ℝ) * B / m := by simp [mul_div_assoc]

lemma card_gridIndex (T m : ℕ) : Fintype.card (Fin T → Fin (2 * m + 1)) = (2 * m + 1) ^ T := by
  simp

/-! ### Sensitivity of the empirical risk -/

/-- **Per-record sensitivity of the empirical risk.**  Changing a single record of the sample
changes the empirical risk of a `[0,1]`-valued loss by at most `1/n`. -/
lemma empRisk_sensitivity {n : ℕ} {g : Z → ℝ} (hg : UnitLoss g) {S S' : Fin n → Z}
    (h : DP.Neighbouring S S') : |empRisk S g - empRisk S' g| ≤ 1 / n := by
  obtain ⟨i₀, hi₀⟩ := h
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [empRisk]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : ∑ i, (g (S i) - g (S' i)) = g (S i₀) - g (S' i₀) := by
    refine Finset.sum_eq_single i₀ (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ i₀) h)
    rw [hi₀ i hi, sub_self]
  have heq : empRisk S g - empRisk S' g = (n : ℝ)⁻¹ * (g (S i₀) - g (S' i₀)) := by
    rw [empRisk, empRisk, ← mul_sub, ← Finset.sum_sub_distrib, hsum]
  rw [heq, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)]
  have hb : |g (S i₀) - g (S' i₀)| ≤ 1 := by
    rw [abs_le]
    constructor <;> [linarith [(hg (S i₀)).1, (hg (S' i₀)).2];
      linarith [(hg (S i₀)).2, (hg (S' i₀)).1]]
  calc (n : ℝ)⁻¹ * |g (S i₀) - g (S' i₀)| ≤ (n : ℝ)⁻¹ * 1 := by
        exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 1 / n := by rw [mul_one, one_div]

/-! ### The private training algorithm -/

/-- **Differentially private empirical risk minimization over the parameter grid.**  The
exponential mechanism with utility `-R̂_S(θ)` and inverse temperature `η = ε n / 2`, run over the
`(2m+1)^T` grid points of the cube `[-B,B]^T`. -/
noncomputable def privateERM (ℓ : (Fin T → ℝ) → Z → ℝ) (B : ℝ) (m n : ℕ) (ε : ℝ) :
    (Fin n → Z) → FinDist (Fin T → Fin (2 * m + 1)) :=
  expMech (fun S j => -empRisk S (ℓ (gridParam T B m j))) (ε * n / 2)

/-- **The training algorithm is `ε`-differentially private.**  This uses only the exact `1/n`
sensitivity of the empirical risk, and holds for an arbitrary (non-convex) loss landscape. -/
theorem isDP_privateERM (ℓ : (Fin T → ℝ) → Z → ℝ) (hℓ : ∀ θ, UnitLoss (ℓ θ)) (B : ℝ) (m : ℕ)
    {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) :
    IsDP (privateERM ℓ B m n ε) ε := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsens : ∀ S S' : Fin n → Z, Neighbouring S S' →
      ∀ j : Fin T → Fin (2 * m + 1),
        |(-empRisk S (ℓ (gridParam T B m j))) - (-empRisk S' (ℓ (gridParam T B m j)))| ≤ 1 / n := by
    intro S S' h j
    rw [show (-empRisk S (ℓ (gridParam T B m j))) - (-empRisk S' (ℓ (gridParam T B m j)))
        = -(empRisk S (ℓ (gridParam T B m j)) - empRisk S' (ℓ (gridParam T B m j))) by ring,
      abs_neg]
    exact empRisk_sensitivity (hℓ _) h
  have h := isDP_expMech (Ω := Fin T → Fin (2 * m + 1))
    (fun S j => -empRisk S (ℓ (gridParam T B m j))) (η := ε * n / 2) (Δ := 1 / n)
    (by positivity) hsens
  rwa [show 2 * (ε * n / 2) * (1 / n) = ε by field_simp] at h

/-- **Excess empirical risk of the private algorithm.**  For every sample, the expected empirical
risk of the released parameter exceeds that of the best grid point by at most
`2 log((2m+1)^T / β) / (ε n) + β`. -/
theorem privateERM_excess_empRisk (ℓ : (Fin T → ℝ) → Z → ℝ) (hℓ : ∀ θ, UnitLoss (ℓ θ))
    (B : ℝ) (m : ℕ) {n : ℕ} (hn : 0 < n) {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (S : Fin n → Z) (j₀ : Fin T → Fin (2 * m + 1)) :
    (privateERM ℓ B m n ε S).expect (fun j => empRisk S (ℓ (gridParam T B m j)))
      ≤ empRisk S (ℓ (gridParam T B m j₀))
        + 2 * Real.log (((2 * m + 1) ^ T : ℕ) / β) / (ε * n) + β := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set N : ℝ := (((2 * m + 1) ^ T : ℕ) : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by
    rw [hN]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hlog : 0 ≤ Real.log (N / β) := Real.log_nonneg (by rw [le_div_iff₀ hβ]; linarith)
  set s : ℝ := 2 * Real.log (N / β) / (ε * n) with hs
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hcard : (Fintype.card (Fin T → Fin (2 * m + 1)) : ℝ) = N := by
    rw [card_gridIndex, hN]
  have hη : (0 : ℝ) ≤ ε * n / 2 := by positivity
  have hexp : (Fintype.card (Fin T → Fin (2 * m + 1)) : ℝ) * Real.exp (-((ε * n / 2) * s)) = β := by
    rw [hcard]
    have : (ε * n / 2) * s = Real.log (N / β) := by
      rw [hs]; field_simp
    rw [this, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    field_simp
  have h := expMech_expect_le (Ω := Fin T → Fin (2 * m + 1))
    (fun S j => -empRisk S (ℓ (gridParam T B m j))) hη S
    (fun j => empRisk S (ℓ (gridParam T B m j)))
    (fun j => empRisk_nonneg S (hℓ _)) (fun j => empRisk_le_one S (hℓ _))
    (fun j => rfl) j₀ hs0
  rw [hexp] at h
  exact h

/-! ### The end-to-end excess population risk bound -/

section

variable [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D]

/-- Adding a constant to the integrand adds it to the expectation. -/
lemma FinDist.expect_add_const {α : Type*} [Fintype α] (q : FinDist α) (f : α → ℝ) (c : ℝ) :
    q.expect (fun a => f a + c) = q.expect f + c := by
  simp only [FinDist.expect, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, q.prob_sum, one_mul]

/-- **End-to-end excess population risk for federated differentially private variational quantum
learning.**

`privateERM` is an `ε`-differentially private algorithm (`isDP_privateERM`); by parallel
composition (`QML.DP.isDP_pi_of_local`) the same guarantee holds when the `n` records are split
among parties that each privatize their own block, and by post-processing the guarantee survives
arbitrary server-side aggregation.

With probability at least `1 - δ` over the draw of the pooled sample, the expected population risk
of the released model exceeds the population risk of *every* parameter `θ*` of the cube — in
particular of the population minimizer — by at most

`2 √(log(2(2m+1)^T/δ)/(2n)) + 5 L T B / m + 2 log((2m+1)^T/β)/(ε n) + β`.

The first term is the statistical price `Õ(√(T/n))`, the third the price of privacy
`Õ(T/(ε n))`, and the discretisation terms vanish as `m → ∞`. -/
theorem federated_private_excess_risk {ℓ : (Fin T → ℝ) → Z → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ParamLipschitz ℓ L) (hℓm : ∀ θ, Measurable (ℓ θ)) (hℓ : ∀ θ, UnitLoss (ℓ θ))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {B δ ε β : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 < ε) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ E : Set (Fin n → Z), MeasurableSet E ∧ 1 - δ ≤ (sampleMeasure D n).real E ∧
      ∀ S ∈ E, ∀ θstar ∈ paramCube T B,
        (privateERM ℓ B m n ε S).expect (fun j => popRisk D (ℓ (gridParam T B m j)))
          ≤ popRisk D (ℓ θstar)
            + 2 * Real.sqrt (Real.log (2 * ((2 * m + 1) ^ T : ℕ) / δ) / (2 * n))
            + 5 * L * ((T : ℝ) * B / m)
            + 2 * Real.log (((2 * m + 1) ^ T : ℕ) / β) / (ε * n)
            + β := by
  obtain ⟨E, hEmeas, hEprob, hEbound⟩ :=
    exists_good_event_uniform_bound D hL0 hLip hℓm hℓ hn hm hB hδ hδ1
  refine ⟨E, hEmeas, hEprob, fun S hS θstar hθstar => ?_⟩
  set gap : ℝ := Real.sqrt (Real.log (2 * ((2 * m + 1) ^ T : ℕ) / δ) / (2 * n))
    + 2 * L * ((T : ℝ) * B / m) with hgap
  set q := privateERM ℓ B m n ε S with hq
  -- every grid point lies in the cube, so the uniform bound applies to it
  have hgrid : ∀ j : Fin T → Fin (2 * m + 1),
      popRisk D (ℓ (gridParam T B m j)) ≤ empRisk S (ℓ (gridParam T B m j)) + gap := by
    intro j
    have h := hEbound S hS (gridParam T B m j) (gridParam_mem_cube hB.le hm j)
    have h2 := (abs_le.1 h).1
    linarith
  -- step 1: pass from population to empirical risk under the mechanism
  have hstep1 : q.expect (fun j => popRisk D (ℓ (gridParam T B m j)))
      ≤ q.expect (fun j => empRisk S (ℓ (gridParam T B m j))) + gap := by
    calc q.expect (fun j => popRisk D (ℓ (gridParam T B m j)))
        ≤ q.expect (fun j => empRisk S (ℓ (gridParam T B m j)) + gap) := q.expect_mono hgrid
      _ = q.expect (fun j => empRisk S (ℓ (gridParam T B m j))) + gap :=
          FinDist.expect_add_const q _ gap
  -- step 2: the exponential mechanism nearly minimizes the empirical risk over the grid
  obtain ⟨j₀, hj₀⟩ := exists_gridParam_close (T := T) hB hm hθstar
  have hstep2 := privateERM_excess_empRisk ℓ hℓ B m hn hε hβ hβ1 S j₀
  -- step 3: the best grid point is nearly as good as `θstar`
  have hstep3 : empRisk S (ℓ (gridParam T B m j₀)) ≤ empRisk S (ℓ θstar) + L * ((T : ℝ) * B / m) := by
    have h := abs_empRisk_sub_empRisk_le hL0 hLip S (gridParam T B m j₀) θstar
    have hd : paramDist (gridParam T B m j₀) θstar ≤ (T : ℝ) * B / m := by
      rw [paramDist_comm]; exact hj₀
    have := (abs_le.1 h).2
    nlinarith [mul_le_mul_of_nonneg_left hd hL0]
  -- step 4: back to the population risk of `θstar`
  have hstep4 : empRisk S (ℓ θstar) ≤ popRisk D (ℓ θstar) + gap := by
    have h := hEbound S hS θstar hθstar
    have := (abs_le.1 h).2
    linarith
  have hgapdef : gap = Real.sqrt (Real.log (2 * ((2 * m + 1) ^ T : ℕ) / δ) / (2 * n))
    + 2 * L * ((T : ℝ) * B / m) := hgap
  linarith [hstep1, hstep2, hstep3, hstep4]

end

end QML
