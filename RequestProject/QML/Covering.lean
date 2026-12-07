import RequestProject.QML.Risk

/-!
# Parameter nets for variational (quantum) models

A variational quantum circuit with `T` trainable gates is parametrised by `θ : Fin T → ℝ`.
We equip the parameter space with the `ℓ¹` distance `paramDist`, because the natural Lipschitz
estimate for a circuit built from `T` rotation gates is with respect to that distance.

The main content is an explicit `γ`-net of the parameter cube `[-B,B]^T` of cardinality
`(2m+1)^T` with `γ = T * B / m`, which yields the metric-entropy estimate

`log |net| = T * log (2m+1)`,

i.e. the capacity of the model class grows with the *number of trainable gates*, not with the
dimension of the underlying Hilbert space.
-/

namespace QML

open MeasureTheory

variable {Z : Type*} {T : ℕ}

/-- The `ℓ¹` distance on the parameter space of a `T`-gate variational circuit. -/
def paramDist (θ θ' : Fin T → ℝ) : ℝ := ∑ k, |θ k - θ' k|

lemma paramDist_nonneg (θ θ' : Fin T → ℝ) : 0 ≤ paramDist θ θ' :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma paramDist_comm (θ θ' : Fin T → ℝ) : paramDist θ θ' = paramDist θ' θ := by
  simp only [paramDist]
  exact Finset.sum_congr rfl fun k _ => abs_sub_comm _ _

/-- A loss family is `L`-Lipschitz in the parameters (w.r.t. the `ℓ¹` distance). -/
def ParamLipschitz (ℓ : (Fin T → ℝ) → Z → ℝ) (L : ℝ) : Prop :=
  ∀ θ θ' z, |ℓ θ z - ℓ θ' z| ≤ L * paramDist θ θ'

/-- The parameter cube `[-B, B]^T`. -/
def paramCube (T : ℕ) (B : ℝ) : Set (Fin T → ℝ) := {θ | ∀ k, |θ k| ≤ B}

/-- `N` is a `γ`-net of `Θ₀`. -/
def IsNet (Θ₀ : Set (Fin T → ℝ)) (N : Finset (Fin T → ℝ)) (γ : ℝ) : Prop :=
  ∀ θ ∈ Θ₀, ∃ p ∈ N, paramDist θ p ≤ γ

/-! ### An explicit grid net of the parameter cube -/

/-- The grid point of the cube `[-B,B]^T` with integer coordinates `j`. -/
noncomputable def gridPoint (B : ℝ) (m : ℕ) (j : Fin T → ℤ) : Fin T → ℝ :=
  fun k => (j k : ℝ) * B / m

/-- The integer index set of the grid: `{-m, …, m}^T`. -/
def gridIndices (T m : ℕ) : Finset (Fin T → ℤ) :=
  Fintype.piFinset fun _ : Fin T => Finset.Icc (-(m : ℤ)) (m : ℤ)

/-- The uniform grid with `2m+1` points per axis inside the cube `[-B,B]^T`. -/
noncomputable def gridNet (T : ℕ) (B : ℝ) (m : ℕ) : Finset (Fin T → ℝ) :=
  (gridIndices T m).image (gridPoint B m)

lemma gridIndices_card (T m : ℕ) : (gridIndices T m).card = (2 * m + 1) ^ T := by
  classical
  have hcard : (Finset.Icc (-(m : ℤ)) (m : ℤ)).card = 2 * m + 1 := by
    rw [Int.card_Icc]; omega
  rw [gridIndices, Fintype.card_piFinset]
  simp only [hcard, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma gridNet_card_le (T : ℕ) (B : ℝ) (m : ℕ) : (gridNet T B m).card ≤ (2 * m + 1) ^ T := by
  calc (gridNet T B m).card ≤ (gridIndices T m).card := Finset.card_image_le
    _ = (2 * m + 1) ^ T := gridIndices_card T m

/-- The grid with `2m+1` points per axis is a `T * B / m`-net of the cube `[-B,B]^T`. -/
theorem gridNet_isNet {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 0 < m) :
    IsNet (paramCube T B) (gridNet T B m) (T * B / m) := by
  classical
  intro θ hθ
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set j : Fin T → ℤ := fun k => ⌊θ k * m / B⌋ with hj
  have hjmem : j ∈ gridIndices T m := by
    rw [gridIndices, Fintype.mem_piFinset]
    intro k
    have hk : |θ k| ≤ B := hθ k
    have h1 : -(m : ℝ) ≤ θ k * m / B := by
      rw [le_div_iff₀ hB]
      have : -B ≤ θ k := neg_le_of_abs_le hk
      nlinarith
    have h2 : θ k * m / B ≤ (m : ℝ) := by
      rw [div_le_iff₀ hB]
      have : θ k ≤ B := le_of_abs_le hk
      nlinarith
    have hfl : -(m : ℤ) ≤ ⌊θ k * m / B⌋ := Int.le_floor.2 (by push_cast; linarith)
    simp only [Finset.mem_Icc, hj]
    exact ⟨hfl, (Int.floor_le_floor h2).trans (by simp)⟩
  refine ⟨gridPoint B m j, Finset.mem_image_of_mem _ hjmem, ?_⟩
  have hcoord : ∀ k, |θ k - gridPoint B m j k| ≤ B / m := by
    intro k
    have hfl := Int.floor_le (θ k * m / B)
    have hfl' := Int.lt_floor_add_one (θ k * m / B)
    have hx : θ k - (j k : ℝ) * B / m = (B / m) * (θ k * m / B - (j k : ℝ)) := by
      field_simp
    rw [gridPoint, hx, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ B / m)]
    have : |θ k * m / B - (j k : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor <;> [linarith [hfl']; linarith [hfl]]
    nlinarith [div_nonneg hB.le hm'.le]
  calc paramDist θ (gridPoint B m j) = ∑ k, |θ k - gridPoint B m j k| := rfl
    _ ≤ ∑ _k : Fin T, B / m := Finset.sum_le_sum fun k _ => hcoord k
    _ = T * B / m := by simp [mul_div_assoc]

/-! ### Transferring risks along the net -/

lemma abs_empRisk_sub_empRisk_le {ℓ : (Fin T → ℝ) → Z → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ParamLipschitz ℓ L) {n : ℕ} (S : Fin n → Z) (θ θ' : Fin T → ℝ) :
    |empRisk S (ℓ θ) - empRisk S (ℓ θ')| ≤ L * paramDist θ θ' := by
  have hbound : (0 : ℝ) ≤ L * paramDist θ θ' := mul_nonneg hL0 (paramDist_nonneg _ _)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simpa [empRisk] using hbound
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hsum : |∑ i, (ℓ θ (S i) - ℓ θ' (S i))| ≤ ∑ _i : Fin n, L * paramDist θ θ' :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => hL θ θ' (S i))
  have heq : |empRisk S (ℓ θ) - empRisk S (ℓ θ')|
      = (n:ℝ)⁻¹ * |∑ i, (ℓ θ (S i) - ℓ θ' (S i))| := by
    rw [empRisk, empRisk, ← mul_sub, abs_mul, Finset.sum_sub_distrib,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)]
  rw [heq]
  calc (n:ℝ)⁻¹ * |∑ i, (ℓ θ (S i) - ℓ θ' (S i))|
      ≤ (n:ℝ)⁻¹ * ((n : ℝ) * (L * paramDist θ θ')) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa using hsum
    _ = L * paramDist θ θ' := by field_simp

lemma abs_popRisk_sub_popRisk_le [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D]
    {ℓ : (Fin T → ℝ) → Z → ℝ} {L : ℝ} (hL : ParamLipschitz ℓ L)
    (hℓm : ∀ θ, Measurable (ℓ θ)) (hℓ : ∀ θ, UnitLoss (ℓ θ)) (θ θ' : Fin T → ℝ) :
    |popRisk D (ℓ θ) - popRisk D (ℓ θ')| ≤ L * paramDist θ θ' := by
  have hint : ∀ ψ, Integrable (ℓ ψ) D := by
    intro ψ
    refine ⟨(hℓm ψ).aestronglyMeasurable, ?_⟩
    refine (hasFiniteIntegral_const (1 : ℝ)).mono ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg ((hℓ ψ).nonneg z)]
    simpa using (hℓ ψ).le_one z
  rw [popRisk, popRisk, ← integral_sub (hint θ) (hint θ')]
  refine le_trans (abs_integral_le_integral_abs) ?_
  calc ∫ z, |ℓ θ z - ℓ θ' z| ∂D ≤ ∫ _z, L * paramDist θ θ' ∂D := by
        refine integral_mono ?_ (integrable_const _) fun z => hL θ θ' z
        exact ((hint θ).sub (hint θ')).abs
    _ = L * paramDist θ θ' := by simp

end QML
