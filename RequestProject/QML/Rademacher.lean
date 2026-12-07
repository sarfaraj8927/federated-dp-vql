import RequestProject.QML.Covering

/-!
# Rademacher complexity and Massart's finite class lemma

The uniform-convergence bound of `RequestProject.QML.UniformConvergence` controls the capacity of
the variational family by a union bound over a grid net.  The modern replacement for that union
bound is the **empirical Rademacher complexity**.  This file develops it from scratch for a finite
function class and proves **Massart's finite class lemma**,

`Rad_n(F) ≤ M √(2 log |F| / n)`,

for classes bounded by `M`.  Specialized to the grid net of `Covering.lean` this recovers the
`√(T log (2m+1) / n)` capacity term of the main bound, now as a Rademacher complexity rather than
as a union bound, which is the first step of the chaining programme.

* `QML.radSign` : the `±1` sign vector attached to a Boolean string;
* `QML.radSup`, `QML.empRad` : the Rademacher supremum and the empirical Rademacher complexity;
* `QML.sum_exp_radSign` : the exact Rademacher moment generating function `∏ 2 cosh (a i)`;
* `QML.sum_exp_radSign_le` : its sub-Gaussian bound `2^n exp (∑ a i ² / 2)`;
* `QML.empRad_le_of_pos` : the variational bound `log |F| / (l n) + l M² / 2` for every `l > 0`;
* `QML.massart_finite_class` : Massart's lemma, `Rad_n(F) ≤ M √(2 log |F| / n)`;
* `QML.empRad_gridNet_le` : the grid-net instance, `Rad_n ≤ M √(2 T log (2m+1) / n)`.
-/

namespace QML

open Finset

variable {Z : Type*} {ι : Type*}

/-- The `±1` sign vector attached to a Boolean string. -/
def radSign {n : ℕ} (s : Fin n → Bool) (i : Fin n) : ℝ := if s i then 1 else -1

lemma radSign_sq {n : ℕ} (s : Fin n → Bool) (i : Fin n) : radSign s i ^ 2 = 1 := by
  unfold radSign
  by_cases h : s i <;> simp [h]

/-- The (unnormalized) Rademacher supremum of a finite class `F` on a sample `S`, at the sign
pattern `s`. -/
noncomputable def radSup {n : ℕ} (F : Finset ι) (hF : F.Nonempty) (f : ι → Z → ℝ)
    (S : Fin n → Z) (s : Fin n → Bool) : ℝ :=
  F.sup' hF fun j => ∑ i, radSign s i * f j (S i)

/-- The **empirical Rademacher complexity** of a finite class `F` on a sample `S`: the average over
uniform `±1` signs of the best correlation of a member of the class with the signs. -/
noncomputable def empRad {n : ℕ} (F : Finset ι) (hF : F.Nonempty) (f : ι → Z → ℝ)
    (S : Fin n → Z) : ℝ :=
  (n : ℝ)⁻¹ * (((2 : ℝ) ^ n)⁻¹ * ∑ s : Fin n → Bool, radSup F hF f S s)

/-! ### The Rademacher moment generating function -/

/-- The exact moment generating function of a Rademacher sum: summing over all `2^n` sign patterns
turns it into a product of `2 cosh`. -/
lemma sum_exp_radSign {n : ℕ} (a : Fin n → ℝ) :
    ∑ s : Fin n → Bool, Real.exp (∑ i, radSign s i * a i)
      = ∏ i, (Real.exp (a i) + Real.exp (-a i)) := by
  classical
  have hkey := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
    (fun (i : Fin n) (b : Bool) => Real.exp ((if b then (1 : ℝ) else -1) * a i))
  rw [Fintype.piFinset_univ] at hkey
  have hlhs : ∑ s : Fin n → Bool, Real.exp (∑ i, radSign s i * a i)
      = ∑ s : Fin n → Bool, ∏ i, Real.exp ((if s i then (1 : ℝ) else -1) * a i) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Real.exp_sum]
    rfl
  rw [hlhs, ← hkey]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp

/-- The sub-Gaussian bound on the Rademacher moment generating function. -/
lemma sum_exp_radSign_le {n : ℕ} (a : Fin n → ℝ) :
    ∑ s : Fin n → Bool, Real.exp (∑ i, radSign s i * a i)
      ≤ (2 : ℝ) ^ n * Real.exp (∑ i, a i ^ 2 / 2) := by
  rw [sum_exp_radSign]
  have hstep : ∀ i : Fin n, Real.exp (a i) + Real.exp (-a i) ≤ 2 * Real.exp (a i ^ 2 / 2) := by
    intro i
    have hcosh : Real.cosh (a i) ≤ Real.exp (a i ^ 2 / 2) := Real.cosh_le_exp_half_sq (a i)
    rw [Real.cosh_eq] at hcosh
    linarith
  calc ∏ i, (Real.exp (a i) + Real.exp (-a i))
      ≤ ∏ i, 2 * Real.exp (a i ^ 2 / 2) :=
        Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => hstep i)
    _ = (2 : ℝ) ^ n * Real.exp (∑ i, a i ^ 2 / 2) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum]

/-! ### Massart's finite class lemma -/

/-- The variational form of Massart's lemma: for every `l > 0` the empirical Rademacher complexity
of a class bounded by `M` is at most `log |F| / (l n) + l M² / 2`. -/
theorem empRad_le_of_pos {n : ℕ} (hn : 0 < n) (F : Finset ι) (hF : F.Nonempty) (f : ι → Z → ℝ)
    (S : Fin n → Z) {M : ℝ} (hf : ∀ j ∈ F, ∀ i, |f j (S i)| ≤ M) {l : ℝ} (hl : 0 < l) :
    empRad F hF f S ≤ Real.log F.card / (l * n) + l * M ^ 2 / 2 := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hM : 0 ≤ M := by
    obtain ⟨j, hj⟩ := hF
    exact le_trans (abs_nonneg _) (hf j hj ⟨0, hn⟩)
  set w : ℝ := ((2 : ℝ) ^ n)⁻¹ with hw
  have hwpos : 0 < w := by positivity
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have hwsum : ∑ _s : Fin n → Bool, w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, hw]
    push_cast
    field_simp
  set A : ℝ := w * ∑ s : Fin n → Bool, radSup F hF f S s with hA
  -- the exponential moment of the supremum
  have hexp_le : ∑ s : Fin n → Bool, Real.exp (l * radSup F hF f S s)
      ≤ (F.card : ℝ) * ((2 : ℝ) ^ n * Real.exp ((n : ℝ) * (l * M) ^ 2 / 2)) := by
    have hpt : ∀ s : Fin n → Bool, Real.exp (l * radSup F hF f S s)
        ≤ ∑ j ∈ F, Real.exp (∑ i, radSign s i * (l * f j (S i))) := by
      intro s
      obtain ⟨j₀, hj₀, hj₀eq⟩ := Finset.exists_mem_eq_sup' hF
        (fun j => ∑ i, radSign s i * f j (S i))
      have hval : l * radSup F hF f S s = ∑ i, radSign s i * (l * f j₀ (S i)) := by
        rw [radSup, hj₀eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hval]
      exact Finset.single_le_sum (f := fun j => Real.exp (∑ i, radSign s i * (l * f j (S i))))
        (fun j _ => (Real.exp_pos _).le) hj₀
    calc ∑ s : Fin n → Bool, Real.exp (l * radSup F hF f S s)
        ≤ ∑ s : Fin n → Bool, ∑ j ∈ F, Real.exp (∑ i, radSign s i * (l * f j (S i))) :=
          Finset.sum_le_sum fun s _ => hpt s
      _ = ∑ j ∈ F, ∑ s : Fin n → Bool, Real.exp (∑ i, radSign s i * (l * f j (S i))) :=
          Finset.sum_comm
      _ ≤ ∑ _j ∈ F, (2 : ℝ) ^ n * Real.exp ((n : ℝ) * (l * M) ^ 2 / 2) := by
          refine Finset.sum_le_sum fun j hj => ?_
          refine le_trans (sum_exp_radSign_le fun i => l * f j (S i)) ?_
          have hle : ∑ i, (l * f j (S i)) ^ 2 / 2 ≤ (n : ℝ) * (l * M) ^ 2 / 2 := by
            have hterm : ∀ i : Fin n, (l * f j (S i)) ^ 2 / 2 ≤ (l * M) ^ 2 / 2 := by
              intro i
              have h1 : |f j (S i)| ≤ M := hf j hj i
              have h2 : f j (S i) ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg (f j (S i)), sq_abs (f j (S i))]
              nlinarith [sq_nonneg l, hl.le]
            calc ∑ i, (l * f j (S i)) ^ 2 / 2 ≤ ∑ _i : Fin n, (l * M) ^ 2 / 2 :=
                  Finset.sum_le_sum fun i _ => hterm i
              _ = (n : ℝ) * (l * M) ^ 2 / 2 := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  ring
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle) (by positivity)
      _ = (F.card : ℝ) * ((2 : ℝ) ^ n * Real.exp ((n : ℝ) * (l * M) ^ 2 / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- Jensen's inequality for `exp`
  have hjensen : Real.exp (l * A) ≤ ∑ s : Fin n → Bool, w * Real.exp (l * radSup F hF f S s) := by
    have h := convexOn_exp.map_sum_le (t := (Finset.univ : Finset (Fin n → Bool)))
      (w := fun _ => w) (p := fun s => l * radSup F hF f S s)
      (fun _ _ => hwpos.le) hwsum (fun _ _ => Set.mem_univ _)
    simpa [hA, smul_eq_mul, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using h
  have hbound : Real.exp (l * A) ≤ (F.card : ℝ) * Real.exp ((n : ℝ) * (l * M) ^ 2 / 2) := by
    refine le_trans hjensen ?_
    rw [← Finset.mul_sum]
    calc w * ∑ s : Fin n → Bool, Real.exp (l * radSup F hF f S s)
        ≤ w * ((F.card : ℝ) * ((2 : ℝ) ^ n * Real.exp ((n : ℝ) * (l * M) ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left hexp_le hwpos.le
      _ = (F.card : ℝ) * Real.exp ((n : ℝ) * (l * M) ^ 2 / 2) := by
          rw [hw]; field_simp
  -- take logarithms
  have hcardpos : (0 : ℝ) < F.card := by
    exact_mod_cast Finset.card_pos.2 hF
  have hlog : l * A ≤ Real.log F.card + (n : ℝ) * (l * M) ^ 2 / 2 := by
    have h1 : Real.log (Real.exp (l * A))
        ≤ Real.log ((F.card : ℝ) * Real.exp ((n : ℝ) * (l * M) ^ 2 / 2)) :=
      Real.log_le_log (Real.exp_pos _) hbound
    rwa [Real.log_exp, Real.log_mul (ne_of_gt hcardpos) (ne_of_gt (Real.exp_pos _)),
      Real.log_exp] at h1
  have hArad : empRad F hF f S = (n : ℝ)⁻¹ * A := rfl
  have hA_le : A ≤ (Real.log F.card + (n : ℝ) * (l * M) ^ 2 / 2) / l := by
    rw [le_div_iff₀ hl]
    linarith [hlog]
  rw [hArad]
  calc (n : ℝ)⁻¹ * A
      ≤ (n : ℝ)⁻¹ * ((Real.log F.card + (n : ℝ) * (l * M) ^ 2 / 2) / l) :=
        mul_le_mul_of_nonneg_left hA_le (by positivity)
    _ = Real.log F.card / (l * n) + l * M ^ 2 / 2 := by
        field_simp

/-- **Massart's finite class lemma.**  The empirical Rademacher complexity of a class of `|F|`
functions bounded by `M` is at most `M √(2 log |F| / n)`. -/
theorem massart_finite_class {n : ℕ} (hn : 0 < n) (F : Finset ι) (hF : F.Nonempty) (f : ι → Z → ℝ)
    (S : Fin n → Z) {M : ℝ} (hM : 0 < M) (hf : ∀ j ∈ F, ∀ i, |f j (S i)| ≤ M)
    (hcard : 2 ≤ F.card) :
    empRad F hF f S ≤ M * Real.sqrt (2 * Real.log F.card / n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < Real.log F.card := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ F.card := by exact_mod_cast hcard
    linarith
  set L : ℝ := Real.log F.card with hLdef
  set u : ℝ := Real.sqrt (2 * L / n) with hu
  have hupos : 0 < u := Real.sqrt_pos.2 (by positivity)
  have husq : u ^ 2 = 2 * L / n := Real.sq_sqrt (by positivity)
  have hl : 0 < u / M := by positivity
  have hun : u ^ 2 * (n : ℝ) = 2 * L := by
    rw [husq]
    field_simp
  have hkey := empRad_le_of_pos hn F hF f S hf hl
  have hsimp : L / (u / M * n) + u / M * M ^ 2 / 2 = M * u := by
    field_simp
    linarith [hun]
  rwa [hsimp] at hkey

/-- **The grid-net instance.**  The empirical Rademacher complexity of the loss class indexed by
the grid net of `Covering.lean` is at most `M √(2 T log (2m+1) / n)`: the metric-entropy term
`T log (2m+1)` of the union-bound analysis reappears verbatim as a Rademacher complexity. -/
theorem empRad_gridNet_le {n T m : ℕ} (hn : 0 < n) {B : ℝ}
    (hF : (gridNet T B m).Nonempty) (ℓ : (Fin T → ℝ) → Z → ℝ) (S : Fin n → Z) {M : ℝ}
    (hM : 0 < M) (hf : ∀ θ ∈ gridNet T B m, ∀ i, |ℓ θ (S i)| ≤ M)
    (hcard : 2 ≤ (gridNet T B m).card) :
    empRad (gridNet T B m) hF ℓ S ≤ M * Real.sqrt (2 * (T * Real.log (2 * m + 1)) / n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hbase := massart_finite_class hn (gridNet T B m) hF ℓ S hM hf hcard
  refine le_trans hbase ?_
  have hcardle : ((gridNet T B m).card : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) ^ T := by
    have hle := gridNet_card_le T B m
    calc ((gridNet T B m).card : ℝ) ≤ (((2 * m + 1) ^ T : ℕ) : ℝ) := by exact_mod_cast hle
      _ = ((2 * m + 1 : ℕ) : ℝ) ^ T := by push_cast; ring
  have hcpos : (0 : ℝ) < (gridNet T B m).card := by
    exact_mod_cast Finset.card_pos.2 hF
  have hpow : Real.log (((2 * m + 1 : ℕ) : ℝ) ^ T) = T * Real.log (2 * (m : ℝ) + 1) := by
    rw [Real.log_pow]
    push_cast
    ring
  have hlogle : Real.log (gridNet T B m).card ≤ T * Real.log (2 * m + 1) :=
    le_trans (Real.log_le_log hcpos hcardle) (le_of_eq hpow)
  have hdiv : 2 * Real.log (gridNet T B m).card / n ≤ 2 * ((T : ℝ) * Real.log (2 * m + 1)) / n := by
    gcongr
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) hM.le

end QML
