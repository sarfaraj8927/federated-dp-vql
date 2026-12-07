/-
# Least-squares slopes: what a measured exponent certifies

The experiments do not only ask whether a measured curve stays inside a proved band; they ask
whether its *slope on a log-log plot* matches the predicted exponent — whether the measured
excess risk really grows like `1/(ε n)` and like `√(T/n)`, and not merely like something between
the two bounds.  The estimator used for that is the ordinary least-squares slope of `log y`
against `log x`.

This file proves the two facts that make such a reading legitimate.

* `QML.lsSlope_of_affine` — on data lying exactly on a line, the fitted slope *is* the slope: if
  `y i = c + a * x i` for all `i`, then `lsSlope x y = a`.  Applied to `y = C x ^ a` in
  logarithmic coordinates: the fit returns the exponent, with no bias of its own.
* `QML.abs_lsSlope_sub_le` — the perturbation statement, which is the one an experiment needs:
  if every ordinate is within `η` of the ideal line, then

      |lsSlope x y − a| ≤ η * (∑ |x i − x̄|) / (∑ (x i − x̄)²).

  The constant on the right depends only on the *design* — the abscissae at which the
  measurements were taken — so it can be computed before any measurement is made, and it is what
  turns "the fitted exponent came out as 1.06" into "the exponent is 1 to within the resolution
  this grid of budgets can resolve".  `experiments/fitting.py` evaluates exactly this constant
  and reports it next to every fitted exponent.

Both statements are for an arbitrary finite index type and require only that the design is
non-degenerate (`∑ (x i − x̄)² ≠ 0`, i.e. the abscissae are not all equal).
-/

import Mathlib

namespace QML

open Finset

variable {ι : Type*} [Fintype ι]

/-- The mean of a finite family of reals. -/
noncomputable def fmean (x : ι → ℝ) : ℝ := (∑ i, x i) / (Fintype.card ι)

/-- The ordinary least-squares slope of `y` against `x`. -/
noncomputable def lsSlope (x y : ι → ℝ) : ℝ :=
    (∑ i, (x i - fmean x) * (y i - fmean y)) / (∑ i, (x i - fmean x) ^ 2)

lemma sum_sub_fmean (x : ι → ℝ) [Nonempty ι] : ∑ i, (x i - fmean x) = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := ι))
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, fmean]
  field_simp
  ring

/-- The centred cross-product with a *constant* second factor vanishes. -/
lemma sum_centred_mul_const (x : ι → ℝ) [Nonempty ι] (c : ℝ) :
    ∑ i, (x i - fmean x) * c = 0 := by
  rw [← Finset.sum_mul, sum_sub_fmean x, zero_mul]

lemma fmean_affine (x : ι → ℝ) [Nonempty ι] (a c : ℝ) :
    fmean (fun i => c + a * x i) = c + a * fmean x := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := ι))
  simp only [fmean, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- **The fit is unbiased on exact data.**  If the ordinates lie on the line of slope `a`, the
least-squares slope equals `a`. -/
theorem lsSlope_of_affine [Nonempty ι] {x : ι → ℝ} {a c : ℝ}
    (hx : ∑ i, (x i - fmean x) ^ 2 ≠ 0) :
    lsSlope x (fun i => c + a * x i) = a := by
  have hmean : fmean (fun i => c + a * x i) = c + a * fmean x := fmean_affine x a c
  have hnum : ∑ i, (x i - fmean x) * ((c + a * x i) - fmean (fun i => c + a * x i))
      = a * ∑ i, (x i - fmean x) ^ 2 := by
    rw [hmean, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [lsSlope, hnum, mul_div_assoc, div_self hx, mul_one]

/-- **The fit is stable under measurement error.**  If every ordinate is within `η` of the ideal
line `c + a x`, the fitted slope is within `η · (∑ |x i − x̄|) / (∑ (x i − x̄)²)` of `a`.

The multiplier depends only on the abscissae, so it is a property of the experimental design and
can be computed in advance. -/
theorem abs_lsSlope_sub_le [Nonempty ι] {x y : ι → ℝ} {a c η : ℝ}
    (hx : (0 : ℝ) < ∑ i, (x i - fmean x) ^ 2)
    (hbound : ∀ i, |y i - (c + a * x i)| ≤ η) :
    |lsSlope x y - a| ≤ η * (∑ i, |x i - fmean x|) / (∑ i, (x i - fmean x) ^ 2) := by
  set S : ℝ := ∑ i, (x i - fmean x) ^ 2 with hS
  set r : ι → ℝ := fun i => y i - (c + a * x i) with hr
  -- decompose `y` into the ideal line plus the residual
  have hy : ∀ i, y i = (c + a * x i) + r i := by intro i; simp [hr]
  have hmeany : fmean y = (c + a * fmean x) + fmean r := by
    have : y = fun i => (c + a * x i) + r i := funext hy
    rw [this]
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero (α := ι))
    simp only [fmean, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  -- hence the numerator splits into `a * S` plus a residual cross-term
  have hnum : ∑ i, (x i - fmean x) * (y i - fmean y)
      = a * S + ∑ i, (x i - fmean x) * (r i - fmean r) := by
    rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hy i, hmeany]
    ring
  have hSne : S ≠ 0 := ne_of_gt hx
  have hslope : lsSlope x y - a = (∑ i, (x i - fmean x) * (r i - fmean r)) / S := by
    rw [lsSlope, ← hS, hnum, add_div, mul_div_assoc, div_self hSne, mul_one]
    ring
  -- the cross-term is bounded coordinatewise, after removing the mean of the residuals
  have hcross : ∑ i, (x i - fmean x) * (r i - fmean r) = ∑ i, (x i - fmean x) * r i := by
    have : ∑ i, (x i - fmean x) * (r i - fmean r)
        = (∑ i, (x i - fmean x) * r i) - ∑ i, (x i - fmean x) * fmean r := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [this, sum_centred_mul_const x (fmean r), sub_zero]
  have hη : 0 ≤ η := le_trans (abs_nonneg _) (hbound (Classical.arbitrary ι))
  have habs : |∑ i, (x i - fmean x) * r i| ≤ η * ∑ i, |x i - fmean x| := by
    calc |∑ i, (x i - fmean x) * r i| ≤ ∑ i, |(x i - fmean x) * r i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |x i - fmean x| * η := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hbound i) (abs_nonneg _)
      _ = η * ∑ i, |x i - fmean x| := by rw [← Finset.sum_mul]; ring
  rw [hslope, hcross, abs_div, abs_of_pos hx, div_le_div_iff_of_pos_right hx]
  exact habs

end QML
