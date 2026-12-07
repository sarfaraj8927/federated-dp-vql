import RequestProject.QML.RenyiDP
import RequestProject.QML.ParamShift

/-!
# The Gaussian mechanism and its Rényi privacy cost

`RequestProject.QML.ParamShift` computes the `ℓ²` sensitivity `4‖O‖√T/n` of the averaged
parameter-shift gradient of a variational circuit.  The mechanism that practitioners actually run
with that sensitivity is the Gaussian mechanism: add `N(0, σ²)` noise to each coordinate.  A
formal analysis of the Gaussian mechanism was listed as an open problem in the first version of
this development; this file supplies it, in the Rényi form, which is the form that composes.

* `QML.DP.integral_gaussian_renyiMoment` : the exact Rényi moment of two Gaussians of common
  variance,
  `∫ p_{m₁}^a p_{m₂}^{1-a} = exp (a (a-1) (m₁ - m₂)² / (2 v))`,
  i.e. the Rényi divergence of order `a` is exactly `a (m₁-m₂)²/(2 v)`.
* `QML.DP.gaussianMechanism_renyi_le` : hence for a query of sensitivity `Δ` released with
  variance `σ²`, the mechanism is `(a, a Δ²/(2σ²))`-Rényi private for every order `a`.
* `QML.DP.gaussian_calibration` : optimizing the order in the Rényi-to-`(ε,δ)` conversion
  `ε = ρ + log(1/δ)/(a-1)` of `QML.DP.IsRDP.approxDP_event` gives the familiar calibration
  `ε = Δ √(2 log(1/δ)) / σ + Δ²/(2σ²)`,
  i.e. `σ ≈ Δ √(2 log(1/δ)) / ε` noise suffices — the `√T/(εn)` rate for the gradient mechanism.
-/

namespace QML

namespace DP

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The pointwise identity behind the Gaussian Rényi computation: the integrand is a Gaussian
density times a constant. -/
lemma gaussian_renyi_integrand (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a x : ℝ) :
    (gaussianPDFReal m₁ v x) ^ a * (gaussianPDFReal m₂ v x) ^ (1 - a)
      = gaussianPDFReal (a * m₁ + (1 - a) * m₂) v x *
          Real.exp (a * (a - 1) * (m₁ - m₂) ^ 2 / (2 * v)) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := by
    have : v ≠ 0 := hv
    positivity
  set c : ℝ := (Real.sqrt (2 * Real.pi * v))⁻¹ with hc
  have hcpos : 0 < c := by
    rw [hc]
    have : (0 : ℝ) < 2 * Real.pi * v := by positivity
    positivity
  have hcc : c ^ a * c ^ (1 - a) = c := by
    rw [← Real.rpow_add hcpos]
    norm_num
  have hexp : Real.exp (-(x - m₁) ^ 2 / (2 * v) * a) *
      Real.exp (-(x - m₂) ^ 2 / (2 * v) * (1 - a))
      = Real.exp (-(x - (a * m₁ + (1 - a) * m₂)) ^ 2 / (2 * v)) *
          Real.exp (a * (a - 1) * (m₁ - m₂) ^ 2 / (2 * v)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  simp only [gaussianPDFReal, ← hc]
  rw [Real.mul_rpow hcpos.le (Real.exp_pos _).le, Real.mul_rpow hcpos.le (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul]
  calc c ^ a * Real.exp (-(x - m₁) ^ 2 / (2 * v) * a) *
        (c ^ (1 - a) * Real.exp (-(x - m₂) ^ 2 / (2 * v) * (1 - a)))
      = (c ^ a * c ^ (1 - a)) * (Real.exp (-(x - m₁) ^ 2 / (2 * v) * a) *
          Real.exp (-(x - m₂) ^ 2 / (2 * v) * (1 - a))) := by ring
    _ = c * (Real.exp (-(x - (a * m₁ + (1 - a) * m₂)) ^ 2 / (2 * v)) *
          Real.exp (a * (a - 1) * (m₁ - m₂) ^ 2 / (2 * v))) := by rw [hcc, hexp]
    _ = c * Real.exp (-(x - (a * m₁ + (1 - a) * m₂)) ^ 2 / (2 * v)) *
          Real.exp (a * (a - 1) * (m₁ - m₂) ^ 2 / (2 * v)) := by ring

/-- **The Rényi moment of two Gaussians of common variance.**  Its logarithm divided by `a-1` is
the Rényi divergence `a (m₁ - m₂)² / (2 v)`. -/
theorem integral_gaussian_renyiMoment (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    ∫ x, (gaussianPDFReal m₁ v x) ^ a * (gaussianPDFReal m₂ v x) ^ (1 - a)
      = Real.exp (a * (a - 1) * (m₁ - m₂) ^ 2 / (2 * v)) := by
  have key : ∀ x : ℝ, (gaussianPDFReal m₁ v x) ^ a * (gaussianPDFReal m₂ v x) ^ (1 - a)
      = gaussianPDFReal (a * m₁ + (1 - a) * m₂) v x *
          Real.exp (a * (a - 1) * (m₁ - m₂) ^ 2 / (2 * v)) :=
    fun x => gaussian_renyi_integrand m₁ m₂ hv a x
  simp_rw [key]
  rw [MeasureTheory.integral_mul_const, integral_gaussianPDFReal_eq_one _ hv, one_mul]

/-- **The Gaussian mechanism is Rényi differentially private.**  Releasing a query of `ℓ¹`/`ℓ²`
sensitivity `Δ` perturbed by `N(0, σ²)` noise costs `ρ = a Δ² / (2 σ²)` at order `a`: the Rényi
moment of the two output distributions on neighbouring data sets is at most `exp ((a-1) ρ)`. -/
theorem gaussianMechanism_renyi_le {m₁ m₂ Δ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {a : ℝ} (ha : 1 ≤ a)
    (hsens : |m₁ - m₂| ≤ Δ) :
    ∫ x, (gaussianPDFReal m₁ v x) ^ a * (gaussianPDFReal m₂ v x) ^ (1 - a)
      ≤ Real.exp ((a - 1) * (a * Δ ^ 2 / (2 * v))) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := by
    have : v ≠ 0 := hv
    positivity
  rw [integral_gaussian_renyiMoment m₁ m₂ hv a]
  apply Real.exp_le_exp.2
  have hsq : (m₁ - m₂) ^ 2 ≤ Δ ^ 2 := by
    have h0 : 0 ≤ Δ := le_trans (abs_nonneg _) hsens
    nlinarith [abs_nonneg (m₁ - m₂), sq_abs (m₁ - m₂), hsens]
  have ha1 : 0 ≤ a * (a - 1) := by nlinarith
  have h2v : (0 : ℝ) < 2 * (v : ℝ) := by positivity
  rw [show (a - 1) * (a * Δ ^ 2 / (2 * (v : ℝ))) = a * (a - 1) * Δ ^ 2 / (2 * (v : ℝ)) from by
    ring]
  rw [div_le_div_iff_of_pos_right h2v]
  nlinarith [hsq, ha1]

/-- **The Gaussian mechanism on a quantum gradient.**  Combining the parameter-shift sensitivity
`QML.grad_sensitivity` (`4‖O‖/n` per coordinate for an observable of norm `M = ‖O‖`) with the
Rényi cost of Gaussian noise: releasing coordinate `k` of the averaged parameter-shift gradient
perturbed by `N(0, v)` noise is `(a, a (4M/n)²/(2v))`-Rényi private. -/
theorem gaussianMechanism_grad_renyi {Z : Type*} {n T : ℕ} (hn : 0 < n) (gr : Fin T → Z → ℝ)
    {M : ℝ} (hgr : ∀ k z, |gr k z| ≤ 2 * M) {S S' : Fin n → Z} (i₀ : Fin n)
    (hSS' : ∀ j, j ≠ i₀ → S j = S' j) (k : Fin T) {v : ℝ≥0} (hv : v ≠ 0) {a : ℝ} (ha : 1 ≤ a) :
    ∫ x, (gaussianPDFReal ((n : ℝ)⁻¹ * ∑ i, gr k (S i)) v x) ^ a
        * (gaussianPDFReal ((n : ℝ)⁻¹ * ∑ i, gr k (S' i)) v x) ^ (1 - a)
      ≤ Real.exp ((a - 1) * (a * (4 * M / n) ^ 2 / (2 * v))) :=
  gaussianMechanism_renyi_le hv ha (QML.grad_sensitivity hn (gr k) (hgr k) i₀ hSS')

/-- **Calibrating the Gaussian mechanism.**  With the order chosen optimally, the Rényi-to-`(ε,δ)`
conversion `ε = ρ + log(1/δ)/(a-1)` of `IsRDP.approxDP_event` applied to the Rényi cost
`ρ = a Δ²/(2σ²)` of the Gaussian mechanism yields exactly

`ε = Δ √(2 log (1/δ)) / σ + Δ² / (2 σ²)`,

the standard `σ = Θ(Δ √(log(1/δ)) / ε)` noise calibration. -/
theorem gaussian_calibration {Δ σ L : ℝ} (hΔ : 0 < Δ) (hσ : 0 < σ) (hL : 0 < L) :
    ∃ a : ℝ, 1 < a ∧
      a * Δ ^ 2 / (2 * σ ^ 2) + L / (a - 1)
        = Δ * Real.sqrt (2 * L) / σ + Δ ^ 2 / (2 * σ ^ 2) := by
  set y : ℝ := Real.sqrt (2 * L) with hy
  have hypos : 0 < y := Real.sqrt_pos.mpr (by linarith)
  have hy2 : y ^ 2 = 2 * L := Real.sq_sqrt (by linarith)
  have hpos : 0 < σ * y / Δ := by positivity
  refine ⟨1 + σ * y / Δ, by linarith, ?_⟩
  · have ht : (1 + σ * y / Δ) - 1 = σ * y / Δ := by ring
    rw [ht]
    have hL' : L = y ^ 2 / 2 := by rw [hy2]; ring
    rw [hL']
    field_simp
    ring

end DP

end QML
