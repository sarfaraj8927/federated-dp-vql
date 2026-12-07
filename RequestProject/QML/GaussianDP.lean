import RequestProject.QML.GaussianMechanism

/-!
# From Rényi to `(ε, δ)` privacy for continuous mechanisms, and the Gaussian mechanism

`QML.DP.IsRDP.approxDP_event` converts a Rényi bound into an `(ε,δ)`-DP guarantee for mechanisms
with a *finite* output alphabet.  The Gaussian mechanism of `GaussianMechanism.lean` outputs a real
number, so that conversion does not apply to it directly; this file supplies the density version
and closes the loop.

* `QML.DP.renyi_to_approxDP_density` : if two densities `p, q` (with respect to any measure)
  satisfy the Rényi moment bound `∫ p^a q^{1-a} ≤ exp((a-1)ρ)`, then for every measurable event
  `E`,  `∫_E p ≤ exp(ρ + log(1/δ)/(a-1)) ∫_E q + δ`.
* `QML.DP.integrable_gaussian_renyi_integrand` : the integrability that the conversion needs
  for Gaussians.
* `QML.DP.gaussianMechanism_approxDP` : **the Gaussian mechanism is `(ε, δ)`-differentially
  private** with the standard calibration
  `ε = Δ √(2 log(1/δ))/σ + Δ²/(2σ²)`,
  where `Δ` is the sensitivity of the released query and `σ² = v` the noise variance.
-/

namespace QML

namespace DP

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **Rényi to `(ε,δ)`-DP for densities.**  The density version of `IsRDP.approxDP_event`: no
finiteness of the output space is needed. -/
theorem renyi_to_approxDP_density {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p q : α → ℝ) (hp : Measurable p) (hq : Measurable q) (hp0 : ∀ x, 0 ≤ p x)
    (hq0 : ∀ x, 0 < q x) {a ρ δ : ℝ} (ha : 1 < a) (hδ : 0 < δ)
    (hint_p : Integrable p μ) (hint_q : Integrable q μ)
    (hint_r : Integrable (fun x => p x ^ a * q x ^ (1 - a)) μ)
    (hmom : ∫ x, p x ^ a * q x ^ (1 - a) ∂μ ≤ Real.exp ((a - 1) * ρ))
    {E : Set α} (hE : MeasurableSet E) :
    ∫ x in E, p x ∂μ
      ≤ Real.exp (ρ + Real.log (1 / δ) / (a - 1)) * ∫ x in E, q x ∂μ + δ := by
  classical
  set e : ℝ := ρ + Real.log (1 / δ) / (a - 1) with he
  set G : Set α := {x | p x ≤ Real.exp e * q x} with hG
  have hGmeas : MeasurableSet G := measurableSet_le hp (measurable_const.mul hq)
  have hrnn : ∀ x, 0 ≤ p x ^ a * q x ^ (1 - a) := fun x =>
    mul_nonneg (Real.rpow_nonneg (hp0 x) _) (Real.rpow_nonneg (hq0 x).le _)
  -- split the event
  have hsplit : ∫ x in E ∩ G, p x ∂μ + ∫ x in E \ G, p x ∂μ = ∫ x in E, p x ∂μ :=
    integral_inter_add_diff hGmeas hint_p.integrableOn
  -- the "good" part
  have hgood : ∫ x in E ∩ G, p x ∂μ ≤ Real.exp e * ∫ x in E, q x ∂μ := by
    have h1 : ∫ x in E ∩ G, p x ∂μ ≤ ∫ x in E ∩ G, Real.exp e * q x ∂μ := by
      refine setIntegral_mono_on hint_p.integrableOn (hint_q.const_mul _).integrableOn
        (hE.inter hGmeas) ?_
      intro x hx
      exact hx.2
    have h2 : ∫ x in E ∩ G, Real.exp e * q x ∂μ = Real.exp e * ∫ x in E ∩ G, q x ∂μ :=
      integral_const_mul _ _
    have h3 : ∫ x in E ∩ G, q x ∂μ ≤ ∫ x in E, q x ∂μ := by
      refine setIntegral_mono_set hint_q.integrableOn ?_ ?_
      · filter_upwards with x using (hq0 x).le
      · exact Filter.Eventually.of_forall fun x hx => hx.1
    calc ∫ x in E ∩ G, p x ∂μ ≤ Real.exp e * ∫ x in E ∩ G, q x ∂μ := by rw [← h2]; exact h1
      _ ≤ Real.exp e * ∫ x in E, q x ∂μ :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  -- the "bad" part
  have hbad : ∫ x in E \ G, p x ∂μ ≤ δ := by
    have hpoint : ∀ x ∈ E \ G, p x
        ≤ Real.exp (-((a - 1) * e)) * (p x ^ a * q x ^ (1 - a)) := by
      intro x hx
      have hgt : Real.exp e * q x < p x := by
        have : x ∉ G := hx.2
        rw [hG] at this
        simpa using lt_of_not_ge (by simpa using this)
      have hppos : 0 < p x := lt_of_le_of_lt (mul_nonneg (Real.exp_pos e).le (hq0 x).le) hgt
      have hratio : Real.exp e < p x / q x := by
        rw [lt_div_iff₀ (hq0 x)]
        linarith
      have hge : Real.exp ((a - 1) * e) ≤ (p x / q x) ^ (a - 1) := by
        have h1 : Real.exp ((a - 1) * e) = (Real.exp e) ^ (a - 1) := by
          rw [mul_comm, Real.exp_mul]
        rw [h1]
        exact Real.rpow_le_rpow (Real.exp_pos e).le hratio.le (by linarith)
      have hkey : p x ^ a * q x ^ (1 - a) = p x * (p x / q x) ^ (a - 1) := by
        have h1 : (p x / q x) ^ (a - 1) = p x ^ (a - 1) / q x ^ (a - 1) :=
          Real.div_rpow hppos.le (hq0 x).le (a - 1)
        have h2 : p x * p x ^ (a - 1) = p x ^ a := by
          nth_rewrite 1 [← Real.rpow_one (p x)]
          rw [← Real.rpow_add hppos]
          congr 1
          ring
        have h3 : q x ^ (1 - a) = (q x ^ (a - 1))⁻¹ := by
          rw [← Real.rpow_neg (hq0 x).le, neg_sub]
        rw [h1, ← h2, h3]
        ring
      rw [hkey, Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left hge hppos.le
    have h1 : ∫ x in E \ G, p x ∂μ
        ≤ ∫ x in E \ G, Real.exp (-((a - 1) * e)) * (p x ^ a * q x ^ (1 - a)) ∂μ :=
      setIntegral_mono_on hint_p.integrableOn (hint_r.const_mul _).integrableOn
        (hE.diff hGmeas) hpoint
    have h2 : ∫ x in E \ G, Real.exp (-((a - 1) * e)) * (p x ^ a * q x ^ (1 - a)) ∂μ
        = Real.exp (-((a - 1) * e)) * ∫ x in E \ G, p x ^ a * q x ^ (1 - a) ∂μ :=
      integral_const_mul _ _
    have h3 : ∫ x in E \ G, p x ^ a * q x ^ (1 - a) ∂μ
        ≤ ∫ x, p x ^ a * q x ^ (1 - a) ∂μ := by
      have hle : ∫ x in E \ G, p x ^ a * q x ^ (1 - a) ∂μ
          ≤ ∫ x in Set.univ, p x ^ a * q x ^ (1 - a) ∂μ := by
        refine setIntegral_mono_set hint_r.integrableOn ?_ ?_
        · filter_upwards with x using hrnn x
        · exact Filter.Eventually.of_forall fun x _ => Set.mem_univ x
      rwa [setIntegral_univ] at hle
    have h4 : Real.exp (-((a - 1) * e)) * Real.exp ((a - 1) * ρ) = δ := by
      rw [← Real.exp_add]
      have hlog : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
      have ha1 : (0 : ℝ) < a - 1 := by linarith
      have hval : -((a - 1) * e) + (a - 1) * ρ = Real.log δ := by
        rw [he, hlog]
        field_simp
        ring
      rw [hval, Real.exp_log hδ]
    calc ∫ x in E \ G, p x ∂μ
        ≤ Real.exp (-((a - 1) * e)) * ∫ x in E \ G, p x ^ a * q x ^ (1 - a) ∂μ := by
          rw [← h2]; exact h1
      _ ≤ Real.exp (-((a - 1) * e)) * ∫ x, p x ^ a * q x ^ (1 - a) ∂μ :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ ≤ Real.exp (-((a - 1) * e)) * Real.exp ((a - 1) * ρ) :=
          mul_le_mul_of_nonneg_left hmom (Real.exp_pos _).le
      _ = δ := h4
  linarith [hsplit, hgood, hbad]

/-! ### The Gaussian mechanism -/

lemma integrable_gaussian_renyi_integrand (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    Integrable (fun x => (gaussianPDFReal m₁ v x) ^ a * (gaussianPDFReal m₂ v x) ^ (1 - a)) := by
  have h := (integrable_gaussianPDFReal (a * m₁ + (1 - a) * m₂) v).mul_const
    (Real.exp (a * (a - 1) * (m₁ - m₂) ^ 2 / (2 * v)))
  refine h.congr ?_
  filter_upwards with x
  exact (gaussian_renyi_integrand m₁ m₂ hv a x).symm

/-- **The Gaussian mechanism is `(ε, δ)`-differentially private**, with the standard calibration
`ε = Δ √(2 log(1/δ)) / σ + Δ²/(2σ²)` for a query of sensitivity `Δ` released with noise variance
`σ² = v`.  This combines the exact Rényi divergence of two Gaussians, the density form of the
Rényi-to-`(ε,δ)` conversion, and the optimal choice of the Rényi order. -/
theorem gaussianMechanism_approxDP {m₁ m₂ Δ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hΔ : 0 < Δ) (hsens : |m₁ - m₂| ≤ Δ) {E : Set ℝ} (hE : MeasurableSet E) :
    ∫ x in E, gaussianPDFReal m₁ v x
      ≤ Real.exp (Δ * Real.sqrt (2 * Real.log (1 / δ)) / Real.sqrt v + Δ ^ 2 / (2 * v)) *
          (∫ x in E, gaussianPDFReal m₂ v x) + δ := by
  have hvpos : (0 : ℝ) < (v : ℝ) := by
    have : v ≠ 0 := hv
    positivity
  have hσ : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 hvpos
  have hσ2 : Real.sqrt (v : ℝ) ^ 2 = (v : ℝ) := Real.sq_sqrt hvpos.le
  have hL : 0 < Real.log (1 / δ) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hδ0]
    linarith
  obtain ⟨a, ha1, hcal⟩ := gaussian_calibration (Δ := Δ) (σ := Real.sqrt (v : ℝ))
    (L := Real.log (1 / δ)) hΔ hσ hL
  -- the Rényi bound at order `a`
  have hmom : ∫ x, (gaussianPDFReal m₁ v x) ^ a * (gaussianPDFReal m₂ v x) ^ (1 - a)
      ≤ Real.exp ((a - 1) * (a * Δ ^ 2 / (2 * v))) :=
    gaussianMechanism_renyi_le hv ha1.le hsens
  have hconv := renyi_to_approxDP_density (μ := (volume : Measure ℝ))
    (gaussianPDFReal m₁ v) (gaussianPDFReal m₂ v)
    (measurable_gaussianPDFReal m₁ v) (measurable_gaussianPDFReal m₂ v)
    (fun x => (gaussianPDFReal_nonneg m₁ v x))
    (fun x => gaussianPDFReal_pos m₂ v x hv)
    ha1 hδ0 (integrable_gaussianPDFReal m₁ v) (integrable_gaussianPDFReal m₂ v)
    (integrable_gaussian_renyi_integrand m₁ m₂ hv a) hmom hE
  -- rewrite the resulting `ε` using the calibration
  have hε : a * Δ ^ 2 / (2 * (v : ℝ)) + Real.log (1 / δ) / (a - 1)
      = Δ * Real.sqrt (2 * Real.log (1 / δ)) / Real.sqrt (v : ℝ) + Δ ^ 2 / (2 * (v : ℝ)) := by
    rw [hσ2] at hcal
    exact hcal
  rwa [hε] at hconv

end DP

end QML
