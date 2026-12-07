import RequestProject.QML.Covering

/-!
# The parameter-shift rule and the sensitivity of a quantum gradient

For a variational circuit whose `k`-th gate is `exp (-i θ_k G_k / 2)` with an involutory generator
(`G_k² = 1`, true for Pauli rotations), the measured expectation value is, as a function of the
single parameter `θ_k`, a trigonometric polynomial of degree one:

`g t = a + b cos (2 t) + c sin (2 t)`.

`paramShift_deriv` proves the exact **parameter-shift rule** for such a function,

`g' t = g (t + π/4) - g (t - π/4)`,

so that a derivative is a *difference of two expectation values*, each bounded by `‖O‖`.  This is
where quantum structure genuinely enters the privacy analysis: the per-record sensitivity of the
gradient is set by the *range of the observable*, `2‖O‖`, rather than by any generic Lipschitz
constant of the model:

* `abs_paramShift_deriv_le` : `|g' t| ≤ 2 M` where `M` bounds `|g|`;
* `grad_sensitivity` : replacing one of `n` records moves the averaged gradient coordinate by at
  most `4 M / n`;
* `grad_l2_sensitivity` : the `ℓ²`-sensitivity of the full `T`-coordinate gradient is at most
  `4 M √T / n`, the quantity a Gaussian mechanism must be calibrated to.

Note also the flip side, exploited in `RequestProject.QML.LowerBounds`: the sensitivity `4M/n`
does *not* shrink when the gradient itself is exponentially small, which is precisely the barren
plateau obstruction.
-/

namespace QML

open Real

/-- The functional form of a variational expectation value along a single parameter with an
involutory generator: a degree-one trigonometric polynomial. -/
def IsShiftForm (g : ℝ → ℝ) (a b c : ℝ) : Prop :=
  ∀ t, g t = a + b * Real.cos (2 * t) + c * Real.sin (2 * t)

lemma IsShiftForm.differentiable {g : ℝ → ℝ} {a b c : ℝ} (hg : IsShiftForm g a b c) :
    Differentiable ℝ g := by
  have hfun : g = fun t => a + b * Real.cos (2 * t) + c * Real.sin (2 * t) := funext hg
  rw [hfun]
  fun_prop

/-- **The parameter-shift rule.**  The derivative of a variational expectation value is an exact
difference of two expectation values, evaluated at shifted parameters. -/
theorem paramShift_deriv {g : ℝ → ℝ} {a b c : ℝ} (hg : IsShiftForm g a b c) (t : ℝ) :
    deriv g t = g (t + π / 4) - g (t - π / 4) := by
  have hfun : g = fun t => a + b * Real.cos (2 * t) + c * Real.sin (2 * t) := funext hg
  have hc : HasDerivAt (fun t : ℝ => Real.cos (2 * t)) (-Real.sin (2 * t) * 2) t := by
    simpa using (Real.hasDerivAt_cos (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
  have hs : HasDerivAt (fun t : ℝ => Real.sin (2 * t)) (Real.cos (2 * t) * 2) t := by
    simpa using (Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
  have hderiv : HasDerivAt (fun t : ℝ => a + b * Real.cos (2 * t) + c * Real.sin (2 * t))
      (b * (-Real.sin (2 * t) * 2) + c * (Real.cos (2 * t) * 2)) t := by
    exact ((hc.const_mul b).const_add a).add (hs.const_mul c)
  rw [hfun, hderiv.deriv]
  have h1 : 2 * (t + π / 4) = 2 * t + π / 2 := by ring
  have h2 : 2 * (t - π / 4) = 2 * t - π / 2 := by ring
  simp only [h1, h2, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_sub_pi_div_two,
    Real.sin_sub_pi_div_two]
  ring

/-- Consequently the gradient is bounded by twice the range of the observable — and by nothing
smaller in general. -/
theorem abs_paramShift_deriv_le {g : ℝ → ℝ} {a b c M : ℝ} (hg : IsShiftForm g a b c)
    (hM : ∀ t, |g t| ≤ M) (t : ℝ) : |deriv g t| ≤ 2 * M := by
  rw [paramShift_deriv hg t]
  calc |g (t + π / 4) - g (t - π / 4)| ≤ |g (t + π / 4)| + |g (t - π / 4)| := abs_sub _ _
    _ ≤ M + M := add_le_add (hM _) (hM _)
    _ = 2 * M := by ring

/-- **Per-record sensitivity of an averaged gradient coordinate.**  If every per-record gradient
coordinate is bounded by `2M` (as the parameter-shift rule guarantees, with `M = ‖O‖`), then
changing one of `n` records moves the averaged coordinate by at most `4M/n`. -/
theorem grad_sensitivity {Z : Type*} {n : ℕ} (hn : 0 < n) (gr : Z → ℝ) {M : ℝ}
    (hgr : ∀ z, |gr z| ≤ 2 * M) {S S' : Fin n → Z} (i₀ : Fin n)
    (hSS' : ∀ j, j ≠ i₀ → S j = S' j) :
    |(n : ℝ)⁻¹ * ∑ i, gr (S i) - (n : ℝ)⁻¹ * ∑ i, gr (S' i)| ≤ 4 * M / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : ∑ i, gr (S i) - ∑ i, gr (S' i) = gr (S i₀) - gr (S' i₀) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_single i₀ (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ i₀) h)
    rw [hSS' i hi, sub_self]
  have heq : (n : ℝ)⁻¹ * ∑ i, gr (S i) - (n : ℝ)⁻¹ * ∑ i, gr (S' i)
      = (n : ℝ)⁻¹ * (gr (S i₀) - gr (S' i₀)) := by
    rw [← mul_sub, hsum]
  rw [heq, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)]
  have hb : |gr (S i₀) - gr (S' i₀)| ≤ 4 * M := by
    calc |gr (S i₀) - gr (S' i₀)| ≤ |gr (S i₀)| + |gr (S' i₀)| := abs_sub _ _
      _ ≤ 2 * M + 2 * M := add_le_add (hgr _) (hgr _)
      _ = 4 * M := by ring
  calc (n : ℝ)⁻¹ * |gr (S i₀) - gr (S' i₀)| ≤ (n : ℝ)⁻¹ * (4 * M) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 4 * M / n := by field_simp

/-- **`ℓ²`-sensitivity of the full parameter-shift gradient**, the scale to which a Gaussian
mechanism must be calibrated: `4 M √T / n` for a `T`-parameter circuit. -/
theorem grad_l2_sensitivity {Z : Type*} {n T : ℕ} (hn : 0 < n) (gr : Fin T → Z → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hgr : ∀ k z, |gr k z| ≤ 2 * M) {S S' : Fin n → Z} (i₀ : Fin n)
    (hSS' : ∀ j, j ≠ i₀ → S j = S' j) :
    Real.sqrt (∑ k, ((n : ℝ)⁻¹ * ∑ i, gr k (S i) - (n : ℝ)⁻¹ * ∑ i, gr k (S' i)) ^ 2)
      ≤ 4 * M * Real.sqrt T / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcoord : ∀ k, ((n : ℝ)⁻¹ * ∑ i, gr k (S i) - (n : ℝ)⁻¹ * ∑ i, gr k (S' i)) ^ 2
      ≤ (4 * M / n) ^ 2 := by
    intro k
    have h := grad_sensitivity hn (gr k) (hgr k) i₀ hSS'
    have h0 : (0 : ℝ) ≤ 4 * M / n := by positivity
    nlinarith [abs_nonneg ((n : ℝ)⁻¹ * ∑ i, gr k (S i) - (n : ℝ)⁻¹ * ∑ i, gr k (S' i)),
      sq_abs ((n : ℝ)⁻¹ * ∑ i, gr k (S i) - (n : ℝ)⁻¹ * ∑ i, gr k (S' i))]
  have hsum : ∑ k, ((n : ℝ)⁻¹ * ∑ i, gr k (S i) - (n : ℝ)⁻¹ * ∑ i, gr k (S' i)) ^ 2
      ≤ (T : ℝ) * (4 * M / n) ^ 2 := by
    calc ∑ k, ((n : ℝ)⁻¹ * ∑ i, gr k (S i) - (n : ℝ)⁻¹ * ∑ i, gr k (S' i)) ^ 2
        ≤ ∑ _k : Fin T, (4 * M / n) ^ 2 := Finset.sum_le_sum fun k _ => hcoord k
      _ = (T : ℝ) * (4 * M / n) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc Real.sqrt (∑ k, ((n : ℝ)⁻¹ * ∑ i, gr k (S i) - (n : ℝ)⁻¹ * ∑ i, gr k (S' i)) ^ 2)
      ≤ Real.sqrt ((T : ℝ) * (4 * M / n) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt T * (4 * M / n) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    _ = 4 * M * Real.sqrt T / n := by ring

end QML
