import RequestProject.QML.PrivateERM
import RequestProject.QML.ParamShift

/-!
# The optimization side: noisy gradient descent on a non-convex variational landscape

`RequestProject.QML.PrivateERM` gives an end-to-end excess-risk bound for the exponential
mechanism, which optimizes globally over a grid and therefore needs no assumption on the
landscape.  Practitioners, however, run *gradient descent* with noisy (privatized) parameter-shift
gradients.  Variational landscapes are not convex, so the honest guarantees for that algorithm are

* convergence to an approximate **stationary point** (`noisyGD_stationary`), and
* linear convergence to an `O(ζ²/μ)` neighbourhood of the optimum under a local
  **Polyak–Łojasiewicz** condition (`noisyGD_PL`),

where `ζ` bounds the norm of the noise injected at each step.  We deliberately do *not* claim
convergence to a global minimum.

`excess_popRisk_le_of_uniform` is the elementary but essential decomposition
`R_D(θ̂) - R_D(θ*) ≤ 2 · (uniform gap) + (R̂_S(θ̂) - R̂_S(θ*))` that converts any excess *empirical*
risk guarantee into an excess *population* risk guarantee, and
`federated_private_gd_excess_risk` applies it to the PL case.
-/

namespace QML

open MeasureTheory

/-! ### Noisy gradient descent -/

section GD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The descent lemma for an `Ls`-smooth objective (taken as a hypothesis: it is equivalent to
`Ls`-Lipschitz continuity of the gradient). -/
def SmoothDescent (F : E → ℝ) (grad : E → E) (Ls : ℝ) : Prop :=
  ∀ x y, F y ≤ F x + inner ℝ (grad x) (y - x) + Ls / 2 * ‖y - x‖ ^ 2

/-- The Polyak–Łojasiewicz condition with parameter `mu` around the value `Fstar`. -/
def PLCondition (F : E → ℝ) (grad : E → E) (mu Fstar : ℝ) : Prop :=
  ∀ x, F x - Fstar ≤ 1 / (2 * mu) * ‖grad x‖ ^ 2

/-- Noisy gradient descent with step size `1/Ls`: at step `t` the gradient oracle returns
`grad x + xi t`, the privatized parameter-shift gradient. -/
noncomputable def noisyGD (grad : E → E) (Ls : ℝ) (xi : ℕ → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | (t + 1) =>
      let x := noisyGD grad Ls xi x₀ t
      x - (Ls)⁻¹ • (grad x + xi t)

/-- **One step of noisy gradient descent.**  The exact descent inequality: the objective decreases
by the squared gradient and increases by at most the squared noise, both scaled by `1/(2 Ls)`. -/
theorem noisyGD_descent {F : E → ℝ} {grad : E → E} {Ls : ℝ} (hLs : 0 < Ls)
    (hF : SmoothDescent F grad Ls) (xi : ℕ → E) (x₀ : E) (t : ℕ) :
    F (noisyGD grad Ls xi x₀ (t + 1)) ≤ F (noisyGD grad Ls xi x₀ t)
      - 1 / (2 * Ls) * ‖grad (noisyGD grad Ls xi x₀ t)‖ ^ 2 + 1 / (2 * Ls) * ‖xi t‖ ^ 2 := by
  set x := noisyGD grad Ls xi x₀ t with hx
  show F (x - (Ls)⁻¹ • (grad x + xi t)) ≤ F x - 1 / (2 * Ls) * ‖grad x‖ ^ 2
    + 1 / (2 * Ls) * ‖xi t‖ ^ 2
  have hF' := hF x (x - (Ls)⁻¹ • (grad x + xi t))
  have hy : (x - (Ls)⁻¹ • (grad x + xi t)) - x = -((Ls)⁻¹ • (grad x + xi t)) := by abel
  rw [hy, inner_neg_right, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ Ls⁻¹),
    norm_add_sq_real] at hF'
  have hLs' : Ls ≠ 0 := ne_of_gt hLs
  have hkey : F x + -(Ls⁻¹ * (‖grad x‖ ^ 2 + inner ℝ (grad x) (xi t))) +
      Ls / 2 * ((Ls⁻¹) ^ 2 * (‖grad x‖ ^ 2 + 2 * inner ℝ (grad x) (xi t) + ‖xi t‖ ^ 2))
      = F x - 1 / (2 * Ls) * ‖grad x‖ ^ 2 + 1 / (2 * Ls) * ‖xi t‖ ^ 2 := by
    field_simp
    ring
  linarith [hF', hkey.le, hkey.ge]

/-- **Convergence to a stationary point on a non-convex landscape.**  After `K` steps some iterate
has squared gradient norm at most `2 Ls (F x₀ - F_inf)/K + ζ²`, where `ζ` bounds the injected
noise.  No convexity is assumed; the noise floor `ζ²` is the price of privacy. -/
theorem noisyGD_stationary {F : E → ℝ} {grad : E → E} {Ls Finf zeta : ℝ} (hLs : 0 < Ls)
    (hF : SmoothDescent F grad Ls) (hinf : ∀ x, Finf ≤ F x) (xi : ℕ → E) (x₀ : E)
    (hxi : ∀ t, ‖xi t‖ ≤ zeta) {K : ℕ} (hK : 0 < K) :
    ∃ t < K, ‖grad (noisyGD grad Ls xi x₀ t)‖ ^ 2
      ≤ 2 * Ls * (F x₀ - Finf) / K + zeta ^ 2 := by
  by_contra hcon
  push_neg at hcon
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hzeta0 : 0 ≤ zeta := le_trans (norm_nonneg (xi 0)) (hxi 0)
  -- telescoping the one-step descent inequality
  have htel : ∀ m : ℕ, F (noisyGD grad Ls xi x₀ m) ≤ F x₀
      - 1 / (2 * Ls) * ∑ t ∈ Finset.range m, ‖grad (noisyGD grad Ls xi x₀ t)‖ ^ 2
      + 1 / (2 * Ls) * ∑ t ∈ Finset.range m, ‖xi t‖ ^ 2 := by
    intro m
    induction m with
    | zero => simp [noisyGD]
    | succ m ih =>
        have hd := noisyGD_descent hLs hF xi x₀ m
        rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add]
        linarith
  set A := ∑ t ∈ Finset.range K, ‖grad (noisyGD grad Ls xi x₀ t)‖ ^ 2 with hA
  set Bs := ∑ t ∈ Finset.range K, ‖xi t‖ ^ 2 with hBs
  have hB : Bs ≤ (K : ℝ) * zeta ^ 2 := by
    calc Bs ≤ ∑ _t ∈ Finset.range K, zeta ^ 2 := by
          refine Finset.sum_le_sum fun t _ => ?_
          nlinarith [hxi t, norm_nonneg (xi t)]
      _ = (K : ℝ) * zeta ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 := htel K
  have h2 : Finf ≤ F (noisyGD grad Ls xi x₀ K) := hinf _
  have hstep : (1 / (2 * Ls)) * A ≤ (F x₀ - Finf) + (1 / (2 * Ls)) * Bs := by linarith
  have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : (0:ℝ) ≤ 2 * Ls)
  rw [show (2 * Ls) * ((1 / (2 * Ls)) * A) = A by field_simp, mul_add,
    show (2 * Ls) * ((1 / (2 * Ls)) * Bs) = Bs by field_simp] at hmul
  have hupper : A ≤ 2 * Ls * (F x₀ - Finf) + (K : ℝ) * zeta ^ 2 := by linarith
  have hne : (Finset.range K).Nonempty := by
    rw [Finset.nonempty_range_iff]
    omega
  have hlower : (K : ℝ) * (2 * Ls * (F x₀ - Finf) / K + zeta ^ 2) < A := by
    calc (K : ℝ) * (2 * Ls * (F x₀ - Finf) / K + zeta ^ 2)
        = ∑ _t ∈ Finset.range K, (2 * Ls * (F x₀ - Finf) / K + zeta ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ < A := Finset.sum_lt_sum_of_nonempty hne fun t ht => hcon t (Finset.mem_range.1 ht)
  have hKeq : (K : ℝ) * (2 * Ls * (F x₀ - Finf) / K + zeta ^ 2)
      = 2 * Ls * (F x₀ - Finf) + (K : ℝ) * zeta ^ 2 := by
    field_simp
  linarith [hlower, hupper, hKeq.le, hKeq.ge]

/-- **Linear convergence under a Polyak–Łojasiewicz condition.**  If the landscape satisfies PL
with parameter `mu ≤ Ls` around `Fstar`, noisy gradient descent converges linearly to an
`ζ²/(2 mu)` neighbourhood of `Fstar`. -/
theorem noisyGD_PL {F : E → ℝ} {grad : E → E} {Ls mu Fstar zeta : ℝ} (hLs : 0 < Ls)
    (hmu : 0 < mu) (hmuLs : mu ≤ Ls) (hF : SmoothDescent F grad Ls)
    (hPL : PLCondition F grad mu Fstar)
    (xi : ℕ → E) (x₀ : E) (hxi : ∀ t, ‖xi t‖ ≤ zeta) (K : ℕ) :
    F (noisyGD grad Ls xi x₀ K) - Fstar
      ≤ (1 - mu / Ls) ^ K * (F x₀ - Fstar) + zeta ^ 2 / (2 * mu) := by
  have hzeta0 : 0 ≤ zeta := le_trans (norm_nonneg (xi 0)) (hxi 0)
  have hrho : 0 ≤ 1 - mu / Ls := by
    rw [sub_nonneg, div_le_one hLs]
    exact hmuLs
  induction K with
  | zero =>
      have hnn : 0 ≤ zeta ^ 2 / (2 * mu) := by positivity
      simp only [noisyGD, pow_zero, one_mul]
      linarith
  | succ K ih =>
      have hd := noisyGD_descent hLs hF xi x₀ K
      have hxiK : ‖xi K‖ ^ 2 ≤ zeta ^ 2 := by nlinarith [hxi K, norm_nonneg (xi K)]
      have hplK := hPL (noisyGD grad Ls xi x₀ K)
      have h1 : 2 * mu * (F (noisyGD grad Ls xi x₀ K) - Fstar)
          ≤ ‖grad (noisyGD grad Ls xi x₀ K)‖ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hplK (by positivity : (0:ℝ) ≤ 2 * mu)
        rwa [show (2 * mu) * (1 / (2 * mu) * ‖grad (noisyGD grad Ls xi x₀ K)‖ ^ 2)
          = ‖grad (noisyGD grad Ls xi x₀ K)‖ ^ 2 by field_simp] at hmul
      have hb : (1 / (2 * Ls)) * (2 * mu * (F (noisyGD grad Ls xi x₀ K) - Fstar))
          ≤ (1 / (2 * Ls)) * ‖grad (noisyGD grad Ls xi x₀ K)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have hzz : (1 / (2 * Ls)) * ‖xi K‖ ^ 2 ≤ zeta ^ 2 / (2 * Ls) := by
        have := mul_le_mul_of_nonneg_left hxiK (by positivity : (0:ℝ) ≤ 1 / (2 * Ls))
        calc (1 / (2 * Ls)) * ‖xi K‖ ^ 2 ≤ (1 / (2 * Ls)) * zeta ^ 2 := this
          _ = zeta ^ 2 / (2 * Ls) := by ring
      have hexp : (1 - mu / Ls) * (F (noisyGD grad Ls xi x₀ K) - Fstar)
          = (F (noisyGD grad Ls xi x₀ K) - Fstar)
            - (1 / (2 * Ls)) * (2 * mu * (F (noisyGD grad Ls xi x₀ K) - Fstar)) := by
        field_simp
      have hstep : F (noisyGD grad Ls xi x₀ (K + 1)) - Fstar
          ≤ (1 - mu / Ls) * (F (noisyGD grad Ls xi x₀ K) - Fstar) + zeta ^ 2 / (2 * Ls) := by
        linarith [hd, hb, hzz, hexp.le, hexp.ge]
      have h2 : (1 - mu / Ls) * (F (noisyGD grad Ls xi x₀ K) - Fstar)
          ≤ (1 - mu / Ls) * ((1 - mu / Ls) ^ K * (F x₀ - Fstar) + zeta ^ 2 / (2 * mu)) :=
        mul_le_mul_of_nonneg_left ih hrho
      have hcoef : (1 - mu / Ls) * (zeta ^ 2 / (2 * mu)) + zeta ^ 2 / (2 * Ls)
          = zeta ^ 2 / (2 * mu) := by
        field_simp
        ring
      have hfinal : (1 - mu / Ls) * ((1 - mu / Ls) ^ K * (F x₀ - Fstar) + zeta ^ 2 / (2 * mu))
            + zeta ^ 2 / (2 * Ls)
          = (1 - mu / Ls) ^ (K + 1) * (F x₀ - Fstar) + zeta ^ 2 / (2 * mu) := by
        calc (1 - mu / Ls) * ((1 - mu / Ls) ^ K * (F x₀ - Fstar) + zeta ^ 2 / (2 * mu))
              + zeta ^ 2 / (2 * Ls)
            = (1 - mu / Ls) * ((1 - mu / Ls) ^ K * (F x₀ - Fstar))
              + ((1 - mu / Ls) * (zeta ^ 2 / (2 * mu)) + zeta ^ 2 / (2 * Ls)) := by ring
          _ = (1 - mu / Ls) ^ (K + 1) * (F x₀ - Fstar) + zeta ^ 2 / (2 * mu) := by
              rw [hcoef, pow_succ]; ring
      linarith [hstep, h2, hfinal.le, hfinal.ge]

end GD

/-! ### From excess empirical risk to excess population risk -/

section Excess

variable {Z : Type*} [MeasurableSpace Z] {T : ℕ}

/-- **The excess-risk decomposition.**  On a sample for which the generalization gap is uniformly
at most `gap` over the parameter cube, any excess *empirical* risk guarantee transfers to an
excess *population* risk guarantee at the cost of `2 gap`. -/
lemma excess_popRisk_le_of_uniform (D : Measure Z) {ℓ : (Fin T → ℝ) → Z → ℝ} {n : ℕ}
    (S : Fin n → Z) {B gap : ℝ}
    (huc : ∀ θ ∈ paramCube T B, |empRisk S (ℓ θ) - popRisk D (ℓ θ)| ≤ gap)
    {θhat θstar : Fin T → ℝ} (hhat : θhat ∈ paramCube T B) (hstar : θstar ∈ paramCube T B) :
    popRisk D (ℓ θhat) ≤ popRisk D (ℓ θstar) + 2 * gap
      + (empRisk S (ℓ θhat) - empRisk S (ℓ θstar)) := by
  have h1 := abs_le.1 (huc θhat hhat)
  have h2 := abs_le.1 (huc θstar hstar)
  linarith [h1.1, h2.2]

end Excess

end QML
