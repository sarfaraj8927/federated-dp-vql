import RequestProject.QML.Optimization

/-!
# Client drift under non-IID data

`RequestProject.QML.Heterogeneous` handles heterogeneity with a worst-case total-variation term
between the parties' distributions.  That is a *distribution-shift* statement; it says nothing
about the *optimization* pathology federated-learning venues care about, namely **client drift**:
when each party takes several local steps on its own objective, the local iterates run away from
the trajectory a centralized method would follow, by an amount governed by the gradient
dissimilarity.  This was gap #9 of the review; the analysis below is the standard one
(Karimireddy et al., `RELATED_WORK.md` §2), here for local gradient descent and machine-checked.

* `QML.localGD`, `QML.centralGD` — the local (per-party) and centralized iterates from a common
  starting point;
* `QML.localGD_drift_le` — **the drift bound**: after `k` local steps,
  `‖x_i^k − y^k‖ ≤ (ζ/Ls) ((1 + η Ls)^k − 1)`, where `ζ` bounds the gradient dissimilarity and `Ls`
  the smoothness of the global gradient field;
* `QML.localGD_drift_le_of_small_step` — in the usual regime `η Ls τ ≤ 1` this is at most
  `3 η ζ τ`, i.e. drift is linear in the number of local steps and vanishes with the
  dissimilarity;
* `QML.popRisk_localGD_le` — the consequence for accuracy: the population risk of the drifted
  local model exceeds that of the centralized one by at most `L` times the drift.
-/

namespace QML

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local gradient descent on party `i`'s own gradient field `gi`, from the common start `x₀`. -/
noncomputable def localGD (gi : E → E) (η : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | (k + 1) => localGD gi η x₀ k - η • gi (localGD gi η x₀ k)

/-- Centralized gradient descent on the global gradient field `g`, from the same start. -/
noncomputable def centralGD (g : E → E) (η : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | (k + 1) => centralGD g η x₀ k - η • g (centralGD g η x₀ k)

/-- **Client drift bound.**  If party `i`'s gradient differs from the global one by at most `ζ`
everywhere, and the global gradient field is `Ls`-Lipschitz, then after `k` local steps the local
iterate has moved away from the centralized trajectory by at most
`(ζ/Ls) ((1 + η Ls)^k − 1)`. -/
theorem localGD_drift_le {gi g : E → E} {η ζ Ls : ℝ} (hη : 0 ≤ η) (hLs : 0 < Ls)
    (hdis : ∀ x, ‖gi x - g x‖ ≤ ζ) (hsmooth : ∀ x y, ‖g x - g y‖ ≤ Ls * ‖x - y‖) (x₀ : E) :
    ∀ k, ‖localGD gi η x₀ k - centralGD g η x₀ k‖ ≤ ζ / Ls * ((1 + η * Ls) ^ k - 1) := by
  intro k
  induction k with
  | zero => simp [localGD, centralGD]
  | succ k ih =>
      set x := localGD gi η x₀ k with hx
      set y := centralGD g η x₀ k with hy
      have hstep : localGD gi η x₀ (k + 1) - centralGD g η x₀ (k + 1)
          = (x - y) - η • (gi x - g y) := by
        simp only [localGD, centralGD, ← hx, ← hy, smul_sub]
        abel
      have hgrad : ‖gi x - g y‖ ≤ ζ + Ls * ‖x - y‖ := by
        calc ‖gi x - g y‖ = ‖(gi x - g x) + (g x - g y)‖ := by congr 1; abel
          _ ≤ ‖gi x - g x‖ + ‖g x - g y‖ := norm_add_le _ _
          _ ≤ ζ + Ls * ‖x - y‖ := add_le_add (hdis x) (hsmooth x y)
      have hnorm : ‖localGD gi η x₀ (k + 1) - centralGD g η x₀ (k + 1)‖
          ≤ ‖x - y‖ + η * (ζ + Ls * ‖x - y‖) := by
        rw [hstep]
        calc ‖(x - y) - η • (gi x - g y)‖ ≤ ‖x - y‖ + ‖η • (gi x - g y)‖ := norm_sub_le _ _
          _ = ‖x - y‖ + η * ‖gi x - g y‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
          _ ≤ ‖x - y‖ + η * (ζ + Ls * ‖x - y‖) := by
              have := mul_le_mul_of_nonneg_left hgrad hη
              linarith
      have hpow : (0 : ℝ) ≤ (1 + η * Ls) ^ k - 1 := by
        have h1 : (1 : ℝ) ≤ (1 + η * Ls) ^ k := one_le_pow₀ (by nlinarith)
        linarith
      have hexpand : ζ / Ls * ((1 + η * Ls) ^ (k + 1) - 1)
          = ζ / Ls * ((1 + η * Ls) ^ k - 1) + η * (ζ + Ls * (ζ / Ls * ((1 + η * Ls) ^ k - 1))) := by
        field_simp
        ring
      have hmono : ‖x - y‖ + η * (ζ + Ls * ‖x - y‖)
          ≤ ζ / Ls * ((1 + η * Ls) ^ k - 1)
            + η * (ζ + Ls * (ζ / Ls * ((1 + η * Ls) ^ k - 1))) := by
        have hcoef : 0 ≤ 1 + η * Ls := by nlinarith
        nlinarith [ih, mul_nonneg hη hLs.le]
      calc ‖localGD gi η x₀ (k + 1) - centralGD g η x₀ (k + 1)‖
          ≤ ‖x - y‖ + η * (ζ + Ls * ‖x - y‖) := hnorm
        _ ≤ ζ / Ls * ((1 + η * Ls) ^ k - 1)
              + η * (ζ + Ls * (ζ / Ls * ((1 + η * Ls) ^ k - 1))) := hmono
        _ = ζ / Ls * ((1 + η * Ls) ^ (k + 1) - 1) := hexpand.symm

/-- In the usual local-SGD regime `η Ls τ ≤ 1`, the drift after `τ` local steps is at most
`3 η ζ τ`: linear in the number of local steps, and proportional to the gradient dissimilarity. -/
theorem localGD_drift_le_of_small_step {gi g : E → E} {η ζ Ls : ℝ} (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hLs : 0 < Ls) (hdis : ∀ x, ‖gi x - g x‖ ≤ ζ) (hsmooth : ∀ x y, ‖g x - g y‖ ≤ Ls * ‖x - y‖)
    (x₀ : E) {τ : ℕ} (hstep : η * Ls * τ ≤ 1) :
    ‖localGD gi η x₀ τ - centralGD g η x₀ τ‖ ≤ 3 * (η * ζ * τ) := by
  have hdrift := localGD_drift_le hη hLs hdis hsmooth x₀ τ
  have ha : 0 ≤ η * Ls := mul_nonneg hη hLs.le
  -- `(1 + a)^τ ≤ exp (a τ) ≤ e`, hence `(1+a)^τ - 1 ≤ (e - 1) a τ ≤ 3 a τ` when `a τ ≤ 1`
  have hbase : 1 + η * Ls ≤ Real.exp (η * Ls) := by
    have := Real.add_one_le_exp (η * Ls)
    linarith
  have hpow_le : (1 + η * Ls) ^ τ ≤ Real.exp (η * Ls * τ) := by
    calc (1 + η * Ls) ^ τ ≤ (Real.exp (η * Ls)) ^ τ :=
          pow_le_pow_left₀ (by nlinarith) hbase τ
      _ = Real.exp (η * Ls * τ) := by
          rw [← Real.exp_nat_mul]
          ring_nf
  have hexp_le : Real.exp (η * Ls * τ) - 1 ≤ 3 * (η * Ls * τ) := by
    have hx : 0 ≤ η * Ls * τ := by positivity
    have h1 : 1 - (η * Ls * τ) ≤ Real.exp (-(η * Ls * τ)) := by
      have := Real.add_one_le_exp (-(η * Ls * τ))
      linarith
    have hmul : Real.exp (η * Ls * τ) * Real.exp (-(η * Ls * τ)) = 1 := by
      rw [← Real.exp_add]
      simp
    have hpos := Real.exp_pos (η * Ls * τ)
    have h2 : Real.exp (η * Ls * τ) - 1 ≤ (η * Ls * τ) * Real.exp (η * Ls * τ) := by
      nlinarith [h1, hpos, hmul]
    have h3 : Real.exp (η * Ls * τ) ≤ Real.exp 1 := Real.exp_le_exp.2 hstep
    have he : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    nlinarith [h2, h3, he, hx]
  have hζLs : 0 ≤ ζ / Ls := div_nonneg hζ hLs.le
  calc ‖localGD gi η x₀ τ - centralGD g η x₀ τ‖ ≤ ζ / Ls * ((1 + η * Ls) ^ τ - 1) := hdrift
    _ ≤ ζ / Ls * (3 * (η * Ls * τ)) := by
        have : (1 + η * Ls) ^ τ - 1 ≤ 3 * (η * Ls * τ) := by linarith [hpow_le, hexp_le]
        exact mul_le_mul_of_nonneg_left this hζLs
    _ = 3 * (η * ζ * τ) := by field_simp

/-- **What drift costs in accuracy.**  If the loss is `L`-Lipschitz in the parameters (in the norm
of the parameter space), the population risk of the drifted local model exceeds that of the
centralized model by at most `L` times the drift. -/
theorem popRisk_localGD_le (R : E → ℝ) {L : ℝ} (hL : ∀ x y, |R x - R y| ≤ L * ‖x - y‖)
    {gi g : E → E} {η ζ Ls : ℝ} (hη : 0 ≤ η) (hLs : 0 < Ls)
    (hdis : ∀ x, ‖gi x - g x‖ ≤ ζ) (hsmooth : ∀ x y, ‖g x - g y‖ ≤ Ls * ‖x - y‖)
    (x₀ : E) (k : ℕ) (hL0 : 0 ≤ L) :
    R (localGD gi η x₀ k) ≤ R (centralGD g η x₀ k) + L * (ζ / Ls * ((1 + η * Ls) ^ k - 1)) := by
  have hdrift := localGD_drift_le hη hLs hdis hsmooth x₀ k
  have := (abs_le.1 (hL (localGD gi η x₀ k) (centralGD g η x₀ k))).2
  have hmul : L * ‖localGD gi η x₀ k - centralGD g η x₀ k‖
      ≤ L * (ζ / Ls * ((1 + η * Ls) ^ k - 1)) := mul_le_mul_of_nonneg_left hdrift hL0
  linarith

end QML
