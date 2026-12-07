import RequestProject.QML.ShotNoise

/-!
# The shot-noise privacy parameter is exact

`QML.DP.isDP_shotMechanism` shows that releasing the raw `N`-shot count is
`N log(1 + Δ/μ)`-differentially private when the single-shot probability stays in `[μ, 1-μ]` and
moves by at most `Δ` between neighbouring data sets.  This file proves that this constant cannot be
improved, and computes the exact constant for the federated averaged estimator.

* `binomProb_top` : all `N` shots give `+1` with probability `p ^ N`.
* `not_isDP_shotMechanism_of_lt` : if some pair of neighbours realises the extreme values
  `μ` and `μ + Δ`, the shot mechanism is **not** `ε'`-DP for any `ε' < N log(1 + Δ/μ)`.
* `shotMechanism_privacy_exact` : for every admissible `(N, μ, Δ)` there is a data model meeting all
  hypotheses of `isDP_shotMechanism` whose best privacy parameter is exactly `N log(1 + Δ/μ)`.
* `shotNoise_federated_exact_upper` : for the federated averaged estimator the probability floor
  forces the per-record sensitivity down to `(1 - 2μ)/n`, so the release is
  `N log(1 + (1 - 2μ)/(μ n))`-DP (no bound on the observable is needed).
* `shotNoise_federated_exact` : that constant is attained, so it is the exact privacy parameter of
  the federated shot release.
-/

namespace QML

namespace DP

open Finset

variable {Z : Type*}

/-- The probability that all `N` shots return `+1`. -/
lemma binomProb_top (N : ℕ) (p : ℝ) : binomProb N p N = p ^ N := by
  simp [binomProb]

/-- **Converse to shot-noise privacy.**  If two neighbouring data sets give single-shot
probabilities `μ` and `μ + Δ`, the `N`-shot release is not `ε'`-DP for any
`ε' < N log(1 + Δ/μ)`: the outcome "all shots `+1`" has likelihood ratio exactly `(1 + Δ/μ)^N`. -/
theorem not_isDP_shotMechanism_of_lt {n : ℕ} (N : ℕ) (pfun : (Fin n → Z) → ℝ)
    (hp0 : ∀ S, 0 ≤ pfun S) (hp1 : ∀ S, pfun S ≤ 1) {μ Δ ε' : ℝ} (hμ : 0 < μ) (hΔ : 0 ≤ Δ)
    {S S' : Fin n → Z} (hnb : Neighbouring S S') (hS : pfun S = μ + Δ) (hS' : pfun S' = μ)
    (hε' : ε' < (N : ℝ) * Real.log (1 + Δ / μ)) :
    ¬ IsDP (shotMechanism N pfun hp0 hp1) ε' := by
  intro hA
  have h := hA S S' hnb (Fin.last N)
  change binomProb N (pfun S) (Fin.last N : ℕ) ≤
    Real.exp ε' * binomProb N (pfun S') (Fin.last N : ℕ) at h
  rw [Fin.val_last, binomProb_top, binomProb_top, hS, hS'] at h
  have hr0 : 0 < 1 + Δ / μ := by positivity
  have hexp : Real.exp ((N : ℝ) * Real.log (1 + Δ / μ)) = (1 + Δ / μ) ^ N := by
    rw [Real.exp_nat_mul, Real.exp_log hr0]
  have hfac : μ + Δ = (1 + Δ / μ) * μ := by field_simp
  rw [hfac, mul_pow, ← hexp] at h
  have hμN : 0 < μ ^ N := pow_pos hμ N
  have hlt : Real.exp ε' < Real.exp ((N : ℝ) * Real.log (1 + Δ / μ)) := Real.exp_lt_exp.2 hε'
  nlinarith

/-- **The shot-noise privacy parameter `N log(1 + Δ/μ)` is exact.**  For every probability floor
`μ > 0` and sensitivity `Δ ≥ 0` with `μ + Δ ≤ 1 - μ`, and every number of records `n ≥ 1`, there is
a data model satisfying every hypothesis of `isDP_shotMechanism` for which the `N`-shot release is
`N log(1 + Δ/μ)`-DP and is not `ε'`-DP for any smaller `ε'`. -/
theorem shotMechanism_privacy_exact {n : ℕ} (hn : 0 < n) (N : ℕ) {μ Δ : ℝ} (hμ : 0 < μ)
    (hΔ : 0 ≤ Δ) (hfit : μ + Δ ≤ 1 - μ) :
    ∃ (pfun : (Fin n → Bool) → ℝ) (hp0 : ∀ S, 0 ≤ pfun S) (hp1 : ∀ S, pfun S ≤ 1),
      (∀ S, μ ≤ pfun S) ∧ (∀ S, pfun S ≤ 1 - μ) ∧
      (∀ S S' : Fin n → Bool, Neighbouring S S' → |pfun S - pfun S'| ≤ Δ) ∧
      IsDP (shotMechanism N pfun hp0 hp1) ((N : ℝ) * Real.log (1 + Δ / μ)) ∧
      ∀ ε', ε' < (N : ℝ) * Real.log (1 + Δ / μ) → ¬ IsDP (shotMechanism N pfun hp0 hp1) ε' := by
  set i₀ : Fin n := ⟨0, hn⟩
  let pfun : (Fin n → Bool) → ℝ := fun S => if S i₀ then μ + Δ else μ
  have hlow : ∀ S, μ ≤ pfun S := fun S => by
    by_cases h : S i₀ <;> simp [pfun, h, hΔ]
  have hhigh : ∀ S, pfun S ≤ 1 - μ := fun S => by
    by_cases h : S i₀ <;> simp [pfun, h] <;> linarith
  have hp0 : ∀ S, 0 ≤ pfun S := fun S => hμ.le.trans (hlow S)
  have hp1 : ∀ S, pfun S ≤ 1 := fun S => (hhigh S).trans (by linarith)
  have hsens : ∀ S S' : Fin n → Bool, Neighbouring S S' → |pfun S - pfun S'| ≤ Δ := by
    intro S S' _
    by_cases h : S i₀ <;> by_cases h' : S' i₀ <;> simp [pfun, h, h', abs_of_nonneg hΔ, hΔ]
  refine ⟨pfun, hp0, hp1, hlow, hhigh, hsens,
    isDP_shotMechanism N pfun hp0 hp1 hμ hΔ hlow hhigh hsens, fun ε' hε' => ?_⟩
  refine not_isDP_shotMechanism_of_lt N pfun hp0 hp1 hμ hΔ
    (S := fun _ => true) (S' := Function.update (fun _ => true) i₀ false)
    (neighbouring_update _ i₀ false).symm (by simp [pfun]) (by simp [pfun]) hε'

/-- The averaged estimator on a constant data set is `(1 + f z)/2`. -/
private lemma avg_const {n : ℕ} (hn : 0 < n) (f : Z → ℝ) (z : Z) :
    (1 + (n : ℝ)⁻¹ * ∑ _i : Fin n, f z) / 2 = (1 + f z) / 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn']

/-- **Sharp shot-noise privacy of the federated estimator.**  If the single-shot probability
`(1 + mean f)/2` of the averaged observable stays in `[μ, 1-μ]` for every data set, then each
per-record value `f z` lies in `[2μ - 1, 1 - 2μ]`, so one record moves the probability by at most
`(1 - 2μ)/n`, and the raw `N`-shot count is `N log(1 + (1 - 2μ)/(μ n))`-DP. -/
theorem shotNoise_federated_exact_upper {n : ℕ} (hn : 0 < n) (N : ℕ) (f : Z → ℝ) {μ : ℝ}
    (hμ : 0 < μ) (pfun : (Fin n → Z) → ℝ)
    (hpdef : ∀ S, pfun S = (1 + (n : ℝ)⁻¹ * ∑ i, f (S i)) / 2)
    (hp0 : ∀ S, 0 ≤ pfun S) (hp1 : ∀ S, pfun S ≤ 1)
    (hlow : ∀ S, μ ≤ pfun S) (hhigh : ∀ S, pfun S ≤ 1 - μ) :
    IsDP (shotMechanism N pfun hp0 hp1)
      ((N : ℝ) * Real.log (1 + ((1 - 2 * μ) / n) / μ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases isEmpty_or_nonempty Z with hZ | ⟨⟨z₀⟩⟩
  · intro S
    exact (hZ.false (S ⟨0, hn⟩)).elim
  have hfrange : ∀ z, 2 * μ - 1 ≤ f z ∧ f z ≤ 1 - 2 * μ := fun z => by
    have h1 := hlow (fun _ => z)
    have h2 := hhigh (fun _ => z)
    rw [hpdef, avg_const hn] at h1 h2
    constructor <;> linarith
  have hμhalf : 2 * μ ≤ 1 := by
    linarith [(hfrange z₀).1, (hfrange z₀).2]
  refine isDP_shotMechanism N pfun hp0 hp1 hμ (div_nonneg (by linarith) hn'.le) hlow hhigh ?_
  intro S S' hnb
  obtain ⟨i₀, hi₀⟩ := hnb
  have hsum : ∑ i, f (S i) - ∑ i, f (S' i) = f (S i₀) - f (S' i₀) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_single i₀ (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ i₀) h)
    rw [hi₀ i hi, sub_self]
  have heq : pfun S - pfun S' = (f (S i₀) - f (S' i₀)) / (2 * n) := by
    rw [hpdef, hpdef]
    field_simp
    linear_combination hsum
  rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n), div_le_div_iff₀ (by positivity)
    hn']
  have hd : |f (S i₀) - f (S' i₀)| ≤ 2 * (1 - 2 * μ) := by
    rw [abs_le]
    constructor <;> linarith [(hfrange (S i₀)).1, (hfrange (S i₀)).2, (hfrange (S' i₀)).1,
      (hfrange (S' i₀)).2]
  nlinarith

/-- **The federated shot-noise privacy parameter is exact.**  For `0 < μ ≤ 1/2` and `n ≥ 1` records,
the observable `f true = 1 - 2μ`, `f false = 2μ - 1` satisfies the probability floor, and its
averaged `N`-shot release is not `ε'`-DP for any `ε' < N log(1 + (1 - 2μ)/(μ n))`.  Together with
`shotNoise_federated_exact_upper`, `N log(1 + (1 - 2μ)/(μ n))` is the exact worst-case privacy
parameter of reporting the shot count of a federated average. -/
theorem shotNoise_federated_exact {n : ℕ} (hn : 0 < n) (N : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (hμhalf : μ ≤ 1 / 2) :
    ∃ (f : Bool → ℝ) (pfun : (Fin n → Bool) → ℝ)
      (_ : ∀ S, pfun S = (1 + (n : ℝ)⁻¹ * ∑ i, f (S i)) / 2)
      (hp0 : ∀ S, 0 ≤ pfun S) (hp1 : ∀ S, pfun S ≤ 1),
      (∀ S, μ ≤ pfun S) ∧ (∀ S, pfun S ≤ 1 - μ) ∧
      ∀ ε', ε' < (N : ℝ) * Real.log (1 + ((1 - 2 * μ) / n) / μ) →
        ¬ IsDP (shotMechanism N pfun hp0 hp1) ε' := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set f : Bool → ℝ := fun b => if b then 1 - 2 * μ else 2 * μ - 1 with hf
  set pfun : (Fin n → Bool) → ℝ := fun S => (1 + (n : ℝ)⁻¹ * ∑ i, f (S i)) / 2 with hpfun
  have hfr : ∀ b, 2 * μ - 1 ≤ f b ∧ f b ≤ 1 - 2 * μ := fun b => by
    cases b <;> simp [hf] <;> linarith
  have hsum_lo : ∀ S : Fin n → Bool, (n : ℝ) * (2 * μ - 1) ≤ ∑ i, f (S i) := fun S => by
    have := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin n)) (fun i => f (S i))
      (2 * μ - 1) (fun i _ => (hfr (S i)).1)
    simpa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
  have hsum_hi : ∀ S : Fin n → Bool, ∑ i, f (S i) ≤ (n : ℝ) * (1 - 2 * μ) := fun S => by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n)) (fun i => f (S i))
      (1 - 2 * μ) (fun i _ => (hfr (S i)).2)
    simpa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
  have hlow : ∀ S, μ ≤ pfun S := fun S => by
    have h := hsum_lo S
    simp only [hpfun]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : (2 * μ - 1) ≤ (n : ℝ)⁻¹ * ∑ i, f (S i) := by
      rw [inv_mul_eq_div, le_div_iff₀ hn']; linarith
    linarith
  have hhigh : ∀ S, pfun S ≤ 1 - μ := fun S => by
    have h := hsum_hi S
    simp only [hpfun]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : (n : ℝ)⁻¹ * ∑ i, f (S i) ≤ 1 - 2 * μ := by
      rw [inv_mul_eq_div, div_le_iff₀ hn']; linarith
    linarith
  have hp0 : ∀ S, 0 ≤ pfun S := fun S => hμ.le.trans (hlow S)
  have hp1 : ∀ S, pfun S ≤ 1 := fun S => (hhigh S).trans (by linarith)
  refine ⟨f, pfun, fun S => rfl, hp0, hp1, hlow, hhigh, fun ε' hε' => ?_⟩
  set i₀ : Fin n := ⟨0, hn⟩
  set S' : Fin n → Bool := fun _ => false
  set S : Fin n → Bool := Function.update S' i₀ true
  have hS' : pfun S' = μ := by
    simp only [hpfun, S', hf, Bool.false_eq_true, if_false, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hsumS : ∑ i, f (S i) = ∑ i, f (S' i) + (f true - f false) := by
    have h := Finset.sum_update_of_mem (Finset.mem_univ i₀) (fun i => f (S' i)) (f true)
    have h2 : ∑ i, f (S i) = ∑ i, Function.update (fun i => f (S' i)) i₀ (f true) i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = i₀
      · subst hi; simp [S]
      · simp [S, Function.update_of_ne hi]
    rw [h2, h, Finset.sum_eq_add_sum_diff_singleton (Finset.mem_univ i₀) (fun i => f (S' i))]
    simp only [S']
    ring
  have hS : pfun S = μ + (1 - 2 * μ) / n := by
    have e1 : pfun S = (1 + (n : ℝ)⁻¹ * ∑ i, f (S i)) / 2 := rfl
    have e2 : pfun S' = (1 + (n : ℝ)⁻¹ * ∑ i, f (S' i)) / 2 := rfl
    have hdiff : f true - f false = 2 * (1 - 2 * μ) := by simp [hf]; ring
    rw [e1, hsumS, hdiff, mul_add, ← add_assoc, add_div, ← e2, hS']
    field_simp
  exact not_isDP_shotMechanism_of_lt N pfun hp0 hp1 hμ
    (by have : (0 : ℝ) ≤ 1 - 2 * μ := by linarith
        positivity)
    (neighbouring_update S' i₀ true) hS hS' hε'

end DP

end QML
