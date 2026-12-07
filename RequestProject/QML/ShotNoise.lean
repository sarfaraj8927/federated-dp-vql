import RequestProject.QML.ApproxDP

/-!
# Measurement shot noise as an intrinsic privacy resource

A quantum device never returns an expectation value: it returns `N` samples of a `±1` outcome, and
the released statistic is the resulting count, which is `Binomial(N, p)` with
`p = (1 + ⟨O⟩)/2`.  Finite sampling is therefore a randomization of the released statistic that
happens *for free*, with no artificial noise added — a mechanism with no classical analogue, since
a classical party can always report its statistic exactly.

This file quantifies the privacy that finite sampling already provides.

* `binomDist` : the distribution of the number of `+1` outcomes in `N` shots.
* `isDP_shotMechanism` : if neighbouring data sets shift the single-shot probability by at most
  `Δ`, and the probability stays in `[μ, 1-μ]`, then reporting the raw `N`-shot count is
  `N * log (1 + Δ/μ)`-differentially private.
* `isDP_shotMechanism_le` : hence `ε_shot ≤ N Δ / μ`.
* `shotNoise_free_privacy` : consequently, if the shot budget satisfies `N ≤ ε μ / Δ`, the
  device is already `ε`-differentially private and **no artificial noise is needed at all**.
* `avgExpectation_sensitivity` : for the federated estimator of `⟨O⟩` averaged over `n` records
  with `‖O‖ ≤ 1`, the per-record sensitivity of the single-shot probability is `Δ = 1/n`; so
  `N` shots come with `ε_shot ≤ N/(μ n)` for free, and the free-privacy regime is `N ≲ ε μ n`.
-/

namespace QML

namespace DP

open Finset FinDist

variable {Z : Type*}

/-! ### The binomial distribution of an `N`-shot measurement -/

/-- The probability of seeing `k` outcomes `+1` in `N` independent shots, each `+1` with
probability `p`. -/
noncomputable def binomProb (N : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)

lemma binomProb_nonneg {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ binomProb N p k := by
  have : (0:ℝ) ≤ 1 - p := by linarith
  unfold binomProb
  positivity

lemma sum_binomProb (N : ℕ) (p : ℝ) :
    ∑ k : Fin (N + 1), binomProb N p (k : ℕ) = 1 := by
  have hps : p + (1 - p) = 1 := by ring
  have h := add_pow p (1 - p) N
  rw [hps, one_pow] at h
  rw [Fin.sum_univ_eq_sum_range (fun k => binomProb N p k) (N + 1)]
  refine Eq.trans ?_ h.symm
  exact Finset.sum_congr rfl fun k _ => by unfold binomProb; ring

/-- Monotonicity of the privacy parameter. -/
lemma IsDP.mono {n : ℕ} {Ω : Type*} [Fintype Ω] {A : (Fin n → Z) → FinDist Ω} {ε ε' : ℝ}
    (hA : IsDP A ε) (h : ε ≤ ε') : IsDP A ε' := by
  intro S S' hnb o
  refine (hA S S' hnb o).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h) ((A S').prob_nonneg o)

/-- The `N`-shot measurement outcome distribution. -/
noncomputable def binomDist (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    FinDist (Fin (N + 1)) where
  prob k := binomProb N p (k : ℕ)
  prob_nonneg _ := binomProb_nonneg hp0 hp1 _
  prob_sum := sum_binomProb N p

/-- **The shot-noise mechanism**: the device runs `N` shots of a `±1` observable whose `+1`
probability is `pfun S`, and reports the raw count. -/
noncomputable def shotMechanism {n : ℕ} (N : ℕ) (pfun : (Fin n → Z) → ℝ)
    (hp0 : ∀ S, 0 ≤ pfun S) (hp1 : ∀ S, pfun S ≤ 1) :
    (Fin n → Z) → FinDist (Fin (N + 1)) := fun S => binomDist N (pfun S) (hp0 S) (hp1 S)

/-- An elementary inequality: if `x ≥ μ > 0` and `Δ ≥ 0` then `Δ ≤ x * (Δ/μ)`. -/
private lemma le_mul_div_of_le {x μ Δ : ℝ} (hμ : 0 < μ) (hΔ : 0 ≤ Δ) (hx : μ ≤ x) :
    Δ ≤ x * (Δ / μ) := by
  have hid : x * (Δ / μ) = Δ * x / μ := by ring
  rw [hid, le_div_iff₀ hμ]
  nlinarith

/-- **Finite sampling is a differentially private mechanism.**

If the single-shot probability of the reported observable lies in `[μ, 1-μ]` and has per-record
sensitivity `Δ`, then reporting the outcome of `N` shots is `N log(1 + Δ/μ)`-differentially
private, with no noise added by hand. -/
theorem isDP_shotMechanism {n : ℕ} (N : ℕ) (pfun : (Fin n → Z) → ℝ)
    (hp0 : ∀ S, 0 ≤ pfun S) (hp1 : ∀ S, pfun S ≤ 1) {μ Δ : ℝ} (hμ : 0 < μ) (hΔ : 0 ≤ Δ)
    (hlow : ∀ S, μ ≤ pfun S) (hhigh : ∀ S, pfun S ≤ 1 - μ)
    (hsens : ∀ S S' : Fin n → Z, Neighbouring S S' → |pfun S - pfun S'| ≤ Δ) :
    IsDP (shotMechanism N pfun hp0 hp1) ((N : ℝ) * Real.log (1 + Δ / μ)) := by
  intro S S' hnb k
  set p := pfun S with hp
  set q := pfun S' with hq
  set r : ℝ := 1 + Δ / μ with hr
  have hdivnn : 0 ≤ Δ / μ := by positivity
  have hr1 : 1 ≤ r := by rw [hr]; linarith
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hqlow : μ ≤ q := hlow S'
  have hqhigh : q ≤ 1 - μ := hhigh S'
  have hdiff := abs_le.1 (hsens S S' hnb)
  have hp0' : 0 ≤ p := hp0 S
  have hp1' : p ≤ 1 := hp1 S
  have hq0 : 0 ≤ q := hp0 S'
  have hq1 : q ≤ 1 := hp1 S'
  have hq1' : (0 : ℝ) ≤ 1 - q := by linarith
  have hpq : p ≤ r * q := by
    have h1 : Δ ≤ q * (Δ / μ) := le_mul_div_of_le hμ hΔ hqlow
    have h2 : r * q = q + q * (Δ / μ) := by rw [hr]; ring
    linarith [hdiff.2]
  have hpq' : 1 - p ≤ r * (1 - q) := by
    have h1 : Δ ≤ (1 - q) * (Δ / μ) := le_mul_div_of_le hμ hΔ (by linarith)
    have h2 : r * (1 - q) = (1 - q) + (1 - q) * (Δ / μ) := by rw [hr]; ring
    linarith [hdiff.1]
  have hkN : (k : ℕ) ≤ N := Nat.lt_succ_iff.1 k.isLt
  have hexp : Real.exp ((N : ℝ) * Real.log r) = r ^ N := by
    rw [Real.exp_nat_mul, Real.exp_log hr0]
  show binomProb N p (k : ℕ) ≤ Real.exp ((N : ℝ) * Real.log r) * binomProb N q (k : ℕ)
  rw [hexp]
  have h1 : p ^ (k : ℕ) ≤ r ^ (k : ℕ) * q ^ (k : ℕ) := by
    calc p ^ (k : ℕ) ≤ (r * q) ^ (k : ℕ) := pow_le_pow_left₀ hp0' hpq _
      _ = r ^ (k : ℕ) * q ^ (k : ℕ) := mul_pow _ _ _
  have h2 : (1 - p) ^ (N - (k : ℕ)) ≤ r ^ (N - (k : ℕ)) * (1 - q) ^ (N - (k : ℕ)) := by
    calc (1 - p) ^ (N - (k : ℕ)) ≤ (r * (1 - q)) ^ (N - (k : ℕ)) :=
          pow_le_pow_left₀ (by linarith) hpq' _
      _ = r ^ (N - (k : ℕ)) * (1 - q) ^ (N - (k : ℕ)) := mul_pow _ _ _
  have hrpow : r ^ (k : ℕ) * r ^ (N - (k : ℕ)) = r ^ N := by
    rw [← pow_add]
    congr 1
    omega
  have hchoose : (0 : ℝ) ≤ (N.choose (k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnn1 : (0 : ℝ) ≤ q ^ (k : ℕ) := pow_nonneg hq0 _
  have hnn2 : (0 : ℝ) ≤ (1 - q) ^ (N - (k : ℕ)) := pow_nonneg hq1' _
  have hnnp2 : (0 : ℝ) ≤ (1 - p) ^ (N - (k : ℕ)) := pow_nonneg (by linarith) _
  have hnnr : (0 : ℝ) ≤ r ^ (k : ℕ) * q ^ (k : ℕ) := mul_nonneg (pow_nonneg hr0.le _) hnn1
  have hmain : p ^ (k : ℕ) * (1 - p) ^ (N - (k : ℕ))
      ≤ r ^ N * (q ^ (k : ℕ) * (1 - q) ^ (N - (k : ℕ))) := by
    calc p ^ (k : ℕ) * (1 - p) ^ (N - (k : ℕ))
        ≤ (r ^ (k : ℕ) * q ^ (k : ℕ)) * (r ^ (N - (k : ℕ)) * (1 - q) ^ (N - (k : ℕ))) :=
          mul_le_mul h1 h2 hnnp2 hnnr
      _ = (r ^ (k : ℕ) * r ^ (N - (k : ℕ))) * (q ^ (k : ℕ) * (1 - q) ^ (N - (k : ℕ))) := by ring
      _ = r ^ N * (q ^ (k : ℕ) * (1 - q) ^ (N - (k : ℕ))) := by rw [hrpow]
  unfold binomProb
  nlinarith [hmain, hchoose, mul_nonneg hnn1 hnn2]

/-- The privacy parameter provided by shot noise is at most `N Δ / μ`. -/
theorem isDP_shotMechanism_le {n : ℕ} (N : ℕ) (pfun : (Fin n → Z) → ℝ)
    (hp0 : ∀ S, 0 ≤ pfun S) (hp1 : ∀ S, pfun S ≤ 1) {μ Δ : ℝ} (hμ : 0 < μ) (hΔ : 0 ≤ Δ)
    (hlow : ∀ S, μ ≤ pfun S) (hhigh : ∀ S, pfun S ≤ 1 - μ)
    (hsens : ∀ S S' : Fin n → Z, Neighbouring S S' → |pfun S - pfun S'| ≤ Δ) :
    IsDP (shotMechanism N pfun hp0 hp1) ((N : ℝ) * Δ / μ) := by
  refine (isDP_shotMechanism N pfun hp0 hp1 hμ hΔ hlow hhigh hsens).mono ?_
  have hlog : Real.log (1 + Δ / μ) ≤ Δ / μ := by
    have h := Real.log_le_sub_one_of_pos (x := 1 + Δ / μ) (by positivity)
    linarith
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  calc (N : ℝ) * Real.log (1 + Δ / μ) ≤ (N : ℝ) * (Δ / μ) :=
        mul_le_mul_of_nonneg_left hlog hN
    _ = (N : ℝ) * Δ / μ := by ring

/-- **Privacy for free.**  If the shot budget satisfies `N ≤ ε μ / Δ`, the measurement record of
the quantum device is already `ε`-differentially private: no artificial noise is required. -/
theorem shotNoise_free_privacy {n : ℕ} (N : ℕ) (pfun : (Fin n → Z) → ℝ)
    (hp0 : ∀ S, 0 ≤ pfun S) (hp1 : ∀ S, pfun S ≤ 1) {μ Δ ε : ℝ} (hμ : 0 < μ) (hΔ : 0 ≤ Δ)
    (hlow : ∀ S, μ ≤ pfun S) (hhigh : ∀ S, pfun S ≤ 1 - μ)
    (hsens : ∀ S S' : Fin n → Z, Neighbouring S S' → |pfun S - pfun S'| ≤ Δ)
    (hN : (N : ℝ) * Δ ≤ ε * μ) :
    IsDP (shotMechanism N pfun hp0 hp1) ε := by
  refine (isDP_shotMechanism_le N pfun hp0 hp1 hμ hΔ hlow hhigh hsens).mono ?_
  rw [div_le_iff₀ hμ]
  linarith

/-- **Per-record sensitivity of the measured probability.**  The federated estimator of `⟨O⟩` is
the average over the `n` records of the per-record expectation `f z ∈ [-1, 1]` (an observable of
norm at most one), and the corresponding single-shot `+1` probability is `(1 + mean)/2`.  Changing
one record moves it by at most `1/n`. -/
lemma avgExpectation_sensitivity {n : ℕ} (hn : 0 < n) (f : Z → ℝ) (hf : ∀ z, |f z| ≤ 1)
    {S S' : Fin n → Z} (h : Neighbouring S S') :
    |(1 + (n : ℝ)⁻¹ * ∑ i, f (S i)) / 2 - (1 + (n : ℝ)⁻¹ * ∑ i, f (S' i)) / 2| ≤ 1 / n := by
  obtain ⟨i₀, hi₀⟩ := h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : ∑ i, f (S i) - ∑ i, f (S' i) = f (S i₀) - f (S' i₀) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_single i₀ (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ i₀) h)
    rw [hi₀ i hi, sub_self]
  have heq : (1 + (n : ℝ)⁻¹ * ∑ i, f (S i)) / 2 - (1 + (n : ℝ)⁻¹ * ∑ i, f (S' i)) / 2
      = (n : ℝ)⁻¹ * (f (S i₀) - f (S' i₀)) / 2 := by
    rw [← hsum]; ring
  rw [heq]
  have hb : |f (S i₀) - f (S' i₀)| ≤ 2 := by
    calc |f (S i₀) - f (S' i₀)| ≤ |f (S i₀)| + |f (S' i₀)| := abs_sub _ _
      _ ≤ 2 := by linarith [hf (S i₀), hf (S' i₀)]
  have habs : |(n : ℝ)⁻¹ * (f (S i₀) - f (S' i₀)) / 2|
      = (n : ℝ)⁻¹ * |f (S i₀) - f (S' i₀)| / 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹),
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ (2:ℝ))]
  rw [habs]
  have h1 : (n : ℝ)⁻¹ * |f (S i₀) - f (S' i₀)| / 2 ≤ (n : ℝ)⁻¹ * 2 / 2 := by
    gcongr
  calc (n : ℝ)⁻¹ * |f (S i₀) - f (S' i₀)| / 2 ≤ (n : ℝ)⁻¹ * 2 / 2 := h1
    _ = 1 / n := by field_simp

/-- **The shot-noise privacy budget of a federated quantum estimator.**  Combining the previous
two results: reporting the `N`-shot count of the averaged observable is `N/(μ n)`-differentially
private for free, so the free-privacy regime is `N ≤ ε μ n`. -/
theorem shotNoise_free_privacy_federated {n : ℕ} (hn : 0 < n) (N : ℕ) (f : Z → ℝ)
    (hf : ∀ z, |f z| ≤ 1) {μ ε : ℝ} (hμ : 0 < μ)
    (pfun : (Fin n → Z) → ℝ) (hpdef : ∀ S, pfun S = (1 + (n : ℝ)⁻¹ * ∑ i, f (S i)) / 2)
    (hp0 : ∀ S, 0 ≤ pfun S) (hp1 : ∀ S, pfun S ≤ 1)
    (hlow : ∀ S, μ ≤ pfun S) (hhigh : ∀ S, pfun S ≤ 1 - μ)
    (hN : (N : ℝ) ≤ ε * μ * n) :
    IsDP (shotMechanism N pfun hp0 hp1) ε := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine shotNoise_free_privacy (Δ := 1 / n) N pfun hp0 hp1 hμ (by positivity) hlow hhigh ?_ ?_
  · intro S S' hnb
    rw [hpdef S, hpdef S']
    exact avgExpectation_sensitivity hn f hf hnb
  · rw [mul_one_div, div_le_iff₀ hn']
    linarith

end DP

end QML
