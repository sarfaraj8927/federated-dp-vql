import RequestProject.QML.ShotNoise
import RequestProject.QML.Composition
import RequestProject.QML.PrivateMinimax

set_option maxHeartbeats 2000000

/-!
# The shot budget: privacy as a function of the total shot count

`ShotNoise.lean` proves that one `N`-shot release is `N log (1 + Δ/μ)`-DP, and
`Composition.lean` proves adaptive composition.  This file puts the two together
in the form the manuscript uses (`docs/SHOT_NOISE_ONLY.md`):

* `QML.DP.isDP_shotAdaptive` — `K` adaptive releases of `N` shots each, with
  per-release sensitivity `Δ`, are `K N log (1 + Δ/μ)`-DP: the budget depends
  on the total shot count `S = K N` alone;
* `QML.shot_budget_le` — the free-privacy sufficient condition in shots:
  `S ≤ ε μ n` (at federated sensitivity `Δ = 1/n`) implies total budget `≤ ε`;
* `QML.shot_lower_bound_explicit` — substituting the shot budget into the
  minimax lower bound: every learner whose privacy budget is `S` shots suffers
  excess risk at least `T μ / (8 S)`, independent of `n`;
* `QML.shot_budget_paper_gt_one` — the wall at paper scale: 8000 single-shot
  releases at `n = 10⁴`, `μ = 1/4` already exceed budget 1 (the allowance is
  0.31 shots per release).
-/

namespace QML

/-- The per-shot privacy loss at federated sensitivity `Δ = 1/n`:
`L = log (1 + 1/(μ n))`. -/
noncomputable def shotL (μ : ℝ) (n : ℕ) : ℝ := Real.log (1 + 1 / (μ * n))

lemma shotL_nonneg {μ : ℝ} {n : ℕ} (hμ : 0 < μ) (hn : 0 < n) : 0 ≤ shotL μ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (0 : ℝ) ≤ 1 / (μ * n) := by positivity
  exact Real.log_nonneg (by linarith)

lemma shotL_le_div {μ : ℝ} {n : ℕ} (hμ : 0 < μ) (hn : 0 < n) :
    shotL μ n ≤ 1 / (μ * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.log_le_sub_one_of_pos (x := 1 + 1 / (μ * n)) (by positivity)
  have heq : (1 + 1 / (μ * n)) - 1 = 1 / (μ * n) := by ring
  rw [heq] at h
  exact h

lemma shotL_mul_le {μ : ℝ} {n : ℕ} (hμ : 0 < μ) (hn : 0 < n) :
    μ * ((n : ℝ) * shotL μ n) ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := shotL_le_div hμ hn
  have h2 := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ μ * n by positivity)
  have heq : (μ * n) * (1 / (μ * n)) = 1 :=
    mul_one_div_cancel (by positivity : μ * (n : ℝ) ≠ 0)
  rw [heq] at h2
  calc μ * ((n : ℝ) * shotL μ n) = (μ * n) * shotL μ n := by ring
    _ ≤ 1 := h2

lemma shotL_ge {μ : ℝ} {n : ℕ} (hμ : 0 < μ) (hn : 0 < n) :
    1 / (μ * n + 1) ≤ shotL μ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set x : ℝ := 1 / (μ * n) with hx
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have h := Real.log_le_sub_one_of_pos (x := (1 + x)⁻¹) (by positivity)
  rw [Real.log_inv] at h
  have heq : x / (1 + x) = -((1 + x)⁻¹ - 1) := by
    field_simp
    ring
  have hfrac : x / (1 + x) = 1 / (μ * n + 1) := by
    rw [hx]
    field_simp
  have hlog : shotL μ n = Real.log (1 + x) := rfl
  rw [hlog, ← hfrac, heq]
  linarith

/-- **Free-privacy sufficient condition in shots.**  If the total shot budget
`S = M N` satisfies `S ≤ ε μ n`, the composed budget over `M` releases of `N`
shots at federated sensitivity is at most `ε`. -/
lemma shot_budget_le {μ ε : ℝ} {n M N : ℕ} (hμ : 0 < μ) (hn : 0 < n)
    (hMN : (M : ℝ) * N ≤ ε * μ * n) :
    ((M : ℝ) * N) * shotL μ n ≤ ε := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < μ * n := mul_pos hμ hn'
  have h1 : ((M : ℝ) * N) * shotL μ n ≤ ((M : ℝ) * N) * (1 / (μ * n)) :=
    mul_le_mul_of_nonneg_left (shotL_le_div hμ hn) (by positivity)
  have h2 : ((M : ℝ) * N) * (1 / (μ * n)) ≤ ε := by
    rw [mul_one_div, div_le_iff₀ hpos]
    calc (M : ℝ) * N ≤ ε * μ * n := hMN
      _ = ε * (μ * n) := by ring
  exact le_trans h1 h2

/-- Client-level form: one release per party, `M = m` parties. -/
lemma shot_budget_client_le {μ ε : ℝ} {n m N : ℕ} (hμ : 0 < μ) (hn : 0 < n)
    (hMN : (m : ℝ) * N ≤ ε * μ * n) :
    ((m : ℝ) * N) * shotL μ n ≤ ε :=
  shot_budget_le hμ hn hMN

namespace DP

variable {Z : Type*} {n : ℕ}

/-- One adaptive round of shot releases: at round `k`, given the history of
counts released so far, release the `N`-shot count of the query `pfun k h`. -/
noncomputable def shotAdaptiveRound (N : ℕ)
    (pfun : ∀ k : ℕ, (Fin k → Fin (N + 1)) → (Fin n → Z) → ℝ)
    (hp0 : ∀ k h S, 0 ≤ pfun k h S) (hp1 : ∀ k h S, pfun k h S ≤ 1) :
    ∀ k : ℕ, (Fin k → Fin (N + 1)) → (Fin n → Z) → FinDist (Fin (N + 1)) :=
  fun k h S => shotMechanism N (pfun k h) (hp0 k h) (hp1 k h) S

/-- **The shot budget depends on the total shot count alone.**  `K` adaptive
releases of `N` shots each, at per-release sensitivity `Δ`, are
`K N log (1 + Δ/μ)`-DP (exact form), hence `(K N) Δ / μ`-DP by the usual
logarithm bound. -/
theorem isDP_shotAdaptive (N K : ℕ)
    (pfun : ∀ k : ℕ, (Fin k → Fin (N + 1)) → (Fin n → Z) → ℝ)
    (hp0 : ∀ k h S, 0 ≤ pfun k h S) (hp1 : ∀ k h S, pfun k h S ≤ 1)
    {μ Δ : ℝ} (hμ : 0 < μ) (hΔ : 0 ≤ Δ)
    (hlow : ∀ k h S, μ ≤ pfun k h S) (hhigh : ∀ k h S, pfun k h S ≤ 1 - μ)
    (hsens : ∀ k h (S S' : Fin n → Z), Neighbouring S S' → |pfun k h S - pfun k h S'| ≤ Δ) :
    IsDP (adaptiveDist (shotAdaptiveRound N pfun hp0 hp1) K)
      ((K : ℝ) * ((N : ℝ) * Real.log (1 + Δ / μ))) := by
  refine isDP_adaptiveDist _ ?_ K
  intro k h
  exact isDP_shotMechanism N (pfun k h) (hp0 k h) (hp1 k h) hμ hΔ
    (hlow k h) (hhigh k h) (hsens k h)

/-- Federated form at per-record sensitivity `Δ = 1/n`: the budget is
`(K N) · shotL μ n` with `shotL μ n = log (1 + 1/(μ n))`. -/
theorem isDP_shotAdaptive_federated {n : ℕ} (hn : 0 < n) (N K : ℕ)
    (pfun : ∀ k : ℕ, (Fin k → Fin (N + 1)) → (Fin n → Z) → ℝ)
    (hp0 : ∀ k h S, 0 ≤ pfun k h S) (hp1 : ∀ k h S, pfun k h S ≤ 1)
    {μ : ℝ} (hμ : 0 < μ)
    (hlow : ∀ k h S, μ ≤ pfun k h S) (hhigh : ∀ k h S, pfun k h S ≤ 1 - μ)
    (hsens : ∀ k h (S S' : Fin n → Z), Neighbouring S S' →
      |pfun k h S - pfun k h S'| ≤ 1 / n) :
    IsDP (adaptiveDist (shotAdaptiveRound N pfun hp0 hp1) K)
      (((K : ℝ) * N) * shotL μ n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := isDP_shotAdaptive N K pfun hp0 hp1 hμ (by positivity) hlow hhigh hsens
  have heq : (1 / (n : ℝ)) / μ = 1 / (μ * n) := by field_simp
  have heq2 : ((K : ℝ) * N) * shotL μ n
      = (K : ℝ) * ((N : ℝ) * Real.log (1 + (1 / (n : ℝ)) / μ)) := by
    rw [heq]
    unfold shotL
    ring
  rw [heq2]
  exact h

end DP

section ShotLowerBound

variable {T n : ℕ} [NeZero T] {Ω : Type*} [Fintype Ω]

/-- **Shot-form lower bound.**  Every learner whose privacy budget is the shot
budget `S = K N` (i.e. `(K N) · shotL μ n`-DP) suffers expected excess
population risk at least `T μ / (8 K N)` on some hidden pattern: the privacy
price in shots, independent of `n`. -/
theorem shot_lower_bound_explicit {K N : ℕ} {μ : ℝ} (hμ : 0 < μ) (hn : 0 < n)
    (hK : 0 < K) (hN : 0 < N)
    (hTn : (T : ℝ) ≤ 2 * (((K : ℝ) * N) * shotL μ n) * n)
    (A : (Fin n → (Fin T × Bool)) → FinDist Ω)
    (hA : DP.IsDP A (((K : ℝ) * N) * shotL μ n)) (dec : Ω → Fin T → ℝ) :
    ∃ (w : Fin T → Bool) (hγ0 : (0 : ℝ) ≤ T / (2 * (((K : ℝ) * N) * shotL μ n) * n))
      (hγ1 : (T : ℝ) / (2 * (((K : ℝ) * N) * shotL μ n) * n) ≤ 1),
      (T : ℝ) * μ / (8 * ((K : ℝ) * N))
        ≤ (DP.sampleDist (hardDist T (T / (2 * (((K : ℝ) * N) * shotL μ n) * n)) hγ0 hγ1 w) n).expect
            (fun S => (A S).expect
              (fun o => (hardDist T (T / (2 * (((K : ℝ) * N) * shotL μ n) * n)) hγ0 hγ1 w).expect
                (qubitLoss T (dec o))))
          - (1 - (T : ℝ) / (2 * (((K : ℝ) * N) * shotL μ n) * n)) / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  have ha : (0 : ℝ) < (K : ℝ) * N := by positivity
  have hε : (0 : ℝ) < ((K : ℝ) * N) * shotL μ n :=
    mul_pos ha (lt_of_le_of_ne (shotL_nonneg hμ hn) (by
      intro hzero
      have hlog0 : shotL μ n = 0 := hzero.symm
      unfold shotL at hlog0
      have h1 : (0 : ℝ) < 1 / (μ * n) := by positivity
      have h2 : Real.log (1 + 1 / (μ * n)) > 0 :=
        Real.log_pos (by linarith)
      linarith))
  obtain ⟨w, hγ0, hγ1, hw⟩ := vqc_private_iid_minimax_explicit (ε := ((K : ℝ) * N) * shotL μ n)
    hε hn hTn A hA dec
  refine ⟨w, hγ0, hγ1, le_trans ?_ hw⟩
  have hL1 : μ * ((n : ℝ) * shotL μ n) ≤ 1 := shotL_mul_le hμ hn
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 8 * ((K : ℝ) * N))
    (by positivity : (0 : ℝ) < 8 * (((K : ℝ) * N) * shotL μ n) * n)]
  have hscaled := mul_le_mul_of_nonneg_left hL1
    (show (0 : ℝ) ≤ 8 * (T : ℝ) * ((K : ℝ) * N) by positivity)
  ring_nf at hscaled ⊢
  linarith

/-- **The composition wall at paper scale.**  At `n = 10⁴`, `μ = 1/4`, a run
making 8000 releases (two parameter-shift evaluations per gate per round at
`T = 40`, `K = 100`) with a single shot per release already exceeds budget
`ε = 1`: the per-release allowance at budget 1 is `ε μ n / 8000 = 0.3125 < 1`
shots. -/
theorem shot_budget_paper_gt_one : (1 : ℝ) < 8000 * shotL (1 / 4) 10000 := by
  have hge := shotL_ge (μ := (1 / 4 : ℝ)) (n := 10000) (by norm_num) (by norm_num)
  have h2 : (8000 : ℝ) * (1 / ((1 / 4 : ℝ) * (10000 : ℕ) + 1)) ≤ 8000 * shotL (1 / 4) 10000 :=
    mul_le_mul_of_nonneg_left hge (by norm_num)
  have h3 : (8000 : ℝ) * (1 / ((1 / 4 : ℝ) * (10000 : ℕ) + 1)) = 8000 / 2501 := by
    norm_num
  have h4 : (1 : ℝ) < 8000 / 2501 := by norm_num
  linarith

/-- The free-privacy allowance at paper scale is below one shot per release. -/
theorem shot_free_allowance_paper_lt_one :
    (1 : ℝ) * (1 / 4) * 10000 / 8000 < 1 := by norm_num

end ShotLowerBound

end QML
