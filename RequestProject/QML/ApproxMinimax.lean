import RequestProject.QML.PrivateMinimax
import RequestProject.QML.StatMinimax

/-!
# The i.i.d. minimax lower bound under approximate `(ε, δ)`-differential privacy

`RequestProject.QML.PrivateMinimax` proves that every *pure* `ε`-differentially private learner for
the variational quantum model class suffers expected excess population risk `≥ T/(8 ε n)` on some
hidden pattern of the hard distribution.  Practical private training (Gaussian noise, DP-SGD,
subsampling) is only `(ε, δ)`-private, so a reviewer will ask whether the `T/(ε n)` price survives
the relaxation.  This file shows that it does, as long as `δ` is at most of the order of `ε`.

The key step is an `(ε, δ)` version of *group privacy under a coupling*:

* `DP.IsApproxDP.expect_diff_le_neighbour` — on neighbouring data sets, a `[0,M]`-valued test
  function moves by at most `M (e^ε - 1 + δ)`;
* `DP.IsApproxDP.expect_diff_le_of_diffCount` — at Hamming distance `≤ k`, by at most
  `M k (e^ε - 1 + δ)` (linear in `k`: no `e^{k ε}` blow-up, which is what makes it usable);
* `DP.IsApproxDP.expect_diff_le_coupling` — averaged over a coupling, by at most
  `M (e^ε - 1 + δ) · E[Hamming distance]`.

Plugging this into the Assouad argument of `PrivateMinimax` gives

* `vqc_approxDP_iid_minimax` — excess risk `≥ (γ/2)(1 - (e^ε - 1 + δ) n γ / T)` for every margin `γ`;
* `vqc_approxDP_iid_minimax_explicit` — for `0 < ε ≤ 1`, `0 ≤ δ ≤ ε` and `T ≤ 6 ε n`, every
  `(ε, δ)`-DP learner suffers expected excess population risk `≥ T / (24 ε n)`;
* `vqc_approxDP_two_sided_minimax` — combining this with the statistical bound of
  `RequestProject.QML.StatMinimax`, every `(ε, δ)`-DP learner has, within the one hard family,
  a data distribution forcing excess risk `≥ (1/2)((3/40)√(T/n) + T/(24 ε n))`.

Since every pure `ε`-DP mechanism is also `(ε, δ)`-DP, the `Õ(T/(ε n))` upper bound of
`RequestProject.QML.PrivateERM` applies, and the privacy term `Θ̃(T/(ε n))` is therefore pinned
down for approximate privacy as well (in the regime `δ ≤ ε`).  In this model class each record
touches a single gate, so the `√T` saving that `(ε, δ)`-privacy buys for dense problems does not
occur.
-/

namespace QML

open Finset DP FinDist

namespace DP

variable {Z Ω : Type*} [Fintype Ω] [DecidableEq Z]

/-- One step of a hybrid path: two distinct data sets at Hamming distance `≤ k+1` can be joined by a
neighbour of the first that is at Hamming distance `≤ k` from the second. -/
lemma exists_neighbour_diffCount_le {n : ℕ} {S S' : Fin n → Z} {k : ℕ}
    (h : diffCount S S' ≤ k + 1) (heq : S ≠ S') :
    ∃ S'' : Fin n → Z, Neighbouring S S'' ∧ diffCount S'' S' ≤ k := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, S i ≠ S' i := by
    by_contra hc
    push_neg at hc
    exact heq (funext hc)
  refine ⟨Function.update S i₀ (S' i₀), ⟨i₀, fun j hj => by rw [Function.update_of_ne hj]⟩, ?_⟩
  have hi₀mem : i₀ ∈ Finset.univ.filter (fun i => S i ≠ S' i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hi₀
  have hsubset : Finset.univ.filter (fun i => Function.update S i₀ (S' i₀) i ≠ S' i) ⊆
      (Finset.univ.filter (fun i => S i ≠ S' i)).erase i₀ := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hne : i ≠ i₀ := by
      rintro rfl
      rw [Function.update_self] at hi
      exact hi rfl
    rw [Finset.mem_erase]
    refine ⟨hne, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [Function.update_of_ne hne] at hi
  have h1 := Finset.card_le_card hsubset
  rw [Finset.card_erase_of_mem hi₀mem] at h1
  have hdc : diffCount S S' = (Finset.univ.filter (fun i => S i ≠ S' i)).card := rfl
  have h3 : 1 ≤ diffCount S S' := Finset.card_pos.2 ⟨i₀, hi₀mem⟩
  show (Finset.univ.filter (fun i => Function.update S i₀ (S' i₀) i ≠ S' i)).card ≤ k
  omega

omit [DecidableEq Z] in
/-- **Approximate privacy on neighbours, total-variation form.**  For an `(ε, δ)`-DP mechanism and a
`[0,M]`-valued test function, the expectations on neighbouring data sets differ by at most
`M (e^ε - 1 + δ)`. -/
lemma IsApproxDP.expect_diff_le_neighbour {n : ℕ} {A : (Fin n → Z) → FinDist Ω} {ε δ : ℝ}
    (hA : IsApproxDP A ε δ) (hε : 0 ≤ ε) {S S' : Fin n → Z} (h : Neighbouring S S')
    {f : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf0 : ∀ o, 0 ≤ f o) (hfM : ∀ o, f o ≤ M) :
    (A S).expect f - (A S').expect f ≤ M * (Real.exp ε - 1 + δ) := by
  have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hup : (A S').expect f ≤ M := (A S').expect_le_of_le hfM
  rcases hM.lt_or_eq with hMpos | hM0
  · have key := hA S S' h (fun o => f o / M) (fun o => div_nonneg (hf0 o) hM)
      (fun o => (div_le_one hMpos).2 (hfM o))
    have hscale : ∀ S₀ : Fin n → Z, (A S₀).expect (fun o => f o / M) = (A S₀).expect f / M := by
      intro S₀
      simp only [FinDist.expect, Finset.sum_div, mul_div_assoc]
    rw [hscale, hscale, div_le_iff₀ hMpos] at key
    have hmul : Real.exp ε * ((A S').expect f / M) * M = Real.exp ε * (A S').expect f := by
      field_simp
    rw [add_mul, hmul] at key
    nlinarith
  · subst hM0
    have hf : ∀ o, f o = 0 := fun o => le_antisymm (hfM o) (hf0 o)
    have hzero : ∀ S₀ : Fin n → Z, (A S₀).expect f = 0 := by
      intro S₀; simp [FinDist.expect, hf]
    simp [hzero]

/-- **Group privacy for `(ε, δ)`-DP, total-variation form.**  At Hamming distance `≤ k` a
`[0,M]`-valued test function moves by at most `M k (e^ε - 1 + δ)` — linearly in `k`, with no
`e^{k ε}` inflation of `δ`. -/
lemma IsApproxDP.expect_diff_le_of_diffCount {n : ℕ} {A : (Fin n → Z) → FinDist Ω} {ε δ : ℝ}
    (hA : IsApproxDP A ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {f : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf0 : ∀ o, 0 ≤ f o) (hfM : ∀ o, f o ≤ M) :
    ∀ (k : ℕ) (S S' : Fin n → Z), diffCount S S' ≤ k →
      (A S).expect f - (A S').expect f ≤ M * (k * (Real.exp ε - 1 + δ)) := by
  have hc : 0 ≤ Real.exp ε - 1 + δ := by linarith [Real.one_le_exp hε]
  intro k
  induction k with
  | zero =>
      intro S S' h
      have hSS : S = S' := eq_of_diffCount_eq_zero (Nat.le_zero.1 h)
      subst hSS
      simp
  | succ k ih =>
      intro S S' h
      by_cases heq : S = S'
      · subst heq
        simp only [sub_self]
        positivity
      · obtain ⟨S'', hnb, hcount⟩ := exists_neighbour_diffCount_le h heq
        have h1 := hA.expect_diff_le_neighbour hε hnb hM hf0 hfM
        have h2 := ih S'' S' hcount
        push_cast
        nlinarith

/-- **Group privacy under a coupling, for `(ε, δ)`-DP.**  If `C` is any distribution on a common
randomness space and `X`, `Y` read two data sets off it, then for an `(ε, δ)`-DP mechanism and a
`[0,M]`-valued test function the averaged expectations differ by at most
`M (e^ε - 1 + δ)` times the *expected* Hamming distance between `X` and `Y`. -/
lemma IsApproxDP.expect_diff_le_coupling {Γ : Type*} [Fintype Γ] {n : ℕ}
    {A : (Fin n → Z) → FinDist Ω} {ε δ : ℝ} (hA : IsApproxDP A ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (C : FinDist Γ) (X Y : Γ → (Fin n → Z)) {f : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf0 : ∀ o, 0 ≤ f o) (hfM : ∀ o, f o ≤ M) :
    C.expect (fun g => (A (X g)).expect f) - C.expect (fun g => (A (Y g)).expect f)
      ≤ M * (Real.exp ε - 1 + δ) * C.expect (fun g => (diffCount (X g) (Y g) : ℝ)) := by
  rw [← FinDist.expect_sub]
  calc C.expect (fun g => (A (X g)).expect f - (A (Y g)).expect f)
      ≤ C.expect (fun g => M * (Real.exp ε - 1 + δ) * (diffCount (X g) (Y g) : ℝ)) := by
        refine C.expect_mono fun g => ?_
        calc (A (X g)).expect f - (A (Y g)).expect f
            ≤ M * ((diffCount (X g) (Y g) : ℝ) * (Real.exp ε - 1 + δ)) :=
              hA.expect_diff_le_of_diffCount hε hδ hM hf0 hfM _ _ _ (le_refl _)
          _ = M * (Real.exp ε - 1 + δ) * (diffCount (X g) (Y g) : ℝ) := by ring
    _ = M * (Real.exp ε - 1 + δ) * C.expect (fun g => (diffCount (X g) (Y g) : ℝ)) :=
        C.expect_const_mul _ _

end DP

section ApproxMinimax

variable {T n : ℕ} [NeZero T] {Ω : Type*} [Fintype Ω]

/-- **The i.i.d. minimax lower bound under `(ε, δ)`-differential privacy.**  For every
`(ε, δ)`-differentially private mechanism `A` receiving `n` records drawn i.i.d. from the hard
distribution, and every decoding `dec` of its output into circuit parameters, some hidden pattern
`w` forces an expected excess population risk of at least `(γ/2)(1 - (e^ε - 1 + δ) n γ / T)`. -/
theorem vqc_approxDP_iid_minimax {γ ε δ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 ≤ ε)
    (hδ : 0 ≤ δ) (A : (Fin n → (Fin T × Bool)) → FinDist Ω) (hA : DP.IsApproxDP A ε δ)
    (dec : Ω → Fin T → ℝ) :
    ∃ w : Fin T → Bool,
      (γ / 2) * (1 - (Real.exp ε - 1 + δ) * n * γ / T)
        ≤ (sampleDist (hardDist T γ hγ0 hγ1 w) n).expect
            (fun S => (A S).expect
              (fun o => (hardDist T γ hγ0 hγ1 w).expect (qubitLoss T (dec o))))
          - (1 - γ) / 2 := by
  classical
  set c : ℝ := Real.exp ε - 1 + δ with hcdef
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  set C : FinDist (Fin n → (Fin T × Bool × Bool)) := sampleDist (noiseDist T γ hγ0 hγ1) n with hC
  set a : (Fin T → Bool) → Fin T → ℝ := fun v k =>
    (sampleDist (hardDist T γ hγ0 hγ1 v) n).expect
      (fun S => (A S).expect (fun o => coordCost T γ (dec o) (v k) k)) with ha
  have hconv : ∀ (v : Fin T → Bool) (g : Ω → ℝ),
      (sampleDist (hardDist T γ hγ0 hγ1 v) n).expect (fun S => (A S).expect g)
        = C.expect (fun u => (A (fun i => encode v (u i))).expect g) := by
    intro v g
    rw [hC, hardDist]
    exact DP.expect_sampleDist_map (noiseDist T γ hγ0 hγ1) (encode v) n
      (fun S => (A S).expect g)
  have hexcess : ∀ v : Fin T → Bool,
      (sampleDist (hardDist T γ hγ0 hγ1 v) n).expect
          (fun S => (A S).expect
            (fun o => (hardDist T γ hγ0 hγ1 v).expect (qubitLoss T (dec o))))
        - (1 - γ) / 2 = ∑ k, a v k := by
    intro v
    have hrisk : ∀ o : Ω, (hardDist T γ hγ0 hγ1 v).expect (qubitLoss T (dec o))
        = (1 - γ) / 2 + ∑ k, coordCost T γ (dec o) (v k) k :=
      fun o => expect_hardDist_qubitLoss hγ0 hγ1 v (dec o)
    have hinner : ∀ S : Fin n → (Fin T × Bool),
        (A S).expect (fun o => (hardDist T γ hγ0 hγ1 v).expect (qubitLoss T (dec o)))
          = (1 - γ) / 2 + ∑ k, (A S).expect (fun o => coordCost T γ (dec o) (v k) k) := by
      intro S
      simp only [hrisk]
      rw [FinDist.expect_add _ (fun _ => (1 - γ) / 2), FinDist.expect_const,
        FinDist.expect_finset_sum]
    rw [show (fun S : Fin n → (Fin T × Bool) =>
          (A S).expect (fun o => (hardDist T γ hγ0 hγ1 v).expect (qubitLoss T (dec o))))
        = fun S => (1 - γ) / 2 + ∑ k, (A S).expect (fun o => coordCost T γ (dec o) (v k) k) from
      funext hinner]
    rw [FinDist.expect_add _ (fun _ => (1 - γ) / 2), FinDist.expect_const,
      FinDist.expect_finset_sum]
    ring
  have hpair : ∀ (v : Fin T → Bool) (k : Fin T),
      (γ / T) * (1 - c * n * γ / T) ≤ a v k + a (flipPat k v) k := by
    intro v k
    set g : Ω → ℝ := fun o => coordCost T γ (dec o) (!(v k)) k with hg
    have hg0 : ∀ o, 0 ≤ g o := fun o => coordCost_nonneg hγ0 (dec o) (!(v k)) k
    have hgM : ∀ o, g o ≤ γ / T := fun o => coordCost_le hγ0 (dec o) (!(v k)) k
    have hMnn : (0 : ℝ) ≤ γ / T := by positivity
    have hsplit : a v k
        + (sampleDist (hardDist T γ hγ0 hγ1 v) n).expect (fun S => (A S).expect g) = γ / T := by
      have h1 : ∀ S : Fin n → (Fin T × Bool),
          (A S).expect (fun o => coordCost T γ (dec o) (v k) k) + (A S).expect g = γ / T := by
        intro S
        rw [← FinDist.expect_add]
        have hpt : ∀ o : Ω, coordCost T γ (dec o) (v k) k + g o = γ / T :=
          fun o => coordCost_add_flip γ (dec o) (v k) k
        rw [show (fun o : Ω => coordCost T γ (dec o) (v k) k + g o) = fun _ : Ω => γ / T from
          funext hpt, FinDist.expect_const]
      rw [ha]
      simp only
      rw [← FinDist.expect_add]
      rw [show (fun S : Fin n → (Fin T × Bool) =>
            (A S).expect (fun o => coordCost T γ (dec o) (v k) k) + (A S).expect g)
          = fun _ => γ / T from funext h1, FinDist.expect_const]
    have hcouple :
        (sampleDist (hardDist T γ hγ0 hγ1 v) n).expect (fun S => (A S).expect g)
          - (sampleDist (hardDist T γ hγ0 hγ1 (flipPat k v)) n).expect
              (fun S => (A S).expect g)
          ≤ (γ / T) * c * (n * γ / T) := by
      rw [hconv v g, hconv (flipPat k v) g]
      have hcoup := hA.expect_diff_le_coupling hε hδ C (fun u i => encode v (u i))
        (fun u i => encode (flipPat k v) (u i)) hMnn hg0 hgM
      have hdc : C.expect (fun u => (diffCount (fun i => encode v (u i))
          (fun i => encode (flipPat k v) (u i)) : ℝ)) = n * γ / T :=
        expect_diffCount_coupled hγ0 hγ1 k v
      rw [hdc] at hcoup
      exact hcoup
    have hflip : a (flipPat k v) k
        = (sampleDist (hardDist T γ hγ0 hγ1 (flipPat k v)) n).expect
            (fun S => (A S).expect g) := by
      rw [ha, hg]
      simp
    rw [hflip]
    have harith : (γ / T) * c * (n * γ / T) = (γ / T) * (c * n * γ / T) := by ring
    rw [harith] at hcouple
    have hmul : (γ / T) * (1 - c * n * γ / T) = γ / T - (γ / T) * (c * n * γ / T) := by ring
    rw [hmul]
    linarith
  obtain ⟨w, hw⟩ := exists_pattern_sum_ge a ((γ / T) * (1 - c * n * γ / T)) hpair
  refine ⟨w, ?_⟩
  rw [hexcess w]
  calc (γ / 2) * (1 - c * n * γ / T)
      = (T : ℝ) * ((γ / T) * (1 - c * n * γ / T)) / 2 := by field_simp
    _ ≤ ∑ k, a w k := hw

/-- `e^ε - 1 ≤ 2 ε` on `[0, 1]`. -/
lemma exp_sub_one_le_two_mul {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : Real.exp ε - 1 ≤ 2 * ε := by
  have h := Real.abs_exp_sub_one_le (x := ε) (by rw [abs_of_nonneg hε0]; exact hε1)
  rw [abs_of_nonneg hε0] at h
  have := le_abs_self (Real.exp ε - 1)
  linarith

/-- **The `Ω(T/(ε n))` i.i.d. minimax lower bound under `(ε, δ)`-differential privacy.**  For
`0 < ε ≤ 1` and `0 ≤ δ ≤ ε`, and once `T ≤ 6 ε n`, every `(ε, δ)`-differentially private learner
receiving `n` i.i.d. records from the hard distribution with margin `γ = T/(6 ε n)` suffers, on
some hidden pattern, an expected excess population risk of at least `T / (24 ε n)`. -/
theorem vqc_approxDP_iid_minimax_explicit {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 ≤ δ)
    (hδε : δ ≤ ε) (hn : 0 < n) (hTn : (T : ℝ) ≤ 6 * ε * n)
    (A : (Fin n → (Fin T × Bool)) → FinDist Ω) (hA : DP.IsApproxDP A ε δ)
    (dec : Ω → Fin T → ℝ) :
    ∃ (w : Fin T → Bool) (hγ0 : (0 : ℝ) ≤ T / (6 * ε * n)) (hγ1 : (T : ℝ) / (6 * ε * n) ≤ 1),
      (T : ℝ) / (24 * ε * n)
        ≤ (sampleDist (hardDist T (T / (6 * ε * n)) hγ0 hγ1 w) n).expect
            (fun S => (A S).expect
              (fun o => (hardDist T (T / (6 * ε * n)) hγ0 hγ1 w).expect (qubitLoss T (dec o))))
          - (1 - (T : ℝ) / (6 * ε * n)) / 2 := by
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : (0 : ℝ) < 6 * ε * n := by positivity
  have hγ0 : (0 : ℝ) ≤ T / (6 * ε * n) := by positivity
  have hγ1 : (T : ℝ) / (6 * ε * n) ≤ 1 := by
    rw [div_le_one hden]; exact hTn
  obtain ⟨w, hw⟩ := vqc_approxDP_iid_minimax (T := T) (n := n) hγ0 hγ1 hε.le hδ0 A hA dec
  refine ⟨w, hγ0, hγ1, le_trans ?_ hw⟩
  have hc : Real.exp ε - 1 + δ ≤ 3 * ε := by
    linarith [exp_sub_one_le_two_mul hε.le hε1]
  have hfac : (Real.exp ε - 1 + δ) * n * ((T : ℝ) / (6 * ε * n)) / T
      = (Real.exp ε - 1 + δ) / (6 * ε) := by
    field_simp
  rw [hfac]
  have hhalf : (Real.exp ε - 1 + δ) / (6 * ε) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have heq : (T : ℝ) / (24 * ε * n) = (T : ℝ) / (6 * ε * n) / 2 * (1 / 2) := by
    field_simp
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Both rates in one statement, for `(ε, δ)`-private learners.**  For `0 < ε ≤ 1`,
`0 ≤ δ ≤ ε`, `T ≤ 4 n` and `T ≤ 6 ε n`, every `(ε, δ)`-differentially private learner for the
`T`-gate variational model class, with any decoding of its output into circuit parameters, has some
margin `γ` and hidden pattern `w` of the hard distribution on which its expected excess population
risk is at least

`(1/2) · ( (3/40) √(T/n) + T/(24 ε n) )`.

This is the lower-bound half of the two-sided rate `Θ̃(√(T/n)) + Θ̃(T/(ε n))`, stated as a single
worst-case bound over one family of i.i.d. data distributions. -/
theorem vqc_approxDP_two_sided_minimax {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 ≤ δ)
    (hδε : δ ≤ ε) (hn : 0 < n) (hTn : (T : ℝ) ≤ 4 * n) (hTεn : (T : ℝ) ≤ 6 * ε * n)
    (A : (Fin n → (Fin T × Bool)) → FinDist Ω) (hA : DP.IsApproxDP A ε δ)
    (dec : Ω → Fin T → ℝ) :
    ∃ (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (w : Fin T → Bool),
      (1 / 2) * ((3 / 40) * Real.sqrt ((T : ℝ) / n) + (T : ℝ) / (24 * ε * n))
        ≤ (sampleDist (hardDist T γ hγ0 hγ1 w) n).expect
            (fun S => (A S).expect
              (fun o => (hardDist T γ hγ0 hγ1 w).expect (qubitLoss T (dec o))))
          - (1 - γ) / 2 := by
  obtain ⟨w₁, h₁0, h₁1, hw₁⟩ := vqc_statistical_iid_minimax_explicit hn hTn A dec
  obtain ⟨w₂, h₂0, h₂1, hw₂⟩ :=
    vqc_approxDP_iid_minimax_explicit hε hε1 hδ0 hδε hn hTεn A hA dec
  rcases le_total ((T : ℝ) / (24 * ε * n)) ((3 / 40) * Real.sqrt ((T : ℝ) / n)) with h | h
  · exact ⟨_, h₁0, h₁1, w₁, by linarith⟩
  · exact ⟨_, h₂0, h₂1, w₂, by linarith⟩

end ApproxMinimax

end QML
