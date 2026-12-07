import RequestProject.QML.PrivateERM

/-!
# Lower bounds: what privacy and capacity make impossible

Upper bounds alone do not determine a rate.  This file proves the two impossibility statements
that accompany the upper bounds of `RequestProject.QML.PrivateERM`.

**Privacy.**  A group-privacy/packing argument shows that *every* `ε`-differentially private
algorithm pays `Ω(1/(ε n))` in accuracy on the simplest possible statistic — the mean of `n`
bits — and therefore in excess empirical risk:

* `IsDP.group` : group privacy, `exp (k ε)` for data sets differing in `k` records;
* `dp_packing` : the packing lemma, `M β ≤ exp (k ε)` for `M` disjoint target sets;
* `dp_mean_estimation_packing`, `dp_mean_estimation_lower` : `α ≥ 1/(16 ε n)`.

This matches the `Õ(T/(ε n))` upper bound of `privateERM_excess_empRisk` up to the factor `T`
(whose necessity for pure `ε`-DP is a fingerprinting-code question we leave open).

* `barren_plateau_private_sample_complexity` : the **barren plateau obstruction**.  The
  parameter-shift gradient of `⟨O⟩` has per-record sensitivity governed by `‖O‖`, *not* by the
  size of the gradient itself.  So a private estimate of a gradient of magnitude `G` is
  informative only when `n = Ω(1/(ε G))`; in a barren plateau, where `G = 2^{-Ω(q)}` for `q`
  qubits, this forces `n = 2^{Ω(q)}/ε`.

**Capacity.**  `paramCube_net_card_lower` shows that the metric-entropy term `T log(2m+1)` used in
the uniform-convergence bound is not an artefact of the proof: *any* `γ`-net of the parameter cube
in the `ℓ¹` distance has at least `(2m+1)^T` points once `2γ < B/m`.
-/

namespace QML

open Finset

/-! ### Group privacy -/

namespace DP

open FinDist

variable {Z Ω : Type*} [Fintype Ω] [DecidableEq Z]

/-- The number of records in which two data sets differ (Hamming distance). -/
def diffCount {n : ℕ} (S S' : Fin n → Z) : ℕ :=
  (Finset.univ.filter (fun i => S i ≠ S' i)).card

lemma diffCount_comm {n : ℕ} (S S' : Fin n → Z) : diffCount S S' = diffCount S' S := by
  unfold diffCount
  congr 1
  exact Finset.filter_congr fun i _ => by simp [ne_comm]

lemma eq_of_diffCount_eq_zero {n : ℕ} {S S' : Fin n → Z} (h : diffCount S S' = 0) : S = S' := by
  funext i
  by_contra hne
  have hmem : i ∈ Finset.univ.filter (fun i => S i ≠ S' i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hne
  rw [diffCount, Finset.card_eq_zero] at h
  rw [h] at hmem
  exact absurd hmem (Finset.notMem_empty i)

/-- **Group privacy.**  An `ε`-differentially private mechanism is `k ε`-indistinguishable on data
sets differing in `k` records. -/
theorem IsDP.group {n : ℕ} {A : (Fin n → Z) → FinDist Ω} {ε : ℝ} (hA : IsDP A ε) (hε : 0 ≤ ε) :
    ∀ (k : ℕ) (S S' : Fin n → Z), diffCount S S' ≤ k → ∀ o,
      (A S).prob o ≤ Real.exp (k * ε) * (A S').prob o := by
  intro k
  induction k with
  | zero =>
      intro S S' h o
      have hSS : S = S' := eq_of_diffCount_eq_zero (Nat.le_zero.1 h)
      subst hSS
      simp
  | succ k ih =>
      intro S S' h o
      by_cases heq : S = S'
      · subst heq
        have hexp : (1 : ℝ) ≤ Real.exp (((k : ℝ) + 1) * ε) :=
          Real.one_le_exp (by positivity)
        have hnn := (A S).prob_nonneg o
        push_cast
        nlinarith
      · obtain ⟨i₀, hi₀⟩ : ∃ i, S i ≠ S' i := by
          by_contra hc
          push_neg at hc
          exact heq (funext hc)
        set S'' := Function.update S i₀ (S' i₀) with hS''
        have hnb : Neighbouring S S'' := by
          refine ⟨i₀, fun j hj => ?_⟩
          rw [hS'', Function.update_of_ne hj]
        have hi₀mem : i₀ ∈ Finset.univ.filter (fun i => S i ≠ S' i) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hi₀
        have hsubset : Finset.univ.filter (fun i => S'' i ≠ S' i) ⊆
            (Finset.univ.filter (fun i => S i ≠ S' i)).erase i₀ := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hne : i ≠ i₀ := by
            rintro rfl
            rw [hS'', Function.update_self] at hi
            exact hi rfl
          rw [Finset.mem_erase]
          refine ⟨hne, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rwa [hS'', Function.update_of_ne hne] at hi
        have hcount : diffCount S'' S' ≤ k := by
          have h1 : diffCount S'' S' ≤ ((Finset.univ.filter (fun i => S i ≠ S' i)).erase i₀).card :=
            Finset.card_le_card hsubset
          rw [Finset.card_erase_of_mem hi₀mem] at h1
          have hdc : diffCount S S' = (Finset.univ.filter (fun i => S i ≠ S' i)).card := rfl
          rw [← hdc] at h1
          have h2 : diffCount S S' ≤ k + 1 := h
          have h3 : 1 ≤ diffCount S S' := Finset.card_pos.2 ⟨i₀, hi₀mem⟩
          omega
        have hstep1 : (A S).prob o ≤ Real.exp ε * (A S'').prob o := hA S S'' hnb o
        have hstep2 : (A S'').prob o ≤ Real.exp ((k : ℝ) * ε) * (A S').prob o :=
          ih S'' S' hcount o
        have hnn : (0 : ℝ) ≤ (A S').prob o := (A S').prob_nonneg o
        calc (A S).prob o ≤ Real.exp ε * (A S'').prob o := hstep1
          _ ≤ Real.exp ε * (Real.exp ((k : ℝ) * ε) * (A S').prob o) := by
              exact mul_le_mul_of_nonneg_left hstep2 (Real.exp_pos _).le
          _ = Real.exp (((k : ℕ) + 1 : ℝ) * ε) * (A S').prob o := by
              rw [← mul_assoc, ← Real.exp_add]
              ring_nf
          _ = Real.exp (((k + 1 : ℕ) : ℝ) * ε) * (A S').prob o := by push_cast; ring_nf

/-- **The packing lemma for differential privacy.**  If `M` data sets, each within Hamming
distance `k` of a common base data set, drive an `ε`-DP mechanism into `M` *disjoint* output sets
with probability at least `β` each, then `M β ≤ exp (k ε)`.  Privacy therefore caps the number of
distinguishable data sets at `exp (k ε) / β`. -/
theorem dp_packing {n : ℕ} {A : (Fin n → Z) → FinDist Ω} {ε : ℝ} [DecidableEq Ω]
    (hA : IsDP A ε) (hε : 0 ≤ ε) {M k : ℕ} (S₀ : Fin n → Z) (Sfam : Fin M → (Fin n → Z))
    (hdist : ∀ j, diffCount S₀ (Sfam j) ≤ k) (G : Fin M → Finset Ω)
    (hdisj : ∀ j j', j ≠ j' → Disjoint (G j) (G j')) {β : ℝ}
    (hβ : ∀ j, β ≤ ∑ o ∈ G j, (A (Sfam j)).prob o) :
    (M : ℝ) * β ≤ Real.exp (k * ε) := by
  classical
  have hexppos : (0 : ℝ) < Real.exp ((k : ℝ) * ε) := Real.exp_pos _
  -- each target set has mass at least `β exp(-kε)` under the base data set
  have hlow : ∀ j, β * Real.exp (-((k : ℝ) * ε)) ≤ ∑ o ∈ G j, (A S₀).prob o := by
    intro j
    have hgp : ∀ o, (A (Sfam j)).prob o ≤ Real.exp ((k : ℝ) * ε) * (A S₀).prob o := by
      intro o
      refine hA.group hε k (Sfam j) S₀ ?_ o
      rw [diffCount_comm]
      exact hdist j
    have hsum : ∑ o ∈ G j, (A (Sfam j)).prob o
        ≤ Real.exp ((k : ℝ) * ε) * ∑ o ∈ G j, (A S₀).prob o := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun o _ => hgp o
    have hβj := hβ j
    have hkey : β ≤ Real.exp ((k : ℝ) * ε) * ∑ o ∈ G j, (A S₀).prob o := le_trans hβj hsum
    have hmul := mul_le_mul_of_nonneg_right hkey (Real.exp_pos (-((k : ℝ) * ε))).le
    have hcancel : Real.exp ((k : ℝ) * ε) * Real.exp (-((k : ℝ) * ε)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc β * Real.exp (-((k : ℝ) * ε))
        ≤ (Real.exp ((k : ℝ) * ε) * ∑ o ∈ G j, (A S₀).prob o) * Real.exp (-((k : ℝ) * ε)) := hmul
      _ = (∑ o ∈ G j, (A S₀).prob o) * (Real.exp ((k : ℝ) * ε) * Real.exp (-((k : ℝ) * ε))) := by
          ring
      _ = ∑ o ∈ G j, (A S₀).prob o := by rw [hcancel, mul_one]
  -- the target sets are disjoint, so their masses sum to at most one
  have hbig : ∑ j : Fin M, ∑ o ∈ G j, (A S₀).prob o ≤ 1 := by
    have hpd : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint G := by
      intro j _ j' _ hne
      exact hdisj j j' hne
    rw [← Finset.sum_biUnion hpd]
    calc ∑ o ∈ Finset.univ.biUnion G, (A S₀).prob o
        ≤ ∑ o, (A S₀).prob o :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun o _ _ => (A S₀).prob_nonneg o)
      _ = 1 := (A S₀).prob_sum
  have hsumlow : (M : ℝ) * (β * Real.exp (-((k : ℝ) * ε)))
      ≤ ∑ j : Fin M, ∑ o ∈ G j, (A S₀).prob o := by
    calc (M : ℝ) * (β * Real.exp (-((k : ℝ) * ε)))
        = ∑ _j : Fin M, β * Real.exp (-((k : ℝ) * ε)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin M, ∑ o ∈ G j, (A S₀).prob o := Finset.sum_le_sum fun j _ => hlow j
  have hfinal : (M : ℝ) * β * Real.exp (-((k : ℝ) * ε)) ≤ 1 := by
    calc (M : ℝ) * β * Real.exp (-((k : ℝ) * ε))
        = (M : ℝ) * (β * Real.exp (-((k : ℝ) * ε))) := by ring
      _ ≤ ∑ j : Fin M, ∑ o ∈ G j, (A S₀).prob o := hsumlow
      _ ≤ 1 := hbig
  calc (M : ℝ) * β
      = ((M : ℝ) * β * Real.exp (-((k : ℝ) * ε))) * Real.exp ((k : ℝ) * ε) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp ((k : ℝ) * ε) := mul_le_mul_of_nonneg_right hfinal hexppos.le
    _ = Real.exp ((k : ℝ) * ε) := one_mul _

/-! ### The `Ω(1/(ε n))` price of pure differential privacy -/

/-- The empirical mean of a data set of bits. -/
noncomputable def boolMean {n : ℕ} (S : Fin n → Bool) : ℝ :=
  (n : ℝ)⁻¹ * ((Finset.univ.filter (fun i => S i = true)).card : ℝ)

/-- The data set whose first `t` records are `true`. -/
def prefixData (n t : ℕ) : Fin n → Bool := fun i => decide (i.val < t)

lemma card_prefixData_true {n t : ℕ} (ht : t ≤ n) :
    (Finset.univ.filter (fun i : Fin n => prefixData n t i = true)).card = t := by
  classical
  have hfil : (Finset.univ.filter (fun i : Fin n => prefixData n t i = true))
      = Finset.univ.filter (fun i : Fin n => (i : ℕ) < t) :=
    Finset.filter_congr fun i _ => by simp [prefixData]
  rw [hfil, Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i => if i < t then 1 else 0) n]
  have hset : ({x ∈ Finset.range n | x < t} : Finset ℕ) = Finset.range t := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun hx => ⟨lt_of_lt_of_le hx ht, hx⟩⟩
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, smul_eq_mul, mul_one, add_zero,
    hset, Finset.card_range]

lemma boolMean_prefixData {n t : ℕ} (ht : t ≤ n) :
    boolMean (prefixData n t) = (t : ℝ) / n := by
  rw [boolMean, card_prefixData_true ht]
  ring

lemma diffCount_prefixData {n t : ℕ} (ht : t ≤ n) :
    diffCount (prefixData n 0) (prefixData n t) = t := by
  classical
  have hfil : (Finset.univ.filter (fun i : Fin n => prefixData n 0 i ≠ prefixData n t i))
      = Finset.univ.filter (fun i : Fin n => prefixData n t i = true) := by
    refine Finset.filter_congr fun i _ => ?_
    simp [prefixData]
  rw [diffCount, hfil, card_prefixData_true ht]

/-- **Packing form of the lower bound.**  If an `ε`-DP mechanism estimates the mean of `n` bits
within `α` with probability at least `2/3` on every data set, and `2 α < k / n` (so that means
`k/n` apart are distinguishable), then `M` many `k`-spaced data sets force
`(2/3) M ≤ exp((M-1) k ε)`. -/
theorem dp_mean_estimation_packing {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : (Fin n → Bool) → FinDist Ω) (est : Ω → ℝ) {ε α : ℝ} (hε : 0 ≤ ε) (hn : 0 < n)
    (hA : IsDP A ε)
    (hacc : ∀ S : Fin n → Bool, (2 : ℝ) / 3 ≤
      ∑ o ∈ Finset.univ.filter (fun o => |est o - boolMean S| ≤ α), (A S).prob o)
    {k M : ℕ} (hkM : (M - 1) * k ≤ n) (hsep : 2 * α < (k : ℝ) / n) :
    (M : ℝ) * ((2 : ℝ) / 3) ≤ Real.exp (((M - 1 : ℕ) : ℝ) * k * ε) := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set Sfam : Fin M → (Fin n → Bool) := fun j => prefixData n ((j : ℕ) * k) with hSfam
  have hjk : ∀ j : Fin M, (j : ℕ) * k ≤ n := by
    intro j
    have hj : (j : ℕ) ≤ M - 1 := by have := j.isLt; omega
    calc (j : ℕ) * k ≤ (M - 1) * k := Nat.mul_le_mul_right k hj
      _ ≤ n := hkM
  set G : Fin M → Finset Ω :=
    fun j => Finset.univ.filter (fun o => |est o - boolMean (Sfam j)| ≤ α) with hG
  have hdist : ∀ j, diffCount (prefixData n 0) (Sfam j) ≤ (M - 1) * k := by
    intro j
    rw [hSfam, diffCount_prefixData (hjk j)]
    have hj : (j : ℕ) ≤ M - 1 := by have := j.isLt; omega
    exact Nat.mul_le_mul_right k hj
  have hmean : ∀ j : Fin M, boolMean (Sfam j) = (((j : ℕ) * k : ℕ) : ℝ) / n := by
    intro j
    rw [hSfam]
    exact boolMean_prefixData (hjk j)
  have hdisj : ∀ j j', j ≠ j' → Disjoint (G j) (G j') := by
    intro j j' hne
    rw [Finset.disjoint_left]
    intro o hj hj'
    simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    rw [hmean j] at hj
    rw [hmean j'] at hj'
    have hjj : ((j : ℕ) : ℝ) ≠ ((j' : ℕ) : ℝ) := by
      intro hc
      exact hne (Fin.ext (by exact_mod_cast hc))
    have habs1 : (1 : ℝ) ≤ |((j : ℕ) : ℝ) - ((j' : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne hjj with h | h
      · rw [abs_of_nonpos (by linarith)]
        have : ((j : ℕ) : ℝ) + 1 ≤ ((j' : ℕ) : ℝ) := by
          have : (j : ℕ) < (j' : ℕ) := by exact_mod_cast h
          exact_mod_cast this
        linarith
      · rw [abs_of_nonneg (by linarith)]
        have : ((j' : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by
          have : (j' : ℕ) < (j : ℕ) := by exact_mod_cast h
          exact_mod_cast this
        linarith
    have hgap : (k : ℝ) / n ≤ |(((j : ℕ) * k : ℕ) : ℝ) / n - (((j' : ℕ) * k : ℕ) : ℝ) / n| := by
      have heq : (((j : ℕ) * k : ℕ) : ℝ) / n - (((j' : ℕ) * k : ℕ) : ℝ) / n
          = (((j : ℕ) : ℝ) - ((j' : ℕ) : ℝ)) * ((k : ℝ) / n) := by
        push_cast; ring
      rw [heq, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (k : ℝ) / n)]
      nlinarith [div_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ (k:ℝ)) hn'.le]
    have htri : |(((j : ℕ) * k : ℕ) : ℝ) / n - (((j' : ℕ) * k : ℕ) : ℝ) / n| ≤ 2 * α := by
      calc |(((j : ℕ) * k : ℕ) : ℝ) / n - (((j' : ℕ) * k : ℕ) : ℝ) / n|
          ≤ |est o - (((j : ℕ) * k : ℕ) : ℝ) / n| + |est o - (((j' : ℕ) * k : ℕ) : ℝ) / n| := by
            have := abs_sub_abs_le_abs_sub
              (est o - (((j : ℕ) * k : ℕ) : ℝ) / n) (est o - (((j' : ℕ) * k : ℕ) : ℝ) / n)
            have h2 : |(est o - (((j : ℕ) * k : ℕ) : ℝ) / n)
                - (est o - (((j' : ℕ) * k : ℕ) : ℝ) / n)|
                ≤ |est o - (((j : ℕ) * k : ℕ) : ℝ) / n|
                  + |est o - (((j' : ℕ) * k : ℕ) : ℝ) / n| := abs_sub _ _
            have h3 : (est o - (((j : ℕ) * k : ℕ) : ℝ) / n)
                - (est o - (((j' : ℕ) * k : ℕ) : ℝ) / n)
                = (((j' : ℕ) * k : ℕ) : ℝ) / n - (((j : ℕ) * k : ℕ) : ℝ) / n := by ring
            rw [h3, abs_sub_comm] at h2
            exact h2
        _ ≤ 2 * α := by linarith [hj, hj']
    linarith
  have hβ : ∀ j, (2 : ℝ) / 3 ≤ ∑ o ∈ G j, (A (Sfam j)).prob o := fun j => hacc (Sfam j)
  have hpack := dp_packing hA hε (prefixData n 0) Sfam hdist G hdisj hβ
  have hcast : ((((M - 1) * k : ℕ)) : ℝ) = ((M - 1 : ℕ) : ℝ) * (k : ℝ) := by push_cast; ring
  rwa [hcast] at hpack

/-- **The price of pure differential privacy.**  Any `ε`-differentially private estimator of the
mean of `n` bits that is accurate to within `α` with probability `2/3` must have
`α ≥ 1/(16 ε n)`.  In particular the `Θ(1/(ε n))` term in the excess-risk bound of
`RequestProject.QML.PrivateERM` cannot be removed. -/
theorem dp_mean_estimation_lower {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : (Fin n → Bool) → FinDist Ω) (est : Ω → ℝ) {ε α : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 8) (hεn : 1 ≤ ε * n)
    (hA : IsDP A ε)
    (hacc : ∀ S : Fin n → Bool, (2 : ℝ) / 3 ≤
      ∑ o ∈ Finset.univ.filter (fun o => |est o - boolMean S| ≤ α), (A S).prob o) :
    1 / (16 * ε * n) ≤ α := by
  by_contra hcon
  push_neg at hcon
  have hn' : (0 : ℝ) < n := by nlinarith
  have hn : 0 < n := by exact_mod_cast hn'
  set x : ℝ := 1 / (4 * ε) with hx
  have hx2 : 2 ≤ x := by
    rw [hx, le_div_iff₀ (by positivity)]
    linarith
  set k : ℕ := ⌊x⌋₊ with hkdef
  have hkle : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hkge : x / 2 ≤ (k : ℝ) := by
    have h := Nat.lt_floor_add_one x
    rw [← hkdef] at h
    linarith
  have h4k : (5 - 1 : ℕ) * k ≤ n := by
    have h : (4 : ℝ) * k ≤ n := by
      calc (4 : ℝ) * k ≤ 4 * x := by linarith
        _ = 1 / ε := by rw [hx]; field_simp
        _ ≤ n := by rw [div_le_iff₀ hε]; linarith
    have : (4 : ℕ) * k ≤ n := by exact_mod_cast h
    simpa using this
  have hxhalf : x / 2 = 1 / (8 * ε) := by
    rw [hx]; field_simp; ring
  have hsep : 2 * α < (k : ℝ) / n := by
    have hk8 : 1 / (8 * ε) ≤ (k : ℝ) := by rw [← hxhalf]; exact hkge
    have hdivmono : 1 / (8 * ε) / n ≤ (k : ℝ) / n := by gcongr
    have heq : 1 / (8 * ε) / n = 2 * (1 / (16 * ε * n)) := by
      field_simp; ring
    have : 2 * α < 2 * (1 / (16 * ε * n)) := by linarith
    linarith [hdivmono, heq.le, heq.ge]
  have hpack := dp_mean_estimation_packing (M := 5) A est hε.le hn hA hacc h4k hsep
  have hexpb : ((5 - 1 : ℕ) : ℝ) * k * ε ≤ 1 := by
    have h4 : ((5 - 1 : ℕ) : ℝ) = 4 := by norm_num
    rw [h4]
    calc (4 : ℝ) * k * ε ≤ 4 * x * ε := by nlinarith [hε.le, hkle]
      _ = 1 := by rw [hx]; field_simp
  have hle : Real.exp (((5 - 1 : ℕ) : ℝ) * (k : ℝ) * ε) ≤ Real.exp 1 := Real.exp_le_exp.2 hexpb
  have h9 := Real.exp_one_lt_d9
  norm_num at h9
  have h5 : ((5 : ℕ) : ℝ) * ((2 : ℝ) / 3) = 10 / 3 := by norm_num
  rw [h5] at hpack
  have hchain : (10 : ℝ) / 3 ≤ Real.exp 1 := le_trans hpack hle
  linarith

/-- **Barren plateaus obstruct private training.**

The per-record sensitivity of a parameter-shift gradient is set by the norm of the observable, not
by the magnitude `G` of the gradient itself.  Hence an `ε`-DP release of such a gradient is
accurate to a *relative* error better than `1/2` only if `n ≥ 1/(8 ε G)`.  In a barren plateau,
`G = 2^{-Ω(q)}`, so private training of the circuit requires `n = 2^{Ω(q)}/ε` records: the regime
of vanishing gradients is exactly the regime in which privacy noise swamps the signal. -/
theorem barren_plateau_private_sample_complexity {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : (Fin n → Bool) → FinDist Ω) (est : Ω → ℝ) {ε G α : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 8) (hεn : 1 ≤ ε * n) (hG : 0 < G) (hαG : α ≤ G / 2)
    (hA : IsDP A ε)
    (hacc : ∀ S : Fin n → Bool, (2 : ℝ) / 3 ≤
      ∑ o ∈ Finset.univ.filter (fun o => |est o - boolMean S| ≤ α), (A S).prob o) :
    1 / (8 * ε * G) ≤ n := by
  have hn' : (0 : ℝ) < n := by nlinarith
  have hlow := dp_mean_estimation_lower A est hε hεsmall hεn hA hacc
  have h1 : 1 / (16 * ε * n) ≤ G / 2 := le_trans hlow hαG
  rw [div_le_div_iff₀ (by positivity) (by norm_num)] at h1
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end DP

/-! ### The capacity term is not an artefact: a packing lower bound for the parameter cube -/

lemma paramDist_triangle {T : ℕ} (θ θ' θ'' : Fin T → ℝ) :
    paramDist θ θ'' ≤ paramDist θ θ' + paramDist θ' θ'' := by
  unfold paramDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  calc |θ k - θ'' k| ≤ |θ k - θ' k| + |θ' k - θ'' k| := abs_sub_le _ _ _
    _ = |θ k - θ' k| + |θ' k - θ'' k| := rfl

/-- Distinct grid points of the cube are `ℓ¹`-separated by at least `B/m`. -/
lemma paramDist_gridParam_ge {T m : ℕ} {B : ℝ} (hB : 0 < B) (hm : 0 < m)
    {j j' : Fin T → Fin (2 * m + 1)} (hne : j ≠ j') :
    B / m ≤ paramDist (gridParam T B m j) (gridParam T B m j') := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨k, hk⟩ : ∃ k, j k ≠ j' k := by
    by_contra hc
    push_neg at hc
    exact hne (funext hc)
  have hcoord : B / m ≤ |gridParam T B m j k - gridParam T B m j' k| := by
    have hne' : ((j k : ℕ) : ℝ) ≠ ((j' k : ℕ) : ℝ) := by
      intro hc
      exact hk (Fin.ext (by exact_mod_cast hc))
    have habs1 : (1 : ℝ) ≤ |((j k : ℕ) : ℝ) - ((j' k : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne hne' with h | h
      · rw [abs_of_nonpos (by linarith)]
        have : ((j k : ℕ) : ℝ) + 1 ≤ ((j' k : ℕ) : ℝ) := by
          have : (j k : ℕ) < (j' k : ℕ) := by exact_mod_cast h
          exact_mod_cast this
        linarith
      · rw [abs_of_nonneg (by linarith)]
        have : ((j' k : ℕ) : ℝ) + 1 ≤ ((j k : ℕ) : ℝ) := by
          have : (j' k : ℕ) < (j k : ℕ) := by exact_mod_cast h
          exact_mod_cast this
        linarith
    have heq : gridParam T B m j k - gridParam T B m j' k
        = (((j k : ℕ) : ℝ) - ((j' k : ℕ) : ℝ)) * (B / m) := by
      simp only [gridParam]
      field_simp
      ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ B / m)]
    nlinarith [div_nonneg hB.le hm'.le]
  calc B / m ≤ |gridParam T B m j k - gridParam T B m j' k| := hcoord
    _ ≤ paramDist (gridParam T B m j) (gridParam T B m j') := by
        refine Finset.single_le_sum
          (f := fun k => |gridParam T B m j k - gridParam T B m j' k|)
          (fun i _ => abs_nonneg _) (Finset.mem_univ k)

/-- **Metric entropy of the parameter cube, from below.**  Any `γ`-net of `[-B,B]^T` in the `ℓ¹`
distance with `2γ < B/m` has at least `(2m+1)^T` points.  The `T log(1/γ)` metric entropy that
drives the `√(T/n)` capacity term of the generalization bound is therefore intrinsic to the model
class, not an artefact of the particular net used. -/
theorem paramCube_net_card_lower {T m : ℕ} {B γ : ℝ} (hB : 0 < B) (hm : 0 < m)
    (hγ : 2 * γ < B / m)
    (N : Finset (Fin T → ℝ)) (hN : IsNet (paramCube T B) N γ) :
    (2 * m + 1) ^ T ≤ N.card := by
  classical
  have hmem : ∀ j : Fin T → Fin (2 * m + 1), gridParam T B m j ∈ paramCube T B :=
    gridParam_mem_cube hB.le hm
  choose f hf hfd using fun j => hN _ (hmem j)
  have hinj : Function.Injective f := by
    intro j j' hjj
    by_contra hne
    have h1 := paramDist_gridParam_ge hB hm hne
    have h2 : paramDist (gridParam T B m j) (gridParam T B m j') ≤ 2 * γ := by
      calc paramDist (gridParam T B m j) (gridParam T B m j')
          ≤ paramDist (gridParam T B m j) (f j) + paramDist (f j) (gridParam T B m j') :=
            paramDist_triangle _ _ _
        _ ≤ γ + γ := by
            refine add_le_add (hfd j) ?_
            rw [paramDist_comm, hjj]
            exact hfd j'
        _ = 2 * γ := by ring
    linarith
  have hsub : (Finset.univ.image f) ⊆ N := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨j, rfl⟩ := hx
    exact hf j
  have hcard : (Finset.univ.image f).card = (2 * m + 1) ^ T := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, card_gridIndex]
  calc (2 * m + 1) ^ T = (Finset.univ.image f).card := hcard.symm
    _ ≤ N.card := Finset.card_le_card hsub

end QML
