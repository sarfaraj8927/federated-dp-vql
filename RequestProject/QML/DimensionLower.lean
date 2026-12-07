import RequestProject.QML.LowerBounds

/-!
# The dimension-dependent price of pure differential privacy: `Ω(T/(ε n))`

`RequestProject.QML.LowerBounds` proves the one-dimensional packing bound `Ω(1/(ε n))`, and left
the `T`-dependence of the *privacy* lower bound open.  This file closes that gap with a
`2^T`-point packing: the data sets are indexed by the `2^T` patterns `w ∈ {0,1}^T`, all of them
within Hamming distance `t` of a common base data set, and an accurate estimate of the empirical
mean vector identifies `w`.  The packing lemma `QML.DP.dp_packing` then forces
`2^T β ≤ exp (t ε)`, i.e. `t ≳ T/ε`; since the packing radius in the mean is `t/n`, the accuracy
of any `ε`-DP mechanism is at best

`α = Ω(T / (ε n))`.

Together with the `Ω(√(T/n))` statistical bound of `Assouad.lean`, this matches the `Õ(T/(εn))`
privacy term of the upper bound `QML.privateERM_excess_empRisk` in its dependence on both `T` and
`ε n`.

* `QML.DP.blockData`, `QML.DP.dataMean`, `QML.DP.dataMean_blockData` : the packing family and its
  empirical mean vector `(t/n) · w`;
* `QML.DP.dp_mean_vector_packing` : `2^T β ≤ exp (t ε)` whenever the mechanism is `α`-accurate
  with `2α < t/n`;
* `QML.DP.dp_mean_vector_lower` : the contrapositive, `t/n ≤ 2α`;
* `QML.DP.dp_mean_vector_lower_explicit` : the `Ω(T/(ε n))` rate, with the packing radius `t`
  chosen optimally.
-/

namespace QML

namespace DP

open Finset FinDist

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The packing family.  `blockData n t T w` is the data set of `n` records over the alphabet
`{0,1}^T` whose first `t` records all equal `w` and whose remaining records are `0`. -/
def blockData (n t T : ℕ) (w : Fin T → Bool) : Fin n → (Fin T → Bool) :=
  fun i => if i.val < t then w else fun _ => false

/-- The empirical mean vector of a data set of `{0,1}^T`-valued records. -/
noncomputable def dataMean {n T : ℕ} (S : Fin n → (Fin T → Bool)) : Fin T → ℝ :=
  fun k => (n : ℝ)⁻¹ * ∑ i, (if S i k then (1 : ℝ) else 0)

lemma card_filter_val_lt (n t : ℕ) :
    (Finset.univ.filter (fun i : Fin n => i.val < t)).card ≤ t := by
  classical
  have hsub : (Finset.univ.filter (fun i : Fin n => i.val < t)).image (fun i : Fin n => i.val)
      ⊆ Finset.range t := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact Finset.mem_range.2 hi
  have hinj : Set.InjOn (fun i : Fin n => i.val)
      (Finset.univ.filter (fun i : Fin n => i.val < t)) := fun a _ b _ hab => Fin.ext hab
  calc (Finset.univ.filter (fun i : Fin n => i.val < t)).card
      = ((Finset.univ.filter (fun i : Fin n => i.val < t)).image (fun i : Fin n => i.val)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range t).card := Finset.card_le_card hsub
    _ = t := Finset.card_range t

lemma card_filter_val_lt_eq {n t : ℕ} (ht : t ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < t)).card = t := by
  classical
  refine le_antisymm (card_filter_val_lt n t) ?_
  have himg : Finset.range t ⊆
      (Finset.univ.filter (fun i : Fin n => i.val < t)).image (fun i : Fin n => i.val) := by
    intro x hx
    have hxt : x < t := Finset.mem_range.1 hx
    exact Finset.mem_image.2 ⟨⟨x, lt_of_lt_of_le hxt ht⟩, by simp [hxt], rfl⟩
  calc t = (Finset.range t).card := (Finset.card_range t).symm
    _ ≤ ((Finset.univ.filter (fun i : Fin n => i.val < t)).image
          (fun i : Fin n => i.val)).card := Finset.card_le_card himg
    _ ≤ (Finset.univ.filter (fun i : Fin n => i.val < t)).card := Finset.card_image_le

/-- Every member of the packing family is within Hamming distance `t` of the all-zero data set. -/
lemma diffCount_blockData {n t T : ℕ} (w : Fin T → Bool) :
    diffCount (fun _ : Fin n => (fun _ : Fin T => false)) (blockData n t T w) ≤ t := by
  classical
  refine le_trans (Finset.card_le_card ?_) (card_filter_val_lt n t)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  by_contra hlt
  exact hi (by simp [blockData, hlt])

/-- The empirical mean vector of `blockData n t T w` is `(t/n) · w`. -/
lemma dataMean_blockData {n t T : ℕ} (ht : t ≤ n) (w : Fin T → Bool) (k : Fin T) :
    dataMean (blockData n t T w) k = (t : ℝ) / n * (if w k then (1 : ℝ) else 0) := by
  classical
  by_cases hw : w k
  · have hsum : ∑ i : Fin n, (if blockData n t T w i k then (1 : ℝ) else 0)
        = ((Finset.univ.filter (fun i : Fin n => i.val < t)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.val < t <;> simp [blockData, hi, hw]
    rw [dataMean, hsum, card_filter_val_lt_eq ht, if_pos hw]
    rw [mul_one]
    exact (div_eq_inv_mul _ _).symm
  · have hsum : ∑ i : Fin n, (if blockData n t T w i k then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by by_cases hi : i.val < t <;> simp [blockData, hi, hw]
    rw [dataMean, hsum, if_neg hw]
    ring

/-- **The `2^T`-point packing bound for pure `ε`-DP.**  If an `ε`-differentially private mechanism
estimates the empirical mean vector of the `2^T` packing data sets `blockData n t T w` to `ℓ^∞`
accuracy `α` with confidence `β` (witnessed by the confidence sets `G w`), and the accuracy beats
half the packing radius `t/n`, then `2^T β ≤ exp (t ε)`. -/
theorem dp_mean_vector_packing {n t T : ℕ} {A : (Fin n → (Fin T → Bool)) → FinDist Ω} {ε : ℝ}
    (hA : IsDP A ε) (hε : 0 ≤ ε) (est : Ω → Fin T → ℝ) {α β : ℝ}
    (G : (Fin T → Bool) → Finset Ω)
    (hG : ∀ w, ∀ o ∈ G w, ∀ k, |est o k - dataMean (blockData n t T w) k| ≤ α)
    (hβ : ∀ w, β ≤ ∑ o ∈ G w, (A (blockData n t T w)).prob o)
    (ht : t ≤ n) (hα : 2 * α < (t : ℝ) / n) :
    (2 : ℝ) ^ T * β ≤ Real.exp (t * ε) := by
  classical
  have htn : (0 : ℝ) ≤ (t : ℝ) / n := by positivity
  -- distinct patterns give disjoint confidence sets
  have hdisj : ∀ w w' : Fin T → Bool, w ≠ w' → Disjoint (G w) (G w') := by
    intro w w' hne
    rw [Finset.disjoint_left]
    intro o ho ho'
    obtain ⟨k, hk⟩ : ∃ k, w k ≠ w' k := by
      by_contra hc
      push_neg at hc
      exact hne (funext hc)
    have h1 := hG w o ho k
    have h2 := hG w' o ho' k
    rw [dataMean_blockData ht] at h1
    rw [dataMean_blockData ht] at h2
    have hsep : |(t : ℝ) / n * (if w k then (1 : ℝ) else 0)
        - (t : ℝ) / n * (if w' k then (1 : ℝ) else 0)| = (t : ℝ) / n := by
      rcases Bool.eq_false_or_eq_true (w k) with hw | hw <;>
        rcases Bool.eq_false_or_eq_true (w' k) with hw' | hw'
      · exact absurd (hw.trans hw'.symm) hk
      · simp only [hw, hw', if_false, if_true, mul_one, mul_zero, sub_zero, Bool.false_eq_true]
        exact abs_of_nonneg htn
      · simp only [hw, hw', if_false, if_true, mul_one, mul_zero, zero_sub, abs_neg,
          Bool.false_eq_true]
        exact abs_of_nonneg htn
      · exact absurd (hw.trans hw'.symm) hk
    have h3 : |(t : ℝ) / n * (if w k then (1 : ℝ) else 0) - est o k| ≤ α := by
      rwa [abs_sub_comm]
    have htri := abs_sub_le ((t : ℝ) / n * (if w k then (1 : ℝ) else 0)) (est o k)
      ((t : ℝ) / n * (if w' k then (1 : ℝ) else 0))
    rw [hsep] at htri
    linarith
  -- reindex by `Fin (2^T)` and apply the packing lemma
  have hcard : Fintype.card (Fin T → Bool) = 2 ^ T := by simp
  let e : (Fin T → Bool) ≃ Fin (2 ^ T) := Fintype.equivFinOfCardEq hcard
  have hpack := dp_packing (A := A) (ε := ε) hA hε (M := 2 ^ T) (k := t)
    (fun _ : Fin n => (fun _ : Fin T => false)) (fun j => blockData n t T (e.symm j))
    (fun j => diffCount_blockData _) (fun j => G (e.symm j))
    (fun j j' hjj' => hdisj _ _ (e.symm.injective.ne hjj'))
    (fun j => hβ (e.symm j))
  simpa using hpack

/-- **The `Ω(T/(ε n))` accuracy floor for pure `ε`-DP**, in contrapositive form: if the packing
`2^T β` beats the privacy budget `exp (t ε)`, then no `ε`-DP mechanism can estimate the empirical
mean vector to `ℓ^∞` accuracy better than half the packing radius `t/n`. -/
theorem dp_mean_vector_lower {n t T : ℕ} {A : (Fin n → (Fin T → Bool)) → FinDist Ω} {ε : ℝ}
    (hA : IsDP A ε) (hε : 0 ≤ ε) (est : Ω → Fin T → ℝ) {α β : ℝ}
    (G : (Fin T → Bool) → Finset Ω)
    (hG : ∀ w, ∀ o ∈ G w, ∀ k, |est o k - dataMean (blockData n t T w) k| ≤ α)
    (hβ : ∀ w, β ≤ ∑ o ∈ G w, (A (blockData n t T w)).prob o)
    (ht : t ≤ n) (hne : Real.exp (t * ε) < (2 : ℝ) ^ T * β) :
    (t : ℝ) / n ≤ 2 * α := by
  by_contra hcon
  push_neg at hcon
  exact absurd (dp_mean_vector_packing hA hε est G hG hβ ht hcon) (not_le.2 hne)

/-- **The `Ω(T / (ε n))` lower bound.**  Choosing the packing radius optimally, at
`t = ⌈(T log 2 + log β)/ε⌉ - 1`, every `ε`-differentially private estimator of the empirical mean
vector of a `T`-dimensional data set of `n` records has `ℓ^∞` error at least

`α ≥ ((T log 2 + log β)/ε - 1) / (2 n)`,

which is `Ω(T/(ε n))` at a constant confidence level `β`.  The hypothesis `hn` says only that the
optimal packing radius fits inside the data set; outside that regime privacy is free. -/
theorem dp_mean_vector_lower_explicit {n T : ℕ} {A : (Fin n → (Fin T → Bool)) → FinDist Ω}
    {ε β : ℝ} (hA : IsDP A ε) (hε : 0 < ε) (hβ0 : 0 < β) (hn0 : 0 < n)
    (est : Ω → Fin T → ℝ) {α : ℝ}
    (hx : 0 < (T * Real.log 2 + Real.log β) / ε)
    (hn : ⌈(T * Real.log 2 + Real.log β) / ε⌉₊ - 1 ≤ n)
    (G : (Fin T → Bool) → Finset Ω)
    (hG : ∀ w, ∀ o ∈ G w,
      ∀ k, |est o k - dataMean (blockData n (⌈(T * Real.log 2 + Real.log β) / ε⌉₊ - 1) T w) k|
        ≤ α)
    (hβ : ∀ w, β ≤ ∑ o ∈ G w,
      (A (blockData n (⌈(T * Real.log 2 + Real.log β) / ε⌉₊ - 1) T w)).prob o) :
    ((T * Real.log 2 + Real.log β) / ε - 1) / (2 * n) ≤ α := by
  set x : ℝ := (T * Real.log 2 + Real.log β) / ε with hxdef
  set t : ℕ := ⌈x⌉₊ - 1 with htdef
  have hceil1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_ceil_iff.2 hx
  have htcast : (t : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
    rw [htdef, Nat.cast_sub hceil1, Nat.cast_one]
  have hlt : (t : ℝ) < x := by
    have hc := Nat.ceil_lt_add_one (le_of_lt hx)
    rw [htcast]
    linarith
  have hge : x - 1 ≤ (t : ℝ) := by
    have hc := Nat.le_ceil x
    rw [htcast]
    linarith
  have hne : Real.exp (t * ε) < (2 : ℝ) ^ T * β := by
    have hteps : (t : ℝ) * ε < T * Real.log 2 + Real.log β := by
      have h := hlt
      rw [hxdef] at h
      exact (lt_div_iff₀ hε).1 h
    have hrhs : (2 : ℝ) ^ T * β = Real.exp (T * Real.log 2 + Real.log β) := by
      rw [Real.exp_add, Real.exp_log hβ0]
      congr 1
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hrhs]
    exact Real.exp_lt_exp.2 hteps
  have hmain := dp_mean_vector_lower hA hε.le est G hG hβ hn hne
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [div_le_iff₀ hnR] at hmain
  rw [div_le_iff₀ (by positivity)]
  linarith

end DP

end QML
