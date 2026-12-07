import RequestProject.QML.Privacy

/-!
# The circular discrete Laplace mechanism

This file supplies the noise distribution used by the *efficient* private learner of
`RequestProject.QML.EfficientMechanism`.  The exponential mechanism of
`RequestProject.QML.PrivateERM` enumerates `(2m+1)^T` grid points and is therefore not runnable;
the mechanism analysed here adds independent discrete noise to each of the `T` coordinates of an
integer-encoded parameter vector and runs in time `O(T)` given the (non-private) trained
parameter.

Discrete noise on a *finite* alphabet is what production differential-privacy systems actually
use, because it avoids floating-point attacks on continuous samplers.  The subtlety is
normalisation at the boundary of the alphabet: a truncated two-sided geometric distribution is not
exactly private.  We therefore use the *circular* (wrapped) discrete Laplace distribution on
`ZMod M`, whose normalising constant does not depend on the centre, and recover the usual "no
wrap-around" reading of the output afterwards by keeping the encoded parameters inside the middle
half of the alphabet (`RequestProject.QML.EfficientMechanism`).

Main results.

* `QML.DP.cdist` : the circular distance on `ZMod M`, and its triangle inequality.
* `QML.DP.dlap` : the wrapped discrete Laplace distribution with centre `b` and rate `α`.
* `QML.DP.dlap_prob_le` : moving the centre by `d` changes every probability by at most
  `exp (α · cdist d)`; this is the exact analogue of the Laplace density ratio bound.
* `QML.DP.dlap_tail_le` : the mass at circular distance at least `t` from the centre is at most
  `M · exp (−α t)`.
* `QML.DP.signedRep` : the representative in `(−M/2, M/2]`, with `cdist x = |signedRep x|`, used
  to decode a released alphabet element back to an integer.
-/

namespace QML

namespace DP

open Finset

variable {M : ℕ} [NeZero M]

/-! ### The circular distance -/

/-- The circular distance from `x` to `0` in `ZMod M`. -/
def cdist (x : ZMod M) : ℕ := min x.val (M - x.val)

omit [NeZero M] in
@[simp] lemma cdist_zero : cdist (0 : ZMod M) = 0 := by simp [cdist]

omit [NeZero M] in
lemma cdist_le_val (x : ZMod M) : cdist x ≤ x.val := min_le_left _ _

lemma two_mul_cdist_le (x : ZMod M) : 2 * cdist x ≤ M := by
  have := ZMod.val_lt x
  simp only [cdist]
  omega

/-- The triangle inequality for the circular distance. -/
lemma cdist_triangle (x y : ZMod M) : cdist (x + y) ≤ cdist x + cdist y := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have hadd : (x + y).val = (x.val + y.val) % M := ZMod.val_add x y
  have key : (x.val + y.val) % M
      = if x.val + y.val < M then x.val + y.val else x.val + y.val - M := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [cdist, hadd, key]
  split_ifs <;> omega

lemma cdist_neg (x : ZMod M) : cdist (-x) = cdist x := by
  have hx := ZMod.val_lt x
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hv : (-x).val = M - x.val := by rw [ZMod.neg_val]; simp [hx0]
    have hpos : 0 < x.val := by
      rcases Nat.eq_zero_or_pos x.val with h | h
      · exact absurd ((ZMod.val_eq_zero x).1 h) hx0
      · exact h
    simp only [cdist, hv]
    omega

lemma cdist_sub_comm (x y : ZMod M) : cdist (x - y) = cdist (y - x) := by
  rw [← cdist_neg (x - y), neg_sub]

/-! ### The wrapped discrete Laplace distribution -/

/-- The unnormalised weight `exp (−α · cdist x)`. -/
noncomputable def dlapW (α : ℝ) (x : ZMod M) : ℝ := Real.exp (-(α * cdist x))

omit [NeZero M] in
lemma dlapW_pos (α : ℝ) (x : ZMod M) : 0 < dlapW α x := Real.exp_pos _

omit [NeZero M] in
lemma dlapW_le_one {α : ℝ} (hα : 0 ≤ α) (x : ZMod M) : dlapW α x ≤ 1 := by
  refine Real.exp_le_one_iff.2 ?_
  have : (0 : ℝ) ≤ α * cdist x := by positivity
  linarith

/-- The normalising constant of the wrapped discrete Laplace distribution.  It does not depend on
the centre — this is the whole point of wrapping. -/
noncomputable def dlapZ (M : ℕ) [NeZero M] (α : ℝ) : ℝ := ∑ x : ZMod M, dlapW α x

lemma dlapZ_pos (α : ℝ) : 0 < dlapZ M α :=
  Finset.sum_pos (fun x _ => dlapW_pos α x) ⟨0, Finset.mem_univ 0⟩

lemma one_le_dlapZ (α : ℝ) : 1 ≤ dlapZ M α := by
  have h0 : dlapW α (0 : ZMod M) = 1 := by simp [dlapW]
  calc (1 : ℝ) = dlapW α (0 : ZMod M) := h0.symm
    _ ≤ ∑ x : ZMod M, dlapW α x :=
        Finset.single_le_sum (f := fun x : ZMod M => dlapW α x)
          (fun x _ => (dlapW_pos α x).le) (Finset.mem_univ 0)

lemma sum_dlapW_shift (α : ℝ) (b : ZMod M) : ∑ o : ZMod M, dlapW α (o - b) = dlapZ M α :=
  Fintype.sum_equiv (Equiv.subRight b) _ _ fun _ => rfl

/-- The **wrapped discrete Laplace distribution** with centre `b` and rate `α`. -/
noncomputable def dlap (M : ℕ) [NeZero M] (α : ℝ) (b : ZMod M) : FinDist (ZMod M) where
  prob o := dlapW α (o - b) / dlapZ M α
  prob_nonneg _ := le_of_lt (div_pos (dlapW_pos α _) (dlapZ_pos α))
  prob_sum := by rw [← Finset.sum_div, sum_dlapW_shift, div_self (ne_of_gt (dlapZ_pos α))]

lemma dlap_prob_apply (α : ℝ) (b o : ZMod M) :
    (dlap M α b).prob o = dlapW α (o - b) / dlapZ M α := rfl

/-- **The privacy ratio of the wrapped discrete Laplace distribution.**  Moving the centre from
`b'` to `b` multiplies every probability by at most `exp (α · cdist (b − b'))`. -/
lemma dlap_prob_le {α : ℝ} (hα : 0 ≤ α) (b b' o : ZMod M) :
    (dlap M α b).prob o ≤ Real.exp (α * cdist (b - b')) * (dlap M α b').prob o := by
  have htri : cdist (o - b') ≤ cdist (o - b) + cdist (b - b') := by
    have := cdist_triangle (o - b) (b - b')
    simpa using this
  have hw : dlapW α (o - b) ≤ Real.exp (α * cdist (b - b')) * dlapW α (o - b') := by
    simp only [dlapW, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hc : (cdist (o - b') : ℝ) ≤ (cdist (o - b) : ℝ) + (cdist (b - b') : ℝ) := by
      exact_mod_cast htri
    nlinarith
  have hZ := dlapZ_pos (M := M) α
  calc (dlap M α b).prob o = dlapW α (o - b) / dlapZ M α := rfl
    _ ≤ (Real.exp (α * cdist (b - b')) * dlapW α (o - b')) / dlapZ M α :=
        (div_le_div_iff_of_pos_right hZ).mpr hw
    _ = Real.exp (α * cdist (b - b')) * (dlap M α b').prob o := by
        rw [dlap_prob_apply]; ring

/-- **Tail bound.**  The probability that the released value is at circular distance at least `t`
from the centre is at most `M · exp (−α t)`.  (The sharp bound has `2/(1 − e^{−α})` in place of
`M`; the crude version suffices because `M` enters the final rate only inside a logarithm.) -/
lemma dlap_tail_le {α : ℝ} (hα : 0 ≤ α) (b : ZMod M) (t : ℕ) :
    ∑ o ∈ univ.filter (fun o : ZMod M => t ≤ cdist (o - b)), (dlap M α b).prob o
      ≤ M * Real.exp (-(α * t)) := by
  classical
  have hZ : (1 : ℝ) ≤ dlapZ M α := one_le_dlapZ α
  have hZ0 : 0 < dlapZ M α := dlapZ_pos α
  have hterm : ∀ o ∈ univ.filter (fun o : ZMod M => t ≤ cdist (o - b)),
      (dlap M α b).prob o ≤ Real.exp (-(α * t)) := by
    intro o ho
    have ht : t ≤ cdist (o - b) := by simpa using (Finset.mem_filter.1 ho).2
    have h1 : dlapW α (o - b) ≤ Real.exp (-(α * t)) := by
      refine Real.exp_le_exp.2 ?_
      have : (t : ℝ) ≤ (cdist (o - b) : ℝ) := by exact_mod_cast ht
      nlinarith
    calc (dlap M α b).prob o = dlapW α (o - b) / dlapZ M α := rfl
      _ ≤ dlapW α (o - b) / 1 := by
          refine div_le_div_of_nonneg_left (dlapW_pos α _).le one_pos hZ
      _ = dlapW α (o - b) := by ring
      _ ≤ Real.exp (-(α * t)) := h1
  calc ∑ o ∈ univ.filter (fun o : ZMod M => t ≤ cdist (o - b)), (dlap M α b).prob o
      ≤ ∑ _o ∈ univ.filter (fun o : ZMod M => t ≤ cdist (o - b)), Real.exp (-(α * t)) :=
        Finset.sum_le_sum hterm
    _ = (univ.filter (fun o : ZMod M => t ≤ cdist (o - b))).card * Real.exp (-(α * t)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ M * Real.exp (-(α * t)) := by
        have hcard : ((univ.filter (fun o : ZMod M => t ≤ cdist (o - b))).card : ℝ) ≤ M := by
          have : (univ.filter (fun o : ZMod M => t ≤ cdist (o - b))).card
              ≤ Fintype.card (ZMod M) := Finset.card_filter_le _ _
          have hcardM : Fintype.card (ZMod M) = M := ZMod.card M
          exact_mod_cast this.trans_eq hcardM
        exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le

/-! ### Decoding: the signed representative -/

/-- The representative of `x` in `(−M/2, M/2]`, as an integer. -/
def signedRep (x : ZMod M) : ℤ := if 2 * x.val ≤ M then (x.val : ℤ) else (x.val : ℤ) - M

lemma natAbs_signedRep (x : ZMod M) : (signedRep x).natAbs = cdist x := by
  have hx := ZMod.val_lt x
  simp only [signedRep, cdist]
  split_ifs with h <;> omega

lemma abs_signedRep (x : ZMod M) : |signedRep x| = (cdist x : ℤ) := by
  rw [Int.abs_eq_natAbs, natAbs_signedRep]

lemma intCast_signedRep (x : ZMod M) : ((signedRep x : ℤ) : ZMod M) = x := by
  simp only [signedRep]
  split_ifs with h <;> push_cast <;> simp [ZMod.natCast_val, ZMod.cast_id]

end DP

end QML
