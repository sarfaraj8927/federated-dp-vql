import RequestProject.QML.PrivateMinimax

set_option maxHeartbeats 2000000

/-!
# The dense hard family: distribution and coupling (week 2, item 1)

`docs/DENSE_EPS_DELTA.md` (week-1 outcome) defines the dense candidate family and records
that the coupling, label correlation and per-coordinate separation all scale as `1/sqrt(T)`
while the endpoint gap tends to a constant.  This file formalizes the family itself:

* `denseNoiseDist` — common randomness `(x, fallback, tilt)` with `x` uniform over sign
  vectors, the tilt firing with probability `gamma`;
* `denseEncode w` — the record `(x, y)` with `y = sign(<w,x>)` when the tilt fires and the
  fallback label otherwise, so `P(y = sign(<w,x>)) = (1+gamma)/2`;
* `denseDist` — the pushforward, the dense analogue of `hardDist`;
* `denseEncode_flip_ne_iff` — the two encodings differ iff the tilt fires and the signs
  differ (the analogue of `encode_flip_ne_iff`);
* `expect_denseNoise_disagree` — the exact one-record disagreement probability under the
  coupling: `gamma` times the fraction of sign vectors whose sign flips.

The readout is the X observable of the same-axis re-uploading circuit
(`sin(<theta,x>/sqrt(T))`); with the Z observable the output is even in `x` and the risk is
identically `1/2`, so the odd observable is part of the definition (see the audit note).
The anti-concentration bound on the sign-flip fraction and the fingerprinting transfer are
the next steps and are not claimed here.
-/

namespace QML

open Finset

section Dense

variable {T : ℕ}

/-- The signed score of a pattern: the sign of `sum_k (w_k x_k)` as `+1`/`-1` over the
integers (ties, score zero, count as `+`). -/
def denseSign (w x : Fin T → Bool) : Bool :=
  decide (0 ≤ ∑ k, if w k = x k then (1 : ℤ) else -1)

/-- The common randomness source of the dense coupling: a uniform sign vector, a fallback
label, and a tilt flag firing with probability `gamma`. -/
noncomputable def denseNoiseDist (T : ℕ) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    FinDist ((Fin T → Bool) × Bool × Bool) where
  prob r := (bif r.2.2 then γ else 1 - γ) / (2 : ℝ) ^ (T + 1)
  prob_nonneg r := by
    cases hr : r.2.2
    · simp only [Bool.cond_false]
      exact div_nonneg (by linarith) (by positivity)
    · simp only [Bool.cond_true]
      exact div_nonneg hγ0 (by positivity)
  prob_sum := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ _x : Fin T → Bool,
        (∑ cb : Bool × Bool, (bif cb.2 then γ else 1 - γ) / (2 : ℝ) ^ (T + 1))
          = 1 / (2 : ℝ) ^ T := by
      intro _x
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
      field_simp
      ring
    rw [Finset.sum_congr rfl fun x _ => hinner x]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_pi]

/-- Decoding the common randomness into a dense record for pattern `w`: the label is the
sign of the score when the tilt fires, else the fallback. -/
def denseEncode (w : Fin T → Bool) (r : (Fin T → Bool) × Bool × Bool) :
    (Fin T → Bool) × Bool :=
  (r.1, bif r.2.2 then denseSign w r.1 else r.2.1)

/-- **The dense hard distribution.**  A uniform sign vector with a label agreeing with
`sign(<w,x>)` with probability `(1+gamma)/2`. -/
noncomputable def denseDist (T : ℕ) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (w : Fin T → Bool) : FinDist ((Fin T → Bool) × Bool) :=
  (denseNoiseDist T γ hγ0 hγ1).map (denseEncode w)

/-- The two decodings differ exactly when the tilt fires and the signs differ. -/
lemma denseEncode_flip_ne_iff (k : Fin T) (w : Fin T → Bool)
    (r : (Fin T → Bool) × Bool × Bool) :
    denseEncode w r ≠ denseEncode (flipPat k w) r
      ↔ (r.2.2 = true ∧ denseSign w r.1 ≠ denseSign (flipPat k w) r.1) := by
  cases ht : r.2.2
  · simp [denseEncode, ht]
  · simp [denseEncode, ht, Prod.mk.injEq]

/-- **The coupling disagreement probability, exactly.**  Under the common randomness, the
two dense records for patterns differing in one coordinate disagree with probability
`gamma` times the fraction of sign vectors whose signed score flips. -/
lemma expect_denseNoise_disagree {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : Fin T)
    (w : Fin T → Bool) :
    (denseNoiseDist T γ hγ0 hγ1).expect
        (fun r => if denseEncode w r = denseEncode (flipPat k w) r then 0 else 1)
      = γ * ((Finset.univ.filter
          fun x => denseSign w x ≠ denseSign (flipPat k w) x).card : ℝ) / (2 : ℝ) ^ T := by
  classical
  have hpt : ∀ r : (Fin T → Bool) × Bool × Bool,
      (denseNoiseDist T γ hγ0 hγ1).prob r
        * (if denseEncode w r = denseEncode (flipPat k w) r then (0 : ℝ) else 1)
      = (γ / (2 : ℝ) ^ (T + 1))
        * (if denseSign w r.1 ≠ denseSign (flipPat k w) r.1 then (1 : ℝ) else 0)
        * (if r.2.2 = true then (1 : ℝ) else 0) := by
    intro r
    cases ht : r.2.2
    · simp [denseNoiseDist, denseEncode, ht]
    · by_cases hs : denseSign w r.1 = denseSign (flipPat k w) r.1 <;>
        simp [denseNoiseDist, denseEncode, ht, hs]
  have hcard : (∑ x : Fin T → Bool,
        if denseSign w x ≠ denseSign (flipPat k w) x then (1 : ℝ) else 0)
      = ((Finset.univ.filter
          fun x => denseSign w x ≠ denseSign (flipPat k w) x).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  calc (denseNoiseDist T γ hγ0 hγ1).expect
        (fun r => if denseEncode w r = denseEncode (flipPat k w) r then 0 else 1)
      = ∑ x : Fin T → Bool, ∑ cb : Bool × Bool,
          (γ / (2 : ℝ) ^ (T + 1))
            * (if denseSign w x ≠ denseSign (flipPat k w) x then (1 : ℝ) else 0)
            * (if cb.2 = true then (1 : ℝ) else 0) := by
        rw [FinDist.expect, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun cb _ => hpt (x, cb)
    _ = ∑ x : Fin T → Bool, (γ / (2 : ℝ) ^ T)
          * (if denseSign w x ≠ denseSign (flipPat k w) x then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_bool, Bool.false_eq_true, if_false, if_true,
          mul_zero, add_zero, zero_add]
        field_simp
        ring
    _ = γ * ((Finset.univ.filter
          fun x => denseSign w x ≠ denseSign (flipPat k w) x).card : ℝ) / (2 : ℝ) ^ T := by
        rw [← Finset.mul_sum, hcard]
        ring

end Dense

section CentralBound

/-- Squared form of the even central binomial bound:
`(C(2m,m)/4^m)^2 <= 1/(3m+1)`, by induction on `m` using
`Nat.succ_mul_centralBinom_succ`. -/
lemma central_sq_le (m : ℕ) :
    ((Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m) ^ 2 ≤ 1 / (3 * (m : ℝ) + 1) := by
  induction m with
  | zero => simp [Nat.centralBinom_zero]
  | succ m ih =>
      push_cast
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hrec : ((m : ℝ) + 1) * (Nat.centralBinom (m + 1) : ℝ)
          = 2 * (2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ m
      have hcent : (Nat.centralBinom (m + 1) : ℝ)
          = (2 * (2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ)) / ((m : ℝ) + 1) := by
        rw [eq_div_iff (by positivity : ((m : ℝ) + 1) ≠ 0)]
        linarith [hrec]
      have hratio : ((Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1)) ^ 2
          = ((Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m) ^ 2
            * ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 := by
        rw [hcent, pow_succ]
        field_simp
        ring
      have hpoly : ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2
          ≤ (3 * (m : ℝ) + 1) / (3 * (m : ℝ) + 4) := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith [hm]
      have h3m1 : (0 : ℝ) < 3 * (m : ℝ) + 1 := by positivity
      calc ((Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1)) ^ 2
          = ((Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m) ^ 2
            * ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 := hratio
        _ ≤ (1 / (3 * (m : ℝ) + 1)) * ((3 * (m : ℝ) + 1) / (3 * (m : ℝ) + 4)) :=
          mul_le_mul ih hpoly (by positivity) (by positivity)
        _ = 1 / (3 * ((m : ℝ) + 1) + 1) := by
          field_simp
          ring

/-- Even central binomial bound: `C(2m,m)/4^m <= 1/sqrt(3m+1)`. -/
lemma centralBinom_div_four_pow_le (m : ℕ) :
    (Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m ≤ 1 / Real.sqrt (3 * (m : ℝ) + 1) := by
  have hnn : (0 : ℝ) ≤ (Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m := by positivity
  have hle : (Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m
      ≤ Real.sqrt (1 / (3 * (m : ℝ) + 1)) := by
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt (central_sq_le m)
  rwa [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one] at hle

/-- Odd case: `C(2m+1,m)/2^(2m+1) <= 1/sqrt(3m+1)`.  The odd central probability equals
the even one at `m+1` exactly (`C(2m+2,m+1) = 2 * C(2m+1,m)` by Pascal and symmetry), so
it inherits `centralBinom_div_four_pow_le (m+1)` and the weaker denominator. -/
lemma oddChoose_div_two_pow_le (m : ℕ) :
    ((2 * m + 1).choose m : ℝ) / (2 : ℝ) ^ (2 * m + 1)
      ≤ 1 / Real.sqrt (3 * (m : ℝ) + 1) := by
  have hid : Nat.centralBinom (m + 1) = 2 * (2 * m + 1).choose m := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
    rw [h1, Nat.choose_succ_succ' (2 * m + 1) m, Nat.choose_symm_half m]
    ring
  have hidR : (Nat.centralBinom (m + 1) : ℝ)
      = 2 * ((2 * m + 1).choose m : ℝ) := by exact_mod_cast hid
  have h4 : (4 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (2 * m + 2) := by
    have h22 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h22, ← pow_mul]
    congr 1
    ring
  have heq : ((2 * m + 1).choose m : ℝ) / (2 : ℝ) ^ (2 * m + 1)
      = (Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) := by
    rw [h4, hidR]
    have hpow : (2 : ℝ) ^ (2 * m + 2) = 2 * (2 : ℝ) ^ (2 * m + 1) := by
      have hexp : 2 * m + 2 = (2 * m + 1) + 1 := by ring
      rw [hexp, pow_succ]
      ring
    rw [hpow, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hcent := centralBinom_div_four_pow_le (m + 1)
  push_cast at hcent
  have hle : Real.sqrt (3 * (m : ℝ) + 1)
      ≤ Real.sqrt (3 * ((m : ℝ) + 1) + 1) :=
    Real.sqrt_le_sqrt (by have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith)
  have hpos : (0 : ℝ) < Real.sqrt (3 * (m : ℝ) + 1) := by positivity
  rw [heq]
  exact le_trans hcent (one_div_le_one_div_of_le hpos hle)

end CentralBound

end QML
