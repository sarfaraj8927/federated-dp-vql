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
  coupling: `gamma` times the fraction of sign vectors whose sign flips;
* `denseSign_flip_ne_iff` — the signs differ iff the rest score lies in the boundary band
  `{-1, 0}`;
* `card_filter_denseMatches` — exactly `2 * C(T-1, t)` sign vectors have `t` matches
  outside `k`;
* `expect_dense_disagree_le` — the anti-concentration bound: the disagreement probability
  is at most `gamma / sqrt(3 * floor((T-1)/2) + 1)`, i.e. `O(gamma / sqrt(T))` with an
  explicit constant.

The readout is the X observable of the same-axis re-uploading circuit
(`sin(<theta,x>/sqrt(T))`); with the Z observable the output is even in `x` and the risk is
identically `1/2`, so the odd observable is part of the definition (see the audit note).
The fingerprinting transfer is the next step and is not claimed here.
-/

namespace QML

open Finset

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

/-- Per-coordinate signed alignment of pattern and record. -/
def denseTerm (w x : Fin T → Bool) (j : Fin T) : ℤ :=
  if w j = x j then 1 else -1

/-- Signed score over all coordinates except `k`. -/
def denseRest (w x : Fin T → Bool) (k : Fin T) : ℤ :=
  ∑ j ∈ Finset.univ.erase k, denseTerm w x j

/-- Number of agreeing coordinates outside `k`. -/
def denseMatches (w x : Fin T → Bool) (k : Fin T) : ℕ :=
  ((Finset.univ.erase k).filter fun j => w j = x j).card

lemma denseTerm_cases (w x : Fin T → Bool) (j : Fin T) :
    denseTerm w x j = 1 ∨ denseTerm w x j = -1 := by
  unfold denseTerm
  by_cases h : w j = x j <;> simp [h]

/-- Flipping coordinate `k` negates exactly the `k`-th alignment term. -/
lemma denseTerm_flip (k : Fin T) (w x : Fin T → Bool) (j : Fin T) :
    denseTerm (flipPat k w) x j
      = if j = k then -denseTerm w x j else denseTerm w x j := by
  by_cases hj : j = k
  · subst hj
    rw [if_pos rfl]
    unfold denseTerm
    rw [flipPat_self]
    cases hw : w j <;> cases hx : x j <;> simp [hw, hx]
  · rw [if_neg hj]
    unfold denseTerm
    rw [flipPat_of_ne hj]

lemma score_decomp (k : Fin T) (w x : Fin T → Bool) :
    (∑ j, if w j = x j then (1 : ℤ) else -1)
      = denseRest w x k + denseTerm w x k := by
  have h : denseTerm w x k
        + (∑ j ∈ Finset.univ.erase k, denseTerm w x j)
      = ∑ j, denseTerm w x j :=
    Finset.add_sum_erase Finset.univ (fun j => denseTerm w x j) (Finset.mem_univ k)
  show (∑ j, denseTerm w x j) = denseRest w x k + denseTerm w x k
  unfold denseRest
  omega

lemma score_flip_decomp (k : Fin T) (w x : Fin T → Bool) :
    (∑ j, if flipPat k w j = x j then (1 : ℤ) else -1)
      = denseRest w x k - denseTerm w x k := by
  have h : denseTerm (flipPat k w) x k
        + (∑ j ∈ Finset.univ.erase k, denseTerm (flipPat k w) x j)
      = ∑ j, denseTerm (flipPat k w) x j :=
    Finset.add_sum_erase Finset.univ (fun j => denseTerm (flipPat k w) x j)
      (Finset.mem_univ k)
  have hk : denseTerm (flipPat k w) x k = -denseTerm w x k := by
    rw [denseTerm_flip]
    simp
  have herase : (∑ j ∈ Finset.univ.erase k, denseTerm (flipPat k w) x j)
      = denseRest w x k := by
    unfold denseRest
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [denseTerm_flip, if_neg (Finset.mem_erase.mp hj).1]
  show (∑ j, denseTerm (flipPat k w) x j)
    = denseRest w x k - denseTerm w x k
  rw [← h, hk, herase]
  ring

/-- Flipping coordinate `k` changes the signed label iff the score over the remaining
coordinates is `-1` or `0` (the boundary band), for either value of the flipped term. -/
lemma denseSign_flip_ne_iff (k : Fin T) (w x : Fin T → Bool) :
    denseSign w x ≠ denseSign (flipPat k w) x
      ↔ (denseRest w x k = -1 ∨ denseRest w x k = 0) := by
  have e1 : denseSign w x
      = decide (0 ≤ denseRest w x k + denseTerm w x k) := by
    unfold denseSign
    rw [score_decomp]
  have e2 : denseSign (flipPat k w) x
      = decide (0 ≤ denseRest w x k - denseTerm w x k) := by
    unfold denseSign
    rw [score_flip_decomp]
  have ha := denseTerm_cases w x k
  rw [e1, e2]
  by_cases h1 : 0 ≤ denseRest w x k + denseTerm w x k <;>
    by_cases h2 : 0 ≤ denseRest w x k - denseTerm w x k <;>
    simp [h1, h2] <;>
    omega

/-- The rest score in terms of the match count: `2 * matches - (T - 1)`. -/
lemma denseRest_eq (k : Fin T) (w x : Fin T → Bool) :
    denseRest w x k
      = 2 * (denseMatches w x k : ℤ) - ((Finset.univ.erase k).card : ℤ) := by
  have h1 : ∀ j : Fin T, denseTerm w x j
      = 2 * (if w j = x j then (1 : ℤ) else 0) - 1 := by
    intro j
    by_cases h : w j = x j <;> simp [denseTerm, h]
  unfold denseRest denseMatches
  calc (∑ j ∈ Finset.univ.erase k, denseTerm w x j)
      = ∑ j ∈ Finset.univ.erase k,
          (2 * (if w j = x j then (1 : ℤ) else 0) - 1) :=
        Finset.sum_congr rfl fun j _ => h1 j
    _ = 2 * (∑ j ∈ Finset.univ.erase k, if w j = x j then (1 : ℤ) else 0)
          - ((Finset.univ.erase k).card : ℤ) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp
    _ = 2 * (((Finset.univ.erase k).filter fun j => w j = x j).card : ℤ)
          - ((Finset.univ.erase k).card : ℤ) := by
        rw [← Finset.sum_filter]
        simp

/-- **Exact boundary count.**  For fixed `k`, exactly `2 * C(T-1, t)` sign vectors have
`t` matches with `w` outside `k`: the matching subset of the remaining coordinates
(`C(T-1, t)` choices) times the free value at `k`. -/
lemma card_filter_denseMatches (k : Fin T) (w : Fin T → Bool) (t : ℕ) :
    ((Finset.univ.filter fun x => denseMatches w x k = t).card)
      = 2 * Nat.choose (T - 1) t := by
  classical
  have herase : (Finset.univ.erase k).card = T - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin]
  have hbij : (Finset.univ.filter fun x => denseMatches w x k = t).card
      = ((Finset.powersetCard t (Finset.univ.erase k))
          ×ˢ (Finset.univ : Finset Bool)).card := by
    refine Finset.card_bij
      (fun x _ => ((Finset.univ.erase k).filter (fun j => w j = x j), x k)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_univ _⟩
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.filter_subset _ _, hx.2⟩
    · intro x _ y _ hxy
      change ((Finset.univ.erase k).filter (fun j => w j = x j), x k)
        = ((Finset.univ.erase k).filter (fun j => w j = y j), y k) at hxy
      rw [Prod.mk.injEq] at hxy
      obtain ⟨hf, hk⟩ := hxy
      funext j
      by_cases hj : j = k
      · subst hj
        exact hk
      · have hje : j ∈ Finset.univ.erase k :=
          Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
        have hiff : (w j = x j) ↔ (w j = y j) := by
          have hmem := Finset.ext_iff.mp hf j
          simp only [Finset.mem_filter, hje, true_and] at hmem
          exact hmem
        cases hw : w j <;> cases hxj : x j <;> cases hyj : y j <;> simp_all
    · intro p hp
      obtain ⟨s, b⟩ := p
      rw [Finset.mem_product] at hp
      obtain ⟨hp1, -⟩ := hp
      rw [Finset.mem_powersetCard] at hp1
      obtain ⟨hsub, hcard⟩ := hp1
      set x0 : Fin T → Bool :=
        fun j => if j = k then b else if j ∈ s then w j else !w j with hx0
      have hfilter : (Finset.univ.erase k).filter (fun j => w j = x0 j) = s := by
        ext j
        simp only [Finset.mem_filter]
        by_cases hjk : j = k
        · subst hjk
          have hks : j ∉ s :=
            fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
          simp [Finset.mem_erase, hks]
        · by_cases hjs : j ∈ s
          · have hxj : x0 j = w j := by simp [hx0, hjk, hjs]
            simp [Finset.mem_erase, hjk, hjs, hxj]
          · have hxj : x0 j = !w j := by simp [hx0, hjk, hjs]
            have hne : ¬ (w j = x0 j) := by
              rw [hxj]
              cases hw : w j <;> simp [hw]
            simp [Finset.mem_erase, hjk, hjs, hne]
      refine ⟨x0, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        show denseMatches w x0 k = t
        unfold denseMatches
        rw [hfilter, hcard]
      · apply Prod.ext
        · exact hfilter
        · simp [hx0]
  rw [hbij, Finset.card_product, Finset.card_powersetCard, herase, Finset.card_univ,
    Fintype.card_bool]
  ring

/-- Odd case `T = 2m+1`: the sign-flipping sign vectors are exactly those with `m`
matches outside `k` (rest score `0`), so their number is `2 * C(2m, m)`. -/
lemma denseFlip_card_of_odd (k : Fin T) (w : Fin T → Bool) {m : ℕ}
    (hT : T = 2 * m + 1) :
    ((Finset.univ.filter fun x => denseSign w x ≠ denseSign (flipPat k w) x).card)
      = 2 * Nat.choose (2 * m) m := by
  have herase : ((Finset.univ.erase k).card : ℤ) = 2 * (m : ℤ) := by
    have hnat : (Finset.univ.erase k).card = 2 * m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin, hT]
      omega
    exact_mod_cast hnat
  have hset : (Finset.univ.filter fun x =>
        denseSign w x ≠ denseSign (flipPat k w) x)
      = Finset.univ.filter fun x => denseMatches w x k = m := by
    refine Finset.filter_congr fun x _ => ?_
    rw [denseSign_flip_ne_iff, denseRest_eq, herase]
    omega
  rw [hset, card_filter_denseMatches]
  congr 2
  omega

/-- Even case `T = 2m+2`: the sign-flipping sign vectors are exactly those with `m`
matches outside `k` (rest score `-1`), so their number is `2 * C(2m+1, m)`. -/
lemma denseFlip_card_of_even (k : Fin T) (w : Fin T → Bool) {m : ℕ}
    (hT : T = 2 * m + 2) :
    ((Finset.univ.filter fun x => denseSign w x ≠ denseSign (flipPat k w) x).card)
      = 2 * Nat.choose (2 * m + 1) m := by
  have herase : ((Finset.univ.erase k).card : ℤ) = 2 * (m : ℤ) + 1 := by
    have hnat : (Finset.univ.erase k).card = 2 * m + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin, hT]
      omega
    exact_mod_cast hnat
  have hset : (Finset.univ.filter fun x =>
        denseSign w x ≠ denseSign (flipPat k w) x)
      = Finset.univ.filter fun x => denseMatches w x k = m := by
    refine Finset.filter_congr fun x _ => ?_
    rw [denseSign_flip_ne_iff, denseRest_eq, herase]
    omega
  rw [hset, card_filter_denseMatches]
  congr 2
  omega

/-- **Anti-concentration, fraction form.**  The fraction of sign vectors whose signed
label flips when coordinate `k` of the pattern flips is at most
`1 / sqrt(3 * floor((T-1)/2) + 1)`. -/
lemma denseFlip_fraction_le (k : Fin T) (w : Fin T → Bool) :
    (((Finset.univ.filter fun x =>
        denseSign w x ≠ denseSign (flipPat k w) x).card : ℝ) / (2 : ℝ) ^ T)
      ≤ 1 / Real.sqrt (3 * (((T - 1) / 2 : ℕ) : ℝ) + 1) := by
  have hT1 : 1 ≤ T := by
    have hk := k.2
    omega
  rcases Nat.even_or_odd T with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- Even: T = 2m'+2
    have hm1 : 1 ≤ m := by omega
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hT : T = 2 * m' + 2 := by omega
    subst hT
    have hcard := denseFlip_card_of_even k w (m := m') rfl
    have hdiv : (2 * m' + 2 - 1) / 2 = m' := by omega
    rw [hcard, hdiv]
    push_cast
    have hpow : (2 : ℝ) ^ (2 * m' + 2) = 2 * (2 : ℝ) ^ (2 * m' + 1) := by
      have hexp : 2 * m' + 2 = (2 * m' + 1) + 1 := by ring
      rw [hexp, pow_succ]
      ring
    rw [hpow, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact oddChoose_div_two_pow_le m'
  · -- Odd: T = 2m+1
    subst hm
    have hcard := denseFlip_card_of_odd k w (m := m) rfl
    have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
    rw [hcard, hdiv]
    push_cast
    have hcent_eq : ((2 * m).choose m : ℝ) = (Nat.centralBinom m : ℝ) := by
      rw [Nat.centralBinom_eq_two_mul_choose]
    rw [hcent_eq]
    have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
      have h22 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h22, ← pow_mul]
    have hpow : (2 : ℝ) ^ (2 * m + 1) = 2 * (2 : ℝ) ^ (2 * m) := by
      rw [pow_succ]
      ring
    rw [hpow, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), ← h4]
    exact centralBinom_div_four_pow_le m

/-- **Anti-concentration bound on the coupling.**  The one-record disagreement
probability for neighbouring dense patterns is at most
`gamma / sqrt(3 * floor((T-1)/2) + 1)`, hence `O(gamma / sqrt(T))` with explicit
constant.  Combined with `expect_denseNoise_disagree`, this is the dense analogue of
the sparse coupling bound `gamma / T` — the `1/sqrt(T)` scaling is what makes the
dense privacy term `sqrt(T) / (eps n)` rather than `T / (eps n)`, subject to the
fingerprinting transfer, which is not formalized here. -/
lemma expect_dense_disagree_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : Fin T)
    (w : Fin T → Bool) :
    (denseNoiseDist T γ hγ0 hγ1).expect
        (fun r => if denseEncode w r = denseEncode (flipPat k w) r then 0 else 1)
      ≤ γ / Real.sqrt (3 * (((T - 1) / 2 : ℕ) : ℝ) + 1) := by
  rw [expect_denseNoise_disagree hγ0 hγ1 k w]
  have hfrac := denseFlip_fraction_le k w
  calc γ * (((Finset.univ.filter fun x =>
          denseSign w x ≠ denseSign (flipPat k w) x).card : ℝ)) / (2 : ℝ) ^ T
      = γ * ((((Finset.univ.filter fun x =>
          denseSign w x ≠ denseSign (flipPat k w) x).card : ℝ)) / (2 : ℝ) ^ T) := by
        ring
    _ ≤ γ * (1 / Real.sqrt (3 * (((T - 1) / 2 : ℕ) : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hfrac hγ0
    _ = γ / Real.sqrt (3 * (((T - 1) / 2 : ℕ) : ℝ) + 1) := by
        rw [mul_one_div]

end Dense

end QML
