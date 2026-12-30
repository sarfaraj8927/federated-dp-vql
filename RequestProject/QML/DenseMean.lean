import RequestProject.QML.DenseMinimax

set_option maxHeartbeats 2000000

/-!
# The dense mean: `μ_k = γ·m_T·ŵ_k` and `m_T ≳ 1/√T`

Prerequisite computation for the fingerprinting route to the dense `(ε,δ)` lower bound
(`docs/DENSE_EPS_DELTA.md`, items (2)–(3) remaining).  For the dense hard distribution of
`DenseMinimax`, with feature `φ_k(x, y) = sign(x_k)·sign(y)`,

    E[φ_k] = γ · m_T · ŵ_k,   m_T := C(T-1, ⌊(T-1)/2⌋) / 2^(T-1) ≥ 1/√(2T+5),

where `ŵ_k = sign(w_k)`.  The first identity is the pairing argument over sign vectors:
pairing `x` with `x` flipped at `k`, the summands cancel off the boundary band
`rest ∈ {-1, 0}` (where `denseSign_flip_ne_iff` says the signs differ) and add to
`2·ŵ_k` on it.  The lower bound on `m_T` is by induction on the central binomial ratio,
mirroring `central_sq_le`.

The fingerprinting ℓ₂ lemma and the risk-transfer lemma are **not** in this file and are
not claimed here.
-/

namespace QML

open Finset

section DenseMean

variable {T : ℕ}

/-- The `±1` sign of a Boolean label, `true ↦ +1` (so `bsgn (denseSign w x)` is the
signed score sign, ties counting as `+`). -/
def bsgn (b : Bool) : ℝ := if b then 1 else -1

lemma bsgn_true : bsgn true = 1 := rfl

lemma bsgn_false : bsgn false = -1 := rfl

lemma bsgn_not (b : Bool) : bsgn (!b) = -bsgn b := by
  cases b <;> simp [bsgn]

lemma abs_bsgn (b : Bool) : |bsgn b| = 1 := by
  cases b <;> simp [bsgn]

/-- The per-coordinate correlation magnitude `m_T = C(T-1, ⌊(T-1)/2⌋) / 2^(T-1)`. -/
noncomputable def denseMeanProb (T : ℕ) : ℝ :=
  (Nat.choose (T - 1) ((T - 1) / 2) : ℝ) / (2 : ℝ) ^ (T - 1)

lemma denseSign_eq_rest_add (k : Fin T) (w x : Fin T → Bool) :
    denseSign w x = decide (0 ≤ denseRest w x k + denseTerm w x k) := by
  unfold denseSign
  rw [score_decomp]

lemma denseTerm_flipPat_x (k : Fin T) (w x : Fin T → Bool) :
    denseTerm w (flipPat k x) k = -denseTerm w x k := by
  unfold denseTerm
  rw [flipPat_self]
  cases hw : w k <;> cases hx : x k <;> simp [hw, hx]

lemma denseRest_flipPat_x (k : Fin T) (w x : Fin T → Bool) :
    denseRest w (flipPat k x) k = denseRest w x k := by
  unfold denseRest
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
  unfold denseTerm
  rw [flipPat_of_ne hjk]

lemma denseSign_flipPat_x (k : Fin T) (w x : Fin T → Bool) :
    denseSign w (flipPat k x) = denseSign (flipPat k w) x := by
  have e1 : denseSign w (flipPat k x)
      = decide (0 ≤ denseRest w x k - denseTerm w x k) := by
    unfold denseSign
    rw [score_decomp, denseRest_flipPat_x, denseTerm_flipPat_x]
    congr 2
  have e2 : denseSign (flipPat k w) x
      = decide (0 ≤ denseRest w x k - denseTerm w x k) := by
    unfold denseSign
    rw [score_flip_decomp]
  rw [e1, e2]

/-- Alignment converts the raw feature sign to the pattern sign:
`sign(x_k) = align_k · sign(w_k)`. -/
lemma bsgn_eq_denseTerm_mul (w x : Fin T → Bool) (k : Fin T) :
    bsgn (x k) = (denseTerm w x k : ℝ) * bsgn (w k) := by
  cases hw : w k <;> cases hx : x k <;> simp [denseTerm, bsgn, hw, hx]

/-- In the boundary band, `align_k · sign(score) = 1`. -/
lemma denseTerm_mul_bsgn_denseSign_of_flip {k : Fin T} {w x : Fin T → Bool}
    (hf : denseSign w x ≠ denseSign (flipPat k w) x) :
    (denseTerm w x k : ℝ) * bsgn (denseSign w x) = 1 := by
  have hr := (denseSign_flip_ne_iff k w x).mp hf
  cases hsgn : denseSign w x
  · have hlt : ¬ (0 : ℤ) ≤ denseRest w x k + denseTerm w x k := by
      rw [denseSign_eq_rest_add] at hsgn
      exact of_decide_eq_false hsgn
    rcases hr with hr | hr <;> rcases denseTerm_cases w x k with ha | ha <;>
      simp [bsgn, ha, hsgn] <;> rw [hr, ha] at hlt <;> norm_num at hlt
  · have hge : (0 : ℤ) ≤ denseRest w x k + denseTerm w x k := by
      rw [denseSign_eq_rest_add] at hsgn
      exact of_decide_eq_true hsgn
    rcases hr with hr | hr <;> rcases denseTerm_cases w x k with ha | ha <;>
      simp [bsgn, ha, hsgn] <;> rw [hr, ha] at hge <;> norm_num at hge

/-- **Pairing identity.**  Summing `sign(x_k)·sign(score)` over all sign vectors:
contributions cancel off the boundary band and equal `ŵ_k` on it. -/
lemma sum_bsgn_mul_bsgn_denseSign (k : Fin T) (w : Fin T → Bool) :
    (∑ x, bsgn (x k) * bsgn (denseSign w x))
      = bsgn (w k) * (((Finset.univ.filter fun x =>
          denseSign w x ≠ denseSign (flipPat k w) x).card : ℝ)) := by
  classical
  have hpair : ∀ x : Fin T → Bool,
      bsgn (x k) * bsgn (denseSign w x)
        + bsgn ((flipPat k x) k) * bsgn (denseSign w (flipPat k x))
      = if denseSign w x ≠ denseSign (flipPat k w) x then 2 * bsgn (w k) else 0 := by
    intro x
    have hbsgnflip : bsgn ((flipPat k x) k) = -bsgn (x k) := by
      rw [flipPat_self]
      exact bsgn_not _
    rw [denseSign_flipPat_x, hbsgnflip]
    by_cases hf : denseSign w x ≠ denseSign (flipPat k w) x
    · rw [if_pos hf]
      have hbs : bsgn (denseSign (flipPat k w) x) = -bsgn (denseSign w x) := by
        cases h1 : denseSign w x <;> cases h2 : denseSign (flipPat k w) x <;>
          simp_all [bsgn]
      have hF : bsgn (x k) * bsgn (denseSign w x) = bsgn (w k) := by
        have hprod := denseTerm_mul_bsgn_denseSign_of_flip hf
        calc bsgn (x k) * bsgn (denseSign w x)
            = ((denseTerm w x k : ℝ) * bsgn (denseSign w x)) * bsgn (w k) := by
              rw [bsgn_eq_denseTerm_mul]
              ring
          _ = bsgn (w k) := by rw [hprod, one_mul]
      rw [hbs]
      have : bsgn (x k) * bsgn (denseSign w x)
          + -bsgn (x k) * -bsgn (denseSign w x)
          = 2 * (bsgn (x k) * bsgn (denseSign w x)) := by ring
      rw [this, hF]
    · rw [if_neg hf]
      push_neg at hf
      rw [hf]
      ring
  have hrev : (∑ x, bsgn ((flipPat k x) k) * bsgn (denseSign w (flipPat k x)))
      = ∑ x, bsgn (x k) * bsgn (denseSign w x) :=
    Fintype.sum_equiv ((flipPat_involutive (T := T) k).toPerm)
      (fun x => bsgn ((flipPat k x) k) * bsgn (denseSign w (flipPat k x)))
      (fun x => bsgn (x k) * bsgn (denseSign w x)) fun x => rfl
  have hsum2 : (∑ x, (bsgn (x k) * bsgn (denseSign w x)
        + bsgn ((flipPat k x) k) * bsgn (denseSign w (flipPat k x))))
      = 2 * (∑ x, bsgn (x k) * bsgn (denseSign w x)) := by
    rw [Finset.sum_add_distrib, hrev]
    ring
  have hfilter : (∑ x, (if denseSign w x ≠ denseSign (flipPat k w) x
        then 2 * bsgn (w k) else 0))
      = 2 * (bsgn (w k) * (((Finset.univ.filter fun x =>
          denseSign w x ≠ denseSign (flipPat k w) x).card : ℝ))) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hsum := Finset.sum_congr (s₂ := Finset.univ) rfl fun x _ => hpair x
  rw [hsum2] at hsum
  rw [hfilter] at hsum
  linarith [hsum]

/-- The flip fraction is `m_T`, by parity. -/
lemma card_denseFlip_div (k : Fin T) (w : Fin T → Bool) :
    (((Finset.univ.filter fun x =>
        denseSign w x ≠ denseSign (flipPat k w) x).card : ℝ)) / (2 : ℝ) ^ T
      = denseMeanProb T := by
  have hT1 : 1 ≤ T := by
    have hk := k.2
    omega
  rcases Nat.even_or_odd T with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm1 : 1 ≤ m := by omega
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hT : T = 2 * m' + 2 := by omega
    subst hT
    rw [denseFlip_card_of_even k w (m := m') rfl]
    have hT1' : (2 * m' + 2 - 1) = 2 * m' + 1 := by omega
    have hT2' : (2 * m' + 2 - 1) / 2 = m' := by omega
    unfold denseMeanProb
    rw [hT2', hT1']
    push_cast
    have hpow : (2 : ℝ) ^ (2 * m' + 2) = 2 * (2 : ℝ) ^ (2 * m' + 1) := by
      have hexp : 2 * m' + 2 = (2 * m' + 1) + 1 := by ring
      rw [hexp, pow_succ]
      ring
    rw [hpow, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  · subst hm
    rw [denseFlip_card_of_odd k w (m := m) rfl]
    have hT1' : (2 * m + 1 - 1) = 2 * m := by omega
    have hT2' : (2 * m + 1 - 1) / 2 = m := by omega
    unfold denseMeanProb
    rw [hT2', hT1']
    push_cast
    have hpow : (2 : ℝ) ^ (2 * m + 1) = 2 * (2 : ℝ) ^ (2 * m) := by
      rw [pow_succ]
      ring
    rw [hpow, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- **The dense mean.**  `E[sign(x_k)·sign(y)] = γ·m_T·ŵ_k` under `denseDist`. -/
lemma expect_denseDist_feature {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (w : Fin T → Bool) (k : Fin T) :
    (denseDist T γ hγ0 hγ1 w).expect (fun z => bsgn (z.1 k) * bsgn z.2)
      = γ * denseMeanProb T * bsgn (w k) := by
  classical
  have hprob : ∀ r : (Fin T → Bool) × Bool × Bool,
      (denseNoiseDist T γ hγ0 hγ1).prob r
        = (bif r.2.2 then γ else 1 - γ) / (2 : ℝ) ^ (T + 1) := fun r => rfl
  have hinner : ∀ x : Fin T → Bool,
      (∑ cb : Bool × Bool, (denseNoiseDist T γ hγ0 hγ1).prob (x, cb)
        * (bsgn (x k) * bsgn (bif cb.2 then denseSign w x else cb.1)))
      = (γ / (2 : ℝ) ^ T) * (bsgn (x k) * bsgn (denseSign w x)) := by
    intro x
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    simp only [hprob, Bool.cond_true, Bool.cond_false, bsgn_true, bsgn_false]
    field_simp
    ring
  unfold denseDist
  rw [FinDist.expect_map]
  unfold FinDist.expect
  rw [Fintype.sum_prod_type]
  have hterm : ∀ x : Fin T → Bool, ∀ cb : Bool × Bool,
      (denseNoiseDist T γ hγ0 hγ1).prob (x, cb)
        * (bsgn ((denseEncode w (x, cb)).1 k) * bsgn ((denseEncode w (x, cb)).2))
      = (denseNoiseDist T γ hγ0 hγ1).prob (x, cb)
        * (bsgn (x k) * bsgn (bif cb.2 then denseSign w x else cb.1)) := by
    intro x cb
    rfl
  -- Apply the term equality to the inner sum first
  have hinner_sum : ∀ (x : Fin T → Bool), (∑ cb : Bool × Bool, (denseNoiseDist T γ hγ0 hγ1).prob (x, cb) * (bsgn ((denseEncode w (x, cb)).1 k) * bsgn ((denseEncode w (x, cb)).2))) = ∑ cb : Bool × Bool, (denseNoiseDist T γ hγ0 hγ1).prob (x, cb) * (bsgn (x k) * bsgn (bif cb.2 then denseSign w x else cb.1)) := by
    intro x
    apply Finset.sum_congr rfl
    intro cb _
    rw [hterm x cb]
  -- Apply to the outer sum
  calc
    (∑ x : Fin T → Bool, ∑ cb : Bool × Bool, (denseNoiseDist T γ hγ0 hγ1).prob (x, cb) * (bsgn ((denseEncode w (x, cb)).1 k) * bsgn ((denseEncode w (x, cb)).2))) =
      ∑ x : Fin T → Bool, ∑ cb : Bool × Bool, (denseNoiseDist T γ hγ0 hγ1).prob (x, cb) * (bsgn (x k) * bsgn (bif cb.2 then denseSign w x else cb.1)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hinner_sum x]
    _ = ∑ x : Fin T → Bool, (γ / (2 : ℝ) ^ T) * (bsgn (x k) * bsgn (denseSign w x)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hinner x]
  <;> simp_all [Finset.mul_sum]
  <;> field_simp
  <;> ring
  rw [← Finset.mul_sum, sum_bsgn_mul_bsgn_denseSign]
  have hmT := card_denseFlip_div k w
  calc γ / (2 : ℝ) ^ T
        * (bsgn (w k) * (((Finset.univ.filter fun x =>
            denseSign w x ≠ denseSign (flipPat k w) x).card : ℝ)))
      = γ * ((((Finset.univ.filter fun x =>
            denseSign w x ≠ denseSign (flipPat k w) x).card : ℝ)) / (2 : ℝ) ^ T)
          * bsgn (w k) := by ring
    _ = γ * denseMeanProb T * bsgn (w k) := by rw [hmT]

end DenseMean

section CentralLower

/-- Squared form of the even central binomial lower bound:
`1/(4m+1) <= (C(2m,m)/4^m)^2`, by induction (the ratio step cross-multiplies to a
difference of exactly `1`). -/
lemma central_sq_ge (m : ℕ) :
    1 / (4 * (m : ℝ) + 1) ≤ ((Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m) ^ 2 := by
  induction m with
  | zero => simp [Nat.centralBinom_zero]
  | succ m ih =>
      push_cast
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
      have hpoly : (4 * (m : ℝ) + 1) / (4 * (m : ℝ) + 5)
          ≤ ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith [hm]
      calc 1 / (4 * ((m : ℝ) + 1) + 1)
          = (1 / (4 * (m : ℝ) + 1)) * ((4 * (m : ℝ) + 1) / (4 * (m : ℝ) + 5)) := by
            field_simp
            ring
        _ ≤ ((Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m) ^ 2
            * ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 :=
          mul_le_mul ih hpoly (by positivity) (by positivity)
        _ = ((Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1)) ^ 2 := hratio.symm

lemma centralBinom_div_four_pow_ge (m : ℕ) :
    1 / Real.sqrt (4 * (m : ℝ) + 1)
      ≤ (Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m := by
  have hnn : (0 : ℝ) ≤ (Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m := by positivity
  have hle : Real.sqrt (1 / (4 * (m : ℝ) + 1))
      ≤ (Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m := by
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt (central_sq_ge m)
  rwa [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one] at hle

/-- Odd central lower bound: `1/sqrt(4m+5) <= C(2m+1,m)/2^(2m+1)`, via the exact
identity with the even case at `m+1`. -/
lemma oddChoose_div_two_pow_ge (m : ℕ) :
    1 / Real.sqrt (4 * (m : ℝ) + 5)
      ≤ ((2 * m + 1).choose m : ℝ) / (2 : ℝ) ^ (2 * m + 1) := by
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
  rw [heq]
  have hcent : 1 / Real.sqrt (4 * ((m : ℝ) + 1) + 1) ≤ (Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) := by
    have h₁ : 1 / Real.sqrt (4 * ((m + 1 : ℕ) : ℝ) + 1) ≤ (Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) := centralBinom_div_four_pow_ge (m + 1)
    norm_cast at h₁ ⊢
    <;> simp_all [Nat.cast_add, Nat.cast_one]
    <;> ring_nf at *
    <;> norm_num at *
    <;> linarith
  have h₁ : (4 : ℝ) * (m : ℝ) + 5 = (4 : ℝ) * ((m : ℝ) + 1) + 1 := by ring
  have h₂ : Real.sqrt (4 * (m : ℝ) + 5) = Real.sqrt (4 * ((m : ℝ) + 1) + 1) := by
    rw [h₁]
  have h₃ : 1 / Real.sqrt (4 * (m : ℝ) + 5) = 1 / Real.sqrt (4 * ((m : ℝ) + 1) + 1) := by
    rw [h₂]
  have h₄ : 1 / Real.sqrt (4 * (m : ℝ) + 5) ≤ (Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) := by
    calc
      1 / Real.sqrt (4 * (m : ℝ) + 5) = 1 / Real.sqrt (4 * ((m : ℝ) + 1) + 1) := by rw [h₃]
      _ ≤ (Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) := hcent
  have h₅ : (Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) = ((2 * m + 1).choose m : ℝ) / (2 : ℝ) ^ (2 * m + 1) := by
    rw [heq]
  have h₆ : 1 / Real.sqrt (4 * (m : ℝ) + 5) ≤ ((2 * m + 1).choose m : ℝ) / (2 : ℝ) ^ (2 * m + 1) := by
    have h₇ : 1 / Real.sqrt (4 * (m : ℝ) + 5) ≤ (Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) := h₄
    have h₈ : (Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) = ((2 * m + 1).choose m : ℝ) / (2 : ℝ) ^ (2 * m + 1) := h₅
    -- Use le_trans directly with the equality
    have h₉ : 1 / Real.sqrt (4 * (m : ℝ) + 5) ≤ ((2 * m + 1).choose m : ℝ) / (2 : ℝ) ^ (2 * m + 1) := by
      have h₁₀ : (Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) = ((2 * m + 1).choose m : ℝ) / (2 : ℝ) ^ (2 * m + 1) := h₅
      have h₁₁ : 1 / Real.sqrt (4 * (m : ℝ) + 5) ≤ (Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) := h₄
      -- Use le_trans with the equality
      have h₁₂ : 1 / Real.sqrt (4 * (m : ℝ) + 5) ≤ ((2 * m + 1).choose m : ℝ) / (2 : ℝ) ^ (2 * m + 1) := by
        -- Use le_trans with the equality rewritten as a ≤ statement
        have h₁₃ : (Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) ≤ ((2 * m + 1).choose m : ℝ) / (2 : ℝ) ^ (2 * m + 1) := by
          rw [h₅]
        -- Since a ≤ b and b = c, we have a ≤ c
        have h₁₄ : 1 / Real.sqrt (4 * (m : ℝ) + 5) ≤ ((2 * m + 1).choose m : ℝ) / (2 : ℝ) ^ (2 * m + 1) := by
          -- Use le_trans directly with le_of_eq
          have h₁₅ : 1 / Real.sqrt (4 * (m : ℝ) + 5) ≤ (Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) := h₄
          have h₁₆ : (Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) = ((2 * m + 1).choose m : ℝ) / (2 : ℝ) ^ (2 * m + 1) := h₅
          -- Use le_trans with le_of_eq
          exact le_trans h₁₅ (le_of_eq h₁₆)
      exact h₁₂
    exact h₉
  exact h₆

/-- **Correlation lower bound:** `m_T ≥ 1/sqrt(2T+5)`, hence `m_T ≳ 1/√T`. -/
lemma denseMeanProb_ge {T : ℕ} (hT : 1 ≤ T) :
    1 / Real.sqrt (2 * (T : ℝ) + 5) ≤ denseMeanProb T := by
  rcases Nat.even_or_odd T with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm1 : 1 ≤ m := by omega
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hT' : T = 2 * m' + 2 := by omega
    subst hT'
    have h1' : (2 * m' + 2 - 1) = 2 * m' + 1 := by omega
    have h2' : (2 * m' + 2 - 1) / 2 = m' := by omega
    unfold denseMeanProb
    rw [h2', h1']
    refine le_trans ?_ (oddChoose_div_two_pow_ge m')
    apply one_div_le_one_div_of_le (by positivity)
    apply Real.sqrt_le_sqrt
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m']
  · subst hm
    have h1' : (2 * m + 1 - 1) = 2 * m := by omega
    have h2' : (2 * m + 1 - 1) / 2 = m := by omega
    unfold denseMeanProb
    rw [h2', h1']
    have heq : ((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)
        = (Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      have h22 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h22, ← pow_mul]
    rw [heq]
    refine le_trans ?_ (centralBinom_div_four_pow_ge m)
    apply one_div_le_one_div_of_le (by positivity)
    apply Real.sqrt_le_sqrt
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]

end CentralLower

end QML
