import RequestProject.QML.PrivateMinimax
import RequestProject.QML.StatLowerBound
import RequestProject.QML.Assouad

/-!
# The i.i.d. statistical minimax lower bound in the same hard family

`RequestProject.QML.PrivateMinimax` proves that no `ε`-differentially private learner trained on
`n` i.i.d. records from `hardDist T γ w` can have excess population risk below `Ω(T/(ε n))`.
This file proves the *other* half of the two-sided story **in the same family**: no learner at all,
private or not, can beat `Ω(√(T/n))`.

The two arguments share Assouad's averaging step (`QML.exists_pattern_sum_ge`) and differ only in
the two-point inequality that feeds it:

* privately, the two hypotheses are indistinguishable because the mechanism is `ε`-DP and the two
  samples can be coupled to differ in few records (group privacy under a coupling);
* statistically, they are indistinguishable because the two `n`-fold product distributions overlap
  (`QML.DP.two_point_generic`), and the overlap is controlled by a `χ²` computation.

The `χ²` divergence of one draw is computed exactly (`QML.chiSq_hardDist`):

`∑_z P_w(z)² / P_{w'}(z) = 1 + 4γ² / (T(1 - γ²))`  for `w' = flipPat k w`,

so `n` draws still overlap in at least `3/5` of their mass as long as `16 n γ² ≤ T`
(`QML.overlap_hardDist_ge`).  Assouad then gives `QML.vqc_statistical_iid_minimax`, and at the
optimal margin `γ = √(T/n)/4`:

> for **every** learner and every decoding, some hidden pattern forces expected excess population
> risk at least `(3/40)·√(T/n)`   (`QML.vqc_statistical_iid_minimax_explicit`).

Combined with `QML.vqc_private_iid_minimax_explicit` and the upper bound of
`QML.federated_private_excess_risk`, the excess risk of federated private training of this
variational circuit is `Θ̃(√(T/n)) + Θ̃(T/(ε n))`, with both lower bounds proved in the i.i.d.
minimax setting and for the same explicit hypothesis class.
-/

namespace QML

open Finset DP FinDist

section Prob

variable {T : ℕ} [NeZero T]

lemma FinDist.prob_eq_expect_indicator {α : Type*} [Fintype α] [DecidableEq α] (q : FinDist α)
    (z : α) : q.prob z = q.expect (fun x => if x = z then 1 else 0) := by
  rw [FinDist.expect, Finset.sum_eq_single z] <;> simp +contextual

/-- The probability mass function of the hard distribution: the gate index is uniform and the
label agrees with the hidden bit with probability `(1+γ)/2`. -/
lemma hardDist_prob {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (w : Fin T → Bool) (j : Fin T) (b : Bool) :
    (hardDist T γ hγ0 hγ1 w).prob (j, b)
      = if b = w j then (1 + γ) / (2 * T) else (1 - γ) / (2 * T) := by
  classical
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  have hTne : (T : ℝ) ≠ 0 := ne_of_gt hT
  rw [FinDist.prob_eq_expect_indicator, hardDist, FinDist.expect_map, FinDist.expect,
    Fintype.sum_prod_type]
  have hinner : ∀ i : Fin T,
      (∑ cb : Bool × Bool, (noiseDist T γ hγ0 hγ1).prob (i, cb)
          * ((fun x => if x = (j, b) then (1 : ℝ) else 0) ∘ encode w) (i, cb))
        = if i = j then (if b = w j then (1 + γ) / (2 * T) else (1 - γ) / (2 * T)) else 0 := by
    intro i
    rw [Fintype.sum_prod_type]
    by_cases hij : i = j
    · subst hij
      simp only [Fintype.sum_bool, noiseDist, encode, Function.comp_apply, Bool.cond_true,
        Bool.cond_false, Prod.mk.injEq, true_and]
      cases hb : b <;> cases hwi : w i <;> norm_num <;> field_simp <;> ring
    · simp [encode, hij]
  rw [Finset.sum_congr rfl fun i _ => hinner i]
  simp

lemma hardDist_prob_pos {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hγ : γ < 1) (w : Fin T → Bool)
    (z : Fin T × Bool) : 0 < (hardDist T γ hγ0 hγ1 w).prob z := by
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  obtain ⟨j, b⟩ := z
  rw [hardDist_prob hγ0 hγ1 w j b]
  by_cases h : b = w j
  · rw [if_pos h]; positivity
  · rw [if_neg h]
    have : (0 : ℝ) < 1 - γ := by linarith
    positivity

end Prob

section ChiSquare

variable {T : ℕ} [NeZero T]

/-- **The `χ²` divergence of one draw.**  Two hidden patterns differing in the bit of gate `k`
give data distributions with `χ²`-moment `1 + 4γ²/(T(1-γ²))`: the information about the flipped
bit carried by a single record is of order `γ²/T`, because the record names gate `k` only with
probability `1/T`. -/
lemma chiSq_hardDist {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hγ : γ < 1) (k : Fin T)
    (w : Fin T → Bool) :
    ∑ z : Fin T × Bool, (hardDist T γ hγ0 hγ1 w).prob z ^ 2
        / (hardDist T γ hγ0 hγ1 (flipPat k w)).prob z
      = 1 + 4 * γ ^ 2 / (T * (1 - γ ^ 2)) := by
  classical
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  have hTne : (T : ℝ) ≠ 0 := ne_of_gt hT
  have h1p : (0 : ℝ) < 1 + γ := by linarith
  have h1m : (0 : ℝ) < 1 - γ := by linarith
  have hsq : (1 : ℝ) - γ ^ 2 ≠ 0 := by nlinarith
  set P := hardDist T γ hγ0 hγ1 w with hP
  set Q := hardDist T γ hγ0 hγ1 (flipPat k w) with hQ
  have hterm : ∀ j : Fin T, (∑ b : Bool, P.prob (j, b) ^ 2 / Q.prob (j, b))
      = if j = k then (1 + 3 * γ ^ 2) / ((T : ℝ) * (1 - γ ^ 2)) else (1 : ℝ) / T := by
    intro j
    by_cases hj : j = k
    · subst hj
      have hflip : flipPat j w j = !(w j) := flipPat_self j w
      rw [Fintype.sum_bool, hP, hQ, hardDist_prob, hardDist_prob, hardDist_prob, hardDist_prob,
        hflip]
      cases hw : w j <;> · norm_num; field_simp; ring
    · have hoff : flipPat k w j = w j := flipPat_of_ne hj w
      rw [Fintype.sum_bool, hP, hQ, hardDist_prob, hardDist_prob, hardDist_prob, hardDist_prob,
        hoff, if_neg hj]
      cases hw : w j <;> · norm_num; field_simp; ring
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun j _ => hterm j]
  have hrw : ∀ j : Fin T,
      (if j = k then (1 + 3 * γ ^ 2) / ((T : ℝ) * (1 - γ ^ 2)) else (1 : ℝ) / T)
        = (1 : ℝ) / T
          + (if j = k then (1 + 3 * γ ^ 2) / ((T : ℝ) * (1 - γ ^ 2)) - 1 / T else 0) := by
    intro j
    by_cases h : j = k <;> simp [h]
  rw [Finset.sum_congr rfl fun j _ => hrw j, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_ite_eq' (Finset.univ : Finset (Fin T)) k, if_pos (Finset.mem_univ k)]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **The two coupled samples still overlap.**  As long as `16 n γ² ≤ T`, the `n`-fold products of
two neighbouring hard distributions share at least `3/5` of their mass, so no learner can tell the
two hidden patterns apart with confidence. -/
lemma overlap_hardDist_ge {n : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hγ : γ ≤ 1 / 2)
    (hnγ : 16 * n * γ ^ 2 ≤ T) (k : Fin T) (w : Fin T → Bool) :
    (3 : ℝ) / 5 ≤ ∑ S : Fin n → (Fin T × Bool),
      min ((sampleDist (hardDist T γ hγ0 hγ1 w) n).prob S)
        ((sampleDist (hardDist T γ hγ0 hγ1 (flipPat k w)) n).prob S) := by
  classical
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  have hγlt : γ < 1 := by linarith
  set P := hardDist T γ hγ0 hγ1 w with hP
  set Q := hardDist T γ hγ0 hγ1 (flipPat k w) with hQ
  have hQpos : ∀ z, 0 < Q.prob z := fun z => hardDist_prob_pos hγ0 hγ1 hγlt _ z
  have hQnpos : ∀ S : Fin n → (Fin T × Bool), 0 < (sampleDist Q n).prob S := by
    intro S
    rw [DP.sampleDist_prob]
    exact Finset.prod_pos fun i _ => hQpos (S i)
  set ρ : ℝ := 4 * γ ^ 2 / (T * (1 - γ ^ 2)) with hρ
  have hchi : ∑ z : Fin T × Bool, P.prob z ^ 2 / Q.prob z = 1 + ρ :=
    chiSq_hardDist hγ0 hγ1 hγlt k w
  have hρ0 : 0 ≤ ρ := by
    have : (0 : ℝ) < 1 - γ ^ 2 := by nlinarith
    rw [hρ]; positivity
  have hnρ : (n : ℝ) * ρ ≤ 1 / 3 := by
    have h34 : (3 : ℝ) / 4 ≤ 1 - γ ^ 2 := by nlinarith
    have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnum : 4 * (n : ℝ) * γ ^ 2 ≤ (T : ℝ) / 4 := by
      have : 16 * (n : ℝ) * γ ^ 2 ≤ T := by exact_mod_cast hnγ
      linarith
    rw [hρ, mul_div_assoc', div_le_iff₀ (by nlinarith : (0 : ℝ) < (T : ℝ) * (1 - γ ^ 2))]
    nlinarith [sq_nonneg γ]
  -- from the χ² of one draw to the overlap of the two `n`-fold products
  have htv := DP.sum_min_eq_one_sub_tv (sampleDist P n) (sampleDist Q n)
  have habs := DP.sum_abs_le_sqrt_chiSq (sampleDist P n) (sampleDist Q n) hQnpos
  have hcs := DP.chiSq_sampleDist P Q hQpos n
  rw [hchi] at hcs
  rw [hcs] at habs
  have hpow : (1 + ρ) ^ n ≤ Real.exp ((n : ℝ) * ρ) := by
    calc (1 + ρ) ^ n ≤ (Real.exp ρ) ^ n :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ρ]) n
      _ = Real.exp ((n : ℝ) * ρ) := by rw [← Real.exp_nat_mul]
  have hexp13 : Real.exp (1 / 3) ≤ 1.4 := by
    have hx : (0 : ℝ) < Real.exp (1 / 3) := Real.exp_pos _
    have hcube : (Real.exp (1 / 3)) ^ 3 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : (Real.exp (1 / 3)) ^ 3 ≤ (1.4 : ℝ) ^ 3 := by
      rw [hcube]; nlinarith [Real.exp_one_lt_d9]
    nlinarith [hx, sq_nonneg (Real.exp (1 / 3) - 1.4), sq_nonneg (Real.exp (1 / 3) + 1.4)]
  have hle : (1 + ρ) ^ n - 1 ≤ 0.4 := by
    have := Real.exp_le_exp.2 hnρ
    linarith [hpow, hexp13, this]
  have hsqrt : Real.sqrt ((1 + ρ) ^ n - 1) ≤ 0.64 := by
    calc Real.sqrt ((1 + ρ) ^ n - 1) ≤ Real.sqrt 0.4 := Real.sqrt_le_sqrt hle
      _ ≤ 0.64 := by
          rw [show (0.64 : ℝ) = Real.sqrt (0.64 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
          exact Real.sqrt_le_sqrt (by norm_num)
  rw [htv]
  linarith [habs, hsqrt]

end ChiSquare

section Minimax

variable {T n : ℕ} [NeZero T] {Ω : Type*} [Fintype Ω]

/-- **The i.i.d. statistical minimax lower bound.**  For *every* learner `A` (no privacy
assumption) receiving `n` records drawn i.i.d. from the hard distribution and every decoding
`dec`, some hidden pattern forces expected excess population risk at least `γ c / 2`, where `c` is
any lower bound on the overlap of two neighbouring `n`-fold sample distributions. -/
theorem vqc_statistical_iid_minimax {γ c : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (A : (Fin n → (Fin T × Bool)) → FinDist Ω) (dec : Ω → Fin T → ℝ)
    (hoverlap : ∀ (w : Fin T → Bool) (k : Fin T), c ≤ ∑ S : Fin n → (Fin T × Bool),
      min ((sampleDist (hardDist T γ hγ0.le hγ1 w) n).prob S)
        ((sampleDist (hardDist T γ hγ0.le hγ1 (flipPat k w)) n).prob S)) :
    ∃ w : Fin T → Bool,
      γ * c / 2
        ≤ (sampleDist (hardDist T γ hγ0.le hγ1 w) n).expect
            (fun S => (A S).expect
              (fun o => (hardDist T γ hγ0.le hγ1 w).expect (qubitLoss T (dec o))))
          - (1 - γ) / 2 := by
  classical
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  have hTne : (T : ℝ) ≠ 0 := ne_of_gt hT
  set a : (Fin T → Bool) → Fin T → ℝ := fun v k =>
    (sampleDist (hardDist T γ hγ0.le hγ1 v) n).expect
      (fun S => (A S).expect (fun o => coordCost T γ (dec o) (v k) k)) with ha
  -- the excess risk decomposes into the per-coordinate Assouad costs
  have hexcess : ∀ v : Fin T → Bool,
      (sampleDist (hardDist T γ hγ0.le hγ1 v) n).expect
          (fun S => (A S).expect
            (fun o => (hardDist T γ hγ0.le hγ1 v).expect (qubitLoss T (dec o))))
        - (1 - γ) / 2 = ∑ k, a v k := by
    intro v
    have hrisk : ∀ o : Ω, (hardDist T γ hγ0.le hγ1 v).expect (qubitLoss T (dec o))
        = (1 - γ) / 2 + ∑ k, coordCost T γ (dec o) (v k) k :=
      fun o => expect_hardDist_qubitLoss hγ0.le hγ1 v (dec o)
    have hinner : ∀ S : Fin n → (Fin T × Bool),
        (A S).expect (fun o => (hardDist T γ hγ0.le hγ1 v).expect (qubitLoss T (dec o)))
          = (1 - γ) / 2 + ∑ k, (A S).expect (fun o => coordCost T γ (dec o) (v k) k) := by
      intro S
      simp only [hrisk]
      rw [FinDist.expect_add _ (fun _ => (1 - γ) / 2), FinDist.expect_const,
        FinDist.expect_finset_sum]
    rw [show (fun S : Fin n → (Fin T × Bool) =>
          (A S).expect (fun o => (hardDist T γ hγ0.le hγ1 v).expect (qubitLoss T (dec o))))
        = fun S => (1 - γ) / 2 + ∑ k, (A S).expect (fun o => coordCost T γ (dec o) (v k) k) from
      funext hinner]
    rw [FinDist.expect_add _ (fun _ => (1 - γ) / 2), FinDist.expect_const,
      FinDist.expect_finset_sum]
    ring
  -- Assouad's two-point step, now driven by the overlap of the two sample distributions
  have hpair : ∀ (v : Fin T → Bool) (k : Fin T), (γ / T) * c ≤ a v k + a (flipPat k v) k := by
    intro v k
    set u : Ω → ℝ := fun o => (T / γ) * coordCost T γ (dec o) (!(v k)) k with hu
    set z : Ω → ℝ := fun o => (T / γ) * coordCost T γ (dec o) (v k) k with hz
    have hu0 : ∀ o, 0 ≤ u o := fun o =>
      mul_nonneg (by positivity) (coordCost_nonneg hγ0.le (dec o) (!(v k)) k)
    have hz0 : ∀ o, 0 ≤ z o := fun o =>
      mul_nonneg (by positivity) (coordCost_nonneg hγ0.le (dec o) (v k) k)
    have huz : ∀ o, u o + z o = 1 := by
      intro o
      rw [hu, hz]
      simp only
      rw [← mul_add, add_comm (coordCost T γ (dec o) (!(v k)) k), coordCost_add_flip]
      field_simp
    have htp := DP.two_point_generic A (sampleDist (hardDist T γ hγ0.le hγ1 v) n)
      (sampleDist (hardDist T γ hγ0.le hγ1 (flipPat k v)) n) u z hu0 hz0 huz
    have hz' : (sampleDist (hardDist T γ hγ0.le hγ1 v) n).expect (fun S => (A S).expect z)
        = (T / γ) * a v k := by
      rw [ha]
      simp only [hz]
      rw [show (fun S : Fin n → (Fin T × Bool) =>
            (A S).expect (fun o => (T / γ) * coordCost T γ (dec o) (v k) k))
          = fun S => (T / γ) * (A S).expect (fun o => coordCost T γ (dec o) (v k) k) from
        funext fun S => (A S).expect_const_mul _ _]
      exact FinDist.expect_const_mul _ _ _
    have hu' : (sampleDist (hardDist T γ hγ0.le hγ1 (flipPat k v)) n).expect
          (fun S => (A S).expect u) = (T / γ) * a (flipPat k v) k := by
      rw [ha]
      simp only [hu, flipPat_self]
      rw [show (fun S : Fin n → (Fin T × Bool) =>
            (A S).expect (fun o => (T / γ) * coordCost T γ (dec o) (!(v k)) k))
          = fun S => (T / γ) * (A S).expect (fun o => coordCost T γ (dec o) (!(v k)) k) from
        funext fun S => (A S).expect_const_mul _ _]
      exact FinDist.expect_const_mul _ _ _
    rw [hz', hu', ← mul_add] at htp
    have hcv : c ≤ (T / γ) * (a v k + a (flipPat k v) k) := le_trans (hoverlap v k) htp
    have hpos : (0 : ℝ) < γ / T := by positivity
    calc (γ / T) * c ≤ (γ / T) * ((T / γ) * (a v k + a (flipPat k v) k)) :=
          mul_le_mul_of_nonneg_left hcv hpos.le
      _ = a v k + a (flipPat k v) k := by field_simp
  obtain ⟨w, hw⟩ := exists_pattern_sum_ge a ((γ / T) * c) hpair
  refine ⟨w, ?_⟩
  rw [hexcess w]
  calc γ * c / 2 = (T : ℝ) * ((γ / T) * c) / 2 := by field_simp
    _ ≤ ∑ k, a w k := hw

/-- **The `Ω(√(T/n))` i.i.d. statistical minimax lower bound.**  At the margin `γ = √(T/n)/4`,
every learner — private or not — suffers, on some hidden pattern, expected excess population risk
at least `(3/40)·√(T/n)`.  Together with `QML.vqc_private_iid_minimax_explicit` and the upper bound
`QML.federated_private_excess_risk`, this closes the rate from both sides inside one variational
model class. -/
theorem vqc_statistical_iid_minimax_explicit (hn : 0 < n) (hTn : (T : ℝ) ≤ 4 * n)
    (A : (Fin n → (Fin T × Bool)) → FinDist Ω) (dec : Ω → Fin T → ℝ) :
    ∃ (w : Fin T → Bool) (hγ0 : (0 : ℝ) ≤ Real.sqrt (T / n) / 4)
      (hγ1 : Real.sqrt ((T : ℝ) / n) / 4 ≤ 1),
      (3 / 40) * Real.sqrt ((T : ℝ) / n)
        ≤ (sampleDist (hardDist T (Real.sqrt (T / n) / 4) hγ0 hγ1 w) n).expect
            (fun S => (A S).expect
              (fun o => (hardDist T (Real.sqrt (T / n) / 4) hγ0 hγ1 w).expect
                (qubitLoss T (dec o))))
          - (1 - Real.sqrt ((T : ℝ) / n) / 4) / 2 := by
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hratio : (0 : ℝ) < (T : ℝ) / n := by positivity
  have hTn' : (T : ℝ) / n ≤ 4 := by rw [div_le_iff₀ hnR]; linarith
  have hspos : 0 < Real.sqrt ((T : ℝ) / n) := Real.sqrt_pos.2 hratio
  have hs2 : Real.sqrt ((T : ℝ) / n) ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hTn'
  have hγpos : (0 : ℝ) < Real.sqrt ((T : ℝ) / n) / 4 := by positivity
  have hγ0 : (0 : ℝ) ≤ Real.sqrt ((T : ℝ) / n) / 4 := hγpos.le
  have hγ1 : Real.sqrt ((T : ℝ) / n) / 4 ≤ 1 := by linarith
  have hγhalf : Real.sqrt ((T : ℝ) / n) / 4 ≤ 1 / 2 := by linarith
  have hsq : (Real.sqrt ((T : ℝ) / n)) ^ 2 = (T : ℝ) / n := Real.sq_sqrt hratio.le
  have hnγ : 16 * (n : ℝ) * (Real.sqrt ((T : ℝ) / n) / 4) ^ 2 ≤ T := by
    rw [div_pow, hsq]
    field_simp
    norm_num
  obtain ⟨w, hw⟩ := vqc_statistical_iid_minimax (T := T) (n := n) (γ := Real.sqrt (T / n) / 4)
    (c := 3 / 5) hγpos hγ1 A dec
    (fun w k => overlap_hardDist_ge hγ0 hγ1 hγhalf hnγ k w)
  refine ⟨w, hγ0, hγ1, le_trans ?_ hw⟩
  have : Real.sqrt ((T : ℝ) / n) / 4 * (3 / 5) / 2 = (3 / 40) * Real.sqrt ((T : ℝ) / n) := by
    ring
  rw [this]

end Minimax

end QML
