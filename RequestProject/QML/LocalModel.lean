import RequestProject.QML.Assouad

/-!
# The local model is quantitatively weaker than the central model

`RequestProject.QML.Composition` proves that local differential privacy implies central
differential privacy with the same `ε`: privatizing every record on its own device is at least as safe
as trusting a curator.  The converse question — *how much accuracy does that cost?* — was listed as
an open problem.  This file answers it with a lower bound for the local model.

**The mechanism.**  Each of the `n` parties applies its own `ε`-local randomizer `R` to its own
record and sends the message; the server sees `n` i.i.d. messages and post-processes them
arbitrarily (`QML.DP.IsLDP`).

**The key inequality** (`QML.DP.chiSq_mix_le_of_ldp`) is a strong data-processing bound: passing
two data distributions at total-variation distance `2a` through an `ε`-local randomizer contracts
the `χ²` divergence of the messages to at most `4 a² (e^ε - 1)²`.  Without privacy the messages
would carry `χ² ≍ a²`; the factor `(e^ε-1)² ≈ ε²` is the price of locality.

**The consequence** (`QML.DP.local_dp_lower_bound`): with `a = 1/(√40 (e^ε-1) √n)` no learner can
tell the two distributions apart, so its expected excess risk is at least

`(4/5) · 2a  ≍  1/(ε √n)`,

whereas in the central model the exponential mechanism of `RequestProject.QML.ExpMech` achieves
`O(log|Ω|/(ε n))`.  **The local model is worse by a factor `≍ √n`.**
-/

namespace QML

namespace FinDist

variable {Z Ω : Type*} [Fintype Z] [Fintype Ω]

/-- The distribution of the message produced by applying the randomizer `R` to a record drawn
from `P`. -/
def mix (P : FinDist Z) (R : Z → FinDist Ω) : FinDist Ω where
  prob o := ∑ z, P.prob z * (R z).prob o
  prob_nonneg o := Finset.sum_nonneg fun z _ => mul_nonneg (P.prob_nonneg z) ((R z).prob_nonneg o)
  prob_sum := by
    rw [Finset.sum_comm]
    have : ∀ z, ∑ o, P.prob z * (R z).prob o = P.prob z := by
      intro z; rw [← Finset.mul_sum, (R z).prob_sum, mul_one]
    simp_rw [this]
    exact P.prob_sum

end FinDist

namespace DP

open Finset FinDist

variable {Ω : Type*} [Fintype Ω]

/-- `R` is an `ε`-local randomizer: its output distribution changes by at most `e^ε` between any
two possible records. -/
def IsLDP {Z : Type*} [Fintype Z] (R : Z → FinDist Ω) (ε : ℝ) : Prop :=
  ∀ z z' : Z, ∀ o, (R z).prob o ≤ Real.exp ε * (R z').prob o

/-- **Strong data processing for local privacy.**  Two Bernoulli data distributions separated by
`2a` produce messages whose `χ²` divergence is at most `4a²(e^ε-1)²`: an `ε`-local randomizer
attenuates the statistical signal by the factor `(e^ε - 1) ≈ ε`. -/
theorem chiSq_mix_le_of_ldp (R : Bool → FinDist Ω) {ε : ℝ} (hε : 0 ≤ ε) (hldp : IsLDP R ε)
    (P Q : FinDist Bool) {a : ℝ} (ha : 0 ≤ a) (ha2 : a ≤ 1 / 2)
    (hP : P.prob true = 1 / 2 + a) (hQ : Q.prob true = 1 / 2 - a) :
    ∑ o, ((mix P R).prob o - (mix Q R).prob o) ^ 2 / (mix Q R).prob o
      ≤ 4 * a ^ 2 * (Real.exp ε - 1) ^ 2 := by
  classical
  have hPf : P.prob false = 1 / 2 - a := by
    have := finDist_bool_false P; rw [hP] at this; linarith
  have hQf : Q.prob false = 1 / 2 + a := by
    have := finDist_bool_false Q; rw [hQ] at this; linarith
  have hexp1 : (1 : ℝ) ≤ Real.exp ε := Real.one_le_exp hε
  set c : Ω → ℝ := fun o => min ((R true).prob o) ((R false).prob o) with hc
  have hc0 : ∀ o, 0 ≤ c o := fun o => le_min ((R true).prob_nonneg o) ((R false).prob_nonneg o)
  have hdiff : ∀ o, (mix P R).prob o - (mix Q R).prob o
      = 2 * a * ((R true).prob o - (R false).prob o) := by
    intro o
    simp only [FinDist.mix, Fintype.sum_bool, hP, hQ, hPf, hQf]
    ring
  have habs : ∀ o, |(R true).prob o - (R false).prob o| ≤ (Real.exp ε - 1) * c o := by
    intro o
    rcases le_total ((R true).prob o) ((R false).prob o) with hle | hle
    · have hcmin : c o = (R true).prob o := min_eq_left hle
      rw [abs_of_nonpos (by linarith), hcmin]
      have h := hldp false true o
      have hexpand : (Real.exp ε - 1) * (R true).prob o
          = Real.exp ε * (R true).prob o - (R true).prob o := by ring
      linarith
    · have hcmin : c o = (R false).prob o := min_eq_right hle
      rw [abs_of_nonneg (by linarith), hcmin]
      have h := hldp true false o
      have hexpand : (Real.exp ε - 1) * (R false).prob o
          = Real.exp ε * (R false).prob o - (R false).prob o := by ring
      linarith
  have hmixQ : ∀ o, c o ≤ (mix Q R).prob o := by
    intro o
    have h1 : c o ≤ (R true).prob o := min_le_left _ _
    have h2 : c o ≤ (R false).prob o := min_le_right _ _
    simp only [FinDist.mix, Fintype.sum_bool, hQ, hQf]
    nlinarith [hc0 o]
  have hterm : ∀ o, ((mix P R).prob o - (mix Q R).prob o) ^ 2 / (mix Q R).prob o
      ≤ 4 * a ^ 2 * (Real.exp ε - 1) ^ 2 * c o := by
    intro o
    rcases eq_or_lt_of_le (hc0 o) with hzero | hpos
    · -- the randomizer never outputs `o` from one of the two records: then it never does from
      -- either, and the term vanishes
      have hd : (R true).prob o - (R false).prob o = 0 := by
        have := habs o
        rw [← hzero] at this
        have h0 : |(R true).prob o - (R false).prob o| ≤ 0 := by simpa using this
        exact abs_nonpos_iff.mp h0
      rw [hdiff o, hd]
      simp [← hzero]
    · have hQpos : 0 < (mix Q R).prob o := lt_of_lt_of_le hpos (hmixQ o)
      rw [hdiff o, div_le_iff₀ hQpos]
      have hsq : (2 * a * ((R true).prob o - (R false).prob o)) ^ 2
          ≤ 4 * a ^ 2 * ((Real.exp ε - 1) * c o) ^ 2 := by
        have h1 : ((R true).prob o - (R false).prob o) ^ 2 ≤ ((Real.exp ε - 1) * c o) ^ 2 := by
          have := habs o
          nlinarith [abs_nonneg ((R true).prob o - (R false).prob o),
            sq_abs ((R true).prob o - (R false).prob o),
            mul_nonneg (by linarith : (0:ℝ) ≤ Real.exp ε - 1) (hc0 o)]
        nlinarith [sq_nonneg a]
      have hstep : 4 * a ^ 2 * ((Real.exp ε - 1) * c o) ^ 2
          ≤ 4 * a ^ 2 * (Real.exp ε - 1) ^ 2 * c o * (mix Q R).prob o := by
        have hcq := hmixQ o
        have hcoef : 0 ≤ 4 * a ^ 2 * (Real.exp ε - 1) ^ 2 := by positivity
        nlinarith [hc0 o, hcoef, hpos]
      linarith
  calc ∑ o, ((mix P R).prob o - (mix Q R).prob o) ^ 2 / (mix Q R).prob o
      ≤ ∑ o, 4 * a ^ 2 * (Real.exp ε - 1) ^ 2 * c o := Finset.sum_le_sum fun o _ => hterm o
    _ = 4 * a ^ 2 * (Real.exp ε - 1) ^ 2 * ∑ o, c o := by rw [Finset.mul_sum]
    _ ≤ 4 * a ^ 2 * (Real.exp ε - 1) ^ 2 * 1 := by
        have hsum : ∑ o, c o ≤ 1 := by
          calc ∑ o, c o ≤ ∑ o, (R true).prob o := Finset.sum_le_sum fun o _ => min_le_left _ _
            _ = 1 := (R true).prob_sum
        have hcoef : 0 ≤ 4 * a ^ 2 * (Real.exp ε - 1) ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_left hsum hcoef
    _ = 4 * a ^ 2 * (Real.exp ε - 1) ^ 2 := by ring

/-- `∑ q²/q' = 1 + χ²(q ‖ q')`. -/
lemma sum_sq_div_eq_one_add_chiSq {α : Type*} [Fintype α] (q q' : FinDist α)
    (hq' : ∀ x, 0 < q'.prob x) :
    ∑ x, q.prob x ^ 2 / q'.prob x = 1 + ∑ x, (q.prob x - q'.prob x) ^ 2 / q'.prob x := by
  have hterm : ∀ x, (q.prob x - q'.prob x) ^ 2 / q'.prob x
      = q.prob x ^ 2 / q'.prob x - 2 * q.prob x + q'.prob x := by
    intro x
    have := (hq' x).ne'
    field_simp
    ring
  rw [Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => hterm x]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, q.prob_sum, q'.prob_sum]
  ring

/-- **The local model cannot beat `1/(ε√n)`.**  Every learner that sees `n` i.i.d. messages of an
`ε`-local randomizer suffers expected excess risk at least `(4/5)·2a` on one of the two data
distributions separated by `2a`, as soon as `40 n a² (e^ε-1)² ≤ 1`.  Solving for `a`, the
achievable accuracy in the local model is `Ω(1/(ε√n))`, against `O(1/(εn))` in the central
model. -/
theorem local_dp_lower_bound {Ω' : Type*} [Fintype Ω'] {n : ℕ} (hn : 0 < n)
    (R : Bool → FinDist Ω) {ε : ℝ} (hε : 0 ≤ ε) (hldp : IsLDP R ε)
    (hRpos : ∀ z o, 0 < (R z).prob o)
    (A : (Fin n → Ω) → FinDist Ω') (pred : Ω' → Bool)
    (P Q : FinDist Bool) {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 2)
    (hP : P.prob true = 1 / 2 + a) (hQ : Q.prob true = 1 / 2 - a)
    (hsmall : 40 * (n : ℝ) * a ^ 2 * (Real.exp ε - 1) ^ 2 ≤ 1) :
    2 * a * (4 / 5) ≤
      (sampleDist (mix P R) n).expect
          (fun S => (A S).expect fun o => if pred o then 0 else 2 * a)
        + (sampleDist (mix Q R) n).expect
          (fun S => (A S).expect fun o => if pred o then 2 * a else 0) := by
  classical
  set qP := mix P R with hqP
  set qQ := mix Q R with hqQ
  have hqQpos : ∀ o, 0 < qQ.prob o := by
    intro o
    have : 0 < ∑ z, Q.prob z * (R z).prob o := by
      refine Finset.sum_pos' (fun z _ => mul_nonneg (Q.prob_nonneg z) ((R z).prob_nonneg o)) ?_
      refine ⟨false, Finset.mem_univ _, ?_⟩
      have hQf : Q.prob false = 1 / 2 + a := by
        have := finDist_bool_false Q; rw [hQ] at this; linarith
      exact mul_pos (by rw [hQf]; linarith) (hRpos false o)
    exact this
  -- the χ² divergence of a single message
  have hchi1 : ∑ o, (qP.prob o - qQ.prob o) ^ 2 / qQ.prob o
      ≤ 4 * a ^ 2 * (Real.exp ε - 1) ^ 2 :=
    chiSq_mix_le_of_ldp R hε hldp P Q ha.le ha2 hP hQ
  have hchi1nn : 0 ≤ ∑ o, (qP.prob o - qQ.prob o) ^ 2 / qQ.prob o :=
    Finset.sum_nonneg fun o _ => div_nonneg (sq_nonneg _) (hqQpos o).le
  -- tensorization over the `n` users
  have htensor : ∑ S : Fin n → Ω, ((sampleDist qP n).prob S - (sampleDist qQ n).prob S) ^ 2
      / (sampleDist qQ n).prob S
      = (∑ o, qP.prob o ^ 2 / qQ.prob o) ^ n - 1 := chiSq_sampleDist qP qQ hqQpos n
  have hbase : ∑ o, qP.prob o ^ 2 / qQ.prob o
      = 1 + ∑ o, (qP.prob o - qQ.prob o) ^ 2 / qQ.prob o :=
    sum_sq_div_eq_one_add_chiSq qP qQ hqQpos
  set u : ℝ := ∑ o, (qP.prob o - qQ.prob o) ^ 2 / qQ.prob o with hu
  have hun : (0 : ℝ) ≤ u := hchi1nn
  have hnu : (n : ℝ) * u ≤ 1 / 10 := by
    have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_le_mul_of_nonneg_left hchi1 hn']
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu10 : u ≤ 1 / 10 := by nlinarith
  -- `(1 + u)^n ≤ 1/(1 - n u) ≤ 10/9`
  have hbern : 1 - (n : ℝ) * u ≤ (1 - u) ^ n := by
    have h := one_add_mul_le_pow (a := -u) (by linarith) n
    have hrw : 1 + (n : ℝ) * (-u) = 1 - (n : ℝ) * u := by ring
    have hrw2 : (1 : ℝ) + -u = 1 - u := by ring
    rw [hrw, hrw2] at h
    exact h
  have h9 : (9 : ℝ) / 10 ≤ (1 - u) ^ n := by linarith
  have hprod : (1 + u) ^ n * (1 - u) ^ n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hpowpos : (0 : ℝ) ≤ (1 + u) ^ n := pow_nonneg (by linarith) n
  have hchiN : (1 + u) ^ n - 1 ≤ 1 / 9 := by nlinarith [hprod, h9, hpowpos]
  -- hence the two transcript distributions overlap
  have hchiNsmall : ∑ S : Fin n → Ω, ((sampleDist qP n).prob S - (sampleDist qQ n).prob S) ^ 2
      / (sampleDist qQ n).prob S ≤ 1 / 9 := by
    rw [htensor, hbase]
    linarith
  have hqQnpos : ∀ S : Fin n → Ω, 0 < (sampleDist qQ n).prob S := by
    intro S
    rw [sampleDist_prob]
    exact Finset.prod_pos fun i _ => hqQpos (S i)
  have habs : ∑ S : Fin n → Ω, |(sampleDist qP n).prob S - (sampleDist qQ n).prob S| ≤ 1 / 3 := by
    have h1 := sum_abs_le_sqrt_chiSq (sampleDist qP n) (sampleDist qQ n) hqQnpos
    have h2 : Real.sqrt (∑ S : Fin n → Ω, ((sampleDist qP n).prob S - (sampleDist qQ n).prob S) ^ 2
        / (sampleDist qQ n).prob S) ≤ Real.sqrt (1 / 9) := Real.sqrt_le_sqrt hchiNsmall
    have h3 : Real.sqrt (1 / 9) = 1 / 3 := by
      rw [show (1 : ℝ) / 9 = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hoverlap : (4 : ℝ) / 5 ≤ ∑ S : Fin n → Ω,
      min ((sampleDist qP n).prob S) ((sampleDist qQ n).prob S) := by
    rw [sum_min_eq_one_sub_tv]
    linarith
  -- Le Cam
  set u' : Ω' → ℝ := fun o => if pred o then (1 : ℝ) else 0 with hu'
  set v' : Ω' → ℝ := fun o => if pred o then (0 : ℝ) else 1 with hv'
  have hu'0 : ∀ o, 0 ≤ u' o := by intro o; by_cases h : pred o <;> simp [hu', h]
  have hv'0 : ∀ o, 0 ≤ v' o := by intro o; by_cases h : pred o <;> simp [hv', h]
  have hu'v' : ∀ o, u' o + v' o = 1 := by intro o; by_cases h : pred o <;> simp [hu', hv', h]
  have htp := two_point_generic A (sampleDist qP n) (sampleDist qQ n) u' v' hu'0 hv'0 hu'v'
  -- rescale the indicators by the risk gap `2a`
  have hinnerP : ∀ S : Fin n → Ω,
      ((A S).expect fun o => if pred o then (0 : ℝ) else 2 * a) = 2 * a * (A S).expect v' := by
    intro S
    rw [← FinDist.expect_const_mul]
    congr 1
    funext o
    by_cases h : pred o
    · simp [hv', h]
    · simp [hv', h]
  have hinnerQ : ∀ S : Fin n → Ω,
      ((A S).expect fun o => if pred o then 2 * a else (0 : ℝ)) = 2 * a * (A S).expect u' := by
    intro S
    rw [← FinDist.expect_const_mul]
    congr 1
    funext o
    by_cases h : pred o
    · simp [hu', h]
    · simp [hu', h]
  have hscaleP : (sampleDist qP n).expect (fun S => (A S).expect fun o => if pred o then 0
      else 2 * a) = 2 * a * (sampleDist qP n).expect (fun S => (A S).expect v') := by
    rw [← FinDist.expect_const_mul]
    congr 1
    funext S
    exact hinnerP S
  have hscaleQ : (sampleDist qQ n).expect (fun S => (A S).expect fun o => if pred o then 2 * a
      else 0) = 2 * a * (sampleDist qQ n).expect (fun S => (A S).expect u') := by
    rw [← FinDist.expect_const_mul]
    congr 1
    funext S
    exact hinnerQ S
  rw [hscaleP, hscaleQ, ← mul_add]
  have h2a : 0 < 2 * a := by linarith
  have := mul_le_mul_of_nonneg_left (le_trans hoverlap htp) h2a.le
  linarith

/-- **The local-model rate, explicitly.**  Taking `a = 1/(7 (e^ε - 1) √n)`, every `ε`-locally
private protocol has expected excess risk at least `1/(9 (e^ε - 1) √n) ≍ 1/(ε √n)` on one of the
two data distributions.  In the central model the exponential mechanism of
`RequestProject.QML.ExpMech` attains `O(log|Ω|/(ε n))`, so the local model is worse by a factor
`≍ √n`: this is the quantitative separation between the two trust models. -/
theorem local_dp_lower_bound_explicit {Ω' : Type*} [Fintype Ω'] {n : ℕ} (hn : 0 < n)
    (R : Bool → FinDist Ω) {ε : ℝ} (hε : 0 < ε) (hldp : IsLDP R ε)
    (hRpos : ∀ z o, 0 < (R z).prob o)
    (A : (Fin n → Ω) → FinDist Ω') (pred : Ω' → Bool)
    (P Q : FinDist Bool) {a : ℝ}
    (haval : a = 1 / (7 * (Real.exp ε - 1) * Real.sqrt n)) (ha2 : a ≤ 1 / 2)
    (hP : P.prob true = 1 / 2 + a) (hQ : Q.prob true = 1 / 2 - a) :
    1 / (9 * (Real.exp ε - 1) * Real.sqrt n) ≤
      max ((sampleDist (mix P R) n).expect
          (fun S => (A S).expect fun o => if pred o then 0 else 2 * a))
        ((sampleDist (mix Q R) n).expect
          (fun S => (A S).expect fun o => if pred o then 2 * a else 0)) := by
  have hexp1 : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hd : 0 < Real.exp ε - 1 := by linarith
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsq2 : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hapos : 0 < a := by
    rw [haval]; positivity
  have hsmall : 40 * (n : ℝ) * a ^ 2 * (Real.exp ε - 1) ^ 2 ≤ 1 := by
    rw [haval]
    have hne : (7 * (Real.exp ε - 1) * Real.sqrt n) ≠ 0 := by positivity
    field_simp
    nlinarith [hsq2, sq_nonneg (Real.exp ε - 1), hd, hsq]
  have hmain := local_dp_lower_bound hn R hε.le hldp hRpos A pred P Q hapos ha2 hP hQ hsmall
  set X := (sampleDist (mix P R) n).expect
      (fun S => (A S).expect fun o => if pred o then 0 else 2 * a) with hX
  set Y := (sampleDist (mix Q R) n).expect
      (fun S => (A S).expect fun o => if pred o then 2 * a else 0) with hY
  have hmax : X + Y ≤ 2 * max X Y := by
    have h1 : X ≤ max X Y := le_max_left _ _
    have h2 : Y ≤ max X Y := le_max_right _ _
    linarith
  have hlow : 2 * a * (4 / 5) ≤ 2 * max X Y := le_trans hmain hmax
  have hgoal : 1 / (9 * (Real.exp ε - 1) * Real.sqrt n) ≤ a * (4 / 5) := by
    rw [haval]
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hd, hsq]
  linarith

end DP

end QML
