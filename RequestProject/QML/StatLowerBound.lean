import RequestProject.QML.Privacy

/-!
# A statistical lower bound: the `1/√n` rate cannot be improved

The uniform-convergence bound of `RequestProject.QML.UniformConvergence` gives a generalization
gap `Õ(√(T log n / n))`.  This file proves, by a two-point (Le Cam) argument, that the `1/√n`
dependence is unavoidable for *any* learner — private or not, quantum or not — already for the
one-parameter variational family that predicts a `±1` label from a single measured qubit.

The construction: two data distributions `P = Bernoulli(1/2 + a)` and `Q = Bernoulli(1/2 - a)`
with `a = 1/(16√n)`.  Predicting `true` is optimal under `P` and suboptimal by `2a` under `Q`, and
vice versa; the two `n`-fold product distributions overlap in at least `86%` of their mass, so no
learner can be right on both.

* `sum_min_eq_one_sub_tv` : overlap `= 1 - TV`;
* `sum_abs_le_sqrt_chiSq` : Cauchy–Schwarz, `2 TV ≤ √(χ²)`;
* `chiSq_sampleDist` : tensorization of `χ²` over an i.i.d. sample;
* `overlap_ge` : the product overlap is at least `0.86` at `a = 1/(16√n)`;
* `lecam_two_point`, `stat_lower_bound_sqrt_n` : hence some distribution forces expected excess
  risk `≥ 1/(20√n)`.

Combined with the `Õ(√(T log n / n))` upper bound this determines the `n`-dependence of the rate.
The matching `√T` dependence would require a `T`-fold Assouad construction and is left open.
-/

namespace QML

namespace DP

open Finset FinDist

variable {Ω : Type*} [Fintype Ω]

/-- The overlap of two finite distributions equals one minus their total-variation distance. -/
lemma sum_min_eq_one_sub_tv {α : Type*} [Fintype α] (q q' : FinDist α) :
    ∑ a, min (q.prob a) (q'.prob a) = 1 - (1 / 2) * ∑ a, |q.prob a - q'.prob a| := by
  have hmin : ∀ x y : ℝ, min x y = (x + y - |x - y|) / 2 := by
    intro x y
    have h1 := min_add_max x y
    have h2 := max_sub_min_eq_abs x y
    rw [abs_sub_comm] at h2
    linarith
  calc ∑ a, min (q.prob a) (q'.prob a)
      = ∑ a, ((q.prob a + q'.prob a - |q.prob a - q'.prob a|) / 2) :=
        Finset.sum_congr rfl fun a _ => hmin _ _
    _ = (∑ a, q.prob a + ∑ a, q'.prob a - ∑ a, |q.prob a - q'.prob a|) / 2 := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = 1 - (1 / 2) * ∑ a, |q.prob a - q'.prob a| := by
        rw [q.prob_sum, q'.prob_sum]; ring

/-- Cauchy–Schwarz: the `ℓ¹` distance is controlled by the `χ²` divergence. -/
lemma sum_abs_le_sqrt_chiSq {α : Type*} [Fintype α] (q q' : FinDist α)
    (hq' : ∀ a, 0 < q'.prob a) :
    ∑ a, |q.prob a - q'.prob a|
      ≤ Real.sqrt (∑ a, (q.prob a - q'.prob a) ^ 2 / q'.prob a) := by
  set f : α → ℝ := fun a => |q.prob a - q'.prob a| / Real.sqrt (q'.prob a) with hf
  set g : α → ℝ := fun a => Real.sqrt (q'.prob a) with hg
  have hsqrtpos : ∀ a, 0 < Real.sqrt (q'.prob a) := fun a => Real.sqrt_pos.2 (hq' a)
  have hfg : ∀ a, f a * g a = |q.prob a - q'.prob a| := by
    intro a
    have hne := (hsqrtpos a).ne'
    simp only [hf, hg]
    field_simp
  have hf2 : ∀ a, f a ^ 2 = (q.prob a - q'.prob a) ^ 2 / q'.prob a := by
    intro a
    simp only [hf]
    rw [div_pow, Real.sq_sqrt (hq' a).le, sq_abs]
  have hg2 : ∀ a, g a ^ 2 = q'.prob a := fun a => by simp only [hg]; exact Real.sq_sqrt (hq' a).le
  have hcs := sum_mul_sq_le_sq_mul_sq Finset.univ f g
  rw [Finset.sum_congr rfl (fun a (_ : a ∈ Finset.univ) => hfg a),
    Finset.sum_congr rfl (fun a (_ : a ∈ Finset.univ) => hf2 a),
    Finset.sum_congr rfl (fun a (_ : a ∈ Finset.univ) => hg2 a), q'.prob_sum, mul_one] at hcs
  have hnn : 0 ≤ ∑ a, |q.prob a - q'.prob a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hchinn : 0 ≤ ∑ a, (q.prob a - q'.prob a) ^ 2 / q'.prob a :=
    Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (hq' a).le
  exact (Real.le_sqrt hnn hchinn).2 hcs

/-- Expanding a product of sums: the `n`-fold sum of a product factorises. -/
lemma sum_prod_pow {α : Type*} [Fintype α] [DecidableEq α] (h : α → ℝ) (n : ℕ) :
    ∑ S : Fin n → α, ∏ i, h (S i) = (∑ a, h a) ^ n := by
  have hkey := Finset.prod_univ_sum (ι := Fin n) (κ := fun _ => α)
    (fun _ : Fin n => (Finset.univ : Finset α)) (fun _ a => h a)
  simp only [Fintype.piFinset_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hkey
  exact hkey.symm

/-- Tensorization of the `χ²` divergence over an i.i.d. sample. -/
lemma chiSq_sampleDist {α : Type*} [Fintype α] [DecidableEq α] (q q' : FinDist α)
    (hq' : ∀ a, 0 < q'.prob a) (n : ℕ) :
    ∑ S : Fin n → α, ((sampleDist q n).prob S - (sampleDist q' n).prob S) ^ 2
        / (sampleDist q' n).prob S
      = (∑ a, q.prob a ^ 2 / q'.prob a) ^ n - 1 := by
  have hpos : ∀ S : Fin n → α, 0 < (sampleDist q' n).prob S := by
    intro S
    rw [sampleDist_prob]
    exact Finset.prod_pos fun i _ => hq' (S i)
  have hterm : ∀ S : Fin n → α,
      ((sampleDist q n).prob S - (sampleDist q' n).prob S) ^ 2 / (sampleDist q' n).prob S
        = (sampleDist q n).prob S ^ 2 / (sampleDist q' n).prob S
          - 2 * (sampleDist q n).prob S + (sampleDist q' n).prob S := by
    intro S
    have hS := (hpos S).ne'
    field_simp
    ring
  rw [Finset.sum_congr rfl (fun S (_ : S ∈ Finset.univ) => hterm S)]
  have hsq : ∑ S : Fin n → α, (sampleDist q n).prob S ^ 2 / (sampleDist q' n).prob S
      = (∑ a, q.prob a ^ 2 / q'.prob a) ^ n := by
    rw [← sum_prod_pow (fun a => q.prob a ^ 2 / q'.prob a) n]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [sampleDist_prob, sampleDist_prob, ← Finset.prod_pow, ← Finset.prod_div_distrib]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsq, ← Finset.mul_sum,
    (sampleDist q n).prob_sum, (sampleDist q' n).prob_sum]
  ring

/-! ### The two-point construction -/

lemma finDist_bool_false (q : FinDist Bool) : q.prob false = 1 - q.prob true := by
  have := q.prob_sum
  rw [Fintype.sum_bool] at this
  linarith

/-- At separation `a = 1/(16√n)` the two `n`-fold product distributions still overlap in at least
`86%` of their mass. -/
theorem overlap_ge {n : ℕ} (hn : 0 < n) (P Q : FinDist Bool) {a : ℝ} (ha : 0 < a)
    (han : a = 1 / (16 * Real.sqrt n)) (hP : P.prob true = 1 / 2 + a)
    (hQ : Q.prob true = 1 / 2 - a) :
    (86 : ℝ) / 100 ≤ ∑ S : Fin n → Bool,
      min ((sampleDist P n).prob S) ((sampleDist Q n).prob S) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn'.le
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hn1
  have ha2 : a ^ 2 = 1 / (256 * n) := by
    rw [han, div_pow, one_pow, mul_pow, hsq]
    norm_num
  have hasmall : a ≤ 1 / 16 := by
    rw [han]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- the two Bernoulli distributions are supported everywhere
  have hQpos : ∀ b : Bool, 0 < Q.prob b := by
    intro b
    cases b with
    | true => rw [hQ]; linarith
    | false => rw [finDist_bool_false, hQ]; linarith
  -- the single-letter `χ²` quantity
  set c : ℝ := ∑ b, P.prob b ^ 2 / Q.prob b with hc
  have hden : (0 : ℝ) < 1 / 4 - a ^ 2 := by nlinarith
  have h1 : (1 : ℝ) / 2 - a ≠ 0 := by intro h; linarith
  have h2 : (1 : ℝ) / 2 + a ≠ 0 := by intro h; linarith
  have h3 : (1 : ℝ) / 4 - a ^ 2 ≠ 0 := ne_of_gt hden
  have h4 : (1 : ℝ) - 4 * a ^ 2 ≠ 0 := by intro h; exact h3 (by linarith)
  have h5 : (1 : ℝ) - 2 * a ≠ 0 := by intro h; exact h1 (by linarith)
  have h6 : (1 : ℝ) + 2 * a ≠ 0 := by intro h; exact h2 (by linarith)
  have hcval : c = (1 / 4 + 3 * a ^ 2) / (1 / 4 - a ^ 2) := by
    rw [hc, Fintype.sum_bool, hP, hQ, finDist_bool_false, finDist_bool_false, hP, hQ]
    rw [show (1 : ℝ) - (1 / 2 + a) = 1 / 2 - a by ring,
      show (1 : ℝ) - (1 / 2 - a) = 1 / 2 + a by ring]
    rw [div_add_div _ _ h1 h2, div_eq_div_iff (by intro h; exact h3 (by nlinarith)) h3]
    ring
  have hc1 : c - 1 = 4 * a ^ 2 / (1 / 4 - a ^ 2) := by
    rw [hcval]
    field_simp
    ring
  have hcbound : c - 1 ≤ 4 / (63 * n) := by
    rw [hc1]
    have hDlow : (63 : ℝ) / 256 ≤ 1 / 4 - a ^ 2 := by
      rw [ha2]
      have : (1 : ℝ) / (256 * n) ≤ 1 / 256 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have hstep1 : 4 * a ^ 2 / (1 / 4 - a ^ 2) ≤ 4 * a ^ 2 / (63 / 256) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hDlow
    have hstep2 : 4 * a ^ 2 / (63 / 256 : ℝ) = 4 / (63 * n) := by
      rw [ha2]; field_simp
    linarith
  have hc0 : 0 ≤ c := by
    rw [hcval]
    positivity
  -- `c^n ≤ exp(n (c-1)) ≤ exp(4/63) ≤ 63/59`
  have hcexp : c ^ n ≤ Real.exp ((n : ℝ) * (c - 1)) := by
    have h1 : c ≤ Real.exp (c - 1) := by
      have := Real.add_one_le_exp (c - 1)
      linarith
    calc c ^ n ≤ Real.exp (c - 1) ^ n := pow_le_pow_left₀ hc0 h1 n
      _ = Real.exp ((n : ℝ) * (c - 1)) := (Real.exp_nat_mul (c - 1) n).symm
  have hnc : (n : ℝ) * (c - 1) ≤ 4 / 63 := by
    calc (n : ℝ) * (c - 1) ≤ (n : ℝ) * (4 / (63 * n)) :=
          mul_le_mul_of_nonneg_left hcbound hn'.le
      _ = 4 / 63 := by field_simp
  have hexpbound : Real.exp ((n : ℝ) * (c - 1)) ≤ 63 / 59 := by
    have h1 : Real.exp ((n : ℝ) * (c - 1)) ≤ Real.exp (4 / 63) := Real.exp_le_exp.2 hnc
    have h2 : Real.exp (4 / 63) ≤ 63 / 59 := by
      have hneg := Real.add_one_le_exp (-(4 / 63 : ℝ))
      have hpos : 0 < Real.exp (4 / 63) := Real.exp_pos _
      have hinv : Real.exp (-(4 / 63 : ℝ)) = (Real.exp (4 / 63))⁻¹ := Real.exp_neg _
      rw [hinv] at hneg
      have h59 : (0 : ℝ) < 59 / 63 := by norm_num
      have : (59 : ℝ) / 63 ≤ (Real.exp (4 / 63))⁻¹ := by linarith
      rw [le_inv_comm₀ h59 hpos] at this
      calc Real.exp (4 / 63) ≤ (59 / 63 : ℝ)⁻¹ := this
        _ = 63 / 59 := by norm_num
    linarith
  -- assemble
  have hchi : ∑ S : Fin n → Bool, ((sampleDist P n).prob S - (sampleDist Q n).prob S) ^ 2
      / (sampleDist Q n).prob S ≤ 4 / 59 := by
    rw [chiSq_sampleDist P Q hQpos n, ← hc]
    linarith [hcexp, hexpbound]
  have hQnpos : ∀ S : Fin n → Bool, 0 < (sampleDist Q n).prob S := by
    intro S
    rw [sampleDist_prob]
    exact Finset.prod_pos fun i _ => hQpos (S i)
  have habs : ∑ S : Fin n → Bool, |(sampleDist P n).prob S - (sampleDist Q n).prob S|
      ≤ 27 / 100 := by
    calc ∑ S : Fin n → Bool, |(sampleDist P n).prob S - (sampleDist Q n).prob S|
        ≤ Real.sqrt (∑ S : Fin n → Bool, ((sampleDist P n).prob S - (sampleDist Q n).prob S) ^ 2
            / (sampleDist Q n).prob S) := sum_abs_le_sqrt_chiSq _ _ hQnpos
      _ ≤ Real.sqrt (4 / 59) := Real.sqrt_le_sqrt hchi
      _ ≤ 27 / 100 := by
          rw [show (27 : ℝ) / 100 = Real.sqrt ((27 / 100) ^ 2) by
            rw [Real.sqrt_sq (by norm_num)]]
          refine Real.sqrt_le_sqrt ?_
          norm_num
  rw [sum_min_eq_one_sub_tv]
  linarith

/-- **Le Cam's two-point bound.**  For any learner `A` returning a hypothesis whose prediction is
`pred o`, the sum of the expected excess risks under the two distributions is at least `2 a` times
their overlap. -/
theorem lecam_two_point {n : ℕ} (A : (Fin n → Bool) → FinDist Ω) (pred : Ω → Bool)
    (P Q : FinDist Bool) {a c : ℝ} (ha : 0 < a)
    (hoverlap : c ≤ ∑ S : Fin n → Bool,
      min ((sampleDist P n).prob S) ((sampleDist Q n).prob S)) :
    2 * a * c ≤
      (sampleDist P n).expect (fun S => (A S).expect fun o => if pred o then 0 else 2 * a)
        + (sampleDist Q n).expect (fun S => (A S).expect fun o => if pred o then 2 * a else 0) := by
  classical
  set u : (Fin n → Bool) → ℝ := fun S => (A S).expect (fun o => if pred o then (1 : ℝ) else 0)
    with hu
  set v : (Fin n → Bool) → ℝ := fun S => (A S).expect (fun o => if pred o then (0 : ℝ) else 1)
    with hv
  have hu0 : ∀ S, 0 ≤ u S := fun S =>
    (A S).expect_nonneg fun o => by by_cases h : pred o <;> simp [h]
  have hv0 : ∀ S, 0 ≤ v S := fun S =>
    (A S).expect_nonneg fun o => by by_cases h : pred o <;> simp [h]
  have huv : ∀ S, u S + v S = 1 := by
    intro S
    have hterm : ∀ o : Ω, (A S).prob o * (if pred o then (1 : ℝ) else 0)
        + (A S).prob o * (if pred o then (0 : ℝ) else 1) = (A S).prob o := by
      intro o
      by_cases h : pred o <;> simp [h, mul_comm]
    simp only [hu, hv, FinDist.expect, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun o (_ : o ∈ Finset.univ) => hterm o)]
    exact (A S).prob_sum
  have hexcP : (sampleDist P n).expect (fun S => (A S).expect fun o => if pred o then 0 else 2 * a)
      = ∑ S, (sampleDist P n).prob S * (2 * a * v S) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    simp only [hv, FinDist.expect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases h : pred o <;> simp [h, mul_comm]
  have hexcQ : (sampleDist Q n).expect (fun S => (A S).expect fun o => if pred o then 2 * a else 0)
      = ∑ S, (sampleDist Q n).prob S * (2 * a * u S) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    simp only [hu, FinDist.expect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases h : pred o <;> simp [h, mul_comm]
  rw [hexcP, hexcQ, ← Finset.sum_add_distrib]
  have hkey : ∀ S : Fin n → Bool,
      2 * a * min ((sampleDist P n).prob S) ((sampleDist Q n).prob S)
        ≤ (sampleDist P n).prob S * (2 * a * v S) + (sampleDist Q n).prob S * (2 * a * u S) := by
    intro S
    have h1 : min ((sampleDist P n).prob S) ((sampleDist Q n).prob S) ≤ (sampleDist P n).prob S :=
      min_le_left _ _
    have h2 : min ((sampleDist P n).prob S) ((sampleDist Q n).prob S) ≤ (sampleDist Q n).prob S :=
      min_le_right _ _
    set m := min ((sampleDist P n).prob S) ((sampleDist Q n).prob S) with hm
    have hp1 : m * (2 * a * v S) ≤ (sampleDist P n).prob S * (2 * a * v S) :=
      mul_le_mul_of_nonneg_right h1 (mul_nonneg (by positivity) (hv0 S))
    have hp2 : m * (2 * a * u S) ≤ (sampleDist Q n).prob S * (2 * a * u S) :=
      mul_le_mul_of_nonneg_right h2 (mul_nonneg (by positivity) (hu0 S))
    have hsum : m * (2 * a * v S) + m * (2 * a * u S) = 2 * a * m := by
      calc m * (2 * a * v S) + m * (2 * a * u S) = 2 * a * m * (u S + v S) := by ring
        _ = 2 * a * m := by rw [huv S, mul_one]
    linarith
  calc 2 * a * c ≤ 2 * a * ∑ S : Fin n → Bool,
        min ((sampleDist P n).prob S) ((sampleDist Q n).prob S) := by
        exact mul_le_mul_of_nonneg_left hoverlap (by positivity)
    _ = ∑ S : Fin n → Bool, 2 * a * min ((sampleDist P n).prob S) ((sampleDist Q n).prob S) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ S : Fin n → Bool, ((sampleDist P n).prob S * (2 * a * v S)
          + (sampleDist Q n).prob S * (2 * a * u S)) := Finset.sum_le_sum fun S _ => hkey S

/-- **The `1/√n` rate is unavoidable.**  For every learner there is one of the two data
distributions on which its expected excess risk is at least `1/(20√n)`. -/
theorem stat_lower_bound_sqrt_n {n : ℕ} (hn : 0 < n) (A : (Fin n → Bool) → FinDist Ω)
    (pred : Ω → Bool) (P Q : FinDist Bool) {a : ℝ} (ha : 0 < a)
    (han : a = 1 / (16 * Real.sqrt n)) (hP : P.prob true = 1 / 2 + a)
    (hQ : Q.prob true = 1 / 2 - a) :
    1 / (20 * Real.sqrt n) ≤
      max ((sampleDist P n).expect (fun S => (A S).expect fun o => if pred o then 0 else 2 * a))
        ((sampleDist Q n).expect (fun S => (A S).expect fun o => if pred o then 2 * a else 0)) := by
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hov := overlap_ge hn P Q ha han hP hQ
  have hlc := lecam_two_point A pred P Q ha hov
  set X := (sampleDist P n).expect (fun S => (A S).expect fun o => if pred o then 0 else 2 * a)
    with hX
  set Y := (sampleDist Q n).expect (fun S => (A S).expect fun o => if pred o then 2 * a else 0)
    with hY
  have hmax : X + Y ≤ 2 * max X Y := by
    have h1 : X ≤ max X Y := le_max_left _ _
    have h2 : Y ≤ max X Y := le_max_right _ _
    linarith
  have hlow : 2 * a * (86 / 100) ≤ 2 * max X Y := le_trans hlc hmax
  have haval : a = 1 / (16 * Real.sqrt n) := han
  have hgoal : 1 / (20 * Real.sqrt n) ≤ a * (86 / 100) := by
    rw [haval]
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hsqrt]
  linarith
end DP

end QML
