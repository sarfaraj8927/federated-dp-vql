import RequestProject.QML.StatLowerBound

/-!
# An Assouad lower bound: the `√T` in the rate is real

`RequestProject.QML.StatLowerBound` proves the `Ω(1/√n)` statistical lower bound by a two-point
argument, which is tight in `n` but says nothing about the number `T` of trainable gates.  The
upper bound of `RequestProject.QML.UniformConvergence` is `Õ(√(T/n))`, and matching the `√T`
factor was listed as an open problem.  This file closes it, by the `T`-fold (Assouad) version of
the two-point construction.

**The construction.**  A model with `T` parameters can encode `T` independent binary decisions.
We give the learner a *balanced* sample: `m` records for each of the `T` decisions, so
`n = T m` records in all.  Decision `k` is governed by an unknown sign `σ k`, the records for
decision `k` being `Bernoulli(1/2 ± a)` bits.  A hypothesis predicts one bit per decision, and
under the `0-1` loss its excess risk over the Bayes predictor is
`(2a/T) · #{k : prediction k ≠ σ k}` (`QML.DP.assouadExcess`).

**The bound.**  Because decision `k` is supported by only `m = n/T` records, no learner can get it
right with probability better than a constant when `a ≍ 1/√m`; averaging over the `2^T` sign
vectors (`QML.DP.assouad_average_lower`) the expected excess risk is at least `a · 0.86`, so with
`a = 1/(16√m)` some sign vector forces expected excess risk

`≥ 1/(20 √m) = (1/20) √(T/n)`   (`QML.DP.assouad_lower_bound_sqrt_T_div_n`),

matching the `√(T/n)` of the upper bound up to the logarithmic factor.

The intermediate results are of independent interest: `QML.DP.two_point_generic` is the Le Cam
two-point inequality for an arbitrary finite data space, and `QML.DP.overlap_pi_of_eq_off` says
that the overlap of two product distributions differing in a single block equals the overlap of
that block.
-/

namespace QML

namespace DP

open Finset FinDist

variable {Ω : Type*} [Fintype Ω]

/-! ### Two generic ingredients -/

/-- **Le Cam's two-point inequality**, in the form: for any randomized learner and any pair of
complementary `[0,1]`-valued "error indicators" `u, v` on its output, the two error probabilities
sum to at least the overlap of the two data distributions. -/
theorem two_point_generic {D : Type*} [Fintype D] (A : D → FinDist Ω) (P Q : FinDist D)
    (u v : Ω → ℝ) (hu0 : ∀ o, 0 ≤ u o) (hv0 : ∀ o, 0 ≤ v o) (huv : ∀ o, u o + v o = 1) :
    ∑ S, min (P.prob S) (Q.prob S)
      ≤ P.expect (fun S => (A S).expect v) + Q.expect (fun S => (A S).expect u) := by
  have hexpu : ∀ S, 0 ≤ (A S).expect u := fun S => (A S).expect_nonneg hu0
  have hexpv : ∀ S, 0 ≤ (A S).expect v := fun S => (A S).expect_nonneg hv0
  have hsum1 : ∀ S, (A S).expect u + (A S).expect v = 1 := by
    intro S
    simp only [FinDist.expect, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun o (_ : o ∈ Finset.univ) => by
      rw [← mul_add, huv o, mul_one])]
    exact (A S).prob_sum
  have hterm : ∀ S, min (P.prob S) (Q.prob S)
      ≤ P.prob S * (A S).expect v + Q.prob S * (A S).expect u := by
    intro S
    have h1 : min (P.prob S) (Q.prob S) * (A S).expect v ≤ P.prob S * (A S).expect v :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (hexpv S)
    have h2 : min (P.prob S) (Q.prob S) * (A S).expect u ≤ Q.prob S * (A S).expect u :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (hexpu S)
    have h3 : min (P.prob S) (Q.prob S) * (A S).expect v
        + min (P.prob S) (Q.prob S) * (A S).expect u = min (P.prob S) (Q.prob S) := by
      rw [← mul_add, add_comm ((A S).expect v), hsum1 S, mul_one]
    linarith
  calc ∑ S, min (P.prob S) (Q.prob S)
      ≤ ∑ S, (P.prob S * (A S).expect v + Q.prob S * (A S).expect u) :=
        Finset.sum_le_sum fun S _ => hterm S
    _ = P.expect (fun S => (A S).expect v) + Q.expect (fun S => (A S).expect u) := by
        rw [Finset.sum_add_distrib]; rfl

/-- Summing a product over a product index set. -/
lemma sum_pi_prod {T : ℕ} {Ω' : Fin T → Type*} [∀ j, Fintype (Ω' j)] [∀ j, DecidableEq (Ω' j)]
    (f : ∀ j, Ω' j → ℝ) :
    ∑ S : (∀ j, Ω' j), ∏ j, f j (S j) = ∏ j, ∑ x, f j x := by
  classical
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]

/-- **The overlap of two product distributions that differ in a single block** equals the overlap
of that block: the other, identically distributed, blocks carry no information. -/
theorem overlap_pi_of_eq_off {T : ℕ} {Ω' : Fin T → Type*} [∀ j, Fintype (Ω' j)]
    [∀ j, DecidableEq (Ω' j)] (q q' : ∀ j, FinDist (Ω' j)) (k : Fin T)
    (hoff : ∀ j, j ≠ k → q j = q' j) :
    ∑ S : (∀ j, Ω' j), min ((FinDist.pi q).prob S) ((FinDist.pi q').prob S)
      = ∑ x, min ((q k).prob x) ((q' k).prob x) := by
  classical
  set g : ∀ j, Ω' j → ℝ := fun j x => if j = k then min ((q j).prob x) ((q' j).prob x)
    else (q j).prob x with hg
  have hmin : ∀ S : (∀ j, Ω' j),
      min ((FinDist.pi q).prob S) ((FinDist.pi q').prob S) = ∏ j, g j (S j) := by
    intro S
    have hsplit : ∀ r : ∀ j, FinDist (Ω' j),
        (FinDist.pi r).prob S = (∏ j ∈ Finset.univ.erase k, (r j).prob (S j)) * (r k).prob (S k) :=
      fun r => (Finset.prod_erase_mul Finset.univ (fun j => (r j).prob (S j))
        (Finset.mem_univ k)).symm
    have hcommon : ∏ j ∈ Finset.univ.erase k, (q j).prob (S j)
        = ∏ j ∈ Finset.univ.erase k, (q' j).prob (S j) :=
      Finset.prod_congr rfl fun j hj => by rw [hoff j (Finset.ne_of_mem_erase hj)]
    have hnn : 0 ≤ ∏ j ∈ Finset.univ.erase k, (q j).prob (S j) :=
      Finset.prod_nonneg fun j _ => (q j).prob_nonneg _
    rw [hsplit q, hsplit q', ← hcommon, ← mul_min_of_nonneg _ _ hnn]
    rw [← Finset.prod_erase_mul Finset.univ (fun j => g j (S j)) (Finset.mem_univ k)]
    congr 1
    · exact Finset.prod_congr rfl fun j hj => by
        simp [hg, Finset.ne_of_mem_erase hj]
    · simp [hg]
  rw [Finset.sum_congr rfl fun S (_ : S ∈ Finset.univ) => hmin S, sum_pi_prod g]
  rw [← Finset.prod_erase_mul Finset.univ (fun j => ∑ x, g j x) (Finset.mem_univ k)]
  have hone : ∀ j ∈ Finset.univ.erase k, ∑ x, g j x = 1 := by
    intro j hj
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    simp only [hg, if_neg hjk]
    exact (q j).prob_sum
  rw [Finset.prod_congr rfl hone, Finset.prod_const_one, one_mul]
  simp [hg]

/-! ### The Assouad construction -/

variable {T m : ℕ}

/-- The data distribution attached to the sign vector `σ`: for each of the `T` decisions, `m`
i.i.d. bits, biased `+a` if `σ k` and `-a` otherwise. -/
noncomputable def assouadDist (P Q : FinDist Bool) (m : ℕ) (σ : Fin T → Bool) :
    FinDist (∀ _ : Fin T, Fin m → Bool) :=
  FinDist.pi fun k => sampleDist (if σ k then P else Q) m

/-- The excess risk of a hypothesis predicting the bits `p` when the truth is `σ`: the fraction of
decisions it gets wrong, times the gap `2a`. -/
noncomputable def assouadExcess (a : ℝ) (T : ℕ) (σ p : Fin T → Bool) : ℝ :=
  (2 * a / T) * ∑ k, if p k = σ k then (0 : ℝ) else 1

/-- The `0-1` risk on a fresh test point (a uniformly chosen decision together with its bit) of a
hypothesis predicting the bits `p`, when the truth is `σ`. -/
noncomputable def assouadTestRisk (a : ℝ) (T : ℕ) (σ p : Fin T → Bool) : ℝ :=
  ((1 : ℝ) / T) * ∑ k, if p k = σ k then (1 / 2 - a) else (1 / 2 + a)

/-- `assouadExcess` really is the excess risk: the `0-1` risk of the predictor `p` minus that of
the Bayes-optimal predictor `σ`. -/
lemma assouadTestRisk_sub (a : ℝ) (T : ℕ) (σ p : Fin T → Bool) :
    assouadTestRisk a T σ p - assouadTestRisk a T σ σ = assouadExcess a T σ p := by
  classical
  simp only [assouadTestRisk, assouadExcess]
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : p k = σ k
  · simp [h]
  · simp [h]
    ring

/-- The expected excess risk of the learner `A` (whose output `o` predicts the bits `pred o`) when
the truth is `σ`. -/
noncomputable def assouadRisk (P Q : FinDist Bool) (m : ℕ) (a : ℝ)
    (A : (∀ _ : Fin T, Fin m → Bool) → FinDist Ω) (pred : Ω → Fin T → Bool)
    (σ : Fin T → Bool) : ℝ :=
  (assouadDist P Q m σ).expect fun S => (A S).expect fun o => assouadExcess a T σ (pred o)

/-- Flipping the `k`-th sign. -/
def flipAt (k : Fin T) (σ : Fin T → Bool) : Fin T → Bool := Function.update σ k (!σ k)

lemma flipAt_involutive (k : Fin T) : Function.Involutive (flipAt k) := by
  intro σ
  funext j
  by_cases h : j = k <;> simp [flipAt, h, Function.update_apply]

lemma flipAt_apply_ne {k j : Fin T} (h : j ≠ k) (σ : Fin T → Bool) : flipAt k σ j = σ j := by
  simp [flipAt, Function.update_of_ne h]

lemma flipAt_apply_self (k : Fin T) (σ : Fin T → Bool) : flipAt k σ k = !σ k := by
  simp [flipAt]

/-- The per-decision error probability of the learner. -/
noncomputable def coordErr (P Q : FinDist Bool) (m : ℕ)
    (A : (∀ _ : Fin T, Fin m → Bool) → FinDist Ω) (pred : Ω → Fin T → Bool)
    (σ : Fin T → Bool) (k : Fin T) : ℝ :=
  (assouadDist P Q m σ).expect fun S =>
    (A S).expect fun o => if pred o k = σ k then (0 : ℝ) else 1

lemma assouadRisk_eq_sum (P Q : FinDist Bool) (m : ℕ) (a : ℝ)
    (A : (∀ _ : Fin T, Fin m → Bool) → FinDist Ω) (pred : Ω → Fin T → Bool)
    (σ : Fin T → Bool) :
    assouadRisk P Q m a A pred σ = (2 * a / T) * ∑ k, coordErr P Q m A pred σ k := by
  classical
  have hinner : ∀ S : (∀ _ : Fin T, Fin m → Bool),
      ((A S).expect fun o => assouadExcess a T σ (pred o))
        = (2 * a / T) * ∑ k, (A S).expect (fun o => if pred o k = σ k then (0 : ℝ) else 1) := by
    intro S
    simp only [assouadExcess]
    rw [FinDist.expect_const_mul]
    congr 1
    exact FinDist.expect_finset_sum (A S) Finset.univ
      (fun k o => if pred o k = σ k then (0 : ℝ) else 1)
  simp only [assouadRisk, coordErr, hinner]
  rw [FinDist.expect_const_mul, FinDist.expect_finset_sum]

/-- **The pairing step of Assouad's argument.**  For a fixed decision `k`, the errors made on the
two sign vectors that differ exactly at `k` sum to at least the overlap of the `m`-sample
Bernoulli pair — the other `T-1` blocks are identically distributed and carry no information
about `σ k`. -/
theorem coordErr_pair_ge (P Q : FinDist Bool) (m : ℕ)
    (A : (∀ _ : Fin T, Fin m → Bool) → FinDist Ω) (pred : Ω → Fin T → Bool)
    (σ : Fin T → Bool) (k : Fin T) :
    ∑ x : Fin m → Bool, min ((sampleDist P m).prob x) ((sampleDist Q m).prob x)
      ≤ coordErr P Q m A pred σ k + coordErr P Q m A pred (flipAt k σ) k := by
  classical
  set u : Ω → ℝ := fun o => if pred o k = true then (1 : ℝ) else 0 with hu
  set v : Ω → ℝ := fun o => if pred o k = true then (0 : ℝ) else 1 with hv
  have hu0 : ∀ o, 0 ≤ u o := by intro o; by_cases h : pred o k = true <;> simp [hu, h]
  have hv0 : ∀ o, 0 ≤ v o := by intro o; by_cases h : pred o k = true <;> simp [hv, h]
  have huv : ∀ o, u o + v o = 1 := by intro o; by_cases h : pred o k = true <;> simp [hu, hv, h]
  -- the two sign vectors, in the order (+ , -)
  set σp : Fin T → Bool := Function.update σ k true with hσp
  set σm : Fin T → Bool := Function.update σ k false with hσm
  have hqp : ∀ j, j ≠ k → (fun j => sampleDist (if σp j then P else Q) m) j
      = (fun j => sampleDist (if σm j then P else Q) m) j := by
    intro j hj
    simp [hσp, hσm, Function.update_of_ne hj]
  have hoverlap := overlap_pi_of_eq_off (fun j => sampleDist (if σp j then P else Q) m)
    (fun j => sampleDist (if σm j then P else Q) m) k hqp
  have hk1 : (fun j => sampleDist (if σp j then P else Q) m) k = sampleDist P m := by
    simp [hσp]
  have hk2 : (fun j => sampleDist (if σm j then P else Q) m) k = sampleDist Q m := by
    simp [hσm]
  rw [hk1, hk2] at hoverlap
  have htp := two_point_generic A (assouadDist P Q m σp) (assouadDist P Q m σm) u v hu0 hv0 huv
  have hoverlap' : ∑ S : (∀ _ : Fin T, Fin m → Bool),
      min ((assouadDist P Q m σp).prob S) ((assouadDist P Q m σm).prob S)
      = ∑ x : Fin m → Bool, min ((sampleDist P m).prob x) ((sampleDist Q m).prob x) := by
    simpa [assouadDist] using hoverlap
  rw [hoverlap'] at htp
  -- identify the two error terms with `coordErr`
  have herr_p : (assouadDist P Q m σp).expect (fun S => (A S).expect v)
      = coordErr P Q m A pred σp k := by
    simp only [coordErr, assouadDist, hv, hσp]
    congr 1
    funext S
    congr 1
    funext o
    by_cases h : pred o k = true <;> simp [h, Function.update_self]
  have herr_m : (assouadDist P Q m σm).expect (fun S => (A S).expect u)
      = coordErr P Q m A pred σm k := by
    simp only [coordErr, assouadDist, hu, hσm]
    congr 1
    funext S
    congr 1
    funext o
    by_cases h : pred o k = true <;> simp [h, Function.update_self]
  rw [herr_p, herr_m] at htp
  -- `{σp, σm} = {σ, flipAt k σ}`
  rcases Bool.eq_false_or_eq_true (σ k) with hσk | hσk
  · -- `σ k = true`: then `σp = σ` and `σm` is the flip
    have h1 : σp = σ := by
      funext j
      by_cases h : j = k
      · subst h; simp [hσp, hσk]
      · simp [hσp, Function.update_of_ne h]
    have h2 : σm = flipAt k σ := by
      funext j
      by_cases h : j = k
      · subst h; simp [hσm, flipAt, hσk]
      · simp [hσm, flipAt, Function.update_of_ne h]
    rw [h1, h2] at htp
    linarith [htp]
  · -- `σ k = false`: then `σm = σ` and `σp` is the flip
    have h1 : σm = σ := by
      funext j
      by_cases h : j = k
      · subst h; simp [hσm, hσk]
      · simp [hσm, Function.update_of_ne h]
    have h2 : σp = flipAt k σ := by
      funext j
      by_cases h : j = k
      · subst h; simp [hσp, flipAt, hσk]
      · simp [hσp, flipAt, Function.update_of_ne h]
    rw [h1, h2] at htp
    linarith [htp]

/-- **Assouad's lemma.**  Averaged over the `2^T` sign vectors, the expected excess risk of any
learner is at least `a` times the overlap of the `m`-sample Bernoulli pair. -/
theorem assouad_average_lower (P Q : FinDist Bool) (m : ℕ) {a c : ℝ} (ha : 0 < a) (hT : 0 < T)
    (A : (∀ _ : Fin T, Fin m → Bool) → FinDist Ω) (pred : Ω → Fin T → Bool)
    (hoverlap : c ≤ ∑ x : Fin m → Bool,
      min ((sampleDist P m).prob x) ((sampleDist Q m).prob x)) :
    a * c ≤ (2 ^ T : ℝ)⁻¹ * ∑ σ : Fin T → Bool, assouadRisk P Q m a A pred σ := by
  classical
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hcard : ((Finset.univ : Finset (Fin T → Bool)).card : ℝ) = 2 ^ T := by
    simp
  -- for each decision, the sum over all sign vectors of the error is at least `2^T * c / 2`
  have hcoord : ∀ k : Fin T,
      (2 ^ T : ℝ) * c / 2 ≤ ∑ σ : Fin T → Bool, coordErr P Q m A pred σ k := by
    intro k
    have hpair : ∀ σ : Fin T → Bool,
        c ≤ coordErr P Q m A pred σ k + coordErr P Q m A pred (flipAt k σ) k := fun σ =>
      le_trans hoverlap (coordErr_pair_ge P Q m A pred σ k)
    have hflipsum : ∑ σ : Fin T → Bool, coordErr P Q m A pred (flipAt k σ) k
        = ∑ σ : Fin T → Bool, coordErr P Q m A pred σ k :=
      Fintype.sum_equiv (Function.Involutive.toPerm (flipAt k) (flipAt_involutive k)) _ _
        fun σ => rfl
    have hsum2 : ∑ σ : Fin T → Bool, (coordErr P Q m A pred σ k
        + coordErr P Q m A pred (flipAt k σ) k)
        = 2 * ∑ σ : Fin T → Bool, coordErr P Q m A pred σ k := by
      rw [Finset.sum_add_distrib, hflipsum]; ring
    have hlow : ∑ _σ : Fin T → Bool, c ≤ ∑ σ : Fin T → Bool, (coordErr P Q m A pred σ k
        + coordErr P Q m A pred (flipAt k σ) k) := Finset.sum_le_sum fun σ _ => hpair σ
    rw [Finset.sum_const, nsmul_eq_mul, hcard, hsum2] at hlow
    linarith
  have hrisk : ∑ σ : Fin T → Bool, assouadRisk P Q m a A pred σ
      = (2 * a / T) * ∑ k : Fin T, ∑ σ : Fin T → Bool, coordErr P Q m A pred σ k := by
    rw [Finset.sum_comm]
    simp only [assouadRisk_eq_sum]
    rw [← Finset.mul_sum]
  have htotal : (T : ℝ) * ((2 ^ T : ℝ) * c / 2)
      ≤ ∑ k : Fin T, ∑ σ : Fin T → Bool, coordErr P Q m A pred σ k := by
    calc (T : ℝ) * ((2 ^ T : ℝ) * c / 2) = ∑ _k : Fin T, (2 ^ T : ℝ) * c / 2 := by
          rw [Finset.sum_const]; simp [mul_comm]
      _ ≤ ∑ k : Fin T, ∑ σ : Fin T → Bool, coordErr P Q m A pred σ k :=
          Finset.sum_le_sum fun k _ => hcoord k
  rw [hrisk]
  have h2T : (0 : ℝ) < 2 ^ T := by positivity
  have hfac : 0 < 2 * a / (T : ℝ) := by positivity
  have hstep : (2 * a / T) * ((T : ℝ) * ((2 ^ T : ℝ) * c / 2))
      ≤ (2 * a / T) * ∑ k : Fin T, ∑ σ : Fin T → Bool, coordErr P Q m A pred σ k :=
    mul_le_mul_of_nonneg_left htotal hfac.le
  have hval : (2 * a / T) * ((T : ℝ) * ((2 ^ T : ℝ) * c / 2)) = (2 ^ T : ℝ) * (a * c) := by
    field_simp
  rw [hval] at hstep
  have := mul_le_mul_of_nonneg_left hstep (le_of_lt (inv_pos.mpr h2T))
  rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt h2T), one_mul] at this
  exact this

/-- **The `√(T/n)` statistical lower bound.**  With `n = T m` records split evenly among `T`
independent decisions, every learner — private or not, quantum or not — suffers expected excess
risk at least `1/(20 √m) = (1/20) √(T/n)` for some sign vector.  Together with the
`Õ(√(T/n))` upper bound of `RequestProject.QML.UniformConvergence` this pins down both the `n`-
and the `T`-dependence of the rate. -/
theorem assouad_lower_bound_sqrt_T_div_n {m : ℕ} (hm : 0 < m) (hT : 0 < T)
    (A : (∀ _ : Fin T, Fin m → Bool) → FinDist Ω) (pred : Ω → Fin T → Bool)
    (P Q : FinDist Bool) {a : ℝ} (ha : 0 < a) (han : a = 1 / (16 * Real.sqrt m))
    (hP : P.prob true = 1 / 2 + a) (hQ : Q.prob true = 1 / 2 - a) :
    ∃ σ : Fin T → Bool, 1 / (20 * Real.sqrt m) ≤ assouadRisk P Q m a A pred σ := by
  classical
  have hsqrt : 0 < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hov := overlap_ge hm P Q ha han hP hQ
  have havg := assouad_average_lower P Q m ha hT A pred hov
  have hbound : 1 / (20 * Real.sqrt m) ≤ a * (86 / 100) := by
    rw [han, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hsqrt]
  by_contra hcon
  push_neg at hcon
  have hstrict : ∑ σ : Fin T → Bool, assouadRisk P Q m a A pred σ
      < ∑ _σ : Fin T → Bool, 1 / (20 * Real.sqrt m) := by
    refine Finset.sum_lt_sum_of_nonempty ?_ fun σ _ => hcon σ
    exact Finset.univ_nonempty
  rw [Finset.sum_const, nsmul_eq_mul] at hstrict
  have hcard : ((Finset.univ : Finset (Fin T → Bool)).card : ℝ) = 2 ^ T := by simp
  rw [hcard] at hstrict
  have h2T : (0 : ℝ) < 2 ^ T := by positivity
  have : (2 ^ T : ℝ)⁻¹ * ∑ σ : Fin T → Bool, assouadRisk P Q m a A pred σ
      < 1 / (20 * Real.sqrt m) := by
    have := mul_lt_mul_of_pos_left hstrict (inv_pos.mpr h2T)
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt h2T), one_mul] at this
  linarith [havg, hbound]

end DP

end QML
