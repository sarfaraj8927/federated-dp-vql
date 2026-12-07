import RequestProject.QML.VQCLowerBound
import RequestProject.QML.ApproxDP

/-!
# The i.i.d. private minimax lower bound for the variational quantum model class

`RequestProject.QML.VQCLowerBound` proves an `Ω(T/(ε n))` private lower bound for a **fixed** hard
data set (and, in `vqc_private_population_lower`, for the population risk under the empirical
distribution of that data set).  In both statements the mechanism is handed one deterministic data
set, so the bound is a *fixed-design* statement.  This file removes that caveat and proves the
genuine **minimax** statement: the learner receives `n` records drawn **i.i.d.** from a hard
distribution, and no `ε`-differentially private learner can do better than `Ω(T/(ε n))` in
expected excess population risk.

The obstacle is that the worst-case Hamming distance between two i.i.d. samples is `n`, so the
worst-case group-privacy factor `e^{n ε}` is vacuous.  The fix is *group privacy under a coupling*:

* `DP.IsDP.expect_diff_le_of_diffCount` — for an `ε`-DP mechanism, a `[0,M]`-valued test function
  and two data sets at Hamming distance `≤ k`, the expectations differ by at most `M k ε`
  (through the sharp intermediate bound `M (1 - e^{-k ε})`, the total-variation form of group
  privacy, which stays meaningful when `k ε` is small even though `e^{k ε}` is large);
* `DP.IsDP.expect_diff_le_coupling` — averaging this over any coupling `C` of the two sample
  distributions gives `M ε · E_C[Hamming distance]`, which for our construction is `M ε n γ / T`
  rather than `M ε n`.

The hard family is the Assouad family of `VQCLowerBound`, now in distributional form:
`hardDist T γ w` draws a uniform gate index `k` and a label that agrees with the hidden bit `w k`
with probability `(1+γ)/2`.  The coupling is realised by a common randomness source
`noiseDist T γ` on triples `(gate, fallback label, tilt flag)` together with the decoding maps
`encode w`; two patterns differing in one hidden bit decode differently only on a set of
probability `γ/T` (`expect_noiseDist_disagree`), so the expected Hamming distance between the two
coupled samples is `n γ / T` (`expect_diffCount_coupled`).

The result (`vqc_private_iid_minimax`, and `vqc_private_iid_minimax_explicit` with the optimal
`γ = T/(2 ε n)`):

> for every `ε`-DP mechanism `A` and every decoding `dec` of its output into circuit parameters
> there is a hidden pattern `w` with
> `E_{S ~ hardDist_w^n} E_{o ~ A(S)} [ risk_w (dec o) ] - min risk ≥ T / (8 ε n)`.

Since `RequestProject.QML.PrivateERM` and `RequestProject.QML.EfficientMechanism` give matching
`Õ(T/(ε n))` upper bounds for the same model class, the `T/(ε n)` price of privacy for this
variational circuit is now pinned down from both sides in the i.i.d. minimax setting.
-/

namespace QML

open Finset DP FinDist

/-! ## Part A.  Group privacy under a coupling

This part is generic: it holds for any finite alphabet and any mechanism.
-/

namespace FinDist

variable {α : Type*} [Fintype α]

lemma expect_sub (q : FinDist α) (f g : α → ℝ) :
    q.expect (fun a => f a - g a) = q.expect f - q.expect g := by
  simp only [FinDist.expect, mul_sub, Finset.sum_sub_distrib]

end FinDist

namespace DP

variable {Z Ω : Type*} [Fintype Ω] [Fintype Z] [DecidableEq Z]

/-- **An i.i.d. sample from a pushforward is a coordinatewise pushforward of an i.i.d. sample.**
Sampling `n` points from `ρ.map φ` is the same as sampling `n` points from `ρ` and applying `φ`
to each of them.  This is what turns a coupling of *single* draws into a coupling of *samples*. -/
lemma expect_sampleDist_map {R : Type*} [Fintype R] (ρ : FinDist R) (φ : R → Z) (n : ℕ)
    (F : (Fin n → Z) → ℝ) :
    (sampleDist (ρ.map φ) n).expect F
      = (sampleDist ρ n).expect (fun u => F (fun i => φ (u i))) := by
  classical
  rw [FinDist.expect, FinDist.expect]
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin n → Z)))
        (g := fun u : Fin n → R => fun i => φ (u i)) (fun u _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hfil : (Finset.univ.filter (fun u : Fin n → R => (fun i => φ (u i)) = S))
      = Fintype.piFinset (fun i => Finset.univ.filter (fun r => φ r = S i)) := by
    ext u
    simp [Fintype.mem_piFinset, funext_iff]
  have hstep : ∀ u ∈ Fintype.piFinset (fun i => Finset.univ.filter (fun r => φ r = S i)),
      (sampleDist ρ n).prob u * F (fun i => φ (u i)) = (∏ i, ρ.prob (u i)) * F S := by
    intro u hu
    have hS : (fun i => φ (u i)) = S := by
      funext i
      simpa using (Fintype.mem_piFinset.1 hu) i
    rw [hS]
    rfl
  rw [hfil, Finset.sum_congr rfl hstep, ← Finset.sum_mul, ← Finset.prod_univ_sum]
  rfl

/-- **A single coordinate of an i.i.d. sample is distributed as one draw.** -/
lemma expect_sampleDist_apply {R : Type*} [Fintype R] [DecidableEq R] (ρ : FinDist R) {n : ℕ}
    (i : Fin n) (h : R → ℝ) :
    (sampleDist ρ n).expect (fun u => h (u i)) = ρ.expect h := by
  classical
  rw [FinDist.expect]
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset R))
        (g := fun u : Fin n → R => u i) (fun u _ => Finset.mem_univ _)]
  rw [FinDist.expect]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hfil : (Finset.univ.filter (fun u : Fin n → R => u i = z))
      = Fintype.piFinset (fun j => if j = i then {z} else Finset.univ) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hu j
      by_cases hj : j = i
      · subst hj; simp [hu]
      · simp [hj]
    · intro hu
      simpa using hu i
  have hstep : ∀ u ∈ Fintype.piFinset (fun j => if j = i then ({z} : Finset R) else Finset.univ),
      (sampleDist ρ n).prob u * h (u i) = (∏ j, ρ.prob (u j)) * h z := by
    intro u hu
    have hz : u i = z := by simpa using (Fintype.mem_piFinset.1 hu) i
    rw [hz]
    rfl
  rw [hfil, Finset.sum_congr rfl hstep, ← Finset.sum_mul, ← Finset.prod_univ_sum]
  have hfac : ∀ j : Fin n, (∑ y ∈ (if j = i then ({z} : Finset R) else Finset.univ), ρ.prob y)
      = if j = i then ρ.prob z else 1 := by
    intro j
    by_cases hj : j = i <;> simp [hj, ρ.prob_sum]
  rw [Finset.prod_congr rfl (fun j _ => hfac j), Finset.prod_ite_eq']
  simp

omit [Fintype Z] in
/-- **Group privacy for bounded test functions.**  For an `ε`-differentially private mechanism and
a test function with values in `[0, M]`, two data sets at Hamming distance at most `k` give
expectations differing by at most `M k ε`.

The proof passes through the sharp bound `M (1 - e^{-k ε})`, which is the total-variation form of
group privacy; `1 - e^{-x} ≤ x` then gives the stated linear version. -/
lemma IsDP.expect_diff_le_of_diffCount {n : ℕ} {A : (Fin n → Z) → FinDist Ω} {ε : ℝ}
    (hA : IsDP A ε) (hε : 0 ≤ ε) {k : ℕ} {S S' : Fin n → Z} (hd : diffCount S S' ≤ k)
    {f : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf0 : ∀ o, 0 ≤ f o) (hfM : ∀ o, f o ≤ M) :
    (A S).expect f - (A S').expect f ≤ M * (k * ε) := by
  have hgrp : ∀ o, (A S).prob o ≤ Real.exp ((k : ℝ) * ε) * (A S').prob o :=
    hA.group hε k S S' hd
  have hfac : (0 : ℝ) ≤ 1 - Real.exp (-((k : ℝ) * ε)) := by
    have : Real.exp (-((k : ℝ) * ε)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    linarith
  have hpt : ∀ o, (A S).prob o * f o - (A S').prob o * f o
      ≤ (1 - Real.exp (-((k : ℝ) * ε))) * M * (A S).prob o := by
    intro o
    have hq : Real.exp (-((k : ℝ) * ε)) * (A S).prob o ≤ (A S').prob o := by
      have hpos : (0 : ℝ) < Real.exp ((k : ℝ) * ε) := Real.exp_pos _
      rw [Real.exp_neg, inv_mul_le_iff₀ hpos]
      linarith [hgrp o]
    rcases le_or_gt ((A S').prob o) ((A S).prob o) with hle | hlt
    · have h1 : (A S).prob o - (A S').prob o ≤ (1 - Real.exp (-((k : ℝ) * ε))) * (A S).prob o := by
        nlinarith [hq]
      have h2 : ((A S).prob o - (A S').prob o) * f o ≤ ((A S).prob o - (A S').prob o) * M :=
        mul_le_mul_of_nonneg_left (hfM o) (by linarith)
      nlinarith [h1, h2, (A S).prob_nonneg o]
    · have h0 : ((A S).prob o - (A S').prob o) * f o ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (hf0 o)
      have h1 : 0 ≤ (1 - Real.exp (-((k : ℝ) * ε))) * M * (A S).prob o :=
        mul_nonneg (mul_nonneg hfac hM) ((A S).prob_nonneg o)
      nlinarith [h0, h1]
  have hsum : (A S).expect f - (A S').expect f ≤ (1 - Real.exp (-((k : ℝ) * ε))) * M := by
    rw [FinDist.expect, FinDist.expect, ← Finset.sum_sub_distrib]
    calc ∑ o, ((A S).prob o * f o - (A S').prob o * f o)
        ≤ ∑ o, (1 - Real.exp (-((k : ℝ) * ε))) * M * (A S).prob o :=
          Finset.sum_le_sum fun o _ => hpt o
      _ = (1 - Real.exp (-((k : ℝ) * ε))) * M := by
          rw [← Finset.mul_sum, (A S).prob_sum, mul_one]
  have hexp : 1 - Real.exp (-((k : ℝ) * ε)) ≤ (k : ℝ) * ε := by
    have := Real.add_one_le_exp (-((k : ℝ) * ε))
    linarith
  nlinarith [hsum, hexp]

omit [Fintype Z] in
/-- **Group privacy under a coupling.**  If `C` is any distribution on a common randomness space
and `X`, `Y` read two data sets off it, then for an `ε`-DP mechanism and a `[0,M]`-valued test
function the two averaged expectations differ by at most `M ε` times the *expected* Hamming
distance between `X` and `Y`.

This is the tool that makes an i.i.d. minimax argument possible: two product distributions can be
coupled so that they differ in few coordinates on average, even though their supports contain
pairs of samples at Hamming distance `n`, for which the worst-case group privacy factor
`e^{n ε}` is useless. -/
lemma IsDP.expect_diff_le_coupling {Γ : Type*} [Fintype Γ] {n : ℕ}
    {A : (Fin n → Z) → FinDist Ω} {ε : ℝ} (hA : IsDP A ε) (hε : 0 ≤ ε) (C : FinDist Γ)
    (X Y : Γ → (Fin n → Z)) {f : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf0 : ∀ o, 0 ≤ f o)
    (hfM : ∀ o, f o ≤ M) :
    C.expect (fun g => (A (X g)).expect f) - C.expect (fun g => (A (Y g)).expect f)
      ≤ M * ε * C.expect (fun g => (diffCount (X g) (Y g) : ℝ)) := by
  rw [← FinDist.expect_sub]
  calc C.expect (fun g => (A (X g)).expect f - (A (Y g)).expect f)
      ≤ C.expect (fun g => M * ε * (diffCount (X g) (Y g) : ℝ)) := by
        refine C.expect_mono fun g => ?_
        calc (A (X g)).expect f - (A (Y g)).expect f
            ≤ M * ((diffCount (X g) (Y g) : ℝ) * ε) :=
              hA.expect_diff_le_of_diffCount hε (k := diffCount (X g) (Y g)) (le_refl _) hM hf0 hfM
          _ = M * ε * (diffCount (X g) (Y g) : ℝ) := by ring
    _ = M * ε * C.expect (fun g => (diffCount (X g) (Y g) : ℝ)) := C.expect_const_mul _ _

end DP

/-! ## Part B.  The hard distributional family and its coupling -/

section HardFamily

variable {T : ℕ} [NeZero T]

/-- The common randomness source of the coupling: a uniform gate index, a fallback label, and a
tilt flag that fires with probability `γ`. -/
noncomputable def noiseDist (T : ℕ) [NeZero T] (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    FinDist (Fin T × Bool × Bool) where
  prob r := (bif r.2.2 then γ else 1 - γ) / (2 * T)
  prob_nonneg r := by
    have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
    cases hr : r.2.2
    · simp only [Bool.cond_false]; exact div_nonneg (by linarith) (by positivity)
    · simp only [Bool.cond_true]; exact div_nonneg hγ0 (by positivity)
  prob_sum := by
    have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
    have hTne : (T : ℝ) ≠ 0 := ne_of_gt hT
    rw [Fintype.sum_prod_type]
    have hinner : ∀ _k : Fin T,
        (∑ cb : Bool × Bool, (bif cb.2 then γ else 1 - γ) / (2 * (T : ℝ))) = 1 / T := by
      intro _k
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
      field_simp
      ring
    rw [Finset.sum_congr rfl fun k _ => hinner k]
    simp [Finset.sum_const, Finset.card_univ]

/-- Decoding the common randomness into a data record for the hidden pattern `w`: if the tilt flag
fires, the label is the hidden bit of the drawn gate; otherwise it is the fallback label. -/
def encode {T : ℕ} (w : Fin T → Bool) (r : Fin T × Bool × Bool) : Fin T × Bool :=
  (r.1, bif r.2.2 then w r.1 else r.2.1)

/-- **The hard distribution.**  A uniform gate index together with a label that agrees with the
hidden bit of that gate with probability `(1+γ)/2`. -/
noncomputable def hardDist (T : ℕ) [NeZero T] (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (w : Fin T → Bool) : FinDist (Fin T × Bool) :=
  (noiseDist T γ hγ0 hγ1).map (encode w)

/-- **The population risk on the hard distribution**: the optimum `(1-γ)/2` plus the sum of the
per-coordinate Assouad costs of `RequestProject.QML.VQCLowerBound`. -/
lemma expect_hardDist_qubitLoss {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (w : Fin T → Bool)
    (θ : Fin T → ℝ) :
    (hardDist T γ hγ0 hγ1 w).expect (qubitLoss T θ)
      = (1 - γ) / 2 + ∑ k, coordCost T γ θ (w k) k := by
  classical
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  have hTne : (T : ℝ) ≠ 0 := ne_of_gt hT
  rw [hardDist, FinDist.expect_map, FinDist.expect, Fintype.sum_prod_type]
  have hinner : ∀ k : Fin T,
      (∑ cb : Bool × Bool, (noiseDist T γ hγ0 hγ1).prob (k, cb)
          * (qubitLoss T θ ∘ encode w) (k, cb))
        = (1 - γ) / (2 * T) + coordCost T γ θ (w k) k := by
    intro k
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, noiseDist, encode, coordCost, Function.comp_apply,
      Bool.cond_true, Bool.cond_false]
    rw [qubitLoss_eq θ k true, qubitLoss_eq θ k false, qubitLoss_eq θ k (w k)]
    simp only [lsign_true, lsign_false]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun k _ => hinner k, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  field_simp

/-- The optimum `(1-γ)/2` is attained inside the parameter cube, by the same parameter `optParam w`
that is optimal for the fixed-design construction. -/
lemma expect_hardDist_optParam {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (w : Fin T → Bool) :
    (hardDist T γ hγ0 hγ1 w).expect (qubitLoss T (optParam w)) = (1 - γ) / 2 := by
  rw [expect_hardDist_qubitLoss hγ0 hγ1 w (optParam w)]
  have hzero : ∀ k : Fin T, coordCost T γ (optParam w) (w k) k = 0 := by
    intro k
    have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
    unfold coordCost optParam
    cases hw : w k
    · simp [lsign]
    · have hcos : Real.cos (2 * (Real.pi / 2)) = -1 := by
        rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
      simp [lsign, hcos]
  simp [hzero]

/-- No parameter beats `(1-γ)/2` in population risk. -/
lemma expect_hardDist_ge {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (w : Fin T → Bool)
    (θ : Fin T → ℝ) :
    (1 - γ) / 2 ≤ (hardDist T γ hγ0 hγ1 w).expect (qubitLoss T θ) := by
  rw [expect_hardDist_qubitLoss hγ0 hγ1 w θ]
  have : 0 ≤ ∑ k, coordCost T γ θ (w k) k :=
    Finset.sum_nonneg fun k _ => coordCost_nonneg hγ0 θ (w k) k
  linarith

omit [NeZero T] in
/-- The two decodings of the same randomness differ exactly when the tilt flag fires on the gate
whose hidden bit was flipped. -/
lemma encode_flip_ne_iff (k : Fin T) (w : Fin T → Bool) (r : Fin T × Bool × Bool) :
    encode w r ≠ encode (flipPat k w) r ↔ (r.1 = k ∧ r.2.2 = true) := by
  constructor
  · intro h
    cases he : r.2.2
    · exact absurd (by simp [encode, he]) h
    · by_cases hk : r.1 = k
      · exact ⟨hk, rfl⟩
      · exact absurd (by simp [encode, he, flipPat_of_ne hk]) h
  · rintro ⟨hk, he⟩
    subst hk
    simp only [encode, he, Bool.cond_true, ne_eq, Prod.mk.injEq, true_and, flipPat_self]
    cases w r.1 <;> simp

/-- **The coupling is good**: the probability that the two decodings disagree is exactly `γ/T`. -/
lemma expect_noiseDist_disagree {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : Fin T)
    (w : Fin T → Bool) :
    (noiseDist T γ hγ0 hγ1).expect
        (fun r => if encode w r = encode (flipPat k w) r then 0 else 1) = γ / T := by
  classical
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  have hTne : (T : ℝ) ≠ 0 := ne_of_gt hT
  rw [FinDist.expect, Fintype.sum_prod_type]
  have hinner : ∀ j : Fin T,
      (∑ cb : Bool × Bool, (noiseDist T γ hγ0 hγ1).prob (j, cb)
          * (if encode w (j, cb) = encode (flipPat k w) (j, cb) then 0 else 1))
        = if j = k then γ / T else 0 := by
    intro j
    rw [Fintype.sum_prod_type]
    by_cases hj : j = k
    · subst hj
      have h1 : ∀ c : Bool, ¬ (encode w (j, c, true) = encode (flipPat j w) (j, c, true)) :=
        fun c => (encode_flip_ne_iff j w (j, c, true)).2 ⟨rfl, rfl⟩
      have h2 : ∀ c : Bool, encode w (j, c, false) = encode (flipPat j w) (j, c, false) :=
        fun c => by simp [encode]
      simp only [Fintype.sum_bool, h2, if_true, if_neg (h1 true), if_neg (h1 false),
        noiseDist, Bool.cond_true, Bool.cond_false]
      field_simp
      ring
    · have h : ∀ cb : Bool × Bool, encode w (j, cb) = encode (flipPat k w) (j, cb) := by
        intro cb
        by_contra hc
        exact hj ((encode_flip_ne_iff k w (j, cb)).1 hc).1
      simp [h, hj]
  rw [Finset.sum_congr rfl fun j _ => hinner j]
  simp

end HardFamily

/-! ## Part C.  The minimax theorem -/

section Minimax

variable {T n : ℕ} [NeZero T] {Ω : Type*} [Fintype Ω]

/-- The expected Hamming distance between the two coupled i.i.d. samples is `n γ / T` — small,
whereas the worst-case Hamming distance is `n`. -/
lemma expect_diffCount_coupled {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : Fin T)
    (w : Fin T → Bool) :
    (sampleDist (noiseDist T γ hγ0 hγ1) n).expect
        (fun u => (diffCount (fun i => encode w (u i)) (fun i => encode (flipPat k w) (u i)) : ℝ))
      = n * γ / T := by
  classical
  have hcount : ∀ u : Fin n → (Fin T × Bool × Bool),
      ((diffCount (fun i => encode w (u i)) (fun i => encode (flipPat k w) (u i)) : ℕ) : ℝ)
        = ∑ i : Fin n, (if encode w (u i) = encode (flipPat k w) (u i) then 0 else 1) := by
    intro u
    rw [diffCount, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : encode w (u i) = encode (flipPat k w) (u i) <;> simp [h]
  rw [show (fun u : Fin n → (Fin T × Bool × Bool) =>
        ((diffCount (fun i => encode w (u i)) (fun i => encode (flipPat k w) (u i)) : ℕ) : ℝ))
      = fun u => ∑ i : Fin n, (if encode w (u i) = encode (flipPat k w) (u i) then 0 else 1) from
    funext hcount]
  rw [FinDist.expect_finset_sum]
  have hone : ∀ i : Fin n,
      (sampleDist (noiseDist T γ hγ0 hγ1) n).expect
        (fun u => if encode w (u i) = encode (flipPat k w) (u i) then 0 else 1) = γ / T := by
    intro i
    rw [DP.expect_sampleDist_apply (ρ := noiseDist T γ hγ0 hγ1) i
      (fun r => if encode w r = encode (flipPat k w) r then 0 else 1)]
    exact expect_noiseDist_disagree hγ0 hγ1 k w
  rw [Finset.sum_congr rfl fun i _ => hone i]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

omit [NeZero T] in
/-- **Assouad's averaging step.**  If for every hidden pattern and every coordinate the two costs
of that coordinate — for the pattern and for its flip — add up to at least `c`, then some pattern
has total cost at least `T c / 2`.  Both the private bound below and the statistical bound of
`RequestProject.QML.StatMinimax` end with this step. -/
lemma exists_pattern_sum_ge (a : (Fin T → Bool) → Fin T → ℝ) (c : ℝ)
    (hpair : ∀ (v : Fin T → Bool) (k : Fin T), c ≤ a v k + a (flipPat k v) k) :
    ∃ w : Fin T → Bool, (T : ℝ) * c / 2 ≤ ∑ k, a w k := by
  classical
  have hcardpat : (Fintype.card (Fin T → Bool) : ℝ) = 2 ^ T := by simp
  have hswap : ∀ k : Fin T, ∑ v : Fin T → Bool, a (flipPat k v) k = ∑ v : Fin T → Bool, a v k :=
    fun k => Fintype.sum_equiv ((flipPat_involutive (T := T) k).toPerm) _ _ (fun _ => rfl)
  have hsumk : ∀ k : Fin T, (2 : ℝ) ^ T * c / 2 ≤ ∑ v : Fin T → Bool, a v k := by
    intro k
    have hsum1 : ∑ _v : Fin T → Bool, c ≤ ∑ v : Fin T → Bool, (a v k + a (flipPat k v) k) :=
      Finset.sum_le_sum fun v _ => hpair v k
    rw [Finset.sum_add_distrib, hswap k] at hsum1
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardpat] at hsum1
    linarith
  have htotal : (2 : ℝ) ^ T * ((T : ℝ) * c / 2) ≤ ∑ v : Fin T → Bool, ∑ k, a v k := by
    rw [Finset.sum_comm]
    have hs := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin T))) => hsumk k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    calc (2 : ℝ) ^ T * ((T : ℝ) * c / 2) = (T : ℝ) * ((2 : ℝ) ^ T * c / 2) := by ring
      _ ≤ _ := hs
  by_contra hcon
  push_neg at hcon
  have hlt : ∑ v : Fin T → Bool, ∑ k, a v k < (2 : ℝ) ^ T * ((T : ℝ) * c / 2) := by
    have hne : (Finset.univ : Finset (Fin T → Bool)).Nonempty := ⟨fun _ => false, by simp⟩
    calc ∑ v : Fin T → Bool, ∑ k, a v k
        < ∑ _v : Fin T → Bool, (T : ℝ) * c / 2 :=
          Finset.sum_lt_sum_of_nonempty hne fun v _ => hcon v
      _ = (2 : ℝ) ^ T * ((T : ℝ) * c / 2) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardpat]
  linarith

lemma coordCost_le {γ : ℝ} (hγ : 0 ≤ γ) (θ : Fin T → ℝ) (b : Bool) (k : Fin T) :
    coordCost T γ θ b k ≤ γ / T := by
  have h := coordCost_add_flip (T := T) γ θ b k
  have h2 := coordCost_nonneg (T := T) hγ θ (!b) k
  linarith

/-- **The i.i.d. private minimax lower bound.**  For every `ε`-differentially private mechanism `A`
receiving `n` records drawn i.i.d. from the hard distribution, and every decoding `dec` of its
output into circuit parameters, some hidden pattern `w` forces an expected excess population risk
of at least `(γ/2)(1 - ε n γ / T)`.

The expectation is over the i.i.d. sample **and** the mechanism's randomness, and the benchmark
`(1-γ)/2` is the best population risk of any parameter (`expect_hardDist_ge`), attained inside the
parameter cube by `optParam w` (`expect_hardDist_optParam`). -/
theorem vqc_private_iid_minimax {γ ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 ≤ ε)
    (A : (Fin n → (Fin T × Bool)) → FinDist Ω) (hA : DP.IsDP A ε) (dec : Ω → Fin T → ℝ) :
    ∃ w : Fin T → Bool,
      (γ / 2) * (1 - ε * n * γ / T)
        ≤ (sampleDist (hardDist T γ hγ0 hγ1 w) n).expect
            (fun S => (A S).expect
              (fun o => (hardDist T γ hγ0 hγ1 w).expect (qubitLoss T (dec o))))
          - (1 - γ) / 2 := by
  classical
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  have hTne : (T : ℝ) ≠ 0 := ne_of_gt hT
  set C : FinDist (Fin n → (Fin T × Bool × Bool)) := sampleDist (noiseDist T γ hγ0 hγ1) n with hC
  -- the per-coordinate Assouad cost of the released model, averaged over sample and mechanism
  set a : (Fin T → Bool) → Fin T → ℝ := fun v k =>
    (sampleDist (hardDist T γ hγ0 hγ1 v) n).expect
      (fun S => (A S).expect (fun o => coordCost T γ (dec o) (v k) k)) with ha
  -- moving to the coupled representation of the sample
  have hconv : ∀ (v : Fin T → Bool) (g : Ω → ℝ),
      (sampleDist (hardDist T γ hγ0 hγ1 v) n).expect (fun S => (A S).expect g)
        = C.expect (fun u => (A (fun i => encode v (u i))).expect g) := by
    intro v g
    rw [hC, hardDist]
    exact DP.expect_sampleDist_map (noiseDist T γ hγ0 hγ1) (encode v) n
      (fun S => (A S).expect g)
  -- the excess risk decomposes into the per-coordinate costs
  have hexcess : ∀ v : Fin T → Bool,
      (sampleDist (hardDist T γ hγ0 hγ1 v) n).expect
          (fun S => (A S).expect
            (fun o => (hardDist T γ hγ0 hγ1 v).expect (qubitLoss T (dec o))))
        - (1 - γ) / 2 = ∑ k, a v k := by
    intro v
    have hrisk : ∀ o : Ω, (hardDist T γ hγ0 hγ1 v).expect (qubitLoss T (dec o))
        = (1 - γ) / 2 + ∑ k, coordCost T γ (dec o) (v k) k :=
      fun o => expect_hardDist_qubitLoss hγ0 hγ1 v (dec o)
    have hinner : ∀ S : Fin n → (Fin T × Bool),
        (A S).expect (fun o => (hardDist T γ hγ0 hγ1 v).expect (qubitLoss T (dec o)))
          = (1 - γ) / 2 + ∑ k, (A S).expect (fun o => coordCost T γ (dec o) (v k) k) := by
      intro S
      simp only [hrisk]
      rw [FinDist.expect_add _ (fun _ => (1 - γ) / 2), FinDist.expect_const,
        FinDist.expect_finset_sum]
    rw [show (fun S : Fin n → (Fin T × Bool) =>
          (A S).expect (fun o => (hardDist T γ hγ0 hγ1 v).expect (qubitLoss T (dec o))))
        = fun S => (1 - γ) / 2 + ∑ k, (A S).expect (fun o => coordCost T γ (dec o) (v k) k) from
      funext hinner]
    rw [FinDist.expect_add _ (fun _ => (1 - γ) / 2), FinDist.expect_const,
      FinDist.expect_finset_sum]
    ring
  -- Assouad's two-point step, using group privacy under the coupling
  have hpair : ∀ (v : Fin T → Bool) (k : Fin T),
      (γ / T) * (1 - ε * n * γ / T) ≤ a v k + a (flipPat k v) k := by
    intro v k
    set g : Ω → ℝ := fun o => coordCost T γ (dec o) (!(v k)) k with hg
    have hg0 : ∀ o, 0 ≤ g o := fun o => coordCost_nonneg hγ0 (dec o) (!(v k)) k
    have hgM : ∀ o, g o ≤ γ / T := fun o => coordCost_le hγ0 (dec o) (!(v k)) k
    have hMnn : (0 : ℝ) ≤ γ / T := by positivity
    -- the two costs of a coordinate add up to `γ/T`
    have hsplit : a v k
        + (sampleDist (hardDist T γ hγ0 hγ1 v) n).expect (fun S => (A S).expect g) = γ / T := by
      have h1 : ∀ S : Fin n → (Fin T × Bool),
          (A S).expect (fun o => coordCost T γ (dec o) (v k) k) + (A S).expect g = γ / T := by
        intro S
        rw [← FinDist.expect_add]
        have hpt : ∀ o : Ω, coordCost T γ (dec o) (v k) k + g o = γ / T :=
          fun o => coordCost_add_flip γ (dec o) (v k) k
        rw [show (fun o : Ω => coordCost T γ (dec o) (v k) k + g o) = fun _ : Ω => γ / T from
          funext hpt, FinDist.expect_const]
      rw [ha]
      simp only
      rw [← FinDist.expect_add]
      rw [show (fun S : Fin n → (Fin T × Bool) =>
            (A S).expect (fun o => coordCost T γ (dec o) (v k) k) + (A S).expect g)
          = fun _ => γ / T from funext h1, FinDist.expect_const]
    -- the price of moving from `v` to the flipped pattern, under the coupling
    have hcouple :
        (sampleDist (hardDist T γ hγ0 hγ1 v) n).expect (fun S => (A S).expect g)
          - (sampleDist (hardDist T γ hγ0 hγ1 (flipPat k v)) n).expect
              (fun S => (A S).expect g)
          ≤ (γ / T) * ε * (n * γ / T) := by
      rw [hconv v g, hconv (flipPat k v) g]
      have hcoup := hA.expect_diff_le_coupling hε C (fun u i => encode v (u i))
        (fun u i => encode (flipPat k v) (u i)) hMnn hg0 hgM
      have hdc : C.expect (fun u => (diffCount (fun i => encode v (u i))
          (fun i => encode (flipPat k v) (u i)) : ℝ)) = n * γ / T :=
        expect_diffCount_coupled hγ0 hγ1 k v
      rw [hdc] at hcoup
      exact hcoup
    have hflip : a (flipPat k v) k
        = (sampleDist (hardDist T γ hγ0 hγ1 (flipPat k v)) n).expect
            (fun S => (A S).expect g) := by
      rw [ha, hg]
      simp
    rw [hflip]
    have harith : (γ / T) * ε * (n * γ / T) = (γ / T) * (ε * n * γ / T) := by ring
    rw [harith] at hcouple
    have hmul : (γ / T) * (1 - ε * n * γ / T) = γ / T - (γ / T) * (ε * n * γ / T) := by ring
    rw [hmul]
    linarith
  -- averaging over the hidden patterns
  obtain ⟨w, hw⟩ := exists_pattern_sum_ge a ((γ / T) * (1 - ε * n * γ / T)) hpair
  refine ⟨w, ?_⟩
  rw [hexcess w]
  calc (γ / 2) * (1 - ε * n * γ / T)
      = (T : ℝ) * ((γ / T) * (1 - ε * n * γ / T)) / 2 := by field_simp
    _ ≤ ∑ k, a w k := hw

/-- **The `Ω(T/(ε n))` i.i.d. private minimax lower bound.**  Choosing the margin
`γ = T/(2 ε n)` (legitimate as soon as `T ≤ 2 ε n`, i.e. once the sample is large enough for the
bound to be non-trivial), every `ε`-differentially private learner suffers, on some hidden
pattern, an expected excess population risk of at least

`T / (8 ε n)`,

where the sample is `n` i.i.d. draws from the hard distribution.  Together with the `Õ(T/(ε n))`
upper bound of `RequestProject.QML.PrivateERM.federated_private_excess_risk`, this pins the price
of privacy for this variational model class down to a constant factor. -/
theorem vqc_private_iid_minimax_explicit {ε : ℝ} (hε : 0 < ε) (hn : 0 < n)
    (hTn : (T : ℝ) ≤ 2 * ε * n)
    (A : (Fin n → (Fin T × Bool)) → FinDist Ω) (hA : DP.IsDP A ε) (dec : Ω → Fin T → ℝ) :
    ∃ (w : Fin T → Bool) (hγ0 : (0 : ℝ) ≤ T / (2 * ε * n)) (hγ1 : (T : ℝ) / (2 * ε * n) ≤ 1),
      (T : ℝ) / (8 * ε * n)
        ≤ (sampleDist (hardDist T (T / (2 * ε * n)) hγ0 hγ1 w) n).expect
            (fun S => (A S).expect
              (fun o => (hardDist T (T / (2 * ε * n)) hγ0 hγ1 w).expect (qubitLoss T (dec o))))
          - (1 - (T : ℝ) / (2 * ε * n)) / 2 := by
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : (0 : ℝ) < 2 * ε * n := by positivity
  have hγ0 : (0 : ℝ) ≤ T / (2 * ε * n) := by positivity
  have hγ1 : (T : ℝ) / (2 * ε * n) ≤ 1 := by
    rw [div_le_one hden]; exact hTn
  obtain ⟨w, hw⟩ := vqc_private_iid_minimax (T := T) (n := n) hγ0 hγ1 hε.le A hA dec
  refine ⟨w, hγ0, hγ1, le_trans ?_ hw⟩
  -- with `γ = T/(2εn)` the factor `1 - ε n γ / T` equals `1/2`
  have hfac : ε * n * ((T : ℝ) / (2 * ε * n)) / T = 1 / 2 := by
    field_simp
  rw [hfac, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have heq : (T : ℝ) / (2 * ε * n) / 2 * (1 / 2) = (T : ℝ) / (8 * ε * n) := by
    field_simp
    ring
  rw [heq]

end Minimax

end QML
