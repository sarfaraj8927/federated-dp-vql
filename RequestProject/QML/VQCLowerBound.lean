import RequestProject.QML.QubitModel
import RequestProject.QML.LowerBounds
import RequestProject.QML.DimensionLower

/-!
# A private lower bound *inside* the variational quantum model class

The upper bounds of this development are stated for the class `vqcLoss` of variational quantum
models, while the abstract packing and Assouad lower bounds are stated for mean-estimation
problems.  This file closes that gap: the hard instances are realised **inside the explicit
variational model of `RequestProject.QML.QubitModel`**, so that both bounds speak about one and
the same hypothesis class.

**The construction.**  The data alphabet is `Fin T × Bool`: a record names one of the `T`
trainable gates and carries a label bit, and it is fed to the circuit by basis encoding.  The
data set `packSample T p t w` consists of `T` blocks of `p` records, one block per gate; inside
block `k` the labels are balanced except for a margin of `2t/p` whose *direction* is the hidden
bit `w k`.  Training the model amounts to learning the `T` hidden bits.

**The bound.**  `vqc_private_excess_lower` shows that for *every* `ε`-differentially private
mechanism `A` and every decoding of its output into circuit parameters, some pattern `w` forces

`E [ empirical risk of the released model ] - (best risk in the cube) ≥ (2t/p) / (1 + exp (2 t ε))`.

With the optimal choice `t ≈ 1/(2ε)` (`vqc_private_excess_lower_explicit`) and `n = T p` records
this is `Ω(T / (ε n))` — matching, up to constants, the `Õ(T/(ε n))` upper bounds of
`RequestProject.QML.PrivateERM` and `RequestProject.QML.EfficientMechanism`, and now for the same
model class.

The argument is Assouad's method combined with group privacy: flipping one hidden bit changes
`2t` records, so the mechanism's output distributions on the two data sets are `exp (2 t ε)`-close,
while no single set of parameters can be right for both.
-/

namespace QML

open Finset DP FinDist

/-! ### Two elementary facts about expectations -/

namespace FinDist

variable {α : Type*} [Fintype α]

lemma expect_const (q : FinDist α) (c : ℝ) : q.expect (fun _ => c) = c := by
  rw [expect, ← Finset.sum_mul, q.prob_sum, one_mul]

lemma expect_add (q : FinDist α) (f g : α → ℝ) :
    q.expect (fun a => f a + g a) = q.expect f + q.expect g := by
  simp only [expect, mul_add]
  exact Finset.sum_add_distrib

end FinDist

/-- Group privacy at the level of expectations of nonnegative functions. -/
lemma DP.IsDP.expect_le_group {Z Ω : Type*} [Fintype Ω] [DecidableEq Z] {n : ℕ}
    {A : (Fin n → Z) → FinDist Ω} {ε : ℝ} (hA : IsDP A ε) (hε : 0 ≤ ε) {k : ℕ}
    {S S' : Fin n → Z} (h : diffCount S S' ≤ k) {f : Ω → ℝ} (hf : ∀ o, 0 ≤ f o) :
    (A S).expect f ≤ Real.exp (k * ε) * (A S').expect f := by
  rw [FinDist.expect, FinDist.expect, Finset.mul_sum]
  refine Finset.sum_le_sum fun o _ => ?_
  calc (A S).prob o * f o ≤ (Real.exp (k * ε) * (A S').prob o) * f o :=
        mul_le_mul_of_nonneg_right (hA.group hε k S S' h o) (hf o)
    _ = Real.exp (k * ε) * ((A S').prob o * f o) := by ring

/-! ### The hard family of data sets -/

section Family

variable {T p t : ℕ}

/-- The label bit of the `j`-th record inside the block of a coordinate whose hidden bit is
`wk`: the block is balanced up to a margin of `2t` labels, tilted in the direction of `wk`. -/
def packBit (p t : ℕ) (wk : Bool) (j : Fin p) : Bool :=
  if wk then decide ((j : ℕ) < p / 2 + t) else decide ((j : ℕ) < p / 2 - t)

/-- The data set indexed by the hidden pattern `w`: `T` blocks of `p` records, block `k`
consisting of records naming gate `k`. -/
def packSample (T p t : ℕ) (w : Fin T → Bool) : Fin (T * p) → (Fin T × Bool) := fun i =>
  ((finProdFinEquiv.symm i).1,
    packBit p t (w (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2)

/-- Flipping the hidden bit of coordinate `k`. -/
def flipPat (k : Fin T) (w : Fin T → Bool) : Fin T → Bool := Function.update w k (!w k)

@[simp] lemma flipPat_self (k : Fin T) (w : Fin T → Bool) : flipPat k w k = !w k := by
  simp [flipPat]

lemma flipPat_of_ne {k j : Fin T} (h : j ≠ k) (w : Fin T → Bool) : flipPat k w j = w j := by
  simp [flipPat, Function.update_of_ne h]

lemma flipPat_involutive (k : Fin T) : Function.Involutive (flipPat (T := T) k) := by
  intro w
  funext j
  by_cases h : j = k
  · subst h; simp
  · simp [flipPat_of_ne h]

/-- The margin `2t/p` of the construction: the excess of one label over the other inside a
block, as a fraction of the block size. -/
noncomputable def margin (p t : ℕ) : ℝ := 2 * t / p

lemma margin_nonneg (p t : ℕ) : 0 ≤ margin p t := by
  unfold margin; positivity

lemma cast_half (hp2 : 2 * (p / 2) = p) : ((p / 2 : ℕ) : ℝ) = (p : ℝ) / 2 := by
  have h : ((2 * (p / 2) : ℕ) : ℝ) = (p : ℝ) := by exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) hp2
  push_cast at h
  linarith

/-- Inside one block the labels sum to `±2t`, the sign being the hidden bit. -/
lemma sum_lsign_packBit (hp2 : 2 * (p / 2) = p) (ht : t ≤ p / 2) (wk : Bool) :
    ∑ j : Fin p, lsign (packBit p t wk j) = lsign wk * (2 * t) := by
  classical
  have key : ∀ c : ℕ, c ≤ p →
      ∑ _j : Fin p, (if (_j : ℕ) < c then (-1 : ℝ) else 1) = (p : ℝ) - 2 * c := by
    intro c hcp
    have hcard : (Finset.univ.filter (fun j : Fin p => (j : ℕ) < c)).card = c :=
      QML.DP.card_filter_val_lt_eq hcp
    have hcard' : (Finset.univ.filter (fun j : Fin p => ¬ (j : ℕ) < c)).card = p - c := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin p))) (p := fun j : Fin p => (j : ℕ) < c)
      rw [hcard] at h
      simp only [Finset.card_univ, Fintype.card_fin] at h
      omega
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard, hcard']
    simp only [nsmul_eq_mul, Nat.cast_sub hcp]
    ring
  cases wk with
  | true =>
      have hbit : ∀ j : Fin p,
          lsign (packBit p t true j) = if (j : ℕ) < p / 2 + t then (-1 : ℝ) else 1 := by
        intro j
        by_cases hj : (j : ℕ) < p / 2 + t <;> simp [packBit, lsign, hj]
      have hc : ((p / 2 + t : ℕ) : ℝ) = (p : ℝ) / 2 + t := by
        push_cast [cast_half hp2]; ring
      rw [Finset.sum_congr rfl fun j _ => hbit j, key _ (by omega), hc]
      simp only [lsign_true]
      ring
  | false =>
      have hbit : ∀ j : Fin p,
          lsign (packBit p t false j) = if (j : ℕ) < p / 2 - t then (-1 : ℝ) else 1 := by
        intro j
        by_cases hj : (j : ℕ) < p / 2 - t <;> simp [packBit, lsign, hj]
      have hc : ((p / 2 - t : ℕ) : ℝ) = (p : ℝ) / 2 - t := by
        rw [Nat.cast_sub ht, cast_half hp2]
      rw [Finset.sum_congr rfl fun j _ => hbit j, key _ (by omega), hc]
      simp only [lsign_false]
      ring

/-- Flipping one hidden bit changes exactly the `2t` records that carry the margin. -/
lemma diffCount_packSample_flip (ht : t ≤ p / 2) (k : Fin T) (w : Fin T → Bool) :
    DP.diffCount (packSample T p t w) (packSample T p t (flipPat k w)) ≤ 2 * t := by
  classical
  set D := Finset.univ.filter
    (fun i : Fin (T * p) => packSample T p t w i ≠ packSample T p t (flipPat k w) i) with hD
  have hmem : ∀ i ∈ D, ((finProdFinEquiv.symm i).2 : ℕ) ∈ Finset.Ico (p / 2 - t) (p / 2 + t) ∧
      (finProdFinEquiv.symm i).1 = k := by
    intro i hi
    simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    set k' := (finProdFinEquiv.symm i).1 with hk'
    set j := (finProdFinEquiv.symm i).2 with hj
    have hne : packBit p t (w k') j ≠ packBit p t (flipPat k w k') j := by
      intro hcon
      exact hi (Prod.ext rfl hcon)
    have hkk : k' = k := by
      by_contra hc
      exact hne (by rw [flipPat_of_ne hc])
    subst hkk
    refine ⟨?_, rfl⟩
    rw [flipPat_self] at hne
    simp only [Finset.mem_Ico]
    have hkey : ¬ (((j : ℕ) < p / 2 + t) ↔ ((j : ℕ) < p / 2 - t)) := by
      intro hiff
      refine hne ?_
      have hd : (decide ((j : ℕ) < p / 2 + t)) = decide ((j : ℕ) < p / 2 - t) :=
        decide_eq_decide.2 hiff
      simp [packBit, hd]
    omega
  have hinj : Set.InjOn (fun i : Fin (T * p) => ((finProdFinEquiv.symm i).2 : ℕ)) D := by
    intro a ha b hb hab
    have h1 := (hmem a ha).2
    have h2 := (hmem b hb).2
    have : finProdFinEquiv.symm a = finProdFinEquiv.symm b := by
      refine Prod.ext (by rw [h1, h2]) ?_
      exact Fin.ext hab
    exact finProdFinEquiv.symm.injective this
  have hcard : D.card ≤ (Finset.Ico (p / 2 - t) (p / 2 + t)).card :=
    Finset.card_le_card_of_injOn _ (fun i hi => (hmem i hi).1) hinj
  have hIco : (Finset.Ico (p / 2 - t) (p / 2 + t)).card = 2 * t := by
    rw [Nat.card_Ico]
    omega
  rw [hIco] at hcard
  exact hcard

end Family

/-! ### The excess risk of the model on the hard family -/

section Risk

variable {T p t : ℕ} [NeZero T]

/-- The contribution of coordinate `k` to the excess risk: it vanishes exactly when the model
predicts the majority label of block `k`, and equals `margin/T` when it predicts the opposite. -/
noncomputable def coordCost (T : ℕ) (γ : ℝ) (θ : Fin T → ℝ) (wk : Bool) (k : Fin T) : ℝ :=
  γ * (1 - lsign wk * Real.cos (2 * θ k)) / (2 * T)

lemma coordCost_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (θ : Fin T → ℝ) (wk : Bool) (k : Fin T) :
    0 ≤ coordCost T γ θ wk k := by
  have h : lsign wk * Real.cos (2 * θ k) ≤ 1 := by
    have habs : |lsign wk * Real.cos (2 * θ k)| ≤ 1 := by
      rw [abs_mul, abs_lsign, one_mul]
      exact Real.abs_cos_le_one (2 * θ k)
    exact (abs_le.1 habs).2
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  exact div_nonneg (mul_nonneg hγ (by linarith)) (by positivity)

/-- Flipping the hidden bit of a coordinate makes the two costs add up to `margin/T`: no single
set of parameters can be right for both. -/
lemma coordCost_add_flip (γ : ℝ) (θ : Fin T → ℝ) (wk : Bool) (k : Fin T) :
    coordCost T γ θ wk k + coordCost T γ θ (!wk) k = γ / T := by
  have hT : (T : ℝ) ≠ 0 := by
    have : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
    positivity
  have hl : lsign (!wk) = - lsign wk := by cases wk <;> simp [lsign]
  simp only [coordCost, hl]
  field_simp
  ring

/-- **The empirical risk of the model on the hard data set**: a constant — the best achievable
risk — plus the sum of the per-coordinate costs. -/
lemma empRisk_packSample (hp2 : 2 * (p / 2) = p) (ht : t ≤ p / 2) (hp : 0 < p)
    (θ : Fin T → ℝ) (w : Fin T → Bool) :
    empRisk (packSample T p t w) (qubitLoss T θ)
      = (1 - margin p t) / 2 + ∑ k, coordCost T (margin p t) θ (w k) k := by
  classical
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  set Sg : ℝ := ∑ k, lsign (w k) * Real.cos (2 * θ k) with hSg
  have hsum : ∑ i : Fin (T * p), qubitLoss T θ (packSample T p t w i)
      = ∑ kj : Fin T × Fin p, qubitLoss T θ (kj.1, packBit p t (w kj.1) kj.2) := by
    refine (Fintype.sum_equiv finProdFinEquiv _ _ fun kj => ?_).symm
    simp [packSample]
  have hinner : ∀ k : Fin T, ∑ j : Fin p, qubitLoss T θ (k, packBit p t (w k) j)
      = (p : ℝ) / 2 - (t : ℝ) * (lsign (w k) * Real.cos (2 * θ k)) := by
    intro k
    have hpt : ∀ j : Fin p, qubitLoss T θ (k, packBit p t (w k) j)
        = 1 / 2 - Real.cos (2 * θ k) / 2 * lsign (packBit p t (w k) j) := by
      intro j
      rw [qubitLoss_eq]
      ring
    rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_lsign_packBit hp2 ht]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hlhs : empRisk (packSample T p t w) (qubitLoss T θ)
      = 1 / 2 - (t : ℝ) / ((p : ℝ) * T) * Sg := by
    rw [empRisk, hsum, Fintype.sum_prod_type, Finset.sum_congr rfl fun k _ => hinner k,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← hSg]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have hcost : ∑ k, coordCost T (margin p t) θ (w k) k
      = margin p t / (2 * T) * ((T : ℝ) - Sg) := by
    have hk : ∀ k : Fin T, coordCost T (margin p t) θ (w k) k
        = margin p t / (2 * T) * (1 - lsign (w k) * Real.cos (2 * θ k)) := by
      intro k
      simp only [coordCost]
      ring
    rw [Finset.sum_congr rfl fun k _ => hk k, ← Finset.mul_sum, Finset.sum_sub_distrib, ← hSg]
    simp
  rw [hlhs, hcost, margin]
  field_simp
  ring

/-- Every parameter vector has risk at least `(1 - margin)/2` on the hard data set. -/
lemma empRisk_packSample_ge (hp2 : 2 * (p / 2) = p) (ht : t ≤ p / 2) (hp : 0 < p)
    (θ : Fin T → ℝ) (w : Fin T → Bool) :
    (1 - margin p t) / 2 ≤ empRisk (packSample T p t w) (qubitLoss T θ) := by
  rw [empRisk_packSample hp2 ht hp]
  have : 0 ≤ ∑ k, coordCost T (margin p t) θ (w k) k :=
    Finset.sum_nonneg fun k _ => coordCost_nonneg (margin_nonneg p t) θ (w k) k
  linarith

/-- The parameters that fit the hard data set: rotate gate `k` by `π/2` exactly when the hidden
bit `w k` is set. -/
noncomputable def optParam (w : Fin T → Bool) : Fin T → ℝ := fun k => if w k then Real.pi / 2 else 0

omit [NeZero T] in
lemma optParam_mem_paramCube {B : ℝ} (hB : Real.pi / 2 ≤ B) (w : Fin T → Bool) :
    optParam w ∈ paramCube T B := by
  intro k
  by_cases h : w k
  · rw [optParam, if_pos h, abs_of_nonneg (by positivity)]
    exact hB
  · simp only [optParam, if_neg h, abs_zero]
    have : (0 : ℝ) < Real.pi / 2 := by positivity
    linarith

/-- The best achievable risk `(1 - margin)/2` is attained inside the parameter cube. -/
lemma empRisk_optParam (hp2 : 2 * (p / 2) = p) (ht : t ≤ p / 2) (hp : 0 < p)
    (w : Fin T → Bool) :
    empRisk (packSample T p t w) (qubitLoss T (optParam w)) = (1 - margin p t) / 2 := by
  rw [empRisk_packSample hp2 ht hp]
  have hzero : ∀ k : Fin T, coordCost T (margin p t) (optParam w) (w k) k = 0 := by
    intro k
    have h : lsign (w k) * Real.cos (2 * optParam w k) = 1 := by
      by_cases h : w k
      · rw [optParam]
        simp only [h, if_true, lsign]
        rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
        norm_num
      · rw [optParam]
        simp only [h, if_false, lsign, Bool.false_eq_true]
        norm_num
    simp [coordCost, h]
  rw [Finset.sum_congr rfl fun k _ => hzero k]
  simp

end Risk

/-! ### The lower bound -/

section LowerBound

variable {T p t : ℕ} [NeZero T] {Ω : Type*} [Fintype Ω]

/-- **A differentially private lower bound for the variational quantum model class.**

For every `ε`-differentially private mechanism `A` operating on the `n = T p` records and every
way `dec` of reading circuit parameters off its output, there is a hidden pattern `w` on which
the expected excess empirical risk of the released model is at least
`margin / (1 + exp (2 t ε))`, where `margin = 2t/p`.

The best risk achievable on the data set is `(1 - margin)/2`, attained inside the parameter cube
by `optParam` (`empRisk_optParam`), so the left-hand side really is an excess risk. -/
theorem vqc_private_excess_lower {ε : ℝ} (hε : 0 ≤ ε)
    (hp2 : 2 * (p / 2) = p) (ht : t ≤ p / 2) (hp : 0 < p)
    (A : (Fin (T * p) → (Fin T × Bool)) → FinDist Ω) (hA : DP.IsDP A ε)
    (dec : Ω → Fin T → ℝ) :
    ∃ w : Fin T → Bool,
      margin p t / (1 + Real.exp (2 * t * ε))
        ≤ (A (packSample T p t w)).expect
            (fun o => empRisk (packSample T p t w) (qubitLoss T (dec o)))
          - (1 - margin p t) / 2 := by
  classical
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  set γ : ℝ := margin p t with hγ
  have hγ0 : 0 ≤ γ := margin_nonneg p t
  set a : (Fin T → Bool) → Fin T → ℝ := fun w k =>
    (A (packSample T p t w)).expect (fun o => coordCost T γ (dec o) (w k) k) with ha
  -- the expected excess risk of the mechanism on the data set of `w`
  have hexcess : ∀ w : Fin T → Bool,
      (A (packSample T p t w)).expect
          (fun o => empRisk (packSample T p t w) (qubitLoss T (dec o)))
        - (1 - γ) / 2 = ∑ k, a w k := by
    intro w
    have hpt : ∀ o : Ω, empRisk (packSample T p t w) (qubitLoss T (dec o))
        = (1 - γ) / 2 + ∑ k, coordCost T γ (dec o) (w k) k := fun o =>
      empRisk_packSample hp2 ht hp _ _
    rw [show (fun o => empRisk (packSample T p t w) (qubitLoss T (dec o)))
        = fun o => (1 - γ) / 2 + ∑ k, coordCost T γ (dec o) (w k) k from funext hpt]
    rw [FinDist.expect_add _ (fun _ => (1 - γ) / 2), FinDist.expect_const,
      FinDist.expect_finset_sum]
    ring
  -- Assouad's two-point step, using group privacy
  have hpair : ∀ (w : Fin T → Bool) (k : Fin T),
      γ / T ≤ a w k + Real.exp (2 * t * ε) * a (flipPat k w) k := by
    intro w k
    have hsplit : a w k
        + (A (packSample T p t w)).expect (fun o => coordCost T γ (dec o) (!(w k)) k) = γ / T := by
      rw [ha]
      simp only
      rw [← FinDist.expect_add]
      have : ∀ o : Ω, coordCost T γ (dec o) (w k) k + coordCost T γ (dec o) (!(w k)) k = γ / T :=
        fun o => coordCost_add_flip γ (dec o) (w k) k
      rw [show (fun o => coordCost T γ (dec o) (w k) k + coordCost T γ (dec o) (!(w k)) k)
          = fun _ : Ω => γ / T from funext this, FinDist.expect_const]
    have hgroup : (A (packSample T p t w)).expect (fun o => coordCost T γ (dec o) (!(w k)) k)
        ≤ Real.exp ((2 * t : ℕ) * ε) *
          (A (packSample T p t (flipPat k w))).expect
            (fun o => coordCost T γ (dec o) (!(w k)) k) :=
      hA.expect_le_group hε (diffCount_packSample_flip ht k w)
        (fun o => coordCost_nonneg hγ0 (dec o) (!(w k)) k)
    have hcast : ((2 * t : ℕ) : ℝ) * ε = 2 * t * ε := by push_cast; ring
    rw [hcast] at hgroup
    have hflip : a (flipPat k w) k
        = (A (packSample T p t (flipPat k w))).expect
            (fun o => coordCost T γ (dec o) (!(w k)) k) := by
      rw [ha]
      simp
    rw [hflip]
    linarith
  -- average over the hidden patterns
  have hswap : ∀ k : Fin T, ∑ w : Fin T → Bool, a (flipPat k w) k = ∑ w : Fin T → Bool, a w k := by
    intro k
    exact Fintype.sum_equiv ((flipPat_involutive (T := T) k).toPerm) _ _ (fun w => rfl)
  have hcardpat : (Fintype.card (Fin T → Bool) : ℝ) = 2 ^ T := by
    simp
  have hsumk : ∀ k : Fin T,
      (2 : ℝ) ^ T * (γ / T) / (1 + Real.exp (2 * t * ε)) ≤ ∑ w : Fin T → Bool, a w k := by
    intro k
    have hsum1 : ∑ w : Fin T → Bool, (γ / T)
        ≤ ∑ w : Fin T → Bool, (a w k + Real.exp (2 * t * ε) * a (flipPat k w) k) :=
      Finset.sum_le_sum fun w _ => hpair w k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hswap k] at hsum1
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardpat] at hsum1
    have hpos : (0 : ℝ) < 1 + Real.exp (2 * t * ε) := by positivity
    rw [div_le_iff₀ hpos]
    nlinarith [hsum1]
  have htotal : (2 : ℝ) ^ T * (γ / (1 + Real.exp (2 * t * ε)))
      ≤ ∑ w : Fin T → Bool, ∑ k, a w k := by
    rw [Finset.sum_comm]
    have := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin T))) => hsumk k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have hrw : (T : ℝ) * ((2 : ℝ) ^ T * (γ / T) / (1 + Real.exp (2 * t * ε)))
        = (2 : ℝ) ^ T * (γ / (1 + Real.exp (2 * t * ε))) := by
      field_simp
    rw [hrw] at this
    exact this
  -- some pattern must be at least as bad as the average
  by_contra hcon
  push_neg at hcon
  have hstrict : ∀ w : Fin T → Bool, ∑ k, a w k < γ / (1 + Real.exp (2 * t * ε)) := by
    intro w
    have := hcon w
    rw [hexcess w] at this
    exact this
  have hlt : ∑ w : Fin T → Bool, ∑ k, a w k
      < (2 : ℝ) ^ T * (γ / (1 + Real.exp (2 * t * ε))) := by
    have hne : (Finset.univ : Finset (Fin T → Bool)).Nonempty := ⟨fun _ => false, by simp⟩
    calc ∑ w : Fin T → Bool, ∑ k, a w k
        < ∑ _w : Fin T → Bool, γ / (1 + Real.exp (2 * t * ε)) :=
          Finset.sum_lt_sum_of_nonempty hne fun w _ => hstrict w
      _ = (2 : ℝ) ^ T * (γ / (1 + Real.exp (2 * t * ε))) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardpat]
  linarith

/-- **The `Ω(T/(ε n))` private lower bound for the variational quantum model class.**

Taking the margin parameter `t = ⌈1/(2ε)⌉` (so that flipping a hidden bit costs `2t ≈ 1/ε`
records), every `ε`-differentially private mechanism with `0 < ε ≤ 1` leaves, on some hidden
pattern, an expected excess empirical risk of at least

`1 / ((1 + e³) ε p) = T / ((1 + e³) ε n)` for `n = T p` records.

This matches the `Õ(T/(ε n))` upper bounds up to the constant `1 + e³`. -/
theorem vqc_private_excess_lower_explicit {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hp2 : 2 * (p / 2) = p) (hp : 0 < p) (ht : ⌈1 / (2 * ε)⌉₊ ≤ p / 2)
    (A : (Fin (T * p) → (Fin T × Bool)) → FinDist Ω) (hA : DP.IsDP A ε)
    (dec : Ω → Fin T → ℝ) :
    ∃ w : Fin T → Bool,
      1 / ((1 + Real.exp 3) * ε * p)
        ≤ (A (packSample T p ⌈1 / (2 * ε)⌉₊ w)).expect
            (fun o => empRisk (packSample T p ⌈1 / (2 * ε)⌉₊ w) (qubitLoss T (dec o)))
          - (1 - margin p ⌈1 / (2 * ε)⌉₊) / 2 := by
  classical
  set t : ℕ := ⌈1 / (2 * ε)⌉₊ with hts
  obtain ⟨w, hw⟩ := vqc_private_excess_lower (T := T) (p := p) (t := t) hε.le hp2 ht hp A hA dec
  refine ⟨w, le_trans ?_ hw⟩
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have htge : 1 / (2 * ε) ≤ (t : ℝ) := Nat.le_ceil _
  have htlt : (t : ℝ) < 1 / (2 * ε) + 1 := by
    have := Nat.ceil_lt_add_one (a := 1 / (2 * ε)) (by positivity)
    exact_mod_cast this
  have hexp : Real.exp (2 * t * ε) ≤ Real.exp 3 := by
    refine Real.exp_le_exp.2 ?_
    have h2 : 2 * (t : ℝ) * ε < 2 * (1 / (2 * ε) + 1) * ε := by
      have h2ε : (0 : ℝ) < 2 * ε := by linarith
      nlinarith
    have heq : 2 * (1 / (2 * ε) + 1) * ε = 1 + 2 * ε := by field_simp
    linarith
  have hmargin : 1 / (ε * p) ≤ margin p t := by
    have h1 : 1 / ε ≤ 2 * (t : ℝ) := by
      have hh : 1 / ε = 2 * (1 / (2 * ε)) := by field_simp
      rw [hh]; linarith
    have h2 : 1 / (ε * p) = (1 / ε) / p := by field_simp
    rw [h2, margin]
    gcongr
  have hden : (0 : ℝ) < 1 + Real.exp (2 * t * ε) := by positivity
  have hden3 : (0 : ℝ) < 1 + Real.exp 3 := by positivity
  calc 1 / ((1 + Real.exp 3) * ε * p) = (1 / (ε * p)) / (1 + Real.exp 3) := by
        field_simp
    _ ≤ margin p t / (1 + Real.exp 3) := by gcongr
    _ ≤ margin p t / (1 + Real.exp (2 * t * ε)) := by
        gcongr
        · exact margin_nonneg p t

end LowerBound

/-! ### The hard family read as a family of data distributions

The data set `packSample T p t w` is the exact empirical distribution of a distribution
`packDist T p t w` on the alphabet: pick a gate `k` uniformly and draw its label with the bias of
block `k`.  Every risk statement above therefore also reads as a statement about the *population*
risk of the released model under `packDist T p t w`.

This is not an i.i.d.-sample minimax bound: the mechanism is run on the fixed data set, not on a
sample drawn from the distribution.  What the section adds is that the quantity being lower
bounded is a population risk of the released model, for a distribution the learner's data
represents exactly. -/

section Population

variable {T p t : ℕ} [NeZero T] {Ω : Type*} [Fintype Ω]

open Classical in
/-- **The hard distribution.**  On the alphabet `Fin T × Bool`: the gate index is uniform, and the
label of gate `k` is drawn with the bias of block `k` of `packSample T p t w`. -/
noncomputable def packDist (T p t : ℕ) [NeZero T] (_hp : 0 < p) (w : Fin T → Bool) :
    FinDist (Fin T × Bool) where
  prob := fun z =>
    ((Finset.univ.filter (fun j : Fin p => packBit p t (w z.1) j = z.2)).card : ℝ) / (T * p)
  prob_nonneg := by
    intro z
    positivity
  prob_sum := by
    have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
    have hpR : (0 : ℝ) < p := by exact_mod_cast _hp
    have hcol : ∀ k : Fin T,
        ∑ b : Bool, ((Finset.univ.filter (fun j : Fin p => packBit p t (w k) j = b)).card : ℝ)
          = (p : ℝ) := by
      intro k
      have hnat : (Finset.univ.filter (fun j : Fin p => packBit p t (w k) j = true)).card
          + (Finset.univ.filter (fun j : Fin p => packBit p t (w k) j = false)).card = p := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin p)))
          (p := fun j : Fin p => packBit p t (w k) j = true)
        simpa using h
      rw [Fintype.sum_bool]
      have hc := congrArg (Nat.cast : ℕ → ℝ) hnat
      push_cast at hc
      linarith
    have hstep : ∀ k : Fin T,
        ∑ b : Bool,
          ((Finset.univ.filter (fun j : Fin p => packBit p t (w k) j = b)).card : ℝ) / (T * p)
          = (p : ℝ) / (T * p) := by
      intro k
      rw [← Finset.sum_div, hcol k]
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun k _ => hstep k, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- **The data set is the distribution.**  For every function on the alphabet, the empirical
average over `packSample T p t w` equals the expectation under `packDist T p t w`. -/
lemma expect_packDist_eq_empRisk (hp : 0 < p) (w : Fin T → Bool) (f : Fin T × Bool → ℝ) :
    (packDist T p t hp w).expect f = empRisk (packSample T p t w) f := by
  classical
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hsum : ∑ i : Fin (T * p), f (packSample T p t w i)
      = ∑ kj : Fin T × Fin p, f (kj.1, packBit p t (w kj.1) kj.2) := by
    refine (Fintype.sum_equiv finProdFinEquiv _ _ fun kj => ?_).symm
    simp [packSample]
  have hfib : ∀ k : Fin T, ∑ j : Fin p, f (k, packBit p t (w k) j)
      = ∑ b : Bool,
          ((Finset.univ.filter (fun j : Fin p => packBit p t (w k) j = b)).card : ℝ)
            * f (k, b) := by
    intro k
    rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin p)))
      (g := fun j : Fin p => packBit p t (w k) j) (f := fun j => f (k, packBit p t (w k) j))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.1 hj).2]), Finset.sum_const,
      nsmul_eq_mul]
  rw [empRisk, hsum, Fintype.sum_prod_type, Finset.sum_congr rfl fun k _ => hfib k,
    FinDist.expect, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [packDist]
  field_simp
  push_cast
  ring

/-- The population risk under `packDist` of the fitting parameters is the optimum
`(1 - margin)/2`. -/
lemma expect_packDist_optParam (hp2 : 2 * (p / 2) = p) (ht : t ≤ p / 2) (hp : 0 < p)
    (w : Fin T → Bool) :
    (packDist T p t hp w).expect (qubitLoss T (optParam w)) = (1 - margin p t) / 2 := by
  rw [expect_packDist_eq_empRisk, empRisk_optParam hp2 ht hp]

/-- No parameter does better than `(1 - margin)/2` in population risk. -/
lemma expect_packDist_ge (hp2 : 2 * (p / 2) = p) (ht : t ≤ p / 2) (hp : 0 < p)
    (θ : Fin T → ℝ) (w : Fin T → Bool) :
    (1 - margin p t) / 2 ≤ (packDist T p t hp w).expect (qubitLoss T θ) := by
  rw [expect_packDist_eq_empRisk]
  exact empRisk_packSample_ge hp2 ht hp θ w

/-- **The private lower bound in population form.**  For every `ε`-differentially private mechanism
and every decoding of its output into circuit parameters, some hidden pattern `w` forces the
released model to have expected population risk under `packDist T p t w` at least
`margin/(1 + e^{2tε})` above the optimum `(1 - margin)/2`, which is attained inside the parameter
cube by `optParam w` (`expect_packDist_optParam`). -/
theorem vqc_private_population_lower {ε : ℝ} (hε : 0 ≤ ε)
    (hp2 : 2 * (p / 2) = p) (ht : t ≤ p / 2) (hp : 0 < p)
    (A : (Fin (T * p) → (Fin T × Bool)) → FinDist Ω) (hA : DP.IsDP A ε)
    (dec : Ω → Fin T → ℝ) :
    ∃ w : Fin T → Bool,
      margin p t / (1 + Real.exp (2 * t * ε))
        ≤ (A (packSample T p t w)).expect
            (fun o => (packDist T p t hp w).expect (qubitLoss T (dec o)))
          - (1 - margin p t) / 2 := by
  obtain ⟨w, hw⟩ := vqc_private_excess_lower hε hp2 ht hp A hA dec
  exact ⟨w, by simpa only [expect_packDist_eq_empRisk] using hw⟩

end Population

end QML
