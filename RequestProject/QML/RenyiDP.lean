import RequestProject.QML.Composition

/-!
# Rényi differential privacy and advanced composition

`RequestProject.QML.Composition` proves *basic* composition: a `K`-round protocol whose rounds are
each `ε`-DP is `Kε`-DP.  For a federated training run with `K = 100` rounds this is vacuous.  The
fix used in practice is *advanced composition*, `ε_total = O(ε √(K log(1/δ)))`, which was listed as
an open problem in the first version of this development.  This file proves it, via the Rényi
route (Bun–Steinke style moments accounting), entirely inside the finite-distribution framework.

* `renyiMoment a P Q = ∑ₓ P(x)^a Q(x)^{1-a}` is the exponentiated Rényi divergence of order `a`
  (so `D_a = log (renyiMoment a) / (a-1)`).
* `IsRDP A a ρ`: the mechanism is `(a, ρ)`-Rényi differentially private, i.e. absolutely
  continuous on neighbours with `renyiMoment a ≤ exp ((a-1) ρ)`.
* `renyiMoment_le_of_dp` / `IsDP.isRDP` : **pure `ε`-DP implies `(a, a²ε²/(2(a-1)))`-RDP**.  The
  proof is the convexity ("Hoeffding lemma") argument: the privacy loss lies in `[-ε, ε]` and has
  nonpositive mean under the second distribution, so its moment generating function is at most
  `cosh(aε) ≤ exp(a²ε²/2)`.
* `renyiMoment_bindPair_le` / `isRDP_adaptiveDist` : **Rényi parameters add under adaptive
  composition**, with no `δ` inflation: `K` rounds cost `K ρ` at the same order `a`.
* `IsRDP.approxDP` : **conversion back to `(ε, δ)`-DP**, `ε = ρ + log(1/δ)/(a-1)`.
* `advanced_composition` : putting the three together, a `K`-round adaptive protocol whose rounds
  are `ε`-DP is `(ε_total, δ)`-DP with
  `ε_total = K a² ε²/(2(a-1)) + log(1/δ)/(a-1)` for every order `a > 1`, and
* `advanced_composition_sqrt` : optimizing the order,
  `ε_total ≤ ε √(2 K log(1/δ)) + (3/2) K ε²`,
  which replaces the basic-composition bound `Kε` by a `√K` growth.
-/

namespace QML

namespace DP

open Finset FinDist

variable {Z Ω : Type*} [Fintype Ω]

/-- `∑ₓ P(x)^a Q(x)^{1-a}`, the exponentiated Rényi divergence of order `a` of `P` from `Q`. -/
noncomputable def renyiMoment (a : ℝ) {α : Type*} [Fintype α] (P Q : FinDist α) : ℝ :=
  ∑ x, (P.prob x) ^ a * (Q.prob x) ^ (1 - a)

/-- `P` is absolutely continuous with respect to `Q`.  Without this side condition the finite sum
defining `renyiMoment` would silently ignore outcomes that `Q` cannot produce at all, whereas the
true Rényi divergence is infinite there. -/
def AbsCont {α : Type*} [Fintype α] (P Q : FinDist α) : Prop := ∀ x, Q.prob x = 0 → P.prob x = 0

/-- `A` is `(a, ρ)`-Rényi differentially private. -/
def IsRDP {n : ℕ} (A : (Fin n → Z) → FinDist Ω) (a ρ : ℝ) : Prop :=
  ∀ S S' : Fin n → Z, Neighbouring S S' →
    AbsCont (A S) (A S') ∧ renyiMoment a (A S) (A S') ≤ Real.exp ((a - 1) * ρ)

/-! ### Pure differential privacy implies Rényi differential privacy -/

/-- The convexity (Hoeffding) bound: for `u ∈ [-ε, ε]`, `exp (a u) ≤ cosh (a ε) + (u/ε) sinh (aε)`.
-/
lemma exp_mul_le_cosh_add (a : ℝ) {ε u : ℝ} (hε : 0 < ε) (hu : |u| ≤ ε) :
    Real.exp (a * u) ≤ Real.cosh (a * ε) + (u / ε) * Real.sinh (a * ε) := by
  have hu1 : -ε ≤ u := neg_le_of_abs_le hu
  have hu2 : u ≤ ε := le_of_abs_le hu
  set lam : ℝ := (ε - u) / (2 * ε) with hlam
  have hε2 : (0 : ℝ) < 2 * ε := by linarith
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hε2.le
  have hmu0 : 0 ≤ 1 - lam := by
    rw [hlam]
    rw [sub_nonneg, div_le_one hε2]
    linarith
  have hsum : lam + (1 - lam) = 1 := by ring
  have hconv := convexOn_exp.2 (Set.mem_univ (a * (-ε))) (Set.mem_univ (a * ε))
    hlam0 hmu0 hsum
  have harg : lam • (a * (-ε)) + (1 - lam) • (a * ε) = a * u := by
    simp only [smul_eq_mul, hlam]
    field_simp
    ring
  rw [harg] at hconv
  have hrhs : lam • Real.exp (a * (-ε)) + (1 - lam) • Real.exp (a * ε)
      = Real.cosh (a * ε) + (u / ε) * Real.sinh (a * ε) := by
    simp only [smul_eq_mul, Real.cosh_eq, Real.sinh_eq, hlam, mul_neg]
    field_simp
    ring
  rw [hrhs] at hconv
  exact hconv

/-- **Pure `ε`-DP implies a Rényi moment bound.**  If two distributions are within a factor
`exp ε` of each other pointwise, then their Rényi moment of order `a ≥ 1` is at most
`exp (a² ε² / 2)`. -/
theorem renyiMoment_le_of_dp {α : Type*} [Fintype α] (P Q : FinDist α) {ε a : ℝ} (hε : 0 < ε)
    (ha : 1 ≤ a) (h1 : ∀ x, P.prob x ≤ Real.exp ε * Q.prob x)
    (h2 : ∀ x, Q.prob x ≤ Real.exp ε * P.prob x) :
    renyiMoment a P Q ≤ Real.exp (a ^ 2 * ε ^ 2 / 2) := by
  classical
  set u : α → ℝ := fun x => Real.log (P.prob x / Q.prob x) with hu
  -- pointwise bound on each term of the sum
  have hterm : ∀ x, (P.prob x) ^ a * (Q.prob x) ^ (1 - a)
      ≤ Q.prob x * Real.cosh (a * ε) + (Real.sinh (a * ε) / ε) * (P.prob x - Q.prob x) := by
    intro x
    rcases eq_or_lt_of_le (Q.prob_nonneg x) with hq | hq
    · -- `Q x = 0`, hence `P x = 0`
      have hq0 : Q.prob x = 0 := hq.symm
      have hp0 : P.prob x = 0 := le_antisymm (by simpa [hq0] using h1 x) (P.prob_nonneg x)
      simp [hq0, hp0, Real.zero_rpow, (by linarith : a ≠ 0)]
    · have hp : 0 < P.prob x := by
        by_contra hcon
        push_neg at hcon
        have hp0 : P.prob x = 0 := le_antisymm hcon (P.prob_nonneg x)
        have := h2 x
        rw [hp0, mul_zero] at this
        linarith
      have hratio : 0 < P.prob x / Q.prob x := div_pos hp hq
      have hPeq : P.prob x = Q.prob x * Real.exp (u x) := by
        rw [hu]
        simp only
        rw [Real.exp_log hratio]
        field_simp
      have habs : |u x| ≤ ε := by
        rw [abs_le]
        constructor
        · have : Real.exp (-ε) ≤ P.prob x / Q.prob x := by
            rw [le_div_iff₀ hq, Real.exp_neg]
            rw [inv_mul_eq_div, div_le_iff₀ (Real.exp_pos ε)]
            calc Q.prob x ≤ Real.exp ε * P.prob x := h2 x
              _ = P.prob x * Real.exp ε := by ring
          have := Real.log_le_log (Real.exp_pos _) this
          rwa [Real.log_exp] at this
        · have : P.prob x / Q.prob x ≤ Real.exp ε := by
            rw [div_le_iff₀ hq]
            calc P.prob x ≤ Real.exp ε * Q.prob x := h1 x
              _ = Real.exp ε * Q.prob x := rfl
          have := Real.log_le_log hratio this
          rwa [Real.log_exp] at this
      have hqq : (Q.prob x) ^ a * (Q.prob x) ^ (1 - a) = Q.prob x := by
        rw [← Real.rpow_add hq]
        norm_num
      have hpow : (P.prob x) ^ a * (Q.prob x) ^ (1 - a) = Q.prob x * Real.exp (a * u x) := by
        calc (P.prob x) ^ a * (Q.prob x) ^ (1 - a)
            = ((Q.prob x) ^ a * (Real.exp (u x)) ^ a) * (Q.prob x) ^ (1 - a) := by
              rw [hPeq, Real.mul_rpow hq.le (Real.exp_pos _).le]
          _ = ((Q.prob x) ^ a * (Q.prob x) ^ (1 - a)) * (Real.exp (u x)) ^ a := by ring
          _ = Q.prob x * Real.exp (a * u x) := by
              rw [hqq, ← Real.exp_mul, mul_comm (u x) a]
      rw [hpow]
      have hconv := exp_mul_le_cosh_add a hε habs
      have hshift : Real.exp (u x) ≥ 1 + u x := by
        have := Real.add_one_le_exp (u x)
        linarith
      have hsinh : 0 ≤ Real.sinh (a * ε) := by
        rw [Real.sinh_nonneg_iff]
        positivity
      have hQu : Q.prob x * (u x / ε) * Real.sinh (a * ε)
          ≤ (Real.sinh (a * ε) / ε) * (P.prob x - Q.prob x) := by
        have hd : Q.prob x * u x ≤ P.prob x - Q.prob x := by
          have : Q.prob x * (1 + u x) ≤ Q.prob x * Real.exp (u x) :=
            mul_le_mul_of_nonneg_left hshift hq.le
          rw [← hPeq] at this
          nlinarith
        have hs : 0 ≤ Real.sinh (a * ε) / ε := div_nonneg hsinh hε.le
        have hrw : Q.prob x * (u x / ε) * Real.sinh (a * ε)
            = (Real.sinh (a * ε) / ε) * (Q.prob x * u x) := by
          field_simp
        rw [hrw]
        exact mul_le_mul_of_nonneg_left hd hs
      calc Q.prob x * Real.exp (a * u x)
          ≤ Q.prob x * (Real.cosh (a * ε) + (u x / ε) * Real.sinh (a * ε)) :=
            mul_le_mul_of_nonneg_left hconv hq.le
        _ = Q.prob x * Real.cosh (a * ε) + Q.prob x * (u x / ε) * Real.sinh (a * ε) := by ring
        _ ≤ Q.prob x * Real.cosh (a * ε) + (Real.sinh (a * ε) / ε) * (P.prob x - Q.prob x) := by
            linarith
  calc renyiMoment a P Q
      ≤ ∑ x, (Q.prob x * Real.cosh (a * ε) + (Real.sinh (a * ε) / ε) * (P.prob x - Q.prob x)) :=
        Finset.sum_le_sum fun x _ => hterm x
    _ = Real.cosh (a * ε) := by
        have h1 : ∑ x, Q.prob x * Real.cosh (a * ε) = Real.cosh (a * ε) := by
          rw [← Finset.sum_mul, Q.prob_sum, one_mul]
        have h2 : ∑ x, (Real.sinh (a * ε) / ε) * (P.prob x - Q.prob x) = 0 := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, P.prob_sum, Q.prob_sum, sub_self,
            mul_zero]
        rw [Finset.sum_add_distrib, h1, h2, add_zero]
    _ ≤ Real.exp (a ^ 2 * ε ^ 2 / 2) := by
        have := Real.cosh_le_exp_half_sq (a * ε)
        calc Real.cosh (a * ε) ≤ Real.exp ((a * ε) ^ 2 / 2) := this
          _ = Real.exp (a ^ 2 * ε ^ 2 / 2) := by ring_nf

/-- **Pure differential privacy implies Rényi differential privacy.**  An `ε`-DP mechanism is
`(a, a²ε²/(2(a-1)))`-RDP for every order `a > 1`. -/
theorem IsDP.isRDP {n : ℕ} {A : (Fin n → Z) → FinDist Ω} {ε a : ℝ} (hε : 0 < ε) (ha : 1 < a)
    (hA : IsDP A ε) : IsRDP A a (a ^ 2 * ε ^ 2 / (2 * (a - 1))) := by
  intro S S' hnb
  have hac : AbsCont (A S) (A S') := by
    intro x hx
    have := hA S S' hnb x
    rw [hx, mul_zero] at this
    exact le_antisymm this ((A S).prob_nonneg x)
  refine ⟨hac, ?_⟩
  have hbound := renyiMoment_le_of_dp (A S) (A S') hε ha.le (hA S S' hnb)
    (hA S' S hnb.symm)
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr (by linarith)
  have heq : (a - 1) * (a ^ 2 * ε ^ 2 / (2 * (a - 1))) = a ^ 2 * ε ^ 2 / 2 := by
    field_simp
  rw [heq]
  exact hbound

/-! ### Composition -/

/-- Rényi moments multiply under (adaptively) composed mechanisms. -/
lemma renyiMoment_bindPair_le {α β : Type*} [Fintype α] [Fintype β] (a : ℝ)
    (P₁ Q₁ : FinDist α) (P₂ Q₂ : α → FinDist β) {c : ℝ}
    (h₂ : ∀ x, renyiMoment a (P₂ x) (Q₂ x) ≤ c) :
    renyiMoment a (P₁.bindPair P₂) (Q₁.bindPair Q₂) ≤ c * renyiMoment a P₁ Q₁ := by
  classical
  have hsplit : renyiMoment a (P₁.bindPair P₂) (Q₁.bindPair Q₂)
      = ∑ x, ((P₁.prob x) ^ a * (Q₁.prob x) ^ (1 - a)) * renyiMoment a (P₂ x) (Q₂ x) := by
    rw [renyiMoment, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [renyiMoment, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [FinDist.bindPair]
    rw [Real.mul_rpow (P₁.prob_nonneg x) ((P₂ x).prob_nonneg y),
      Real.mul_rpow (Q₁.prob_nonneg x) ((Q₂ x).prob_nonneg y)]
    ring
  rw [hsplit, renyiMoment, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hnn : 0 ≤ (P₁.prob x) ^ a * (Q₁.prob x) ^ (1 - a) :=
    mul_nonneg (Real.rpow_nonneg (P₁.prob_nonneg x) _) (Real.rpow_nonneg (Q₁.prob_nonneg x) _)
  calc ((P₁.prob x) ^ a * (Q₁.prob x) ^ (1 - a)) * renyiMoment a (P₂ x) (Q₂ x)
      ≤ ((P₁.prob x) ^ a * (Q₁.prob x) ^ (1 - a)) * c :=
        mul_le_mul_of_nonneg_left (h₂ x) hnn
    _ = c * ((P₁.prob x) ^ a * (Q₁.prob x) ^ (1 - a)) := by ring

/-- Absolute continuity is preserved by adaptive composition. -/
lemma absCont_bindPair {α β : Type*} [Fintype α] [Fintype β]
    {P₁ Q₁ : FinDist α} {P₂ Q₂ : α → FinDist β} (h₁ : AbsCont P₁ Q₁)
    (h₂ : ∀ x, AbsCont (P₂ x) (Q₂ x)) : AbsCont (P₁.bindPair P₂) (Q₁.bindPair Q₂) := by
  rintro ⟨x, y⟩ hxy
  simp only [FinDist.bindPair] at hxy ⊢
  rcases mul_eq_zero.1 hxy with h | h
  · rw [h₁ x h, zero_mul]
  · rw [h₂ x y h, mul_zero]

/-- Rényi moments are invariant under relabelling the outcome space. -/
lemma renyiMoment_mapEquiv {α β : Type*} [Fintype α] [Fintype β] (a : ℝ) (P Q : FinDist α)
    (e : α ≃ β) : renyiMoment a (P.mapEquiv e) (Q.mapEquiv e) = renyiMoment a P Q := by
  rw [renyiMoment, renyiMoment]
  exact Fintype.sum_equiv e.symm _ _ fun b => rfl

lemma absCont_mapEquiv {α β : Type*} [Fintype α] [Fintype β] {P Q : FinDist α} (e : α ≃ β)
    (h : AbsCont P Q) : AbsCont (P.mapEquiv e) (Q.mapEquiv e) := fun _ hb => h _ hb

/-- **Rényi composition over the rounds of a federated protocol.**  If every round is
`(a, ρ)`-RDP then the whole `K`-round adaptive transcript is `(a, Kρ)`-RDP: at fixed order the
Rényi parameters simply add, with no `δ` inflation. -/
theorem isRDP_adaptiveDist {n : ℕ} (M : ∀ K : ℕ, (Fin K → Ω) → (Fin n → Z) → FinDist Ω)
    {a ρ : ℝ} (hM : ∀ K ω, IsRDP (M K ω) a ρ) (K : ℕ) :
    IsRDP (adaptiveDist M K) a (K * ρ) := by
  induction K with
  | zero =>
      intro S S' _
      refine ⟨fun x hx => by simp [adaptiveDist] at hx, ?_⟩
      have : renyiMoment a (adaptiveDist M 0 S) (adaptiveDist M 0 S') = 1 := by
        rw [renyiMoment]
        simp [adaptiveDist]
      rw [this]
      simp
  | succ K ih =>
      intro S S' hnb
      have hrec := ih S S' hnb
      have hround : ∀ ω, AbsCont (M K ω S) (M K ω S') ∧
          renyiMoment a (M K ω S) (M K ω S') ≤ Real.exp ((a - 1) * ρ) :=
        fun ω => hM K ω S S' hnb
      constructor
      · exact absCont_mapEquiv _ (absCont_bindPair hrec.1 fun ω => (hround ω).1)
      · have hmul := renyiMoment_bindPair_le a (adaptiveDist M K S) (adaptiveDist M K S')
          (fun ω => M K ω S) (fun ω => M K ω S') (fun ω => (hround ω).2)
        have heq : renyiMoment a (adaptiveDist M (K + 1) S) (adaptiveDist M (K + 1) S')
            = renyiMoment a ((adaptiveDist M K S).bindPair fun ω => M K ω S)
                ((adaptiveDist M K S').bindPair fun ω => M K ω S') := by
          rw [adaptiveDist, adaptiveDist, renyiMoment_mapEquiv]
        rw [heq]
        have hstep : Real.exp ((a - 1) * ρ) * renyiMoment a (adaptiveDist M K S)
            (adaptiveDist M K S') ≤ Real.exp ((a - 1) * ρ) * Real.exp ((a - 1) * (K * ρ)) :=
          mul_le_mul_of_nonneg_left hrec.2 (Real.exp_pos _).le
        refine hmul.trans (hstep.trans ?_)
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        apply le_of_eq
        push_cast
        ring

/-! ### Back to `(ε, δ)`-differential privacy -/

/-- **Rényi to approximate DP conversion.**  An `(a, ρ)`-RDP mechanism is
`(ρ + log(1/δ)/(a-1), δ)`-differentially private, in event form. -/
theorem IsRDP.approxDP_event {n : ℕ} [DecidableEq Ω] {A : (Fin n → Z) → FinDist Ω} {a ρ δ : ℝ}
    (ha : 1 < a) (hδ : 0 < δ) (hA : IsRDP A a ρ) (S S' : Fin n → Z) (hnb : Neighbouring S S')
    (E : Finset Ω) :
    ∑ o ∈ E, (A S).prob o
      ≤ Real.exp (ρ + Real.log (1 / δ) / (a - 1)) * ∑ o ∈ E, (A S').prob o + δ := by
  classical
  obtain ⟨hac, hmom⟩ := hA S S' hnb
  set e : ℝ := ρ + Real.log (1 / δ) / (a - 1) with he
  set E₁ := E.filter (fun o => (A S).prob o ≤ Real.exp e * (A S').prob o) with hE₁
  set E₂ := E.filter (fun o => ¬ ((A S).prob o ≤ Real.exp e * (A S').prob o)) with hE₂
  have hsplit : ∑ o ∈ E, (A S).prob o = ∑ o ∈ E₁, (A S).prob o + ∑ o ∈ E₂, (A S).prob o := by
    rw [hE₁, hE₂]
    exact (Finset.sum_filter_add_sum_filter_not E _ _).symm
  have hbound₁ : ∑ o ∈ E₁, (A S).prob o ≤ Real.exp e * ∑ o ∈ E, (A S').prob o := by
    calc ∑ o ∈ E₁, (A S).prob o ≤ ∑ o ∈ E₁, Real.exp e * (A S').prob o := by
          refine Finset.sum_le_sum fun o ho => ?_
          rw [hE₁, Finset.mem_filter] at ho
          exact ho.2
      _ = Real.exp e * ∑ o ∈ E₁, (A S').prob o := by rw [Finset.mul_sum]
      _ ≤ Real.exp e * ∑ o ∈ E, (A S').prob o := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          refine Finset.sum_le_sum_of_subset_of_nonneg (by rw [hE₁]; exact Finset.filter_subset _ _)
            fun o _ _ => (A S').prob_nonneg o
  have hbound₂ : ∑ o ∈ E₂, (A S).prob o ≤ δ := by
    have hterm : ∀ o ∈ E₂, (A S).prob o
        ≤ Real.exp (-((a - 1) * e)) * ((A S).prob o ^ a * (A S').prob o ^ (1 - a)) := by
      intro o ho
      rw [hE₂, Finset.mem_filter] at ho
      push_neg at ho
      have hgt : Real.exp e * (A S').prob o < (A S).prob o := ho.2
      rcases eq_or_lt_of_le ((A S').prob_nonneg o) with hq | hq
      · have hq0 : (A S').prob o = 0 := hq.symm
        have hp0 : (A S).prob o = 0 := hac o hq0
        rw [hp0, hq0]
        simp [Real.zero_rpow, (by linarith : a ≠ 0)]
      · have hp : 0 < (A S).prob o := lt_of_le_of_lt (mul_nonneg (Real.exp_pos e).le hq.le) hgt
        have hratio : Real.exp e < (A S).prob o / (A S').prob o := by
          rw [lt_div_iff₀ hq]
          linarith [hgt]
        have hge : Real.exp ((a - 1) * e)
            ≤ ((A S).prob o / (A S').prob o) ^ (a - 1) := by
          have h1 : Real.exp ((a - 1) * e) = (Real.exp e) ^ (a - 1) := by
            rw [mul_comm, Real.exp_mul]
          rw [h1]
          exact Real.rpow_le_rpow (Real.exp_pos e).le hratio.le (by linarith)
        have hkey : (A S).prob o ^ a * (A S').prob o ^ (1 - a)
            = (A S).prob o * ((A S).prob o / (A S').prob o) ^ (a - 1) := by
          have h1 : ((A S).prob o / (A S').prob o) ^ (a - 1)
              = (A S).prob o ^ (a - 1) / (A S').prob o ^ (a - 1) :=
            Real.div_rpow hp.le hq.le (a - 1)
          have h2 : (A S).prob o * (A S).prob o ^ (a - 1) = (A S).prob o ^ a := by
            nth_rewrite 1 [← Real.rpow_one ((A S).prob o)]
            rw [← Real.rpow_add hp]
            congr 1
            ring
          have h3 : (A S').prob o ^ (1 - a) = ((A S').prob o ^ (a - 1))⁻¹ := by
            rw [← Real.rpow_neg hq.le, neg_sub]
          rw [h1, ← h2, h3]
          ring
        rw [hkey]
        rw [Real.exp_neg]
        rw [inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
        calc (A S).prob o * Real.exp ((a - 1) * e)
            ≤ (A S).prob o * ((A S).prob o / (A S').prob o) ^ (a - 1) :=
              mul_le_mul_of_nonneg_left hge hp.le
          _ = (A S).prob o * ((A S).prob o / (A S').prob o) ^ (a - 1) := rfl
    calc ∑ o ∈ E₂, (A S).prob o
        ≤ ∑ o ∈ E₂, Real.exp (-((a - 1) * e)) * ((A S).prob o ^ a * (A S').prob o ^ (1 - a)) :=
          Finset.sum_le_sum hterm
      _ = Real.exp (-((a - 1) * e)) *
            ∑ o ∈ E₂, ((A S).prob o ^ a * (A S').prob o ^ (1 - a)) := by rw [Finset.mul_sum]
      _ ≤ Real.exp (-((a - 1) * e)) * renyiMoment a (A S) (A S') := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [renyiMoment]
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun o _ _ =>
            mul_nonneg (Real.rpow_nonneg ((A S).prob_nonneg o) _)
              (Real.rpow_nonneg ((A S').prob_nonneg o) _)
      _ ≤ Real.exp (-((a - 1) * e)) * Real.exp ((a - 1) * ρ) :=
          mul_le_mul_of_nonneg_left hmom (Real.exp_pos _).le
      _ = δ := by
          rw [← Real.exp_add]
          have ha1 : (0 : ℝ) < a - 1 := by linarith
          have : -((a - 1) * e) + (a - 1) * ρ = Real.log δ := by
            have hlog : Real.log (1 / δ) = -Real.log δ := by
              rw [one_div, Real.log_inv]
            rw [he, hlog]
            field_simp
            ring
          rw [this, Real.exp_log hδ]
  rw [hsplit]
  linarith

/-- **Advanced composition.**  A `K`-round adaptive federated protocol whose every round is
`ε`-DP satisfies, for every order `a > 1` and every `δ > 0`, the `(ε_total, δ)`-DP event bound
with `ε_total = K a² ε²/(2(a-1)) + log(1/δ)/(a-1)`. -/
theorem advanced_composition {n : ℕ} [DecidableEq Ω]
    (M : ∀ K : ℕ, (Fin K → Ω) → (Fin n → Z) → FinDist Ω) {ε a δ : ℝ} (hε : 0 < ε) (ha : 1 < a)
    (hδ : 0 < δ) (hM : ∀ K ω, IsDP (M K ω) ε) (K : ℕ) (S S' : Fin n → Z)
    (hnb : Neighbouring S S') (E : Finset (Fin K → Ω)) :
    ∑ o ∈ E, (adaptiveDist M K S).prob o
      ≤ Real.exp (K * (a ^ 2 * ε ^ 2 / (2 * (a - 1))) + Real.log (1 / δ) / (a - 1)) *
          ∑ o ∈ E, (adaptiveDist M K S').prob o + δ := by
  classical
  have hrdp : IsRDP (adaptiveDist M K) a (K * (a ^ 2 * ε ^ 2 / (2 * (a - 1)))) :=
    isRDP_adaptiveDist M (fun k ω => (hM k ω).isRDP hε ha) K
  exact hrdp.approxDP_event ha hδ S S' hnb E

/-- **Advanced composition, `√K` form.**  Choosing the order `a` optimally: if the per-round
budget satisfies `ε √K ≤ √(2 log(1/δ))` — the regime in which advanced composition is used — the
`K`-round protocol is `(ε_total, δ)`-DP with

`ε_total ≤ ε √(2 K log (1/δ)) + (3/2) K ε²`,

as opposed to the `K ε` of basic composition. -/
private lemma adv_arith {e s y : ℝ} (he : 0 < e) (hs : 0 < s) (hy : 0 < y) (hxy : e * s ≤ y) :
    s ^ 2 * ((1 + y / (e * s)) ^ 2 * e ^ 2 / (2 * (y / (e * s)))) + (y ^ 2 / 2) / (y / (e * s))
      ≤ e * (s * y) + (3 / 2) * s ^ 2 * e ^ 2 := by
  have hx : 0 < e * s := mul_pos he hs
  have hLHS : s ^ 2 * ((1 + y / (e * s)) ^ 2 * e ^ 2 / (2 * (y / (e * s))))
      + (y ^ 2 / 2) / (y / (e * s)) = (e * s) * (((e * s) + y) ^ 2 + y ^ 2) / (2 * y) := by
    field_simp
  rw [hLHS, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hxy hx.le, hx, hy]

theorem advanced_composition_sqrt {n : ℕ} [DecidableEq Ω]
    (M : ∀ K : ℕ, (Fin K → Ω) → (Fin n → Z) → FinDist Ω) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hM : ∀ K ω, IsDP (M K ω) ε) {K : ℕ} (hK : 0 < K)
    (hreg : ε * Real.sqrt K ≤ Real.sqrt (2 * Real.log (1 / δ)))
    (S S' : Fin n → Z) (hnb : Neighbouring S S') (E : Finset (Fin K → Ω)) :
    ∑ o ∈ E, (adaptiveDist M K S).prob o
      ≤ Real.exp (ε * Real.sqrt (2 * K * Real.log (1 / δ)) + (3 / 2) * K * ε ^ 2) *
          ∑ o ∈ E, (adaptiveDist M K S').prob o + δ := by
  classical
  set L : ℝ := Real.log (1 / δ) with hLdef
  have hLpos : 0 < L := by
    rw [hLdef]
    apply Real.log_pos
    rw [lt_div_iff₀ hδ]
    linarith
  set sK : ℝ := Real.sqrt K with hsKdef
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hsKpos : 0 < sK := Real.sqrt_pos.mpr hKpos
  have hsK2 : sK ^ 2 = (K : ℝ) := Real.sq_sqrt hKpos.le
  set y : ℝ := Real.sqrt (2 * L) with hydef
  have hypos : 0 < y := Real.sqrt_pos.mpr (by linarith)
  have hy2 : y ^ 2 = 2 * L := Real.sq_sqrt (by linarith)
  set a : ℝ := 1 + y / (ε * sK) with hadef
  have hxpos : 0 < ε * sK := mul_pos hε hsKpos
  have ha1 : 1 < a := by
    rw [hadef]
    have : 0 < y / (ε * sK) := div_pos hypos hxpos
    linarith
  have hmain := advanced_composition M hε ha1 hδ hM K S S' hnb E
  have hSum : 0 ≤ ∑ o ∈ E, (adaptiveDist M K S').prob o :=
    Finset.sum_nonneg fun o _ => (adaptiveDist M K S').prob_nonneg o
  have hexp : Real.exp ((K : ℝ) * (a ^ 2 * ε ^ 2 / (2 * (a - 1))) + Real.log (1 / δ) / (a - 1))
      ≤ Real.exp (ε * Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ)) + (3 / 2) * (K : ℝ) * ε ^ 2) := by
    apply Real.exp_le_exp.2
    have hsub : a - 1 = y / (ε * sK) := by rw [hadef]; ring
    have hsqrt : Real.sqrt (2 * (K : ℝ) * L) = sK * y := by
      have : 2 * (K : ℝ) * L = (K : ℝ) * (2 * L) := by ring
      rw [this, Real.sqrt_mul hKpos.le, ← hsKdef, ← hydef]
    have harith := adv_arith hε hsKpos hypos hreg
    rw [hsqrt, hsub, ← hsK2, hadef]
    have hLy : Real.log (1 / δ) = y ^ 2 / 2 := by rw [← hLdef, hy2]; ring
    rw [hLy]
    calc sK ^ 2 * ((1 + y / (ε * sK)) ^ 2 * ε ^ 2 / (2 * (y / (ε * sK))))
          + (y ^ 2 / 2) / (y / (ε * sK))
        ≤ ε * (sK * y) + (3 / 2) * sK ^ 2 * ε ^ 2 := harith
      _ = ε * (sK * y) + 3 / 2 * sK ^ 2 * ε ^ 2 := by ring
  have := mul_le_mul_of_nonneg_right hexp hSum
  linarith

end DP

end QML
