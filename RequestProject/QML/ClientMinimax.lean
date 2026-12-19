import RequestProject.QML.ClientLevel
import RequestProject.QML.PrivateMinimax
import RequestProject.QML.StatMinimax
import RequestProject.QML.ApproxMinimax
import RequestProject.QML.PrivateERM

set_option maxHeartbeats 2000000

/-!
# Client-level minimax lower bounds for the variational quantum model class

`ClientLevel.lean` defines client-level differential privacy (`IsClientDP`) and its
conversions; `PrivateMinimax.lean` and `StatMinimax.lean` prove the record-level i.i.d.
minimax lower bounds `T/(8 ε n)` and `(3/40)√(T/n)`.  This file connects the two for the
**block-correlated** model of `docs/client_level_rate.md` (model (ii)): each party draws a
single super-record and all of its records equal it.  The whole statement is a
reduction, with no new probability computation:

* `rep part S` repeats a super-dataset `S` of `m` entries according to the partition
  `part : Fin n → Fin m` (record `i` gets the super-record of its party);
* a neighbouring change of super-datasets changes only the block of one party, so
  `rep` maps record-neighbours to client-neighbours (`clientNeighbouring_rep`), and
  `IsClientDP A ε` gives `IsDP (A ∘ rep) ε` (`isDP_comp_rep`);
* instantiating the two existing explicit minimax theorems with `A ∘ rep` and `n := m`
  gives the client-level bounds `T/(8 ε m)` and `(3/40)√(T/m)`;
* the **party-granularity coupling lemma**
  `IsClientDP.expect_diff_le_coupling`: the expectation shift is at most `M ε` times
  the expected number of parties whose block differs (pure forms:
  `IsClientDP.prob_le_of_partyCount`, `IsClientDP.expect_diff_le_partyCount`, with
  `partyDiffCount` the party-level analogue of `diffCount`);
* the **exact expected party count** `expect_partyDiffCount_coupled`:
  `E[D_part] = m (1 - (1 - γ/T)^b)` for equal blocks of `b`, via the block product
  identity `expect_sampleDist_prod` (the multi-coordinate generalization of
  `expect_sampleDist_apply`), together with the general and saturating minimax
  theorems `vqc_client_private_iid_minimax_general` / `..._saturating`;
* the **client-level approximate-DP layer**: `IsClientApproxDP` and the approximate
  coupling `IsClientApproxDP.expect_diff_le_coupling` (shift at most
  `M (e^ε - 1 + δ)` times the expected party count, with `δ` accumulating
  linearly rather than as `e^{kε} δ`), and the approximate minimax corollaries
  `vqc_client_approxDP_iid_minimax_explicit` / `..._two_sided_minimax`;
* the **client-level mechanism**: `isClientDP_expMech`, the client sensitivity
  `empRisk_clientSensitivity` (`b/n`), `isClientDP_privateERM` and
  `clientERM_excess_empRisk`.

The i.i.d.-records-within-parties model (model (i)) still needs the exact computation
of `E[D_part] = m (1 - (1 - γ/T)^b)` under the per-record coupling, which is not
proved here.
-/

namespace QML

open Finset DP FinDist

section Client

variable {Z Ω : Type*} [Fintype Ω] {n m : ℕ}

/-- Repeat a super-dataset of `m` entries along the partition `part`: record `i` of the
repeated dataset is the super-record of the party that `i` belongs to. -/
def rep (part : Fin n → Fin m) (S : Fin m → Z) : Fin n → Z := fun i => S (part i)

/-- A record-level neighbouring change of the super-dataset is a client-level
neighbouring change of the repeated dataset: only the block of the changed party differs. -/
lemma clientNeighbouring_rep {part : Fin n → Fin m} {S S' : Fin m → Z}
    (h : Neighbouring S S') : ClientNeighbouring part (rep part S) (rep part S') := by
  obtain ⟨i₀, hi₀⟩ := h
  exact ⟨i₀, fun i hi => by
    have hne : part i ≠ i₀ := hi
    simpa only [rep] using hi₀ (part i) hne⟩

/-- Record-level privacy of the repeated learner, inherited from client-level privacy of
the original one. -/
lemma isDP_comp_rep {part : Fin n → Fin m} {A : (Fin n → Z) → FinDist Ω} {ε : ℝ}
    (hA : IsClientDP part A ε) : IsDP (fun S => A (rep part S)) ε :=
  fun _ _ hnb o => hA _ _ (clientNeighbouring_rep hnb) o

end Client

namespace DP

section PartyCoupling

variable {Z Ω : Type*} [Fintype Ω] [DecidableEq Z] {n m : ℕ}

/-- The number of parties whose block differs between two data sets: the party-granularity
analogue of `diffCount`. -/
def partyDiffCount (part : Fin n → Fin m) (S S' : Fin n → Z) : ℕ :=
  (Finset.univ.filter fun j : Fin m => ∃ i, part i = j ∧ S i ≠ S' i).card

/-- **Group privacy over parties.**  If two data sets agree outside a set `D` of parties, a
client-level `ε`-DP mechanism changes its output probabilities by at most
`exp (D.card * ε)`.  Mirrors `IsDP.group_finset`, with one party's block as the unit. -/
theorem IsClientDP.prob_le_of_partyCount {part : Fin n → Fin m}
    {A : (Fin n → Z) → FinDist Ω} {ε : ℝ} (hA : IsClientDP part A ε) (hε : 0 ≤ ε) :
    ∀ (D : Finset (Fin m)) (S S' : Fin n → Z), (∀ i, part i ∉ D → S i = S' i) →
      ∀ o, (A S).prob o ≤ Real.exp (D.card * ε) * (A S').prob o := by
  classical
  intro D
  induction D using Finset.induction with
  | empty =>
      intro S S' hagree o
      have hSS : S = S' := funext fun i => hagree i (by simp)
      subst hSS
      simp
  | insert j₀ D hj₀ ih =>
      intro S S' hagree o
      set S'' : Fin n → Z := fun i => if part i = j₀ then S' i else S i with hS''
      have hcn : ClientNeighbouring part S S'' := by
        refine ⟨j₀, fun i hi => ?_⟩
        rw [hS'']
        simp [hi]
      have hagree'' : ∀ i, part i ∉ D → S'' i = S' i := by
        intro i hi
        by_cases hpart : part i = j₀
        · rw [hS'']; simp [hpart]
        · rw [hS'']; simp [hpart]
          exact hagree i (by simp [hpart, hi])
      have h1 : (A S).prob o ≤ Real.exp ε * (A S'').prob o := hA S S'' hcn o
      have h2 : (A S'').prob o ≤ Real.exp (D.card * ε) * (A S').prob o := ih S'' S' hagree'' o
      have hcard : ((insert j₀ D).card : ℝ) * ε = ε + D.card * ε := by
        rw [Finset.card_insert_of_notMem hj₀]
        push_cast
        ring
      calc (A S).prob o ≤ Real.exp ε * (A S'').prob o := h1
        _ ≤ Real.exp ε * (Real.exp (D.card * ε) * (A S').prob o) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = Real.exp ((insert j₀ D).card * ε) * (A S').prob o := by
            rw [hcard, Real.exp_add]
            ring

/-- **Group privacy for bounded test functions, over parties.**  For a client-level
`ε`-DP mechanism and a `[0,M]`-valued test function, two data sets whose blocks differ in at
most `k` parties give expectations differing by at most `M k ε`.  Mirrors
`IsDP.expect_diff_le_of_diffCount`. -/
lemma IsClientDP.expect_diff_le_partyCount {part : Fin n → Fin m}
    {A : (Fin n → Z) → FinDist Ω} {ε : ℝ} (hA : IsClientDP part A ε) (hε : 0 ≤ ε)
    {k : ℕ} {S S' : Fin n → Z} (hd : partyDiffCount part S S' ≤ k)
    {f : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf0 : ∀ o, 0 ≤ f o) (hfM : ∀ o, f o ≤ M) :
    (A S).expect f - (A S').expect f ≤ M * (k * ε) := by
  classical
  set D : Finset (Fin m) := Finset.univ.filter (fun j => ∃ i, part i = j ∧ S i ≠ S' i) with hD
  have hDcard : D.card = partyDiffCount part S S' := by rw [hD, partyDiffCount]
  have hagree : ∀ i, part i ∉ D → S i = S' i := by
    intro i hi
    by_contra hne
    exact hi (by
      rw [hD]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, rfl, hne⟩)
  have hgrp : ∀ o, (A S).prob o ≤ Real.exp ((k : ℝ) * ε) * (A S').prob o := by
    intro o
    have h := hA.prob_le_of_partyCount hε D S S' hagree o
    have hcard : (D.card : ℝ) * ε ≤ (k : ℝ) * ε := by
      rw [hDcard]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hε
    calc (A S).prob o ≤ Real.exp (D.card * ε) * (A S').prob o := h
      _ ≤ Real.exp ((k : ℝ) * ε) * (A S').prob o :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hcard) ((A S').prob_nonneg o)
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

/-- **Client-level group privacy under a coupling.**  If `C` is any distribution on a common
randomness space and `X`, `Y` read two data sets off it, then for a client-level `ε`-DP
mechanism and a `[0,M]`-valued test function the two averaged expectations differ by at most
`M ε` times the *expected* number of parties whose block differs.  This is the
party-granularity analogue of `IsDP.expect_diff_le_coupling`, and it is the tool needed to
pass from a coupling of records to a coupling of parties in the i.i.d. model. -/
lemma IsClientDP.expect_diff_le_coupling {Γ : Type*} [Fintype Γ] {part : Fin n → Fin m}
    {A : (Fin n → Z) → FinDist Ω} {ε : ℝ} (hA : IsClientDP part A ε) (hε : 0 ≤ ε)
    (C : FinDist Γ) (X Y : Γ → Fin n → Z) {f : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf0 : ∀ o, 0 ≤ f o) (hfM : ∀ o, f o ≤ M) :
    C.expect (fun g => (A (X g)).expect f) - C.expect (fun g => (A (Y g)).expect f)
      ≤ M * ε * C.expect (fun g => (partyDiffCount part (X g) (Y g) : ℝ)) := by
  rw [← FinDist.expect_sub]
  calc C.expect (fun g => (A (X g)).expect f - (A (Y g)).expect f)
      ≤ C.expect (fun g => M * ε * (partyDiffCount part (X g) (Y g) : ℝ)) := by
        refine C.expect_mono fun g => ?_
        calc (A (X g)).expect f - (A (Y g)).expect f
            ≤ M * ((partyDiffCount part (X g) (Y g) : ℝ) * ε) :=
              hA.expect_diff_le_partyCount hε (k := partyDiffCount part (X g) (Y g))
                le_rfl hM hf0 hfM
          _ = M * ε * (partyDiffCount part (X g) (Y g) : ℝ) := by ring
    _ = M * ε * C.expect (fun g => (partyDiffCount part (X g) (Y g) : ℝ)) :=
        C.expect_const_mul _ _

end PartyCoupling

section ExactPartyCount

/-- Splitting a product over `univ` by membership in a finite set. -/
lemma prod_ite_mem {ι κ : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid κ]
    (B : Finset ι) (a b : ι → κ) :
    (∏ i, if i ∈ B then a i else b i) = (∏ i ∈ B, a i) * (∏ i ∈ Bᶜ, b i) := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ) (fun i => i ∈ B)
    (fun i => if i ∈ B then a i else b i)]
  congr 1
  · refine Finset.prod_congr ?_ fun i hi => ?_
    · ext i
      simp
    · rw [if_pos hi]
  · refine Finset.prod_congr ?_ fun i hi => ?_
    · ext i
      simp [Finset.mem_compl]
    · rw [if_neg (by simpa [Finset.mem_compl] using hi)]

/-- A sum over all functions of a product of coordinate factors factorizes. -/
lemma sum_univ_pi {R : Type*} [Fintype R] [DecidableEq R] {n : ℕ} (φ : Fin n → R → ℝ) :
    (∑ u : Fin n → R, ∏ i, φ i (u i)) = ∏ i, ∑ r, φ i r := by
  classical
  rw [Finset.prod_univ_sum]
  rw [Fintype.piFinset_univ]

/-- **Product over a block of i.i.d. coordinates.**  For a finite alphabet, a distribution on
it and any real function, the expectation over an i.i.d. sample of the product of the function
over a set of coordinates is the product of the expectations. Generalizes
`expect_sampleDist_apply` from one coordinate to a block. -/
lemma expect_sampleDist_prod {R : Type*} [Fintype R] [DecidableEq R] (ρ : FinDist R) {n : ℕ}
    (B : Finset (Fin n)) (h : R → ℝ) :
    (sampleDist ρ n).expect (fun u => ∏ i ∈ B, h (u i)) = ∏ _i ∈ B, ρ.expect h := by
  classical
  have hpt : ∀ u : Fin n → R,
      (sampleDist ρ n).prob u * (∏ i ∈ B, h (u i))
        = (∏ i ∈ B, ρ.prob (u i) * h (u i)) * (∏ i ∈ Bᶜ, ρ.prob (u i)) := by
    intro u
    show (∏ i, ρ.prob (u i)) * (∏ i ∈ B, h (u i)) = _
    rw [← Finset.prod_mul_prod_compl B (fun i => ρ.prob (u i))]
    rw [Finset.prod_mul_distrib]
    ring
  calc (sampleDist ρ n).expect (fun u => ∏ i ∈ B, h (u i))
      = ∑ u : Fin n → R, (∏ i ∈ B, ρ.prob (u i) * h (u i)) * (∏ i ∈ Bᶜ, ρ.prob (u i)) := by
        rw [FinDist.expect]
        exact Finset.sum_congr rfl fun u _ => hpt u
    _ = ∑ u : Fin n → R, ∏ i, (if i ∈ B then ρ.prob (u i) * h (u i) else ρ.prob (u i)) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [prod_ite_mem]
    _ = ∏ i, ∑ r, (if i ∈ B then ρ.prob r * h r else ρ.prob r) :=
        sum_univ_pi (φ := fun i r => if i ∈ B then ρ.prob r * h r else ρ.prob r)
    _ = ∏ _i ∈ B, ρ.expect h := by
        have hfac : ∀ i, (∑ r, (if i ∈ B then ρ.prob r * h r else ρ.prob r))
            = if i ∈ B then ρ.expect h else 1 := by
          intro i
          by_cases hi : i ∈ B
          · simp only [if_pos hi]
            rfl
          · simp only [if_neg hi]
            exact ρ.prob_sum
        rw [Finset.prod_congr rfl fun i _ => hfac i]
        have h1 : (∏ i, (if i ∈ B then ρ.expect h else 1))
            = ∏ i ∈ B, (if i ∈ B then ρ.expect h else 1) := by
          rw [Finset.prod_subset (Finset.subset_univ B)]
          intro x _ hx
          rw [if_neg hx]
        rw [h1]
        exact Finset.prod_congr rfl fun i hi => by rw [if_pos hi]

variable {T : ℕ} [NeZero T] {γ : ℝ} {part : Fin n → Fin m} {b : ℕ}

/-- **The exact expected number of differing parties.**  Under the common-randomness coupling
of two hard distributions differing in one hidden bit, with equal blocks of `b` records, the
expected number of parties whose block differs is `m (1 - (1 - γ/T)^b)`: each of a party's `b`
records disagrees with probability `γ/T`, independently, so the block avoids disagreement
with probability `(1-γ/T)^b`. -/
lemma expect_partyDiffCount_coupled (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : Fin T)
    (w : Fin T → Bool) (hb : ∀ j : Fin m,
      (Finset.univ.filter fun i => part i = j).card = b) :
    (sampleDist (noiseDist T γ hγ0 hγ1) n).expect
      (fun u => (partyDiffCount part (fun i => encode w (u i))
        (fun i => encode (flipPat k w) (u i)) : ℝ))
    = (m : ℝ) * (1 - (1 - γ / T) ^ b) := by
  classical
  set h : Fin T × Bool × Bool → ℝ :=
    fun r => if encode w r = encode (flipPat k w) r then 0 else 1 with hh
  set h' : Fin T × Bool × Bool → ℝ := fun r => 1 - h r with hh'
  have hhexp : (noiseDist T γ hγ0 hγ1).expect h = γ / T := by
    rw [hh]
    exact expect_noiseDist_disagree hγ0 hγ1 k w
  have h'exp : (noiseDist T γ hγ0 hγ1).expect h' = 1 - γ / T := by
    rw [hh']
    rw [show (fun r => 1 - h r) = fun r => (fun _ => (1 : ℝ)) r - h r from rfl,
      FinDist.expect_sub, FinDist.expect_const, hhexp]
  have h01 : ∀ r, h r = 0 ∨ h r = 1 := by
    intro r
    rw [hh]
    by_cases hc : encode w r = encode (flipPat k w) r <;> simp [hc]
  have hblock : ∀ j : Fin m,
      (sampleDist (noiseDist T γ hγ0 hγ1) n).expect
        (fun u => ∏ i ∈ Finset.univ.filter (fun i => part i = j), h' (u i))
      = (1 - γ / T) ^ b := by
    intro j
    rw [expect_sampleDist_prod]
    rw [Finset.prod_congr rfl (fun i _ => h'exp), Finset.prod_const, hb j]
  have hind : ∀ (u : Fin n → (Fin T × Bool × Bool)) (j : Fin m),
      (if (∃ i, part i = j ∧ encode w (u i) ≠ encode (flipPat k w) (u i))
        then (1 : ℝ) else 0)
      = 1 - ∏ i ∈ Finset.univ.filter (fun i => part i = j), h' (u i) := by
    intro u j
    by_cases hex : ∃ i, part i = j ∧ encode w (u i) ≠ encode (flipPat k w) (u i)
    · rw [if_pos hex]
      obtain ⟨i₀, hi₀, hne⟩ := hex
      have hmem : i₀ ∈ Finset.univ.filter (fun i => part i = j) := by simp [hi₀]
      have h1 : h (u i₀) = 1 := by rw [hh]; simp [hne]
      have hzero : (∏ i ∈ Finset.univ.filter (fun i => part i = j), h' (u i)) = 0 := by
        rw [← Finset.prod_erase_mul _ (fun i => h' (u i)) hmem, hh']
        simp [h1]
      rw [hzero]
      ring
    · rw [if_neg hex]
      have hone : (∏ i ∈ Finset.univ.filter (fun i => part i = j), h' (u i)) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hz : h (u i) = 0 := by
          rcases h01 (u i) with h0 | h1
          · exact h0
          · exfalso
            apply hex
            refine ⟨i, hi, ?_⟩
            intro heq
            have h0 : h (u i) = 0 := by
              rw [hh]
              simp [heq]
            linarith
        rw [hh']
        simp [hz]
      rw [hone]
      ring
  have hdecomp : ∀ u : Fin n → (Fin T × Bool × Bool),
      (partyDiffCount part (fun i => encode w (u i))
        (fun i => encode (flipPat k w) (u i)) : ℝ)
      = ∑ j : Fin m,
          (1 - ∏ i ∈ Finset.univ.filter (fun i => part i = j), h' (u i)) := by
    intro u
    rw [partyDiffCount, Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one]
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => hind u j
  simp only [hdecomp]
  rw [FinDist.expect_finset_sum]
  calc ∑ j : Fin m, (sampleDist (noiseDist T γ hγ0 hγ1) n).expect
        (fun u => 1 - ∏ i ∈ Finset.univ.filter (fun i => part i = j), h' (u i))
      = ∑ j : Fin m, (1 - (1 - γ / T) ^ b) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsub : (fun u : Fin n → (Fin T × Bool × Bool) =>
            1 - ∏ i ∈ Finset.univ.filter (fun i => part i = j), h' (u i))
            = fun u : Fin n → (Fin T × Bool × Bool) => (fun _ => (1 : ℝ)) u
              - (fun u : Fin n → (Fin T × Bool × Bool) =>
                  ∏ i ∈ Finset.univ.filter (fun i => part i = j), h' (u i)) u := rfl
        rw [hsub]
        rw [FinDist.expect_sub, FinDist.expect_const]
        rw [hblock j]
    _ = (m : ℝ) * (1 - (1 - γ / T) ^ b) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end ExactPartyCount

section ApproxClient

variable {Z Ω : Type*} [Fintype Ω] [DecidableEq Z] {n m : ℕ}

/-- **Client-level `(ε, δ)`-differential privacy**, expectation form (mirrors `IsApproxDP`). -/
def IsClientApproxDP (part : Fin n → Fin m) (A : (Fin n → Z) → FinDist Ω) (ε δ : ℝ) : Prop :=
  ∀ S S' : Fin n → Z, ClientNeighbouring part S S' → ∀ f : Ω → ℝ, (∀ o, 0 ≤ f o) →
    (∀ o, f o ≤ 1) → (A S).expect f ≤ Real.exp ε * (A S').expect f + δ

/-- Client-level approximate privacy implies record-level approximate privacy. -/
lemma IsClientApproxDP.isApproxDP {part : Fin n → Fin m} {A : (Fin n → Z) → FinDist Ω}
    {ε δ : ℝ} (hA : IsClientApproxDP part A ε δ) : IsApproxDP A ε δ :=
  fun S S' hnb f hf0 hf1 => hA S S' (Neighbouring.clientNeighbouring part hnb) f hf0 hf1

/-- **One client-neighbour step**, for a `[0, M]`-valued test function: the expectation moves by
at most `M (e^ε - 1 + δ)`. The `M δ` (not `e^{kε} δ`) is what keeps the hybrid below linear. -/
lemma IsClientApproxDP.expect_diff_le_client {part : Fin n → Fin m}
    {A : (Fin n → Z) → FinDist Ω} {ε δ : ℝ} (hA : IsClientApproxDP part A ε δ)
    (hε : 0 ≤ ε) {S S' : Fin n → Z} (h : ClientNeighbouring part S S') {f : Ω → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf0 : ∀ o, 0 ≤ f o) (hfM : ∀ o, f o ≤ M) :
    (A S).expect f - (A S').expect f ≤ M * (Real.exp ε - 1 + δ) := by
  have he1 : 0 ≤ Real.exp ε - 1 := by
    linarith [Real.one_le_exp hε]
  rcases eq_or_lt_of_le hM with hM0 | hMpos
  · subst hM0
    have hfz : ∀ o, f o = 0 := fun o => le_antisymm (hfM o) (hf0 o)
    have hf : f = fun _ => (0 : ℝ) := funext hfz
    simp only [hf, FinDist.expect_const, sub_self, zero_mul, le_refl]
  · have h1 := hA S S' h (fun o => f o / M)
      (fun o => div_nonneg (hf0 o) hMpos.le)
      (fun o => (div_le_one hMpos).2 (hfM o))
    have hsplit : ∀ q : FinDist Ω, q.expect (fun o => f o / M) = q.expect f / M := by
      intro q
      rw [show (fun o => f o / M) = fun o => (1 / M) * f o from
        funext fun o => by ring]
      rw [FinDist.expect_const_mul]
      ring
    rw [hsplit, hsplit] at h1
    have hmul : (A S).expect f ≤ Real.exp ε * (A S').expect f + M * δ := by
      have h2 := mul_le_mul_of_nonneg_right h1 hMpos.le
      field_simp at h2
      linarith
    have hle : (A S').expect f ≤ M := FinDist.expect_le_of_le _ hfM
    have h3 : (Real.exp ε - 1) * (A S').expect f ≤ (Real.exp ε - 1) * M :=
      mul_le_mul_of_nonneg_left hle he1
    nlinarith [hmul, h3]

/-- **Hybrid over differing parties**: if two data sets agree outside `D`, the expectation moves
by at most `|D| · M (e^ε - 1 + δ)`. The `δ` accumulates *linearly*, not as `e^{kε} δ`. -/
lemma IsClientApproxDP.expect_diff_le_partyCount_aux {part : Fin n → Fin m}
    {A : (Fin n → Z) → FinDist Ω} {ε δ M : ℝ} (hA : IsClientApproxDP part A ε δ)
    (hε : 0 ≤ ε) (hM : 0 ≤ M) :
    ∀ (D : Finset (Fin m)) (S S' : Fin n → Z), (∀ i, part i ∉ D → S i = S' i) →
      ∀ f : Ω → ℝ, (∀ o, 0 ≤ f o) → (∀ o, f o ≤ M) →
      (A S).expect f - (A S').expect f ≤ (D.card : ℝ) * (M * (Real.exp ε - 1 + δ)) := by
  intro D
  induction D using Finset.induction with
  | empty =>
      intro S S' hagree f hf0 hfM
      have hSS : S = S' := funext fun i => hagree i (by simp)
      subst hSS
      simp
  | insert j₀ D hj₀ ih =>
      intro S S' hagree f hf0 hfM
      set S'' : Fin n → Z := fun i => if part i = j₀ then S' i else S i with hS''
      have hcn : ClientNeighbouring part S S'' := by
        refine ⟨j₀, fun i hi => ?_⟩
        rw [hS'']
        simp [hi]
      have hagree'' : ∀ i, part i ∉ D → S'' i = S' i := by
        intro i hi
        by_cases hpart : part i = j₀
        · rw [hS'']
          simp [hpart]
        · rw [hS'']
          simp [hpart]
          exact hagree i (by simp [hpart, hi])
      have h1 := hA.expect_diff_le_client hε hcn hM hf0 hfM
      have h2 := ih S'' S' hagree'' f hf0 hfM
      have hcard : ((insert j₀ D).card : ℝ) * (M * (Real.exp ε - 1 + δ))
          = D.card * (M * (Real.exp ε - 1 + δ)) + M * (Real.exp ε - 1 + δ) := by
        rw [Finset.card_insert_of_notMem hj₀]
        push_cast
        ring
      linarith

/-- **Party count form**: the hybrid bound as a function of `partyDiffCount`. -/
lemma IsClientApproxDP.expect_diff_le_partyCount {part : Fin n → Fin m}
    {A : (Fin n → Z) → FinDist Ω} {ε δ : ℝ} (hA : IsClientApproxDP part A ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {k : ℕ} {S S' : Fin n → Z}
    (hd : partyDiffCount part S S' ≤ k) {f : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf0 : ∀ o, 0 ≤ f o) (hfM : ∀ o, f o ≤ M) :
    (A S).expect f - (A S').expect f ≤ (k : ℝ) * (M * (Real.exp ε - 1 + δ)) := by
  classical
  set D : Finset (Fin m) := Finset.univ.filter
    (fun j => ∃ i, part i = j ∧ S i ≠ S' i) with hD
  have hDcard : D.card = partyDiffCount part S S' := by
    rw [hD, partyDiffCount]
  have hagree : ∀ i, part i ∉ D → S i = S' i := by
    intro i hi
    by_contra hne
    exact hi (by
      rw [hD]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, rfl, hne⟩)
  have h := hA.expect_diff_le_partyCount_aux hε hM D S S' hagree f hf0 hfM
  have hcard : (D.card : ℝ) ≤ (k : ℝ) := by
    rw [hDcard]
    exact_mod_cast hd
  have hfac : 0 ≤ M * (Real.exp ε - 1 + δ) :=
    mul_nonneg hM (by linarith [Real.one_le_exp hε])
  have hmono : (D.card : ℝ) * (M * (Real.exp ε - 1 + δ))
      ≤ (k : ℝ) * (M * (Real.exp ε - 1 + δ)) :=
    mul_le_mul_of_nonneg_right hcard hfac
  linarith

/-- **Client-level approximate group privacy under a coupling**: the expectation shift is at
most `M (e^ε - 1 + δ)` times the expected number of parties whose block differs. This is the
approximate analogue of `IsClientDP.expect_diff_le_coupling`. -/
lemma IsClientApproxDP.expect_diff_le_coupling {Γ : Type*} [Fintype Γ] {part : Fin n → Fin m}
    {A : (Fin n → Z) → FinDist Ω} {ε δ : ℝ} (hA : IsClientApproxDP part A ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (C : FinDist Γ) (X Y : Γ → Fin n → Z) {f : Ω → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf0 : ∀ o, 0 ≤ f o) (hfM : ∀ o, f o ≤ M) :
    C.expect (fun g => (A (X g)).expect f) - C.expect (fun g => (A (Y g)).expect f)
      ≤ M * (Real.exp ε - 1 + δ) * C.expect (fun g => (partyDiffCount part (X g) (Y g) : ℝ)) := by
  rw [← FinDist.expect_sub]
  calc C.expect (fun g => (A (X g)).expect f - (A (Y g)).expect f)
      ≤ C.expect (fun g =>
          M * (Real.exp ε - 1 + δ) * (partyDiffCount part (X g) (Y g) : ℝ)) := by
        refine C.expect_mono fun g => ?_
        calc (A (X g)).expect f - (A (Y g)).expect f
            ≤ (partyDiffCount part (X g) (Y g) : ℝ) * (M * (Real.exp ε - 1 + δ)) :=
              hA.expect_diff_le_partyCount hε hδ le_rfl hM hf0 hfM
          _ = M * (Real.exp ε - 1 + δ) * (partyDiffCount part (X g) (Y g) : ℝ) := by ring
    _ = M * (Real.exp ε - 1 + δ)
          * C.expect (fun g => (partyDiffCount part (X g) (Y g) : ℝ)) :=
        FinDist.expect_const_mul _ _ _

end ApproxClient

section ClientMechanism

variable {Z Ω : Type*} [Fintype Ω] [Nonempty Ω] {n m : ℕ}

/-- **Client-level exponential mechanism.**  If changing one party's block changes the utility of
every output by at most `Δ`, the exponential mechanism is client-level `2 η Δ`-DP. The proof is
the record-level one (`isDP_expMech`) with the neighbouring relation replaced by its client
version. -/
theorem isClientDP_expMech (part : Fin n → Fin m) (u : (Fin n → Z) → Ω → ℝ) {η Δ : ℝ}
    (hη : 0 ≤ η)
    (hsens : ∀ S S' : Fin n → Z, ClientNeighbouring part S S' → ∀ o, |u S o - u S' o| ≤ Δ) :
    IsClientDP part (expMech u η) (2 * η * Δ) := by
  intro S S' hnb o
  have hZ : 0 < expMechNorm (u S) η := expMechNorm_pos _ _
  have hZ' : 0 < expMechNorm (u S') η := expMechNorm_pos _ _
  have hb := hsens S S' hnb
  have hnum : Real.exp (η * u S o) ≤ Real.exp (η * Δ) * Real.exp (η * u S' o) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h := abs_le.1 (hb o)
    nlinarith [h.1, h.2]
  have hden : Real.exp (-(η * Δ)) * expMechNorm (u S') η ≤ expMechNorm (u S) η := by
    unfold expMechNorm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun o' _ => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h := abs_le.1 (hb o')
    nlinarith [h.1, h.2]
  have hdenpos : 0 < Real.exp (-(η * Δ)) * expMechNorm (u S') η :=
    mul_pos (Real.exp_pos _) hZ'
  show Real.exp (η * u S o) / expMechNorm (u S) η ≤
    Real.exp (2 * η * Δ) * (Real.exp (η * u S' o) / expMechNorm (u S') η)
  calc Real.exp (η * u S o) / expMechNorm (u S) η
      ≤ (Real.exp (η * Δ) * Real.exp (η * u S' o)) / expMechNorm (u S) η := by gcongr
    _ ≤ (Real.exp (η * Δ) * Real.exp (η * u S' o)) /
          (Real.exp (-(η * Δ)) * expMechNorm (u S') η) := by
        gcongr
    _ = Real.exp (2 * η * Δ) * (Real.exp (η * u S' o) / expMechNorm (u S') η) := by
        rw [Real.exp_neg]
        field_simp
        rw [sq, ← Real.exp_add]
        ring_nf

/-- **Client-level sensitivity of the empirical risk.**  Changing one party's block of at most
`b` records changes the empirical risk of a `[0,1]`-valued loss by at most `b / n`. -/
lemma empRisk_clientSensitivity {part : Fin n → Fin m} {g : Z → ℝ} (hg : UnitLoss g)
    {S S' : Fin n → Z} (h : ClientNeighbouring part S S') {b : ℕ}
    (hb : ∀ j, (Finset.univ.filter fun i => part i = j).card ≤ b) :
    |empRisk S g - empRisk S' g| ≤ b / n := by
  obtain ⟨j₀, hj₀⟩ := h
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [empRisk]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : ∑ i, (g (S i) - g (S' i))
      = ∑ i ∈ Finset.univ.filter (fun i => part i = j₀), (g (S i) - g (S' i)) := by
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [hj₀ i hi, sub_self]).symm
  have heq : empRisk S g - empRisk S' g
      = (n : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i => part i = j₀), (g (S i) - g (S' i)) := by
    rw [empRisk, empRisk, ← mul_sub, ← Finset.sum_sub_distrib, hsum]
  rw [heq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  have hbnd : |∑ i ∈ Finset.univ.filter (fun i => part i = j₀), (g (S i) - g (S' i))| ≤ b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Finset.univ.filter (fun i => part i = j₀), |g (S i) - g (S' i)|
        ≤ ∑ _i ∈ Finset.univ.filter (fun i => part i = j₀), (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_le]
          constructor <;>
            [linarith [(hg (S i)).1, (hg (S' i)).2];
             linarith [(hg (S i)).2, (hg (S' i)).1]]
      _ = ((Finset.univ.filter (fun i => part i = j₀)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ b := by exact_mod_cast hb j₀
  calc (n : ℝ)⁻¹ * |∑ i ∈ Finset.univ.filter (fun i => part i = j₀), (g (S i) - g (S' i))|
      ≤ (n : ℝ)⁻¹ * b := mul_le_mul_of_nonneg_left hbnd (by positivity)
    _ = b / n := by rw [div_eq_inv_mul]

/-- **The client-level private ERM is client-level `ε`-DP**: with inverse temperature
`ε n / (2 b)` and blocks of at most `b` records, the exponential mechanism over the parameter
grid is client-level `ε`-DP. -/
theorem isClientDP_privateERM {T : ℕ} (ℓ : (Fin T → ℝ) → Z → ℝ) (hℓ : ∀ θ, UnitLoss (ℓ θ))
    (B : ℝ) (m : ℕ) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) {part : Fin n → Fin m} {b : ℕ}
    (hb0 : 0 < b) (hb : ∀ j, (Finset.univ.filter fun i => part i = j).card ≤ b) :
    IsClientDP part (expMech (fun S j => -empRisk S (ℓ (gridParam T B m j)))
      (ε * n / (2 * b))) ε := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb0' : (0 : ℝ) < b := by exact_mod_cast hb0
  have hsens : ∀ S S' : Fin n → Z, ClientNeighbouring part S S' →
      ∀ j : Fin T → Fin (2 * m + 1),
        |(-empRisk S (ℓ (gridParam T B m j))) - (-empRisk S' (ℓ (gridParam T B m j)))|
          ≤ b / n := by
    intro S S' h j
    rw [show (-empRisk S (ℓ (gridParam T B m j))) - (-empRisk S' (ℓ (gridParam T B m j)))
        = -(empRisk S (ℓ (gridParam T B m j)) - empRisk S' (ℓ (gridParam T B m j))) by ring,
      abs_neg]
    exact empRisk_clientSensitivity (hℓ _) h hb
  have h := isClientDP_expMech (Ω := Fin T → Fin (2 * m + 1)) part
    (fun S j => -empRisk S (ℓ (gridParam T B m j))) (η := ε * n / (2 * b)) (Δ := b / n)
    (by positivity) hsens
  rwa [show 2 * (ε * n / (2 * b)) * (b / n) = ε by
    field_simp] at h

/-- **Excess empirical risk at the client level**: the privacy term is
`2 b log((2m+1)^T/β)/(ε n)`, i.e. `2 log(...)/(ε m)` when blocks are `n/m`. Same exponential
mechanism as `privateERM_excess_empRisk`, with the client inverse temperature. -/
theorem clientERM_excess_empRisk {T : ℕ} (ℓ : (Fin T → ℝ) → Z → ℝ)
    (hℓ : ∀ θ, UnitLoss (ℓ θ)) (B : ℝ) (m : ℕ) {n : ℕ} (hn : 0 < n) {ε β : ℝ} (hε : 0 < ε)
    (hβ : 0 < β) (hβ1 : β ≤ 1) {part : Fin n → Fin m} {b : ℕ} (hb0 : 0 < b) (S : Fin n → Z)
    (j₀ : Fin T → Fin (2 * m + 1)) :
    (expMech (fun S j => -empRisk S (ℓ (gridParam T B m j))) (ε * n / (2 * b)) S).expect
        (fun j => empRisk S (ℓ (gridParam T B m j)))
      ≤ empRisk S (ℓ (gridParam T B m j₀))
        + 2 * b * Real.log (((2 * m + 1) ^ T : ℕ) / β) / (ε * n) + β := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb0' : (0 : ℝ) < b := by exact_mod_cast hb0
  set N : ℝ := (((2 * m + 1) ^ T : ℕ) : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by
    rw [hN]
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hlog : 0 ≤ Real.log (N / β) := Real.log_nonneg (by rw [le_div_iff₀ hβ]; linarith)
  set s : ℝ := 2 * b * Real.log (N / β) / (ε * n) with hs
  have hs0 : 0 ≤ s := by
    rw [hs]
    positivity
  have hcard : (Fintype.card (Fin T → Fin (2 * m + 1)) : ℝ) = N := by
    rw [card_gridIndex, hN]
  have hη : (0 : ℝ) ≤ ε * n / (2 * b) := by positivity
  have hexp : (Fintype.card (Fin T → Fin (2 * m + 1)) : ℝ)
      * Real.exp (-((ε * n / (2 * b)) * s)) = β := by
    rw [hcard]
    have hlogeq : (ε * n / (2 * b)) * s = Real.log (N / β) := by
      rw [hs]
      field_simp
    rw [hlogeq, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    field_simp
  have h := expMech_expect_le (Ω := Fin T → Fin (2 * m + 1))
    (fun S j => -empRisk S (ℓ (gridParam T B m j))) hη S
    (fun j => empRisk S (ℓ (gridParam T B m j)))
    (fun j => empRisk_nonneg S (hℓ _)) (fun j => empRisk_le_one S (hℓ _))
    (fun j => rfl) j₀ hs0
  rw [hexp] at h
  exact h

end ClientMechanism

end DP

section Minimax

variable {T n m : ℕ} [NeZero T] {Ω : Type*} [Fintype Ω]

/-- **Client-level private minimax lower bound** in the block-correlated model: if every
party's records equal one super-record drawn from the hard distribution, then every
client-level `ε`-differentially private learner suffers, on some hidden pattern, expected
excess population risk at least `T/(8 ε m)`.

This is `vqc_private_iid_minimax_explicit` applied to the super-records through the
repetition map, so the sample appearing in the expectation is `m` i.i.d. hard
super-records, repeated inside each party by `rep part`. -/
theorem vqc_client_private_iid_minimax_explicit {ε : ℝ} (hε : 0 < ε) (hm : 0 < m)
    (hTm : (T : ℝ) ≤ 2 * ε * m) (part : Fin n → Fin m)
    (A : (Fin n → (Fin T × Bool)) → FinDist Ω) (hA : IsClientDP part A ε)
    (dec : Ω → Fin T → ℝ) :
    ∃ (w : Fin T → Bool) (hγ0 : (0 : ℝ) ≤ T / (2 * ε * m))
      (hγ1 : (T : ℝ) / (2 * ε * m) ≤ 1),
      (T : ℝ) / (8 * ε * m)
        ≤ (sampleDist (hardDist T (T / (2 * ε * m)) hγ0 hγ1 w) m).expect
            (fun S => (A (rep part S)).expect
              (fun o => (hardDist T (T / (2 * ε * m)) hγ0 hγ1 w).expect (qubitLoss T (dec o))))
          - (1 - (T : ℝ) / (2 * ε * m)) / 2 :=
  vqc_private_iid_minimax_explicit (T := T) (n := m) hε hm hTm
    (fun S => A (rep part S)) (isDP_comp_rep hA) dec

/-- **Client-level statistical minimax lower bound** in the same model: for every learner,
private or not, some hidden pattern forces `(3/40)√(T/m)`.

This is `vqc_statistical_iid_minimax_explicit` applied to the super-records. -/
theorem vqc_client_statistical_iid_minimax_explicit (hm : 0 < m) (hTm : (T : ℝ) ≤ 4 * m)
    (part : Fin n → Fin m) (A : (Fin n → (Fin T × Bool)) → FinDist Ω) (dec : Ω → Fin T → ℝ) :
    ∃ (w : Fin T → Bool) (hγ0 : (0 : ℝ) ≤ Real.sqrt (T / m) / 4)
      (hγ1 : Real.sqrt ((T : ℝ) / m) / 4 ≤ 1),
      (3 / 40) * Real.sqrt ((T : ℝ) / m)
        ≤ (sampleDist (hardDist T (Real.sqrt (T / m) / 4) hγ0 hγ1 w) m).expect
            (fun S => (A (rep part S)).expect
              (fun o => (hardDist T (Real.sqrt (T / m) / 4) hγ0 hγ1 w).expect
                (qubitLoss T (dec o))))
          - (1 - Real.sqrt ((T : ℝ) / m) / 4) / 2 :=
  vqc_statistical_iid_minimax_explicit (T := T) (n := m) hm hTm
    (fun S => A (rep part S)) dec

/-- **Client-level minimax, general form with the party count.**  For every client-level
`ε`-DP learner and every decoding, some hidden pattern forces expected excess population risk
at least `(γ/2)(1 - ε m)`.

The proof is the Assouad argument of `vqc_private_iid_minimax` with the record coupling
replaced by the party coupling (`IsClientDP.expect_diff_le_coupling`) and the expected number
of differing parties bounded by the trivial maximum `m` (one party per block). -/
theorem vqc_client_private_iid_minimax_general {γ ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hε : 0 ≤ ε) (part : Fin n → Fin m)
    (A : (Fin n → (Fin T × Bool)) → FinDist Ω) (hA : IsClientDP part A ε)
    (dec : Ω → Fin T → ℝ) :
    ∃ w : Fin T → Bool,
      (γ / 2) * (1 - ε * m)
        ≤ (sampleDist (hardDist T γ hγ0 hγ1 w) n).expect
            (fun S => (A S).expect
              (fun o => (hardDist T γ hγ0 hγ1 w).expect (qubitLoss T (dec o))))
          - (1 - γ) / 2 := by
  classical
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  have hTne : (T : ℝ) ≠ 0 := ne_of_gt hT
  set C : FinDist (Fin n → (Fin T × Bool × Bool)) := sampleDist (noiseDist T γ hγ0 hγ1) n with hC
  set a : (Fin T → Bool) → Fin T → ℝ := fun v k =>
    (sampleDist (hardDist T γ hγ0 hγ1 v) n).expect
      (fun S => (A S).expect (fun o => coordCost T γ (dec o) (v k) k)) with ha
  have hconv : ∀ (v : Fin T → Bool) (g : Ω → ℝ),
      (sampleDist (hardDist T γ hγ0 hγ1 v) n).expect (fun S => (A S).expect g)
        = C.expect (fun u => (A (fun i => encode v (u i))).expect g) := by
    intro v g
    rw [hC, hardDist]
    exact DP.expect_sampleDist_map (noiseDist T γ hγ0 hγ1) (encode v) n
      (fun S => (A S).expect g)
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
  have hpair : ∀ (v : Fin T → Bool) (k : Fin T),
      (γ / T) * (1 - ε * m) ≤ a v k + a (flipPat k v) k := by
    intro v k
    set g : Ω → ℝ := fun o => coordCost T γ (dec o) (!(v k)) k with hg
    have hg0 : ∀ o, 0 ≤ g o := fun o => coordCost_nonneg hγ0 (dec o) (!(v k)) k
    have hgM : ∀ o, g o ≤ γ / T := fun o => coordCost_le hγ0 (dec o) (!(v k)) k
    have hMnn : (0 : ℝ) ≤ γ / T := by positivity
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
    have hcouple :
        (sampleDist (hardDist T γ hγ0 hγ1 v) n).expect (fun S => (A S).expect g)
          - (sampleDist (hardDist T γ hγ0 hγ1 (flipPat k v)) n).expect
              (fun S => (A S).expect g)
          ≤ (γ / T) * ε * (m : ℝ) := by
      rw [hconv v g, hconv (flipPat k v) g]
      have hcoup := hA.expect_diff_le_coupling hε C (fun u i => encode v (u i))
        (fun u i => encode (flipPat k v) (u i)) hMnn hg0 hgM
      have hdc : C.expect (fun u => (partyDiffCount part (fun i => encode v (u i))
          (fun i => encode (flipPat k v) (u i)) : ℝ)) ≤ (m : ℝ) := by
        rw [hC]
        calc (sampleDist (noiseDist T γ hγ0 hγ1) n).expect
              (fun u => (partyDiffCount part (fun i => encode v (u i))
                (fun i => encode (flipPat k v) (u i)) : ℝ))
            ≤ (sampleDist (noiseDist T γ hγ0 hγ1) n).expect (fun _ => (m : ℝ)) :=
              FinDist.expect_mono _ fun u => by
                have hle : partyDiffCount part (fun i => encode v (u i))
                    (fun i => encode (flipPat k v) (u i)) ≤ m := by
                  rw [partyDiffCount]
                  have hcard := Finset.card_le_card
                    (Finset.filter_subset (fun j : Fin m => ∃ i, part i = j
                      ∧ (fun i => encode v (u i)) i ≠ (fun i => encode (flipPat k v) (u i)) i)
                      Finset.univ)
                  simpa using hcard
                exact_mod_cast hle
          _ = (m : ℝ) := FinDist.expect_const _ _
      calc (sampleDist (noiseDist T γ hγ0 hγ1) n).expect
            (fun u => (A (fun i => encode v (u i))).expect g)
          - (sampleDist (noiseDist T γ hγ0 hγ1) n).expect
              (fun u => (A (fun i => encode (flipPat k v) (u i))).expect g)
          ≤ (γ / T) * ε * C.expect (fun u => (partyDiffCount part (fun i => encode v (u i))
              (fun i => encode (flipPat k v) (u i)) : ℝ)) := hcoup
        _ ≤ (γ / T) * ε * (m : ℝ) :=
            mul_le_mul_of_nonneg_left hdc (mul_nonneg hMnn hε)
    have hflip : a (flipPat k v) k
        = (sampleDist (hardDist T γ hγ0 hγ1 (flipPat k v)) n).expect
            (fun S => (A S).expect g) := by
      rw [ha, hg]
      simp
    rw [hflip]
    have harith : (γ / T) * ε * (m : ℝ) = (γ / T) * (ε * m) := by ring
    rw [harith] at hcouple
    have hmul : (γ / T) * (1 - ε * m) = γ / T - (γ / T) * (ε * m) := by ring
    rw [hmul]
    linarith
  obtain ⟨w, hw⟩ := exists_pattern_sum_ge a ((γ / T) * (1 - ε * m)) hpair
  refine ⟨w, ?_⟩
  rw [hexcess w]
  calc (γ / 2) * (1 - ε * m)
      = (T : ℝ) * ((γ / T) * (1 - ε * m)) / 2 := by field_simp
    _ ≤ ∑ k, a w k := hw

/-- **Saturation of the client-level bound.**  At `γ = 1` (deterministic labels) client-level
privacy forces a constant excess risk `½(1 - ε m)`: unlike the record-level `T/(8 ε n)`, it does
not decay as the pooled sample grows at fixed party count.  With `b` records per party and
`b ≳ T` this is the regime in which the exact party count `E[D_part] = m(1-(1-γ/T)^b)` is
close to its maximum `m`. -/
theorem vqc_client_private_iid_minimax_saturating {ε : ℝ} (hε : 0 ≤ ε)
    (part : Fin n → Fin m) (A : (Fin n → (Fin T × Bool)) → FinDist Ω)
    (hA : IsClientDP part A ε) (dec : Ω → Fin T → ℝ) :
    ∃ w : Fin T → Bool,
      (1 / 2) * (1 - ε * m)
        ≤ (sampleDist (hardDist T 1 zero_le_one le_rfl w) n).expect
            (fun S => (A S).expect
              (fun o => (hardDist T 1 zero_le_one le_rfl w).expect (qubitLoss T (dec o))))
          - (1 - 1) / 2 :=
  vqc_client_private_iid_minimax_general (γ := 1) zero_le_one le_rfl hε part A hA dec

/-- The repeated learner inherits record-level approximate privacy from client-level
approximate privacy. -/
lemma isApproxDP_comp_rep {part : Fin n → Fin m} {A : (Fin n → Z) → FinDist Ω} {ε δ : ℝ}
    (hA : IsClientApproxDP part A ε δ) : IsApproxDP (fun S => A (rep part S)) ε δ :=
  fun _ _ hnb f hf0 hf1 => hA _ _ (clientNeighbouring_rep hnb) f hf0 hf1

/-- **Client-level approximate-DP private minimax bound** in the block-correlated model:
`T/(24 ε m)`, by reduction to `vqc_approxDP_iid_minimax_explicit` with `n := m`. -/
theorem vqc_client_approxDP_iid_minimax_explicit {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 ≤ δ) (hδε : δ ≤ ε) (hm : 0 < m) (hTm : (T : ℝ) ≤ 6 * ε * m)
    (part : Fin n → Fin m) (A : (Fin n → (Fin T × Bool)) → FinDist Ω)
    (hA : IsClientApproxDP part A ε δ) (dec : Ω → Fin T → ℝ) :
    ∃ (w : Fin T → Bool) (hγ0 : (0 : ℝ) ≤ T / (6 * ε * m))
      (hγ1 : (T : ℝ) / (6 * ε * m) ≤ 1),
      (T : ℝ) / (24 * ε * m)
        ≤ (sampleDist (hardDist T (T / (6 * ε * m)) hγ0 hγ1 w) m).expect
            (fun S => (A (rep part S)).expect
              (fun o => (hardDist T (T / (6 * ε * m)) hγ0 hγ1 w).expect (qubitLoss T (dec o))))
          - (1 - (T : ℝ) / (6 * ε * m)) / 2 :=
  vqc_approxDP_iid_minimax_explicit (T := T) (n := m) hε hε1 hδ0 hδε hm hTm
    (fun S => A (rep part S)) (isApproxDP_comp_rep hA) dec

/-- **Client-level approximate-DP two-sided bound** in the block-correlated model: one hard
family forces `½((3/40)√(T/m) + T/(24 ε m))`. -/
theorem vqc_client_approxDP_two_sided_minimax {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 ≤ δ) (hδε : δ ≤ ε) (hm : 0 < m) (hTm : (T : ℝ) ≤ 4 * m)
    (hTεm : (T : ℝ) ≤ 6 * ε * m)
    (part : Fin n → Fin m) (A : (Fin n → (Fin T × Bool)) → FinDist Ω)
    (hA : IsClientApproxDP part A ε δ) (dec : Ω → Fin T → ℝ) :
    ∃ (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (w : Fin T → Bool),
      (1 / 2) * ((3 / 40) * Real.sqrt ((T : ℝ) / m) + (T : ℝ) / (24 * ε * m))
        ≤ (sampleDist (hardDist T γ hγ0 hγ1 w) m).expect
            (fun S => (A (rep part S)).expect
              (fun o => (hardDist T γ hγ0 hγ1 w).expect (qubitLoss T (dec o))))
          - (1 - γ) / 2 :=
  vqc_approxDP_two_sided_minimax (T := T) (n := m) hε hε1 hδ0 hδε hm hTm hTεm
    (fun S => A (rep part S)) (isApproxDP_comp_rep hA) dec

end Minimax

end QML