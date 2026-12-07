import RequestProject.QML.Privacy

/-!
# Client-level differential privacy

Federated-learning reviewers expect the **client-level** (a.k.a. user-level) threat model as the
default: the adversary should not be able to tell whether a whole participating party was in the
federation, not merely whether one of its records was.  This is the model of McMahan–Ramage–
Talwar–Zhang and Geyer–Klein–Nabi (`RELATED_WORK.md` §2); the rest of this development is
record-level, which was gap #4 of the review.  This file supplies the client-level statements.

* `QML.DP.ClientNeighbouring`, `QML.DP.IsClientDP` — two data sets are client-neighbours if they
  agree outside the block of a single party; the corresponding privacy definition.
* `QML.DP.IsClientDP.isDP` — client-level privacy is *stronger*: it implies record-level privacy
  with the same `ε`.
* `QML.DP.IsDP.group_finset` — **group privacy**: an `ε`-DP mechanism is `kε`-DP against changes
  in `k` records.
* `QML.DP.IsDP.isClientDP` — hence a record-level `ε`-DP mechanism is client-level `bε`-DP when no
  party holds more than `b` records; this is the exact conversion factor, and the reason
  record-level statements are not automatically acceptable in federated venues.
* `QML.DP.isClientDP_pi_of_local` — **client-level parallel composition**: parties that read only
  their own block and are individually client-level `ε`-private compose to a client-level
  `ε`-private joint release; the budget still does not accumulate over parties.
* `QML.DP.clientDP_expected_generalization_le` — client-level privacy implies generalization, with
  the same `e^ε − 1` bound.
-/

namespace QML

namespace DP

open Finset

variable {Z Ω : Type*} [Fintype Ω] {n m : ℕ}

/-- Two data sets are **client-neighbours** for the partition `part` if they agree on every record
that does not belong to some single party `j`.  The party's whole block may change arbitrarily. -/
def ClientNeighbouring (part : Fin n → Fin m) (S S' : Fin n → Z) : Prop :=
  ∃ j, ∀ i, part i ≠ j → S i = S' i

lemma ClientNeighbouring.symm {part : Fin n → Fin m} {S S' : Fin n → Z}
    (h : ClientNeighbouring part S S') : ClientNeighbouring part S' S := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, fun i hi => (hj i hi).symm⟩

/-- A record-level neighbouring pair is in particular a client-level neighbouring pair. -/
lemma Neighbouring.clientNeighbouring (part : Fin n → Fin m) {S S' : Fin n → Z}
    (h : Neighbouring S S') : ClientNeighbouring part S S' := by
  obtain ⟨i₀, hi₀⟩ := h
  refine ⟨part i₀, fun i hi => hi₀ i ?_⟩
  rintro rfl
  exact hi rfl

/-- **Client-level differential privacy.** -/
def IsClientDP (part : Fin n → Fin m) (A : (Fin n → Z) → FinDist Ω) (ε : ℝ) : Prop :=
  ∀ S S' : Fin n → Z, ClientNeighbouring part S S' → ∀ o,
    (A S).prob o ≤ Real.exp ε * (A S').prob o

/-- Client-level privacy implies record-level privacy with the same parameter. -/
theorem IsClientDP.isDP {part : Fin n → Fin m} {A : (Fin n → Z) → FinDist Ω} {ε : ℝ}
    (h : IsClientDP part A ε) : IsDP A ε :=
  fun S S' hnb o => h S S' (Neighbouring.clientNeighbouring part hnb) o

/-- **Group privacy.**  If `S` and `S'` agree outside a set `D` of records, an `ε`-differentially
private mechanism changes its output probabilities by at most `exp (|D| ε)`. -/
theorem IsDP.group_finset {A : (Fin n → Z) → FinDist Ω} {ε : ℝ} (hA : IsDP A ε) :
    ∀ (D : Finset (Fin n)) (S S' : Fin n → Z), (∀ i, i ∉ D → S i = S' i) →
      ∀ o, (A S).prob o ≤ Real.exp (D.card * ε) * (A S').prob o := by
  classical
  intro D
  induction D using Finset.induction with
  | empty =>
      intro S S' hagree o
      have : S = S' := funext fun i => hagree i (by simp)
      subst this
      simp
  | insert i₀ D hi₀ ih =>
      intro S S' hagree o
      set S'' : Fin n → Z := Function.update S i₀ (S' i₀) with hS''
      have hnb : Neighbouring S S'' := by
        refine ⟨i₀, fun j hj => ?_⟩
        rw [hS'', Function.update_of_ne hj]
      have hagree'' : ∀ i, i ∉ D → S'' i = S' i := by
        intro i hi
        by_cases hii : i = i₀
        · subst hii; simp [hS'']
        · rw [hS'', Function.update_of_ne hii]
          exact hagree i (by simp [hii, hi])
      have h1 : (A S).prob o ≤ Real.exp ε * (A S'').prob o := hA S S'' hnb o
      have h2 : (A S'').prob o ≤ Real.exp (D.card * ε) * (A S').prob o := ih S'' S' hagree'' o
      have hcard : ((insert i₀ D).card : ℝ) * ε = ε + D.card * ε := by
        rw [Finset.card_insert_of_notMem hi₀]
        push_cast
        ring
      calc (A S).prob o ≤ Real.exp ε * (A S'').prob o := h1
        _ ≤ Real.exp ε * (Real.exp (D.card * ε) * (A S').prob o) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = Real.exp ((insert i₀ D).card * ε) * (A S').prob o := by
            rw [hcard, Real.exp_add]; ring

/-- **From record-level to client-level privacy.**  If no party holds more than `b` records, a
record-level `ε`-private mechanism is client-level `bε`-private.  The factor `b` is the honest
price of the stronger threat model. -/
theorem IsDP.isClientDP {A : (Fin n → Z) → FinDist Ω} {ε : ℝ} (hA : IsDP A ε) (hε : 0 ≤ ε)
    (part : Fin n → Fin m) {b : ℕ}
    (hb : ∀ j, (Finset.univ.filter fun i => part i = j).card ≤ b) :
    IsClientDP part A (b * ε) := by
  classical
  intro S S' hcn o
  obtain ⟨j, hj⟩ := hcn
  set D : Finset (Fin n) := Finset.univ.filter fun i => part i = j with hD
  have hagree : ∀ i, i ∉ D → S i = S' i := by
    intro i hi
    refine hj i ?_
    intro hcontra
    exact hi (by simp [hD, hcontra])
  have hgrp := hA.group_finset D S S' hagree o
  have hcard : (D.card : ℝ) * ε ≤ b * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hb j) hε
  calc (A S).prob o ≤ Real.exp (D.card * ε) * (A S').prob o := hgrp
    _ ≤ Real.exp (b * ε) * (A S').prob o :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hcard) ((A S').prob_nonneg o)

/-- **Client-level parallel composition.**  Each party reads only its own block and releases an
independently randomized message that is client-level `ε`-private; the joint release is
client-level `ε`-private. -/
theorem isClientDP_pi_of_local (part : Fin n → Fin m) {Ωs : Fin m → Type*}
    [∀ j, Fintype (Ωs j)] (A : ∀ j : Fin m, (Fin n → Z) → FinDist (Ωs j)) {ε : ℝ}
    (hloc : ∀ j, LocalTo part j (A j)) (hA : ∀ j, IsClientDP part (A j) ε) :
    IsClientDP part (fun S => FinDist.pi fun j => A j S) ε := by
  classical
  intro S S' hcn ω
  obtain ⟨j₀, hj₀⟩ := hcn
  have hfact : ∀ j, j ≠ j₀ → (A j S).prob (ω j) = (A j S').prob (ω j) := by
    intro j hj
    have : A j S = A j S' := by
      refine hloc j S S' fun i hi => ?_
      refine hj₀ i ?_
      rw [hi]
      exact hj
    rw [this]
  have hj₀le : (A j₀ S).prob (ω j₀) ≤ Real.exp ε * (A j₀ S').prob (ω j₀) :=
    hA j₀ S S' ⟨j₀, hj₀⟩ _
  simp only [FinDist.pi]
  rw [← Finset.prod_erase_mul Finset.univ (fun j => (A j S).prob (ω j)) (Finset.mem_univ j₀),
      ← Finset.prod_erase_mul Finset.univ (fun j => (A j S').prob (ω j)) (Finset.mem_univ j₀)]
  have hprod : ∏ j ∈ Finset.univ.erase j₀, (A j S).prob (ω j)
      = ∏ j ∈ Finset.univ.erase j₀, (A j S').prob (ω j) :=
    Finset.prod_congr rfl fun j hj => hfact j (Finset.ne_of_mem_erase hj)
  rw [hprod]
  have hnn : 0 ≤ ∏ j ∈ Finset.univ.erase j₀, (A j S').prob (ω j) :=
    Finset.prod_nonneg fun j _ => (A j S').prob_nonneg _
  calc (∏ j ∈ Finset.univ.erase j₀, (A j S').prob (ω j)) * (A j₀ S).prob (ω j₀)
      ≤ (∏ j ∈ Finset.univ.erase j₀, (A j S').prob (ω j)) *
          (Real.exp ε * (A j₀ S').prob (ω j₀)) := mul_le_mul_of_nonneg_left hj₀le hnn
    _ = Real.exp ε * ((∏ j ∈ Finset.univ.erase j₀, (A j S').prob (ω j)) *
          (A j₀ S').prob (ω j₀)) := by ring

/-- **Client-level privacy implies generalization.**  The expected generalization gap of a
client-level `ε`-private federated learner is at most `e^ε − 1`, exactly as in the record-level
statement — and under the stronger threat model. -/
theorem clientDP_expected_generalization_le [Fintype Z] {n : ℕ} (hn : 0 < n) (D : FinDist Z)
    (part : Fin n → Fin m) (A : (Fin n → Z) → FinDist Ω) (ℓ : Ω → Z → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hA : IsClientDP part A ε) (hℓ : ∀ o, UnitLoss (ℓ o)) :
    (sampleDist D n).expect (fun S => (A S).expect fun o => D.expect (ℓ o))
      - (sampleDist D n).expect (fun S => (A S).expect fun o => empRisk S (ℓ o))
      ≤ Real.exp ε - 1 :=
  dp_expected_generalization_le D A ℓ hn hε hA.isDP hℓ

end DP

end QML
