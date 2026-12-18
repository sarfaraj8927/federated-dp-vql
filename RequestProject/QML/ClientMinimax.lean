import RequestProject.QML.ClientLevel
import RequestProject.QML.PrivateMinimax
import RequestProject.QML.StatMinimax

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
  gives the client-level bounds `T/(8 ε m)` and `(3/40)√(T/m)`.

The i.i.d.-records-within-parties model (model (i)) needs the party-granularity coupling
lemma and is not proved here.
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

end Minimax

end QML
