import RequestProject.QML.LightCone
import RequestProject.QML.PrivateMinimax

set_option maxHeartbeats 2000000

/-!
# Light-cone tightness: the cone size is the right parameter count

`QML.federated_vqc_lightcone_generalization` proves the uniform generalization bound with
the total gate count `T` replaced by the light-cone size `C.card`, for losses depending only
on the cone coordinates.  This file proves the matching lower bound that makes `C.card` —
not merely an upper-bound artifact — the correct effective parameter count for private
estimation on cone-supported data.

The argument is a reduction.  Embed the `C.card`-dimensional hard family of
`QML.vqc_private_iid_minimax_explicit` into the full register along the cone enumeration
`C.equivFin`: patterns supported on `C`, records whose gate index lies in `C`.  Any
`ε`-DP mechanism on the full register restricts to an `ε`-DP mechanism on the embedded
records (neighbouring samples map to neighbouring samples), and any `T`-dimensional decoder
restricts to a `C.card`-dimensional decoder by `coneRestrict`, with identical risk by
`qubitLoss_coneRecordEmbed`.  The `C.card`-dimensional minimax theorem therefore transports:

> against cone-supported hard data, every `ε`-DP mechanism pays excess risk at least
> `C.card / (8 ε n)` — the privacy term with `T` replaced by `C.card`.

Together with the light-cone generalization bound, this pins the statistical term at
`Õ(√(|C|/n))` and the privacy term at `|C|/(εn)` from both sides, for data supported on the
cone.  (For general data the decoder may use out-of-cone coordinates, and the tight bound
is again governed by the full `T`; the statement here is the cone-supported one.)
-/

namespace QML

open Finset FinDist

section ConeTightness

variable {T : ℕ} {C : Finset (Fin T)} [NeZero T] [NeZero C.card]
variable {Ω : Type*} [Fintype Ω]

/-- Embed a cone pattern into the full register, zero (`false`) outside the cone. -/
noncomputable def conePatternEmbed (C : Finset (Fin T)) (w : Fin C.card → Bool) :
    Fin T → Bool :=
  fun k => if h : k ∈ C then w (C.equivFin ⟨k, h⟩) else false

lemma conePatternEmbed_of_notMem {k : Fin T} (hk : k ∉ C) (w : Fin C.card → Bool) :
    conePatternEmbed C w k = false := by
  simp [conePatternEmbed, dif_neg hk]

/-- Embed a cone record `(i, b)` as the full-register record at the `i`-th cone gate. -/
noncomputable def coneRecordEmbed (C : Finset (Fin T)) :
    (Fin C.card × Bool) → (Fin T × Bool) :=
  fun p => (((C.equivFin.symm p.1 : {x // x ∈ C}) : Fin T), p.2)

/-- The embedded loss is the cone loss of the restricted parameter vector. -/
lemma qubitLoss_coneRecordEmbed (θ : Fin T → ℝ) (i : Fin C.card) (b : Bool) :
    qubitLoss T θ (coneRecordEmbed C (i, b))
      = qubitLoss C.card (coneRestrict C θ) (i, b) := by
  rw [qubitLoss_eq, qubitLoss_eq]
  simp [coneRecordEmbed, coneRestrict]

/-- **Light-cone tightness (privacy term).**  Against hard data supported on the cone
`C`, every `ε`-DP mechanism on the full register has worst-case excess risk at least
`C.card / (8 ε n)`: the lower bound with the cone size in place of the total gate count,
matching `federated_vqc_lightcone_generalization` on the statistical side. -/
theorem exists_cone_pattern_private_lower {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n)
    (hCn : (C.card : ℝ) ≤ 2 * ε * n)
    (hγ0 : (0 : ℝ) ≤ (C.card : ℝ) / (2 * ε * n))
    (hγ1 : (C.card : ℝ) / (2 * ε * n) ≤ 1)
    (A : (Fin n → (Fin T × Bool)) → FinDist Ω) (hA : DP.IsDP A ε)
    (dec : Ω → Fin T → ℝ) :
    ∃ w : Fin C.card → Bool,
      (C.card : ℝ) / (8 * ε * n)
        ≤ (DP.sampleDist ((hardDist C.card ((C.card : ℝ) / (2 * ε * n)) hγ0 hγ1 w).map
            (coneRecordEmbed C)) n).expect
            (fun S => (A S).expect
              (fun o => (((hardDist C.card ((C.card : ℝ) / (2 * ε * n)) hγ0 hγ1 w).map
                (coneRecordEmbed C)).expect (qubitLoss T (dec o)))))
          - (1 - (C.card : ℝ) / (2 * ε * n)) / 2 := by
  classical
  -- The restricted mechanism on cone records is ε-DP: embedding preserves neighbouring.
  set A' : (Fin n → (Fin C.card × Bool)) → FinDist Ω :=
    fun S => A (fun i => coneRecordEmbed C (S i)) with hA'
  have hA'DP : DP.IsDP A' ε := by
    intro S S' hnb o
    obtain ⟨i, hi⟩ := hnb
    exact hA _ _ ⟨i, fun j hj => congrArg (coneRecordEmbed C) (hi j hj)⟩ o
  obtain ⟨w, hw0, hw1, hbound⟩ :=
    vqc_private_iid_minimax_explicit (T := C.card) (n := n) hε hn hCn A' hA'DP
      (fun o => coneRestrict C (dec o))
  refine ⟨w, ?_⟩
  -- Inner risk equality: embedded risk = cone risk of the restricted decoder.
  have hinner : ∀ o,
      ((hardDist C.card ((C.card : ℝ) / (2 * ε * n)) hw0 hw1 w).map
          (coneRecordEmbed C)).expect (qubitLoss T (dec o))
        = (hardDist C.card ((C.card : ℝ) / (2 * ε * n)) hw0 hw1 w).expect
            (qubitLoss C.card (coneRestrict C (dec o))) := by
    intro o
    rw [FinDist.expect_map]
    congr 1
    funext p
    obtain ⟨i, b⟩ := p
    exact qubitLoss_coneRecordEmbed (dec o) i b
  -- Outer equality: i.i.d. embedded samples are pushforwards of cone samples.
  have hexcess :
      (DP.sampleDist ((hardDist C.card ((C.card : ℝ) / (2 * ε * n)) hw0 hw1 w).map
          (coneRecordEmbed C)) n).expect
          (fun S => (A S).expect
            (fun o => (((hardDist C.card ((C.card : ℝ) / (2 * ε * n)) hw0 hw1 w).map
              (coneRecordEmbed C)).expect (qubitLoss T (dec o)))))
        = (DP.sampleDist (hardDist C.card ((C.card : ℝ) / (2 * ε * n)) hw0 hw1 w) n).expect
            (fun S => (A' S).expect
              (fun o => (hardDist C.card ((C.card : ℝ) / (2 * ε * n)) hw0 hw1 w).expect
                (qubitLoss C.card (coneRestrict C (dec o))))) := by
    rw [DP.expect_sampleDist_map]
    congr 1
    funext S
    congr 1
    funext o
    exact hinner o
  calc (C.card : ℝ) / (8 * ε * n)
      ≤ (DP.sampleDist (hardDist C.card ((C.card : ℝ) / (2 * ε * n)) hw0 hw1 w) n).expect
          (fun S => (A' S).expect
            (fun o => (hardDist C.card ((C.card : ℝ) / (2 * ε * n)) hw0 hw1 w).expect
              (qubitLoss C.card (coneRestrict C (dec o)))))
        - (1 - (C.card : ℝ) / (2 * ε * n)) / 2 := hbound
    _ = _ := by
          congr 1
          exact hexcess.symm

end ConeTightness

end QML
