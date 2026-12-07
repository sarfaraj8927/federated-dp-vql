import RequestProject.QML.ApproxDP

/-!
# Composition over federated training rounds, and the local vs. central trust models

A federated protocol is not a single release: it runs `K` rounds, and the mechanism used in round
`t` may depend on everything released so far.  This file formalizes the `K`-round *adaptive*
transcript and its privacy cost.

* `adaptiveDist` : the distribution of the whole `K`-round transcript, where the round-`t`
  mechanism is an arbitrary function of the first `t` messages;
* `isDP_adaptiveDist` : **adaptive basic composition**, `ε_total = K ε`;
* `isDP_localModel` : **local model ⟹ central model**.  If each record is privatized on its own
  device by an `ε`-DP randomizer before it leaves, the whole transcript is `ε`-DP in the central
  sense.  (The converse fails, and the rates in the local model are strictly worse; the
  quantitative separation is not formalized here.)

The advanced-composition refinement `ε_total = O(ε √(K log(1/δ)))` for approximate DP is *not*
proved here; see the discussion in `PAPER.md`.
-/

namespace QML

namespace FinDist

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Transport of a finite distribution along a bijection. -/
def mapEquiv (q : FinDist α) (e : α ≃ β) : FinDist β where
  prob b := q.prob (e.symm b)
  prob_nonneg b := q.prob_nonneg _
  prob_sum := by
    rw [← q.prob_sum]
    exact Fintype.sum_equiv e.symm _ _ fun b => rfl

end FinDist

namespace DP

open FinDist

variable {Z Ω : Type*} [Fintype Ω]

/-- Appending the newest message to a transcript. -/
def snocProdEquiv (K : ℕ) (Ω : Type*) : ((Fin K → Ω) × Ω) ≃ (Fin (K + 1) → Ω) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Ω)

/-- The transcript distribution of a `K`-round adaptive protocol: in round `t` the parties run the
mechanism `M t ω`, which may depend arbitrarily on the `t` messages `ω` released so far. -/
noncomputable def adaptiveDist {n : ℕ} (M : ∀ K : ℕ, (Fin K → Ω) → (Fin n → Z) → FinDist Ω) :
    ∀ (K : ℕ), (Fin n → Z) → FinDist (Fin K → Ω)
  | 0, _ => { prob := fun _ => 1, prob_nonneg := fun _ => zero_le_one, prob_sum := by simp }
  | (K + 1), S =>
      (((adaptiveDist M K S).bindPair fun ω => M K ω S)).mapEquiv (snocProdEquiv K Ω)

/-- **Adaptive composition.**  A `K`-round federated protocol in which every round is `ε`-DP is
`K ε`-differentially private, whatever the adaptive dependence of later rounds on earlier
messages. -/
theorem isDP_adaptiveDist {n : ℕ} (M : ∀ K : ℕ, (Fin K → Ω) → (Fin n → Z) → FinDist Ω) {ε : ℝ}
    (hM : ∀ K ω, IsDP (M K ω) ε) (K : ℕ) :
    IsDP (adaptiveDist M K) (K * ε) := by
  induction K with
  | zero =>
      intro S S' hnb ω
      show (1 : ℝ) ≤ Real.exp (((0 : ℕ) : ℝ) * ε) * 1
      simp
  | succ K ih =>
      intro S S' hnb ω
      set p := (snocProdEquiv K Ω).symm ω with hp
      show (adaptiveDist M K S).prob p.1 * (M K p.1 S).prob p.2
        ≤ Real.exp (((K + 1 : ℕ) : ℝ) * ε)
          * ((adaptiveDist M K S').prob p.1 * (M K p.1 S').prob p.2)
      have h1 := ih S S' hnb p.1
      have h2 := hM K p.1 S S' hnb p.2
      have hnn1 : (0 : ℝ) ≤ (M K p.1 S).prob p.2 := (M K p.1 S).prob_nonneg _
      have hnn2 : (0 : ℝ) ≤ Real.exp (((K : ℕ) : ℝ) * ε) * (adaptiveDist M K S').prob p.1 :=
        mul_nonneg (Real.exp_pos _).le ((adaptiveDist M K S').prob_nonneg _)
      calc (adaptiveDist M K S).prob p.1 * (M K p.1 S).prob p.2
          ≤ (Real.exp (((K : ℕ) : ℝ) * ε) * (adaptiveDist M K S').prob p.1)
              * (Real.exp ε * (M K p.1 S').prob p.2) := mul_le_mul h1 h2 hnn1 hnn2
        _ = Real.exp (((K + 1 : ℕ) : ℝ) * ε)
              * ((adaptiveDist M K S').prob p.1 * (M K p.1 S').prob p.2) := by
            have hsplit : Real.exp (((K + 1 : ℕ) : ℝ) * ε)
                = Real.exp (((K : ℕ) : ℝ) * ε) * Real.exp ε := by
              rw [← Real.exp_add]
              push_cast
              ring_nf
            rw [hsplit]
            ring

/-- **Local model implies central model.**  Each record is privatized by its own `ε`-DP randomizer
before leaving its device; the transcript of all `n` messages is then `ε`-DP centrally.  (This is
parallel composition applied to the finest partition.) -/
theorem isDP_localModel {n : ℕ} {Ω' : Fin n → Type*} [∀ i, Fintype (Ω' i)]
    (A : ∀ i : Fin n, (Fin n → Z) → FinDist (Ω' i)) {ε : ℝ}
    (hloc : ∀ i, LocalTo id i (A i)) (hA : ∀ i, IsDP (A i) ε) :
    IsDP (fun S => FinDist.pi fun i => A i S) ε :=
  isDP_pi_of_local id A hloc hA

end DP

end QML
