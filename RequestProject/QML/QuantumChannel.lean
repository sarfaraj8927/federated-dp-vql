import RequestProject.QML.Privacy

/-!
# Quantum messages: privacy accounting when the parties communicate quantum states

Everything in the rest of the development assumes that the parties exchange *classical* messages
(privatized gradients, parameters, or measurement outcomes).  This file formalizes the threat
model in which a party instead sends a **quantum state** to the server, and settles the accounting
question: does a quantum channel between the parties change the privacy analysis?

A message is a state `φ` on the unital C\*-algebra `A` of observables — a linear functional that is
nonnegative on positive observables and normalized, which is exactly what one can say about a
quantum system independently of its dimension.  Privacy of a quantum message is defined the only
way that is operationally meaningful: *every* observable must have `ε`-bounded likelihood ratio,

`IsQuantumDP M ε : ∀ neighbouring S S', ∀ a ≥ 0,  ⟨a⟩_{M S} ≤ e^ε ⟨a⟩_{M S'}`.

The results are:

* `QML.Quantum.QState`, `QML.Quantum.QState.eval` : states and expectation values;
* `QML.Quantum.measDist` : the classical outcome distribution of a POVM measurement;
* `QML.Quantum.isDP_measDist` : **measuring a quantum-private message gives a classically
  `ε`-differentially private release** — for every POVM, with no loss in `ε`;
* `QML.Quantum.IsQuantumDP.comp` : **quantum post-processing** — routing the message through an
  arbitrary quantum channel (a positive unital map in the Heisenberg picture) preserves the
  guarantee, so the server gains nothing and loses nothing by processing states rather than bits;
* `QML.Quantum.quantum_message_generalization` : consequently the classical accounting is
  unchanged — a model decoded from measurements of `ε`-quantum-private messages still has expected
  generalization gap at most `e^ε − 1`;
* `QML.Quantum.isQuantumDP_depolarizing` : a genuinely quantum mechanism realizing the definition —
  mixing the message with the maximally mixed state with probability `p` is `ε`-quantum-private
  with `e^ε = ((1-p) d + p)/p`, where `d` bounds the state by the reference state.

The conclusion for the paper: quantum communication neither weakens nor strengthens the privacy
budget of the transcript; the `ε` that enters the generalization bound is the `ε` of the observable
likelihood ratio, and all classical composition and post-processing arguments apply verbatim.
-/

namespace QML

namespace Quantum

open Finset DP

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A state of the quantum system with observable algebra `A`: a linear functional that is
nonnegative on positive observables and normalized on the identity.  (Density matrices are the
case `A = Matrix (Fin d) (Fin d) ℂ`; the abstract formulation covers any number of qubits.) -/
structure QState (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] where
  /-- The expectation functional. -/
  toFun : A →L[ℂ] ℂ
  /-- Positive observables have nonnegative expectation. -/
  pos : ∀ a : A, 0 ≤ a → 0 ≤ (toFun a).re
  /-- The state is normalized. -/
  normalized : toFun 1 = 1

/-- The expectation value `⟨a⟩_φ` of an observable in a state, as a real number. -/
def QState.eval (φ : QState A) (a : A) : ℝ := (φ.toFun a).re

lemma QState.eval_nonneg (φ : QState A) {a : A} (ha : 0 ≤ a) : 0 ≤ φ.eval a := φ.pos a ha

lemma QState.eval_one (φ : QState A) : φ.eval 1 = 1 := by
  simp [QState.eval, φ.normalized]

lemma QState.eval_sum (φ : QState A) {ι : Type*} (s : Finset ι) (f : ι → A) :
    φ.eval (∑ i ∈ s, f i) = ∑ i ∈ s, φ.eval (f i) := by
  simp [QState.eval, map_sum]

/-- A POVM with outcomes indexed by `Ω`: positive observables summing to the identity. -/
structure POVM (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (Ω : Type*) [Fintype Ω] where
  /-- The effect operators. -/
  effect : Ω → A
  /-- Each effect is a positive observable. -/
  effect_nonneg : ∀ o, 0 ≤ effect o
  /-- The effects resolve the identity. -/
  effect_sum : ∑ o, effect o = 1

/-- The classical distribution of outcomes obtained by measuring the state `φ` with the POVM `E`
(the Born rule). -/
def measDist {Ω : Type*} [Fintype Ω] (φ : QState A) (E : POVM A Ω) : FinDist Ω where
  prob o := φ.eval (E.effect o)
  prob_nonneg o := φ.eval_nonneg (E.effect_nonneg o)
  prob_sum := by
    rw [← φ.eval_sum, E.effect_sum, φ.eval_one]

/-- **`ε`-differential privacy of a quantum message.**  Neighbouring data sets must produce states
whose expectation values agree to within a factor `e^ε` on *every* positive observable — the
strongest requirement one can impose without fixing the measurement the server will perform. -/
def IsQuantumDP {Z : Type*} {n : ℕ} (M : (Fin n → Z) → QState A) (ε : ℝ) : Prop :=
  ∀ S S' : Fin n → Z, Neighbouring S S' →
    ∀ a : A, 0 ≤ a → (M S).eval a ≤ Real.exp ε * (M S').eval a

/-- **Measuring a quantum-private message is classically private.**  For *any* POVM the outcome
distribution is an `ε`-differentially private classical release: no measurement can extract more
information about a single record than the quantum guarantee allows. -/
theorem isDP_measDist {Z : Type*} {n : ℕ} {M : (Fin n → Z) → QState A} {ε : ℝ}
    (hM : IsQuantumDP M ε) {Ω : Type*} [Fintype Ω] (E : POVM A Ω) :
    IsDP (fun S => measDist (M S) E) ε :=
  fun S S' h o => hM S S' h (E.effect o) (E.effect_nonneg o)

/-- Routing a state through a quantum channel, in the Heisenberg picture: the channel acts on
observables by a positive unital map `Ψ`, and the output state is `a ↦ ⟨Ψ a⟩_φ`. -/
def QState.comp (φ : QState A) (Ψ : A →L[ℂ] A) (hpos : ∀ a : A, 0 ≤ a → 0 ≤ Ψ a)
    (hunit : Ψ 1 = 1) : QState A where
  toFun := φ.toFun.comp Ψ
  pos a ha := φ.pos (Ψ a) (hpos a ha)
  normalized := by simp [hunit, φ.normalized]

/-- **Quantum post-processing.**  Sending the message through an arbitrary quantum channel — the
server's own processing, a noisy link, or a relay through another party — preserves `ε`-quantum
privacy exactly.  This is the quantum analogue of `QML.DP.IsDP.map`, and it is why a quantum
communication link does not have to be accounted for separately. -/
theorem IsQuantumDP.comp {Z : Type*} {n : ℕ} {M : (Fin n → Z) → QState A} {ε : ℝ}
    (hM : IsQuantumDP M ε) (Ψ : A →L[ℂ] A) (hpos : ∀ a : A, 0 ≤ a → 0 ≤ Ψ a) (hunit : Ψ 1 = 1) :
    IsQuantumDP (fun S => (M S).comp Ψ hpos hunit) ε := by
  intro S S' h a ha
  exact hM S S' h (Ψ a) (hpos a ha)

section Generalization

variable {Z : Type*} [Fintype Z] {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- **The classical accounting is unchanged by quantum communication.**

Each party sends a quantum state; the server measures the message with an arbitrary POVM and uses
the outcome as its model.  If the quantum messages are `ε`-quantum-private then the expected
generalization gap of the resulting model is at most `e^ε − 1`, exactly the classical bound
`QML.DP.dp_expected_generalization_le`. -/
theorem quantum_message_generalization (D : FinDist Z) (M : (Fin n → Z) → QState A)
    (E : POVM A Ω) (ℓ : Ω → Z → ℝ) (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε)
    (hM : IsQuantumDP M ε) (hℓ : ∀ o, UnitLoss (ℓ o)) :
    (sampleDist D n).expect (fun S => (measDist (M S) E).expect fun o => D.expect (ℓ o))
      - (sampleDist D n).expect (fun S => (measDist (M S) E).expect fun o => empRisk S (ℓ o))
      ≤ Real.exp ε - 1 :=
  dp_expected_generalization_le D (fun S => measDist (M S) E) ℓ hn hε (isDP_measDist hM E) hℓ

end Generalization

/-- **A quantum mechanism realizing the definition: the depolarizing channel.**

The party mixes its message `ψ S` with a fixed reference (maximally mixed) state `τ`, sending
`(1-p) ψ S + p τ`.  If every message is dominated by the reference state, `⟨a⟩_{ψ S} ≤ d ⟨a⟩_τ`
for positive `a` — which holds with `d` the Hilbert-space dimension when `τ` is maximally mixed —
then the mixture is `ε`-quantum-private with `e^ε = ((1-p) d + p)/p`.  Privacy is bought with
depolarizing noise, and the budget degrades as `p → 0` exactly like the classical randomized
response. -/
theorem isQuantumDP_depolarizing {Z : Type*} {n : ℕ} (psi : (Fin n → Z) → QState A) (tau : QState A)
    {p d : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hd : 1 ≤ d)
    (hdom : ∀ S, ∀ a : A, 0 ≤ a → (psi S).eval a ≤ d * tau.eval a)
    (mix : (Fin n → Z) → QState A)
    (hmix : ∀ S, ∀ a : A, (mix S).eval a = (1 - p) * (psi S).eval a + p * tau.eval a) :
    IsQuantumDP mix (Real.log (((1 - p) * d + p) / p)) := by
  intro S S' _ a ha
  have hτ : 0 ≤ tau.eval a := tau.eval_nonneg ha
  have hψ : 0 ≤ (psi S').eval a := (psi S').eval_nonneg ha
  have hnum : 0 < (1 - p) * d + p := by nlinarith
  have hexp : Real.exp (Real.log (((1 - p) * d + p) / p)) = ((1 - p) * d + p) / p := by
    exact Real.exp_log (by positivity)
  rw [hexp, hmix S a, hmix S' a]
  have hupper : (1 - p) * (psi S).eval a + p * tau.eval a ≤ ((1 - p) * d + p) * tau.eval a := by
    have h1 : (1 - p) * (psi S).eval a ≤ (1 - p) * (d * tau.eval a) := by
      have : 0 ≤ 1 - p := by linarith
      exact mul_le_mul_of_nonneg_left (hdom S a ha) this
    nlinarith
  have hlower : p * tau.eval a ≤ (1 - p) * (psi S').eval a + p * tau.eval a := by
    nlinarith
  have hkey : ((1 - p) * d + p) * tau.eval a
      ≤ ((1 - p) * d + p) / p * ((1 - p) * (psi S').eval a + p * tau.eval a) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    nlinarith
  linarith

/-! ### Non-vacuity

The definitions above are not empty: the observable algebra `ℂ` (a system with a single
observable up to scale) carries a state, the two-outcome POVM `{1, 0}` measures it, and the
depolarizing hypothesis is satisfied with `d = 1`.  The intended model is of course the algebra
of `2^q × 2^q` matrices of a `q`-qubit register, which is a C\*-algebra of the same kind. -/

section Instantiation

open scoped ComplexOrder

/-- The unique state of the trivial observable algebra `ℂ`. -/
noncomputable def cState : QState ℂ where
  toFun := ContinuousLinearMap.id ℂ ℂ
  pos a ha := by simpa using (Complex.le_def.1 ha).1
  normalized := rfl

lemma cState_eval (a : ℂ) : cState.eval a = a.re := rfl

/-- A two-outcome POVM on `ℂ`: the deterministic measurement. -/
noncomputable def cPOVM : POVM ℂ Bool where
  effect b := if b then 1 else 0
  effect_nonneg b := by cases b <;> simp
  effect_sum := by simp

example : (measDist cState cPOVM).prob true = 1 := by
  simp [measDist, cState_eval, cPOVM]

/-- The hypotheses of `isQuantumDP_depolarizing` are satisfiable. -/
example {Z : Type*} {n : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    IsQuantumDP (fun _ : Fin n → Z => cState) (Real.log (((1 - p) * 1 + p) / p)) :=
  isQuantumDP_depolarizing (fun _ => cState) cState hp hp1 le_rfl
    (fun _ a ha => by simp) (fun _ => cState)
    (fun _ a => by simp [cState_eval]; ring)

end Instantiation

end Quantum

end QML
