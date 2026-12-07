import RequestProject.QML.Federated

/-!
# Light cones: only the gates that can influence the observable count

The capacity bound of `RequestProject.QML.Federated` charges the model `T log(1/γ)` bits of metric
entropy, where `T` is the *total* number of trainable gates, because the Lipschitz estimate of
`RequestProject.QML.Circuit` sums `‖G_k‖` over all gates.  Physically this is wasteful: a gate
whose generator commutes with the Heisenberg-evolved observable at that point of the circuit —
a gate outside the *causal light cone* of the measurement — does not change the measured
expectation value at all.  Replacing `T` by the number of gates in the light cone was listed as an
open problem in the first version of this development; this file proves it.

Main results.

* `QML.heis` : the Heisenberg-evolved observable `U(θ)^* O U(θ)` after the first `k` layers, and
  its one-layer recursion `QML.heis_succ`.
* `QML.LightCone` : the light-cone hypothesis — for every gate `k` outside the cone, the generator
  `G_k` commutes with the observable pulled back to just before that gate.
* `QML.qOutput_circuit_eq_of_agree_on_cone` : **gates outside the cone are irrelevant** — the
  measured expectation value depends on the parameter vector only through its coordinates in the
  cone.
* `QML.abs_qOutput_circuit_sub_le_cone` : consequently the circuit output is Lipschitz with
  respect to the `ℓ¹` distance *restricted to the cone*.
* `QML.federated_lightcone_generalization` : the uniform generalization bound with `T` replaced by
  the cone size `C.card`, for any loss that depends on the parameters only through `C`; and
* `QML.federated_vqc_lightcone_generalization` : its instance for a variational quantum circuit
  whose light cone is `C`, giving `Õ(√(|C| / n))` instead of `Õ(√(T / n))`.
-/

namespace QML

open selfAdjoint NormedSpace MeasureTheory

variable {A : Type*} [CStarAlgebra A] [Nontrivial A]

/-! ### The Heisenberg picture -/

/-- The observable `O` evolved back through the first `k` layers of the circuit. -/
noncomputable def heis (V : ℕ → unitary A) (G : ℕ → selfAdjoint A) (O : A) (θ : ℕ → ℝ) (k : ℕ) :
    A :=
  star ((circuit V G θ k : unitary A) : A) * O * ((circuit V G θ k : unitary A) : A)

omit [Nontrivial A] in
lemma qOutput_eq_heis (φ : A →L[ℂ] ℂ) (O : A) (V : ℕ → unitary A) (G : ℕ → selfAdjoint A)
    (θ : ℕ → ℝ) (k : ℕ) : qOutput φ O (circuit V G θ k) = (φ (heis V G O θ k)).re := rfl

omit [Nontrivial A] in
/-- One layer of the Heisenberg recursion: the observable is first conjugated by the fixed gate
`V k` and then by the parametrised gate. -/
lemma heis_succ (V : ℕ → unitary A) (G : ℕ → selfAdjoint A) (O : A) (θ : ℕ → ℝ) (k : ℕ) :
    heis V G O θ (k + 1)
      = star ((gate (G k) (θ k) : unitary A) : A) *
          (star ((V k : A)) * heis V G O θ k * ((V k : A))) *
            ((gate (G k) (θ k) : unitary A) : A) := by
  simp only [heis, circuit, Submonoid.coe_mul, star_mul, mul_assoc]

/-- **The light-cone hypothesis.**  For every gate `k` outside the cone `C`, the generator `G k`
commutes with the observable pulled back to the point of the circuit just before that gate.  This
is what "gate `k` is outside the causal cone of `O`" means algebraically; for local generators and
a local observable it holds for every gate outside the backward light cone of the measurement. -/
def LightCone (V : ℕ → unitary A) (G : ℕ → selfAdjoint A) (O : A) (C : ℕ → Prop) : Prop :=
  ∀ k, ¬ C k → ∀ θ : ℕ → ℝ,
    Commute ((G k : A)) (star ((V k : A)) * heis V G O θ k * ((V k : A)))

omit [Nontrivial A] in
/-- Conjugating by a gate whose generator commutes with the observable does nothing. -/
lemma conj_gate_eq_of_commute {G' : selfAdjoint A} {W : A} (h : Commute ((G' : A)) W) (t : ℝ) :
    star ((gate G' t : unitary A) : A) * W * ((gate G' t : unitary A) : A) = W := by
  have hsmul : Commute (Complex.I • ((t • G' : selfAdjoint A) : A)) W := by
    have h1 : Commute (((t • G' : selfAdjoint A)) : A) W := by
      simpa [selfAdjoint.val_smul] using h.smul_left t
    exact h1.smul_left Complex.I
  have hc : Commute (((gate G' t : unitary A)) : A) W := by
    have := hsmul.exp_left
    simpa [gate, selfAdjoint.expUnitary] using this
  calc star ((gate G' t : unitary A) : A) * W * ((gate G' t : unitary A) : A)
      = star ((gate G' t : unitary A) : A) * (W * ((gate G' t : unitary A) : A)) := mul_assoc _ _ _
    _ = star ((gate G' t : unitary A) : A) * (((gate G' t : unitary A) : A) * W) := by rw [hc.eq]
    _ = (star ((gate G' t : unitary A) : A) * ((gate G' t : unitary A) : A)) * W :=
        (mul_assoc _ _ _).symm
    _ = W := by
        rw [Unitary.coe_star_mul_self, one_mul]

omit [Nontrivial A] in
/-- **Gates outside the light cone are irrelevant.**  If two parameter vectors agree on the cone,
the Heisenberg-evolved observable — and hence every measured expectation value — is the same. -/
theorem heis_eq_of_agree_on_cone {V : ℕ → unitary A} {G : ℕ → selfAdjoint A} {O : A}
    {C : ℕ → Prop} (hcone : LightCone V G O C) {θ θ' : ℕ → ℝ} (hagree : ∀ k, C k → θ k = θ' k)
    (T : ℕ) : heis V G O θ T = heis V G O θ' T := by
  classical
  induction T with
  | zero => simp [heis, circuit]
  | succ T ih =>
      rw [heis_succ, heis_succ, ih]
      by_cases hC : C T
      · rw [hagree T hC]
      · rw [conj_gate_eq_of_commute (hcone T hC θ') (θ T),
          conj_gate_eq_of_commute (hcone T hC θ') (θ' T)]

omit [Nontrivial A] in
/-- The measured expectation value depends on the parameters only through the light cone. -/
theorem qOutput_circuit_eq_of_agree_on_cone {V : ℕ → unitary A} {G : ℕ → selfAdjoint A} {O : A}
    {C : ℕ → Prop} (hcone : LightCone V G O C) (φ : A →L[ℂ] ℂ) {θ θ' : ℕ → ℝ}
    (hagree : ∀ k, C k → θ k = θ' k) (T : ℕ) :
    qOutput φ O (circuit V G θ T) = qOutput φ O (circuit V G θ' T) := by
  rw [qOutput_eq_heis, qOutput_eq_heis, heis_eq_of_agree_on_cone hcone hagree T]

/-- **Lipschitz continuity in the cone coordinates only.**  The circuit output is
`2‖O‖ c`-Lipschitz with respect to the `ℓ¹` distance restricted to the gates in the light cone;
the parameters of the remaining gates do not enter at all. -/
theorem abs_qOutput_circuit_sub_le_cone {T : ℕ} (V : ℕ → unitary A) (G : ℕ → selfAdjoint A)
    {c : ℝ} (hc : ∀ k, ‖G k‖ ≤ c) {φ : A →L[ℂ] ℂ} (hφ : ‖φ‖ ≤ 1) {O : A}
    {C : ℕ → Prop} [DecidablePred C] (hcone : LightCone V G O C) (θ θ' : Fin T → ℝ) :
    |qOutput φ O (circuit V G (extendParam θ) T) -
        qOutput φ O (circuit V G (extendParam θ') T)|
      ≤ (2 * ‖O‖ * c) * ∑ k ∈ Finset.univ.filter (fun k : Fin T => C (k : ℕ)), |θ k - θ' k| := by
  classical
  set η : Fin T → ℝ := fun k => if C (k : ℕ) then θ' k else θ k with hη
  have hagree : ∀ k : ℕ, C k → extendParam η k = extendParam θ' k := by
    intro k hk
    by_cases hkT : k < T
    · simp [extendParam, hkT, hη, hk]
    · simp [extendParam, hkT]
  have heq : qOutput φ O (circuit V G (extendParam η) T)
      = qOutput φ O (circuit V G (extendParam θ') T) :=
    qOutput_circuit_eq_of_agree_on_cone hcone φ hagree T
  have hlip := abs_qOutput_circuit_sub_le V G hc hφ O θ η
  have hdist : paramDist θ η
      = ∑ k ∈ Finset.univ.filter (fun k : Fin T => C (k : ℕ)), |θ k - θ' k| := by
    rw [paramDist, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : C (k : ℕ) <;> simp [hη, hk]
  rw [← heq]
  rw [← hdist]
  exact hlip

/-! ### Generalization with the cone size in place of the gate count -/

section ConeGeneralization

variable {Z : Type*} [MeasurableSpace Z] {T : ℕ}

/-- Embed a vector of cone coordinates into the full parameter space (zero outside the cone). -/
noncomputable def coneEmbed (C : Finset (Fin T)) (ψ : Fin C.card → ℝ) : Fin T → ℝ :=
  fun k => if h : k ∈ C then ψ (C.equivFin ⟨k, h⟩) else 0

/-- Restrict a parameter vector to its cone coordinates. -/
noncomputable def coneRestrict (C : Finset (Fin T)) (θ : Fin T → ℝ) : Fin C.card → ℝ :=
  fun i => θ ((C.equivFin.symm i : {x // x ∈ C}) : Fin T)

lemma coneEmbed_coneRestrict_agree (C : Finset (Fin T)) (θ : Fin T → ℝ) :
    ∀ k ∈ C, coneEmbed C (coneRestrict C θ) k = θ k := by
  intro k hk
  simp only [coneEmbed, coneRestrict, dif_pos hk]
  congr 1
  simp

lemma paramDist_coneEmbed (C : Finset (Fin T)) (ψ ψ' : Fin C.card → ℝ) :
    paramDist (coneEmbed C ψ) (coneEmbed C ψ') = paramDist ψ ψ' := by
  classical
  set F : Fin T → ℝ := fun k => |coneEmbed C ψ k - coneEmbed C ψ' k| with hF
  have h1 : paramDist (coneEmbed C ψ) (coneEmbed C ψ') = ∑ k ∈ C, F k := by
    rw [paramDist]
    refine (Finset.sum_subset (Finset.subset_univ C) fun k _ hk => ?_).symm
    simp [coneEmbed, dif_neg hk]
  have h3 : ∑ x : {x // x ∈ C}, F (x : Fin T) = ∑ k ∈ C, F k := Finset.sum_coe_sort C F
  have h4 : ∀ x : {x // x ∈ C}, F (x : Fin T) = |ψ (C.equivFin x) - ψ' (C.equivFin x)| := by
    intro x
    simp [hF, coneEmbed, x.2]
  have h5 : ∑ x : {x // x ∈ C}, |ψ (C.equivFin x) - ψ' (C.equivFin x)| = ∑ i, |ψ i - ψ' i| :=
    Fintype.sum_equiv C.equivFin _ _ fun x => rfl
  rw [h1, ← h3, paramDist]
  rw [← h5]
  exact Finset.sum_congr rfl fun x _ => h4 x

lemma coneEmbed_mem_cube {C : Finset (Fin T)} {B : ℝ} (hB : 0 ≤ B) {ψ : Fin C.card → ℝ}
    (hψ : ψ ∈ paramCube C.card B) : coneEmbed C ψ ∈ paramCube T B := by
  intro k
  by_cases hk : k ∈ C
  · simpa [coneEmbed, dif_pos hk] using hψ _
  · simpa [coneEmbed, dif_neg hk] using hB

lemma coneRestrict_mem_cube {C : Finset (Fin T)} {B : ℝ} {θ : Fin T → ℝ}
    (hθ : θ ∈ paramCube T B) : coneRestrict C θ ∈ paramCube C.card B :=
  fun _ => hθ _

/-- **Uniform generalization with the light-cone size.**  If the loss depends on the parameter
vector only through the coordinates in `C` — which by `qOutput_circuit_eq_of_agree_on_cone` is the
case for a variational circuit whose light cone is `C` — then the uniform bound of
`federated_vqc_generalization` holds with the gate count `T` replaced by the cone size `C.card`.
-/
theorem federated_lightcone_generalization (D : Measure Z) [IsProbabilityMeasure D]
    {ℓ : (Fin T → ℝ) → Z → ℝ} {L : ℝ} (hL0 : 0 ≤ L) (hLip : ParamLipschitz ℓ L)
    (hℓm : ∀ θ, Measurable (ℓ θ)) (hℓ : ∀ θ, UnitLoss (ℓ θ)) (C : Finset (Fin T))
    (hdep : ∀ θ θ' : Fin T → ℝ, (∀ k ∈ C, θ k = θ' k) → ℓ θ = ℓ θ')
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {R : Type*} (train : (Fin n → Z) → R → (Fin T → ℝ))
    (htrain : ∀ S r, train S r ∈ paramCube T B) :
    ∃ E : Set (Fin n → Z), MeasurableSet E ∧ 1 - δ ≤ (sampleMeasure D n).real E ∧
      ∀ S ∈ E, ∀ r : R,
        popRisk D (ℓ (train S r)) ≤ empRisk S (ℓ (train S r)) +
          (Real.sqrt (Real.log (2 * ((2 * m + 1) ^ C.card : ℕ) / δ) / (2 * n)) +
            2 * L * ((C.card : ℝ) * B / m)) := by
  classical
  set ℓ' : (Fin C.card → ℝ) → Z → ℝ := fun ψ => ℓ (coneEmbed C ψ) with hℓ'
  have hLip' : ParamLipschitz ℓ' L := by
    intro ψ ψ' z
    have := hLip (coneEmbed C ψ) (coneEmbed C ψ') z
    rwa [paramDist_coneEmbed] at this
  obtain ⟨E, hEmeas, hEprob, hEbound⟩ :=
    federated_vqc_generalization D hL0 hLip' (fun ψ => hℓm _) (fun ψ => hℓ _) hn hm hB hδ hδ1
      (fun S r => coneRestrict C (train S r))
      (fun S r => coneRestrict_mem_cube (htrain S r))
  refine ⟨E, hEmeas, hEprob, fun S hS r => ?_⟩
  have hkey : ℓ' (coneRestrict C (train S r)) = ℓ (train S r) :=
    hdep _ _ (coneEmbed_coneRestrict_agree C (train S r))
  have := hEbound S hS r
  rwa [hkey] at this

end ConeGeneralization

/-- **The light-cone generalization bound for a variational quantum circuit.**  Only the gates in
the causal cone `C` of the measured observable contribute to the capacity of the model class, so
the confidence radius is `Õ(√(|C| / n))` — for a local observable and a shallow circuit this is
exponentially smaller than the `Õ(√(T / n))` obtained from the total gate count. -/
theorem federated_vqc_lightcone_generalization {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] {T : ℕ}
    (V : ℕ → unitary A) (G : ℕ → selfAdjoint A) (state : Z → (A →L[ℂ] ℂ)) (O : A)
    (cmp : Z → ℝ → ℝ) {c lam : ℝ} (hc : ∀ k, ‖G k‖ ≤ c) (hlam : 0 ≤ lam)
    (hstate : ∀ z, ‖state z‖ ≤ 1) (hcmp : ∀ z y, cmp z y ∈ Set.Icc (0 : ℝ) 1)
    (hcmpLip : ∀ z y y', |cmp z y - cmp z y'| ≤ lam * |y - y'|)
    (hmeas : ∀ θ : Fin T → ℝ, Measurable (vqcLoss V G state O cmp θ))
    (C : Finset (Fin T))
    (hcone : LightCone V G O (fun k => ∃ h : k < T, (⟨k, h⟩ : Fin T) ∈ C))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {R : Type*} (train : (Fin n → Z) → R → (Fin T → ℝ))
    (htrain : ∀ S r, train S r ∈ paramCube T B) :
    ∃ E : Set (Fin n → Z), MeasurableSet E ∧ 1 - δ ≤ (sampleMeasure D n).real E ∧
      ∀ S ∈ E, ∀ r : R,
        popRisk D (vqcLoss V G state O cmp (train S r)) ≤
          empRisk S (vqcLoss V G state O cmp (train S r)) +
            (Real.sqrt (Real.log (2 * ((2 * m + 1) ^ C.card : ℕ) / δ) / (2 * n)) +
              2 * (lam * (2 * ‖O‖ * c)) * ((C.card : ℝ) * B / m)) := by
  classical
  have hc0 : 0 ≤ c := le_trans (norm_nonneg (G 0)) (hc 0)
  have hL0 : 0 ≤ lam * (2 * ‖O‖ * c) := by positivity
  refine federated_lightcone_generalization D hL0
    (vqcLoss_paramLipschitz hc hlam hstate hcmpLip) hmeas
    (fun θ => vqcLoss_unitLoss hcmp θ) C ?_ hn hm hB hδ hδ1 train htrain
  intro θ θ' hagree
  funext z
  have hext : ∀ k : ℕ, (∃ h : k < T, (⟨k, h⟩ : Fin T) ∈ C) →
      extendParam θ k = extendParam θ' k := by
    rintro k ⟨hk, hkC⟩
    simp only [extendParam, dif_pos hk]
    exact hagree _ hkC
  simp only [vqcLoss]
  rw [qOutput_circuit_eq_of_agree_on_cone hcone (state z) hext T]

end QML
