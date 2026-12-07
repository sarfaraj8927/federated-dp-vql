import Mathlib
import RequestProject.QML.Federated

/-!
# An explicit variational quantum model with `T` trainable gates

The upper bounds of this development apply to the abstract class `vqcLoss V G state O cmp` of
variational quantum models.  In order for the *lower* bounds to speak about the same class we
need concrete circuits inside it, whose expectation values can be computed in closed form.
This file builds such a family.

**The register.**  `QReg T = EuclideanSpace ℂ (Fin T × Bool)`: an index register with `T` levels
(`⌈log₂ T⌉` qubits) together with one data qubit.  This is the standard "controlled rotation"
architecture: gate `k` is the rotation `exp (i θ_k Y)` on the data qubit, controlled on the index
register being in state `|k⟩` (and acting as a phase elsewhere, which is invisible to any
measurement).

**Main results.**

* `exp_smul_of_sq_eq_one` : in any complete normed `ℂ`-algebra, `exp (z g) = cosh z + sinh z g`
  whenever `g² = 1`.  (Proved by transporting the exponential along the algebra homomorphism
  `ℂ × ℂ → A` determined by the spectral idempotents `(1 ± g)/2`.)
* `gate_eq_of_sq_eq_one` : hence a Pauli gate is `exp (i t G) = cos t + i sin t G`.
* `qubitOutput_eq` : the measured expectation value of the model on the basis-encoded record
  `(k, b)` is `± cos (2 θ_k)` — the sign being the label bit `b`.  Only the `k`-th parameter
  influences the prediction on a record with index `k`.
* `qubitLoss_eq`, `qubitLoss_unitLoss`, `qubitLoss_paramLipschitz` : the induced squared-error
  loss is a genuine `vqcLoss`, takes values in `[0,1]`, and is `2`-Lipschitz in the `ℓ¹`
  parameter distance.

`RequestProject.QML.VQCLowerBound` uses this family to prove a differentially private lower bound
inside the very same model class the upper bounds are stated for.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace QML

open NormedSpace ContinuousLinearMap

/-! ### The exponential of a symmetry -/

/-- In a complete normed `ℂ`-algebra, if `g² = 1` then `exp (z • g) = cosh z + sinh z • g`. -/
theorem exp_smul_of_sq_eq_one {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {g : A} (hg : g * g = 1) (z : ℂ) :
    exp (z • g) = (Complex.cosh z) • (1 : A) + (Complex.sinh z) • g := by
  classical
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  set f : (ℂ × ℂ) →ₐ[ℂ] A :=
    { toFun := fun p => ((p.1 + p.2) / 2) • (1 : A) + ((p.1 - p.2) / 2) • g
      map_one' := by simp
      map_mul' := by
        intro p q
        simp only [Prod.fst_mul, Prod.snd_mul]
        have hexp : (((p.1 + p.2) / 2) • (1 : A) + ((p.1 - p.2) / 2) • g) *
            (((q.1 + q.2) / 2) • (1 : A) + ((q.1 - q.2) / 2) • g)
            = (((p.1 + p.2) * (q.1 + q.2) / 4) • (1 : A) + ((p.1 + p.2) * (q.1 - q.2) / 4) • g
              + ((p.1 - p.2) * (q.1 + q.2) / 4) • g
              + ((p.1 - p.2) * (q.1 - q.2) / 4) • (g * g)) := by
          simp [mul_add, add_mul, smul_smul]
          ring_nf
          abel
        rw [hexp, hg]
        module
      map_zero' := by simp
      map_add' := by intro p q; simp only [Prod.fst_add, Prod.snd_add]; module
      commutes' := by intro r; simp [Algebra.algebraMap_eq_smul_one] } with hf
  have hcont : Continuous f := (f.toLinearMap).continuous_of_finiteDimensional
  have hzg : (z • g) = f (z, -z) := by simp [hf]
  have hmap := map_exp f hcont (z, -z)
  rw [hzg, ← hmap]
  have h1 : exp ((z, -z) : ℂ × ℂ) = (Complex.exp z, Complex.exp (-z)) := by
    have e1 := Prod.fst_exp ((z, -z) : ℂ × ℂ)
    have e2 := Prod.snd_exp ((z, -z) : ℂ × ℂ)
    have := Complex.exp_eq_exp_ℂ
    ext <;> simp_all
  rw [h1]
  simp only [hf, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [Complex.cosh, Complex.sinh]

/-- **A Pauli gate in closed form.**  If the Hermitian generator `G` squares to the identity
then the parametrised gate is `exp (i t G) = cos t + i sin t G`. -/
theorem gate_eq_of_sq_eq_one {A : Type*} [CStarAlgebra A] {G : selfAdjoint A}
    (hG : (G : A) * (G : A) = 1) (t : ℝ) :
    ((gate G t : unitary A) : A)
      = ((Real.cos t : ℂ)) • (1 : A) + (Complex.I * (Real.sin t : ℂ)) • (G : A) := by
  have hval : ((gate G t : unitary A) : A) = exp (((Complex.I * t) : ℂ) • (G : A)) := by
    rw [gate, selfAdjoint.expUnitary_coe]
    congr 1
    simp only [selfAdjoint.val_smul]
    rw [show ((t : ℝ) • (G : A)) = ((t : ℂ)) • (G : A) from by
          rw [← algebraMap_smul (R := ℝ) ℂ t (G : A)]; simp, smul_smul]
  rw [hval, exp_smul_of_sq_eq_one hG]
  have hc : Complex.cosh (Complex.I * t) = (Real.cos t : ℂ) := by
    rw [mul_comm, Complex.cosh_mul_I, Complex.ofReal_cos]
  have hs : Complex.sinh (Complex.I * t) = Complex.I * (Real.sin t : ℂ) := by
    rw [mul_comm, Complex.sinh_mul_I, Complex.ofReal_sin, mul_comm]
  rw [hc, hs]

/-- A self-adjoint symmetry has norm one. -/
theorem norm_eq_one_of_sq_eq_one {A : Type*} [CStarAlgebra A] [Nontrivial A] {g : A}
    (hsa : star g = g) (hg : g * g = 1) : ‖g‖ = 1 := by
  have h : ‖g‖ * ‖g‖ = 1 := by
    have := CStarRing.norm_star_mul_self (x := g)
    rw [hsa, hg, norm_one] at this
    nlinarith [this]
  nlinarith [norm_nonneg g, h]

/-! ### Rank-one operators -/

section KetBra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The rank-one operator `|u⟩⟨v|`. -/
noncomputable def ketbra (u v : H) : H →L[ℂ] H := (innerSL ℂ v).smulRight u

omit [CompleteSpace H] in
@[simp] lemma ketbra_apply (u v x : H) : ketbra u v x = (inner ℂ v x) • u := rfl

omit [CompleteSpace H] in
lemma ketbra_mul (u v u' v' : H) :
    ketbra u v * ketbra u' v' = (inner ℂ v u') • ketbra u v' := by
  ext x
  simp [ketbra, ContinuousLinearMap.mul_apply, smul_smul, mul_comm]

lemma adjoint_ketbra (u v : H) : adjoint (ketbra u v) = ketbra v u := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff (𝕜 := ℂ) (E := H) (F := H) _ _).2 ?_
  intro x y
  simp only [ketbra_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

lemma star_ketbra (u v : H) : star (ketbra u v) = ketbra v u := by
  rw [ContinuousLinearMap.star_eq_adjoint, adjoint_ketbra]

lemma adjoint_one_clm : adjoint (1 : H →L[ℂ] H) = 1 := by
  rw [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]

end KetBra

/-! ### The register, its basis states, and the gates -/

section Model

/-- The register of the model: an index register with `T` levels together with one data qubit. -/
abbrev QReg (T : ℕ) := EuclideanSpace ℂ (Fin T × Bool)

/-- The algebra of observables of `QReg T`. -/
abbrev QAlg (T : ℕ) := QReg T →L[ℂ] QReg T

variable {T : ℕ}

/-- The computational basis state `|k⟩ ⊗ |b⟩`. -/
noncomputable def ket (k : Fin T) (b : Bool) : QReg T := EuclideanSpace.single (k, b) (1 : ℂ)

@[simp] lemma norm_ket (k : Fin T) (b : Bool) : ‖ket k b‖ = 1 := by
  simp [ket, EuclideanSpace.norm_single]

lemma inner_ket (k k' : Fin T) (b b' : Bool) :
    inner ℂ (ket k b) (ket k' b') = if k = k' ∧ b = b' then (1 : ℂ) else 0 := by
  rw [ket, ket, EuclideanSpace.inner_single_left]
  simp [EuclideanSpace.single_apply, Prod.ext_iff]

@[simp] lemma inner_ket_self (k : Fin T) (b : Bool) : inner ℂ (ket k b) (ket k b) = (1 : ℂ) := by
  simp

@[simp] lemma inner_ket_not (k : Fin T) (b : Bool) :
    inner ℂ (ket k b) (ket k (!b)) = (0 : ℂ) := by
  simp [inner_ket]

lemma inner_ket_of_ne_index {k k' : Fin T} (h : k ≠ k') (b b' : Bool) :
    inner ℂ (ket k b) (ket k' b') = (0 : ℂ) := by
  simp [inner_ket, h]

/-- The projection onto the two states of the data qubit with the index register in state `k`. -/
noncomputable def projk (k : Fin T) : QAlg T :=
  ketbra (ket k false) (ket k false) + ketbra (ket k true) (ket k true)

/-- The Pauli `Y` acting on the data qubit, controlled on the index register being `k`. -/
noncomputable def pauliY (k : Fin T) : QAlg T :=
  Complex.I • ketbra (ket k true) (ket k false) - Complex.I • ketbra (ket k false) (ket k true)

/-- The Hermitian generator of the `k`-th trainable gate: it acts as the Pauli `Y` on the data
qubit when the index register is in state `k` and as the identity otherwise.  (The identity part
only contributes a global phase to the measured expectation values.) -/
noncomputable def genOp (k : Fin T) : QAlg T := 1 - projk k + pauliY k

lemma projk_mul_projk (k : Fin T) : projk k * projk k = projk k := by
  simp [projk, mul_add, add_mul, ketbra_mul, inner_ket]

lemma pauliY_mul_pauliY (k : Fin T) : pauliY k * pauliY k = projk k := by
  simp [pauliY, projk, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, ketbra_mul, inner_ket]
  match_scalars <;> simp

lemma projk_mul_pauliY (k : Fin T) : projk k * pauliY k = pauliY k := by
  simp [pauliY, projk, mul_sub, add_mul, mul_smul_comm, ketbra_mul, inner_ket]

lemma pauliY_mul_projk (k : Fin T) : pauliY k * projk k = pauliY k := by
  simp [pauliY, projk, sub_mul, mul_add, smul_mul_assoc, ketbra_mul, inner_ket]

/-- The generator squares to the identity: it is a symmetry, so the gate it generates is the
rotation `cos t + i sin t G`. -/
lemma genOp_sq (k : Fin T) : genOp k * genOp k = 1 := by
  have h : genOp k * genOp k =
      1 - projk k + pauliY k - (projk k - projk k * projk k + projk k * pauliY k)
        + (pauliY k - pauliY k * projk k + pauliY k * pauliY k) := by
    simp only [genOp, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one]
    module
  rw [h, projk_mul_projk, projk_mul_pauliY, pauliY_mul_projk, pauliY_mul_pauliY]
  module

lemma adjoint_projk (k : Fin T) : adjoint (projk k) = projk k := by
  rw [projk, map_add, adjoint_ketbra, adjoint_ketbra]

lemma adjoint_pauliY (k : Fin T) : adjoint (pauliY k) = pauliY k := by
  rw [pauliY, map_sub, map_smulₛₗ, map_smulₛₗ, adjoint_ketbra, adjoint_ketbra]
  simp only [Complex.conj_I, neg_smul, sub_neg_eq_add]
  abel

lemma adjoint_genOp (k : Fin T) : adjoint (genOp k) = genOp k := by
  rw [genOp, map_add, map_sub, adjoint_projk, adjoint_pauliY, adjoint_one_clm]

/-- The generator is Hermitian. -/
lemma star_genOp (k : Fin T) : star (genOp k) = genOp k := by
  rw [ContinuousLinearMap.star_eq_adjoint, adjoint_genOp]

@[simp] lemma genOp_ket (k : Fin T) (b : Bool) :
    genOp k (ket k b) = ((if b then -Complex.I else Complex.I)) • ket k (!b) := by
  cases b <;> simp [genOp, projk, pauliY, ketbra, inner_ket]

@[simp] lemma genOp_ket_of_ne {k j : Fin T} (h : j ≠ k) (b : Bool) :
    genOp j (ket k b) = ket k b := by
  simp [genOp, projk, pauliY, ketbra, inner_ket_of_ne_index h]

/-- The measured observable: the Pauli `Z` of the data qubit. -/
noncomputable def trueProj (T : ℕ) : QAlg T := ∑ k : Fin T, ketbra (ket k true) (ket k true)

/-- The measured observable `Z` on the data qubit (`+1` on `|0⟩`, `-1` on `|1⟩`). -/
noncomputable def obs (T : ℕ) : QAlg T := 1 - (2 : ℂ) • trueProj T

/-- `+1` for the label bit `false`, `-1` for `true`. -/
def lsign (b : Bool) : ℝ := if b then -1 else 1

@[simp] lemma lsign_false : lsign false = 1 := rfl
@[simp] lemma lsign_true : lsign true = -1 := rfl

lemma abs_lsign (b : Bool) : |lsign b| = 1 := by cases b <;> simp [lsign]

lemma trueProj_mul_trueProj (T : ℕ) : trueProj T * trueProj T = trueProj T := by
  classical
  rw [trueProj, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl (fun k _ => Finset.sum_eq_single k (fun j _ hj => by
      rw [ketbra_mul, inner_ket_of_ne_index (Ne.symm hj), zero_smul]) (by simp))]
  simp [ketbra_mul]

lemma adjoint_trueProj (T : ℕ) : adjoint (trueProj T) = trueProj T := by
  rw [trueProj, map_sum]
  exact Finset.sum_congr rfl fun k _ => adjoint_ketbra _ _

lemma adjoint_obs (T : ℕ) : adjoint (obs T) = obs T := by
  rw [obs, map_sub, map_smulₛₗ, adjoint_trueProj, adjoint_one_clm,
    show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]

/-- The measured observable is Hermitian. -/
lemma star_obs (T : ℕ) : star (obs T) = obs T := by
  rw [ContinuousLinearMap.star_eq_adjoint, adjoint_obs]

lemma obs_sq (T : ℕ) : obs T * obs T = 1 := by
  have h : obs T * obs T = 1 - (4 : ℂ) • trueProj T + (4 : ℂ) • (trueProj T * trueProj T) := by
    simp only [obs, mul_sub, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    module
  rw [h, trueProj_mul_trueProj]
  module

@[simp] lemma obs_ket (k : Fin T) (b : Bool) : obs T (ket k b) = (lsign b : ℂ) • ket k b := by
  classical
  have h : trueProj T (ket k b) = (if b then ket k b else 0) := by
    rw [trueProj]
    rw [ContinuousLinearMap.sum_apply]
    rw [Finset.sum_eq_single k (fun j _ hj => by
        rw [ketbra_apply, inner_ket_of_ne_index hj, zero_smul]) (by simp)]
    cases b <;> simp [ketbra, inner_ket]
  simp only [obs, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply, h]
  cases b
  · simp [lsign]
  · simp [lsign]
    module

end Model

/-! ### The circuit and its measured output -/

section Circuit

variable {T : ℕ} [NeZero T]

instance : Nontrivial (QAlg T) := inferInstance

/-- The Hermitian generators of the model, as a family indexed by `ℕ` (trivial past the `T`-th
gate, which is all the circuit uses). -/
noncomputable def genSA (T : ℕ) (j : ℕ) : selfAdjoint (QAlg T) :=
  ⟨if h : j < T then genOp ⟨j, h⟩ else 0, by
    by_cases h : j < T
    · simpa [h] using star_genOp (T := T) ⟨j, h⟩
    · simp [h]⟩

omit [NeZero T] in
lemma genSA_of_lt {j : ℕ} (h : j < T) : ((genSA T j : QAlg T)) = genOp ⟨j, h⟩ := by
  simp [genSA, h]

lemma norm_genSA_le_one (j : ℕ) : ‖genSA T j‖ ≤ 1 := by
  by_cases h : j < T
  · have hval : ((genSA T j : selfAdjoint (QAlg T)) : QAlg T) = genOp ⟨j, h⟩ := genSA_of_lt h
    have : ‖((genSA T j : selfAdjoint (QAlg T)) : QAlg T)‖ = 1 := by
      rw [hval]
      exact norm_eq_one_of_sq_eq_one (star_genOp _) (genOp_sq _)
    simpa [norm_eq_one_of_sq_eq_one] using this.le
  · simp [genSA, h]

/-- The unitary implemented by the first `m` gates of the model. -/
noncomputable def modelU (θ : Fin T → ℝ) (m : ℕ) : unitary (QAlg T) :=
  circuit (fun _ => 1) (genSA T) (extendParam θ) m

omit [NeZero T] in
lemma modelU_succ (θ : Fin T → ℝ) (m : ℕ) (x : QReg T) :
    ((modelU θ (m + 1) : unitary (QAlg T)) : QAlg T) x
      = ((modelU θ m : unitary (QAlg T)) : QAlg T)
          (((gate (genSA T m) (extendParam θ m) : unitary (QAlg T)) : QAlg T) x) := by
  simp [modelU, circuit, ContinuousLinearMap.mul_apply]

omit [NeZero T] in
/-- A gate of the model, in closed form. -/
lemma model_gate_apply {j : ℕ} (hj : j < T) (t : ℝ) (x : QReg T) :
    ((gate (genSA T j) t : unitary (QAlg T)) : QAlg T) x
      = (Real.cos t : ℂ) • x + (Complex.I * (Real.sin t : ℂ)) • ((genSA T j : QAlg T) x) := by
  have hsq : ((genSA T j : QAlg T)) * ((genSA T j : QAlg T)) = 1 := by
    rw [genSA_of_lt hj]; exact genOp_sq _
  rw [gate_eq_of_sq_eq_one hsq]
  simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]

lemma norm_cos_add_I_sin (t : ℝ) : ‖(Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)‖ = 1 := by
  have h : (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) = Complex.exp ((t : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I]
    push_cast [Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I t

omit [NeZero T] in
/-- Off its own index, a gate acts on a basis state as a global phase. -/
lemma model_gate_ket_of_ne {j : ℕ} {k : Fin T} (hj : j < T) (h : j ≠ (k : ℕ)) (t : ℝ) (b : Bool) :
    ((gate (genSA T j) t : unitary (QAlg T)) : QAlg T) (ket k b)
      = ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) • ket k b := by
  rw [model_gate_apply hj, genSA_of_lt hj, genOp_ket_of_ne (by simpa [Fin.ext_iff] using h)]
  module

omit [NeZero T] in
/-- On its own index, a gate rotates the data qubit. -/
lemma model_gate_ket_self {j : ℕ} {k : Fin T} (h : j = (k : ℕ)) (t : ℝ) (b : Bool) :
    ((gate (genSA T j) t : unitary (QAlg T)) : QAlg T) (ket k b)
      = (Real.cos t : ℂ) • ket k b - ((lsign b * Real.sin t : ℝ) : ℂ) • ket k (!b) := by
  have hj : j < T := h ▸ k.2
  rw [model_gate_apply hj, genSA_of_lt hj]
  have hk : (⟨j, hj⟩ : Fin T) = k := by ext; exact h
  rw [hk, genOp_ket]
  cases b <;>
    · simp only [lsign, Bool.not_false, Bool.not_true, if_true, smul_smul]
      push_cast
      match_scalars <;> (ring_nf; try simp [Complex.I_sq])

omit [NeZero T] in
/-- Before the `k`-th gate, the circuit acts on the basis states of block `k` by a phase. -/
lemma modelU_ket_phase (θ : Fin T → ℝ) (k : Fin T) :
    ∀ m ≤ (k : ℕ), ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ b, ((modelU θ m : unitary (QAlg T)) : QAlg T) (ket k b) = c • ket k b := by
  intro m
  induction m with
  | zero =>
      intro _
      refine ⟨1, by simp, fun b => ?_⟩
      simp [modelU, circuit]
  | succ m ih =>
      intro hm
      obtain ⟨c, hc, hcb⟩ := ih (by omega)
      refine ⟨c * ((Real.cos (extendParam θ m) : ℂ)
        + Complex.I * (Real.sin (extendParam θ m) : ℂ)), by
          rw [norm_mul, hc, norm_cos_add_I_sin, one_mul], fun b => ?_⟩
      rw [modelU_succ, model_gate_ket_of_ne (by omega) (by omega), map_smul, hcb, smul_smul,
        mul_comm]

omit [NeZero T] in
/-- **The state prepared by the model on a basis-encoded record.**  Applied to the basis state
`|k⟩ ⊗ |b⟩`, the circuit produces — up to an unobservable global phase — the data qubit rotated
by the `k`-th parameter, all other gates contributing only phases. -/
lemma modelU_ket (θ : Fin T → ℝ) (k : Fin T) :
    ∀ m, (k : ℕ) < m → m ≤ T → ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ b,
      ((modelU θ m : unitary (QAlg T)) : QAlg T) (ket k b)
        = c • ((Real.cos (θ k) : ℂ) • ket k b
            - ((lsign b * Real.sin (θ k) : ℝ) : ℂ) • ket k (!b)) := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
      intro hm hmT
      rcases Nat.lt_or_ge (k : ℕ) m with hkm | hkm
      · obtain ⟨c, hc, hcb⟩ := ih hkm (by omega)
        refine ⟨c * ((Real.cos (extendParam θ m) : ℂ)
          + Complex.I * (Real.sin (extendParam θ m) : ℂ)), by
            rw [norm_mul, hc, norm_cos_add_I_sin, one_mul], fun b => ?_⟩
        rw [modelU_succ, model_gate_ket_of_ne (by omega) (by omega), map_smul, hcb, smul_smul,
          mul_comm]
      · have hmk : m = (k : ℕ) := by omega
        obtain ⟨c, hc, hcb⟩ := modelU_ket_phase θ k m (by omega)
        refine ⟨c, hc, fun b => ?_⟩
        have hθ : extendParam θ m = θ k := by
          simp [extendParam, hmk, k.2]
        rw [modelU_succ, model_gate_ket_self hmk, hθ, map_sub, map_smul, map_smul, hcb, hcb]
        module

end Circuit

/-! ### The measured output and the induced loss -/

section Loss

variable {T : ℕ} [NeZero T]

/-- The input state of the model on the record `(k, b)`: the basis encoding `|k⟩ ⊗ |b⟩`, seen as
a state functional on the algebra of observables. -/
noncomputable def stateFun (k : Fin T) (b : Bool) : QAlg T →L[ℂ] ℂ :=
  (innerSL ℂ (ket k b)).comp (ContinuousLinearMap.apply ℂ (QReg T) (ket k b))

omit [NeZero T] in
lemma stateFun_apply (k : Fin T) (b : Bool) (X : QAlg T) :
    stateFun k b X = inner ℂ (ket k b) (X (ket k b)) := rfl

omit [NeZero T] in
lemma norm_stateFun_le_one (k : Fin T) (b : Bool) : ‖stateFun k b‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X => ?_
  rw [stateFun_apply]
  have h1 : ‖(inner ℂ (ket k b) (X (ket k b)) : ℂ)‖ ≤ ‖ket k b‖ * ‖X (ket k b)‖ :=
    norm_inner_le_norm _ _
  have h2 : ‖X (ket k b)‖ ≤ ‖X‖ * ‖ket k b‖ := X.le_opNorm _
  rw [norm_ket] at h1 h2
  simp only [one_mul, mul_one] at h1 h2 ⊢
  linarith

lemma norm_obs (T : ℕ) [NeZero T] : ‖obs T‖ = 1 :=
  norm_eq_one_of_sq_eq_one (star_obs T) (obs_sq T)

omit [NeZero T] in
/-- **The measured output of the model.**  On the basis-encoded record `(k, b)` the circuit's
expectation value of the data-qubit `Z` is `± cos (2 θ_k)`: only the `k`-th trainable parameter
matters, and the label bit flips the sign. -/
theorem qubitOutput_eq (θ : Fin T → ℝ) (k : Fin T) (b : Bool) :
    qOutput (stateFun k b) (obs T) (modelU θ T) = lsign b * Real.cos (2 * θ k) := by
  obtain ⟨c, hc, hcb⟩ := modelU_ket θ k T k.2 le_rfl
  set u : QAlg T := ((modelU θ T : unitary (QAlg T)) : QAlg T) with hu
  set r : QReg T := (Real.cos (θ k) : ℂ) • ket k b
      - ((lsign b * Real.sin (θ k) : ℝ) : ℂ) • ket k (!b) with hr
  have hstar : ∀ y : QReg T, inner ℂ (ket k b) ((star u) y) = inner ℂ (u (ket k b)) y := by
    intro y
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_inner_right _ _ _
  have hval : (stateFun k b) (star u * obs T * u) = inner ℂ (u (ket k b)) (obs T (u (ket k b))) := by
    rw [stateFun_apply]
    simp only [ContinuousLinearMap.mul_apply]
    exact hstar _
  have hcc : (starRingEnd ℂ) c * c = 1 := by
    rw [mul_comm, Complex.mul_conj]
    norm_cast
    simp [Complex.normSq_eq_norm_sq, hc]
  have hinner : inner ℂ (u (ket k b)) (obs T (u (ket k b))) = inner ℂ r (obs T r) := by
    rw [hcb b, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, hcc, one_mul]
  have hobsr : obs T r = ((Real.cos (θ k) * lsign b : ℝ) : ℂ) • ket k b
      - (((lsign b * Real.sin (θ k)) * lsign (!b) : ℝ) : ℂ) • ket k (!b) := by
    rw [hr, map_sub, map_smul, map_smul, obs_ket, obs_ket, smul_smul, smul_smul]
    push_cast
    module
  have hlsign : lsign (!b) = - lsign b := by cases b <;> simp [lsign]
  have hsq : (lsign b) ^ 2 = 1 := by cases b <;> norm_num [lsign]
  have hfinal : inner ℂ r (obs T r) = ((lsign b * Real.cos (2 * θ k) : ℝ) : ℂ) := by
    rw [hr, hobsr, Real.cos_two_mul']
    cases b <;>
      · simp only [lsign, Bool.not_false, Bool.not_true, if_true, inner_sub_left,
          inner_sub_right, inner_smul_left, inner_smul_right, inner_ket,
          Complex.conj_ofReal]
        norm_num
        ring
  rw [qOutput, hval, hinner, hfinal, Complex.ofReal_re]

/-! ### The loss function -/

/-- Clipping a measured value to `[-1,1]`. -/
noncomputable def clip1 (y : ℝ) : ℝ := max (-1) (min 1 y)

lemma clip1_mem (y : ℝ) : clip1 y ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor
  · exact le_max_left _ _
  · rcases le_total y 1 with h | h <;> simp [clip1, h]

lemma clip1_eq_self {y : ℝ} (hy : |y| ≤ 1) : clip1 y = y := by
  rw [abs_le] at hy
  simp [clip1, hy.1, hy.2]

lemma abs_clip1_sub_le (y y' : ℝ) : |clip1 y - clip1 y'| ≤ |y - y'| := by
  rw [abs_le]
  constructor <;>
    · simp only [clip1]
      rcases le_total y y' with h | h <;>
        rcases abs_cases (y - y') with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp only [max_def, min_def] <;> split_ifs <;> linarith

/-- The comparison function of the model: the measured expectation value, clipped to `[-1,1]`
and rescaled to a loss in `[0,1]`.  A prediction of `+1` costs `0`, a prediction of `-1`
costs `1`. -/
noncomputable def qubitCmp (_z : Fin T × Bool) (y : ℝ) : ℝ := (1 - clip1 y) / 2

/-- **The loss of the explicit variational quantum model**, as an instance of the abstract class
`vqcLoss` to which the generalization upper bounds apply. -/
noncomputable def qubitLoss (T : ℕ) [NeZero T] :
    (Fin T → ℝ) → (Fin T × Bool) → ℝ :=
  vqcLoss (fun _ => (1 : unitary (QAlg T))) (genSA T) (fun z => stateFun z.1 z.2) (obs T) qubitCmp

/-- The loss in closed form: `(1 - b·cos 2θ_k)/2` on the record `(k, b)`. -/
theorem qubitLoss_eq (θ : Fin T → ℝ) (k : Fin T) (b : Bool) :
    qubitLoss T θ (k, b) = (1 - lsign b * Real.cos (2 * θ k)) / 2 := by
  have hout : qOutput (stateFun k b) (obs T)
      (circuit (fun _ => (1 : unitary (QAlg T))) (genSA T) (extendParam θ) T)
      = lsign b * Real.cos (2 * θ k) := qubitOutput_eq θ k b
  have habs : |lsign b * Real.cos (2 * θ k)| ≤ 1 := by
    rw [abs_mul, abs_lsign, one_mul]
    exact Real.abs_cos_le_one _
  simp only [qubitLoss, vqcLoss, qubitCmp]
  rw [hout, clip1_eq_self habs]

/-- The loss takes values in `[0,1]`. -/
theorem qubitLoss_unitLoss (θ : Fin T → ℝ) : UnitLoss (qubitLoss T θ) := by
  refine vqcLoss_unitLoss (fun z y => ?_) θ
  have h := clip1_mem y
  constructor <;> simp only [qubitCmp] <;> [linarith [h.2]; linarith [h.1]]

/-- **The model class is `1`-Lipschitz in its parameters**, with a constant that does not depend
on the dimension of the register. -/
theorem qubitLoss_paramLipschitz : ParamLipschitz (qubitLoss T) 1 := by
  have h := vqcLoss_paramLipschitz (T := T) (V := fun _ => (1 : unitary (QAlg T)))
    (G := genSA T) (state := fun z : Fin T × Bool => stateFun z.1 z.2) (O := obs T)
    (cmp := qubitCmp) (c := 1) (lam := 1 / 2)
    (fun k => norm_genSA_le_one k) (by norm_num)
    (fun z => norm_stateFun_le_one z.1 z.2)
    (fun z y y' => by
      simp only [qubitCmp]
      rw [div_sub_div_same, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      rw [show (1 - clip1 y - (1 - clip1 y')) = -(clip1 y - clip1 y') by ring, abs_neg]
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have := abs_clip1_sub_le y y'
      linarith)
  have hnorm : (1 : ℝ) / 2 * (2 * ‖obs T‖ * 1) = 1 := by rw [norm_obs]; ring
  rw [hnorm] at h
  exact h

end Loss

end QML
