import RequestProject.QML.Risk

/-!
# Differential privacy for collaborative (federated) learners

We work with finitely supported distributions, which is the natural setting for a mechanism that
releases a message from a finite alphabet (a rounded / discretised gradient or parameter vector,
or the finitely many measurement outcomes of a quantum device).

Contents:

* `FinDist`, `FinDist.expect`: finite distributions and expectations;
* `DP.Neighbouring`, `DP.IsDP`: the `ε`-differential privacy condition for a randomized algorithm
  `A : (Fin n → Z) → FinDist Ω`;
* `DP.IsDP.map`: post-processing does not weaken privacy;
* `DP.isDP_pi_of_local`: **parallel composition** — if `m` parties each privatize their own
  disjoint block of data with parameter `ε`, the joint release is still `ε`-differentially
  private;
* `DP.isDP_randomizedResponse`: randomized response, a concrete mechanism satisfying the
  definition;
* `DP.IsDP.prod`: **basic (sequential) composition** — releasing two independent mechanisms on the
  same data costs `ε₁ + ε₂`;
* `DP.dp_expected_generalization_le`: **privacy implies generalization** — the expected
  generalization gap of an `ε`-differentially private learner is at most `exp ε - 1`.  This bound
  is independent of the capacity of the model class, and is the mechanism-based counterpart of the
  uniform-convergence bound of `RequestProject.QML.UniformConvergence`.
-/

namespace QML

open Finset

/-- A probability distribution on a finite type. -/
structure FinDist (α : Type*) [Fintype α] where
  /-- The probability mass function. -/
  prob : α → ℝ
  prob_nonneg : ∀ a, 0 ≤ prob a
  prob_sum : ∑ a, prob a = 1

namespace FinDist

variable {α β ι : Type*} [Fintype α] [Fintype β]

/-- Expectation of a real function under a finite distribution. -/
def expect (q : FinDist α) (f : α → ℝ) : ℝ := ∑ a, q.prob a * f a

lemma expect_nonneg (q : FinDist α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) : 0 ≤ q.expect f :=
  Finset.sum_nonneg fun a _ => mul_nonneg (q.prob_nonneg a) (hf a)

lemma expect_le_of_le (q : FinDist α) {f : α → ℝ} {c : ℝ} (hf : ∀ a, f a ≤ c) :
    q.expect f ≤ c := by
  calc q.expect f ≤ ∑ a, q.prob a * c :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hf a) (q.prob_nonneg a)
    _ = c := by rw [← Finset.sum_mul, q.prob_sum, one_mul]

lemma expect_mono (q : FinDist α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    q.expect f ≤ q.expect g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (q.prob_nonneg a)

lemma expect_finset_sum (q : FinDist α) (s : Finset ι) (f : ι → α → ℝ) :
    q.expect (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, q.expect (f i) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma expect_const_mul (q : FinDist α) (c : ℝ) (f : α → ℝ) :
    q.expect (fun a => c * f a) = c * q.expect f := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The pushforward of a finite distribution along a map (post-processing). -/
noncomputable def map [DecidableEq β] (q : FinDist α) (φ : α → β) : FinDist β where
  prob b := ∑ a ∈ Finset.univ.filter fun a => φ a = b, q.prob a
  prob_nonneg _ := Finset.sum_nonneg fun a _ => q.prob_nonneg a
  prob_sum := by
    rw [Finset.sum_fiberwise_of_maps_to (fun a _ => Finset.mem_univ (φ a)) q.prob]
    exact q.prob_sum

/-- The product of finitely many finite distributions (independent coordinates). -/
def pi {m : ℕ} {Ω : Fin m → Type*} [∀ j, Fintype (Ω j)] (q : ∀ j, FinDist (Ω j)) :
    FinDist (∀ j, Ω j) where
  prob ω := ∏ j, (q j).prob (ω j)
  prob_nonneg ω := Finset.prod_nonneg fun j _ => (q j).prob_nonneg _
  prob_sum := by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
    simp [FinDist.prob_sum]

end FinDist

namespace DP

open FinDist

variable {Z Ω : Type*} [Fintype Ω]

/-- Two data sets are neighbouring if they differ in at most one record. -/
def Neighbouring {n : ℕ} (S S' : Fin n → Z) : Prop := ∃ i, ∀ j, j ≠ i → S j = S' j

lemma Neighbouring.symm {n : ℕ} {S S' : Fin n → Z} (h : Neighbouring S S') :
    Neighbouring S' S := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, fun j hj => (hi j hj).symm⟩

lemma neighbouring_update {n : ℕ} (S : Fin n → Z) (i : Fin n) (z : Z) :
    Neighbouring (Function.update S i z) S :=
  ⟨i, fun _ hj => Function.update_of_ne hj _ _⟩

/-- `A` is `ε`-differentially private. -/
def IsDP {n : ℕ} (A : (Fin n → Z) → FinDist Ω) (ε : ℝ) : Prop :=
  ∀ S S' : Fin n → Z, Neighbouring S S' → ∀ o, (A S).prob o ≤ Real.exp ε * (A S').prob o

/-- Differential privacy transfers to expectations of nonnegative functions. -/
lemma IsDP.expect_le {n : ℕ} {A : (Fin n → Z) → FinDist Ω} {ε : ℝ} (hA : IsDP A ε)
    {S S' : Fin n → Z} (h : Neighbouring S S') {f : Ω → ℝ} (hf : ∀ o, 0 ≤ f o) :
    (A S).expect f ≤ Real.exp ε * (A S').expect f := by
  rw [FinDist.expect, FinDist.expect, Finset.mul_sum]
  refine Finset.sum_le_sum fun o _ => ?_
  calc (A S).prob o * f o ≤ (Real.exp ε * (A S').prob o) * f o :=
        mul_le_mul_of_nonneg_right (hA S S' h o) (hf o)
    _ = Real.exp ε * ((A S').prob o * f o) := by ring

/-- **Post-processing**: any (deterministic) function of the output of an `ε`-DP mechanism is
`ε`-DP. -/
theorem IsDP.map {n : ℕ} {A : (Fin n → Z) → FinDist Ω} {ε : ℝ} (hA : IsDP A ε)
    {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] (φ : Ω → Ω') :
    IsDP (fun S => (A S).map φ) ε := by
  intro S S' h o
  simp only [FinDist.map, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => hA S S' h a

/-- Mechanism `A` only reads the records of the data set that belong to block `j` of the
partition `part`. -/
def LocalTo {n m : ℕ} (part : Fin n → Fin m) (j : Fin m) {Ω : Type*} [Fintype Ω]
    (A : (Fin n → Z) → FinDist Ω) : Prop :=
  ∀ S S' : Fin n → Z, (∀ i, part i = j → S i = S' i) → A S = A S'

/-- **Parallel composition.** The records of the data set are partitioned between `m` parties by
`part`; party `j` reads only its own records and releases the output of its own `ε`-DP mechanism
`A j`, independently of the others.  The joint release is again `ε`-differentially private —
the privacy budget does *not* accumulate over the parties. -/
theorem isDP_pi_of_local {n m : ℕ} (part : Fin n → Fin m) {Ω : Fin m → Type*}
    [∀ j, Fintype (Ω j)] (A : ∀ j : Fin m, (Fin n → Z) → FinDist (Ω j)) {ε : ℝ}
    (hloc : ∀ j, LocalTo part j (A j)) (hA : ∀ j, IsDP (A j) ε) :
    IsDP (fun S => FinDist.pi fun j => A j S) ε := by
  classical
  intro S S' hnb ω
  obtain ⟨i₀, hi₀⟩ := hnb
  set j₀ := part i₀ with hj₀def
  have hfact : ∀ j, j ≠ j₀ → (A j S).prob (ω j) = (A j S').prob (ω j) := by
    intro j hj
    have : A j S = A j S' := by
      refine hloc j S S' fun i hi => ?_
      refine hi₀ i ?_
      rintro rfl
      exact hj (by rw [hj₀def, hi])
    rw [this]
  have hj₀ : (A j₀ S).prob (ω j₀) ≤ Real.exp ε * (A j₀ S').prob (ω j₀) :=
    hA j₀ S S' ⟨i₀, hi₀⟩ _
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
          (Real.exp ε * (A j₀ S').prob (ω j₀)) := mul_le_mul_of_nonneg_left hj₀ hnn
    _ = Real.exp ε * ((∏ j ∈ Finset.univ.erase j₀, (A j S').prob (ω j)) *
          (A j₀ S').prob (ω j₀)) := by ring

/-- **Basic (sequential) composition** for two mechanisms run on the same data set with
independent randomness. -/
theorem IsDP.prod {n : ℕ} {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    {A₁ : (Fin n → Z) → FinDist Ω₁} {A₂ : (Fin n → Z) → FinDist Ω₂} {ε₁ ε₂ : ℝ}
    (h₁ : IsDP A₁ ε₁) (h₂ : IsDP A₂ ε₂) (S S' : Fin n → Z) (h : Neighbouring S S') (o : Ω₁ × Ω₂) :
    (A₁ S).prob o.1 * (A₂ S).prob o.2 ≤
      Real.exp (ε₁ + ε₂) * ((A₁ S').prob o.1 * (A₂ S').prob o.2) := by
  have hn₂ : 0 ≤ (A₂ S).prob o.2 := (A₂ S).prob_nonneg _
  have hn₂' : 0 ≤ (A₂ S').prob o.2 := (A₂ S').prob_nonneg _
  have hexp : (0 : ℝ) ≤ Real.exp ε₁ := (Real.exp_pos _).le
  calc (A₁ S).prob o.1 * (A₂ S).prob o.2
      ≤ (Real.exp ε₁ * (A₁ S').prob o.1) * (Real.exp ε₂ * (A₂ S').prob o.2) :=
        mul_le_mul (h₁ S S' h o.1) (h₂ S S' h o.2) hn₂
          (mul_nonneg hexp ((A₁ S').prob_nonneg _))
    _ = Real.exp (ε₁ + ε₂) * ((A₁ S').prob o.1 * (A₂ S').prob o.2) := by
        rw [Real.exp_add]; ring

/-! ### A concrete mechanism: randomized response -/

/-- **Randomized response.** A party answers a binary query `q` truthfully with probability `p`
and lies with probability `1 - p`.  This is the basic building block of local differential
privacy, and the mechanism a quantum device implements for free when a single shot of a `±1`
observable is reported. -/
noncomputable def randomizedResponse {n : ℕ} (q : (Fin n → Z) → Bool) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : (Fin n → Z) → FinDist Bool := fun S =>
  { prob := fun b => if b = q S then p else 1 - p
    prob_nonneg := by
      intro b
      by_cases h : b = q S <;> simp [h] <;> linarith
    prob_sum := by
      cases q S <;> simp }

/-- Randomized response with truth probability `p ∈ [1/2, 1)` is `log (p / (1 - p))`-differentially
private — for *any* binary query, however sensitive. -/
theorem isDP_randomizedResponse {n : ℕ} (q : (Fin n → Z) → Bool) {p : ℝ} (hp : 1 / 2 ≤ p)
    (hp1 : p < 1) :
    IsDP (randomizedResponse q p (by linarith) hp1.le) (Real.log (p / (1 - p))) := by
  have h1p : (0 : ℝ) < 1 - p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hexp : Real.exp (Real.log (p / (1 - p))) = p / (1 - p) :=
    Real.exp_log (by positivity)
  have hcancel : p / (1 - p) * (1 - p) = p := div_mul_cancel₀ _ (ne_of_gt h1p)
  have hself : p ≤ p / (1 - p) * p := by
    have h1 : (1 : ℝ) ≤ p / (1 - p) := (one_le_div h1p).2 (by linarith)
    nlinarith
  intro S S' _ o
  rw [hexp]
  show (if o = q S then p else 1 - p) ≤ p / (1 - p) * (if o = q S' then p else 1 - p)
  by_cases h : o = q S
  · rw [if_pos h]
    by_cases h' : o = q S'
    · rw [if_pos h']; exact hself
    · rw [if_neg h', hcancel]
  · rw [if_neg h]
    by_cases h' : o = q S'
    · rw [if_pos h']; linarith
    · rw [if_neg h', hcancel]; linarith

/-! ### Privacy implies generalization -/

variable [Fintype Z]

/-- The distribution of an i.i.d. sample of size `n`. -/
def sampleDist (D : FinDist Z) (n : ℕ) : FinDist (Fin n → Z) := FinDist.pi fun _ : Fin n => D

lemma sampleDist_prob (D : FinDist Z) (n : ℕ) (S : Fin n → Z) :
    (sampleDist D n).prob S = ∏ i, D.prob (S i) := rfl

/-- The expected loss of the (random) output of `A` trained on `S`, evaluated at the point `z`. -/
def outLoss {n : ℕ} (A : (Fin n → Z) → FinDist Ω) (ℓ : Ω → Z → ℝ) (S : Fin n → Z) (z : Z) : ℝ :=
  (A S).expect fun o => ℓ o z

omit [Fintype Z] in
lemma outLoss_nonneg {n : ℕ} (A : (Fin n → Z) → FinDist Ω) {ℓ : Ω → Z → ℝ}
    (hℓ : ∀ o, UnitLoss (ℓ o)) (S : Fin n → Z) (z : Z) : 0 ≤ outLoss A ℓ S z :=
  (A S).expect_nonneg fun o => (hℓ o).nonneg z

/-- The joint weight of a sample together with one extra fresh data point. -/
def pairWeight (D : FinDist Z) {n : ℕ} (p : (Fin n → Z) × Z) : ℝ :=
  (sampleDist D n).prob p.1 * D.prob p.2

lemma pairWeight_nonneg (D : FinDist Z) {n : ℕ} (p : (Fin n → Z) × Z) : 0 ≤ pairWeight D p :=
  mul_nonneg ((sampleDist D n).prob_nonneg _) (D.prob_nonneg _)

/-- Replacing the `i`-th record of a sample by a fresh independent draw preserves the joint
weight: the map `(S, z) ↦ (S[i ← z], S i)` is measure preserving. -/
lemma pairWeight_swap (D : FinDist Z) {n : ℕ} (i : Fin n) (S : Fin n → Z) (z : Z) :
    pairWeight D (Function.update S i z, S i) = pairWeight D (S, z) := by
  classical
  simp only [pairWeight, sampleDist_prob]
  rw [← Finset.prod_erase_mul Finset.univ (fun j => D.prob (Function.update S i z j))
        (Finset.mem_univ i),
      ← Finset.prod_erase_mul Finset.univ (fun j => D.prob (S j)) (Finset.mem_univ i)]
  have hupd : ∏ j ∈ Finset.univ.erase i, D.prob (Function.update S i z j)
      = ∏ j ∈ Finset.univ.erase i, D.prob (S j) :=
    Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hupd, Function.update_self]
  ring

/-- The resampling involution `(S, z) ↦ (S[i ← z], S i)` on sample/fresh-point pairs. -/
def swapEquiv {n : ℕ} (i : Fin n) : ((Fin n → Z) × Z) ≃ ((Fin n → Z) × Z) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by
    ext j
    · simp only [Function.update_idem]
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    · simp
  right_inv p := by
    ext j
    · simp only [Function.update_idem]
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    · simp

section

variable {n : ℕ} (D : FinDist Z) (A : (Fin n → Z) → FinDist Ω) (ℓ : Ω → Z → ℝ)

/-- The expected population risk of the privatized learner, written as a sum over
sample/fresh-point pairs. -/
lemma expect_popRisk_eq :
    (sampleDist D n).expect (fun S => (A S).expect fun o => D.expect (ℓ o))
      = ∑ p : (Fin n → Z) × Z, pairWeight D p * outLoss A ℓ p.1 p.2 := by
  have hinner : ∀ S : Fin n → Z, ((A S).expect fun o => D.expect (ℓ o))
      = ∑ z, D.prob z * outLoss A ℓ S z := by
    intro S
    simp only [FinDist.expect, outLoss, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun o _ => by ring
  rw [Fintype.sum_prod_type, FinDist.expect]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hinner S, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by simp [pairWeight, mul_assoc]

/-- The expected empirical risk of the privatized learner. -/
lemma expect_empRisk_eq :
    (sampleDist D n).expect (fun S => (A S).expect fun o => empRisk S (ℓ o))
      = (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ S : Fin n → Z,
          (sampleDist D n).prob S * outLoss A ℓ S (S i) := by
  have hinner : ∀ S : Fin n → Z, ((A S).expect fun o => empRisk S (ℓ o))
      = (n : ℝ)⁻¹ * ∑ i, outLoss A ℓ S (S i) := by
    intro S
    have h1 : ((A S).expect fun o => (n : ℝ)⁻¹ * ∑ i, ℓ o (S i))
        = (n : ℝ)⁻¹ * (A S).expect fun o => ∑ i, ℓ o (S i) :=
      (A S).expect_const_mul _ _
    have h2 : ((A S).expect fun o => ∑ i, ℓ o (S i)) = ∑ i, outLoss A ℓ S (S i) :=
      (A S).expect_finset_sum Finset.univ fun i o => ℓ o (S i)
    simpa [empRisk, outLoss, h2] using h1
  calc (sampleDist D n).expect (fun S => (A S).expect fun o => empRisk S (ℓ o))
      = ∑ S : Fin n → Z, ∑ i : Fin n,
          (n : ℝ)⁻¹ * ((sampleDist D n).prob S * outLoss A ℓ S (S i)) := by
        rw [FinDist.expect]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [hinner S, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i : Fin n, ∑ S : Fin n → Z,
          (n : ℝ)⁻¹ * ((sampleDist D n).prob S * outLoss A ℓ S (S i)) := Finset.sum_comm
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ S : Fin n → Z,
          (sampleDist D n).prob S * outLoss A ℓ S (S i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

/-- Averaging over a fresh data point does not change a quantity that does not depend on it. -/
lemma sum_pairWeight_eq (i : Fin n) :
    ∑ p : (Fin n → Z) × Z, pairWeight D p * outLoss A ℓ p.1 (p.1 i)
      = ∑ S : Fin n → Z, (sampleDist D n).prob S * outLoss A ℓ S (S i) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [pairWeight]
  rw [← Finset.sum_mul, ← Finset.mul_sum, D.prob_sum, mul_one]

/-- The key exchangeability step: by the resampling involution and the privacy guarantee, the
expected loss on a *fresh* point is at most `exp ε` times the expected loss on the `i`-th
*training* point. -/
lemma sum_fresh_le_exp_mul_sum_train {ε : ℝ} (hA : IsDP A ε) (hℓ : ∀ o, UnitLoss (ℓ o))
    (i : Fin n) :
    ∑ p : (Fin n → Z) × Z, pairWeight D p * outLoss A ℓ p.1 p.2
      ≤ Real.exp ε * ∑ p : (Fin n → Z) × Z, pairWeight D p * outLoss A ℓ p.1 (p.1 i) := by
  classical
  have hswap : ∑ p : (Fin n → Z) × Z, pairWeight D p * outLoss A ℓ p.1 p.2
      = ∑ p : (Fin n → Z) × Z,
          pairWeight D p * outLoss A ℓ (Function.update p.1 i p.2) (p.1 i) := by
    refine Fintype.sum_equiv (swapEquiv (Z := Z) i) _ _ ?_
    rintro ⟨S, z⟩
    have hupd : Function.update (Function.update S i z) i (S i) = S := by
      rw [Function.update_idem, Function.update_eq_self]
    simp only [swapEquiv, Equiv.coe_fn_mk]
    rw [hupd, Function.update_self, pairWeight_swap]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have hdp : outLoss A ℓ (Function.update p.1 i p.2) (p.1 i)
      ≤ Real.exp ε * outLoss A ℓ p.1 (p.1 i) :=
    hA.expect_le (neighbouring_update p.1 i p.2) fun o => (hℓ o).nonneg _
  calc pairWeight D p * outLoss A ℓ (Function.update p.1 i p.2) (p.1 i)
      ≤ pairWeight D p * (Real.exp ε * outLoss A ℓ p.1 (p.1 i)) :=
        mul_le_mul_of_nonneg_left hdp (pairWeight_nonneg D p)
    _ = Real.exp ε * (pairWeight D p * outLoss A ℓ p.1 (p.1 i)) := by ring

/-- **Differential privacy implies generalization (multiplicative form).**

If a learner is `ε`-differentially private and its loss takes values in `[0,1]`, then its expected
population risk is at most `exp ε` times its expected empirical risk.  No assumption is made on
the hypothesis class: the bound is purely a consequence of the privacy of the mechanism. -/
theorem dp_expected_popRisk_le (hn : 0 < n) {ε : ℝ} (hA : IsDP A ε) (hℓ : ∀ o, UnitLoss (ℓ o)) :
    (sampleDist D n).expect (fun S => (A S).expect fun o => D.expect (ℓ o)) ≤
      Real.exp ε *
        (sampleDist D n).expect (fun S => (A S).expect fun o => empRisk S (ℓ o)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set LHS := ∑ p : (Fin n → Z) × Z, pairWeight D p * outLoss A ℓ p.1 p.2 with hLHS
  have hstep : ∀ i : Fin n,
      LHS ≤ Real.exp ε * ∑ S : Fin n → Z, (sampleDist D n).prob S * outLoss A ℓ S (S i) := by
    intro i
    have := sum_fresh_le_exp_mul_sum_train D A ℓ hA hℓ i
    rwa [sum_pairWeight_eq D A ℓ i] at this
  have hsum : (n : ℝ) * LHS ≤ Real.exp ε * ∑ i : Fin n, ∑ S : Fin n → Z,
      (sampleDist D n).prob S * outLoss A ℓ S (S i) := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hstep i)
    rw [Finset.sum_const, ← Finset.mul_sum] at this
    simpa [nsmul_eq_mul] using this
  rw [expect_popRisk_eq D A ℓ, expect_empRisk_eq D A ℓ, ← hLHS]
  calc LHS = (n : ℝ)⁻¹ * ((n : ℝ) * LHS) := by field_simp
    _ ≤ (n : ℝ)⁻¹ * (Real.exp ε * ∑ i : Fin n, ∑ S : Fin n → Z,
          (sampleDist D n).prob S * outLoss A ℓ S (S i)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = Real.exp ε * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∑ S : Fin n → Z,
          (sampleDist D n).prob S * outLoss A ℓ S (S i)) := by ring

/-- **Differential privacy implies generalization (additive form).**

The expected generalization gap of an `ε`-differentially private learner with `[0,1]`-valued loss
is at most `exp ε - 1 ≈ ε` for small `ε`.  Note that this bound involves neither the number of
parameters of the model nor the sample size. -/
theorem dp_expected_generalization_le (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) (hA : IsDP A ε)
    (hℓ : ∀ o, UnitLoss (ℓ o)) :
    (sampleDist D n).expect (fun S => (A S).expect fun o => D.expect (ℓ o))
      - (sampleDist D n).expect (fun S => (A S).expect fun o => empRisk S (ℓ o))
      ≤ Real.exp ε - 1 := by
  set R := (sampleDist D n).expect (fun S => (A S).expect fun o => empRisk S (ℓ o)) with hR
  have hmul := dp_expected_popRisk_le D A ℓ hn hA hℓ
  have hR0 : 0 ≤ R := by
    refine (sampleDist D n).expect_nonneg fun S => ?_
    exact (A S).expect_nonneg fun o => empRisk_nonneg S (hℓ o)
  have hR1 : R ≤ 1 := by
    refine (sampleDist D n).expect_le_of_le fun S => ?_
    exact (A S).expect_le_of_le fun o => empRisk_le_one S (hℓ o)
  have hexp : 1 ≤ Real.exp ε := Real.one_le_exp hε
  nlinarith [hmul, hR0, hR1, hexp]

end

end DP

end QML
