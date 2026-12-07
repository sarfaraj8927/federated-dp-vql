import RequestProject.QML.DiscreteLaplace
import RequestProject.QML.PrivateERM
import RequestProject.QML.RenyiDP

/-!
# An *efficient* private learner with an excess-risk guarantee

The exponential mechanism of `RequestProject.QML.PrivateERM` gives the cleanest excess-risk bound
but has to enumerate the `(2m+1)^T` points of a grid, so nobody can run it.  This file analyses the
algorithm people actually run — **output perturbation**: train non-privately, then release the
trained parameter vector with independent noise added to each coordinate.  The cost is `O(T)` work
on top of training, and the analysis needs an extra assumption (a quadratic-growth /
strong-convexity condition on the regularized objective) which the exponential mechanism did not
need.  This is the standard trade-off in the private-ERM literature (Chaudhuri–Monteleoni–Sarwate;
Bassily–Smith–Thakurta); see `RELATED_WORK.md` §1.

Contents.

* `QML.DP.paramDist_minimizer_le` — **stability of the regularized minimizer**: if the objective
  grows quadratically around its minimizer with modulus `lam` and the two samples differ in one
  record, the two minimizers are `2L/(lam n)` apart.  The proof uses only the growth inequality,
  not differentiability or convexity.
* `QML.DP.outputPerturb`, `QML.DP.isDP_outputPerturb` — the coordinate-wise wrapped discrete
  Laplace mechanism and its **exact `ε`-differential privacy**, with `ε = α · Δ` for `Δ` the
  `ℓ¹` sensitivity of the encoded parameter.
* `QML.DP.effMech` — the efficient private learner: encode, perturb, decode.
* `QML.DP.isDP_effMech` — it is `α (2L/(lam n h) + T)`-differentially private.
* `QML.DP.effMech_excess_empRisk` — with probability at least `1 − T M e^{−α t}` its empirical
  risk exceeds that of **every** reference parameter by at most
  `reg(θ_ref) + L h T (t + 1/2)`.
* `QML.DP.effMech_excess_popRisk` — the end-to-end population-risk version, obtained by pairing
  the previous item with the uniform-convergence bound.

Rates.  Taking `h` small (it enters the guarantee only through `h T t` and through `M` inside a
logarithm), `t = log (T M/β)/α` and `α = ε lam n h/(2L)` up to the `+T` rounding term, the
guarantee is the familiar `O(L² T log(1/β)/(lam ε n) + lam B²)` shape, optimised at
`O(L B √(T log(1/β)/(ε n)))`.
-/

namespace QML

namespace FinDist

open Finset

/-- The mass a product distribution gives to a product event is the product of the masses. -/
lemma prob_piFinset {T : ℕ} {Ω : Fin T → Type*} [∀ k, Fintype (Ω k)] [∀ k, DecidableEq (Ω k)]
    (q : ∀ k, FinDist (Ω k)) (s : ∀ k, Finset (Ω k)) :
    ∑ ω ∈ Fintype.piFinset s, (FinDist.pi q).prob ω = ∏ k, ∑ x ∈ s k, (q k).prob x :=
  (Finset.prod_univ_sum s fun k x => (q k).prob x).symm

/-- Weierstrass' product inequality. -/
lemma one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ 1) : 1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hfa0 : 0 ≤ f a := h0 a (by simp)
      have hfa1 : f a ≤ 1 := h1 a (by simp)
      have hs := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      have hprod_nonneg : (0:ℝ) ≤ ∏ i ∈ s, (1 - f i) :=
        Finset.prod_nonneg fun i hi => by
          have := h1 i (Finset.mem_insert_of_mem hi); linarith
      have hsum0 : 0 ≤ ∑ i ∈ s, f i :=
        Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      nlinarith

/-- **Union bound for product distributions**: if each coordinate misses its target set with
probability at most `β`, the whole vector lands in the product set with probability at least
`1 − T β`. -/
lemma prob_piFinset_ge {T : ℕ} {Ω : Fin T → Type*} [∀ k, Fintype (Ω k)] [∀ k, DecidableEq (Ω k)]
    (q : ∀ k, FinDist (Ω k)) (s : ∀ k, Finset (Ω k)) {β : ℝ}
    (hbad : ∀ k, ∑ x ∈ (s k)ᶜ, (q k).prob x ≤ β) :
    1 - T * β ≤ ∑ ω ∈ Fintype.piFinset s, (FinDist.pi q).prob ω := by
  classical
  have hcompl : ∀ k, 1 - ∑ x ∈ s k, (q k).prob x = ∑ x ∈ (s k)ᶜ, (q k).prob x := by
    intro k
    have := (q k).prob_sum
    rw [← Finset.sum_add_sum_compl (s k) (q k).prob] at this
    linarith
  rw [prob_piFinset]
  have h0 : ∀ k : Fin T, 0 ≤ 1 - ∑ x ∈ s k, (q k).prob x := by
    intro k; rw [hcompl k]; exact Finset.sum_nonneg fun x _ => (q k).prob_nonneg x
  have h1 : ∀ k : Fin T, 1 - ∑ x ∈ s k, (q k).prob x ≤ 1 := by
    intro k
    have : 0 ≤ ∑ x ∈ s k, (q k).prob x := Finset.sum_nonneg fun x _ => (q k).prob_nonneg x
    linarith
  have hW := one_sub_sum_le_prod (Finset.univ : Finset (Fin T))
    (fun k => 1 - ∑ x ∈ s k, (q k).prob x) (fun k _ => h0 k) (fun k _ => h1 k)
  have hsum : ∑ k : Fin T, (1 - ∑ x ∈ s k, (q k).prob x) ≤ T * β := by
    calc ∑ k : Fin T, (1 - ∑ x ∈ s k, (q k).prob x) ≤ ∑ _k : Fin T, β :=
          Finset.sum_le_sum fun k _ => by rw [hcompl k]; exact hbad k
      _ = T * β := by simp [mul_comm]
  simp only [sub_sub_cancel] at hW ⊢
  linarith [hW]

end FinDist

namespace DP

open Finset

variable {Z : Type*} {T : ℕ}

/-! ### Stability of the regularized minimizer -/

/-- If two samples differ in one record, the difference of their empirical risks is itself
`2L/n`-Lipschitz in the parameter. -/
lemma abs_empRisk_diff_sub_diff_le {ℓ : (Fin T → ℝ) → Z → ℝ} {L : ℝ}
    (hLip : ParamLipschitz ℓ L) {n : ℕ} (hn : 0 < n) {S S' : Fin n → Z}
    (hnb : Neighbouring S S') (θ θ' : Fin T → ℝ) :
    |(empRisk S (ℓ θ) - empRisk S' (ℓ θ)) - (empRisk S (ℓ θ') - empRisk S' (ℓ θ'))|
      ≤ 2 * L / n * paramDist θ θ' := by
  classical
  obtain ⟨i₀, hi₀⟩ := hnb
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hdiff : ∀ g : Z → ℝ, empRisk S g - empRisk S' g = (n : ℝ)⁻¹ * (g (S i₀) - g (S' i₀)) := by
    intro g
    simp only [empRisk, ← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i₀)]
    have hzero : ∑ j ∈ Finset.univ.erase i₀, (g (S j) - g (S' j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hi₀ j (Finset.ne_of_mem_erase hj)]
      ring
    rw [hzero, zero_add]
  rw [hdiff (ℓ θ), hdiff (ℓ θ')]
  have hkey : |(n : ℝ)⁻¹ * (ℓ θ (S i₀) - ℓ θ (S' i₀)) - (n : ℝ)⁻¹ * (ℓ θ' (S i₀) - ℓ θ' (S' i₀))|
      = (n : ℝ)⁻¹ * |(ℓ θ (S i₀) - ℓ θ' (S i₀)) - (ℓ θ (S' i₀) - ℓ θ' (S' i₀))| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n : ℝ)⁻¹)]
    ring_nf
  rw [hkey]
  have h1 : |ℓ θ (S i₀) - ℓ θ' (S i₀)| ≤ L * paramDist θ θ' := hLip θ θ' _
  have h2 : |ℓ θ (S' i₀) - ℓ θ' (S' i₀)| ≤ L * paramDist θ θ' := hLip θ θ' _
  have habs : |(ℓ θ (S i₀) - ℓ θ' (S i₀)) - (ℓ θ (S' i₀) - ℓ θ' (S' i₀))|
      ≤ 2 * (L * paramDist θ θ') := by
    calc |(ℓ θ (S i₀) - ℓ θ' (S i₀)) - (ℓ θ (S' i₀) - ℓ θ' (S' i₀))|
        ≤ |ℓ θ (S i₀) - ℓ θ' (S i₀)| + |ℓ θ (S' i₀) - ℓ θ' (S' i₀)| := abs_sub _ _
      _ ≤ 2 * (L * paramDist θ θ') := by linarith
  calc (n : ℝ)⁻¹ * |(ℓ θ (S i₀) - ℓ θ' (S i₀)) - (ℓ θ (S' i₀) - ℓ θ' (S' i₀))|
      ≤ (n : ℝ)⁻¹ * (2 * (L * paramDist θ θ')) := by
        exact mul_le_mul_of_nonneg_left habs (by positivity)
    _ = 2 * L / n * paramDist θ θ' := by field_simp

/-- **Stability of the regularized empirical minimizer.**  `J S θ = R̂_S(θ) + reg θ` is assumed to
grow quadratically around its minimizer `θ* S` with modulus `lam` (this holds, with `lam = λ/T`
in the `ℓ¹` metric, for the ridge regularizer `reg θ = (λ/2)‖θ‖²` when the loss is convex).  Then
replacing one record moves the minimizer by at most `2L/(lam n)`.

No differentiability and no convexity of the loss itself are used: the proof adds the two growth
inequalities and applies the Lipschitz bound of `abs_empRisk_diff_sub_diff_le`. -/
theorem paramDist_minimizer_le {ℓ : (Fin T → ℝ) → Z → ℝ} {L lam : ℝ} (hL0 : 0 ≤ L)
    (hLip : ParamLipschitz ℓ L) {n : ℕ} (hn : 0 < n) (hlam : 0 < lam)
    (reg : (Fin T → ℝ) → ℝ) (θstar : (Fin n → Z) → Fin T → ℝ)
    (hgrowth : ∀ (S : Fin n → Z) (θ : Fin T → ℝ),
      (empRisk S (ℓ (θstar S)) + reg (θstar S)) + lam / 2 * (paramDist θ (θstar S)) ^ 2
        ≤ empRisk S (ℓ θ) + reg θ)
    {S S' : Fin n → Z} (hnb : Neighbouring S S') :
    paramDist (θstar S) (θstar S') ≤ 2 * L / (lam * n) := by
  have hsym : paramDist (θstar S') (θstar S) = paramDist (θstar S) (θstar S') :=
    paramDist_comm _ _
  have h1 := hgrowth S (θstar S')
  have h2 := hgrowth S' (θstar S)
  rw [hsym] at h1
  set d := paramDist (θstar S) (θstar S') with hd
  have hd0 : 0 ≤ d := paramDist_nonneg _ _
  -- adding the two growth inequalities cancels the regularizer
  have hsum : lam * d ^ 2
      ≤ (empRisk S (ℓ (θstar S')) - empRisk S' (ℓ (θstar S')))
        - (empRisk S (ℓ (θstar S)) - empRisk S' (ℓ (θstar S))) := by linarith
  have hlip := abs_empRisk_diff_sub_diff_le hLip hn hnb (θstar S') (θstar S)
  rw [hsym] at hlip
  have hlip' : (empRisk S (ℓ (θstar S')) - empRisk S' (ℓ (θstar S')))
      - (empRisk S (ℓ (θstar S)) - empRisk S' (ℓ (θstar S)))
      ≤ 2 * L / n * d := (abs_le.1 hlip).2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases eq_or_lt_of_le hd0 with h0 | hpos
  · rw [← h0]
    positivity
  · have hchain : lam * d ^ 2 ≤ 2 * L / n * d := le_trans hsum hlip'
    have hkey : lam * d ^ 2 * n ≤ 2 * L * d := by
      calc lam * d ^ 2 * n ≤ (2 * L / n * d) * n :=
            mul_le_mul_of_nonneg_right hchain hn'.le
        _ = 2 * L * d := by field_simp
    rw [le_div_iff₀ (by positivity : (0:ℝ) < lam * n)]
    nlinarith [hkey, hpos]

/-! ### The output-perturbation mechanism -/

variable {M : ℕ} [NeZero M]

/-- **Output perturbation**: add independent wrapped discrete Laplace noise of rate `α` to each
coordinate of the integer-encoded parameter `base S`. -/
noncomputable def outputPerturb {n : ℕ} (α : ℝ) (base : (Fin n → Z) → Fin T → ZMod M) :
    (Fin n → Z) → FinDist (Fin T → ZMod M) :=
  fun S => FinDist.pi fun k => dlap M α (base S k)

/-- **Privacy of output perturbation.**  If changing one record moves the encoded parameter by at
most `Δ` in the (circular) `ℓ¹` metric, the mechanism is exactly `α Δ`-differentially private. -/
theorem isDP_outputPerturb {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (base : (Fin n → Z) → Fin T → ZMod M) {Δ : ℝ}
    (hsens : ∀ S S' : Fin n → Z, Neighbouring S S' →
      ∑ k, (cdist (base S k - base S' k) : ℝ) ≤ Δ) :
    IsDP (outputPerturb (M := M) α base) (α * Δ) := by
  intro S S' hnb ω
  have hstep : ∀ k, (dlap M α (base S k)).prob (ω k)
      ≤ Real.exp (α * cdist (base S k - base S' k)) * (dlap M α (base S' k)).prob (ω k) :=
    fun k => dlap_prob_le hα _ _ _
  calc (outputPerturb (M := M) α base S).prob ω
      = ∏ k, (dlap M α (base S k)).prob (ω k) := rfl
    _ ≤ ∏ k, (Real.exp (α * cdist (base S k - base S' k)) *
          (dlap M α (base S' k)).prob (ω k)) := by
        refine Finset.prod_le_prod (fun k _ => (dlap M α (base S k)).prob_nonneg _)
          (fun k _ => hstep k)
    _ = (∏ k, Real.exp (α * cdist (base S k - base S' k))) *
          ∏ k, (dlap M α (base S' k)).prob (ω k) := Finset.prod_mul_distrib
    _ = Real.exp (α * ∑ k, (cdist (base S k - base S' k) : ℝ)) *
          ∏ k, (dlap M α (base S' k)).prob (ω k) := by
        rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ Real.exp (α * Δ) * ∏ k, (dlap M α (base S' k)).prob (ω k) := by
        refine mul_le_mul_of_nonneg_right ?_
          (Finset.prod_nonneg fun k _ => (dlap M α (base S' k)).prob_nonneg _)
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hsens S S' hnb) hα)
    _ = Real.exp (α * Δ) * (outputPerturb (M := M) α base S').prob ω := rfl

/-! ### Encoding and decoding -/

/-- Encode a real parameter vector as a vector of alphabet elements, with resolution `h`. -/
noncomputable def encode (h : ℝ) (M : ℕ) [NeZero M] (θ : Fin T → ℝ) : Fin T → ZMod M :=
  fun k => ((round (θ k / h) : ℤ) : ZMod M)

/-- Decode an alphabet vector back to a real parameter vector. -/
noncomputable def decode (h : ℝ) (M : ℕ) [NeZero M] (o : Fin T → ZMod M) : Fin T → ℝ :=
  fun k => h * signedRep (o k)

omit [NeZero M] in
lemma cdist_natCast_le (j : ℕ) : cdist ((j : ℕ) : ZMod M) ≤ j := by
  have hval : ((j : ℕ) : ZMod M).val = j % M := ZMod.val_natCast (n := M) j
  have h1 : cdist ((j : ℕ) : ZMod M) ≤ ((j : ℕ) : ZMod M).val := cdist_le_val _
  have h2 : j % M ≤ j := Nat.mod_le _ _
  omega

lemma cdist_intCast_le (d : ℤ) : cdist ((d : ℤ) : ZMod M) ≤ d.natAbs := by
  rcases lt_or_ge d 0 with hd | hd
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, d = -(j : ℤ) := ⟨(-d).toNat, by omega⟩
    have hcast : ((-(j : ℤ) : ℤ) : ZMod M) = -((j : ℕ) : ZMod M) := by push_cast; ring
    rw [hcast, cdist_neg]
    simpa using cdist_natCast_le (M := M) j
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, d = (j : ℤ) := ⟨d.toNat, by omega⟩
    have hcast : (((j : ℤ)) : ZMod M) = ((j : ℕ) : ZMod M) := by push_cast; ring
    rw [hcast]
    simpa using cdist_natCast_le (M := M) j

/-- **No wrap-around.**  If the encoded value is inside the middle half of the alphabet and the
noise is small, the signed representative of the sum is the sum of the representatives. -/
lemma signedRep_add_of_small {K : ℕ} (hM : M = 4 * K + 1) {i : ℤ} (hi : |i| ≤ K) {e : ZMod M}
    (he : cdist e ≤ K) : signedRep ((i : ZMod M) + e) = i + signedRep e := by
  set a : ℤ := signedRep ((i : ZMod M) + e) with ha
  set c : ℤ := i + signedRep e with hc
  have hcast : ((a : ℤ) : ZMod M) = ((c : ℤ) : ZMod M) := by
    rw [ha, intCast_signedRep, hc]
    push_cast
    rw [intCast_signedRep]
  have hdvd : (M : ℤ) ∣ (a - c) := by
    have := (ZMod.intCast_eq_intCast_iff a c M).1 hcast
    exact (Int.ModEq.dvd this.symm)
  have hA : |a| ≤ 2 * K := by
    have h1 : |a| = (cdist ((i : ZMod M) + e) : ℤ) := abs_signedRep _
    have h2 : 2 * cdist ((i : ZMod M) + e) ≤ M := two_mul_cdist_le _
    omega
  have hC : |c| ≤ 2 * K := by
    have h1 : |signedRep e| = (cdist e : ℤ) := abs_signedRep _
    have : |signedRep e| ≤ (K : ℤ) := by rw [h1]; exact_mod_cast he
    calc |c| ≤ |i| + |signedRep e| := abs_add_le _ _
      _ ≤ K + K := add_le_add hi this
      _ = 2 * K := by ring
  have hlt : |a - c| < M := by
    have := abs_sub a c
    have hM' : (M : ℤ) = 4 * K + 1 := by exact_mod_cast hM
    omega
  have : a - c = 0 := Int.eq_zero_of_abs_lt_dvd hdvd hlt
  omega

/-! ### The efficient private learner -/

/-- Rounding to a grid of resolution `h` is `1`-stable up to one grid step. -/
lemma natAbs_round_sub_round_le (a b : ℝ) :
    (((round a - round b : ℤ)).natAbs : ℝ) ≤ |a - b| + 1 := by
  have hcast : (((round a - round b : ℤ)).natAbs : ℝ)
      = |((round a : ℤ) : ℝ) - ((round b : ℤ) : ℝ)| := by
    have h : ((round a : ℤ) : ℝ) - ((round b : ℤ) : ℝ) = (((round a - round b : ℤ)) : ℝ) := by
      push_cast; ring
    rw [h, ← Int.cast_abs, Int.abs_eq_natAbs]
    simp
  rw [hcast]
  have ha : |(a - (round a : ℤ) : ℝ)| ≤ 1 / 2 := abs_sub_round a
  have hb : |(b - (round b : ℤ) : ℝ)| ≤ 1 / 2 := abs_sub_round b
  have := abs_sub_abs_le_abs_sub ((round a : ℤ) : ℝ) ((round b : ℤ) : ℝ)
  have htri : |((round a : ℤ) : ℝ) - ((round b : ℤ) : ℝ)|
      ≤ |((round a : ℤ) : ℝ) - a| + |a - b| + |b - ((round b : ℤ) : ℝ)| := by
    calc |((round a : ℤ) : ℝ) - ((round b : ℤ) : ℝ)|
        ≤ |((round a : ℤ) : ℝ) - a| + |a - ((round b : ℤ) : ℝ)| := abs_sub_le _ _ _
      _ ≤ |((round a : ℤ) : ℝ) - a| + (|a - b| + |b - ((round b : ℤ) : ℝ)|) := by
          gcongr
          exact abs_sub_le _ _ _
      _ = |((round a : ℤ) : ℝ) - a| + |a - b| + |b - ((round b : ℤ) : ℝ)| := by ring
  rw [abs_sub_comm ((round a : ℤ) : ℝ) a] at htri
  linarith

/-- **The efficient private learner**: encode the (non-privately) trained parameter on a grid of
resolution `h`, add independent wrapped discrete Laplace noise of rate `α` to each coordinate, and
release.  Decoding (`decode`) is post-processing, so it is free. -/
noncomputable def effMech (h : ℝ) (M : ℕ) [NeZero M] (α : ℝ) {n : ℕ}
    (θstar : (Fin n → Z) → Fin T → ℝ) : (Fin n → Z) → FinDist (Fin T → ZMod M) :=
  outputPerturb α fun S => encode h M (θstar S)

/-- **Privacy of the efficient learner.**  If the non-private training map is `Δp`-stable in the
`ℓ¹` parameter metric, the released vector is `α (Δp/h + T)`-differentially private.  The additive
`T` is the price of deterministic rounding; it is harmless because `h` may be taken as small as
one likes (`h` enters the utility bound multiplicatively and the alphabet size `M` only inside a
logarithm). -/
theorem isDP_effMech {n : ℕ} {α h Δp : ℝ} (hα : 0 ≤ α) (hh : 0 < h)
    (θstar : (Fin n → Z) → Fin T → ℝ)
    (hstab : ∀ S S' : Fin n → Z, Neighbouring S S' → paramDist (θstar S) (θstar S') ≤ Δp) :
    IsDP (effMech h M α θstar) (α * (Δp / h + T)) := by
  refine isDP_outputPerturb hα _ ?_
  intro S S' hnb
  have hcoord : ∀ k, (cdist (encode h M (θstar S) k - encode h M (θstar S') k) : ℝ)
      ≤ |θstar S k - θstar S' k| / h + 1 := by
    intro k
    have hsub : encode h M (θstar S) k - encode h M (θstar S') k
        = (((round (θstar S k / h) - round (θstar S' k / h) : ℤ)) : ZMod M) := by
      simp only [encode]
      push_cast
      ring
    have hc : cdist (encode h M (θstar S) k - encode h M (θstar S') k)
        ≤ ((round (θstar S k / h) - round (θstar S' k / h) : ℤ)).natAbs := by
      rw [hsub]; exact cdist_intCast_le _
    have hc' : (cdist (encode h M (θstar S) k - encode h M (θstar S') k) : ℝ)
        ≤ (((round (θstar S k / h) - round (θstar S' k / h) : ℤ)).natAbs : ℝ) := by
      exact_mod_cast hc
    refine hc'.trans ?_
    have := natAbs_round_sub_round_le (θstar S k / h) (θstar S' k / h)
    have hdiv : |θstar S k / h - θstar S' k / h| = |θstar S k - θstar S' k| / h := by
      rw [div_sub_div_same, abs_div, abs_of_pos hh]
    linarith [this, hdiv ▸ this]
  calc ∑ k, (cdist (encode h M (θstar S) k - encode h M (θstar S') k) : ℝ)
      ≤ ∑ k, (|θstar S k - θstar S' k| / h + 1) := Finset.sum_le_sum fun k _ => hcoord k
    _ = paramDist (θstar S) (θstar S') / h + T := by
        rw [Finset.sum_add_distrib]
        simp [paramDist, Finset.sum_div]
    _ ≤ Δp / h + T := by
        have hst := hstab S S' hnb
        gcongr

/-- **A Rényi (zCDP-style) accountant for the efficient mechanism.**  Because the mechanism is
*purely* `ε`-differentially private, it is also `(a, a²ε²/(2(a−1)))`-Rényi private at every order,
and `QML.DP.isRDP_adaptiveDist` then adds the Rényi parameters over the rounds of a federated
protocol — the accountant a DP-SGD-style analysis would use, without any `δ` inflation per round.
-/
theorem isRDP_effMech {n : ℕ} {α h Δp a : ℝ} (hα : 0 ≤ α) (hh : 0 < h) (ha : 1 < a)
    (hpos : 0 < α * (Δp / h + T)) (θstar : (Fin n → Z) → Fin T → ℝ)
    (hstab : ∀ S S' : Fin n → Z, Neighbouring S S' → paramDist (θstar S) (θstar S') ≤ Δp) :
    IsRDP (effMech h M α θstar) a
      (a ^ 2 * (α * (Δp / h + T)) ^ 2 / (2 * (a - 1))) :=
  (isDP_effMech hα hh θstar hstab).isRDP hpos ha

/-- The event that no coordinate of the noise exceeds `t` in circular distance. -/
noncomputable def goodOutputs (M : ℕ) [NeZero M] (b : Fin T → ZMod M) (t : ℕ) :
    ∀ _k : Fin T, Finset (ZMod M) :=
  fun k => Finset.univ.filter fun x => cdist (x - b k) < t

/-- **The noise is small with high probability.** -/
theorem prob_goodOutputs_ge {α : ℝ} (hα : 0 ≤ α) (b : Fin T → ZMod M) (t : ℕ) :
    1 - T * (M * Real.exp (-(α * t)))
      ≤ ∑ ω ∈ Fintype.piFinset (goodOutputs M b t),
          (FinDist.pi fun k => dlap M α (b k)).prob ω := by
  classical
  refine FinDist.prob_piFinset_ge _ _ fun k => ?_
  have hset : (goodOutputs M b t k)ᶜ
      = Finset.univ.filter fun o : ZMod M => t ≤ cdist (o - b k) := by
    ext x
    simp [goodOutputs, Finset.mem_filter, not_lt]
  rw [hset]
  exact dlap_tail_le hα (b k) t

/-- **Decoding is faithful on the good event.**  If the encoded parameter fits inside the middle
half of the alphabet and every coordinate of the noise is at most `t`, the decoded parameter is
within `h T (t + 1/2)` of the trained parameter in the `ℓ¹` metric. -/
theorem paramDist_decode_le {K : ℕ} (hM : M = 4 * K + 1) {h : ℝ} (hh : 0 < h) {t : ℕ}
    (ht : t ≤ K) (θ : Fin T → ℝ) (hθ : ∀ k, |round (θ k / h)| ≤ (K : ℤ))
    {ω : Fin T → ZMod M} (hω : ω ∈ Fintype.piFinset (goodOutputs M (encode h M θ) t)) :
    paramDist (decode h M ω) θ ≤ h * T * (t + 1 / 2) := by
  classical
  have hcoord : ∀ k, |decode h M ω k - θ k| ≤ h * (t + 1 / 2) := by
    intro k
    have hmem := (Fintype.mem_piFinset.1 hω) k
    have hlt : cdist (ω k - encode h M θ k) < t := by
      simpa [goodOutputs] using hmem
    have hsplit : ω k = ((round (θ k / h) : ℤ) : ZMod M) + (ω k - encode h M θ k) := by
      simp [encode]
    have hsr : signedRep (ω k)
        = round (θ k / h) + signedRep (ω k - encode h M θ k) := by
      conv_lhs => rw [hsplit]
      refine signedRep_add_of_small hM (hθ k) ?_
      omega
    have habs : |((signedRep (ω k - encode h M θ k) : ℤ) : ℝ)| ≤ (t : ℝ) := by
      have h1 : |signedRep (ω k - encode h M θ k)| = (cdist (ω k - encode h M θ k) : ℤ) :=
        abs_signedRep _
      have h2 : (cdist (ω k - encode h M θ k) : ℤ) ≤ (t : ℤ) := by exact_mod_cast hlt.le
      have : |signedRep (ω k - encode h M θ k)| ≤ (t : ℤ) := by rw [h1]; exact h2
      calc |((signedRep (ω k - encode h M θ k) : ℤ) : ℝ)|
          = ((|signedRep (ω k - encode h M θ k)| : ℤ) : ℝ) := by push_cast [Int.cast_abs]; ring
        _ ≤ ((t : ℤ) : ℝ) := by exact_mod_cast this
        _ = (t : ℝ) := by push_cast; ring
    have hround : |((round (θ k / h) : ℤ) : ℝ) - θ k / h| ≤ 1 / 2 := by
      have := abs_sub_round (θ k / h)
      rwa [abs_sub_comm] at this
    have hdec : decode h M ω k - θ k
        = h * (((signedRep (ω k - encode h M θ k) : ℤ) : ℝ))
          + h * (((round (θ k / h) : ℤ) : ℝ) - θ k / h) := by
      simp only [decode, hsr]
      push_cast
      field_simp
      ring
    rw [hdec]
    calc |h * (((signedRep (ω k - encode h M θ k) : ℤ) : ℝ))
            + h * (((round (θ k / h) : ℤ) : ℝ) - θ k / h)|
        ≤ |h * (((signedRep (ω k - encode h M θ k) : ℤ) : ℝ))|
            + |h * (((round (θ k / h) : ℤ) : ℝ) - θ k / h)| := abs_add_le _ _
      _ = h * |((signedRep (ω k - encode h M θ k) : ℤ) : ℝ)|
            + h * |((round (θ k / h) : ℤ) : ℝ) - θ k / h| := by
          rw [abs_mul, abs_mul, abs_of_pos hh]
      _ ≤ h * (t : ℝ) + h * (1 / 2) := by gcongr
      _ = h * (t + 1 / 2) := by ring
  calc paramDist (decode h M ω) θ = ∑ k, |decode h M ω k - θ k| := rfl
    _ ≤ ∑ _k : Fin T, h * (t + 1 / 2) := Finset.sum_le_sum fun k _ => hcoord k
    _ = h * T * (t + 1 / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp
        ring


/-- The decoded parameter always lies in the cube of half-width `2 h K`. -/
lemma decode_mem_paramCube {K : ℕ} (hM : M = 4 * K + 1) {h : ℝ} (hh : 0 < h)
    (ω : Fin T → ZMod M) {Bbig : ℝ} (hB : h * (2 * K) ≤ Bbig) :
    decode h M ω ∈ paramCube T Bbig := by
  intro k
  have hc : 2 * cdist (ω k) ≤ M := two_mul_cdist_le _
  have hcK : (cdist (ω k) : ℝ) ≤ 2 * K := by
    have : cdist (ω k) ≤ 2 * K := by omega
    exact_mod_cast this
  have habs : |((signedRep (ω k) : ℤ) : ℝ)| = (cdist (ω k) : ℝ) := by
    have h1 : |signedRep (ω k)| = (cdist (ω k) : ℤ) := abs_signedRep _
    calc |((signedRep (ω k) : ℤ) : ℝ)| = ((|signedRep (ω k)| : ℤ) : ℝ) := by
          rw [← Int.cast_abs]
      _ = (cdist (ω k) : ℝ) := by rw [h1]; push_cast; ring
  calc |decode h M ω k| = h * |((signedRep (ω k) : ℤ) : ℝ)| := by
        simp only [decode]
        rw [abs_mul, abs_of_pos hh]
    _ = h * (cdist (ω k) : ℝ) := by rw [habs]
    _ ≤ h * (2 * K) := by gcongr
    _ ≤ Bbig := hB

/-- On the good event the empirical risk of the released model is almost optimal. -/
lemma empRisk_decode_le_of_good {ℓ : (Fin T → ℝ) → Z → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ParamLipschitz ℓ L) {n : ℕ} {h : ℝ} (hh : 0 < h)
    {K : ℕ} (hM : M = 4 * K + 1) {t : ℕ} (ht : t ≤ K)
    (reg : (Fin T → ℝ) → ℝ) (hreg0 : ∀ θ, 0 ≤ reg θ) (θstar : (Fin n → Z) → Fin T → ℝ)
    (hmin : ∀ (S : Fin n → Z) (θ : Fin T → ℝ),
      empRisk S (ℓ (θstar S)) + reg (θstar S) ≤ empRisk S (ℓ θ) + reg θ)
    (S : Fin n → Z) (hfit : ∀ k, |round (θstar S k / h)| ≤ (K : ℤ)) (θref : Fin T → ℝ)
    {ω : Fin T → ZMod M} (hω : ω ∈ Fintype.piFinset (goodOutputs M (encode h M (θstar S)) t)) :
    empRisk S (ℓ (decode h M ω))
      ≤ empRisk S (ℓ θref) + reg θref + L * (h * T * (t + 1 / 2)) := by
  have hd : paramDist (decode h M ω) (θstar S) ≤ h * T * (t + 1 / 2) :=
    paramDist_decode_le hM hh ht _ hfit hω
  have hlip := abs_empRisk_sub_empRisk_le hL0 hLip S (decode h M ω) (θstar S)
  have hstep : empRisk S (ℓ (decode h M ω)) ≤ empRisk S (ℓ (θstar S)) + L * (h * T * (t + 1 / 2)) := by
    have h1 := (abs_le.1 hlip).2
    have : L * paramDist (decode h M ω) (θstar S) ≤ L * (h * T * (t + 1 / 2)) := by
      exact mul_le_mul_of_nonneg_left hd hL0
    linarith
  have hopt := hmin S θref
  have := hreg0 (θstar S)
  linarith

/-- **Excess empirical risk of the efficient private learner.**  With probability at least
`1 − T M e^{−α t}` over its own randomness, the released model's empirical risk exceeds that of
*every* reference parameter by at most `reg(θ_ref) + L h T (t + 1/2)`. -/
theorem effMech_excess_empRisk {ℓ : (Fin T → ℝ) → Z → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ParamLipschitz ℓ L) {n : ℕ} {α h : ℝ} (hα : 0 ≤ α) (hh : 0 < h)
    {K : ℕ} (hM : M = 4 * K + 1) {t : ℕ} (ht : t ≤ K)
    (reg : (Fin T → ℝ) → ℝ) (hreg0 : ∀ θ, 0 ≤ reg θ) (θstar : (Fin n → Z) → Fin T → ℝ)
    (hmin : ∀ (S : Fin n → Z) (θ : Fin T → ℝ),
      empRisk S (ℓ (θstar S)) + reg (θstar S) ≤ empRisk S (ℓ θ) + reg θ)
    (S : Fin n → Z) (hfit : ∀ k, |round (θstar S k / h)| ≤ (K : ℤ)) (θref : Fin T → ℝ) :
    1 - T * (M * Real.exp (-(α * t)))
      ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin T → ZMod M =>
            empRisk S (ℓ (decode h M ω))
              ≤ empRisk S (ℓ θref) + reg θref + L * (h * T * (t + 1 / 2))),
          (effMech h M α θstar S).prob ω := by
  classical
  refine le_trans (prob_goodOutputs_ge hα (encode h M (θstar S)) t) ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => (effMech h M α θstar S).prob_nonneg ω)
  intro ω hω
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  exact empRisk_decode_le_of_good hL0 hLip hh hM ht reg hreg0 θstar hmin S hfit θref hω

/-- **End-to-end excess population risk for the efficient private learner.**  Pairing the previous
theorem with a uniform-convergence guarantee on the sample gives a population-risk bound for a
mechanism that can actually be run: `O(L h T t)` optimisation error, `reg(θ_ref)` regularisation
bias, and `2 gap` statistical error, at privacy cost `α (Δp/h + T)`. -/
theorem effMech_excess_popRisk [MeasurableSpace Z] (D : MeasureTheory.Measure Z)
    {ℓ : (Fin T → ℝ) → Z → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ParamLipschitz ℓ L) {n : ℕ} {α h : ℝ} (hα : 0 ≤ α) (hh : 0 < h)
    {K : ℕ} (hM : M = 4 * K + 1) {t : ℕ} (ht : t ≤ K)
    (reg : (Fin T → ℝ) → ℝ) (hreg0 : ∀ θ, 0 ≤ reg θ) (θstar : (Fin n → Z) → Fin T → ℝ)
    (hmin : ∀ (S : Fin n → Z) (θ : Fin T → ℝ),
      empRisk S (ℓ (θstar S)) + reg (θstar S) ≤ empRisk S (ℓ θ) + reg θ)
    (S : Fin n → Z) (hfit : ∀ k, |round (θstar S k / h)| ≤ (K : ℤ))
    {Bbig gap : ℝ} (hBbig : h * (2 * K) ≤ Bbig)
    (huc : ∀ θ ∈ paramCube T Bbig, |empRisk S (ℓ θ) - popRisk D (ℓ θ)| ≤ gap)
    {θref : Fin T → ℝ} (href : θref ∈ paramCube T Bbig) :
    1 - T * (M * Real.exp (-(α * t)))
      ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin T → ZMod M =>
            popRisk D (ℓ (decode h M ω))
              ≤ popRisk D (ℓ θref) + reg θref + L * (h * T * (t + 1 / 2)) + 2 * gap),
          (effMech h M α θstar S).prob ω := by
  classical
  refine le_trans (prob_goodOutputs_ge hα (encode h M (θstar S)) t) ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => (effMech h M α θstar S).prob_nonneg ω)
  intro ω hω
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  have hemp := empRisk_decode_le_of_good hL0 hLip hh hM ht reg hreg0 θstar hmin S hfit θref hω
  have hcube := decode_mem_paramCube hM hh ω hBbig
  have h1 := abs_le.1 (huc _ hcube)
  have h2 := abs_le.1 (huc _ href)
  linarith [h1.1, h1.2, h2.1, h2.2]

end DP

end QML
