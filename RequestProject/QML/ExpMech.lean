import RequestProject.QML.ApproxDP

/-!
# The exponential mechanism

A concretely specified private training algorithm.  Given a *utility* `u S o` of an output `o` on
a data set `S`, the exponential mechanism releases `o` with probability proportional to
`exp (η * u S o)`.

* `isDP_expMech` : if the utility has per-record sensitivity `Δ`, the mechanism is `2 η Δ`-DP.
* `expMech_utility` : with probability at least `1 - β` the released output has utility within
  `log (|Ω| / β) / η` of any reference output.

Together these give the classical trade-off: privacy `ε = 2 η Δ` costs utility
`log(|Ω|/β) / η = 2 Δ log(|Ω|/β) / ε`.  For empirical risk minimization over a finite parameter
grid the sensitivity is `Δ = 1/n`, so the price of privacy is `2 log(|Ω|/β)/(ε n)`.
-/

namespace QML

namespace DP

open Finset FinDist

variable {Z Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- The normalising constant of the exponential mechanism. -/
noncomputable def expMechNorm (u : Ω → ℝ) (η : ℝ) : ℝ := ∑ o, Real.exp (η * u o)

lemma expMechNorm_pos (u : Ω → ℝ) (η : ℝ) : 0 < expMechNorm u η := by
  refine Finset.sum_pos (fun o _ => Real.exp_pos _) ?_
  exact Finset.univ_nonempty

/-- **The exponential mechanism** with inverse temperature `η` for the utility `u`. -/
noncomputable def expMech {n : ℕ} (u : (Fin n → Z) → Ω → ℝ) (η : ℝ) :
    (Fin n → Z) → FinDist Ω := fun S =>
  { prob := fun o => Real.exp (η * u S o) / expMechNorm (u S) η
    prob_nonneg := fun o =>
      div_nonneg (Real.exp_pos _).le (expMechNorm_pos (u S) η).le
    prob_sum := by
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt (expMechNorm_pos (u S) η)) }

/-- **Privacy of the exponential mechanism.**  If changing one record changes the utility of every
output by at most `Δ`, the exponential mechanism is `2 η Δ`-differentially private. -/
theorem isDP_expMech {n : ℕ} (u : (Fin n → Z) → Ω → ℝ) {η Δ : ℝ} (hη : 0 ≤ η)
    (hsens : ∀ S S' : Fin n → Z, Neighbouring S S' → ∀ o, |u S o - u S' o| ≤ Δ) :
    IsDP (expMech u η) (2 * η * Δ) := by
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

/-- **Utility of the exponential mechanism.**  The probability of releasing an output whose
utility falls short of that of a reference output `o₀` by more than `s` is at most
`|Ω| * exp (-η s)`. -/
theorem expMech_utility {n : ℕ} (u : (Fin n → Z) → Ω → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (S : Fin n → Z) (o₀ : Ω) (s : ℝ) :
    ∑ o ∈ Finset.univ.filter (fun o => u S o ≤ u S o₀ - s), (expMech u η S).prob o
      ≤ (Fintype.card Ω : ℝ) * Real.exp (-(η * s)) := by
  classical
  have hZ : 0 < expMechNorm (u S) η := expMechNorm_pos _ _
  have hZlow : Real.exp (η * u S o₀) ≤ expMechNorm (u S) η := by
    unfold expMechNorm
    exact Finset.single_le_sum (f := fun o => Real.exp (η * u S o))
      (fun o _ => (Real.exp_pos _).le) (Finset.mem_univ o₀)
  have hterm : ∀ o ∈ Finset.univ.filter (fun o => u S o ≤ u S o₀ - s),
      (expMech u η S).prob o ≤ Real.exp (-(η * s)) := by
    intro o ho
    simp only [Finset.mem_filter] at ho
    have h1 : Real.exp (η * u S o) ≤ Real.exp (-(η * s)) * Real.exp (η * u S o₀) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [ho.2]
    show Real.exp (η * u S o) / expMechNorm (u S) η ≤ Real.exp (-(η * s))
    rw [div_le_iff₀ hZ]
    calc Real.exp (η * u S o) ≤ Real.exp (-(η * s)) * Real.exp (η * u S o₀) := h1
      _ ≤ Real.exp (-(η * s)) * expMechNorm (u S) η := by
          exact mul_le_mul_of_nonneg_left hZlow (Real.exp_pos _).le
  calc ∑ o ∈ Finset.univ.filter (fun o => u S o ≤ u S o₀ - s), (expMech u η S).prob o
      ≤ ∑ _o ∈ Finset.univ.filter (fun o => u S o ≤ u S o₀ - s), Real.exp (-(η * s)) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.univ.filter (fun o => u S o ≤ u S o₀ - s)).card : ℝ) * Real.exp (-(η * s)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card Ω : ℝ) * Real.exp (-(η * s)) := by
        have : ((Finset.univ.filter (fun o => u S o ≤ u S o₀ - s)).card : ℝ)
            ≤ (Fintype.card Ω : ℝ) := by
          exact_mod_cast Finset.card_filter_le _ _
        exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le

/-- The complementary (good-event) form of `expMech_utility`: with probability at least
`1 - |Ω| exp (-η s)` the released output has utility at least `u S o₀ - s`. -/
theorem expMech_utility_good {n : ℕ} (u : (Fin n → Z) → Ω → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (S : Fin n → Z) (o₀ : Ω) (s : ℝ) :
    1 - (Fintype.card Ω : ℝ) * Real.exp (-(η * s))
      ≤ ∑ o ∈ Finset.univ.filter (fun o => u S o₀ - s < u S o), (expMech u η S).prob o := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun o => u S o ≤ u S o₀ - s) (fun o => (expMech u η S).prob o)
  rw [(expMech u η S).prob_sum] at hsplit
  simp only [not_le] at hsplit
  have hbad := expMech_utility u hη S o₀ s
  linarith [hsplit, hbad]

/-- Expectation form of the utility guarantee for a `[0,1]`-valued objective: if `g o` is the
loss of output `o`, bounded in `[0,1]`, and `g` differs from `-u` only by a constant, then the
expected loss of the released output exceeds the loss of the reference output by at most
`s + |Ω| exp (-η s)`. -/
theorem expMech_expect_le {n : ℕ} (u : (Fin n → Z) → Ω → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (S : Fin n → Z) (g : Ω → ℝ) (hg0 : ∀ o, 0 ≤ g o) (hg1 : ∀ o, g o ≤ 1)
    (hgu : ∀ o, u S o = -g o) (o₀ : Ω) {s : ℝ} (hs : 0 ≤ s) :
    (expMech u η S).expect g ≤ g o₀ + s + (Fintype.card Ω : ℝ) * Real.exp (-(η * s)) := by
  classical
  set q := expMech u η S with hq
  set bad := Finset.univ.filter (fun o => u S o ≤ u S o₀ - s) with hbaddef
  have hsplit : q.expect g
      = ∑ o ∈ bad, q.prob o * g o + ∑ o ∈ Finset.univ.filter (fun o => ¬ (u S o ≤ u S o₀ - s)),
          q.prob o * g o := by
    rw [FinDist.expect, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun o => u S o ≤ u S o₀ - s) (fun o => q.prob o * g o)]
  have hbadmass : ∑ o ∈ bad, q.prob o ≤ (Fintype.card Ω : ℝ) * Real.exp (-(η * s)) :=
    expMech_utility u hη S o₀ s
  have hbadsum : ∑ o ∈ bad, q.prob o * g o ≤ (Fintype.card Ω : ℝ) * Real.exp (-(η * s)) := by
    calc ∑ o ∈ bad, q.prob o * g o ≤ ∑ o ∈ bad, q.prob o := by
          refine Finset.sum_le_sum fun o _ => ?_
          nlinarith [q.prob_nonneg o, hg1 o, hg0 o]
      _ ≤ (Fintype.card Ω : ℝ) * Real.exp (-(η * s)) := hbadmass
  have hgoodsum : ∑ o ∈ Finset.univ.filter (fun o => ¬ (u S o ≤ u S o₀ - s)), q.prob o * g o
      ≤ g o₀ + s := by
    have hle : ∀ o ∈ Finset.univ.filter (fun o => ¬ (u S o ≤ u S o₀ - s)),
        q.prob o * g o ≤ q.prob o * (g o₀ + s) := by
      intro o ho
      simp only [Finset.mem_filter, not_le] at ho
      have : g o ≤ g o₀ + s := by
        have h1 := hgu o
        have h2 := hgu o₀
        nlinarith [ho.2]
      exact mul_le_mul_of_nonneg_left this (q.prob_nonneg o)
    calc ∑ o ∈ Finset.univ.filter (fun o => ¬ (u S o ≤ u S o₀ - s)), q.prob o * g o
        ≤ ∑ o ∈ Finset.univ.filter (fun o => ¬ (u S o ≤ u S o₀ - s)), q.prob o * (g o₀ + s) :=
          Finset.sum_le_sum hle
      _ = (∑ o ∈ Finset.univ.filter (fun o => ¬ (u S o ≤ u S o₀ - s)), q.prob o) * (g o₀ + s) := by
          rw [Finset.sum_mul]
      _ ≤ 1 * (g o₀ + s) := by
          refine mul_le_mul_of_nonneg_right ?_ (by nlinarith [hg0 o₀])
          calc (∑ o ∈ Finset.univ.filter (fun o => ¬ (u S o ≤ u S o₀ - s)), q.prob o)
              ≤ ∑ o, q.prob o := Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset _ _) (fun o _ _ => q.prob_nonneg o)
            _ = 1 := q.prob_sum
      _ = g o₀ + s := one_mul _
  linarith [hsplit.le, hsplit.ge, hbadsum, hgoodsum]

end DP

end QML
