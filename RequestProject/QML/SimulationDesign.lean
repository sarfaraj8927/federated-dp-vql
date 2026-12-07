import RequestProject.QML.FiniteShot
import RequestProject.QML.Numerics

/-!
# How to size a simulation

The theorems of this development bound a *population* risk.  A simulation — a state-vector
simulator, a sampling simulator, or hardware — can only report two estimates of it: an average over
finitely many held-out data points, each of which is itself an average over finitely many
measurement shots.  Before one can say that a measured curve confirms or contradicts a proved
bound, one has to know how large those two numbers must be.

This file turns the concentration inequalities of `RequestProject.QML.Concentration` and
`RequestProject.QML.FiniteShot` into **explicit design rules** for exactly that purpose.

* `QML.two_exp_neg_le_of_log_le` — the arithmetic step: `2 e^{−2Mt²} ≤ δ` as soon as
  `log(2/δ) ≤ 2Mt²`.
* `QML.shotCount_design` — a shot budget: if `log(2/δ) ≤ 2 n N t²`, the shot-estimated empirical
  risk of a model is within `t` of its ideal (infinite-shot, i.e. state-vector) value except with
  probability `δ`.  Only the **product** `nN` — the total number of circuit executions — appears,
  so at fixed accuracy it is irrelevant how the shot budget is split across the data points.
* `QML.testSetSize_design` — a test-set budget: `log(2/δ) ≤ 2 n t²` points make the held-out
  empirical risk a `t`-accurate estimate of the population risk except with probability `δ`.
* `QML.simulation_total_error` — the deterministic triangle inequality that combines them.
* `QML.simulation_design` — the resulting statement: with a shot budget meeting the rule, the
  quantity a sampling simulator actually prints is within `t + gap` of the population risk except
  with probability `δ`, where `gap` is the accuracy of the held-out sample.
* `QML.shotCount_design_numeric`, `QML.testSetSize_design_numeric` — a proved concrete instance:
  `20 000` held-out points and `20` shots per point (`400 000` circuit executions, or `20 000` if
  the state vector supplies the exact expectation values) certify an accuracy of `±0.01` at
  confidence `95%`.

The practical reading is in `SIMULATION_PLAN.md`.
-/

namespace QML

open MeasureTheory

/-- The arithmetic behind every design rule: a Hoeffding tail `2 e^{−2Mt²}` is at most `δ`
precisely when the exponent dominates `log (2/δ)`. -/
theorem two_exp_neg_le_of_log_le {M t δ : ℝ} (hδ : 0 < δ)
    (h : Real.log (2 / δ) ≤ 2 * M * t ^ 2) :
    2 * Real.exp (-(2 * M * t ^ 2)) ≤ δ := by
  have hpos : (0 : ℝ) < 2 / δ := by positivity
  have hle : Real.exp (-(2 * M * t ^ 2)) ≤ Real.exp (-Real.log (2 / δ)) :=
    Real.exp_le_exp.2 (by linarith)
  have hval : Real.exp (-Real.log (2 / δ)) = δ / 2 := by
    rw [Real.exp_neg, Real.exp_log hpos]
    field_simp
  calc 2 * Real.exp (-(2 * M * t ^ 2)) ≤ 2 * Real.exp (-Real.log (2 / δ)) := by linarith
    _ = δ := by rw [hval]; ring

variable {Z : Type*} [MeasurableSpace Z]

omit [MeasurableSpace Z] in
/-- **Shot budget.**  If the total number of circuit executions `n N` satisfies
`log (2/δ) ≤ 2 n N t²`, then except with probability `δ` over the device's randomness the
shot-estimated empirical risk is within `t` of the ideal empirical risk that an exact state-vector
simulation would return.

Note that `n` and `N` enter only through their product: for a fixed target accuracy the total
number of circuit executions is what matters, not how it is divided between data points and
repetitions. -/
theorem shotCount_design {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (ν : Fin n × Fin N → Measure ℝ) [∀ p, IsProbabilityMeasure (ν p)]
    (hb : ∀ p, ∀ᵐ x ∂(ν p), x ∈ Set.Icc (0 : ℝ) 1)
    (g : Z → ℝ) (S : Fin n → Z) (hmean : ∀ p, ∫ x, x ∂(ν p) = g (S p.1))
    {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ)
    (hdesign : Real.log (2 / δ) ≤ 2 * ((n * N : ℕ) : ℝ) * t ^ 2) :
    (Measure.pi ν).real {ω : Fin n × Fin N → ℝ | t ≤ |shotEmpRisk ω - empRisk S g|} ≤ δ := by
  refine (measureReal_abs_shotEmpRisk_sub_empRisk_ge_le hn hN ν hb g S hmean ht).trans ?_
  have := two_exp_neg_le_of_log_le (M := ((n * N : ℕ) : ℝ)) (t := t) hδ hdesign
  calc 2 * Real.exp (-2 * ((n * N : ℕ) : ℝ) * t ^ 2)
      = 2 * Real.exp (-(2 * ((n * N : ℕ) : ℝ) * t ^ 2)) := by ring_nf
    _ ≤ δ := this

/-- **Test-set budget.**  `log (2/δ) ≤ 2 n t²` held-out points make the held-out empirical risk a
`t`-accurate estimate of the population risk, except with probability `δ` over the draw of the test
set. -/
theorem testSetSize_design {n : ℕ} (hn : 0 < n) (D : Measure Z) [IsProbabilityMeasure D]
    {g : Z → ℝ} (hgm : Measurable g) (hg : UnitLoss g) {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ)
    (hdesign : Real.log (2 / δ) ≤ 2 * (n : ℝ) * t ^ 2) :
    (sampleMeasure D n).real {S | t ≤ |empRisk S g - popRisk D g|} ≤ δ := by
  refine (measureReal_abs_empRisk_sub_popRisk_ge_le D hn hgm hg ht).trans ?_
  have := two_exp_neg_le_of_log_le (M := (n : ℝ)) (t := t) hδ hdesign
  calc 2 * Real.exp (-2 * (n : ℝ) * t ^ 2)
      = 2 * Real.exp (-(2 * (n : ℝ) * t ^ 2)) := by ring_nf
    _ ≤ δ := this

/-- The two error sources add: what a sampling simulator prints differs from the population risk by
at most the shot error plus the test-set error. -/
theorem simulation_total_error {n N : ℕ} {ω : Fin n × Fin N → ℝ} {S : Fin n → Z} {g : Z → ℝ}
    {D : Measure Z} {t s : ℝ}
    (hshot : |shotEmpRisk ω - empRisk S g| ≤ t) (hsample : |empRisk S g - popRisk D g| ≤ s) :
    |shotEmpRisk ω - popRisk D g| ≤ t + s := by
  have h : shotEmpRisk ω - popRisk D g
      = (shotEmpRisk ω - empRisk S g) + (empRisk S g - popRisk D g) := by ring
  calc |shotEmpRisk ω - popRisk D g|
      ≤ |shotEmpRisk ω - empRisk S g| + |empRisk S g - popRisk D g| := by
        rw [h]; exact abs_add_le _ _
    _ ≤ t + s := by linarith

/-- **The design theorem.**  Fix a held-out sample on which the empirical risk is `gap`-accurate
(guaranteed with the test-set size of `QML.testSetSize_design`, or uniformly over the parameter cube
by `QML.federated_vqc_generalization`).  If the shot budget satisfies `log (2/δ) ≤ 2 n N t²`, then
except with probability `δ` over the device's randomness the number the simulation prints — the
shot-estimated risk — is within `t + gap` of the true population risk.

This is what licenses reading a simulated curve as evidence about a proved bound: the measured value
and the bound may be compared at resolution `t + gap`, no finer. -/
theorem simulation_design {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (D : Measure Z) (ν : Fin n × Fin N → Measure ℝ) [∀ p, IsProbabilityMeasure (ν p)]
    (hb : ∀ p, ∀ᵐ x ∂(ν p), x ∈ Set.Icc (0 : ℝ) 1)
    (g : Z → ℝ) (S : Fin n → Z) (hmean : ∀ p, ∫ x, x ∂(ν p) = g (S p.1))
    {t gap δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ)
    (hgap : |empRisk S g - popRisk D g| ≤ gap)
    (hdesign : Real.log (2 / δ) ≤ 2 * ((n * N : ℕ) : ℝ) * t ^ 2) :
    (Measure.pi ν).real
        {ω : Fin n × Fin N → ℝ | t + gap < |shotEmpRisk ω - popRisk D g|} ≤ δ := by
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (shotCount_design hn hN ν hb g S hmean ht hδ hdesign)
  intro ω hω
  by_contra hcon
  have hshot : |shotEmpRisk ω - empRisk S g| ≤ t := le_of_not_ge (by simpa using hcon)
  exact absurd (simulation_total_error hshot hgap) (not_le.2 hω)

/-! ### A concrete simulation size

Target: an accuracy of `±0.01` on the reported risk, at confidence `95%` (`δ = 1/20`), from a
sampling simulator. -/

/-- `20` shots on each of `1000` data points — `20 000` circuit executions — meet the shot design
rule at accuracy `t = 1/100` and confidence `δ = 1/20`. -/
theorem shotCount_design_numeric :
    Real.log (2 / (1 / 20 : ℝ)) ≤ 2 * ((1000 * 20 : ℕ) : ℝ) * (1 / 100 : ℝ) ^ 2 := by
  have h40 : Real.log 40 ≤ 4 := log_le_nat (by norm_num) (by norm_num)
  norm_num
  linarith

/-- `20 000` held-out points meet the test-set design rule at accuracy `t = 1/100` and confidence
`δ = 1/20`. -/
theorem testSetSize_design_numeric :
    Real.log (2 / (1 / 20 : ℝ)) ≤ 2 * ((20000 : ℕ) : ℝ) * (1 / 100 : ℝ) ^ 2 := by
  have h40 : Real.log 40 ≤ 4 := log_le_nat (by norm_num) (by norm_num)
  norm_num
  linarith

end QML
