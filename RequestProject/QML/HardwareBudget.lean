import RequestProject.QML.SimulationDesign
import RequestProject.QML.ShotNoise

/-!
# Sizing and reading a *hardware* run

`RequestProject.QML.SimulationDesign` says how large a simulation must be before a measured curve
may be compared with a proved bound.  A run on a real device differs from a sampling simulator in
exactly two ways that matter for that comparison, and this file handles both.

* **A systematic device offset.**  What a QPU reports is not the ideal shot average: gate
  infidelity, readout error, leakage and calibration drift move it by some amount `b` which is
  *not* averaged away by taking more shots.  `QML.hardware_total_error` and
  `QML.hardware_design` add that offset to the resolution: a device number may be compared with a
  proved population-risk bound at resolution `b + t + gap` and no finer, where `t` is the shot
  resolution of `QML.shotCount_design` and `gap` the accuracy of the held-out sample.  The
  experimental consequence is that the calibration campaign which measures `b` is a *prerequisite*
  of the physics run, not an accessory to it.
* **Readout error changes the shot-noise privacy parameter — in the safe direction.**
  `QML.DP.isDP_shotMechanism` assumes the single-shot success probability lies in `[μ, 1-μ]` with
  per-record sensitivity `Δ`.  On hardware what is sampled is the *readout-distorted* probability
  `p ↦ (1-2r)p + r` for a symmetric flip rate `r`.  `QML.DP.isDP_shotMechanism_readout` shows the
  distorted probability satisfies the hypotheses with the improved constants
  `μ_r = (1-2r)μ + r` and `Δ_r = (1-2r)Δ`, and `QML.DP.readout_privacy_param_le` shows the
  resulting privacy parameter is never worse than the ideal one.  Readout noise cannot destroy the
  shot-noise privacy guarantee; it can only strengthen it (while costing accuracy, which is
  the `b` of the first bullet).
* **Readout mitigation is post-processing.**  `QML.DP.isDP_readoutMitigation` records that any
  deterministic correction applied to a released count — matrix inversion, extrapolation,
  rounding — inherits the privacy parameter unchanged, provided the correction map itself does not
  depend on the private data.  This is the formal licence for using mitigated device numbers in a
  privacy-preserving pipeline.
* **A proved hardware budget.**  `QML.hardware_shot_budget_numeric` and
  `QML.hardware_testSetSize_numeric`: `5000` circuit executions (e.g. `500` held-out records at
  `10` shots each, or `100` at `50`) and `5000` held-out records certify an accuracy of `±0.02` at
  confidence `95%`.  This is the number that makes a device evaluation of a trained model cheap:
  a few thousand shots, not a few million.

The engineering plan that uses these numbers is `IQM_MIGRATION.md` / `plan/experiment_plan.pdf`.
-/

namespace QML

open MeasureTheory

/-! ### The resolution of a device measurement -/

/-- **The three error sources of a hardware run add.**  `H` is the number the device pipeline
prints, `shotEmpRisk ω` the ideal shot average of the same circuits, `empRisk S g` the exact
empirical risk on the held-out sample and `popRisk D g` the population risk.  A systematic device
offset `b`, a shot fluctuation `t` and a sampling error `s` combine into `b + t + s`. -/
theorem hardware_total_error {Z : Type*} [MeasurableSpace Z] {n N : ℕ} {H : ℝ}
    {ω : Fin n × Fin N → ℝ} {S : Fin n → Z}
    {g : Z → ℝ} {D : Measure Z} {b t s : ℝ}
    (hdev : |H - shotEmpRisk ω| ≤ b)
    (hshot : |shotEmpRisk ω - empRisk S g| ≤ t)
    (hsample : |empRisk S g - popRisk D g| ≤ s) :
    |H - popRisk D g| ≤ b + t + s := by
  have h : H - popRisk D g = (H - shotEmpRisk ω) + (shotEmpRisk ω - popRisk D g) := by ring
  have h2 := simulation_total_error (D := D) hshot hsample
  calc |H - popRisk D g| ≤ |H - shotEmpRisk ω| + |shotEmpRisk ω - popRisk D g| := by
        rw [h]; exact abs_add_le _ _
    _ ≤ b + (t + s) := add_le_add hdev h2
    _ = b + t + s := by ring

/-- **The hardware design theorem.**  Suppose the device pipeline reports `Hval ω` when the ideal
shot average is `shotEmpRisk ω`, with a systematic offset of at most `b` (measured by the
calibration campaign, and *not* reduced by taking more shots); suppose the held-out empirical risk
is `gap`-accurate; and suppose the total number of circuit executions meets the shot rule
`log (2/δ) ≤ 2 n N t²`.  Then except with probability `δ` over the device's sampling randomness the
reported number is within `b + t + gap` of the population risk.

This is the statement that licenses reading a *hardware* curve as evidence about a proved bound,
and it is the reason a device run needs a characterization run before it. -/
theorem hardware_design {Z : Type*} [MeasurableSpace Z] {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (D : Measure Z) (ν : Fin n × Fin N → Measure ℝ) [∀ p, IsProbabilityMeasure (ν p)]
    (hb : ∀ p, ∀ᵐ x ∂(ν p), x ∈ Set.Icc (0 : ℝ) 1)
    (g : Z → ℝ) (S : Fin n → Z) (hmean : ∀ p, ∫ x, x ∂(ν p) = g (S p.1))
    (Hval : (Fin n × Fin N → ℝ) → ℝ) {bias t gap δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ)
    (hdev : ∀ ω, |Hval ω - shotEmpRisk ω| ≤ bias)
    (hgap : |empRisk S g - popRisk D g| ≤ gap)
    (hdesign : Real.log (2 / δ) ≤ 2 * ((n * N : ℕ) : ℝ) * t ^ 2) :
    (Measure.pi ν).real
        {ω : Fin n × Fin N → ℝ | bias + t + gap < |Hval ω - popRisk D g|} ≤ δ := by
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (shotCount_design hn hN ν hb g S hmean ht hδ hdesign)
  intro ω hω
  by_contra hcon
  have hshot : |shotEmpRisk ω - empRisk S g| ≤ t := le_of_not_ge (by simpa using hcon)
  exact absurd (hardware_total_error (hdev ω) hshot hgap) (not_le.2 hω)

/-! ### A proved hardware budget

Target: an accuracy of `±0.02` on a risk evaluated on a device, at confidence `95 %`.  At that
resolution the budget is small enough to be run in a single cloud job. -/

/-- `5000` circuit executions in total — for instance `500` held-out records at `10` shots each —
meet the shot design rule at accuracy `t = 1/50` and confidence `δ = 1/20`. -/
theorem hardware_shot_budget_numeric :
    Real.log (2 / (1 / 20 : ℝ)) ≤ 2 * ((500 * 10 : ℕ) : ℝ) * (1 / 50 : ℝ) ^ 2 := by
  have h40 : Real.log 40 ≤ 4 := log_le_nat (by norm_num) (by norm_num)
  norm_num
  linarith

/-- `5000` held-out records meet the test-set design rule at accuracy `t = 1/50` and confidence
`δ = 1/20`. -/
theorem hardware_testSetSize_numeric :
    Real.log (2 / (1 / 20 : ℝ)) ≤ 2 * ((5000 : ℕ) : ℝ) * (1 / 50 : ℝ) ^ 2 := by
  have h40 : Real.log 40 ≤ 4 := log_le_nat (by norm_num) (by norm_num)
  norm_num
  linarith

namespace DP

open FinDist

variable {Z : Type*}

/-- The single-shot success probability actually sampled by a device whose readout flips the
outcome symmetrically with probability `r`. -/
def readoutFlip (r p : ℝ) : ℝ := (1 - 2 * r) * p + r

lemma readoutFlip_nonneg {r p : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (hp0 : 0 ≤ p) :
    0 ≤ readoutFlip r p := by
  have : 0 ≤ (1 - 2 * r) * p := mul_nonneg (by linarith) hp0
  simpa [readoutFlip] using by linarith

lemma readoutFlip_le_one {r p : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (hp1 : p ≤ 1) :
    readoutFlip r p ≤ 1 := by
  have : (1 - 2 * r) * p ≤ (1 - 2 * r) * 1 := by
    exact mul_le_mul_of_nonneg_left hp1 (by linarith)
  simp only [readoutFlip]
  linarith

lemma readoutFlip_mono {r p q : ℝ} (hr : r ≤ 1 / 2) (h : p ≤ q) :
    readoutFlip r p ≤ readoutFlip r q := by
  have : (1 - 2 * r) * p ≤ (1 - 2 * r) * q := mul_le_mul_of_nonneg_left h (by linarith)
  simpa [readoutFlip] using by linarith

lemma readoutFlip_one_sub (r p : ℝ) : readoutFlip r (1 - p) = 1 - readoutFlip r p := by
  simp only [readoutFlip]; ring

lemma abs_readoutFlip_sub {r p q : ℝ} (hr : r ≤ 1 / 2) :
    |readoutFlip r p - readoutFlip r q| = (1 - 2 * r) * |p - q| := by
  have h : readoutFlip r p - readoutFlip r q = (1 - 2 * r) * (p - q) := by
    simp only [readoutFlip]; ring
  rw [h, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * r)]

/-- **Readout error does not break shot-noise privacy.**  If the ideal single-shot probability
lies in `[μ, 1-μ]` with per-record sensitivity `Δ`, and the device's readout flips the outcome
symmetrically with probability `r < 1/2`, then reporting the raw `N`-shot count of the *distorted*
observable is `N log(1 + Δ_r/μ_r)`-differentially private with `μ_r = (1-2r)μ + r` and
`Δ_r = (1-2r)Δ`. -/
theorem isDP_shotMechanism_readout {n : ℕ} (N : ℕ) (pfun : (Fin n → Z) → ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2)
    (hp0 : ∀ S, 0 ≤ pfun S) (hp1 : ∀ S, pfun S ≤ 1) {μ Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hlow : ∀ S, μ ≤ pfun S) (hhigh : ∀ S, pfun S ≤ 1 - μ)
    (hsens : ∀ S S' : Fin n → Z, Neighbouring S S' → |pfun S - pfun S'| ≤ Δ)
    (hμr : 0 < readoutFlip r μ) :
    IsDP (shotMechanism N (fun S => readoutFlip r (pfun S))
        (fun S => readoutFlip_nonneg hr0 hr (hp0 S))
        (fun S => readoutFlip_le_one hr0 hr (hp1 S)))
      ((N : ℝ) * Real.log (1 + (1 - 2 * r) * Δ / readoutFlip r μ)) := by
  refine isDP_shotMechanism N _ _ _ hμr (by nlinarith) ?_ ?_ ?_
  · exact fun S => readoutFlip_mono hr (hlow S)
  · intro S
    have := readoutFlip_mono (r := r) hr (hhigh S)
    rwa [readoutFlip_one_sub] at this
  · intro S S' hnb
    rw [abs_readoutFlip_sub hr]
    have := hsens S S' hnb
    nlinarith [abs_nonneg (pfun S - pfun S')]

/-- The readout-distorted privacy parameter is never worse than the ideal one:
`(1-2r)Δ / ((1-2r)μ + r) ≤ Δ/μ`.  Detector noise can only help privacy. -/
theorem readout_privacy_param_le {r μ Δ : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (hμ : 0 < μ)
    (hΔ : 0 ≤ Δ) : (1 - 2 * r) * Δ / readoutFlip r μ ≤ Δ / μ := by
  rcases eq_or_lt_of_le hr with hhalf | hlt
  · have h0 : 1 - 2 * r = 0 := by rw [hhalf]; ring
    rw [h0, zero_mul, zero_div]
    exact div_nonneg hΔ hμ.le
  · have h2r : 0 < 1 - 2 * r := by linarith
    have hmul : 0 < (1 - 2 * r) * μ := mul_pos h2r hμ
    have hle : (1 - 2 * r) * μ ≤ readoutFlip r μ := by simp only [readoutFlip]; linarith
    have hnum : 0 ≤ (1 - 2 * r) * Δ := mul_nonneg h2r.le hΔ
    calc (1 - 2 * r) * Δ / readoutFlip r μ
        ≤ (1 - 2 * r) * Δ / ((1 - 2 * r) * μ) := by gcongr
      _ = Δ / μ := by rw [mul_div_mul_left _ _ (ne_of_gt h2r)]

/-- **Readout mitigation is post-processing.**  Any deterministic correction `φ` applied to the
released shot count — a calibration-matrix inversion, an extrapolation, a rounding — preserves the
privacy parameter, provided `φ` itself does not depend on the private data.  A specialization of
`QML.DP.IsDP.map`, recorded here because it is the rule a hardware pipeline is most likely to
break. -/
theorem isDP_readoutMitigation {n : ℕ} {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']
    {A : (Fin n → Z) → FinDist Ω} {ε : ℝ} (hA : IsDP A ε) (φ : Ω → Ω') :
    IsDP (fun S => (A S).map φ) ε := hA.map φ

end DP

end QML
