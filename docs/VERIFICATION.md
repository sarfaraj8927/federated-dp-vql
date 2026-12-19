# Claim-to-proof map

Every claim in `../manuscript/main.tex` should resolve to either a Lean declaration in
`../RequestProject/` or a cell in `../experiments/results_v2.json`. This file is the index. It is
maintained by hand — the Lean names are checked with `#check`, not by a script — so re-check after
any rename.

To verify a name:

```bash
lake env lean --stdin <<'EOF'
import RequestProject
#check QML.DP.shotNoise_free_privacy_federated
EOF
```

## Formal claims

| Claim in the paper | Declaration | Module |
|---|---|---|
| Uniform convergence over the whole parameter cube | `exists_good_event_uniform_bound` | `UniformConvergence.lean` |
| Privacy implies generalization, `e^ε − 1` | `DP.dp_expected_generalization_le` | `Privacy.lean` |
| Private learner (exponential mechanism, exact `1/n` sensitivity) | `privateERM` | `PrivateERM.lean` |
| End-to-end excess risk `Õ(√(T/n)) + Õ(T/(εn))` | `federated_private_excess_risk` | `PrivateERM.lean` |
| Efficient output-perturbation variant | `outputPerturb`, `isDP_outputPerturb` | `EfficientMechanism.lean` |
| Pure-DP lower bound `T/(8εn)` | `vqc_private_iid_minimax_explicit` | `PrivateMinimax.lean` |
| Approximate-DP lower bound `T/(24εn)` | `vqc_approxDP_iid_minimax_explicit` | `ApproxMinimax.lean` |
| Single hard family forcing both terms | `vqc_approxDP_two_sided_minimax` | `ApproxMinimax.lean` |
| Statistical lower bound `(3/40)√(T/n)` | `vqc_statistical_iid_minimax_explicit` | `StatMinimax.lean` |
| Client-level private lower bound `T/(8εm)` (block-correlated model) | `vqc_client_private_iid_minimax_explicit` | `ClientMinimax.lean` |
| Client-level statistical lower bound `(3/40)√(T/m)` | `vqc_client_statistical_iid_minimax_explicit` | `ClientMinimax.lean` |
| Client-level minimax with party count `(γ/2)(1−εm)` | `vqc_client_private_iid_minimax_general` | `ClientMinimax.lean` |
| Client-level saturation `½(1−εm)` at `γ=1` | `vqc_client_private_iid_minimax_saturating` | `ClientMinimax.lean` |
| Exact expected party count `m(1−(1−γ/T)^b)` | `expect_partyDiffCount_coupled` | `ClientMinimax.lean` |
| Client-level approximate coupling `M(e^ε−1+δ)·E[D_part]` | `IsClientApproxDP.expect_diff_le_coupling` | `ClientMinimax.lean` |
| Client-level approx. private lower bound `T/(24εm)` | `vqc_client_approxDP_iid_minimax_explicit` | `ClientMinimax.lean` |
| Client-level approx. two-sided bound | `vqc_client_approxDP_two_sided_minimax` | `ClientMinimax.lean` |
| Client-level exponential mechanism | `isClientDP_expMech`, `isClientDP_privateERM` | `ClientMinimax.lean` |
| Group privacy in coupling form | `IsDP.expect_diff_le_coupling`, `IsApproxDP.expect_diff_le_coupling` | `PrivateMinimax.lean`, `ApproxMinimax.lean` |
| Client-level coupling lemma (party granularity) | `IsClientDP.expect_diff_le_coupling` | `ClientMinimax.lean` |
| Shot count is `N log(1+Δ/μ)`-DP | `DP.isDP_shotMechanism` | `ShotNoise.lean` |
| Federated free-privacy threshold `N ≤ εμn` | `DP.shotNoise_free_privacy_federated` | `ShotNoise.lean` |
| Shot constant optimal (converse: no smaller `ε'` works) | `DP.not_isDP_shotMechanism_of_lt`, `DP.shotMechanism_privacy_exact` | `ShotTightness.lean` |
| Federated shot constant exact, `N log(1+(1−2μ)/(μn))` | `DP.shotNoise_federated_exact_upper`, `DP.shotNoise_federated_exact` | `ShotTightness.lean` |
| Shots–privacy–accuracy budget | `shots_privacy_accuracy_budget` | `FiniteShot.lean` |
| Accuracy floor at free privacy | `free_privacy_shot_error` | `FiniteShot.lean` |
| Barren-plateau obstruction `n ≥ 1/(8εG)` | `barren_plateau_private_sample_complexity` | `LowerBounds.lean` |
| Readout error and mitigation preserve DP | `isDP_shotMechanism_readout`, `isDP_readoutMitigation` | `HardwareBudget.lean` |
| Shot-count design rule | `shotCount_design`, `shotCount_design_numeric` | `SimulationDesign.lean` |
| Test-set design rule | `testSetSize_design`, `testSetSize_design_numeric` | `SimulationDesign.lean` |
| Hardware reading rule | `hardware_design`, `hardware_shot_budget_numeric`, `hardware_testSetSize_numeric` | `HardwareBudget.lean` |
| Explicit bound non-vacuous at `n = m = 10^6` | `excess_risk_bound_nonvacuous` | `Numerics.lean` |
| Slope estimator and its certified error | `lsSlope_of_affine`, `abs_lsSlope_sub_le` | `SlopeFit.lean` |

Build health (from `STATUS.md`): `lake build` succeeds, no `sorry`/`admit`, no `axiom`
declarations, and the checked declarations depend only on `propext`, `Classical.choice`,
`Quot.sound`.

## Empirical claims

| Claim in the paper | Evidence in `results_v2.json` |
|---|---|
| All 32 configurations lie inside the sandwich | `experiment_1_two_sided.A[*]` (`worst_excess` vs `lower_combined`, `upper_explicit`) |
| Four mechanisms within a factor two at the privacy margin (`tab:margin`) | `experiment_1_two_sided.A[*].learners.*.at_margin_privacy` |
| Fitted exponents 1.153 / 1.312 / 1.075 / 1.071 (`tab:slopes`) | `experiment_1_two_sided.B.fits`, `.C.fits` |
| Shot bound attained exactly (`tab:shots`) | `experiment_3_shot_privacy.rows[*]` |
| Composition consumes the free budget | `experiment_3_shot_privacy.accounting[*].shots_basic` |
| Non-i.i.d. parties: client drift term | `experiment_4_noniid.rows` |
| Composition inside a training run | `experiment_5_composition.rows` |
| Light cone and barren plateau ablations | `experiment_6_ablations.light_cone`, `.barren` |
| Simulator agrees with the proved closed form | `self_checks.state_vector_vs_closed_form_max_abs_diff` |

`experiments/reconcile.py` re-derives every number printed in the three tables of the manuscript and
fails if one disagrees with the JSON. `experiments/RECONCILIATION.md` is its output.

## What is not covered here

- **Numerical results are not machine-checked.** Only the design and slope-resolution rules used to
  interpret them are (`SimulationDesign.lean`, `SlopeFit.lean`).
- **The paper-scale benchmark and the hardware plan are not executed.** `H0–H6` in
  `../plan/experiment_plan.tex` are protocols; no device data exists yet.
- **Author, affiliation, funding, and code-URL metadata are placeholders** in the manuscript, tracked
  in `../manuscript/SUBMISSION_NOTES.md`.
- **`refs.bib` entries flagged `[AUTHOR TO VERIFY]`** have not been checked against the publisher
  records. This is a submission blocker, not a code issue.
