# Claim-to-proof map

Every claim in `../manuscript/main.tex` should resolve to either a Lean declaration in
`../RequestProject/` or a cell in `../experiments/results_v2.json`. This file is the index. It is
maintained by hand, but every Lean name below (and every `\lean{}` name quoted in the manuscript)
is checked by `experiments/check_claim_map.py` with namespace-aware suffix matching against the
listed module — a name that moved namespace, or a bare name that became ambiguous, fails the
check. `scripts/check.sh` runs it locally; the kernel-side audit (`#print axioms` on every
declaration below) runs in CI (`.github/workflows/verify.yml`).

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
| Adaptive shot composition: budget `(KN)·shotL` | `isDP_shotAdaptive`, `isDP_shotAdaptive_federated` | `ShotBudget.lean` |
| Shot-form lower bound `Tμ/(8S)` | `shot_lower_bound_explicit` | `ShotBudget.lean` |
| Paper-scale wall instance (8000 releases > budget 1) | `shot_budget_paper_gt_one` | `ShotBudget.lean` |
| Dense coupling: exact disagreement `γ·#{flips}/2^T` | `expect_denseNoise_disagree` | `DenseMinimax.lean` |
| Dense anti-concentration: disagreement `≤ γ/sqrt(3⌊(T-1)/2⌋+1)` | `expect_dense_disagree_le` | `DenseMinimax.lean` |
| Light-cone tightness: cone-supported private lower bound at the cone size | `exists_cone_pattern_private_lower` | `LightConeTightness.lean` |
| Barren-plateau obstruction `n ≥ 1/(8εG)` | `barren_plateau_private_sample_complexity` | `LowerBounds.lean` |
| Readout error and mitigation preserve DP | `isDP_shotMechanism_readout`, `isDP_readoutMitigation` | `HardwareBudget.lean` |
| Shot-count design rule | `shotCount_design`, `shotCount_design_numeric` | `SimulationDesign.lean` |
| Test-set design rule | `testSetSize_design`, `testSetSize_design_numeric` | `SimulationDesign.lean` |
| Hardware reading rule | `hardware_design`, `hardware_shot_budget_numeric`, `hardware_testSetSize_numeric` | `HardwareBudget.lean` |
| Explicit bound non-vacuous at `n = m = 10^6` | `excess_risk_bound_nonvacuous` | `Numerics.lean` |
| Advanced composition beats basic at `K=100, ε=1/20, δ=10^-5` (proved instance) | `advanced_composition_numeric`, `advanced_composition_regime_numeric` | `CompositionNumerics.lean` |
| Slope estimator and its certified error | `lsSlope_of_affine`, `abs_lsSlope_sub_le` | `SlopeFit.lean` |

Build health: `lake build` succeeds, no `sorry`/`admit`, no `axiom` declarations, and every
declaration in the table above is axioms-audited in CI (`.github/workflows/verify.yml`) to depend
only on `propext`, `Classical.choice`, `Quot.sound`. The on-record green runs are listed in
`BASELINE.md` / `RIGOR_AUDIT.md`; a kernel claim is only as good as the latest green run at HEAD.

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
- **Author metadata is resolved in the manuscript front matter** (two authors, affiliation,
  corresponding-author email, equal-contribution statement, no-funding/no-competing-interests
  declaration, Zenodo DOI `10.5281/zenodo.25528349`). Remaining author-only items are tracked in
  `../manuscript/SUBMISSION_NOTES.md`.
- **Bibliography:** no `refs.bib` entry carries `[AUTHOR TO VERIFY]`; the load-bearing entries
  were verified against arXiv/Crossref records and full texts in December 2026 (batches 1–4,
  `literature_audit.md`). Residual camera-ready given-name/full-text spot-checks, if any, are
  tracked in `../manuscript/SUBMISSION_NOTES.md` — they are not a code issue.
