# Rigor audit — external QEC blueprint vs. this repository

*Added 2026-12-28. Provenance: a received blueprint PDF ("Comprehensive QEC
Research, Formal Verification & Publication Blueprint") describing a Lean 4 +
SageMath + Stim/CUDA + IQM pipeline for quantum-error-correction papers aimed
at PRX Quantum / npj Quantum Information, built around the separate repository
`formal-quantum-computation`. This file records, gate by gate, what was adopted
for **this** repository (federated differentially private variational quantum
learning, target journal *Quantum* per `manuscript/main.tex`), what was adapted,
and what was rejected as not applicable. Nothing here changes a Lean definition
(`AGENTS.md` Case A/B rule) or a manuscript claim.*

## 1. Fit verdict

| Blueprint element | Verdict for this repo | Reason / substitute |
|---|---|---|
| Phase 1: SageMath parity-check verification (`H_X H_Z^T = 0`) | **Not applicable; adapted substitute adopted** | This repo has no stabilizer/CSS/qLDPC codes and no syndrome object. Its formal objects are DP mechanisms, excess-risk bounds, and shot-noise laws. The adapted Phase-1 gate is `experiments/check_instances.py`: an independent standard-library float recomputation of every proved Lean numeric instance (wired into `scripts/check.sh`), used alongside — never instead of — the kernel proofs. Adding Sage/Stim dependencies would be scope fabrication. |
| Phase 2: Lean 4 zero-`sorry`, baseline re-derivation, artifact freeze | **Adopted (already in force)** | `AGENTS.md` verification standards 1–2; CI `.github/workflows/verify.yml` (`lake build`, static scan, `#print axioms`). This pass extended the axiom audit from 18 to **46** declarations (every row of `docs/VERIFICATION.md`). |
| Non-vacuity gate (concrete instance satisfies every hypothesis) | **Adopted** | Inventory in §3 below. Two rows are honestly marked PARTIAL. |
| Definition alignment vs. literature | **Adopted** | Conventions table in §2; standing watchlist F7 in `literature_audit.md`. |
| Phase 3: Stim detector-error-model threshold curves, MWPM/BP+OSD latency | **Not applicable in that form; adapted substitute exists** | The ansatz uses `RY/RZ` rotations and parameter-shift gradients — no Clifford detector model or decoder. The adapted GPU track is `kaggle/` (batched state-vector benchmark + barren sweep, simulator-only, CUDA path **not yet executed**). |
| Phase 4: IQM hardware validation | **Adopted in adapted form** | `hardware/iqm/` implements plan phase H4 (shot-noise privacy law, pre/post readout calibration, raw per-shot records). It is not a syndrome-extraction demo. **Device path not yet executed**; only a completed `--mode device` JSON with `is_hardware_result: true` counts. |
| Phase 5: plain-language intuition pass ("analogy / failure mode / hardware cost" per theorem) | **Adopted as a writing gate; implemented in `docs/INTUITION.md`** | One row per headline theorem, sourced from the manuscript's own framing. The manuscript already carries plain-language framing ("What is not new", proof-idea paragraphs); `INTUITION.md` is the checklist a new headline theorem must pass before being added to `main.tex`. No theorem text was rewritten. |
| PRX Quantum / npj Quantum Information checklists (Popular Summary, REVTeX, etc.) | **Not adopted** | Different venue and different scope. This paper targets *Quantum* (see `manuscript/SUBMISSION_NOTES.md`); venue-specific artefacts belong to that submission, not to this repo's gates. |
| Pre-submission checklist (standalone manuscript, clean-room build, calibration match, correspondence audit) | **Adopted, adapted** | §5 below. |

## 2. Definition-alignment conventions (verified in source)

| Convention | Where it is fixed | Statement |
|---|---|---|
| Pure DP, pointwise form | `RequestProject/QML/Privacy.lean:108` (`IsDP`) | `(A S).prob o ≤ Real.exp ε * (A S').prob o` for all neighbouring `S, S'` and outcomes `o`. Natural logarithm throughout (`Real.log` / `Real.exp`). |
| Adjacency | `Privacy.lean:96` (`Neighbouring`) | Replace-one: `∃ i, ∀ j ≠ i, S j = S' j` (equal data sets allowed). |
| Circuit class | `Circuit.lean:8` | `T` trainable rotations `exp(i θ_k G_k)`, parameters in the cube `[-B, B]^T`. |
| Loss / observable range | `FiniteShot.lean` (§ shot-estimated risk) | Per-record losses in `[0,1]`; observables mapped via `(1 + f)/2` with `f ∈ [-1,1]` (the H4 script's `f = 2x - 1` is the same map). |
| Log-log slope reading | `SlopeFit.lean` | Ordinary least squares on `log y` vs. `log x` with a certified error term; used only with that error bar. |
| Convention traps vs. cited literature | `docs/literature_audit.md` F7 | Standing watchlist (log base, adjacency variants, `ε` vs. `e^ε - 1` forms). Any future mismatch found here is logged Case A/B before a definition is touched. |

## 3. Non-vacuity inventory (blueprint §1, pitfall 2)

| Flagship claim (`VERIFICATION.md`) | Witness / numeric instance | Status |
|---|---|---|
| `federated_private_excess_risk` | `excess_risk_bound_nonvacuous` (`Numerics.lean`): explicit bound below the trivial bound at `n = m = 10^6` | Done |
| `shotCount_design`, `testSetSize_design` | `shotCount_design_numeric`, `testSetSize_design_numeric` (`SimulationDesign.lean`) | Done |
| `hardware_design` | `hardware_shot_budget_numeric`, `hardware_testSetSize_numeric` (`HardwareBudget.lean`) | Done |
| Advanced composition (supporting) | `advanced_composition_numeric` + `..._regime_numeric` (`CompositionNumerics.lean`): at `K=100, ε=1/20, δ=10^-5` the advanced budget is `≤ 3` against basic `5` | Done (added to the claim map in this pass) |
| Client-level saturation | `vqc_client_private_iid_minimax_saturating` at `γ = 1` (sharpness instance) | Done |
| Shot-noise constants | Converse theorems (`not_isDP_shotMechanism_of_lt`, exactness in `ShotTightness.lean`): no smaller constant holds in general | Done (sharpness form) |
| `exists_good_event_uniform_bound` | No standalone numeric instance in the map; instantiated downstream by the excess-risk numerics above; manuscript states the regime provisos | **Partial** |
| `dp_expected_generalization_le` (`e^ε - 1` form) | Same as above | **Partial** |
| Barren-plateau obstruction | Regime provisos (`0 < ε ≤ 1/8`, accuracy `G/2`, probability `≥ 2/3`) stated in the manuscript; empirical sweep in `experiments/` experiment 6 and `kaggle/` — an illustration, not a proof witness | **Partial** |

"Partial" is not cosmetic: it means the hypothesis regime is explicit but no
dedicated Lean numeric instance is currently listed in `VERIFICATION.md`.
Closing those rows means adding proved instances (T1/CI-verifiable), not
editing prose.

## 4. Reproducibility gates (what actually runs, where)

| Gate | Runs at | Catches |
|---|---|---|
| `scripts/check.sh` — static scan (`sorry`/`admit`/custom `axiom`) | T0 (this machine) + CI | Committed placeholders (new in this pass; previously CI-only) |
| `scripts/check.sh` — `reconcile.py --strict` | T0 + CI | Any manuscript table cell disagreeing with `experiments/results_v2.json` (57 cells) |
| `scripts/check.sh` — `check_claim_map.py` | T0 + CI | Renamed/moved Lean declarations. **Strengthened in this pass:** namespace-aware suffix matching (a name claimed as `DP.foo` must really live under `QML.DP`), ambiguity detection for bare names shared across namespaces; mutation-tested locally |
| `scripts/check.sh` — shot frontier rerun | T0 + CI | Drift in the shot-budget frontier computation |
| `scripts/check.sh` — `check_instances.py` | T0 + CI | Transcription drift between Lean numeric-instance statements, manuscript prose, and Python recomputation (11 checks; float illustration layer, not a proof) |
| `scripts/check.sh` — `py_compile` + JSON validity | T0 + CI | Syntax breakage in `experiments/`, `kaggle/`, `hardware/iqm/`; corrupt canonical JSON / notebook |
| `scripts/check.sh` — promotional-claim scan | T0 + CI | The forbidden unproved phrase gated outright; the two context-dependent words are counted for human review (current counts are all in proved / prior-art / open-problem contexts — verify by eye before submission) |
| `scripts/check.sh` — canonical-results hazard guard | T0 | Warns if `run_all.py` has overwritten `results_v2.json` / `REPORT.txt` vs. HEAD |
| CI `lake build` + `#print axioms` audit | T1-equivalent (GitHub) | Kernel validity and axiom hygiene for **all 46** mapped declarations |
| Kaggle CUDA benchmark / barren sweep | T2 | **Pilot executed 2026-12-30** (Tesla T4, float32): CUDA self-test passed, E2 pilot 8/8 cells, E6b sweep `q=8..20`; outputs in `kaggle/results/`. Paper-scale preset not run (`kaggle/README.md`) |
| IQM H2/H3/H4 device runs | Hardware (Resonance token required) | **Not yet executed.** Synthetic paths executed (incl. Iris public-data H3, crash/resume, pure re-analysis); fake/device paths stub-tested only (`hardware/iqm/README.md`) |

Admitted gap: regenerating the canonical `results_v2.json` (the ~19-minute
`run_all.py` full run) is deliberately **not** in CI (it would overwrite its own
reference). The defence is the chain above: manuscript ↔ JSON reconciliation,
JSON-validity and hazard guard, and the recorded full-run provenance in
`docs/BASELINE.md`. A submission-environment rerun remains on the author
checklist (`SUBMISSION_NOTES.md` V8).

## 5. Pre-submission checklist (blueprint §4, adapted)

- [x] **Standalone manuscript:** appendix (formal-verification map) is inside
      `main.tex`, not a separate supplement referees might not open.
- [x] **Clean-environment build:** CI runs `lake build` from a clean checkout
      on every push; latest green run recorded below.
- [x] **Correspondence audit:** every `\lean{}` name and every `VERIFICATION.md`
      row resolves (namespace-aware) + CI axioms audit covers all 46 names.
- [x] **Data/code availability:** Zenodo DOI cited in the manuscript; license
      split in `LICENSE-CODE` / `LICENSE-TEXT`.
- [x] **AI disclosure:** "Use of AI assistance" paragraph in Author
      contributions (LLMs are not authors; humans own the content).
- [ ] **Hardware calibration match:** pending a real IQM device run — the H4
      manifest already records device, qubit, calibration-set ID, SDK job IDs,
      and per-shot records for the eventual comparison. Until then, no hardware
      claim of any kind.
- [ ] **Submission-environment numerics rerun** (V8) and final given-name
      bibliography spot-checks (V1 residual) — author-side items.

## 6. What this pass changed (and deliberately did not)

Changed: namespace-aware claim-map checker; Tier-0 gates in `scripts/check.sh`;
CI axiom audit expanded 18 → 46 names (+2 claim-map rows for
`CompositionNumerics`); stale author/bibliography status corrected in
`VERIFICATION.md` and `SUBMISSION_NOTES.md` (V1/V6/V7); this audit.

Did not change: any Lean definition or proof; any manuscript claim, number, or
constant; the canonical `results_v2.json`; no QEC/Stim/Sage machinery added
(wrong repo, wrong paper); no GPU or hardware result claimed — both paths remain
labelled unexecuted until their JSON exists.

Latest on-record green CI run at the time of writing: run `52372623597`
(head `1421aa5`, the H2/H3 hardware-experiments commit; synthetic smokes
green in CI). The run for this recording commit supersedes it and is the one
to cite afterwards.
