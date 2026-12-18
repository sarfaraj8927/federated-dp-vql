# Project status

*Status check performed 2026-09-20. Nothing in the research content was changed in this
check beyond adding this file; the report below states what has actually been verified.*

> **Superseded in part (2026-12-18):** the Experiments, page-count,
> `compendium/` and “`(ε,δ)` coupling lemma still open” statements below are
> stale. The frozen authority is now `docs/BASELINE.md` (with
> `analysis/ANALYSIS.md` for experiments). Kernel verification is on record via
> CI run 50225696804 at commit `ee133f5`.

## One-line answer to the research question

For federated, differentially private training of a variational quantum model with `T`
trainable gates on `n` pooled records, the excess population risk on unseen data is

    Θ̃( √(T/n) )  +  Θ̃( T/(εn) ),

with both an upper bound for an explicit private algorithm and matching lower bounds, all
inside one and the same explicitly defined hypothesis class. Statistical error scales with
the **number of trainable gates**, not with the Hilbert-space dimension; the privacy term is
the additional, unavoidable price of ε-differential privacy.

## Verification state (checked in this session)

| Item | State |
|---|---|
| Lean development | `RequestProject/QML/`, 46 modules, ≈11 650 lines (updated 2026-09-26: `ApproxMinimax.lean` and `ShotTightness.lean` added since this check) |
| Declarations | ≈375 theorems/lemmas, ≈131 definitions |
| Build | `lake build` completes successfully (8071 jobs), no errors, no linter warnings |
| `sorry` / `admit` | none anywhere in the project |
| Axioms | spot-checked declarations depend only on `propext`, `Classical.choice`, `Quot.sound`; no `axiom` declarations in the project |
| Properties table | reconciled; the two entries that were still open (the hardware shot/test-set budget instances, and readout error improving the shot-noise privacy parameter) are verified and now recorded as proved |

## What is proved

1. **Uniform generalization, privacy-agnostic.** With probability `1−δ`, *every* parameter in
   the cube `[−B,B]^T` — hence whatever any collaborative protocol returns, with any
   privatization, aggregation or number of rounds — has population risk within
   `√(log(2(2m+1)^T/δ)/(2n)) + 2LTB/m` of its empirical risk. Supporting theory: dimension-free
   Lipschitz bounds for layered circuits in a unital C*-algebra, grid nets of the parameter cube,
   Hoeffding, uniform convergence (bounded and sub-Gaussian losses), Rademacher complexity and
   Massart's lemma.
2. **Privacy implies generalization.** If each party privatizes its own block with an ε-DP
   mechanism, the expected generalization gap of the released model is `≤ e^ε − 1` (`≤ e^ε−1+δ`
   in the `(ε,δ)` case) — independent of model size, sample size and party count.
3. **An end-to-end private learner.** The exponential mechanism over a grid of the cube, with
   sensitivity computed exactly as `1/n`, proved exactly ε-DP, giving excess population risk
   `Õ(√(T/n)) + Õ(T/(εn))` with no convexity assumed; plus an efficient output-perturbation
   variant, noisy gradient descent (descent inequality, stationarity, local PL), weight decay
   removing the hard cube constraint, client drift, and heterogeneous parties.
4. **Lower bounds in the same class.** An explicit `T`-gate model with closed-form measured value;
   group privacy in a coupling form; Assouad/Le Cam packing arguments; i.i.d. minimax bounds
   `≥ T/(8εn)` for every ε-DP mechanism and `≥ (3/40)√(T/n)` for every learner, private or not;
   intrinsic metric entropy of the cube; local-vs-central separation.
5. **Quantum-specific content.** Exact parameter-shift rule and gradient sensitivities; measurement
   shot noise as an intrinsic privacy mechanism (`N·log(1+Δ/μ)`-DP) with a shots/privacy/accuracy
   budget; the barren-plateau obstruction in the form `n ≥ 1/(8εG)`; quantum messages (POVM release
   is classically ε-DP, channels are free post-processing, the generalization bound survives);
   light cones; readout error and readout mitigation.
6. **Privacy calculus.** Post-processing, basic/parallel/sequential/adaptive composition, randomized
   response, Rényi DP and advanced composition, Gaussian and wrapped discrete Laplace mechanisms,
   amplification by subsampling, client-level privacy, and verified numerical instances showing the
   bounds are non-vacuous at concrete parameter values.
7. **Design rules for experiments and hardware.** Proved sizing rules (`testSetSize_design`,
   `shotCount_design`, `hardware_design`) fixing the resolution at which a simulated or device
   number may legitimately be compared with a proved bound, with proved numeric instances
   (±0.02 at 95% confidence from 5000 circuit executions / 5000 held-out records).

## Written output

- `PAPER.md` — the full internal paper draft (11 sections, with a map to the Lean declarations).
- `manuscript/` — a submission-ready manuscript (`main.pdf`, 14 pp), preceded by an audit
  (`AUDIT.md`) and submission notes; placeholders for author data and un-run experiments are marked.
- `compendium/compendium.pdf` (59 pp) — every definition, lemma and theorem of the formal
  development restated in ordinary mathematical prose with human-readable proofs.
- `plan/experiment_plan.pdf` (16 pp) — 30 numbered experiments in six tracks, framework choices,
  and a phased hardware-migration plan.
- `RESEARCH_SKETCH.md`, `RELATED_WORK.md`, `EXPERIMENTS.md`, `SIMULATION_PLAN.md`,
  `NVIDIA_STACK.md`, `README.md`.

## Experiments

`experiments/` contains a dependency-free Python suite (`python3 experiments/run_all.py`,
≈7 minutes on a laptop, ≈19 minutes on a phone; seeded, reproduces to print precision) covering
the two-sided rate, shot-noise privacy, non-i.i.d. parties,
composition, and ablations, with results in `REPORT.txt` / `results_v2.json`. Reported fitted
exponents were `1.153 ± 0.045` against `1/(εn)` and `1.075 ± 0.011` against `√(T/n)`. Note that
these are numerical experiments, not machine-checked results; only the sizing and slope-resolution
rules used to interpret them are proved (`SimulationDesign.lean`, `SlopeFit.lean`). PennyLane,
Qiskit and CUDA-Q backends are implemented but were never executed here (packages unavailable), and
the large benchmark has only been run at smoke scale.

## What remains open

Formal side (from `PAPER.md` §10): chaining/Dudley and fast rates; an `(ε,δ)` (fingerprinting)
dimension lower bound and an `(ε,δ)` version of the coupling lemma; a single instance forcing both
rates simultaneously; tightness of the light cone and data-dependent capacity; entangled messages
and the right restricted composition statement; verified samplers for the mechanisms.

Empirical/editorial side: a benchmark at a relevant scale (20+ qubits, real data), the third-party
simulator cross-check, figure production for the manuscript, and the author/affiliation/data-release
information marked in `manuscript/SUBMISSION_NOTES.md`.

## Suggested next step

The highest-value formal item is the `(ε,δ)` coupling lemma (it unlocks open problems 2 and,
partly, 5); the highest-value non-formal item is running the already-implemented benchmark at
paper scale on a machine with a GPU simulator installed.
