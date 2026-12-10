# Resource-constrained experiment plan

Companion to `experiment_plan.tex` (the full programme) and `../docs/EXPERIMENTS.md` (what was
measured). This file is the *minimum* path: which experiments are worth compute, in which order,
with kill criteria, given that qubit scale and hardware access are the binding constraints.

**Premise:** no local NVIDIA GPU; GPU only if borrowed/rented; QPU access deferred.
**Goal:** close the two real gaps (experiments at toy scale, no hardware) with the least compute
that makes each claim credible, and stop as soon as a claim is supported.

---

## 0. What the evidence already says

`../experiments/REPORT.txt` shows the suite is at its useful resolution everywhere **except
experiment 2** (non-adversarial benchmark, smoke scale only):

| Experiment | Resolution | Needs more compute? |
|---|---|---|
| Self-checks | 5.6e-16 / 1.1e-16 | No |
| 1. Two-sided rate (32 configs) | sandwiched; learners at ~2x lower bound | No |
| 2. Benchmark | smoke only, barely learning | **Yes - the only one** |
| 3. Shot-noise privacy | bound tight to 4 decimals | No |
| 4. Non-i.i.d. | drift 85-95% of exact bound | No |
| 5. Composition in a real run | 24 budget/round combos | No |
| 6. Ablations | cone exact; plateau R^2 = 0.999 | No |

**Consequence:** do not GPU-ify experiments 1, 3, 4, 5, 6 - there is no circuit in their inner
loop. The GPU question is narrow: qubit count in experiment 2, and the barren-plateau sweep.

---

## 1. Guiding rules

1. **Learn small before scaling.** A bigger circuit multiplies a null result; fix learning at
   8 qubits first.
2. **Certify every reported number** with the proved sizing rules (`QML.testSetSize_design`,
   `QML.shotCount_design` in `RequestProject/QML/SimulationDesign.lean`):

   | claimed accuracy t | n_test (95%) | total shots (95%) |
   |---|---|---|
   | 0.05 | 738 | 738 |
   | 0.02 | 4612 | 4612 |
   | 0.01 | 18445 | 18445 |

3. **Adjoint for sweeps, parameter-shift for one check.** Adjoint is legitimate for gradient
   *values*; the privacy accounting is stated for parameter-shift, so one small configuration is
   re-run with parameter shift and must agree (`vqc.check_adjoint_vs_param_shift`).
4. **Kill criteria up front:** if a phase cannot resolve its effect, shrink the claim instead of
   scaling the run.

---

## 2. Phase 0 - zero GPU

1. Figures for the manuscript from the existing `results_v2.json` / `REPORT.txt`.
2. Backend cross-check: one configuration on PennyLane CPU against the reference simulator
   (`compare_backends.py`).
3. Editorial: carry the section 4.7 `(eps,delta)` results into `manuscript/main.tex`; fill
   author/funding placeholders; verify `[AUTHOR TO VERIFY]` bibliography entries.
4. CI: run `reconcile.py --strict`, `check_claim_map.py` and a `sorry`/`axiom` grep on push
   (`scripts/check.sh` does not check the no-sorry claim).

---

## 3. Phase 1 - make experiment 2 learn, on CPU

**Code:** the `cpu8` preset of `experiments/exp_benchmark.py` (8 qubits, T = 16, n = 1200,
n_test = 4612, 4 parties, 40 rounds, 3 seeds), run with
`python experiments/exp_benchmark.py --preset cpu8 --eps 0.5,1,3,inf`.

**Why this size:** at 8 qubits the reference simulator with the NumPy path and adjoint gradients
costs one forward + one backward sweep per record instead of 2T forward sweeps - about a 30x
saving at T = 16 - so the whole sweep is minutes, not hours, on a CPU.

**Acceptance criteria (all must hold before any GPU run):**

- A1: at eps = inf, test error <= 0.40 (>= 10 points below chance), certified at t = 0.02.
- A2: test error ordered inf <= 3 <= 1 <= 0.5 within error bars.
- A3: degradation/(T/(eps n)) stable within a factor 2 across eps.
- A4: adjoint and parameter-shift gradients agree (`check_adjoint_vs_param_shift`).

If A1 fails, tune the task (n, T, rounds, lr), not the qubit count.

---

## 4. Phase 2 - GPU, gated

**Gate:** Phase 1 acceptance passed and GPU access exists.

**Run:** q = 10-12, T = 24-32, n = 2000, K = 50, 3 seeds, eps in {0.5, 1, 3}, batched records,
`lightning.gpu`.

**Kill:** if the GPU points fall on the Phase 1 trend within certified error bars, stop and report
the CPU trend. Do not run the 20-qubit `paper` preset unless a venue demands it (GPU-days even
batched).

---

## 5. Phase 3 - hardware, deferred

**Preconditions:** Phases 0-1 done, manuscript otherwise ready, threat-model gate passed, QPU
access available.

**Minimum meaningful run:** 4 qubits, T = 6, one training run, 5000 circuit executions per
reported number (t = 0.02 at 95%), readout confusion matrix calibrated first. Deliverable: one
simulator-vs-device figure with the *effective* eps recomputed from the calibrated matrix. If
device noise swamps the resolution, report the resolution limit and stop.

---

## 6. Do-not-run list

- No GPU re-runs of experiments 1, 3, 4, 5, 6.
- No `paper` preset (20 qubits, 10 seeds, parameter shift): ~6.4e8 circuit evaluations.
- No `mgpu` below ~32 qubits; batch records instead.
- No hardware before Phase 0 is closed.
- No shots inside the training loop unless shot noise is the swept axis.

---

## 7. Status of this plan (first pass)

| Item | State |
|---|---|
| Phase 0 figures | **done** - `experiments/make_figures.py` writes `fig1`-`fig4` to `experiments/figures/` |
| Phase 0 cross-check | **done** - PennyLane vs reference `2.2e-16`; adjoint vs parameter shift `1.5e-16` (single), `4.4e-16` (batched) |
| Phase 1 `cpu8` | **run** - A1 and A2 pass (non-private error 0.074, monotone in eps); A3 open: the degradation/(T/(eps n)) ratio is 1.6 / 2.9 / 6.1 / 2.1, not constant |
| Implementation | batched adjoint gradients in `vqc.py` (`grad_batch` hook), ~40x cheaper than parameter shift at T = 16; stdlib path unchanged |
| Phase 2 GPU | **not gated yet** - A3 open and no GPU access |
| Phase 3 hardware | deferred, as planned |
| CI | still absent; `scripts/check.sh` green (`29` declarations, `57` cells, 0 mismatches) |
