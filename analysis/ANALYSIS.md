# Experiment log and analysis

*CPU-scale validation of the federated DP-VQL numerics, 2026-12-10.*

This document records what was run, the numbers it produced, and what those numbers actually
mean. It is empirical in the same sense as `experiments/REPORT.txt`: nothing here proves a
theorem. The proofs are the Lean development in `RequestProject/`.

---

## 1. Scope and environment

- Machine: one Windows laptop, Python 3.11, **no NVIDIA GPU** (so no CUDA-Q, no
  `lightning.gpu`, no Aer-GPU), NumPy 2.4.6, matplotlib 3.11.2, PennyLane 0.45.1 on CPU.
- The experiment suite is standard-library only; the optimizations below are optional fast
  paths that fall back to the pure-Python implementation when absent.
- Certified resolution: a test set of `n_test = 4612` certifies `t = 0.02` at 95% for a
  reported risk (`QML.testSetSize_design`, `RequestProject/QML/SimulationDesign.lean`).

## 2. What was run

| Run | Script | Scale | Result file |
|---|---|---|---|
| Optimization certification | `vqc.check_adjoint_vs_param_shift`, `check_adjoint_batch_vs_param_shift` | random 3- and 5-qubit circuits | printed |
| Regression: smoke preset | `exp_benchmark.py --preset smoke` | 4 qubits, n = 240 | printed; compared with `REPORT.txt` |
| Backend cross-validation | `compare_backends.py` | 4 qubits, 6 gates | printed |
| Benchmark, boundary task | `exp_benchmark.py --preset cpu8` | 8 qubits, T = 16, n = 1200 | `results_benchmark_cpu8_boundary.json` |
| Benchmark, teacher task | `exp_benchmark.py --preset cpu8 --eps 0.3,0.5,1,3,inf` | 8 qubits, T = 16, n = 1200 | `results_benchmark_cpu8.json` |
| Figures | `make_figures.py` | from `results_v2.json` + the benchmark file | `figures/fig1..fig4.pdf` |
| Consistency checks | `reconcile.py --strict`, `check_claim_map.py` | - | printed |

## 3. A. The optimized simulator is exact

The DP loop spends its time on per-record gradients. The new path replaces `2T`
parameter-shift circuit runs per record with **one forward and one backward (adjoint) sweep
for all T parameters at once**, batched over records.

| Check | Value |
|---|---|
| max abs(adjoint - parameter shift), single record | **1.54e-16** |
| max abs(adjoint - parameter shift), batched | **4.44e-16** |
| max abs(NumPy expval - pure-Python expval) | 1.56e-17 |
| `smoke` preset vs `REPORT.txt` (all six eps rows) | **identical**: 0.4472 / 0.4708 / 0.4264 / 0.4222 / 0.4153 / 0.4167 |

Timing at q = 8, T = 16 (this machine):

| Method | Time per record |
|---|---|
| pure-Python expectation value | ~4.0 ms |
| NumPy expectation value | 0.87 ms |
| NumPy parameter-shift gradient (2T runs) | 47.6 ms |
| **batched adjoint gradient** | **1.12 ms** |

So the sweep is ~40x cheaper than parameter shift and ~110x cheaper than the original
pure-Python parameter shift, at T = 16. The speedup grows with T.

**What this means.** The optimization changes cost, not results: it is certified against the
exact shift rule, and the seeded smoke run reproduces the previously published table
bit-for-bit. Every number in `REPORT.txt` remains valid, and larger presets are now reachable
on a CPU.

## 4. B. Backend cross-validation

`compare_backends.py` on this machine:

| Backend | Result |
|---|---|
| PennyLane (`default.qubit`) | OK, max abs change in `<Z0>` = **2.22e-16** |
| Qiskit | OK, max abs change in `<Z0>` = **2.776e-16** (executed 2026-12-29, qiskit 2.6.3) |
| CUDA-Q, `lightning.gpu`, Aer-GPU | skipped (no GPU / not installed) |
| parameter-shift vs finite difference | OK, 1.67e-11 |
| shot estimator | OK, 3.16e-4 within tolerance 1.2e-2 |
| adjoint vs parameter shift | OK, 1.54e-16 (single), 4.44e-16 (batched) |

**What this means.** The reference simulator agrees with an independent framework at machine
precision on this circuit, so the "one simulator only" caveat is closed for the CPU case.
The GPU backends remain unexecuted.

## 5. C. The non-adversarial benchmark (`exp_benchmark.py`)

### C.1 The classical-boundary task does not learn (negative result)

The default task generates a smooth classical decision boundary. At 8 qubits, T = 16,
n = 1200, 40 rounds, 3 seeds:

| eps | test error | test risk |
|---|---|---|
| 0.5 | 0.5002 | 0.4995 |
| 1.0 | 0.4965 | 0.5000 |
| 3.0 | 0.4646 | 0.4945 |
| inf | **0.4568** | 0.4872 |

Even with no privacy noise the model is barely better than chance (0.5). Probes to rule
out the obvious causes:

| Probe | Result |
|---|---|
| learning rate 8 / 30 / 100 / 300 / 1000 (4q, T = 8, n = 240, 40 rounds) | 0.4208 / 0.4208 / 0.4458 / 0.4458 / 0.4458 |
| 200 rounds instead of 40 | 0.4208 |
| T = 16 gates, n = 480 | 0.4292 |
| 6 qubits, T = 12, n = 480 | 0.4625 |

**Interpretation.** Learning rate, rounds, capacity and qubit count do not move the error.
That is the signature of a task the ansatz cannot express, not of an optimization bug: a
`T`-gate hardware-efficient circuit with a single `Z0` observable is a very small function
class, and an arbitrary classical boundary is generally outside it. The label rule
`sign <Z0>` of a *circuit* is inside it by construction.

### C.2 The teacher task learns (positive result)

Same pipeline, labels from a fixed teacher circuit of the same ansatz.

4-qubit probe (n = 480, 100 rounds):

| eps | test error |
|---|---|
| inf | 0.1000 |
| 1.0 | 0.2313 |
| 0.3 | 0.7917 |

The `cpu8` preset (8 qubits, T = 16, n = 1200, 40 rounds, 3 seeds, n_test = 4612, certified
t = 0.02 at 95%):

| eps | test error | test risk | degradation vs non-private | T/(eps n) | ratio |
|---|---|---|---|---|---|
| 0.3 | 0.5616 | 0.4910 | 0.0715 | 0.0444 | 1.61 |
| 0.5 | 0.5616 | 0.4975 | 0.0780 | 0.0267 | 2.92 |
| 1.0 | 0.3746 | 0.5002 | 0.0807 | 0.0133 | 6.06 |
| 3.0 | 0.1959 | 0.4290 | 0.0095 | 0.0044 | 2.13 |
| inf | **0.0742** | 0.4195 | 0.0000 | - | - |

### C.3 Reading the privacy/utility curve

- **Learning is real**: non-private test error 0.074 at 8 qubits, far below chance.
- **Monotone degradation**: 0.074 (inf) -> 0.196 (eps 3) -> 0.375 (eps 1) -> 0.562 (eps <= 0.5).
  At eps <= 0.5 the noise dominates and the error is at (slightly above) chance.
- **The ratio column is not constant** (1.6, 2.9, 6.1, 2.1). The upper bound's privacy term is
  proportional to `T/(eps n)`, so a constant ratio would mean the measured degradation tracks
  that term with a fixed constant. It does not, over one decade in eps. This is consistent
  with what the manuscript already says: the constants are far from 1 and the bound is not
  numerically informative at these sizes.

**What this does NOT mean.** It does not validate the rate or the constants; one preset at
8 qubits cannot. It is the first point on this track that carries information at all
(previously only the smoke test existed), and it confirms the qualitative prediction
(monotone in eps) without resolving the quantitative one.

## 6. D. Figures and consistency

- `experiments/figures/fig1_privacy_rate.pdf`, `fig2_statistical_rate.pdf`,
  `fig3_shots.pdf` are generated from `results_v2.json`; `fig4_benchmark.pdf` from the
  `cpu8` run. This is the first time the manuscript's figures exist as vector files.
- `reconcile.py --strict` re-derived all 57 manuscript table cells from `results_v2.json`:
  **0 mismatches**, 0 label mismatches.
- `check_claim_map.py`: **29 declarations checked, 0 problems**.

## 7. What the results actually mean

1. **Nothing in the existing record changes.** The optimization is certified exact and the
   smoke regression is bit-identical, so all previously reported numbers stand.
2. **The benchmark track moved from "smoke only" to "one informative CPU-scale point"**:
   the teacher task at 8 qubits with certified error bars, monotone in eps. The remaining
   `paper`-preset (20 qubits) question is unchanged and still needs a GPU.
3. **A3 (ratio constancy) stays open**, so the Phase 2 GPU gate is not passed; with no GPU
   access here, that phase stays deferred.
4. **Task realizability matters more than scale.** The boundary-task negative at four
   settings (lr, rounds, T, qubits) is a useful caution: a "non-adversarial" synthetic task
   can still be unlearnable by a small VQC, and scaling qubits would not have fixed it.
5. **Hardware is untouched and still deferred**, as in the plan.

## 8. Real-data CPU benchmark

`experiments/exp_real_data.py` (2026-12-29) extends the benchmark to five real public datasets
(Iris, Wine, Breast Cancer Wisconsin, Banknote Authentication, Ionosphere; embedded with SHA-256
provenance) under a frozen protocol:
stratified seeded 70/30 split, q=4/T=8 ring, 30 rounds, ε ∈ {0.5, 1, 3, ∞} × 10 paired seeds,
primary endpoint paired test-risk degradation with bootstrap CIs, label-shuffled negative control.
Findings (`experiments/results_real_data.json`): non-private errors 0.258 / 0.296 / 0.380 / 0.354 /
0.246 against majority baselines 0.333 / 0.333 / 0.374 / 0.444 / 0.362; at ε ≤ 3 the DP noise dominates at these sample sizes
(errors at or worse than majority), with paired degradations that are distinguishable across seeds
but mostly below the certified test resolutions (gap95 = 0.20 / 0.19 / 0.10 / 0.067 / 0.133).
Banknote is the exception in the other direction: at ε=3 its degradation is 0.008, resolvable and
nearly free. Ionosphere's degradations exceed its resolution, but its shuffled-label control is
uninformative (the encoding's mean direction alone predicts the classes; the control does not fit
its shuffled labels yet matches the non-private error) and is reported as-is. In short: on small
real datasets at these privacy budgets the binding
constraint is statistical resolution, not the circuit.

## 9. Reproduce

```powershell
python experiments\exp_benchmark.py --preset cpu8 --eps 0.3,0.5,1,3,inf --out experiments\results_benchmark_cpu8.json
python experiments\exp_real_data.py
python experiments\compare_backends.py
python experiments\make_figures.py
python experiments\reconcile.py --strict
python experiments\check_claim_map.py
```
