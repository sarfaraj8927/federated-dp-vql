# Kaggle GPU experiments (CUDA)

This folder holds the GPU-bound follow-ups of `docs/NVIDIA_STACK.md`, kept
separate from `experiments/` so that nothing here can overwrite the canonical
CPU results (`experiments/results_v2.json`, `experiments/REPORT.txt`).

**Status.** The NumPy fallback was run in the authoring environment (Termux,
Python 3.13, NumPy 2.4.4): `self-test` passes against `experiments/vqc.py` at
floating-point precision, and the `smoke` benchmark and `smoke` barren sweep
reproduce the reference scripts' values to machine precision (the benchmark
also matches the committed smoke table). **The PyTorch/CUDA path was executed
on Kaggle (Tesla T4, float32) on 2026-12-30**: the CUDA self-test passes
against `experiments/vqc.py` (max gradient discrepancy `1.6e-7`), the
Experiment 2 `kaggle` pilot completed all 8 cells, and the Experiment 6b sweep
completed all 7 qubit points. The raw outputs (including checkpoints) are in
`kaggle/results/`; see "Executed pilot results" below. This is the pilot grid,
not the paper-scale preset.

Every run writes only the file given by `--out` (and, when `--out` is given, the
checkpoint `<out>.checkpoint.json`). It never touches `experiments/`.

## What is here

| File | Purpose |
|---|---|
| `kaggle_gpu_experiments.py` | Self-contained batched state-vector simulator (PyTorch GPU, NumPy fallback) + experiment runner. |
| `kaggle_gpu_experiments.ipynb` | Step-by-step Kaggle notebook wrapper. |

Two experiments are implemented:

1. **Experiment 2 — federated DP-SGD benchmark.** A 20-qubit, `T = 40`-gate
   hardware-efficient ansatz trained on a non-adversarial synthetic task with
   per-record L1 clipping, pooled averaging, float64 host Laplace noise and
   basic composition of `eps / rounds` per round. Data generation, circuit
   conventions, clipping order, noise draw and seeds follow
   `experiments/exp_benchmark.py`; the Batched simulator replaces the
   per-record parameter-shift loop with batched adjoint gradients.
   `parties` is recorded for parity with the reference script, but because the
   benchmark pools per-record clipped gradients, changing the party partition
   does not change the computed update in either script.
2. **Experiment 6b — barren-plateau sweep.** Gradient variance of a random
   hardware-efficient ansatz (`layers = qubits`, ring entanglers) using the
   parameter-shift estimator at `q = 8, 10, ..., 20` and optionally up to 24
   qubits. The circuit, RNG draw order and formula `n >= 1/(8 eps G)` mirror
   `experiments/exp_ablations.py::part_barren`.

## Why a separate simulator

`experiments/nvidia_backends.py` targets CUDA-Q, PennyLane-Lightning-GPU and
Qiskit Aer-GPU, but those packages are not installed on stock Kaggle images and
none of those backends has been exercised here. This folder instead uses
PyTorch, which ships with Kaggle's CUDA image. The simulator is a real/imag
decomposition of the exact state vector with chunked batching; it needs no
complex-number CUDA kernels. Reverse-mode adjoint differentiation computes all
`T` gradient coordinates in one forward and one backward sweep instead of
`2T` shifted circuit evaluations. That changes the cost of the simulation, not
the DP mechanism: privacy depends on the per-record clipped loss gradient, and
the accounting (`eps / rounds` basic composition) is unchanged. Report in any
methods note that gradients were computed by adjoint differentiation on an
exact simulator. This is **not** a hardware-faithful execution.

Host-side rules preserved from `docs/NVIDIA_STACK.md`:

- DP noise is sampled in **float64** with Python's `random.Random` on the host,
  never with a GPU RNG;
- clipping is **per record**, before averaging and noise addition;
- data and mechanism seeds are fixed on the host;
- no approximate tensor-network simulator is used.

## Presets

### Experiment 2 (`benchmark`)

| Preset | qubits | T | n train | n test | parties | rounds | seeds | eps grid | task |
|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `smoke` | 4 | 8 | 240 | 240 | 4 | 6 | 3 | `0.1,0.3,1,3,10,none` | boundary |
| `kaggle` | 20 | 40 | 2000 | 1000 | 20 | 20 | 2 | `0.5,1,3,none` | boundary |
| `paper` | 20 | 40 | 8000 | 4000 | 20 | 100 | 10 | `0.1,0.3,1,3,10,none` | boundary |

- `smoke` is a code-path check only, never evidence about hardware-scale
  behaviour.
- `kaggle` is a short 20-qubit pilot intended for one Kaggle GPU session.
- `paper` reaches the paper-scale configuration. Its full
  `eps x seeds` grid is a **multi-session** job; split it with the checkpoint
  mechanism below. Runtime depends strongly on the assigned GPU; measure one
  cell first rather than assuming a wall-clock.

Every option can be overridden, e.g. `--qubits`, `--gates`, `--n`, `--n-test`,
`--parties`, `--rounds`, `--seeds`, `--seed-base`, `--lr`, `--task
boundary|teacher`, `--eps-grid 0.1,1,none`, `--chunk-memory-mb 128`.

### Experiment 6b (`barren`)

| Preset | qubits | shifts per qubit | eps |
|---|---|---:|---:|
| `smoke` | `2,4,6` | 8 | 1.0 |
| `kaggle` | `8,10,12,14,16,18,20` | 150 | 1.0 |
| `kaggle_high` | `14,16,18,20,22,24` | 100 | 1.0 |

Each gradient sample uses two circuit evaluations (parameter-shift); the
parameter-shift estimator is intentional here because this experiment probes
the gradient itself, not a training loop. The fitted slope is ordinary
least squares of `log(variance)` against `log(2^q)`.

## Executed pilot results (2026-12-30)

Executed on Kaggle with a Tesla T4 (PyTorch 2.11.0+cu130, float32, chunk rows
64 at `q = 20`). Raw outputs, including checkpoints, are committed in
`kaggle/results/` (`selftest_cuda.json`, `e2_kaggle_gpu.json`,
`e6b_barren_gpu.json` and their `.checkpoint.json` companions). These are
separate from the canonical CPU results in `experiments/`; nothing here
overwrites them. The full paper-scale preset (`paper`: `n = 8000`, test 4000,
100 rounds, 10 seeds) has **not** been run.

**Self-test (CUDA).** Passed at `q = 3, 4, 5`: adjoint vs parameter-shift
`<= 2.1e-7`, forward vs `experiments/vqc.py` `<= 1.4e-7`, gradient vs
`vqc.py` `<= 1.6e-7` (float32 tolerances `1e-4`/`1e-3`).

**Experiment 2 pilot.** Command used `--preset kaggle --device cuda --task
teacher` (the preset's realizable task, overriding the default boundary task):
20 qubits, `T = 40`, `n = 2000`, test 1000, 20 parties, 20 rounds, 2 seeds,
`eps in {0.5, 1, 3, none}`, learning rate 8, clip 1. All 8 cells completed
(total wall 18696 s; approx. 2337 s per cell). Risk is the mean bounded loss
`(1 - y*mu)/2`; degradation is against the paired non-private mean risk.

| eps | test error (mean) | per-seed errors | mean test risk | degradation | T/(eps n) |
|---:|---:|---|---:|---:|---:|
| 0.5 | 0.3775 | 0.331, 0.424 | 0.499994 | 0.01079 | 0.04000 |
| 1.0 | 0.4685 | 0.847, 0.090 | 0.499721 | 0.01052 | 0.02000 |
| 3.0 | 0.1605 | 0.198, 0.123 | 0.492041 | 0.00284 | 0.00667 |
| none | 0.1455 | 0.142, 0.149 | 0.489202 | 0 | — |

Interpretation is deliberately narrow: with two seeds the eps = 1 cell is
dominated by one failed seed (error 0.847 against 0.090), so mean test error
is non-monotone in eps and no slope is fitted. The pilot demonstrates the
20-qubit GPU execution path end to end; it is not evidence for or against the
proved rate at paper scale.

**Experiment 6b barren sweep.** `q = 8, 10, ..., 20`, 150 parameter-shift
samples per point, ring entanglers, depth `layers = q`.

| q | gradient variance | required n at eps = 1 |
|---:|---:|---:|
| 8 | 1.58e-03 | 3.14 |
| 10 | 5.21e-04 | 5.48 |
| 12 | 1.20e-04 | 11.41 |
| 14 | 2.63e-05 | 24.36 |
| 16 | 6.56e-06 | 48.79 |
| 18 | 1.75e-06 | 94.59 |
| 20 | 3.76e-07 | 203.77 |

Fitted exponent of variance in `2^q`: `-1.013 +- 0.015` (R^2 = 0.9989);
required-`n` exponent `0.507 +- 0.007`, agreeing with the CPU sweep
(`-0.995 +- 0.014`, `0.498 +- 0.007`).

## Run on Kaggle — step by step

### 1. Prepare the notebook

1. Go to Kaggle → **Create → Notebook**.
2. In the right sidebar set **Accelerator → GPU T4 x2** (or another CUDA GPU).
3. Set **Internet → On** if you will clone the repository; if Internet is off,
   upload the repository as a Kaggle Dataset and attach it instead.
4. Under **Output / Persistence**, keep generated files under
   `/kaggle/working`. Download them from the notebook Output panel after the
   run, or copy them to a private Kaggle Dataset for reuse in later sessions.

Open `kaggle_gpu_experiments.ipynb` in the notebook editor (or create a blank
notebook and paste its cells). The notebook's first code cell clones the repo
(or lets you point at an attached dataset), checks `nvidia-smi` and PyTorch,
and changes into the repository directory.

Alternatively, run everything from a notebook code cell with shell commands:

```bash
cd /kaggle/working
git clone https://github.com/sarfaraj8927/federated-dp-vql.git
cd federated-dp-vql
python3 -c "import torch; print(torch.__version__, torch.cuda.is_available(), torch.cuda.get_device_name(0))"
```

### 2. Certify the simulator on the GPU first

```bash
python3 kaggle/kaggle_gpu_experiments.py self-test \
  --device cuda --dtype float32 \
  --out /kaggle/working/selftest_cuda.json
```

The self-test checks: (i) batched adjoint gradients vs parameter shift in the
same simulator, (ii) per-row parameter batches vs shared-theta evaluation, and
(iii) forward values and adjoint gradients vs the authoritative
`experiments/vqc.py` NumPy path (when the `experiments/` folder is present).
Tolerances are `1e-4` forward and `1e-3` gradient in float32, `1e-7` and `2e-6`
in float64. Keep `selftest_cuda.json` with the experiment JSON. If a float32
run is marginal, re-run the self-test with `--dtype float64` (tiny circuits,
so this is cheap even on a weak-fp64 GPU).

### 3. Run the Experiment 2 Kaggle pilot

```bash
python3 kaggle/kaggle_gpu_experiments.py benchmark \
  --preset kaggle --device cuda \
  --out /kaggle/working/e2_kaggle_gpu.json
```

Progress is printed per cell and the checkpoint is saved after every
`(epsilon, seed)` cell. If the process is interrupted, rerun the same command
with the same `--out` and checkpoint path; completed cells are skipped.

The default `--chunk-memory-mb 256` caps one real state-array allocation at
256 MiB (it fixes the batch rows to 64 at `q = 20` in float32). If the GPU runs
out of memory, retry with `--chunk-memory-mb 128` or `64`; if it is comfortably
within memory, `512` may improve throughput.

### 4. Split the paper-scale grid across sessions

A checkpoint is tied to everything that affects the computation—dataset size,
qubits, gates, rounds, seeds' algorithm, learning rate, task, and the resolved
backend/dtype—but **not** to the requested epsilon list or the number of seeds.
That lets you grow the grid across Kaggle sessions. Example:

```bash
# Session 1: two seeds at eps = 0.1
python3 kaggle/kaggle_gpu_experiments.py benchmark \
  --preset paper --device cuda --eps-grid 0.1 --seeds 2 \
  --out /kaggle/working/e2_paper.json

# Save e2_paper.json AND e2_paper.json.checkpoint.json.
# Session 2: upload both to /kaggle/working, then add eps = 0.3 for seeds 0,1
python3 kaggle/kaggle_gpu_experiments.py benchmark \
  --preset paper --device cuda --eps-grid 0.3 --seeds 2 \
  --out /kaggle/working/e2_paper.json

# Later: extend to all six epsilons and more seeds; only missing cells run.
python3 kaggle/kaggle_gpu_experiments.py benchmark \
  --preset paper --device cuda --eps-grid 0.1,0.3,1,3,10,none --seeds 10 \
  --out /kaggle/working/e2_paper.json
```

The output `rows` aggregates every cell stored in the checkpoint, even cells
from an earlier session with a different `--eps-grid`; `requested` reports
whether the current command's requested cells are all complete. Starting a new
checkpoint on the same `--out` path requires `--fresh` (or a different
`--out`/`--checkpoint`). A checkpoint created with a different backend or
dtype refuses to resume, to prevent mixing NumPy/CPU and CUDA results. Reusing
the same seed at the same epsilon is therefore not recomputed; change
`--seed-base` for a genuinely independent replication.

Note: because `--seeds` means seeds `0 .. seeds-1`, extending from 2 to 10
runs the eight new seeds for every epsilon requested in that command. Split
by epsilon and extend seeds deliberately if you need to fit a session quota.

### 5. Run the Experiment 6b barren-plateau sweep

```bash
python3 kaggle/kaggle_gpu_experiments.py barren \
  --preset kaggle --device cuda \
  --out /kaggle/working/e6b_barren_gpu.json
```

For the high-qubit sweep:

```bash
python3 kaggle/kaggle_gpu_experiments.py barren \
  --preset kaggle_high --device cuda --dtype float32 \
  --out /kaggle/working/e6b_barren_high_gpu.json
```

High-qubit points can be added across sessions with the same output path:
for example, run `--qubits 8,12,16,20` first and later `--qubits 22,24`. The
checkpoint signature excludes the qubit list but still locks samples, seed,
epsilon and backend. `q = 24` is memory-feasible thanks to chunking on a 16 GB
card, but it is slow because the ansatz has `T = q^2` gates; measure smaller
points first and reduce `--samples` if needed. The fit is descriptive: on a
finite qubit range it is not a proof of exponential decay and the `n` fit is
not a measurement at larger `q`.

## Output JSON

Both commands write machine-readable JSON. Common fields:

- `experiment`, `preset`, `config`, `rows`, `completed`;
- `environment` (Python, NumPy, PyTorch/CUDA availability and device name,
  git commit when available, command line);
- `notes` (including smoke-test and adjoint-differentiation disclaimers).

Experiment 2 additionally includes `per_seed`, `requested`,
`total_completed_records`, `rows[].privacy_term_T_over_eps_n` and
`rows[].degradation` relative to the non-private (`epsilon = null`) row. Each
stored per-seed record contains `test_error`, `test_risk`, `wall_seconds`,
`backend` and the final `theta`.

Experiment 6b additionally includes `fit_variance_vs_2q`,
`fit_required_n_vs_2q` (exponent in `2^q`, constant, R², standard error,
max residual and the proved slope tolerance from `experiments/fitting.py`) and
`resolved_backend`.

A run is a **CUDA run** only when `environment.simulator == "torch"` and
`environment.device == "cuda"` (and the per-seed `backend` fields agree). Do
not cite a NumPy/CPU smoke JSON as GPU evidence.

## Interpreting and reporting honestly

- These are **simulator experiments**, not hardware results. They say nothing
  about readout error, decoherence, crosstalk, or device calibration; see
  `docs/NVIDIA_STACK.md` §6 and `hardware/iqm/README.md` for the hardware
  track.
- More qubits do not tighten the proved upper bound at `n` of a few thousand;
  the benchmark is a test of the DP-SGD degradation curve and its
  `T / (eps n)` scaling, not a confirmation that the explicit bound is
  numerically small.
- The `kaggle` preset is a pilot. Only the completed `paper` grid, with
  recorded device, backend, dtype, chunking and all seeds, should be described
  as the paper-scale simulator run.
- Do not call the method "efficient", "optimal", or claim "quantum advantage";
  those words are unproved and forbidden by the repository's publication rules
  (`AGENTS.md`).
- The canonical, committed experiments remain the CPU results in
  `experiments/results_v2.json`; the executed GPU pilot outputs are stored
  separately in `kaggle/results/` and summarized in the manuscript as a pilot,
  without replacing the canonical CPU numbers.
