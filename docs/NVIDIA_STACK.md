# Running these experiments on NVIDIA's quantum stack

*Companion to `EXPERIMENTS.md` (what was measured), `SIMULATION_PLAN.md` (which framework fits
which experiment) and `experiments/nvidia_backends.py` (the code).*

## Short answer

Yes, and for exactly one of the six experiments it is the difference between "toy scale" and
"the scale a quantum venue would recognise". The stack is worth adopting for the second track —
a real, non-adversarial task with 20+ qubits, thousands of records and many seeds — and it is
worth adopting for the barren-plateau ablation, which needs qubit counts a CPU state vector
cannot reach. It is worth *nothing* for the experiment that is currently the paper's strongest,
the two-sided rate on the hard family: that one is Monte Carlo over a discrete privacy
mechanism, with no circuit to simulate.

The other thing to be clear about: **the choice of simulator cannot change the privacy
guarantee.** Differential privacy is a property of the mechanism — clip, average, add calibrated
noise — and the circuit simulator is upstream of it. A GPU changes what is *measurable*, not what
is *provable*. The things that do invalidate a differentially private experiment are listed in
§5, and none of them is about hardware.

## 1. What the stack consists of

| Layer | What it is | Where it enters here |
|---|---|---|
| **CUDA-Q** | Programming model (C++/Python) with swappable simulation *targets* and a kernel builder | The primary GPU driver: `experiments/nvidia_backends.py::CudaQBackend` |
| **cuQuantum** — cuStateVec | GPU state-vector primitives | Under CUDA-Q's `nvidia` target, PennyLane `lightning.gpu`, Qiskit Aer GPU |
| **cuQuantum** — cuTensorNet | Tensor-network contraction | CUDA-Q `tensornet` / `tensornet-mps` targets: high qubit count at low depth |
| **cuQuantum** — cuDensityMat | Density-matrix / open-system dynamics | Only if the quantum-message results of `QuantumChannel.lean` are to be simulated |
| **PennyLane-Lightning-GPU** | PennyLane device on cuStateVec, adjoint differentiation on device | `LightningGPUBackend`; the shortest path from the existing PennyLane code |
| **Qiskit Aer (GPU)** | `AerSimulator(device="GPU")` | `AerGPUBackend`; an independent second opinion |

CUDA-Q targets that matter for this project:

- `nvidia` — single-GPU state vector. Default choice up to ~30 qubits in fp64 on an 80 GB card.
- `nvidia` with `option="mgpu"` — one state vector distributed over several GPUs. Needed only
  when a *single* state vector no longer fits (see the memory line in §3).
- `nvidia` with `option="mqpu"` — one simulated QPU per GPU with asynchronous submission.
  **This is the target this project usually wants**: DP-SGD does not need one enormous circuit,
  it needs an enormous number of small ones (one per record, twice per parameter).
- `tensornet`, `tensornet-mps` — cuTensorNet. Good for the barren-plateau sweep at 30–40 qubits
  with shallow depth. `tensornet-mps` is *approximate*; see the warning in §5.
- `qpp-cpu`, `density-matrix-cpu` — CPU references, useful for cross-validation.

## 2. Experiment by experiment: does a GPU help?

| # | Experiment | Binding cost | GPU? | Recommended target |
|---|---|---|---|---|
| 1 | Two-sided rate on the hard family | Sampling from a discrete family; no circuit | **No** | CPU, `multiprocessing` over seeds |
| 2 | Non-adversarial benchmark, 20+ qubits | `2·T·n` circuit evaluations per round (per-record parameter-shift gradients) | **Yes, decisive** | `nvidia` + batched `observe`, or `mqpu` |
| 3 | Shot-noise privacy | One state preparation, then `N` samples; and an exact binomial log-likelihood-ratio computation | Mildly | `nvidia` with `shots_count`; **not** `tensornet-mps` |
| 4 | Non-i.i.d. parties | Many parties × modest circuits; embarrassingly parallel | Yes, through parallelism | `mqpu`, `observe_async` round-robin over GPUs |
| 5 | Composition in a real run | Accounting arithmetic + the same training loop as 2 | Only via 2 | as 2 |
| 6a | Light-cone ablation | Tiny circuits, exact cancellation | No | CPU |
| 6b | Barren-plateau ablation | Gradient variance at 20–40 qubits, thousands of samples | **Yes** | `nvidia`/`mgpu`, or `tensornet` at low depth |

The row that matters is 2. Everything the user's plan calls "not reachable here" is that row.

## 3. The cost model, with numbers

State vector: `16 · 2^q` bytes in fp64 complex (8 bytes in fp32).

| qubits `q` | one state vector (fp64) | how many fit in 80 GB |
|---|---|---|
| 20 | 16 MB | ~5 000 |
| 24 | 268 MB | ~300 |
| 28 | 4.3 GB | 18 |
| 30 | 17 GB | 4 |
| 32 | 69 GB | 1 |
| 34 | 275 GB | needs `mgpu` (4 GPUs) |

Work per circuit evaluation: `O(T · 2^q)` complex multiply-adds for `T` gates.

DP-SGD, per round: per-record gradients cost `2 · T · n` circuit evaluations (parameter-shift,
two shifted evaluations per parameter per record). For the `paper` preset of
`experiments/exp_benchmark.py` (`q = 20`, `T = 40`, `n = 8000`, `K = 100` rounds, 10 seeds):

```
2 · 40 · 8000 = 6.4e5 circuit evaluations per round
× 100 rounds × 10 seeds        = 6.4e8 circuit evaluations
× T · 2^q = 40 · 1.05e6        ≈ 2.7e16 complex multiply-adds
```

That is a GPU-hours-to-GPU-days job on a single A100/H100 with batching, and it is flatly
impossible in pure Python on a CPU (the reference simulator here does ~10⁴ evaluations/s at
`q = 4`, and the cost grows like `2^q`).

Three ways to cut it, in order of effectiveness:

1. **Batch the records.** All records share the parameter vector; only the encoding layer
   differs. `cudaq.observe(kernel, op, thetas, features)` broadcasts over argument lists in one
   launch. At `q = 20`, batching 2 000 records is 32 GB of state — comfortable on one card.
   `CudaQBackend.grad_batch` in `experiments/nvidia_backends.py` assembles the whole
   `2 · T · n` shifted set as a single broadcast.
2. **Use `mqpu` across GPUs** for the outer loops that are independent anyway: seeds, parties,
   `epsilon` values. `observe_async(..., qpu_id=i)` and collect futures.
3. **Use adjoint differentiation** (`lightning.gpu` with `diff_method="adjoint"`) — one backward
   pass instead of `2T` evaluations, i.e. a factor `~2T = 80` here. This is legitimate *for the
   value of the gradient*: the noise calibration depends on the sensitivity of the gradient, not
   on how it was computed. It is **not** legitimate to then describe the run as hardware-faithful;
   the accounting in this project is stated for parameter-shift, and a hardware run would pay the
   `2T` factor and the shot noise. Report which was used.

Memory for batching is the real constraint, not the single state vector: prefer many medium
circuits (`mqpu`, batching) over one giant one (`mgpu`) unless `q > 32`.

## 4. Concrete recipe

Install (any one of):

```bash
# container (simplest; ships CUDA-Q + cuQuantum)
docker run --gpus all -it nvcr.io/nvidia/quantum/cuda-quantum:latest

# or pip, on a CUDA 12 machine
pip install cudaq                     # CUDA-Q + cuQuantum runtime
pip install pennylane pennylane-lightning-gpu custatevec-cu12
pip install qiskit qiskit-aer-gpu
```

Certify the backend *before* trusting any curve it produces:

```bash
python3 experiments/compare_backends.py            # reference vs PennyLane vs Qiskit
python3 -c "
import sys; sys.path.insert(0,'experiments')
import backends, nvidia_backends, random, math
gates=[('ry' if k%2==0 else 'rz', k%6) for k in range(12)]
ref = backends.ReferenceBackend(6, gates)
gpu = nvidia_backends.make_gpu_backend('cudaq', 6, gates)
rng = random.Random(0)
worst = 0.0
for _ in range(200):
    th=[rng.uniform(-math.pi,math.pi) for _ in gates]
    x=[rng.uniform(-math.pi,math.pi) for _ in range(6)]
    worst=max(worst, abs(ref.expval(th,x)-gpu.expval(th,x)))
print('max |reference - cudaq| =', worst)      # expect ~1e-12 (fp64) / ~1e-6 (fp32)
"
```

Then run the experiment that needs the hardware:

```bash
python3 experiments/exp_benchmark.py --preset paper --backend cudaq \
        --out experiments/results_benchmark_paper.json
```

and, for the barren-plateau sweep at high qubit count, raise `qubit_range` in
`experiments/exp_ablations.py::part_barren` and point `random_ansatz` at a GPU backend (the
function currently calls the reference simulator directly; the one-line change is to take a
backend argument, as `exp_benchmark.py` does).

Sanity check on the sizing before burning GPU time: `experiments/shot_budget.py` evaluates the
*proved* design rules of `RequestProject/QML/SimulationDesign.lean` — how many held-out points and
how many shots a claimed accuracy costs. A curve reported at 1% resolution needs ≈2·10⁴ circuit
executions in total for each point on it; a single *gradient coordinate* at 1% resolution needs
≈2·10⁴ shots per record per evaluation. That asymmetry, not the state-vector size, is what makes
shot-based DP-SGD expensive.

## 5. What must not change when the backend does

These are the mistakes that would invalidate the results, and none of them is a hardware issue:

1. **Noise sampling.** Sample the Laplace/Gaussian noise in float64 on the host, and prefer a
   discrete mechanism (`RequestProject/QML/DiscreteLaplace.lean`) — naive floating-point sampling
   of a continuous Laplace does not realize the claimed `ε`, a known attack on DP
   implementations. Never sample DP noise with a float32 GPU RNG.
2. **Clipping order.** Clip *per record*, then average, then add noise. Batching on a GPU makes
   it tempting to clip the batch mean; that breaks the sensitivity bound the noise is calibrated
   to.
3. **Accounting must match the loop.** The per-round `ε` in the code must be the one the
   composition theorem is applied with, and the subsampling scheme in the code must be the one
   the amplification theorem assumes (`Amplification.lean`).
4. **Shot sampling must be exact.** The shot-noise privacy theorem
   (`QML.DP.isDP_shotMechanism`) is a statement about the binomial law of the released count.
   Approximate simulators — `tensornet-mps` with bond-dimension truncation, or any noisy-sampling
   shortcut — do not produce that law, and the guarantee does not transfer. Exact state-vector
   sampling (cuStateVec, Aer statevector) does.
5. **fp32 versus fp64.** fp32 is fine for accuracy curves at these tolerances, but the light-cone
   ablation checks *exact* cancellation: at fp32 the out-of-cone perturbation lands at ~1e-7
   rather than ~1e-15, which is still a null result but a much weaker one. Run that ablation in
   fp64.
6. **Reproducibility.** GPU reductions are not bitwise deterministic across runs; seed the *data
   and mechanism* RNGs on the host so that a run is reproducible where it matters.

## 6. What a GPU still would not buy

- **Item 1 stays a CPU job.** The two-sided-rate experiment samples from a discrete distribution
  and applies a discrete mechanism. There is no circuit in the inner loop.
- **Hardware realism is a separate question.** A simulator with `shots_count=N` reproduces
  sampling noise but not readout error, decoherence or crosstalk. The shot-privacy claim is stated
  for the ideal binomial; on a device, readout error changes the likelihood ratio and the
  effective `ε` must be recomputed from the calibrated confusion matrix. That is a real open item,
  not a simulation detail.
- **The bounds do not become tighter.** The explicit upper bound of
  `QML.federated_private_excess_risk` is vacuous (> 1/2) at `n` of a few thousand — see the
  sandwich table in `EXPERIMENTS.md`. More qubits do not fix that; only larger `n`, or a sharper
  bound, does.

## 7. What was and was not run here

Everything reported in `EXPERIMENTS.md` and `experiments/REPORT.txt` was produced by the
dependency-free CPU code in `experiments/`, on one core, with no scientific Python stack, no GPU
and no vendor simulator. `experiments/nvidia_backends.py` and the `small`/`paper` presets of
`experiments/exp_benchmark.py` have **not** been executed: they are written against the documented
APIs and are meant to be certified by the cross-validation snippet in §4 on a machine that has
them. The `smoke` preset was run, and its table is labelled in the report as a code-path check
rather than as evidence.
