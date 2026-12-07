# Which simulation? A plan for the numerical side of this project

**Status of this document.** This is engineering advice plus a *proved* sizing rule. The sizing
rules in §5 are theorems (`RequestProject/QML/SimulationDesign.lean`, no `sorry`); everything else
— the framework comparison, the cost estimates, the protocol — is judgement, and is marked as such.
The code accompanying it is in `experiments/backends.py` (three interchangeable backends),
`experiments/compare_backends.py` (a cross-validation harness), `experiments/shot_budget.py`
(the sizing calculator) and `experiments/backend_demo.py` (a federated DP training run in which the
simulator is a command-line flag). Of these, only the dependency-free reference backend has been executed
here; the PennyLane and Qiskit backends are supplied so the study can be reproduced on the standard
stacks, and `compare_backends.py` is exactly the script that certifies them before use.

**GPU addendum.** This document compares CPU-oriented stacks. `NVIDIA_STACK.md` extends it to
NVIDIA's quantum stack (CUDA-Q with the `nvidia`/`mgpu`/`mqpu`/`tensornet` targets, cuQuantum,
`lightning.gpu`, Aer-GPU): which of the six experiments is actually GPU-bound (essentially one —
the 20+ qubit benchmark — plus the barren-plateau sweep), the cost model with numbers, and the
privacy-critical rules that a change of backend must not break. The GPU backends are
`experiments/nvidia_backends.py`, and `compare_backends.py` now includes them in its sweep, so the
same certification command works on a GPU machine.

---

## 1. The short answer

**PennyLane is the better default for this project, Qiskit is the better second opinion, and
neither should be the whole answer.** Concretely:

| role | tool | why |
|---|---|---|
| main experiment driver | **PennyLane** + `lightning.qubit`, JAX interface | differentiable by design; one line to switch between analytic, adjoint and parameter-shift gradients; `vmap` over the data set, which is what per-example DP gradient clipping needs |
| independent cross-check | **Qiskit** (`quantum_info.Statevector`, Aer) | catches convention and implementation errors that a single stack hides; also the natural path if any run is ever moved to hardware |
| ground truth / regression test | the **dependency-free reference simulator** in `experiments/vqc.py` | ~200 lines, no version drift, exact; it is the arbiter when the two frameworks disagree |
| the lower-bound experiments | **plain Python/NumPy, no quantum framework at all** | the hard family of `PrivateMinimax.lean` is a discrete distribution over gate indices and labels; simulating it through a quantum SDK adds cost and risk and buys nothing |

The last row is the one most easily got wrong. Roughly half of what this project needs to measure
is not a quantum simulation problem: it is Monte Carlo over a privacy mechanism. Running that
through a circuit simulator is a large constant-factor tax on the experiment that matters most.

## 2. Choose the simulator per experiment, not per project

The six experiments in `EXPERIMENTS.md`, and the ones the paper's open problems call for, have
genuinely different requirements.

| experiment | what it measures | simulation actually required | recommended |
|---|---|---|---|
| 1–2. federated DP training, generalization gap and privacy/utility curve | risk of a trained model, many `(ε, seed)` configurations | exact expectation values; gradients; **many repetitions** | state-vector, analytic; PennyLane + `lightning.qubit`, adjoint gradients |
| 3. shot noise as a DP mechanism (`ShotNoise.lean`) | privacy loss of a raw shot count | **true sampling**: the object of study *is* the multinomial outcome | sampling simulator (or exact binomial resampling of the analytic value, which has the same law and is reproducible) |
| 4. barren plateaus (`LightCone.lean`, plateau obstruction) | variance of a gradient coordinate across random parameters | **many qubits** (the effect is exponential in `q`), no noise | `lightning.qubit`/`lightning.gpu`, or qsim; consider Clifford-based estimators to reach `q > 30` |
| 5. numerics of the bounds (`Numerics.lean`) | arithmetic | none | plain Python |
| 6. the hard family of the minimax lower bound | excess risk of an ε-DP learner on a discrete distribution | **none — it is not a circuit experiment** | plain Python/NumPy |
| (open) quantum messages between parties (`QuantumChannel.lean`) | privacy of a state sent to the server | **density matrices and channels** | PennyLane `default.mixed` or Qiskit Aer `density_matrix` |

Two consequences worth stating explicitly.

* **Do not use a shot-based device for the training loop unless shot noise is the object of
  study.** The theorems separate the two error sources (`FiniteShot.lean`: shot error, and
  uniform convergence: statistical error), and an experiment is easier to read if it varies one at
  a time. Use analytic expectation values for the optimizer, and add shot noise as a deliberate,
  separately-swept axis.
* **Do not use adjoint differentiation and then claim hardware realism.** Adjoint/backprop
  gradients cost `O(1)` circuit simulations where parameter-shift costs `2T`, which is why they are
  the right choice for the sweeps — but they are not implementable on a device, and the gradient
  *sensitivity* computations that drive the privacy accounting (`ParamShift.lean`) are stated for
  parameter-shift. Use adjoint for speed, and verify on one configuration that parameter-shift
  reproduces the same curve. `experiments/compare_backends.py` performs the corresponding check
  at the level of a single gradient.

## 3. PennyLane vs. Qiskit, on the axes that matter here

Both are mature, both simulate the same circuits, and for a 4–20 qubit hardware-efficient ansatz
either will work. The differences that bear on *this* project:

**Differentiability and per-example gradients.** The central object here is a differentially
private gradient step: clip *each record's* gradient to a fixed norm, average, then add noise.
Averaging first and clipping afterwards is a different (and much weaker) mechanism, so the
simulator has to expose per-record gradients cheaply. PennyLane's autodiff interfaces — in
particular the JAX one, where `jax.vmap` maps a QNode over a batch — make this natural. In Qiskit
the same thing is done by hand, batching circuits through a primitive and differentiating with
explicit parameter-shift. Advantage: PennyLane, and it is the single biggest practical difference.

**Speed at moderate qubit counts.** PennyLane's `lightning.qubit` (C++) and Qiskit Aer are
comparable; both are far above a pure-Python simulator. For very large `q`, specialised backends
(qsim, Qulacs, tensor-network / MPS methods, `lightning.gpu`) matter more than the choice of front
end. Advantage: a draw, with the caveat that the barren-plateau experiment is the one where this
matters and where a GPU or MPS backend should be considered from the start.

**Noise and channels.** Both support density-matrix simulation. Qiskit's noise modelling is more
detailed and hardware-calibrated; PennyLane's `default.mixed` is simpler and differentiable.
For the `QuantumChannel.lean` experiments — which need an *arbitrary* unital channel, not a
device-calibrated one — either is adequate. Advantage: Qiskit for realism, PennyLane for
differentiability.

**Path to hardware.** If any run is ever to be executed on a device rather than simulated, Qiskit
with the IBM runtime is the shortest path; PennyLane can also dispatch to hardware through plugins.
Advantage: Qiskit, but this project's claims are asymptotic and do not need hardware.

**Reproducibility.** A privacy experiment's conclusion depends on random draws in a way an accuracy
experiment does not, so seeding must be exact and the noise must not come from a device-internal
RNG you do not control. Both frameworks allow this; the code in `experiments/backends.py` keeps all
sampling under the experiment's own `random.Random` instance for precisely this reason.

**Other stacks.** Cirq + qsim is a reasonable substitute for the high-qubit-count experiment;
Qulacs and Yao.jl are faster still for small circuits run many times; TensorFlow Quantum is not
recommended for new work. None of these change any conclusion of the project.

## 4. The DP side is where simulation choice can silently invalidate results

None of the frameworks above knows anything about differential privacy, and the mistakes that
matter are all on that side.

1. **Per-example clipping before averaging** (see above). This is a property of the loop, not of
   the simulator, and it is the most common error.
2. **Composition accounting must match the loop.** `Composition.lean` charges `ε_total = Kε` for
   `K` adaptive rounds; if the code runs `K` rounds but reports the per-round `ε`, every point on
   the privacy/utility curve is mislabelled. If subsampling amplification is used
   (`Amplification.lean`), the sampling in the code must be the sampling the theorem assumes
   (Poisson subsampling and fixed-size sampling without replacement give different amplification).
3. **Floating-point noise sampling is not the mechanism you proved.** Continuous Laplace/Gaussian
   noise generated from a floating-point PRNG is known not to satisfy the definition exactly. For
   a simulation whose purpose is to *illustrate* a bound this is harmless; if the mechanism itself
   is ever the object of the claim, use the discrete mechanisms — the project already formalizes
   the discrete Laplace mechanism in `DiscreteLaplace.lean`.
4. **The simulator does not affect the privacy guarantee at all.** Privacy is a property of the
   released message as a function of the data; the state-vector code is post-processing of nothing
   private. So the choice of PennyLane vs. Qiskit can change the *utility* curve by a floating-point
   epsilon and cannot change the ε. This is worth stating in the paper, because it means the
   simulation choice is purely a question of cost and correctness, not of validity.

## 5. How large must the simulation be? (this part is proved)

`RequestProject/QML/SimulationDesign.lean` turns the concentration inequalities into explicit
design rules. Write `t` for the target accuracy of the reported risk and `1 − δ` for the
confidence.

* **Test set** (`QML.testSetSize_design`): `n_test ≥ log(2/δ) / (2t²)` held-out points make the
  measured risk `t`-accurate except with probability `δ`.
* **Shots** (`QML.shotCount_design`): the shot-estimated risk is `t`-accurate except with
  probability `δ` as soon as the **total number of circuit executions** satisfies
  `n · N ≥ log(2/δ) / (2t²)`. Only the product appears: at a fixed accuracy for the *reported
  risk*, it does not matter how the budget is split between data points and repetitions per point.
* **Combined** (`QML.simulation_design`): what the simulator prints is within `t_shot + t_sample`
  of the population risk, so a measured curve may be compared with a proved bound at that
  resolution and no finer.
* **A proved instance** (`QML.shotCount_design_numeric`, `QML.testSetSize_design_numeric`): at
  `t = 0.01`, `δ = 0.05`, twenty shots on each of a thousand points, and twenty thousand held-out
  points, satisfy the rules.

`python3 experiments/shot_budget.py` prints the table:

```
  acc t    conf 1-δ n_test       total shots    N at n=1000
  0.050    0.95     738          738            1
  0.020    0.95     4612         4612           5
  0.010    0.95     18445        18445          19
  0.005    0.95     73778        73778          74
  0.001    0.95     1844440      1844440        1845
```

The practical reading, and the reason the "should we sample?" question has a clean answer:

* a **reported risk** at 1% accuracy costs about `2·10⁴` circuit executions *in total*, because
  the shot errors of different data points average out — sampling is cheap here;
* a **single gradient coordinate** at 1% accuracy costs about `2·10⁴` shots *per data point per
  parameter-shift evaluation*, because those errors do not average out inside one coordinate —
  sampling is ruinous here.

Hence: exact state-vector expectation values inside the optimizer, sampling only for the reported
metrics and for the shot-noise-as-privacy experiment. This is a conclusion about *what kind* of
simulation to run, and it is independent of which framework runs it.

## 6. What fits, and what it costs

Rough state-vector budget (judgement, not proved): a complex-128 state vector needs `16 · 2^q`
bytes — 16 MB at 20 qubits, 16 GB at 30. A single 20-qubit circuit with a few hundred gates is
sub-millisecond on a C++ simulator; the cost of an experiment is then

```
    circuits ≈ (rounds) × (records) × (2 × gates for parameter-shift, or ~1 for adjoint) × (seeds) × (ε values)
```

For the flagship privacy/utility sweep — 5 rounds, 1000 records, 6 gates, 5 seeds, 6 values of ε —
that is about `2·10⁶` circuit evaluations with parameter-shift and about `10⁵` with adjoint. Both
are minutes-to-hours on a laptop at ≤ 12 qubits; the parameter-shift version at 20 qubits is an
overnight job and should use `lightning.qubit` or a GPU backend.

Recommended scale for the paper's experiments: **8–12 qubits** for the sweeps (large enough that
the state space is not trivially small, small enough that the sweep is cheap and repeatable), and
a separate, single-purpose run at **20–28 qubits** for the barren-plateau claim, where qubit count
is the independent variable and the number of configurations is small.

## 7. Conventions, and the cross-validation harness

Three stacks, three conventions; a mismatch produces a plausible curve that answers a different
question. The ones that bite:

* **Endianness.** Qiskit is little-endian (qubit 0 is the least significant index); PennyLane and
  the reference simulator here treat wire 0 as most significant. `QiskitBackend` reverses wires
  internally and uses the Pauli string `"Z" + "I"*(q−1)` so that all three report the same `⟨Z₀⟩`.
* **Rotation sign and half-angle.** `RY(θ) = exp(−iθY/2)` in both frameworks and in
  `experiments/vqc.py`; a stray factor of two here shifts every learning curve without breaking
  anything visibly.
* **Gradient factor.** The parameter-shift rule for a single-Pauli generator is
  `½[f(θ+π/2) − f(θ−π/2)]`; `compare_backends.py` checks it against a central finite difference.

Run

```
python3 experiments/compare_backends.py
```

before trusting any backend. It compares every installed backend against the reference on random
inputs (tolerance `10⁻⁹`), checks the parameter-shift gradient against finite differences, and
checks that the sampled estimator is unbiased within its own Hoeffding tolerance. In the
environment where this document was written, PennyLane and Qiskit are not installed, so the script
reports them as skipped and verifies only the reference backend and the gradient/shot checks; with
the frameworks installed it is the certificate that the three agree.

## 8. Recommended protocol, in order

1. `pip install pennylane pennylane-lightning qiskit` (and `jax` if per-example gradients are to be
   vectorized).
2. Run `experiments/compare_backends.py`; do not proceed until every installed backend passes.
   Then run `experiments/backend_demo.py --backend <name>` on each installed backend: it performs
   a small federated DP training run through the common interface and prints the risks together
   with the resolution at which they may be read, so the same learning loop can be compared across
   stacks before a full sweep is launched.
3. Fix the sizing with `experiments/shot_budget.py` from the accuracy you intend to claim, and
   report that resolution as the error bar on every plotted point (`QML.simulation_design`).
4. Run the sweeps analytically on `lightning.qubit`, with per-example clipping and the composition
   accounting that matches the loop.
5. Re-run **one** configuration with parameter-shift gradients, one with Qiskit, and one with a
   shot-based device, and check the three against the analytic curve within the resolution of
   step 3.
6. Run the shot-noise-as-privacy and the barren-plateau experiments separately, with sampling and
   with high qubit counts respectively.
7. Keep the lower-bound Monte Carlo in plain Python; it is not a circuit experiment.

## 9. Where this sits relative to the theory

`EXPERIMENTS.md` records what has actually been run so far: small, synthetic, and on the reference
simulator. This plan does not change the theorems, and the limitation recorded in `PAPER.md` §10
— that the experiments are small and synthetic — stands until the protocol above is executed at
the recommended scale. What is new here is that the *size* of a trustworthy experiment is no
longer a matter of taste: §5 is proved, and it says what a given claim costs in circuit
executions.
