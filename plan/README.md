# `plan/` — the experimental programme and the IQM migration plan

* **`experiment_plan.pdf`** (16 pages) — the deliverable. Three parts:
  1. **The experiment catalogue.** Thirty numbered experiments in six tracks (A: certification of
     the apparatus, B: the upper bound, C: the lower bounds, D: the quantum-specific content,
     E: privacy accounting, F: federated realism), each with the claim it tests, the criterion that
     would falsify it, the design, the scale, and an honest status label (`DONE` / `PARTIAL` /
     `TO DO`) against what `EXPERIMENTS.md` records as actually executed.
  2. **The framework assignment.** Which stack runs which experiment and why — PennyLane +
     `lightning.qubit` with JAX as the driver (per-record DP gradients), Qiskit/Aer as the
     independent cross-check, the dependency-free reference simulator as arbiter, CUDA-Q /
     `lightning.gpu` for the qubit-count-bound experiments, and plain NumPy — no quantum framework
     at all — for the lower-bound and accounting Monte Carlo.
  3. **The IQM migration plan.** A threat-model gate that must be passed before any data is sent
     to a cloud QPU, a compilation contract for the IQM native gate set (phased `RX` + `CZ`,
     trainable-gate count, parameter-shift validity, light-cone recomputation after routing),
     seven phases H0–H6 with entry/exit/abort criteria, proved shot budgets, a device-specific
     privacy-accounting section, a risk register, and a manifest/reproducibility specification.
* **`experiment_plan.tex`** — source. Rebuild with `tectonic -X compile experiment_plan.tex`
  (or `pdflatex experiment_plan` twice).
* **`RESOURCE_PLAN.md`** — the minimum-compute path through the programme: which experiments are
  worth running, in which order, with kill criteria, given no local GPU and no hardware. Built
  around the fact that only experiment 2 (the benchmark) and the barren-plateau sweep gain from a
  GPU; everything else is CPU Monte Carlo or arithmetic.
* **`Q1_ROADMAP.md`** — the path to a Q1 submission (target: Quantum): the gap list, the
  workstreams (submission hygiene + arXiv, client-level lower bound, shot noise as free privacy,
  experiments, framing), milestones with decision gates, and the submission checklist.

## The Lean results added for this plan

`RequestProject/QML/HardwareBudget.lean` (builds with no `sorry`; axioms: `propext`,
`Classical.choice`, `Quot.sound`):

| Name | Statement |
|---|---|
| `QML.hardware_total_error` | device offset $b$, shot error $t$ and sampling error $s$ add: a reported device number is within $b+t+s$ of the population risk |
| `QML.hardware_design` | the probabilistic form: with $\log(2/\delta)\le 2nNt^2$ executions, the device number is within $b+t+\text{gap}$ of the population risk except with probability $\delta$ |
| `QML.hardware_shot_budget_numeric` | 5000 circuit executions certify $\pm0.02$ at 95% confidence |
| `QML.hardware_testSetSize_numeric` | 5000 held-out records certify $\pm0.02$ at 95% confidence |
| `QML.DP.isDP_shotMechanism_readout` | with symmetric readout flip rate $r$, the raw shot count is $N\log(1+\Delta_r/\mu_r)$-DP, $\mu_r=(1-2r)\mu+r$, $\Delta_r=(1-2r)\Delta$ |
| `QML.DP.readout_privacy_param_le` | $\Delta_r/\mu_r \le \Delta/\mu$: readout error can only improve the shot-noise privacy parameter |
| `QML.DP.isDP_readoutMitigation` | readout mitigation is post-processing and preserves $\varepsilon$ |

These are what make the hardware section quantitative rather than advisory: the shot counts in the
budget table are machine-checked instances of the design rules, and the resolution at which a
device number may be compared with a proved bound is itself a theorem.
