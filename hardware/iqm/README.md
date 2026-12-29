# H4 — Shot noise as a privacy mechanism on IQM hardware

This folder implements phase **H4** of `plan/experiment_plan.tex`: a one-qubit,
device-measurement test of the per-release shot-noise privacy law on fixed
synthetic data. It keeps its code and outputs separate from `experiments/`, so
nothing here can overwrite the canonical CPU results.

**Status.**

- The **synthetic** path (Python standard library only) was executed in the
  authoring environment (Termux, Python 3.13): quick and full presets, resume,
  and pure re-analysis from the saved JSON were checked.
- The **fake** and **device** paths are written against the current IQM Qiskit
  adapter (`iqm-client[qiskit]`, inspected at version `37.1.1`, with
  `qiskit 2.1.2` and `qiskit-aer` as resolved by that extra). They were not
  executed in the original authoring environment, which has no Qiskit/IQM
  packages and no IQM Resonance token. **Update (2026-12-29):** the H4 and H2
  device quick presets have since been executed on IQM Garnet from a Colab
  runtime; see [Device runs executed](#device-runs-executed). H3's device mode
  has not been executed yet.
- Only a completed `--mode device` JSON with top-level
  `"is_hardware_result": true` is an IQM hardware result. Synthetic and fake
  JSON files set `"is_hardware_result": false` and are code-path checks only.

## What the experiment does

`exp_h4_shot_privacy.py` implements the H4 procedure of
`plan/experiment_plan.tex`:

- one logical qubit is prepared in the amplitude-encoded Bernoulli state
  `RY(2 asin(sqrt(p)))|0>`, whose ideal outcome `'1'` probability is `p = k/n`.
  The observable is `f(x) = 2x - 1 in [-1, 1]`, so the pooled mean `f` maps to
  the pooled success rate `p = k/n`;
- two neighbouring synthetic data sets differ in one record:
  `n = 200`, `k_A = 60`, `k_B = 61`, `p_A = 0.30`, `p_B = 0.305`,
  `Delta = 1/n = 0.005`;
- the privacy floor is `mu = 0.25`, the target is `eps_target = 1.0`, and the
  single-release free-privacy threshold is
  `eps_target * mu * n = 50` shots;
- raw per-shot records are collected at several shot counts `N` spanning that
  threshold, with calibration circuits preparing `|0>` and `X|0>` before and
  after the data jobs;
- the analysis estimates the readout flip rates `r0 = P(1|0)`,
  `r1 = P(0|1)` and `r_sym = (r0 + r1)/2`, checks the interval hypothesis
  `p in [mu_r, 1 - mu_r]` with `mu_r = (1 - 2 r) mu + r`, compares the theorem
  bound `N log(1 + Delta_r / mu_r)` against the exact endpoint binomial pair
  loss, and tests the independent-shot model with a Pearson chi-square
  goodness-of-fit of the per-circuit count histogram and a lag-1 serial
  correlation test of consecutive shots inside each circuit.

This is **fixed state preparation**, not a variational-circuit training run:
there are zero trainable gates, contract C2 is not applicable, and the light
cone has size 1. The script is a standalone H4 procedure and measures its own
pre/post readout calibration; it does **not** replace the H1/H2 entry
conditions of the full hardware plan and does not measure the systematic device
offset `b` (see [Resolution](#resolution-btgap)). No `b + t + gap` population
risk is reported.

### Threat model and standing decision

- **Gate 0 route:** route (i) of `plan/experiment_plan.tex` Rule 1 — public or
  synthetic data only. No private records are sent to the device and no
  privacy budget is spent.
- In any deployment (including H5), the formal privacy guarantee is carried by
  a seeded classical discrete mechanism (`QML.DP.dlap` on the host); device
  shot noise is measured as **additional, unclaimed** privacy and is **not**
  counted in the formal budget. Correlated errors, calibration drift, and a
  device RNG outside the experiment's control are three independent reasons
  not to rely on a physical process as the sole source of a formal guarantee.

## Files

| File | Purpose |
|---|---|
| `exp_h4_shot_privacy.py` | H4 runner: synthetic, fake, and IQM device modes; raw-record manifest; analysis; resume; report printer |
| `requirements.txt` | Optional SDK dependencies for fake/device modes (not needed for synthetic mode) |
| `README.md` | This file |

## Install (fake and device modes only)

Synthetic mode needs only Python 3. The current IQM SDK is
`iqm-client[qiskit]`; the legacy `qiskit-iqm` and `cirq-iqm` packages are
obsolete/deprecated by IQM. Official repositories used to align the API usage:

- `https://github.com/iqm-finland/iqm-client` — `IQMProvider`, `IQMBackend`,
  `IQMJob`, fake backends, and the Qiskit adapter;
- `https://github.com/iqm-finland/resonance-example-notebooks` — Resonance
  provider and notebook usage.

Use a clean environment (IQM currently supports Python 3.11–3.14):

```bash
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install --upgrade pip
python3 -m pip install -r hardware/iqm/requirements.txt
```

`iqm-client[qiskit]` installs Qiskit and Qiskit Aer as extras. If a newer SDK
release changes names or signatures, check the two IQM repositories above before
running; do not silently edit a recorded manifest.

## Run

All modes write only the file given by `--out` (plus a temporary
`<out>.partial.json` checkpoint that is removed after a successful run). They
never write to `experiments/`.

### 1. Synthetic simulation (standard library; runnable anywhere)

```bash
python3 hardware/iqm/exp_h4_shot_privacy.py \
  --mode synthetic --preset quick \
  --out /tmp/h4_synthetic_quick.json
```

With the default seed the authoring-environment quick run takes about a second
and yields exit outcome `a` on the synthetic independent-shot data path. The
full preset takes several seconds and writes about 1.7 MB of JSON because
every raw shot bit is stored:

```bash
python3 hardware/iqm/exp_h4_shot_privacy.py \
  --mode synthetic --preset full \
  --out /tmp/h4_synthetic_full.json
```

Useful overrides: `--shots 8,16,32,64,128,256`, `--repeats`, `--cal-shots`,
`--seed`, `--bootstrap`, `--n`, `--k-a`, `--k-b`, `--mu`, `--eps-target`,
`--r-syn`. Neighbouring data sets require `k_B = k_A + 1`.

### 2. Fake IQM backend dry run (local noisy simulation)

```bash
python3 hardware/iqm/exp_h4_shot_privacy.py \
  --mode fake --fake-backend garnet --qubit-name QB1 \
  --preset quick \
  --out /tmp/h4_fake_garnet.json
```

Available fake backends: `garnet`, `apollo`, `adonis`, `aphrodite`, `deneb`.
`--fake-backend` uses the matching `IQMFake*` backend's `noise_model`. The
stock `IQMFakeBackend.run` does not forward `memory=True` to Qiskit Aer, so
this script runs Qiskit Aer directly with the fake backend's noise model and
`memory=True`, seeding the simulator from the manifest seed. `deneb` uses a
star architecture with a computational resonator and `MOVE` gates; the
single-qubit relocation assertion rejects any two-qubit operation, so prefer
the other fake backends unless you adapt the layout. Fake runs still set
`is_hardware_result: false`.

### 3. IQM device run (Resonance or on-premises IQM server)

Authentication is read from the environment by `IQMProvider` /
`IQMClient.from_url`:

```bash
export IQM_TOKEN='<your Resonance token>'       # or: export IQM_TOKENS_FILE=/path/to/tokens.json
# optional defaults:
export IQM_SERVER_URL='https://resonance.iqm.tech/'
export IQM_QUANTUM_COMPUTER='garnet'
```

The script never accepts a token on the command line and never stores a token
in its JSON (only the auth mode name, server URL, and quantum-computer name).

Quick device run:

```bash
python3 hardware/iqm/exp_h4_shot_privacy.py \
  --mode device \
  --url https://resonance.iqm.tech/ --quantum-computer garnet \
  --qubit-name QB1 \
  --preset quick \
  --out hardware/iqm/results/h4_iqm_quick.json
```

Full device run (~825k shots, medium allocation):

```bash
python3 hardware/iqm/exp_h4_shot_privacy.py \
  --mode device \
  --url https://resonance.iqm.tech/ --quantum-computer garnet \
  --qubit-name QB1 \
  --calibration-set-id <UUID> \
  --preset full \
  --out hardware/iqm/results/h4_iqm_full.json
```

Notes for the device path:

- The target qubit is selected by `--qubit-name` (default `QB1`); the backend
  uses `qubit_name_to_index` and the submitted full-width circuit is mapped
  with an explicit `qubit_index_to_name={phys_idx: qubit_name}` argument to
  `backend.run`. If the qubit name is wrong, the error lists the available
  physical qubits.
- `--calibration-set-id UUID` pins the calibration snapshot for transpilation
  and execution. Without it, the server's current default calibration set is
  used for the whole run. Every job result is checked: if the result's
  calibration set differs from the backend's or cannot be read, the script
  aborts rather than mixing calibration snapshots.
- `--use-timeslot` submits to the timeslot queue; `--job-timeout` (default
  3600 s) bounds the wait for each job. `--job-timeout 0` uses the IQM client's
  default timeout.
- **Resume:** after each job the partial state is saved atomically to
  `<out>.partial.json`. Re-run the same command with `--resume` to skip
  completed jobs. The checkpoint is fingerprinted by mode, model, shot design,
  seed, derived seeds, backend/device fields, calibration set ID, and logical/
  transpiled QASM; a mismatch is refused. On a device run without an explicit
  `--calibration-set-id`, a server-default calibration change between sessions
  will therefore cause resume to refuse; pass an explicit calibration set UUID
  if you need multi-session resumability.
- **Batching caveat:** quick has 8 jobs and full has 9 jobs; the largest full
  data job batches 400 circuits (200 repeats × A/B) at up to 1024 shots each.
  Check current Resonance queue/batch limits before submitting; if you must
  reduce the design, record the actual `--shots/--repeats/--cal-shots` used and
  do not mix configurations across the same output file. You can point
  `--out` inside `hardware/iqm/results/` (create the directory) and commit the
  resulting JSON separately after review.
- The plan's H4 entry assumes H2 complete and `r` measured in H1. This script
  measures its own pre/post readout calibration, but a clean device run alone
  still does not establish the H1/H2 `b` budget.

## Presets and shot budget

| Preset | `N` grid | repeats per data set per `N` | calibration shots per circuit | data circuits | jobs | total shots |
|---|---|---:|---:|---:|---:|---:|
| `quick` | `8,16,32,64,128,256` | 25 | 1000 | 300 | 8 | 29,200 |
| `full` | `16,32,64,128,256,512,1024` | 200 | 3000 | 2,800 | 9 | 824,800 |

`total_shots = 2 * repeats * sum(N) + 4 * cal_shots` (two circuits per data
repeat, and two calibration circuits before and after the data jobs). Jobs are
`calibration_pre`, one shuffled data job per `N` (order seeded and recorded),
and `calibration_post`. Within each data job, A/B circuits are interleaved in
seeded random order per repeat. The free-privacy threshold is
`eps_target * mu * n = 50` shots; the grid brackets it on both sides.

## Output JSON and manifest

The output is a single JSON object whose `analysis` block is a pure function of
the manifest plus raw records. Main top-level fields:

- `experiment`, `schema_version`, `preset`, `status`, `is_hardware_result`,
  `started_utc`, `completed_utc`, `resumed_from_checkpoint`,
  `this_process_wall_seconds`, `total_job_wall_seconds`;
- `config`: `model` (`n`, `k_A`, `k_B`, `p_A_ideal`, `p_B_ideal`,
  `sensitivity_Delta`, `mu`, `eps_target`, `free_shot_threshold_eps_mu_n`,
  observable/neighbour rule), `shot_grid`, `repeats`, `cal_shots`, `seed`,
  `derived_seeds`, `bootstrap_replicates`, `bootstrap_seed`,
  `shot_design_rule`, `planned_job_kinds`;
- `seed_protocol`: SHA-256 seed derivation and the device-RNG caveat;
- `threat_model`, `standing_decision`, `device`, `circuits`,
  `composition_accounting`, `resolution`, `notes`;
- `device`: mode, device/backend name, qubit name/index, calibration set ID and
  source, fake-backend or quantum-computer/server fields, auth mode (never the
  token), token-stored flag;
- `circuits.encoding` plus `circuits.templates[]`: ideal and encoded
  probabilities, logical and submitted/transpiled QASM (QASM2, fallback QASM3),
  layout metadata, transpiled operation list, and contract assertions C1–C3
  (zero trainable gates; C2 not applicable; light-cone size 1, no two-qubit
  gates);
- `composition_accounting`: basic-composition rule, free-privacy threshold,
  stored circuit record count, and an illustrative upper bound only if every
  stored synthetic data circuit count were treated as a separate release (A and
  B are neighbouring alternatives, not a simultaneous composition pair);
- `jobs[]`: per-job metadata in planned execution order. For each circuit,
  `circuit_id`, `template_id`, `dataset`, `purpose`, `repeat`, `shots`,
  `rng_seed` (null on device), and **`memory`**: the raw per-shot bit string in
  shot order, length equal to `shots`. Job `execution` records SDK job ID (or
  null), calibration set ID and source, timestamps, wall time. Synthetic runs
  also include `synthetic_truth` at top level; fake/device runs do not;
- `analysis`: counts summary, calibration pre/post/pooled and tests,
  readout-model constants, pooled and per-`N` dataset statistics, interval
  checks, difference B−A with cluster bootstrap CI, privacy comparison table,
  binomial diagnostics, all hypothesis tests with Holm adjustment, multiple
  testing summary, bootstrap metadata, exit criterion. Synthetic runs add
  `synthetic_recovery` differences from synthetic truth;
- `environment`: Python/platform, git commit, command line, package versions.

Re-analyze any saved JSON locally without Qiskit/IQM imports:

```python
import json, sys
sys.path.insert(0, "hardware/iqm")
from exp_h4_shot_privacy import analyze_experiment

record = json.load(open("h4_output.json"))
new_analysis = analyze_experiment(record)
print(new_analysis == record["analysis"], new_analysis["exit_criterion"]["outcome"])
```

### Statistical details

- **Readout calibration:** separate `|0>` and `X|0>` calibration circuits
  before and after the data jobs. Per phase and pooled, report `r0 = P(1|0)`,
  `r1 = P(0|1)`, `r_sym = (r0 + r1)/2`, Wilson 95% intervals, a two-sided Fisher
  exact test of asymmetry `r0 = r1`, and Fisher exact drift tests of pre vs
  post for `r0` and `r1`.
- **Readout-adjusted quantities:** `mu_r = (1 - 2 r_sym) mu + r_sym`,
  `Delta_r = (1 - 2 r_sym) Delta`. Because `0 < r_sym < 0.5` shrinks `Delta_r`
  and moves `mu_r` toward `1/2`, `Delta_r / mu_r <= Delta / mu`, so the
  readout-adjusted theorem bound is tighter than the ideal one when the model
  fits. Readout-corrected empirical probabilities are also reported
  (`(p_hat - r0)/(1 - r0 - r1)` for the asymmetric correction and the
  symmetric analogue).
- **Interval check:** pooled raw observed `p_hat` per data set, its Wilson 95%
  interval, and whether both lie inside `[mu_r, 1 - mu_r]`.
- **Privacy comparison per `N`:** ideal theorem bound `N log(1 + Delta/mu)`,
  readout theorem bound `N log(1 + Delta_r/mu_r)`, the exact worst-case
  endpoint pair binomial loss for `(mu_r, mu_r + Delta_r)` (the log-likelihood
  ratio is linear in the count, so the maximum absolute loss is at `k = 0` or
  `k = N`), and a plug-in empirical endpoint loss computed from pooled
  `p_hat_A`, `p_hat_B` with a seeded cluster-bootstrap 95% interval. The
  plug-in estimate is a sampling diagnostic, not itself a formal privacy loss;
  its interval is wide when `Delta` is small (the `1/mu` endpoint magnifies
  sampling noise in `p_hat_B - p_hat_A`). The deterministic comparison is
  `exact_endpoint_loss_at_floor <= readout_bound`.
- **Independence diagnostics:** for every `(data set, N)` stratum, (i) Pearson
  chi-square goodness-of-fit of the per-circuit count histogram against
  `Binomial(N, p_hat)` with greedy merging of adjacent categories until
  expected count `>= 5` (trailing tail folded into the last bin) and
  `df = bins - 2`; (ii) Pearson chi-square test of independence (`df = 1`) of
  consecutive shot pairs pooled across circuits within that stratum, plus the
  lag-1 correlation. Tests with fewer than 3 bins or boundary `p_hat` are
  marked not applicable and excluded from the multiplicity family.
- **Multiplicity:** Holm–Bonferroni over all applicable tests (calibration
  tests + all binomial GOF and lag-1 tests), alpha 0.05. Raw and adjusted
  p-values, ranks, family size, and rejections are stamped on each test.
- **Bootstrap:** percentile cluster bootstrap resampling circuits with
  replacement within each `(data set, N)` stratum, 2000 replicates by default,
  seeded from `config.bootstrap_seed` (derived from `--seed`). The bootstrap is
  model-based (resamples circuit counts) and does not correct for correlated
  shots; the GOF/lag-1 tests probe that assumption.

### Exit criterion

The `analysis.exit_criterion.outcome` field reports:

- **`b`** if at least one binomial GOF or lag-1 serial-correlation test rejects
  after Holm correction (alpha 0.05): the binomial model is rejected and the
  finding is reported as a limitation;
- **`a`** only if no binomial test rejects, no calibration test rejects, the
  raw `p_hat` Wilson 95% intervals for both data sets lie fully inside
  `[mu_r, 1 - mu_r]`, all binomial diagnostics are applicable, and the
  readout-adjusted hypotheses fit;
- **`inconclusive`** otherwise (e.g., a calibration asymmetry/drift test
  rejects, the interval check fails, a diagnostic is not applicable, or the
  readout model does not fit). This third label is an honest addition to the
  plan's (a)/(b) dichotomy so that a failed entry/calibration check is not
  reported as a clean `a`.

In all cases the standing decision is unchanged: the formal budget rests on the
seeded classical discrete mechanism, and device shot noise is additional,
unclaimed privacy. Exit outcome `a` for a device JSON means the binomial model
was not rejected by these diagnostics on that device/calibration snapshot; it
is not a claim that shot noise replaces a formal mechanism.

### Resolution `b+t+gap`

H4 does not measure the systematic device offset `b` (that requires H1/H2), no
population-risk shot-error parameter `t` is claimed, and `gap` is not
applicable to synthetic/public data without a held-out population-risk
evaluation. The manifest records `resolution` with `measured: false` and
`readable_resolution: null`; do not quote a `b + t + gap` risk number from H4.
For the `b` measurement see H2 below; for a readable `b+t+gap` see H3.

## H2 — Expectation-value fidelity (measuring `b`)

`exp_h2_fidelity.py` evaluates `<Z_0>` of the repository ansatz
(`experiments/vqc.py` conventions, exact values from that simulator) at
seeded random parameter vectors on synthetic / fake / IQM device modes, and
reports `b_hat = max |device - exact|` (raw and readout-corrected), the mean
deviation (bias), and the RMS deviation (scatter), with the plan's abort
threshold `b > 0.1` flagged. Circuit encoding, transpilation (fixed initial
layout, asserted), calibration circuits, resume, and JSON contract mirror H4
via the shared `iqm_harness.py`; raw per-shot memory is stored per circuit.
Default ansatz: `q=4`, `layers=2` (`T=16` gates `RY/RZ` alternating per wire,
ring entanglers; `--entangle chain|none` available).

```bash
# synthetic (stdlib; exact values from experiments/vqc.py)
python3 hardware/iqm/exp_h2_fidelity.py --mode synthetic --preset quick \
  --out /tmp/h2_synthetic.json
# fake dry run, then the device run (token via env IQM_TOKEN / IQM_TOKENS_FILE)
python3 hardware/iqm/exp_h2_fidelity.py --mode fake --fake-backend garnet \
  --physical-qubits QB1,QB2,QB3,QB4 --preset quick --out /tmp/h2_fake.json
python3 hardware/iqm/exp_h2_fidelity.py --mode device \
  --url https://resonance.iqm.tech/ --quantum-computer garnet \
  --physical-qubits QB1,QB2,QB3,QB4 --preset full \
  --out hardware/iqm/results/h2_iqm_full.json
```

Presets: `quick` = 12 vectors × 1024 shots (+1000-shot calibrations,
≈16k shots); `full` = 50 vectors × 4096 shots (+3000-shot calibrations,
≈217k shots). Synthetic mode also accepts `--syn-offset`/`--r-syn` to
simulate a biased device (for testing that `b_hat` detects it).

## H3 — Device evaluation on real public data (Iris / CSV)

`exp_h3_device_eval.py` is the plan's essential migration: a fixed `theta`
trained in simulation is evaluated on the device against the exact simulator
risk on the same public records, with `b+t+gap` resolution reporting.

**Data (real, public).** Default is the UCI Iris data set embedded in
`public_iris.py` (150 records, 4 features — generated programmatically from
the UCI file, SHA-256 recorded in the module and in every manifest).
Binarization: `--positive-class` (default `virginica`) vs rest. Or supply any
public CSV with `--data-csv` (numeric feature columns + `--label-col`;
`--positive-value` mapped to `y=+1`); the file hash, columns, and per-feature
min/max scaling to angles in `[-π, π]` are recorded. Encoding/loss follow
`vqc.py`/`exp_benchmark.py` exactly (`RY` angle encoding per wire, wire `i`
uses feature `i mod d`, loss `(1 - y<Z0>)/2`).

**Theta.** `--theta-file` accepts a JSON list, `{"theta": [...], "epsilon": ...}`,
or a Kaggle benchmark JSON (`per_seed` records, `--theta-seed-index`); length
must equal `T = 2*q*layers` for the chosen `--qubits/--layers`. Extract a
theta from a Kaggle run, e.g.:

```bash
python3 -c "import json; d=json.load(open('e2_kaggle_gpu.json')); \
  t=[s['theta'] for s in d['per_seed'] if s['epsilon']==1.0][0]; \
  json.dump({'theta': t, 'epsilon': 1.0}, open('theta_eps1.json','w'))"
```

`--theta-random-seed` gives a labelled untrained smoke theta (not a DP model).
Pre-trained simulator thetas for the H2-winning configurations are committed
under `thetas/` (generated by `train_theta.py`; each records its simulator Iris
error — DP-SGD at n=150 is noise-dominated, so the q=4 ε=1 theta is weak,
error 0.31, while the non-private q=4 theta reaches 0.19).
**Resolution:** `--h2-results h2.json` (reads `b_hat_raw`) or `--b`. Without
`b` the readable resolution stays `null` by design.

**Threat model.** Route (iii) when the theta file records an epsilon
(privatized in simulation; evaluation on public data spends no budget),
else route (i). Private records are never submitted.

```bash
python3 hardware/iqm/exp_h3_device_eval.py --mode synthetic \
  --theta-file theta_eps1.json --preset quick --h2-results h2_synthetic.json \
  --out /tmp/h3_synthetic.json
python3 hardware/iqm/exp_h3_device_eval.py --mode device \
  --url https://resonance.iqm.tech/ --quantum-computer garnet \
  --physical-qubits QB1,QB2,QB3,QB4 --theta-file theta_eps1.json \
  --preset full --h2-results hardware/iqm/results/h2_iqm_full.json \
  --out hardware/iqm/results/h3_iqm_full.json
```

Presets: `quick` = 24 records × 1024 shots (+calibrations, ≈29k shots);
`full` = all 150 Iris records × 4096 shots (+calibrations, ≈626k shots).
Analysis is a pure function of manifest + raw memory (re-analyze offline with
`analyze(record)` from the module, stdlib only): simulator/device risks
(raw + readout-corrected), paired bootstrap CI for the difference, and
`b+t+gap` with `t = sqrt(log(2/δ)/(2·n·N))`, `gap = sqrt(log(2/δ)/(2n))`.

**H2/H3 honest status.** Synthetic paths were executed in the authoring
environment (including offset-injection, CSV mode, θ validation, crash/resume,
pure re-analysis). The fake paths share the H4 harness patterns (transpile with
asserted layout, Aer `memory=True`, per-job calibration-set check) and were
stub-tested. **Update (2026-12-29):** H2's device mode has been executed on IQM
Garnet (see below); H3's device mode has **not** been executed yet. Only a
completed `device` JSON with `is_hardware_result: true` counts as hardware
evidence for H2/H3 either.

## Device runs executed

All runs below were executed 2026-12-29 on IQM Garnet (calibration set
`e8bdd568-22ac-49fd-90a5-e096d220be55` throughout), quick presets, and are
committed under `results/`. Slope/correlation are post-hoc regressions of
`est_z_raw` on `exact_z` over the stored per-vector records.

| Run | File | Result |
|---|---|---|
| H4 shot privacy, QB1 | `results/h4_iqm_quick.json` | `is_hardware_result: true`; exit outcome **inconclusive** — readout asymmetry rejects (`r0=0.0045`, `r1=0.0245`), binomial GOF/lag-1 and interval checks pass; empirical loss ≤ bound at every N |
| H2 fidelity, q=4 T=16 (layers=2), opt0, QB1–QB4 | `results/h2_iqm_quick.json` | `b_hat_raw=0.612` (abort region); slope 0.241, corr 0.683 |
| H2 fidelity, q=4 T=8 (layers=1), opt0, QB1–QB4 | `results/h2_iqm_L1_quick.json` | `b_hat_raw=0.401` (abort region); slope 0.422, corr 0.940 |
| H2 fidelity, q=4 T=16 (layers=2), opt2, QB1–QB4 | `results/h2_iqm_L2_opt2_quick.json` | `b_hat_raw=0.412` (abort region); slope 0.440, corr 0.909 |
| H2 fidelity, q=4 T=8 (layers=1), opt2, QB1–QB4 | `results/h2_iqm_L1_opt2_quick.json` | `b_hat_raw=0.290` (abort region); slope 0.585, corr 0.961 |
| H2 fidelity, q=4 T=8 (layers=1), opt2, chain, QB1–QB4 | `results/h2_iqm_L1_opt2_chain_quick.json` | `b_hat_raw=0.222` (abort region); slope 0.844, corr 0.970 |
| H2 fidelity, q=4 T=8 (layers=1), opt2, chain, QB19–QB15–QB16–QB20 | `results/h2_iqm_L1_opt2_chain_bestq_quick.json` | `b_hat_raw=0.232` (abort region); slope 0.867, corr 0.981, RMS 0.130 |
| H2 fidelity, q=2 T=4 (layers=1), opt2, chain, QB19–QB15 | `results/h2_iqm_q2_chain_quick.json` | `b_hat_raw=0.147` (abort region); slope 0.963, corr 0.992, RMS 0.085 |

Reading: the device signal is damped (slope < 1), not biased or permuted.
Halving depth (slope 0.241 → 0.422), transpiler optimization (→ 0.440), and
their combination (→ 0.585) each recover signal; switching the ring
entangler to a chain — which avoids the QB4→QB1 wrap edge and its SWAP
routing — reaches slope 0.844 at correlation 0.970. Rerunning the winning
configuration on the best-calibration quartet (summed CZ error 0.0131,
`CALIBRATION_2026-12-29.md`) improves slope only to 0.867 (RMS 0.138 → 0.130;
`b_hat` is a max-statistic and stays ~0.23), so CZ-link choice is not the
remaining bottleneck. A q=2 isolation run (single best link, CZ error
0.0039) reaches slope 0.963, corr 0.992, RMS 0.085 — below 0.1 in RMS though
`b_hat_raw=0.147` still exceeds the abort line as a max-statistic. Damping
therefore grows with circuit size/depth. No q=4 run meets the plan's
`b <= 0.1` abort threshold; the measured `b ≈ 0.22–0.23` at the best q=4
configuration is the honest H2 datum for H3 resolution accounting.

## Honest limitations

- **Device runs executed; H3 device run pending.** The H4 and H2 device quick
  runs above are real IQM Garnet executions (`is_hardware_result: true`,
  calibration recorded); H3's device mode and the full presets have not been
  executed. Earlier fake/device paths were statically checked against the
  inspected `iqm-client` source and stub-tested before those runs.
- **Standalone H4 scope.** One qubit, fixed state preparation, two neighbouring
  synthetic pooled data sets, one observable `f = 2x - 1`. It is not a
  variational-circuit training run and does not satisfy the plan's H1/H2 entry
  conditions by itself.
- **Readout symmetry.** The Lean readout theorem uses a symmetric flip rate
  `r`; the script averages `r0` and `r1` and explicitly tests asymmetry and
  pre/post drift. Those tests are part of the Holm family and can force
  `inconclusive`.
- **Finite repeats and power.** Quick has 25 circuits per data set per `N` and
  calibration 1000 shots per circuit; full has 200 repeats and 3000 calibration
  shots. The GOF/lag-1 diagnostics have limited power, especially at small `N`;
  failure to reject is not proof of independence.
- **Independent-shot model only.** The tests probe count histogram shape and
  lag-1 correlation within circuits; higher-order or cross-circuit correlations
  and device drift are not fully characterized here.
- **Synthetic truth.** Only synthetic mode records `synthetic_truth`; fake and
  device manifests omit it so the analysis cannot mistake design values for
  measured truth.
- **No claim transfer without review.** If you commit a device JSON, review it
  first and state the device, qubit, calibration set ID, shot design, seed
  protocol, and Holm-adjusted outcomes exactly as recorded. Do not describe the
  H4 output with unproved publication words; follow `AGENTS.md`.
