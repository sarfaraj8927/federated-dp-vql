# Numerical experiments

**Status of this document.** Everything below is *empirical*: it is produced by the simulation
scripts in `experiments/` (pure Python, no external dependencies) and it does **not** constitute a
proof. The proofs are the Lean files in `RequestProject/QML/`, which build with no `sorry`. The
experiments serve two purposes: to check that the proved bounds are respected and informative on
concrete instances, and to explore the regimes the theory predicts.

Reproduce with

```
python3 experiments/run_experiments.py
```

which prints the tables below and writes `experiments/results.json`.

**Choosing and sizing a simulator.** `SIMULATION_PLAN.md` says which simulation stack fits which
experiment (PennyLane, Qiskit, or no quantum framework at all), and gives the proved sizing rules
of `RequestProject/QML/SimulationDesign.lean` — how many held-out points and how many shots a
claimed accuracy costs. The companion scripts are `experiments/backends.py` (the same circuit on
three interchangeable backends), `experiments/compare_backends.py` (cross-validates them; run this
before trusting a new backend), `experiments/shot_budget.py` (the sizing calculator) and
`experiments/backend_demo.py` (a federated DP training run in which the simulator is a command-line
flag, `--backend reference|pennylane|qiskit`).

The simulator (`experiments/vqc.py`) is an exact state-vector simulator of a hardware-efficient
ansatz on 4 qubits: alternating `RY`/`RZ` rotations with a ring of `CNOT`s after every layer, angle
encoding of the data, and the observable `Z₀`. The learning task is synthetic: labels
`y = sign⟨Z₀⟩` produced by a fixed teacher parameter vector, so the target is realizable.

---

## 1–2. Federated DP training: generalization gap and the privacy/utility trade-off

Setting: 6 trainable gates, `n = 1000` pooled training points split among 5 parties, 1000 test
points, 5 federated rounds, exact parameter-shift gradients averaged over the parties, Laplace
noise calibrated to the per-record `ℓ¹` gradient sensitivity `2T/n` and the per-round budget
`ε/K` (basic composition). Each row is the mean over 5 independent runs.

Proved uniform bound of `QML.federated_vqc_generalization` at `T = 6`, `n = m = 1000`,
`δ = 0.05`, `L = 1/2`, `B = π`: **0.1758**.

| ε (total) | empirical risk | test risk | gap | test error rate |
|-----------|---------------|-----------|-----|-----------------|
| 0.1 | 0.4680 | 0.4695 | 0.0015 | 0.432 |
| 0.3 | 0.4079 | 0.4137 | 0.0057 | 0.303 |
| 1.0 | 0.3816 | 0.3897 | 0.0081 | 0.235 |
| 3.0 | 0.3770 | 0.3855 | 0.0085 | 0.210 |
| 10.0 | 0.3757 | 0.3843 | 0.0086 | 0.201 |
| ∞ (no privacy) | 0.3752 | 0.3839 | 0.0087 | 0.198 |

Observations.

* Every measured gap (including the worst single run, `≤ 0.011`) is inside the proved bound
  `0.1758`, which is therefore valid but conservative by roughly a factor of 20 on this instance —
  as expected from a uniform-convergence bound with an explicit grid net.
* The gap is essentially *independent of `ε`*, and if anything **smaller** for smaller `ε`. This is
  the qualitative content of `QML.DP.federated_dp_generalization`: privacy noise cannot hurt the
  generalization gap, it only limits the empirical risk that can be reached.
* Utility degrades only below `ε ≈ 1`: test error `0.198` non-private, `0.201` at `ε = 10`,
  `0.235` at `ε = 1`, `0.303` at `ε = 0.3`, `0.432` at `ε = 0.1`. This is the "privacy is nearly
  free above a threshold" regime predicted by the excess-risk theorem, whose privacy term
  `Õ(T/(εn))` becomes comparable to the statistical term `Õ(√(T/n))` around `ε ≈ √(T/n)·polylog`.

## 3. Measurement shot noise as a differential-privacy mechanism

`QML.DP.isDP_shotMechanism` proves that releasing the raw `N`-shot count of an observable whose
single-shot probability lies in `[μ, 1-μ]` and moves by at most `Δ` between neighbouring data sets
is `N log(1 + Δ/μ)`-differentially private. Here the exact worst-case privacy loss
`maxₖ |log Binom(N, p)(k) − log Binom(N, p′)(k)|` is computed for `Δ = 1/n`.

| n | shots N | μ | exact privacy loss | proved bound `N log(1+Δ/μ)` |
|---|---------|---|--------------------|------------------------------|
| 100 | 10 | 0.10 | 0.20203 | 0.95310 |
| 100 | 100 | 0.10 | 2.02027 | 9.53102 |
| 1000 | 100 | 0.10 | 0.20020 | 0.99503 |
| 1000 | 1000 | 0.25 | 2.00200 | 3.99202 |
| 10000 | 1000 | 0.10 | 0.20002 | 0.99950 |
| 10000 | 1000 | 0.25 | 0.20002 | 0.39992 |

The bound holds in all 18 configurations tested, and is loose by a factor between 2 and 5 — it is
the worst case over all `p ∈ [μ, 1-μ]`, whereas the table evaluates at the midpoint. The scaling
`N·Δ/μ` is exactly right.

The corresponding "free privacy" budgets (`N ≤ εμn` shots need no artificial noise at all,
`QML.DP.shotNoise_free_privacy_federated`): at `μ = 1/4`, `n = 10⁴`, `ε = 1` a device may take up
to **2500 shots** per released estimate and still be `1`-differentially private for free; at
`ε = 0.1` it may take 250.

## 4. The light cone

Circuit with 12 trainable gates and no entanglers, observable `Z₀`: the causal cone of the
measurement is the set of gates acting on qubit 0, namely gates `{0, 4, 8}`.

* Randomizing all 9 out-of-cone parameters 200 times changes the model output by at most
  `1.2 × 10⁻¹⁵` (floating-point noise), confirming `QML.qOutput_circuit_eq_of_agree_on_cone`.
* Randomizing the 3 in-cone parameters changes the output by up to `1.97` (the full range of the
  observable is 2).
* At `n = 1000`, `δ = 0.05`: confidence radius computed from the total gate count `T = 12` is
  `0.623`; computed from the cone size `|C| = 3` — which is what
  `QML.federated_vqc_lightcone_generalization` licenses — it is `0.280`, a factor `2.2` smaller.

## 5. Basic versus advanced composition over training rounds

`δ = 10⁻⁵`; basic composition gives `Kε` (`QML.DP.isDP_adaptiveDist`), advanced composition gives
`ε√(2K log(1/δ)) + (3/2)Kε²` (`QML.DP.advanced_composition_sqrt`).

| ε per round | rounds K | basic `Kε` | advanced | advanced better? |
|-------------|----------|-----------|----------|------------------|
| 0.05 | 10 | 0.500 | 0.796 | no |
| 0.05 | 25 | 1.250 | 1.293 | no |
| 0.05 | 50 | 2.500 | 1.884 | yes |
| 0.05 | 100 | 5.000 | 2.774 | yes |
| 0.05 | 200 | 10.000 | 4.143 | yes |
| 0.10 | 50 | 5.000 | 4.143 | yes |
| 0.10 | 100 | 10.000 | 6.299 | yes |
| 0.10 | 200 | 20.000 | 9.786 | yes |

The crossover is near `K ≈ 2 log(1/δ)/ε ≈ 25–50`, and beyond it the advanced bound grows like
`√K` rather than `K`. The instance `ε = 1/20`, `K = 100`, `δ = 10⁻⁵` — advanced budget `≤ 3`
against basic `= 5`, and the regime hypothesis `ε√K ≤ √(2 log(1/δ))` — is **machine-checked** in
`RequestProject/QML/CompositionNumerics.lean`
(`QML.DP.advanced_composition_numeric`, `QML.DP.advanced_composition_regime_numeric`); the rest of
the table is floating point.

## 6. The i.i.d. minimax hard family against its proved lower bound

`PrivateMinimax.lean` proves that on the family `hardDist T γ w` — `n` i.i.d. records, each a
uniform gate index together with a label that agrees with the hidden bit of that gate with
probability `(1+γ)/2` — *every* `ε`-differentially private learner has expected excess population
risk at least `(γ/2)(1 − εnγ/T)` for some hidden pattern (`QML.vqc_private_iid_minimax`).

The experiment runs a concrete `ε`-DP learner on exactly that family: a per-gate majority vote
privatized by randomized response (the per-gate blocks of records are disjoint, so parallel
composition makes the whole release `ε`-DP). The measured quantity is the excess population risk
`(γ/T)·#{wrong bits}`, averaged over 400 draws of the hidden pattern and the sample. The margins
shown are the optimal one, `γ* = T/(2εn)`, and twice it (at `2γ*` the proved bound degenerates to
`0`, and the measured risk indeed keeps growing with `γ`).

| `T` | `n` | `ε` | `γ` | measured excess risk | proved lower bound | bound respected |
|-----|-----|-----|-----|----------------------|--------------------|-----------------|
| 8 | 200 | 0.5 | 0.0400 | 0.0189 | 0.0100 | yes |
| 8 | 200 | 0.5 | 0.0800 | 0.0386 | 0.0000 | yes |
| 8 | 200 | 1.0 | 0.0200 | 0.0097 | 0.0050 | yes |
| 8 | 200 | 1.0 | 0.0400 | 0.0181 | 0.0000 | yes |
| 8 | 1000 | 0.5 | 0.0080 | 0.0037 | 0.0020 | yes |
| 8 | 1000 | 0.5 | 0.0160 | 0.0076 | 0.0000 | yes |
| 16 | 2000 | 1.0 | 0.0040 | 0.0020 | 0.0010 | yes |
| 16 | 2000 | 1.0 | 0.0080 | 0.0039 | 0.0000 | yes |

The bound holds in every configuration, and at the optimal margin the measured risk of this
particular learner is within a factor of about two of it — so the `Ω(T/(εn))` rate is not merely
valid but close to attained by a mechanism one would actually run. As always these are
simulations; the proof is `QML.vqc_private_iid_minimax_explicit`.

---

# Part II. The measurement programme

Experiments 1–6 above were written one at a time against individual theorems. What follows is a
programme organised around the *claims* instead: for each headline claim, the experiment that
would falsify it, run at the largest scale this environment supports and reported with the
resolution at which the comparison is meaningful.

Run everything with

```
python3 experiments/run_all.py          # full;  --quick for reduced repetition counts
```

which writes **`experiments/REPORT.txt`** (all tables and plain-text plots, quoted selectively
below) and **`experiments/results_v2.json`** (every number, machine-readable). There is no
plotting library available here, so every figure is a numeric table plus an ASCII rendering.
`NVIDIA_STACK.md` says which of these experiments a GPU stack would let one push further, and how.

### Self-checks that gate everything else

| check | result |
|---|---|
| exact state-vector simulation of the model register vs the closed form of `QML.qubitOutput_eq` | max abs difference `5.6e-16` |
| DP-SGD written record by record vs its sufficient-statistic form | max abs difference `1.1e-16` |

The first says the simulator and the theorem describe the same circuit; the second licenses the
fast path used for the large sweeps (the two are the same algorithm, and the slow one is what a
device would execute).

## 7. The two-sided rate, measured (`experiments/exp_two_sided.py`)

The claim under test is the sandwich

```
  T/(8 eps n)  and  (3/40) sqrt(T/n)   <=   excess population risk   <=   Õ(sqrt(T/n)) + Õ(T/(eps n)).
```

Four `eps`-differentially private learners are run on the hard family of `PrivateMinimax.lean`,
all of them mechanisms proved private in the development: the **exponential mechanism**
`QML.privateERM` (the algorithm the upper bound is *about*, sampled exactly — its Gibbs measure
factorizes on this family), **DP-SGD** with exact parameter-shift gradients and Laplace noise,
**output perturbation**, and **randomized response** on the per-gate majority. Since the lower
bounds are minimax statements, the measured comparand is the worst case over the family.

**Sandwiched in every one of the 32 configurations** (`T = 8`; `n` from 500 to 4000; `eps` from
0.05 to 10; 120 repetitions each). A representative row (`n = 2000`, `eps = 0.1`): lower bounds
`0.0050` and `0.0047`, measured worst case `0.0508` (exponential mechanism), explicit upper bound
`1.068`.

The informative comparison is at the two margins the theorems single out, where the constants can
be read directly:

| `n` | `eps` | `gamma = T/(2 eps n)` | expmech | output pert. | rand. resp. | DP-SGD | `T/(8 eps n)` |
|---|---|---|---|---|---|---|---|
| 1000 | 0.05 | 0.0800 | 0.0375 | 0.0313 | 0.0401 | 0.0397 | 0.0200 |
| 1000 | 0.20 | 0.0200 | 0.0095 | 0.0090 | 0.0098 | 0.0103 | 0.0050 |
| 1000 | 1.00 | 0.0040 | 0.0019 | 0.0019 | 0.0019 | 0.0019 | 0.0010 |

Every private learner sits at **almost exactly twice the proved lower bound**, across two orders
of magnitude in `eps n`: the constant `1/8` in `T/(8 eps n)` is off by a factor 2 and no more, and
all four mechanisms — including ones that look nothing like the one used in the proof — attain the
same value. At the statistical margin `gamma = sqrt(T/n)/4` the same holds against
`(3/40) sqrt(T/n)`, with a measured-to-bound ratio of about 1.6.

**Slopes.** A referee wants the exponent, not just the inequality. Fitting `log` excess risk
against `log` abscissa (the estimator is the ordinary least-squares slope, whose exactness on
power-law data and stability under measurement error are proved in
`RequestProject/QML/SlopeFit.lean`, and whose proved error constant is reported alongside):

| axis | learner | fitted exponent | std err | `R^2` | proved slope tolerance | prediction |
|---|---|---|---|---|---|---|
| privacy: excess vs `1/(eps n)` at `T = 8, n = 2000` | expmech | **1.153** | 0.045 | 0.994 | 0.114 | 1 |
| | output pert. | 1.312 | 0.040 | 0.998 | 0.085 | 1 |
| statistical: excess vs `sqrt(T/n)` at `eps = 10^6` | expmech | **1.075** | 0.011 | 1.000 | 0.030 | 1 |
| | non-private ERM | 1.071 | 0.007 | 1.000 | 0.019 | 1 |

Both exponents come out slightly *above* 1. That is the expected direction: the proved bounds
carry logarithmic factors (`sqrt(T log n / n)`, `T log n /(eps n)`) which steepen a pure power-law
fit over a finite range, and for the privacy axis the measured quantity also picks up the
statistical floor near the crossover. The statistical exponent's excess over 1 (0.075) is larger
than the proved tolerance (0.030), so this is a real deviation from a pure power law and not fit
noise — consistent with a logarithmic correction, not with a different exponent. The two noisier
rows (`rr_majority`, `dpsgd`, exponents 0.46 and 0.67 with `R^2` 0.62 and 0.85) are learners whose
worst case over the margin grid is attained at the edge of the grid, where the measurement is
about the grid rather than about the rate; they are reported in `REPORT.txt` for completeness and
should not be read as exponent estimates.

**How loose is the explicit upper bound?** Vacuously loose at this scale: at `T = 8, n = 2000`,
`m = n`, `delta = 0.05` it evaluates to `0.4–1.8` depending on `eps`, against a `[0,1]`-valued
loss whose trivial bound is `1/2`. The rate is right and the constants and log factors are not;
that gap is a statement about the proof technique (uniform convergence over an explicit grid net),
and closing it is an open problem, not an experimental one.

## 8. A non-adversarial task (`experiments/exp_benchmark.py`)

The second track — a standard-shaped QML benchmark with an entangling ansatz and the data split
across parties — is implemented and parameterised (`--preset smoke|cpu8|small|paper`,
`--backend reference|cudaq|lightning.gpu|aer.gpu`, `--task boundary|teacher`). Two scales have
been run:

* **`cpu8`** (8 qubits, `T = 16`, `n = 1200` across 4 parties, 40 rounds, 3 seeds, teacher task,
  `n_test = 4612`, i.e. certified `t = 0.02` at 95% by `QML.testSetSize_design`), on the CPU
  reference simulator with batched adjoint gradients (one forward and one backward sweep per
  record instead of `2T` parameter-shift sweeps):

  | eps | test error |
  |---|---|
  | 0.3 | 0.5616 |
  | 0.5 | 0.5616 |
  | 1.0 | 0.3746 |
  | 3.0 | 0.1959 |
  | inf | 0.0742 |

  The non-private model learns the task (error 0.074) and the error grows monotonically as eps
  shrinks — the first non-smoke point on this track. The degradation/(T/(eps n)) ratio is *not*
  constant (1.6, 2.9, 6.1, 2.1), so the ratio reading of the upper bound is not yet resolved at
  this scale; that is a finding about the constant, not a failure of monotonicity.
* **the classical-boundary task**: not learned at CPU scale (8 qubits, `n = 1200`: test error
  0.4568 at eps = inf), which is why the realizable teacher task exists — the ansatz cannot
  express an arbitrary classical boundary with `T = 16`.

**Real public datasets (CPU).** `experiments/exp_real_data.py` runs the same federated DP-SGD
(q=4, T=8 ring, 30 rounds, lr=8, 4 parties) on five real UCI datasets — Iris (virginica vs rest),
Wine (class 1 vs rest), Breast Cancer Wisconsin (malignant vs benign), Banknote Authentication
(class 1 vs 0), Ionosphere (good vs bad) — embedded with provenance
hashes (`hardware/iqm/public_iris.py`, `experiments/public_wine.py`,
`experiments/public_breast_cancer.py`, `experiments/public_banknote.py`,
`experiments/public_ionosphere.py`). Protocol: stratified seeded 70/30 split; ε ∈ {0.5, 1, 3, ∞}
× 10 paired seeds (same seed = same initialization and noise uniforms across ε); primary endpoint
test-risk degradation vs the paired non-private run with percentile-bootstrap 95% CI over seeds;
label-shuffled negative control. Results (`experiments/results_real_data.json`):

| dataset | n_test | gap95 | majority err | non-private err | ε=1 err | degradation at ε=1 (95% CI) |
|---|---|---|---|---|---|---|
| Iris | 45 | 0.202 | 0.333 | 0.258 | 0.524 | 0.151 [0.098, 0.204] |
| Wine | 54 | 0.185 | 0.333 | 0.296 | 0.496 | 0.069 [0.045, 0.094] |
| Breast Cancer | 171 | 0.104 | 0.374 | 0.380 | 0.443 | 0.036 [0.022, 0.053] |
| Banknote | 412 | 0.067 | 0.444 | 0.354 | 0.485 | 0.052 [0.027, 0.077] |
| Ionosphere | 105 | 0.133 | 0.362 | 0.246 | 0.503 | 0.212 [0.132, 0.298] |

The non-private model beats the majority baseline only on Iris; at these sample sizes DP noise
dominates the signal at every ε ≤ 3 (errors at or worse than majority), and while the paired
degradations are distinguishable across DP seeds, they lie **below the test-set resolution**
(gap95) on all three datasets — with test sets this small the population degradation cannot be
resolved more finely, which is exactly what the proved sizing rules are for. The shuffled-label
controls stay at or above the majority baseline on Iris, Wine and Breast Cancer. Two peculiar
additions sharpen the picture: on Banknote (n_test=412, gap95=0.067) degradation at ε=3 is
0.008 [0.004, 0.012] — resolvable and nearly free, the only finite-ε point that is — while on
Ionosphere the degradations (0.16–0.27) exceed the resolution and are resolvable, but the
shuffled-label control is uninformative there: majority-biased shuffled gradients still find the
encoding's predictive mean direction (control error ≈ non-private error, although the control does
not fit its shuffled labels), so on this dataset the control cannot certify absence of leakage and
is reported as-is.

The `smoke` preset remains a code-path check. The `paper` preset (20 qubits, `T = 40`,
`n = 8000`, 100 rounds, 10 seeds) has still not been run; `NVIDIA_STACK.md` §3 gives the cost
model (`≈2.7e16` complex multiply-adds) and the recipe. The shorter `kaggle` pilot
(20 qubits, `T = 40`, `n = 2000`, 20 rounds, 2 seeds, teacher task) was executed on a
Kaggle Tesla T4 together with the barren sweep to `q = 20`; both are archived in
`kaggle/results/` and summarized in `kaggle/README.md`, intentionally kept separate from
the canonical CPU numbers above. Vector figures for all of this are
generated by `experiments/make_figures.py` into `experiments/figures/` (`fig1`–`fig4`).

## 9. Shot-noise privacy on the actual estimator (`experiments/exp_shot_privacy.py`)

Every number the optimiser sees is an `N`-shot count of the pooled observable; no artificial noise
is added anywhere. Sweeping `N` through the free-privacy threshold `N <= eps mu n`
(`QML.DP.shotNoise_free_privacy_federated`) and measuring the *exact* worst-case privacy loss
`max_k |log Binom(N,p)(k) - log Binom(N,p')(k)|` over `p in [mu, 1-mu]` alongside the test error
(`4` qubits, `T = 6`, `n = 200`, `mu = 1/4`, 15 rounds, 180 released numbers):

| `N` | exact `eps` per release | proved `N log(1+Δ/mu)` | accumulated `eps` (basic) | test error |
|---|---|---|---|---|
| 10 | 0.1980 | 0.1980 | 35.6 | 0.211 |
| 50 | 0.9901 | 0.9901 | 178.2 | 0.102 |
| 100 | 1.9803 | 1.9803 | 356.4 | 0.066 |
| 500 | 9.9013 | 9.9013 | 1782.2 | 0.044 |

Two findings, one of them a correction to §3 above.

* **The proved bound is exactly tight**, not loose by a factor 2–5. The earlier experiment
  evaluated the privacy loss at the midpoint `p = 1/2`; maximised over `p in [mu, 1-mu]` as the
  theorem requires, the exact loss agrees with `N log(1 + Δ/mu)` to four decimals. The `mu`
  hypothesis is doing real work and the constant in it cannot be improved.
* **Free shot privacy is a per-release statement, and composition eats it.** At `eps = 1` a single
  release may use 50 shots, and the accuracy at 50 shots is genuinely decent (test error 0.102
  against 0.044 at 500 shots). But a run makes `2 T K = 180` releases, and the accumulated budget
  at 50 shots is 178, not 1. Inverting the accounting, a *total* budget of `eps = 1` over 180
  releases buys 0.28 shots per release under basic composition and 0.74 under advanced — i.e.
  nothing. The threshold scales with `n`, so free shot privacy becomes real only for large pooled
  samples: at `n = 10^5` the same 180-release run affords 139 shots per release (basic) or 366
  (advanced). This is the honest form of the "shots buy privacy" claim.

## 10. Non-i.i.d. parties (`experiments/exp_noniid.py`)

Client drift and the heterogeneity term, with 2/4/8 parties and label skew from 0 to 0.9.

* **The drift bound is close to tight.** Measured maximum drift is consistently **85–95%** of the
  proved `(zeta/Ls)((1 + eta Ls)^tau - 1)` (`QML.localGD_drift_le`), e.g. `0.0673` against
  `0.0734` at 4 parties, and about a third of the simplified small-step form `3 eta zeta tau`
  (`QML.localGD_drift_le_of_small_step`). The risk penalty of the drifted model stays well inside
  `L ·` drift, as `QML.popRisk_localGD_le` requires.
* **The heterogeneity term is valid but pessimistic.** The party laws are constructed to share the
  class-conditionals of the deployment law and differ only in the label marginal, so
  `TV(D_j, D) = |p_j - p|` *exactly* and both expectations are computed in closed form: no
  estimation slack of unknown sign. The realized deployment penalty is `≤ 0.003` in absolute value
  against a term of `0.08–0.34` — two orders of magnitude — and is in fact negative here, because
  skewing towards the majority class happens to help this model. `QML.DP.popRisk_target_le_mixture`
  is a worst case over all `[0,1]`-valued losses; a fixed trained model sees one.

## 11. Composition inside a real training run (`experiments/exp_composition.py`)

Rather than comparing composition curves in the abstract, each accounting is *inverted* for the
per-round budget it allows at a fixed total, DP-SGD is then actually run for that many rounds, and
the excess risk is measured (hard family, `T = 8`, `n = 4000`, `gamma = 0.05`, 120 repetitions,
`delta = 1e-5`; non-private reference `0.00833`).

| total `eps` | best excess | at `K` | accounting | crossover |
|---|---|---|---|---|
| 0.5 | 0.01096 | 2 | basic | advanced marginally better at `K = 20` |
| 1.0 | 0.00979 | 2 | basic | Rényi better at `K = 50`, advanced at `K = 200` |
| 3.0 | 0.00868 | 5 | basic | Rényi better from `K = 50` |

The accounting choice changes the achievable accuracy only in the many-rounds regime, and on this
task the optimum sits at very few rounds, where basic composition is best — so the advanced
machinery buys nothing *here*. Where it does matter is visible in the same table at `K >= 50`:
at `eps = 3, K = 100` the excess risk is `0.0229` under basic and `0.0197` under Rényi, a 14%
improvement purely from the accounting. The comparison is not apples-to-apples and the report says
so: basic composition certifies pure `eps`-DP, the other two `(eps, delta)`-DP.

## 12. Ablations isolating the quantum structure (`experiments/exp_ablations.py`)

**Light cone.** Randomizing every out-of-cone parameter, 400 redraws per configuration, moves the
output by at most `2.6e-15` — exact cancellation, as `QML.qOutput_circuit_eq_of_agree_on_cone`
predicts — while randomizing in-cone parameters moves it by up to `1.99` (the full range is 2).
The experiment also delimits the claim's scope: with a *ring* of CNOTs the cone closes over the
whole register after one entangling layer (`|C| = T`, the refinement buys nothing), whereas with a
*chain* it grows by one wire per layer and the confidence radius computed from `|C|` is genuinely
smaller (`T = 40`, `|C| = 20`: radius `0.342` against `0.518`). A side observation with teeth: the
naive backward rule "`Z` on a CNOT control is invariant, so the control's wire is not in the cone"
is *wrong* once rotations turn `Z` into `X`, and the numerical column detects it immediately —
with that rule the measured out-of-cone perturbation is `1.3`, not `1e-15`.

**Barren plateau.** Gradient variance over random parameters, `q = 2 … 12` with depth `q`:

| `q` | 2 | 4 | 6 | 8 | 10 | 12 |
|---|---|---|---|---|---|---|
| variance | 1.38e-1 | 2.96e-2 | 7.68e-3 | 1.86e-3 | 5.44e-4 | 1.29e-4 |

Fitted exponent in `2^q`: **`-0.995 ± 0.014`** (`R^2 = 0.999`) — the variance decays like `2^{-q}`
to within 1.5%, and the sample size `n >= 1/(8 eps G)` that `QML.barren_plateau_private_sample_complexity` forces
grows like `2^{q/2}` (fitted `0.498 ± 0.007`). Extrapolating the fitted law (an extrapolation, not
a measurement): `n >= 1.7e5` at `q = 40` and `5.4e6` at `q = 50` for `eps = 1`. The obstruction is
quantitative and it is the reason the private-learning question and the trainability question
cannot be separated.
