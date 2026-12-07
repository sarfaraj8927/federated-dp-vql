# Shadows audit — can one release replace artificial noise?

**Verdict: no.** The shadows route is occupied by prior work, it does not recover the additive
`T/(εn)` rate, and the construction reintroduces artificial noise through the `μ`-boundedness
requirement. Item 1A should be closed as a negative result, and the PRX Quantum effort should move
to item 2 (the dense `(ε,δ)` bound). Numbers below are reproducible with
`experiments/exp_shadow_rate.py`.

## What was proposed

Item 1A's positive version: a learner that adds no artificial noise, whose privacy is only
measurement shot noise, with the privacy term a function of the shot budget. The composition wall
in `SHOT_NOISE_ONLY.md` (per-release shots fall below 1 at realistic sizes) suggested an escape:
**one release, many shots.** A classical shadow is a single high-dimensional release, so
composition never enters and the per-release shot count stays at 1.

## Prior art already occupies the mechanism

| Work | What it does | Overlap |
|---|---|---|
| Angrisani, Doosti, Kashefi, arXiv:2307.04733 (2023); *A general framework for differentially private quantum measurements* | DP quantum algorithms; measurement mechanisms including **classical shadows and eigenbasis measurements**; multiple-copy setting; quantum hockey-stick divergence | Direct overlap with the mechanism |
| Angrisani et al., *Quantum differential privacy in the local model*, IEEE TIT 2025 | Local DP for quantum data, shadow tomography | Overlap on the local model |
| Ju et al., arXiv:2312.11126 (2023) | Harnesses **shot noise and incoherent noise** as the privacy source in QML; Gaussian gradient noise bounds | Direct overlap on "inherent noise as privacy" |
| Watkins et al., arXiv:2103.06232 / Quantum 2023 | DP optimisation for hybrid quantum-classical models | The additive mechanism, classical noise |
| Brakerski, Magrafta, Solomon, ePrint 2025/1286 | State-based classical shadows | Adjacent; cryptographic framing |

The *idea* "measurement/shot noise is a privacy resource" is therefore not novel in 2026. What is
novel in this project is the exact constant (`N log(1+Δ/μ)`, attained), the matching lower bounds,
and the end-to-end excess-risk statement. A shadows paper would have to beat arXiv:2307.04733 on
its own terms, not just combine it with a risk bound.

## The rate does not recover the additive term

One-release shadow accounting: `M` snapshots, one shot each, per-shot loss `L = log(1 + 1/(μn))`,
so basic composition gives `ε = M L` and a budget `ε` buys `M ≈ ε μ n` snapshots. Shadow
estimation error for a bounded observable is `O(1/√M)`, so the excess-risk term is
`√(T/(ε μ n))`, not `T/(εn)`.

| `n` | `ε` | additive `T/(8εn)` | shadow `√(T/(εμn))` | shadow / additive |
|---|---|---|---|---|
| 100 | 0.1 | 0.5 | 4 | 8 |
| 100 | 1 | 0.05 | 1.27 | 25 |
| 1,000 | 1 | 0.005 | 0.40 | 80 |
| 10,000 | 1 | 5×10⁻⁴ | 0.127 | 253 |
| 10⁶ | 1 | 5×10⁻⁶ | 0.0127 | 2,530 |

(`T = 40`, `μ = 0.25`.) The ratio grows like `√(εn)/T`. The crossover is
`n < T/(εμ)` — `160` records at `ε = 1`, `16` at `ε = 10`. Below it, the additive bound exceeds 1
and is vacuous anyway. **There is no regime where shadows beat the additive rate and the additive
rate is meaningful.**

## Two obstructions, not one

1. **`μ`-boundedness.** The shot-privacy theorem requires the outcome probability to lie in
   `[μ, 1−μ]`. For a generic encoded state, some Pauli-basis outcomes have probability near 0, so
   the per-snapshot loss diverges. Restoring the hypothesis means mixing with the maximally mixed
   state — a depolarizing channel, i.e. **artificial noise**, which is exactly what the route was
   supposed to avoid.
2. **Parameterised observables.** A shadow estimates `Tr(Oρ)` for a *fixed* `O`. A variational
   model's output is `Tr(U(θ)†ZU(θ) ρ)`, which changes with `θ`. Each new `θ` requires either a
   Pauli decomposition (up to `4^q` terms) or classical evolution of every snapshot state
   (`2^q` amplitudes per snapshot per `θ`). For 20 qubits and thousands of snapshots this is a
   GPU-scale classical simulation per parameter update — not a cheap privacy resource.

## What survives

- The exact per-release law and its tightness (`tab:shots`), and the composition wall: those are
  proved and measured, and they stand.
- The honest headline becomes a **trichotomy of limits**, not a positive resource theorem:
  measurement noise is exactly private per release, it does not compose, and the one-release escape
  is either occupied (shadows), suboptimal (√ rate), or requires artificial smoothing.
- That is a defensible PRX Quantum *negative* result only if paired with a strong positive one.

## Recommendation

1. **Close item 1A** as: "measurement noise is an exact per-release privacy mechanism whose value
   does not survive composition, and the one-release shadow escape is suboptimal." Write it as a
   short section, with the exact constant and the two obstructions above.
2. **Move the theory effort to item 2**, the dense `(ε,δ)` fingerprinting lower bound with a
   Gaussian upper bound. That is the only remaining candidate for a genuinely new *positive*
   quantum-specific theorem, and it is what makes the sparse/dense dichotomy real.
3. **Keep the empirical spine** (20-qubit benchmark) as planned; it does not depend on this choice.

The alternative — trying to force a positive shadows result — would put the paper in direct
competition with arXiv:2307.04733 while carrying a strictly weaker rate. Not worth it.
