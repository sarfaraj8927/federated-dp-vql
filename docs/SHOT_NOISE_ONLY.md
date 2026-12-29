# Item 1A — Is measurement noise a scalable privacy resource?

**Status: formalized in `RequestProject/QML/ShotBudget.lean` (CI run #88): adaptive shot
composition (`isDP_shotAdaptive`), the S-form lower bound `Tμ/(8S)`
(`shot_lower_bound_explicit`), the free-privacy sufficient condition, and the paper-scale wall
instance (`shot_budget_paper_gt_one`). The scaling law is negative; one construction (a noise-free
end-to-end learner) remains open.** This note states the result precisely, derives the consequences, and records what would
have to be added to make it a paper section. Numerics are in
`experiments/exp_shot_frontier.py` → `experiments/shot_frontier.json`.

## The question

The manuscript proves that a single release of an `N`-shot count is `ε`-DP for free when
`N ≤ ε μ n` (`QML.DP.shotNoise_free_privacy_federated`). The natural next claim is that a quantum
learner can therefore be privatized with **no artificial noise at all**: let the device's own
measurement statistics do the work.

That claim has a sharp, testable form. Write `S` for the total number of shots the device takes
across the whole training run. Is privacy a function of `S` alone, and if so, what does it cost?

## Result 1 — the budget depends on the total shot count, and on nothing else

Let `L_n = log(1 + 1/(μ n))`, the per-shot privacy loss at sensitivity `Δ = 1/n`, and let `M` be
the number of released numbers.

> **Proposition 1 (shot budget).** A learner that releases `M` independent `N`-shot counts, each
> with per-release loss `N L_n`, is `M N L_n`-DP under basic composition. With `S = M N`,
> `ε(S) = S L_n`.

*Proof.* `QML.DP.isDP_shotMechanism` gives `N L_n` per release; `QML.DP.isDP_adaptiveDist` (basic
composition) multiplies by `M`. ∎

Two consequences are immediate and both matter:

- **The split is irrelevant.** Whether the device takes `S` shots in one release or `M` releases of
  `S/M` shots, the budget is the same. There is no "shot accounting" advantage to restructuring the
  run.
- **The classical sample count drops out.** `L_n ≈ 1/(μn)`, so `ε(S) ≈ S/(μn)`: privacy is bought
  with shots against the *pool size*, not with any per-sample quantity.

## Result 2 — the shot form of the lower bound

Substitute `ε(S)` into the proved minimax bound
`QML.vqc_private_iid_minimax_explicit` (`T/(8 ε n)`):

> **Proposition 2 (shot-budget lower bound).** Every learner whose privacy comes from `S` shots
> satisfies
> ```
> excess risk  ≥  T / (8 n S L_n)  ≥  T μ / (8 S).
> ```
> The right-hand inequality is `n L_n ≤ 1/μ`.

The second form is the interesting one: **the privacy price is `T μ / (8 S)`, independent of `n`.**
Doubling the shots halves the privacy term. This is the quantum-specific statement the sample-based
rate `T/(εn)` hides.

## Result 3 — the free-privacy region, and the wall

`S ≤ ε μ n` is the region where the shot budget is inside a target `ε`; there privacy is free. The
same substitution gives the matching upper bound
(`QML.federated_private_excess_risk` with `ε = ε(S)`):

```
excess  ≲  √(T log(2m+1)/(2n))  +  5LTB/m  +  2 log((2m+1)^T/β) / (n S L_n)  +  β
```

so the privacy term is `Θ̃(T μ / S)` — the lower bound is tight in `S` up to logarithms. Privacy is
paid in shots, and the exchange rate is linear.

But the free region is small once a training loop is involved. A run of `K` rounds on `T` gates
releases `M = 2TK` numbers (two parameter-shift evaluations per gate per round). At total budget
`ε`, the per-release shot allowance is

```
N = ε μ n / (2 T K).
```

At paper scale — `n = 10^4`, `ε = 1`, `μ = 1/4`, `T = 40`, `K = 100` — this is **0.31 shots per
release**. The device cannot take a single shot per parameter-shift evaluation and stay inside the
budget.

| `n` | `ε` | max total shots `S = ε/L_n` | shots per release (`M = 8000`) | forced excess `T/(8εn)` |
|---|---|---|---|---|
| 1,000 | 0.1 | 25 | 0.003 | 0.050 |
| 1,000 | 1 | 250 | 0.031 | 0.005 |
| 10,000 | 1 | 2,500 | 0.31 | 5×10⁻⁴ |
| 100,000 | 1 | 25,000 | 3.1 | 5×10⁻⁵ |

(From `exp_shot_frontier.py`; `T = 40`, `μ = 0.25`.)

The empirical run in `experiment_3_shot_privacy` says the same thing from the other side: at a total
budget `ε = 1` over the 180 releases of a 15-round, 6-gate run, basic composition allows **0.28**
shots per release and advanced composition **0.74**. Neither is a usable circuit execution. The
measured test error at one shot is 0.455 — chance.

## What this means for the paper

The honest headline is a **negative but sharp** result, and it is better than a vague positive one:

> Measurement noise is an exact privacy mechanism per release, and the entire privacy budget is a
> function of the total shot count alone. But composition makes the free-privacy threshold shrink
> like `1/(number of releases)`: at any realistic circuit size the free budget is below one shot per
> parameter-shift evaluation. Shot-noise privacy is therefore a resource for *reporting statistics*,
> not for *training models*.

This is consistent with the trichotomy framing. It also tells us exactly what a hardware
demonstration should be: a per-release privacy experiment, not a training run. That is precisely the
H4 protocol in `plan/experiment_plan.tex`, and it explains why a 20-qubit training run would not
test the claim.

## What is still open (the actual item 1A)

The upper bound above is attained by the exponential mechanism, which *does* add artificial noise.
A genuine noise-free learner would have to attain `Θ̃(√(T/n) + Tμ/S)` using only shot estimates.
The gap is the noise the optimizer needs in order for its output to be private when its input is a
shot estimate.

Three candidate routes were considered. The second has now been audited and eliminated:

1. **Post-processing only.** If the learner's output is a deterministic function of the released
   shot counts, its privacy is exactly `ε(S)` and the only cost is statistical: the shot error of
   `QML.shots_privacy_accuracy_budget`. Then the rate is `√(T/n) + shot error`, with no `T/(εn)`
   term at all. This is the strongest possible version and is consistent with everything proved so
   far — the missing step is an end-to-end optimization guarantee for a deterministic readout of
   shot estimates.
2. **One release, many shots.** If the architecture permits a single release of a high-dimensional
   statistic (e.g. a classical shadow), composition disappears and `S` can be large. This was
   audited and **rejected**: the achievable rate is `√(T/(εμn))`, worse than the additive `T/(εn)`
   at every sample size where the additive bound is meaningful, and prior work already covers DP
   shadows. See `SHADOWS_AUDIT.md`.
3. **Client-level privacy.** Each client releases once, so `M` is the number of clients rather than
   `2TK`; the threshold becomes `N = ε μ n_j` per client. This is the regime in which "free
   privacy" is actually free, and it is the version the federated framing should emphasize.

With option 2 closed, the highest-value positive direction is **item 2** — the dense `(ε,δ)`
fingerprinting bound — rather than a noise-free learner. Item 1A stands as a sharp negative result:
the exact per-release law, the composition wall, and the two obstructions to a one-release escape.

## Formalization plan

Already available: `ShotNoise.lean` (`isDP_shotMechanism`, `shotNoise_free_privacy_federated`),
`Composition.lean` (`isDP_adaptiveDist`), `PrivateMinimax.lean`
(`vqc_private_iid_minimax_explicit`), `PrivateERM.lean` (`federated_private_excess_risk`),
`FiniteShot.lean` (`shots_privacy_accuracy_budget`, `free_privacy_shot_error`).

To add:

```
-- ShotBudget.lean
theorem shot_budget_eq (M N : ℕ) : eps_total = M * N * log (1 + 1/(μ n))
theorem shot_lower_bound (S : ℝ) : T/(8 * n * S * L n) ≥ T * μ / (8 * S)
theorem free_privacy_per_release (M : ℕ) : N ≤ ε * μ * n / M
```

These are one-line consequences of existing lemmas; they do not need new probability theory, which
is why this note can be written before the Lean environment exists.
