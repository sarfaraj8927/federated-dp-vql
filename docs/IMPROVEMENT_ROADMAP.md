# How to improve the research further

This file answers "what can we do to improve it further?". Part A covers what was done in this
round, backed by new machine-checked theorems. Part B is a prioritised plan for the rest. Each item
names the reviewer weakness it answers (see `CONFERENCE_ASSESSMENT.md`), the concrete deliverable,
and a rough difficulty.

---

## A. Done in this round (machine-checked, `RequestProject/QML/ApproxMinimax.lean`)

**Weakness addressed:** "the lower bounds cover pure ε-privacy only" and "no single example forces
both rates".

| Result | Statement (informal) |
|---|---|
| `DP.IsApproxDP.expect_diff_le_neighbour` | Under `(ε,δ)`-DP, a `[0,M]` test function moves by at most `M(e^ε − 1 + δ)` between neighbouring data sets |
| `DP.IsApproxDP.expect_diff_le_of_diffCount` | At Hamming distance `≤ k`, it moves by at most `M·k·(e^ε − 1 + δ)`: linear in `k`, no `e^{kε}` blow-up of `δ` |
| `DP.IsApproxDP.expect_diff_le_coupling` | **The `(ε,δ)` coupling lemma**: averaged over any coupling, the shift is `≤ M(e^ε − 1 + δ)·E[Hamming distance]` |
| `vqc_approxDP_iid_minimax` | Every `(ε,δ)`-DP learner: excess risk `≥ (γ/2)(1 − (e^ε − 1 + δ)nγ/T)` on some hidden pattern |
| `vqc_approxDP_iid_minimax_explicit` | For `0 < ε ≤ 1`, `0 ≤ δ ≤ ε`, `T ≤ 6εn`: **excess risk `≥ T/(24εn)`** for every `(ε,δ)`-DP learner |
| `vqc_approxDP_two_sided_minimax` | For `T ≤ 4n` as well: every `(ε,δ)`-DP learner is forced, within the one hard family, to excess risk `≥ ½((3/40)√(T/n) + T/(24εn))` |

What this means for the paper:

* The headline `Θ̃(√(T/n)) + Θ̃(T/(εn))` now holds for **approximate** privacy in the regime
  `δ ≤ ε`, which is the regime used in practice (`δ ≪ 1/n`). The upper bound carries over because
  every ε-DP mechanism is also `(ε,δ)`-DP.
* The paper can now say *why* the familiar `√T/(εn)` rate for approximate privacy does not apply
  here: each record in the hard family touches only one gate, so parallel composition applies. This
  "sparse vs dense" point is worth making explicit in the introduction.
* The lower bound is now a single theorem with both terms. Caveat: the worst-case margin `γ` depends
  on which term dominates. It is not one fixed distribution that forces both terms.

All three new theorems build with no `sorry` and depend only on `propext`, `Classical.choice` and
`Quot.sound`. `PAPER.md` §4.7 and §10 (items 2 and 3) have been updated to match.

---

## B. What to do next, in priority order

### 1. Put something genuinely quantum into the rate *(highest impact, hard)*
Weakness: "the rate has a classical shape; what is quantum here?"

Options, from most to least promising:

* **Shot noise as free privacy inside the learner.** Shot noise is already proved to be
  `N·log(1+Δ/μ)`-DP (`ShotNoise.lean`, `FiniteShot.lean`). The next step is an end-to-end theorem
  where the learner adds *no* artificial noise, and the privacy term becomes a function of the shot
  budget `N`. You then get a rate `√(T/n) + T/(ε(N)·n)` together with a matching lower bound in
  `N`. That is a statement with no classical analogue.
* **Light-cone / locality capacity.** Replace `T` by the number of gates in the backward light
  cone of the measured observable (`LightCone.lean` has the upper-bound ingredient). Then prove the
  matching lower bound, so the rate depends on circuit *geometry* (depth × locality) and not on the
  raw gate count.
* **Dense, entangling hard instance.** Build a lower-bound family in which each record moves every
  gate through an entangling layer, so the measured value has no product closed form. This would
  answer the "closed-form toy" objection and tests whether `√T/(εn)` becomes achievable.

### 2. The dense `(ε,δ)` regime *(high impact, hard)*
Weakness: open problem 2 in `PAPER.md`.

Formalise the fingerprinting-code lower bound `Ω(√T/(εn))` for a dense variational family. Pair it
with an upper bound from Gaussian-noise training (the Gaussian mechanism and Rényi accounting are
already formalised in `GaussianDP.lean` and `RenyiDP.lean`). Together with Part A, this gives the
full picture: `T/(εn)` for sparse circuits and `√T/(εn)` for dense ones, under approximate privacy.

### 3. Make "federated" matter *(medium impact, medium difficulty)*
Weakness: "the rates depend only on pooled n."

* **Client-level privacy lower bound.** With `m` parties of `n/m` records each, protecting whole
  parties should cost `T/(εm)` rather than `T/(εn)`. The coupling lemma from Part A applies with
  "records" replaced by "parties" (`ClientLevel.lean` has the upper side).
* **Local vs central for circuits.** `LocalModel.lean` gives a separation. A tight local-DP lower
  bound in the variational class (the exact rate still needs working out) would show quantitatively
  how much a trusted aggregator is worth.
* **Communication rounds.** Add rounds `R` as a resource and prove a trade-off.

### 4. An efficient optimal algorithm *(medium impact, medium–hard)*
Weakness: "the optimal algorithm is not efficient."

The exponential mechanism over a grid is exponential in `T`. Candidates:
* noisy gradient descent under a local Polyak–Łojasiewicz condition around a good initialisation
  (the descent and stationarity lemmas are already in `Optimization.lean`);
* a Langevin/MCMC sampler for the exponential mechanism with a mixing-time bound;
* stating clearly when neither applies (barren plateaus). The paper already has the private
  barren-plateau obstruction, which is an honest negative result to lead with.

### 5. Experiments at a credible scale *(needed for any ML venue, mostly engineering)*
Weakness: "4 qubits, synthetic data, one simulator, no figures."

* Run the existing `experiments/exp_benchmark.py` at 12–20 qubits on a GPU state-vector simulator
  (the backends are implemented in `experiments/nvidia_backends.py` and `experiments/backends.py`
  but have never been executed).
* Cross-check one configuration on a second simulator.
* Produce the three figures the manuscript needs: excess risk vs `n` (slope ≈ −1/2 vs −1),
  excess risk vs `T`, and excess risk vs shots `N`.
* Add one real (small, public) dataset.
* Use the proved sizing rules (`SimulationDesign.lean`, `SlopeFit.lean`) to choose test-set
  sizes and repeats, and report error bars at that resolution.

Note: none of the experimental numbers are machine-checked. Only the sizing rules are.

### 6. Tightening and framing *(low cost, real payoff)*
* Lead with the lower bounds, the coupling lemma (now in both pure and approximate forms) and the
  shots–privacy budget, not with the upper bound.
* Put the sparse/dense explanation from Part A in the introduction.
* Improve the constants (`3/40`, `1/24`); they are loose, not optimised.
* Check every citation against the published full text (flagged in `manuscript/AUDIT.md`).
* Carry §4.7 into `manuscript/main.tex` and the compendium. This has **not** been done yet; only
  `PAPER.md` was updated in this round.

---

## Suggested order of work

1. (Weeks 1–2) Item 6 plus the manuscript update. Start item 5 on GPU hardware in parallel.
2. (Weeks 2–6) Item 1, shot-noise-as-free-privacy, with its lower bound. This is the result most
   likely to move the paper up a venue tier.
3. (Weeks 4–8) Item 3, the client-level lower bound. It reuses the Part A coupling lemma almost
   directly.
4. (Longer term) Items 2 and 4.
