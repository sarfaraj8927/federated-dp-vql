# Item 2 — dense circuits under `(ε,δ)`: audit and proof attempt

**Status: week-1 computation done (2026-12-30) — scaling checks pass (the gain is not killed);
step-1 formalization done (`DenseMinimax.lean`, CI run #92: dense distribution, encoding, and the
exact coupling expectation); the anti-concentration bound is now formalized too
(`expect_dense_disagree_le`, CI run #104: disagreement `≤ γ/sqrt(3⌊(T-1)/2⌋+1)`); the
fingerprinting `l2` lemma and the risk-transfer lemma are pending.** This note records what is actually at stake, corrects an earlier wrong reading of
the obstruction, and sets a three-week proof sprint with a kill criterion. It is not a proof of the
dense rate.

## The open problem is the manuscript's own

Section 10 (limitations, item 4) states that the approximate-privacy lower bound is for a hard family
in which *each record touches one gate*, and that the fingerprinting-code argument relevant to
**dense circuits under `(ε,δ)`-DP is not formalized**; no Gaussian-noise upper bound at
`√T/(εn)` is proved. The open-problems paragraph repeats it: *whether dense circuits, where every
record moves every gate, attain the `√T/(εn)` rate under `(ε,δ)`-DP, with a matching fingerprinting
lower bound*. Item 2 is exactly this question. It is not a new target invented for the roadmap.

## Correcting an earlier note

An earlier version of this file — and an `experiments/exp_geometry.py` that has been deleted —
argued that the exponent is set by loss geometry, squared versus absolute. That is the wrong
comparison for this paper. The explicit model's loss is **`1`-Lipschitz in the `ℓ¹` parameter
metric**: `QML.qubitLoss_paramLipschitz` proves `ParamLipschitz (qubitLoss T) 1`, and
`ParamLipschitz` in `Covering.lean` is defined with respect to
`paramDist θ θ' = Σ_k |θ k − θ' k|`. It is not a quadratic loss in `θ`. The deleted simulation
studied classical linear regression with squared/absolute loss, a different class; its exponent was
about the loss, not about this paper's geometry. It should not be used as evidence either way.

## What actually controls the exponent

The two-point coupling. Fix a pattern `w ∈ {±1}^T` and a neighbour `w'` differing in one coordinate.
Let `p` be the probability that **one record's label differs** under the coupled distributions. For
`n` i.i.d. records the expected Hamming distance is `n p`; the Assouad step used in
`QML.vqc_approxDP_iid_minimax` gives

    excess  ≥  (γ/2) · (1 − ε n p),        hence    γ* = 1/(2 ε n p),
    excess  ≥  1/(8 ε n p).

So the privacy term is `(1/p)/(εn)`, and the exponent in `T` is minus the exponent of `p` in `T`.
The entire dense question is therefore: **how does one record's disagreement probability scale
with `T`?**

* **Sparse (`QML.hardDist`).** A record is `(k, b)`, `k` uniform on `[T]`, and
  `P(b = w_k) = (1+γ)/2`. Flipping `w_0` changes the record only when `k = 0`; conditional on that,
  the two label distributions differ by `γ` in total variation. Hence `p = γ/T`, and the bound is
  `T/(εn)` — the existing theorem, constant included (`T/(8εn)` pure, `T/(24εn)` approximate).
  This is the content of `QML.expect_diffCount_coupled`.

* **Dense candidate.** Let `w ∈ {±1/√T}^T`, let each record carry a feature
  `x ∈ {±1/√T}^T`, and let the label be `sign(⟨w, x⟩)` with a tilt `γ`. Then `⟨w, x⟩` has standard
  deviation `1/√T`, while flipping one coordinate of `w` shifts it by `2/T`. The sign changes with
  probability `Θ(1/√T)`, so `p = c γ/√T` with `c = 2/√(2π) ≈ 0.798`, and the implied bound is
  `√T/(εn)` up to the constant `c`.

`experiments/exp_dense_coupling.py` checks this exactly (binomial law, no Monte Carlo, no
floating-point ties) and by fit:

| `T` | sparse `p·T/γ` | dense `p·√T/γ` |
|---|---|---|
| 4 | 1.000 | 0.750 |
| 16 | 1.000 | 0.786 |
| 64 | 1.000 | 0.795 |
| 256 | 1.000 | 0.797 |
| 1024 | 1.000 | 0.798 |

fitted exponents: sparse `−1.000`, dense `−0.491` (predicted `−0.5`; the finite-`T` deviation is the
lattice parity effect). `experiments/dense_coupling.json` holds the table.

**This verifies the coupling, not the theorem.** It shows that a dense family with the stated
normalisation has the right one-record disagreement probability. The next section is why that is not
yet a lower bound.

## The three conditions a dense family must meet

1. **Realizability inside the class.** The explicit `QubitModel` has a `T`-level index register and
   one data qubit; a record is a basis state `|k⟩|b⟩`, so a record literally cannot move every gate.
   Two routes:
   - (a) a different member of the same abstract class `vqcLoss` — for example `T` data-dependent
     rotations on one qubit (data re-uploading), with each rotation scaled by `1/√T` so a record
     moves every gate. The upper-bound theorems are stated for the abstract class, so a dense
     member is covered, and the lower bound only needs *some* member.
   - (b) quantum records (a superposition over the `T` index states). This is more novel but leaves
     the classical-record DP definition and inherits the single-release caveat of
     `sec:qmsg`.
   
   Route (a) is the one consistent with the existing formal development; route (b) is a different
   privacy model and should not be mixed in silently.

2. **Bounded label and signed output.** The tilt construction needs the label in `[0,1]` and the
   signed output in `[−1,1]`. The `1/√T` feature normalisation is exactly what keeps the label range
   bounded; dropping it makes the range grow with `T` and the risk non-linear in `γ`. Any dense
   construction has to state this normalisation explicitly.

3. **Risk normalisation — the crux.** The sparse family's population risk is
   `(1−γ)/2 + (γ/2)·A(θ)`, where `A(θ)` is the average per-coordinate disagreement; the excess is
   `(γ/2)·A`. If a dense encoding attenuates every per-coordinate response by `1/√T` (which is what
   keeps the label bounded), then the excess may become `(γ/√T)·A'`, not `(γ/2)·A`. Substituting
   `p = γ/√T` into *that* expression gives `γ* = √T/(2εn)` and excess `1/(4εn)` — a different rate,
   and one that no longer contains `√T`. **Whether the attenuation cancels the gain is the open
   computation.** It must be done against the actual `popRisk` formula, not inferred from the
   coupling.

This is why the honest status is "open": the coupling scales correctly, but the risk functional can
absorb the gain.

Two regimes show the danger. If a dense record gives each coordinate weight `1/√T`, the coupling is
`γ/√T`, but the risk's dependence on that coordinate is also `1/√T`, so the instance is only
`1/√T`-separated and the absolute excess can come out as `1/(εn)`. If the weight is `1`, the
instance is constant-separated and the coupling is `γ`, but the coupling lemma no longer produces a
`√T`. Neither regime obviously reproduces "constant signal and `√T/(εn)`." The classical `√T` rate
is a **parameter-error** statement (or a linear-query statement with `1/√T` weights); whether it
survives translation to a `[0,1]`-valued **prediction risk** at constant signal is precisely what
week 1 has to compute, and it may not. That possibility is the reason for the kill criterion below.

## Upper bound

The existing upper bound is the grid exponential mechanism, which is agnostic to the dense structure
and pays `T/(εn)` for the `T` coordinates. A `√T` upper bound needs a Gaussian mechanism / DP-SGD
argument whose sensitivity is the **local** sensitivity of the dense member. Two obstructions:

* The global `ParamLipschitz` bound is `ℓ¹`: `Σ_k |θ_k − θ'_k|`. A Gaussian mechanism that uses the
  global `ℓ¹` sensitivity does not get the `1/√T` attenuation, and gives `T/(εn)` (or worse).
* A local `ℓ²` analysis on the dense member can give `√T`, but it needs a restricted parameter set
  and a local Lipschitz constant; the paper's upper-bound theorem is deliberately agnostic about
  the landscape, so this is a genuinely new mechanism argument, not a corollary.

The upper bound is at least as hard as the lower bound, and it is the part a referee will ask for
once the lower bound is claimed. Both should be attempted together.

## Novelty assessment

If the lower bound goes through by embedding a dense linear problem and citing Bun–Ullman–Vadhan
(fingerprinting) or Bassily–Smith–Thakurta (private ERM), the *rate* is classical. The quantum
content is the embedding, the measured observable, and the fact that the bound holds inside the
variational class rather than for an unrelated mean-estimation problem. That is a legitimate
"we close our own open problem" result, but it is a section, not a headline, and it will not by
itself move the paper from *Quantum* to PRX Quantum. The defensible headline remains the exact
finite-shot privacy law and the composition wall (`SHOT_NOISE_ONLY.md`, `SHADOWS_AUDIT.md`).

A genuinely new lower-bound *technique* would have to use the measurement itself — a bound in terms
of the number of shots or the observable's support, not a reduction to a classical linear problem.
That is a different, harder paper; it is not item 2 as currently scoped.

## Three-week sprint with a kill criterion

**Week 1 — pin the risk functional.** Write the dense member of route (a) explicitly (a `T`-rotation
data-re-uploading circuit, rotations scaled by `1/√T`), derive `popRisk` in closed form, and check
condition 3 symbolically for small `T`. Deliverable: either `excess = (γ/2)A` (gain survives) or
`excess = (γ/√T)A'` (gain cancels). The coupling check is already done.

**Week 2 — the coupling lemma in Lean.** New file `DenseMinimax.lean`: define the dense record
distribution, prove the analogue of `expect_diffCount_coupled` with `p = cγ/√T`, and instantiate the
Assouad argument. If the gain survives week 1, this is a straightforward adaptation; if not, the
lemma is not the bottleneck.

**Week 3 — close the pair.** Either the lower bound plus a matching Gaussian upper bound, or the
negative result: in this class's `ℓ¹` risk geometry the attenuation cancels and the exponent is `1`
for every encoding. The negative is a valid closure theorem and is substantially easier to
formalize; it would let the manuscript say the sparse/dense question is settled rather than open.

**Kill criterion.** If the end of week 1 shows `excess = (γ/√T)A'`, stop the positive attempt and
write the negative section. Do not spend weeks 2–3 formalizing a coupling whose gain the risk
functional removes.

## Week 1 outcome (2026-12-30): scaling checks pass

The dense member of route (a) made explicit: a one-qubit re-uploading circuit
`prod_k RY(theta_k x_k / sqrt(T))` with `x in {+-1}^T` uniform and `theta in [-1,1]^T`, measured
observable **X** (the Z observable gives `cos(<theta,x>/sqrt(T))`, an even function of `x`, hence
population risk identically `1/2` against signed labels by the `x -> -x` symmetry — the odd
observable is part of the definition). With `s = <w,x>/T` and label mean
`E[y|x] = gamma sign(s)`,

    R_w(theta) = (1 - gamma * E[sign(s) sin(<theta,x>/sqrt(T))]) / 2.

Exact binomial computation (`experiments/exp_dense_risk.py` -> `dense_risk.json`; sign(0)=+1,
`t*` at grid resolution 0.05): the endpoint gap `G_T = E[sign(s) sin(sqrt(T) s)]` (value at
`theta = w`, optimal scale `c* = 1` throughout the grid), the per-coordinate label correlation
`m_T = E[sign(s) r_1]`, the one-coordinate output separation
`D_T = E|sin(sqrt(T)s) - sin(sqrt(T)s')|`, and the coupling probability `p_T` from
`exp_dense_coupling.py`:

| T | p*sqrt(T) | m*sqrt(T) | D*sqrt(T) | G(1) |
|---|---|---|---|---|
| 4 | 0.750 | 0.750 | 1.296 | 0.534 |
| 64 | 0.795 | 0.795 | 1.386 | 0.575 |
| 256 | 0.797 | 0.797 | 1.387 | 0.578 |

Fitted exponents: p, m, D all `-0.49` (predicted `-1/2`); G exponent `0.017` (constant). So:
endpoint gap tends to a positive constant, while coupling, correlation and separation all scale
as `1/sqrt(T)`. **No cancellation at the level of these quantities** — the kill criterion is not
triggered.

Two cautions before week 2. First, the naive Assouad substitution is *invalid* here: the risk is
not additive over coordinates (the path sum of one-coordinate separations is
`T * D_T ~ sqrt(T)` times the endpoint gap, due to oscillation of the sine), so the sparse proof
does not transfer verbatim. Second, the correct route is fingerprinting: with
`mu_k = E[y x_k] = gamma m_T w_k`, a generalized-fingerprinting `l2` lower bound
`sum_k E[(mu_hat_k - mu_k)^2] >= cT/(eps n)^2` rescales (at `gamma ~ sqrt(T)/(eps n)`, where
`m_T ~ c/sqrt(T)`) to saturated parameter error `sum_k E[(theta_hat_k - w_k)^2] >= cT`, whence
excess risk `~ gamma G_T / 2 ~ sqrt(T)/(eps n)`. Remaining formalization, in order:
(1) the dense record distribution and a coupling bound `p_T <= C gamma/sqrt(T)` in Lean
(anti-concentration for Rademacher sums); (2) the fingerprinting `l2` lemma for the `+-1` domain;
(3) the risk-transfer lemma (saturation/correlation regime). Item (2) is the substantial one;
none of it is claimed here.

## Week 2 outcome (2026-12-30): coupling + anti-concentration formalized

`DenseMinimax.lean` now contains, in order: the dense distribution and encoding with the
exact coupling expectation `expect_denseNoise_disagree` (CI #92); even and odd central
binomial bounds `centralBinom_div_four_pow_le` / `oddChoose_div_two_pow_le` (CI #96/#99);
the score decomposition and boundary characterization `denseSign_flip_ne_iff` (signs differ
iff the rest score is `-1` or `0`), the exact boundary count `card_filter_denseMatches`
(`2·C(T-1,t)` sign vectors per match count `t`, by a `Finset.card_bij` to
`powersetCard × Bool`), and the assembled bound `expect_dense_disagree_le` (CI #104):

    P(one-record disagreement under the coupling) ≤ γ / sqrt(3⌊(T-1)/2⌋ + 1)  =  O(γ/√T)

with asymptotic constant `sqrt(2/3) ≈ 0.816` in `p ≤ 0.816 γ/√T`, close to the week-1
empirical limit `p√T → 0.797` (the true constant is `sqrt(2/π)`). Item (1) of the remaining formalization is therefore **done**; what is
still missing is exactly items (2) and (3): the fingerprinting `l2` lemma for the `±1`
domain and the risk-transfer lemma. The coupling bound alone does not prove the dense rate,
and the naive Assouad substitution remains invalid for the reason recorded above. The
manuscript is unchanged: its limitations/open-problems statements about dense
`(ε,δ)`-DP remain accurate.

## What not to do

- Do not ship the deleted `exp_geometry.py`; it studies a different loss class and its conclusion
  does not transfer.
- Do not claim `√T/(εn)` from the coupling alone. Condition 3 is the theorem.
- Do not make this the headline. The exact shot law is the paper's defensible novelty; this is the
  section that closes the manuscript's own open problem, positively or negatively.
