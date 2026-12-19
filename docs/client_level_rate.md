# N2 Step 0 — the correct client-level rate (paper-first derivation)

*Status: Step-0 math note, 2026-12-18. No Lean code changed. Companion numeric
check: `experiments/exp_client_level.py` → `experiments/results_client_level.json`
(stdlib only; writes only its own JSON — never `results_v2.json`).*

## Verdict up front

The guessed bound `T/(8εm)` is **true in exactly one of the two natural models**
and **false as stated in the other**. Both models yield a real theorem, but they
are different theorems:

| Model | Within-party records | Privacy lower bound (every client-ε-DP learner) | Status |
|---|---|---|---|
| **(i) i.i.d. records** (current paper class) | `b=n/m` independent records per party | exact form in γ (Thm. C1 below); recovers `T/(8εn)`, plus a saturation bound at `γ=1` that is *much* stronger when blocks are large and `εm<1` | new proof needed (coupling computation) |
| **(ii) block-correlated** (one super-record per party, repeated) | perfectly correlated within party | `T/(8εm)` (provided `T≤2εm`), statistical `(3/40)√(T/m)` | **corollary of existing theorems by reduction** (§4) — cheapest Lean path |

**Gate S0: GO** — pursue the two-theorem package: (ii) explicit separation via
reduction (weeks, low risk), then (i) exact/saturation bound via a new
party-granularity coupling lemma (the genuinely new analytic work). The
approximate-DP client variant is deferred (no `IsClientApproxDP` exists yet).

## 1. Setup and notation

Partition `part : Fin n → Fin m`; party `j` holds block
`B_j = {i : part i = j}`, size `b_j`. Client-neighbouring datasets agree outside
one block (`ClientLevel.lean:38`); `IsClientDP part A ε` (`:55`) implies
record-level `IsDP A ε` (`:60`) — client DP is the *stronger* requirement, so
lower bounds over client-DP learners can only be larger than record-DP ones.

Hard family (existing): a record is `(k, y)` with `k` uniform in `[T]` and
`y = w_k` with probability `(1+γ)/2` (`hardDist T γ w`, `QubitModel`/`PrivateMinimax`).
Flipping bit `k` of `w` changes a single record’s distribution only when its
gate equals `k`; under the maximal coupling a record differs with probability
`γ/T`. Alongside the record coupling (expected Hamming distance `nγ/T`, already
proved: `IsDP.expect_diff_le_coupling`, `PrivateMinimax.lean:188`), we need its
party-granularity analogue.

## 2. Client coupling lemma (pure ε-DP; the new analytic core)

**Lemma C0 (math).** Let `A` be client-level ε-DP w.r.t. `part`, `f : Ω → [0,M]`,
and `X, Y` two (possibly random, coupled) datasets. Let
`D_part(X,Y) = #{j : X|_{B_j} ≠ Y|_{B_j}}` (number of parties whose blocks differ).
Then

```
E[ E_{A(X)} f ] − E[ E_{A(Y)} f ]  ≤  M · ε · E[ D_part(X,Y) ].
```

*Proof sketch.* Hybrid over parties in any fixed order: `H_0 = X, H_m = Y`,
`H_{t+1}` = `H_t` with party `t`’s block replaced by `Y`’s. Consecutive hybrids
are client-neighbours, so by the pure-DP expectation bound (the TV form behind
`expect_diff_le_of_diffCount`: a `[0,M]` test function moves by at most
`M(1−e^{−ε}) ≤ Mε` across one client-neighbour step) each step contributes at
most `Mε` if that party’s block differs and `0` otherwise. Sum over parties and
average over the coupling. ∎ (Approximate variant, same hybrid with the
`(ε,δ)` neighbour bound: factor `M(e^ε−1+δ)·E[D_part]` — needs an
`IsClientApproxDP` definition first; deferred.)

Feeding Lemma C0 into the *existing* Assouad argument verbatim (per-coordinate
cost range `M=γ`, averaging over the `2^T` patterns) gives the general form

**Theorem C1 (general form).** For every client-ε-DP learner and decoding, some
pattern `w` has excess population risk at least

```
(γ/2) · ( 1 − ε · E[D_part] ),
```

where `E[D_part]` is computed under the coupling of the two hard distributions
differing in one coordinate. (Record DP is the special case
`E[D_records] = nγ/T`, recovering `thm:privlower`’s `(γ/2)(1−εnγ/T)`.)

## 3. Model (i): i.i.d. records within parties — exact form and regimes

Equal blocks `b_j = b = n/m`. Per party, blocks differ iff at least one of its
`b` records differs under the coupling:

```
E[D_part] = m · q,   q := 1 − (1 − γ/T)^b        (union-bound: q ≤ bγ/T)
```

Hence excess `≥ (γ/2)(1 − ε·m·q)`. Two explicit consequences:

- **(record rate recovered)** `q ≤ bγ/T` gives `≥ (γ/2)(1 − εnγ/T)`; at
  `γ = T/(2εn)` (needs `T ≤ 2εn`): **`≥ T/(8εn)`** — no improvement, no loss.
- **(saturation bound, new)** at `γ = 1`:
  **`≥ ½(1 − ε·m·(1−(1−1/T)^b))`**. When blocks are large (`b ≳ T`, so
  `q ≈ 1`) and `εm < 1`, this is `≈ ½(1−εm)` — a *constant* excess risk,
  while the record bound `T/(8εn)` tends to `0` as `n` grows at fixed `m, ε`.
  Interpretation: with few parties holding huge blocks, client privacy
  (insensitivity to replacing a whole party) destroys the signal no matter how
  much pooled data there is. This — not a blanket `T/(εm)` — is the correct
  i.i.d. separation statement.

When `εm ≥ 1` the optimum is interior (`γ ≈ T/(2εn)`, `bγ/T ≪ 1`, linear
regime) and client ≈ record. Numeric confirmation (`exp_client_level.py`,
γ-grid optimization of the bound functions):

| Regime | Parameters | record opt. | client-i.i.d. opt. | client-correlated opt. |
|---|---|---|---|---|
| A: big blocks, strong client privacy | T=8, n=100000, m=10, b=10000, ε=0.01 | 0.0010 | **0.4500** (at γ=1) | 0.4938 |
| B: many parties, ε=1 | T=8, n=10000, m=100, b=100, ε=1 | 0.0001 | 0.0001 (no gain) | 0.0100 = `T/(8εm)` ✓ |

Monte Carlo (40k trials) confirms `q = 1−(1−γ/T)^b` to ≤0.004 absolute error
(e.g. T=8, γ=0.4, b=50: formula 0.9231, MC 0.9228).

## 4. Model (ii): block-correlated super-records — explicit separation by reduction

Distribution class: each party draws **one** super-record `(k,y)` from
`hardDist T γ w` and all `b` of its records equal it. Repetition map
`rep : (Fin m → Z) → (Fin n → Z)` with `rep(S') i = S' (part i)`.

**Reduction.** Any client-ε-DP learner `A` on repeated datasets induces a
record-ε-DP learner `A' = A ∘ rep` on super-datasets: a record-neighbour change
of super-datasets is a client-neighbour change of their repetitions. The
population/empirical risk of `rep(S')` under the repeated distribution equals
that of `S'` under `hardDist` (each record’s marginal is `hardDist`). Applying
the *existing* theorems with `n := m`:

- privacy: **`≥ T/(8εm)`** provided `T ≤ 2εm`
  (`vqc_private_iid_minimax_explicit`, `PrivateMinimax.lean:555`)
- statistical: **`≥ (3/40)√(T/m)`** provided `T ≤ 4m`
  (`vqc_statistical_iid_minimax_explicit`, `StatMinimax.lean:297`)

Matching upper (math): under client adjacency with equal blocks, empirical-risk
sensitivity is `b/n = 1/m`, so the exponential mechanism is client-ε-DP with
privacy term `Õ(T/(εm))`; generalization over `m` super-records gives
`Õ(√(T/m))`. Lean formalization of this upper is *not* a corollary (the existing
mechanism is stated for record adjacency) — sensitivity lemma + mechanism
variant needed; the lower bound alone is already a complete, honest theorem.

Numeric check (scenario B): correlated optimum **0.0100** at `γ=0.04`,
exactly `T/(8εm)=0.0100` ✓. Scenario C (T=100, m=100, ε=0.1): explicit formula
`T/(8εm)=1.25` correctly excluded by its proviso `T≤2εm`; the general form
still gives 0.45 at γ=1 — the proviso is load-bearing, as in the record case.

## 5. Proposed Lean work (in dependency order, after this note)

1. **`ClientMinimax.lean` — correlated explicit bounds by reduction** (cheapest,
   do first): define `rep` for an abstract `part` with nonempty fibers; prove
   `IsDP (A ∘ rep)` from `IsClientDP A`; risk identity under pushforward of
   `sampleDist`; instantiate the two existing explicit theorems. No new
   probability computations. Expected: one file, driven by existing APIs.
2. **Client coupling lemma** (`expect_diff_le_partyCount`, pure): hybrid
   induction over a `Finset` of differing parties using block-update datasets
   `fun i => if part i = j then Y i else X i`, mirroring the existing
   `IsDP.group_finset` induction pattern (`ClientLevel.lean:66`). Then the
   coupling-averaged form over `FinDist Γ` mirroring `PrivateMinimax.lean:188`.
3. **I.i.d. specialization**: `E[D_part] = m·(1−(1−γ/T)^b)` under the existing
   per-record coupling with an equal-block partition. Hardest step (independence
   across records in a fiber under `sampleDist`); fallback: prove the two
   explicit corollaries via `q ≤ bγ/T` (union bound) and `q ≤ 1` without the
   exact closed form — the saturation corollary only needs `q ≤ 1` for its
   upper-bound side… its *statement* uses exact `q`; the union-bound-only
   version still yields the record-rate corollary and a weaker saturation form.
4. **(Deferred)** `IsClientApproxDP` + approximate coupling + `δ≤ε` corollaries,
   paralleling `ApproxMinimax.lean`; client sensitivity lemma for the
   exponential-mechanism upper bound in model (ii).

Verification path: build on a PR branch (CI runs on PRs and `main`);
`#print axioms` must stay within `[propext, Classical.choice, Quot.sound]`;
`docs/VERIFICATION.md` rows + `experiments/check_claim_map.py` updated in the
same commit. Nothing here is claimable from Termux until CI is green.

**Status (2026-12-19).** Item 1 is done: `RequestProject/QML/ClientMinimax.lean`
defines `rep`, `clientNeighbouring_rep`, `isDP_comp_rep`, and the two explicit
client-level theorems `vqc_client_private_iid_minimax_explicit` (`T/(8εm)`) and
`vqc_client_statistical_iid_minimax_explicit` (`(3/40)√(T/m)`). Item 2 is done as
well: `partyDiffCount`, `IsClientDP.prob_le_of_partyCount`,
`IsClientDP.expect_diff_le_partyCount` and `IsClientDP.expect_diff_le_coupling`
(the party-granularity hybrid, mirroring the record-level proofs). Both verified
by CI (runs #7 and #9 green: `lake build`, zero-`sorry` scan, axiom audit ->
only `propext`, `Classical.choice`, `Quot.sound`).

Item 3 is delivered in its **fallback form** (CI run #11 green):
`vqc_client_private_iid_minimax_general` mirrors the Assouad argument of
`vqc_private_iid_minimax` with the party coupling and `E[D_part] ≤ m`, giving
excess `≥ (γ/2)(1-εm)`, and `vqc_client_private_iid_minimax_saturating` at
`γ = 1` gives the constant `½(1-εm)` that does not decay in `n` at fixed party
count. The **exact** `E[D_part] = m(1-(1-γ/T)^b)` is now also proved:
`expect_partyDiffCount_coupled` (CI run #28 green), via the block product
identity `expect_sampleDist_prod`, the multi-coordinate generalization of
`expect_sampleDist_apply`.

Item 4 is **done** (CI run #39 green): `IsClientApproxDP` (expectation
form), `IsClientApproxDP.isApproxDP`, the approximate coupling
`IsClientApproxDP.expect_diff_le_coupling` with `M(e^ε-1+δ)` per expected
differing party (`δ` accumulates linearly, not as `e^{kε}δ`), the approximate
minimax corollaries `vqc_client_approxDP_iid_minimax_explicit`
(`T/(24εm)`) and `vqc_client_approxDP_two_sided_minimax`, and the client-level
mechanism: `isClientDP_expMech`, `empRisk_clientSensitivity` (`b/n`),
`isClientDP_privateERM` and `clientERM_excess_empRisk`
(`2 b log((2m+1)^T/β)/(ε n)`).

## 6. Literature anchors and novelty positioning

Client-level (user-level) DP: McMahan–Ramage–Talwar–Zhang (arXiv:1710.06963),
Geyer–Klein–Nabi, Kairouz et al. survey (`refs.bib`: `mcmahan2018learning`,
`geyer2017differentially`, `kairouz2021advances`) — all classically standard;
the party-granularity coupling lemma, the i.i.d. saturation regime, and the
in-class VQC instantiation are the contributions, exactly as the record-level
coupling lemma was positioned for record DP. Manuscript integration point:
`main.tex` open-problems list (client-level lower bound, upper side only today).

## 7. Decision

**GO.** Step 1 (reduction, model ii) is low-risk and yields a citable
separation theorem; Step 2–3 (coupling lemma + i.i.d. exact form) are the
novel analytic core and the main risk is the fiber-independence computation,
mitigated by the union-bound fallback in item 3. Kill criterion retained: if
the reduction hits a FinDist pushforward obstruction after one week of Lean
attempts, fall back to stating model (ii) as a math-only theorem with the
i.i.d. saturation bound as the formalized result.
