# Q1 submission roadmap

**Target:** *Quantum* (the manuscript already uses `quantumarticle`).
**Fallbacks:** npj Quantum Information, IEEE Transactions on Quantum Engineering,
Quantum Machine Intelligence.
**Baseline:** the repository as of 2026-12-10 (pushed `94ac840`).

---

## 0. Where we start (one-line version)

A real theory contribution (two-sided excess-risk bounds, coupling-form group privacy, exact
shot-noise DP constants, fully machine-checked) with a manuscript that is not yet integrated,
metadata that is placeholder, and one experiment track that is CPU-scale only.
The own-assessment verdict in `../docs/CONFERENCE_ASSESSMENT.md` stands: plausible at
Quantum-class venues after fixes, not yet at PRX Quantum / top ML.

## 1. Gap list

| # | Gap | Severity | Cost |
|---|---|---|---|
| G1 | Manuscript not integrated: 0 figures included, section 4.7 `(eps,delta)` results not fully carried over | high | low | **Resolved (verified 2026-12-18, `docs/BASELINE.md`):** 6 figures embedded; approximate-DP results integrated as `sec:approx` + Theorems `thm:approxlower`/`thm:twosided`/`thm:shotexact`. WS0 tasks T0.1/T0.2 done. |
| G2 | Author/affiliation/funding/data-release placeholders | high | low |
| G3 | Bibliography entries marked `[AUTHOR TO VERIFY]` | high | low |
| G4 | "What is quantum here?" the rate has a classical shape | high | high |
| G5 | Explicit upper bound vacuous at simulable sizes | medium | high |
| G6 | Benchmark not paper-scale; ratio constancy (A3) open | medium | medium |
| G7 | "Federated" plays a thin role (rates depend on pooled n) | medium | medium |

---

## 2. Workstreams

### WS0 - submission hygiene and arXiv (priority: do first, ~1 week)

| Task | Method | Deliverable |
|---|---|---|
| T0.1 figures | include `experiments/figures/fig1-4.pdf` in `main.tex` with captions tied to the tables | manuscript with figures |
| T0.2 section 4.7 | port the `(eps,delta)` theorems (`vqc_approxDP_*` in `ApproxMinimax.lean`) from `PAPER.md` into `main.tex` and the results table | manuscript matches the Lean development |
| T0.3 metadata | fill author, affiliation, ORCID, funding, acknowledgments, data availability (repo URL + license), AI-use disclosure (draft in `SUBMISSION_NOTES.md` section 7) | no `[AUTHOR TO VERIFY]` left in the front matter |
| T0.4 bibliography | check each flagged entry against the arXiv/Crossref record of the full text; record the verdict in `RELATED_WORK.md` | clean `refs.bib` |
| T0.5 arXiv | post to quant-ph (cross-list cs.LG); endorsement if required | arXiv v1 |

**Why first:** every later change forces an arXiv v2, and the timestamp protects the two-sided
result and the coupling lemma while the rest is being improved.

### WS1 - make "federated" matter: the client-level lower bound (priority: highest theory value per effort, 2-3 weeks)

- **Claim to prove:** with `m` parties holding `n/m` records each and protecting whole parties,
  every client-level `eps`-DP learner has excess risk `>= T/(8 eps m)` (or the matching constant),
  versus `T/(8 eps n)` for record-level privacy.
- **Method:** instantiate the coupling lemma (`IsDP.expect_diff_le_coupling`, already proved) with
  "records" replaced by "parties"; the upper side exists in `ClientLevel.lean`; reuse the hard
  family and the Assouad packing of `PrivateMinimax.lean` unchanged.
- **Why:** it is the cheapest item that answers two reviews at once (G7 and "only the pooled n
  appears"), and it reuses machinery that is already machine-checked.
- **Deliverable:** `ClientMinimax.lean` (new), one theorem, a short section in the paper.
- **Kill criterion:** if the party-level sensitivity bookkeeping needs a genuinely new statistical
  tool after one week, park it and submit with the current framing.

### WS2 - a quantum-specific rate: shot noise as free privacy, end to end (3-4 weeks)

- **Claim to prove:** a learner that adds *no* artificial noise but only uses `N`-shot estimates
  is `eps(N)`-DP with `eps(N) = N log(1 + Delta/mu)`, giving excess risk
  `sqrt(T/n) + T/(eps(N) n)` together with a matching lower bound in `N`.
- **Method:** combine `ShotNoise.lean` (exact per-release DP), `FiniteShot.lean` (shots/accuracy
  budget) and the existing private-ERM upper bound; the lower bound is the binomial
  Le Cam argument restricted to shot-based mechanisms. Note the composition wall already
  documented in `../docs/SHOT_NOISE_ONLY.md`: the per-release budget composes over
  `2TK` releases, so the rate is informative only for large pooled `n`; prove it in that regime.
- **Why:** it is the only statement with no classical analogue (G4), i.e. the item that moves
  the venue tier rather than the polish level.
- **Deliverable:** one upper and one lower theorem, a paragraph in `main.tex`, one experiment
  reusing `exp_shot_privacy.py`.
- **Kill criterion:** if the composed shot budget makes the bound vacuous in every regime that
  can be simulated or proved, write the negative closure (that is still a result: item 1A).

### WS3 - experiments (1 week, parallel; CPU only unless a GPU appears)

| Task | Method | Cost |
|---|---|---|
| T3.1 investigate A3 | sweep `n` at fixed eps and check whether the degradation ratio stabilizes; if it does not, report the constant as unresolved | CPU, 1 h |
| T3.2 real dataset | replace `load_features` with a small public dataset (iris-scale) at 4-6 qubits | CPU, 1 h |
| T3.3 paper-scale benchmark | only if GPU access appears; batched, adjoint, few seeds | GPU-hours |

### WS4 - constants and framing (1 week)

- Either tighten the upper bound (chaining/localization instead of one grid net) or narrow the
  claim, per the alternative in `SUBMISSION_NOTES.md` section 8: present the paper as the
  two-sided minimax rate + coupling lemma + shot budget, with the accounting sections moved to
  supplementary material.
- Lead the introduction with the lower bounds, the coupling lemma and the shot budget.

---

## 3. Milestones

| Week | Milestone | Gate |
|---|---|---|
| 1 | arXiv v1 posted (WS0 done) | - |
| 2-4 | WS1 theorem proved (paper + Lean) | **Gate A:** no proof sketch by week 4 -> drop WS1 |
| 4-6 | WS2 result (positive or honest negative) | **Gate B:** not closed by week 6 -> submit without it |
| 5-6 | WS3/WS4 in parallel | - |
| 7 | Full check pass (`lake build`, `reconcile.py --strict`, `check_claim_map.py`) | - |
| 8 | Q1 submission | - |

## 4. Method notes

- **Order every cycle:** cheap-and-certain (manuscript) -> reuses-existing-machinery theory ->
  speculative theory -> experiments. Never let a speculative item block the submission.
- **Paper proof first, Lean second:** get the informal proof stable, then formalize; the Lean
  toolchain is not installed on this machine (Mathlib needs ~16 GB RAM and hours), so Lean tasks
  need a separate machine. Manuscript and experiment tasks can proceed here.
- **One workstream at a time**, with the repo's own check loop after each change:
  `reconcile.py --strict`, `check_claim_map.py`, `lake build` where the toolchain exists.
- **Every new theorem gets an experiment entry in `docs/VERIFICATION.md`** (claim -> declaration ->
  JSON cell), or an explicit "not covered" line.

## 5. Submission checklist (Quantum)

- [ ] `quantumarticle` compiles; all figures present
- [ ] no `[AUTHOR TO VERIFY]` anywhere in the front matter; bib checked
- [ ] data/code availability statement -> the repository URL + licenses
- [ ] AI-use disclosure adjusted to reality
- [ ] abstract <= 1 page; no unsupported claims ("optimal", "efficient" removed)
- [ ] supplementary material assembled (`SUBMISSION_NOTES.md` section 5)
- [ ] arXiv v1 exists (priority timestamp)
