# Manuscript

A submission-ready draft of the project's results, written for *Quantum*
(quantum-journal.org).

| File | Contents |
|---|---|
| `AUDIT.md` | The pre-writing audit: scientific thesis, research question, novelty claim, contributions, state-of-the-art positioning, structure, missing information, anticipated referee objections, and a *Quantum*-suitability assessment. Read this first. |
| `main.tex` | The manuscript (quantumarticle class, with an `article` fallback). |
| `refs.bib` | Bibliography, transcribed from `../RELATED_WORK.md`. Entries needing verification are flagged in the file. |
| `main.pdf` | Compiled output (15 pages), produced from `main.tex` and `refs.bib` in this directory. |
| `SUBMISSION_NOTES.md` | Title candidates; claims requiring author verification; missing experiments; referee objections and where the manuscript answers them; suggested supplementary material; suggested code/data release; AI-use disclosure; final readiness assessment. |

## Compiling

```
tectonic -X compile main.tex          # or: pdflatex main; bibtex main; pdflatex main; pdflatex main
```

If you compile with `pdflatex` for an arXiv posting, uncomment the `\pdfoutput=1` line at the top of
`main.tex` (it must remain within the first five lines).

## Scope and honesty conventions

The manuscript states only what the project's own material establishes. Bracketed markers mark
information the material does not contain and that must be supplied before submission:

* `[AUTHOR TO VERIFY]` — authors, affiliations, funding, acknowledgements, and the bibliographic
  details and full-text comparisons that the literature survey could not settle;
* `[EXPERIMENT REQUIRED]` — the larger benchmark and the third-party-simulator cross-check, both
  implemented but not executed;
* `[FIGURE PRODUCTION REQUIRED]` — figures are specified (purpose, data, axes, curves, statistics,
  message) rather than embedded, because the numerical study was run without a plotting library;
  all underlying numbers are in `../experiments/results_v2.json`;
* `[CODE/DATA RELEASE REQUIRED]` — the public repository/DOI for the formal development and scripts.

Nothing was invented to fill these gaps. The manuscript also reports the project's negative results
(the explicit upper bound is numerically vacuous at simulable sample sizes; free shot privacy does
not survive composition at small `n`; the heterogeneity term is heavily pessimistic; advanced
composition buys nothing on the task studied), and it states explicitly which results are quantum
analogues of known classical theorems rather than new.

## Revision history

* **Current revision (response to the uploaded literature review).** Adds Theorem 13
  (`RequestProject/QML/ShotTightness.lean`): the shot-noise constant `N log(1+Δ/μ)` is optimal,
  and the federated shot release has the exact privacy parameter `N log(1+(1−2μ)/(μn))`. Proposition
  12 now says "at most `1/n`" instead of "exactly `1/n`". The related work is extended with 18
  references taken from the review (marked `[AUTHOR TO VERIFY]` in `refs.bib`). It adds the
  objection that "`T` is just a parameter dimension", the Asi et al. `√d/(εn)` template for the open
  dense-circuit question, and more open problems. 17 pages. See `../LITERATURE_REVIEW_RESPONSE.md`.
* **Previous revision.** Adds the approximate-privacy lower bounds: the `(ε,δ)` coupling lemma
  (Lemma 8), the `T/(24εn)` i.i.d. minimax lower bound for every `(ε,δ)`-DP learner with
  `0 < ε ≤ 1`, `δ ≤ ε`, `T ≤ 6εn` (Theorem 9), and the combined bound
  `½((3/40)√(T/n) + T/(24εn))` over the one hard family when also `T ≤ 4n` (Theorem 10), in the new
  Section 5.5. Title, abstract, contribution list, limitations, open problems and conclusion are
  updated accordingly; wide tables now span both columns and long formal names can break at
  underscores. `main.pdf` is tracked in the repository.
