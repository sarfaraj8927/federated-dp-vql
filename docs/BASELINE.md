# Baseline freeze — 2026-12-18 (Termux/Android, Tier T0)

*Phase 0 of the Lean→Q1-paper conversion plan (`.opencode/plan/` in the working
environment; governance in `AGENTS.md`). This file is the single frozen snapshot
against which later drift is measured. It records only what was actually run.*

## Identity

| Item | Value |
|---|---|
| Repo | https://github.com/sarfaraj8927/federated-dp-vql |
| HEAD | `a80f44b95230c99ba6f04e83d25b43a23d1cc683` ("Restyle the manuscript to journal conventions") |
| Lean toolchain | `leanprover/lean4:v4.28.0` (pinned; Mathlib `v4.28.0` in `lakefile.toml`) |
| Lean sources | `RequestProject/QML/`: **46 modules, 11,694 lines** (+ `RequestProject/Main.lean`) |
| Manuscript | `manuscript/main.tex`: 1,334 lines, 12 sections (11 + Formal verification appendix), 14 theorem environments (11 theorem, 2 lemma, 1 proposition), **6 figures embedded** (`fig1,2,3,5,6` + `fig4` in `experiments/figures/`) |
| Approximate DP | Integrated: §5.5-style subsection `sec:approx` (`main.tex:614ff`), Lemma `lem:approxcoupling`, Theorems `thm:approxlower`, `thm:twosided`, `thm:shotexact` |
| Bibliography | `manuscript/refs.bib`: 79 entries, **0 entries flagged `[AUTHOR TO VERIFY]`** after batches 1–2 verification (2026-12-18, arXiv/Crossref records; two conflated entries corrected — see `docs/literature_audit.md` F6). Review-block entries not individually flagged were not re-verified in these batches |

## Checks actually executed on this machine (2026-12-18, Termux, Python 3.13.13)

| Check | Command | Result |
|---|---|---|
| Static scan | `grep -rnE '\b(sorry\|admit\|sorryAx)\b' RequestProject/` | **none found** |
| Custom axioms | `grep -rnE '^[[:space:]]*axiom[[:space:]]' RequestProject/` | **none found** |
| Reconciliation | `python3 experiments/reconcile.py --strict` | **PASS** — 57 cells, 0 mismatches, 0 label mismatches |
| Claim map | `python3 experiments/check_claim_map.py` | **PASS** — 48 declarations checked, 0 problems (50 after the drift fixes below) |
| Fast gate | `./scripts/check.sh` | **PASS** (reconcile + claim map + shot frontier) |
| Quick experiments | `python3 experiments/run_all.py --quick` | Completed in 7m30s — **see hazard below** |

Not executed here: `lake build` / `#print axioms` (Mathlib needs x86 + ≥16GB RAM;
Termux/phone cannot build it — README states this). **Update (same day):** the
new CI gate's first run is GREEN — run 50225696804 at commit `ee133f5`
(`lake build` + zero-`sorry` scan + `#print axioms` on 9 headline theorems +
fast checks, 5m33s). Kernel/axiom claims now rest on that on-record CI run.
The shipped `main.pdf` was also recompiled with tectonic on Termux
(19 pages; corrected Qiskit sentence present in extracted text).

## ⚠️ Hazard discovered: `--quick` overwrites the shipped results

`experiments/run_all.py` (including `--quick`) **writes**
`experiments/REPORT.txt` and `experiments/results_v2.json`. A `--quick` run
replaces the full-repetition results (120/200 reps) with reduced-repetition
output (30 reps) and breaks reconciliation with the manuscript. This happened
during the baseline audit and was reverted with `git checkout --`; reconciliation
was re-verified PASS afterwards. Rules from now on:

- never run `run_all.py` (any mode) without committing/stashing first, or
  restore both files from git immediately afterwards;
- the canonical numbers are the committed `results_v2.json` (full run,
  `wall_clock_seconds = 1128.8`).

## Drift inventory (resolved facts vs stale documents)

| Claim | Stale source | Verified current state |
|---|---|---|
| “0 figures included” (G1) | `plan/Q1_ROADMAP.md:22` (baseline 2026-12-10) | **False now** — 6 figures embedded in `main.tex`, files in `experiments/figures/` |
| “§4.7/`(ε,δ)` not carried over” (G1) | `plan/Q1_ROADMAP.md:22,38` | **False now** — `sec:approx` + 3 theorems in `main.tex` |
| “PennyLane/Qiskit/CUDA-Q never executed; benchmark smoke only” | `docs/STATUS.md` Experiments | **Stale** — PennyLane CPU cross-check `2.2e-16` and 8-qubit `cpu8` benchmark ran 2026-12-10 (`analysis/ANALYSIS.md`); Qiskit was **skipped (not installed)**; GPU backends still unexecuted |
| “`(ε,δ)` coupling lemma” is top open item | `docs/STATUS.md` Suggested next step | **Done** — `ApproxMinimax.lean` (`expect_diff_le_coupling`, `vqc_approxDP_two_sided_minimax`) |
| Page count | `STATUS.md` “14 pp” vs `manuscript/README.md` “15 pages” (table) and “17 pages” (history) | **Unresolved internally** — shipped `main.pdf` actually contains **19 pages** (auditor: root `/Pages/Count 19`). Recount after recompiling (see below); until then cite no page count |
| `compendium/compendium.pdf` (59pp), `plan/experiment_plan.pdf` (16pp) | `docs/STATUS.md:69-72` | **Do not exist in tree** — no `compendium/` dir; `plan/` has only `experiment_plan.tex`. Delete or regenerate (Phase 0 follow-up) |
| `PAPER.md` etc. at root | `docs/STATUS.md` written-output list | They live under `docs/` |

## Drift fixes applied in this baseline pass (manuscript text only, numbers unchanged)

Independent read-only audit (`@drift-auditor` role, fresh context) returned 22
findings (D01–D22) plus 6 clean areas; full matrix summarised in
`docs/literature_audit.md`. Fixes applied and re-verified with `./scripts/check.sh`
(PASS, 50 declarations):

- **Qiskit sentence** (`main.tex` §8): now correctly states PennyLane-only
  cross-validation; Qiskit not executed. ⚠️ `manuscript/main.pdf` is **stale**
  (compiled from pre-fix tex) — recompile on a TeX machine before any circulation.
- **Abstract/intro provisos** added: `T≤2εn` (private LB), `T≤4n` (statistical LB),
  `T≤6εn` (approx LB), plateau regime `0<ε≤1/8`, accuracy `G/2`, prob. `≥2/3`.
- **Theorem hypotheses** completed: measurability/probability/`L≥0` (Thm. uc +
  locality/finite/`[0,1]` for Thm. dpgen), `T≥1` (three LB theorems), `Δ≥0` +
  federated floor/`|f|≤1` (shot results), `N≥1` exclusion in the shot-error floor,
  `0<G` (plateau), extra dpgen declarations added to the appendix map.
- **Numerical claims corrected from `results_v2.json`**: self-check
  `5.6e-16 → 6.7e-16`; wall-clock qualified (7 min laptop / 19 min phone);
  “within a factor two” → **factor 2.2** (computed max ratio 2.16 over 32 configs;
  DP-SGD row values added to caption); statistical ratio scoped to range 1.2–1.7;
  drift range `85–95% → 83–95%`; deployment penalty `≤0.003 → ≤0.0033`;
  repetition counts stated for slope Parts B/C (200); all six figures now `\ref`'d
  in text; appendix “cannot silently drift” claim weakened to existence-check wording;
  `manuscript/README.md` paths fixed to `../docs/…`.

Constants verified clean by the auditor against Lean: `3/40`, `1/8`, `1/24`,
`N·log(1+Δ/μ)`, upper-bound terms, and both coupling lemmas match exactly.

## Remaining blockers (not fixable by editing)

1. **Placeholders in `main.tex`** (D01): ~~affiliation/contributions/AI/funding/markers~~
   **mostly done (2026-12-18):** all six authors + Vidyasagar University affiliation
   filled; `[EXPERIMENT REQUIRED]` and all bracketed markers removed from the tex.
   Still open: last author's affiliation (space kept in front matter), individual
   contribution roles, funding statement.
2. **Bibliography** (D02): ~~15 flagged entries~~ **done for flagged entries** —
   batches 1–2 verified all previously flagged entries against arXiv/publisher
   records (0 markers remain); unflagged review-block entries and full-text
   constant comparisons remain a camera-ready check.
3. **Kernel verification on record**: ~~pending~~ **done** — CI run 50225696804 green at `ee133f5`.
4. **Stale PDF**: ~~recompile needed~~ **done** — `main.pdf` recompiled 2026-12-18 (tectonic, 19 pages).
5. **Author-supplied metadata**: names, affiliations, funding, contributions.

## Gate 0 verdict

**PASS with recorded blockers.** Numbers, claim map, and static scans are green
on the frozen commit; textual drift found by audit is fixed in the working tree
(uncommitted). Next: commit this pass under your name, obtain T1/CI kernel build,
then Phase 1 (literature full-text verification) and the N1/N2/N3 paper-first spike.
