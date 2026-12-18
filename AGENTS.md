# Research-engineering rules for this repository (adapted MIT protocol)

This repo predates the protocol: its layout is `RequestProject/QML/` (Lean),
`manuscript/` (paper), `experiments/` (Python), `docs/`. **Do not restructure it
into `formal/`/`paper/`** — the rules below map onto the existing layout.

## Trusted Computing Base (TCB)

The TCB is: (1) the Lean 4 kernel, (2) the mathematical definitions in
`RequestProject/QML/*.lean` as reviewed against anchor literature, and
(3) the claim map in `docs/VERIFICATION.md` + Appendix table in
`manuscript/main.tex`. Proof scripts are untrusted; the kernel checks them.
NEVER edit a definition to make a proof easier without logging Case A/B in
`docs/literature_audit.md` and human sign-off.

## Roles (separate contexts; auditor never shares the author's context)

- **lit-architect** — literature alignment, notation/convention reconciliation
  (log base, inner-product linearity, normalization), mapping tables. Read-mostly.
- **lean-prover** — proof scripts under locked definitions; structured `calc`/`have`
  milestones over fragile tactic dumps. Smallest unresolved lemma → isolated subgoal.
- **deformalizer** — Lean → journal LaTeX: no `Fin n`, typeclasses, coercions or
  tactic names in `manuscript/main.tex` body; 2–3 sentence Proof Idea per theorem;
  1-to-1 paper↔Lean mapping maintained.
- **drift-auditor** — read-only, fresh context, different model family where
  possible: quantifier order, `<` vs `≤`, hidden hypotheses, numeric claims vs
  `results_v2.json`/`analysis/`. Output = discrepancy matrix. No sign-off, no submit.

## Verification standards

1. Zero `sorry`/`admit`/`sorryAx`/custom `axiom` in completed work.
2. `#print axioms` on flagship theorems ⇒ only
   `[propext, Classical.choice, Quot.sound]`.
3. Every flagship theorem needs a non-vacuity witness or a proved numeric
   instance, plus stated regime of validity.
4. Before committing manuscript/docs changes: `./scripts/check.sh` must pass
   (reconcile 57 cells, claim map, shot frontier).
5. **Hazard:** `experiments/run_all.py` (any mode) overwrites
   `experiments/REPORT.txt` + `experiments/results_v2.json`. Restore from git
   after any `--quick` run; canonical numbers are the committed full-run JSON.

## Compute tiers (honest labelling — never claim a check you did not run)

- **T0 Termux/Android:** git, grep audits, stdlib Python experiments (full run
  ≈19 min on a phone), manuscript editing, literature work. **Cannot** `lake build`.
- **T1 x86 Linux ≥16GB RAM:** `lake build`, axiom audit, TeX compile.
- **T2 GPU:** paper-scale benchmark (20q) only, per `docs/NVIDIA_STACK.md`.
- CI (`.github/workflows/verify.yml`) is the T1 substitute until a local T1 exists;
  a claim is “verified” only with a green build log on record.

## Publication standards

- Novelty claims follow the concede-first table in `docs/BASELINE.md` /
  `docs/literature_audit.md`; forbidden unproved words: *optimal*, *efficient*,
  *quantum advantage*.
- AI assistance disclosed per venue rules; LLMs are never authors; humans own
  specifications, literature validation, and final text.
- Frozen baseline: `docs/BASELINE.md`. Superseded docs (`docs/STATUS.md`,
  `plan/Q1_ROADMAP.md`) must not be cited over it without checking its drift table.
