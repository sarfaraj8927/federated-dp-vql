# How to write this paper

A practical guide for `manuscript/main.tex`, written against its current content.
It covers: the structure (already standard), how to present theorems conventionally,
how to write related work, and a concrete to-do list.

---

## 1. Structure: you already have the normal shape

A theory paper in quantum information / ML has five parts. Yours maps like this:

| Part | What it does | Your sections |
|---|---|---|
| 1. Introduction | problem, result in one paragraph, why it matters | `Introduction` |
| 2. Positioning | where you sit in the literature | `Related work and positioning` |
| 3. Setting | definitions, threat model | `Setting and threat model` |
| 4. Results | upper bounds, lower bounds, special results | `Upper bounds`, `Lower bounds`, `Quantum-specific results`, `Privacy accounting` |
| 5. Evidence & discussion | experiments, limitations, conclusion | `Numerical study`, `Discussion`, `Limitations`, `Conclusion` |

Nothing is structurally wrong. Do not reorganize. The fixes below are about *density and
convention*, not order.

## 2. Theorems: mathematical statement first, Lean second

**The rule:** a theorem in a paper is a mathematical statement that a human can read and
refute on its own. The Lean name is *evidence that it is checked*, not part of the statement.

**What you do now** (fine for a formalization report, unusual for a physics/ML journal):

```latex
\begin{theorem}[\lean{QML.federated\_vqc\_generalization}]
\label{thm:uc}
Let $\ell$ be $[0,1]$-valued and $L$-Lipschitz in $\theta$ (in $\ell^1$), ...
\end{theorem}
```

**What a referee expects instead:**

```latex
\begin{theorem}[Uniform convergence over the parameter cube]
\label{thm:uc}
Let $\ell$ be $[0,1]$-valued and $L$-Lipschitz in $\theta$ (in $\ell^1$), ...
\end{theorem}
\begin{proof}[Proof sketch]
Hoeffding plus a union bound over a $(2m+1)^T$-point net of $\paramCube$ ...
A complete proof is machine-checked in Lean~4 (\texttt{QML.federated\_vqc\_generalization},
module \texttt{UniformConvergence.lean}); see Appendix~\ref{app:formal}.
\end{proof}
```

Rules of thumb:

1. **Theorem header**: a short English description, or nothing. Never a Lean name.
2. **Proof sketch**: 2-6 sentences with the main idea ("Hoeffding + union bound over the net +
   Lipschitz"). The full proof goes to the appendix or is delegated to the formalization.
3. **Lean reference**: one sentence at the end of the proof sketch, or a footnote, or a row in
   the appendix table. Not after every noun.
4. **Inline `\lean{...}`**: keep at most one per subsection, only where you make a claim
   *about* the formalization (e.g. "we prove the exact Rademacher MGF"). Delete the rest; they
   are already in `docs/VERIFICATION.md`.
5. **Appendix "Formal verification"**: a table `Theorem number | Lean declaration | Module`.
   This is where the mapping belongs. You already have the data in `docs/VERIFICATION.md`.

Why: a reader skimming the PDF must be able to state your result to a colleague without
opening a Lean file. Right now, the theorem headers read like file names.

## 3. How much proof in the paper?

For a Q1 theory paper: the main theorems get a proof sketch (half a page max), lemmas get one
line, and full proofs go to an appendix (or are delegated to the formal development, which is
exactly what a machine-checked paper can do: "the complete proof is checked, see ...").

Suggested split for yours:

- `thm:uc`, `thm:upper`, the coupling lemma, the private minimax theorem: sketch + Lean pointer.
- Everything else: one-sentence idea + appendix/Lean pointer.
- Appendix A: full proofs that matter for reading. Appendix B: the Lean map.

## 4. Related work: position, don't enumerate

**The rule:** every paragraph answers "what does that line of work do, and what is the gap I
fill that it does not?" A list of citations is not related work.

**Technique** (works for any length):

1. **Bucket by claim, not by paper.** 3-5 buckets, e.g. for yours:
   (a) generalization of VQAs, (b) DP quantum learning / privacy, (c) private classical ERM
   and minimax theory, (d) federated QML, (e) mechanized mathematics.
2. **Each bucket, three sentences:**
   - what the line does: "A line of work bounds the generalization error of variational
     quantum models by parameter-count arguments [cite, cite]."
   - the closest works: "The closest are X, who prove ... for ...; and Y, who ..."
   - your delta: "We differ in that ... (two-sided, same class, exact constants)."
3. **Cite in the introduction too**, but with positioning, not review: "X proved A; we prove
   A and the matching B."
4. **Never claim "first" unhedged.** Write "to our knowledge" unless a search proves it.
5. **Every load-bearing citation gets verified against the full text** (your
   `SUBMISSION_NOTES.md` already flags the ones that were read from abstracts only).

An anti-pattern from your own manuscript: a paragraph that lists five works with one clause
each ("A did x [1]. B did y [2]. C did z [3].") tells a referee you read the abstracts. The
fix is to group them under one claim and say what the group leaves open.

## 5. The abstract and the introduction

Abstract formula (4 sentences, no more):

1. one sentence: the setting ("Federated training of variational quantum circuits under
   differential privacy").
2. one sentence: the main result with the rate ("we prove excess risk is
   $\tilde O(\sqrt{T/n}) + \tilde O(T/(\varepsilon n))$, and matching lower bounds in the
   same class").
3. one sentence: the distinguishing ingredient ("the bounds hold for every $\varepsilon$-DP
   protocol without convexity, with exact shot-noise constants, machine-checked in Lean").
4. one sentence: scope ("validated in simulation at 8 qubits; hardware is future work").

The introduction is the same story in 1.5 pages: problem -> why hard -> what you prove
(theorem numbers) -> how it differs from prior work -> what you do NOT prove (one sentence,
it earns trust).

## 6. Your concrete to-do list

In order:

1. **Theorem headers**: remove `[\lean{...}]` from every `\begin{theorem}` /
   `\begin{lemma}`; replace with a short description or nothing.
2. **Proof sketches**: for the 5 main theorems, one paragraph each, ending with "machine-checked:
   `QML....` (Module.lean)".
3. **Inline Lean references**: thin them out by ~80%; keep the ones that are claims about the
   formalization.
4. **Appendix**: add "Formal verification" with the theorem-to-Lean table from
   `docs/VERIFICATION.md`.
5. **Related work**: rewrite in 5 buckets x 3 sentences (section 4 above).
6. **Abstract**: 4 sentences by the formula.
7. **Figures**: include `experiments/figures/fig1-4` where the numerical study discusses them.
8. **Placeholders**: author, affiliation, funding, data availability.
9. **Compile check**: `tectonic main.tex` (not installed on the current machine).

## 7. Workflow that prevents confusion

- Outline first (sections -> claims -> theorem numbers), then write.
- Keep a one-page "claims sheet": every sentence in the abstract must be a theorem or a table.
- Write the introduction and abstract LAST.
- Read each section aloud once: where you stumble, a referee will.
- Every change: `python experiments/reconcile.py --strict` and `check_claim_map.py`.
