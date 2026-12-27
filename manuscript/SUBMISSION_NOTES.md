# Submission notes accompanying `manuscript/main.tex`

Companion to the pre-writing audit in `manuscript/AUDIT.md`. Contains, in order: title candidates;
the three-reviewer audit performed on the draft; claims requiring author verification; missing
experiments and analyses; referee objections and where the manuscript addresses them; suggested
supplementary material; suggested code and data release; the AI-use disclosure; and a final
Quantum-readiness assessment.

---

## 1. Title candidates

All are technically accurate with respect to what is proved. The first is the one used.

1. **The price of privacy in federated variational quantum learning: matching upper and lower bounds
   on excess risk** — states method, problem and the two-sided nature of the result.
2. Excess-risk bounds for federated differentially private variational quantum learning, with
   matching i.i.d. minimax lower bounds.
3. Group privacy under a coupling, and minimax lower bounds for private variational quantum
   learning.
4. How well does privacy-preserving federated quantum learning generalize? A two-sided answer for an
   explicit circuit class.
5. Shots, privacy and accuracy in federated variational quantum learning.

Rejected as unsupported or promotional: anything containing "optimal", "quantum advantage",
"efficient", or "breakthrough".

## 2. Claims requiring author verification

| # | Claim in the manuscript | Why it needs checking |
|---|---|---|
| V1 | All bibliography entries: identifiers, venues, years, author given names. | **Mostly resolved (2026-12-19):** batches 1–4 in `docs/literature_audit.md` verified the load-bearing entries against arXiv/Crossref records and full texts; no `refs.bib` entry still carries `[AUTHOR TO VERIFY]`. Residual given-name spot-checks on non-load-bearing entries remain a camera-ready item. |
| V2 | "Our exact finite-`N` binomial constant is sharper than the Gaussian approximation used by Ju et al.", and analogous deltas against Li et al., Pokharel et al., Aaronson–Rothblum. | Based on abstract-level reading. Requires full-text comparison of constants before the delta is asserted in a camera-ready version. |
| V3 | "To our knowledge, no work in the federated-QML-with-DP line states a population-risk bound." | Search-limited; venues that do not deposit preprints are under-represented. |
| V4 | "The barren-plateau/private-sample-complexity statement is not in the literature." | Adjacent results exist (effective dimension; DP-SGD clipping bias). Phrased as "we are not aware of"; keep it so unless a full search is done. |
| V5 | "Privacy implies generalization is anticipated quantumly by Dasgupta et al." | Identifier and scope must be confirmed; the manuscript's positioning depends on it. |
| V6 | Author list, affiliations, contributions, funding, acknowledgements. | **Resolved in `main.tex` front matter:** two authors (Sarfaraj Khan, Jasmine Sultana), affiliation Vidyasagar University, corresponding-author email, equal-contribution statement, AI-assistance disclosure, and an author-confirmed no-funding / no-competing-interests declaration. |
| V7 | The public repository/DOI for code and data. | **Resolved:** Zenodo archival DOI `10.5281/zenodo.25528349` (concept DOI `10.5281/zenodo.25528348`) is cited in the manuscript; the numerics mirror is `federated-dp-vql-numerics`. |
| V8 | Numbers quoted in Section 8 (tables and fitted exponents). | They are the output of the released scripts and were reproduced bit-identically on re-run in the environment that produced them; the authors should re-run once in the submission environment and confirm. |

## 3. Missing experiments and analyses that would materially strengthen the paper

Ordered by expected impact on a referee.

1. **The intended benchmark, actually executed.** 20 qubits, `T = 40`, `n = 8000`, 100 rounds, 10
   seeds, a non-adversarial task, with mean ± s.d. and the proved error bar from the sizing rules.
   This is the single biggest gap: the current numerics are a calibration study on a hard family.
2. **Improved constants for the upper bound** (chaining/localization instead of a single grid net),
   so that the explicit bound is non-vacuous in a regime that can be simulated. A referee who checks
   the bound numerically at `n ≈ 10³` will find it above the trivial bound.
3. **An `(ε,δ)` version of the coupling lemma** and the corresponding `Ω(√T/(εn))` lower bound.
   Practice uses `(ε,δ)`-DP; the impossibility results currently cover pure DP only.
4. **A single hard instance forcing both rates simultaneously**, turning the union of two families
   into one minimax statement.
5. **Third-party simulator cross-check** (PennyLane and/or Qiskit against the reference simulator,
   including parameter-shift versus finite differences and unbiasedness of the sampled estimator).
   The harness exists; it was not executed.
6. **A DP-SGD baseline run at the same scale as the exponential mechanism on a realistic task**,
   with a shot-based rather than analytic gradient, to test whether the theory's ranking of
   mechanisms survives in practice.
7. **Sensitivity of the conclusions to the ansatz**: repeat the two-sided measurement on at least one
   other architecture to address the representativeness objection.
8. **Hardware execution** of a small instance, if only to demonstrate that the accounting survives
   contact with a device (transpilation, readout error, drift). Optional, but it converts a theory
   paper into a theory-plus-validation paper.

## 4. Referee objections, and where the manuscript answers them

| Objection | Where answered |
|---|---|
| The upper bound recombines a known covering-number rate with a known private-ERM shape. | Introduction ("What is not new"), §2, §10 item 9. The claim is narrowed to the lower bounds, the coupling lemma, the exact quantum constants and the artifact. |
| The explicit bound is numerically vacuous. | §8.1 ("The honest negative"), §10 item 2, and listed as an open problem. |
| Shot noise as privacy is not new. | §2 and §6.1 say so explicitly and narrow the claim to exactness plus the two-sided budget. |
| Free shot privacy is an illusion once you compose. | §8.2 reports exactly this, with the inverted accounting (0.28 shots per release at ε = 1 over 180 releases) and the sample size at which it becomes real. |
| The hard family is hand-picked. | §10 item 3, stated as an unanswered question. |
| Uniform convergence may not describe trained quantum models. | §2, §4.2 (the privacy route avoids capacity), §10 item 1. |
| Lower bounds only for pure ε-DP. | §5 preamble, §10 item 4. |
| Assouad/packing techniques are standard. | §2 and §5 say the techniques are standard; the claim is their realization inside a variational class with a coupling that survives i.i.d. sampling. |
| Only 4 qubits, synthetic data, simulation. | §8 opening paragraph ("Status") and §10 item 8. |
| Formalization is engineering. | Introduction ("Verification") and §9 ("What formalization actually bought"), including a self-correction it produced. |
| No composition theorem for quantum messages. | §6.4 and §10 item 6, citing the known failure. |

## 5. Suggested supplementary material

- **S1.** Full proofs of Theorems 2, 4, 5 and Lemma 3 in human-readable form, cross-referenced to the
  formal statements by name.
- **S2.** The complete map of the formalization (file → contents), and the axiom audit output
  showing that the theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
- **S3.** The full experimental report (all tables for all 32 configurations, all fitted slopes with
  their certified tolerances, all self-checks), i.e. the generated report file.
- **S4.** The privacy-accounting section in full (Rényi, advanced composition, Gaussian calibration,
  subsampling, client-level conversion), which the main text compresses to one paragraph.
- **S5.** The simulation-design derivation (test-set and shot budgets) and the resulting protocol,
  including the argument for analytic expectation values inside the optimizer.
- **S6.** The efficient output-perturbation mechanism (wrapped discrete Laplace, minimizer stability,
  utility) in full.

## 6. Suggested code and data release

Release as a single archived repository with a DOI:

- the Lean 4 development, with `lean-toolchain` and `lake-manifest.json` pinned, and a one-command
  build; state in the README that the build has no `sorry` and no added axioms, and include the
  command that checks this;
- the experiment scripts, which are dependency-free (standard library only) and seeded, with the
  single entry point that regenerates every table;
- the machine-readable results file and the generated report, so a reader can compare without
  re-running;
- the backend-comparison harness and the benchmark script, clearly labelled as not executed at scale
  in the reported study;
- no data set: all data are synthetic and generated by the scripts.

License and archival: `[AUTHOR TO VERIFY]` — Quantum encourages open code and data; choose a
permissive license consistent with institutional policy.

## 7. AI-use disclosure (draft, to be adjusted to the actual use)

> An AI assistant (large language model) was used in the preparation of this work, with the
> following scope: drafting and revising manuscript text; assistance in writing and checking the
> Lean 4 formalization and the Python simulation scripts; and assistance in searching for and
> organizing related work. All formal statements were verified by the Lean 4 kernel; all numerical
> results were produced by the released scripts and re-run for reproducibility; bibliographic
> identifiers were checked against the arXiv and Crossref APIs, with items still requiring
> verification marked as such. The authors have reviewed all content and take full responsibility
> for the scientific correctness and integrity of the manuscript.

## 8. Final "Quantum readiness" assessment

**Summary judgement: promising but not yet ready; one experiment and one theorem short.**

*Strengths.* A genuine two-sided result in a setting where the literature has only one side; a
technical tool (coupling group privacy) that does real work and is reusable; exact constants where
the literature has asymptotics; complete machine-checking with no `sorry` and no added axioms; and
an unusually honest numerical section that reports its own negatives, including one correction of a
previous reading.

*Weaknesses that a Quantum referee will press.* (i) The upper bound is a recombination and the
explicit constants are vacuous at simulable sizes. (ii) The quantum-specific novelty, after the
literature check, is narrower than the volume of material suggests: it is exactness plus the
two-sided shot budget, not the phenomenon. (iii) The numerical study is a 4-qubit synthetic
calibration; the benchmark that would answer "does this matter at scale?" was implemented but not
run. (iv) Lower bounds cover pure `ε`-DP only.

*Minimum changes to make it competitive.*
1. Run the 20-qubit benchmark with seeds and error bars (§3 item 1).
2. Prove the `(ε,δ)` coupling lemma, or state clearly that the pure-DP restriction is intrinsic to
   the method (§3 item 3).
3. Tighten the upper-bound constants, or demonstrate empirically the regime where the bound is
   informative (§3 item 2).
4. Complete the full-text literature verification (§2 items V1–V5).

*If those are not feasible*, the honest alternative is to narrow the paper: present it as a
theory paper about the two-sided minimax rate and the coupling lemma, with the shot budget as a
secondary result and the numerics explicitly labelled as constant calibration, and reduce the
breadth of the accounting and extension sections to supplementary material. That version is smaller
but more defensible, and is what the current evidence supports.
