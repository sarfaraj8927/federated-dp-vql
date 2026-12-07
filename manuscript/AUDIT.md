# Pre-writing audit: reconstructing the scientific story

This document is the audit that precedes the manuscript (`manuscript/main.tex`). It records what
the supplied material does and does not establish, before any prose was written. Sections A–I
follow the requested workflow. Everything here is derived from the project's own sources
(`PAPER.md`, `RELATED_WORK.md`, `EXPERIMENTS.md`, `SIMULATION_PLAN.md`, `NVIDIA_STACK.md`, the Lean
development in `RequestProject/QML/`, and the scripts and result files in `experiments/`). No
result, number or citation appears here that is not in those sources.

---

## A. Scientific thesis (one paragraph)

For federated, differentially private training of a variational quantum circuit with `T` trainable
gates on `n` pooled records, the excess population risk of the released model is governed by two
additive effects — a statistical term of order `√(T/n)` and a privacy term of order `T/(εn)` — and
both are *unavoidable*: inside a single explicit variational hypothesis class, and in the genuine
i.i.d. minimax setting, every `ε`-differentially private learner suffers at least `T/(8εn)` excess
population risk, every learner whatsoever suffers at least `(3/40)√(T/n)`, and a concrete
`ε`-DP mechanism (exponential-mechanism private ERM over a grid net of the parameter cube) attains
`Õ(√(T/n)) + Õ(T/(εn))` with no convexity assumption on the training landscape. The technical
enabler of the private lower bound is a *coupling form of group privacy*, which replaces the vacuous
worst-case factor `e^{nε}` by `Mε` times the expected Hamming distance between coupled samples. Two
further results are specific to quantum devices: finite-shot measurement is itself an exactly
quantifiable DP mechanism whose shot count enters one population-risk inequality twice, with
opposite signs; and because the parameter-shift gradient's per-record sensitivity is set by the
observable norm rather than by the gradient magnitude, a vanishing-gradient regime forces a private
sample size that scales inversely with the gradient size. Every theorem in the development is
machine-checked in Lean 4 with no `sorry` and no added axioms.

## B. Central research question

*Given `m` parties that each privatize their own block of a pooled i.i.d. sample, and a variational
quantum model with `T` trainable gates, what is the minimax excess population risk of the released
model as a function of `T`, `n` and the privacy budget `ε` — and is that rate attained?*

## C. Main novelty claim

The two-sided, non-asymptotic characterisation `Θ̃(√(T/n)) + Θ̃(T/(εn))` of private federated VQC
learning **inside one explicit variational hypothesis class and in the i.i.d. minimax setting**,
together with the coupling form of group privacy that makes the i.i.d. private lower bound
possible, and a machine-checked proof of every statement. Prior VQC generalization theory bounds
capacity but does not price privacy; prior private-learning theory prices privacy but has no
quantum structure; prior federated-QML-with-DP work is, per the literature survey in
`RELATED_WORK.md`, empirical and states no population-risk bound.

## D. Precise contributions

1. **Coupling group privacy (technical tool).** For any `ε`-DP mechanism `A` on a finite alphabet,
   any `[0,M]`-valued test function `f`, and any coupling `C` of two sample distributions with
   readings `X, Y`,
   `E_C E_{A(X)} f − E_C E_{A(Y)} f ≤ M ε E_C[Hamming(X,Y)]`,
   via the pointwise total-variation form `M(1 − e^{−kε})` of group privacy
   (`QML.DP.IsDP.expect_diff_le_of_diffCount`, `QML.DP.IsDP.expect_diff_le_coupling`). Stated for
   pure `ε`-DP only.
2. **i.i.d. private minimax lower bound inside a variational class.** For the hard family
   `hardDist T γ w` (uniform gate index; label agreeing with a hidden bit with probability
   `(1+γ)/2`) realized in the closed-form circuit of `QubitModel.lean`: every `ε`-DP mechanism and
   every decoding admits a hidden pattern with excess population risk `≥ (γ/2)(1 − εnγ/T)`, hence
   `≥ T/(8εn)` at `γ = T/(2εn)` (`QML.vqc_private_iid_minimax`, `..._explicit`).
3. **i.i.d. statistical minimax lower bound in the same family.** Exact `χ²` moment
   `1 + 4γ²/(T(1−γ²))` per record, tensorization, Assouad: excess population risk `≥ (3/40)√(T/n)`
   for *every* learner (`QML.vqc_statistical_iid_minimax_explicit`).
4. **Matching upper bound, mechanism-agnostic.** (i) A uniform-convergence bound over the parameter
   cube that applies to the output of an arbitrary privatized multi-party protocol
   (`QML.federated_vqc_generalization`); (ii) exactly `1/n` empirical-risk sensitivity and exact
   `ε`-DP of grid exponential-mechanism ERM; (iii) the end-to-end excess-risk theorem
   `QML.federated_private_excess_risk` with explicit constants and no convexity assumption; (iv) a
   runnable `O(T)` output-perturbation alternative under a quadratic-growth condition
   (`EfficientMechanism.lean`).
5. **Quantum-specific: the shot budget.** Releasing a raw `N`-shot count of an observable whose
   single-shot probability lies in `[μ,1−μ]` and moves by at most `Δ` between neighbours is exactly
   `N log(1+Δ/μ)`-DP; the federated estimator has sensitivity exactly `Δ = 1/n`; hence `N ≤ εμn`
   shots need no artificial noise. The same `N` bounds the estimation error of the risk the
   experimenter measures, giving a single inequality
   `population risk ≤ measured shot risk + t + gap` with probability `≥ 1 − 2e^{−2nNt²}`
   (`QML.shots_privacy_accuracy_budget`).
6. **Quantum-specific: a trainability/privacy obstruction.** Parameter-shift sensitivity is `4‖O‖/n`
   per record, independent of gradient magnitude; an `ε`-DP mechanism that must resolve a signal of
   size `G` to relative accuracy `1/2` requires `n ≥ 1/(8εG)`
   (`QML.DP.barren_plateau_private_sample_complexity`).
7. **Artifact.** ~40 Lean 4 files; no `sorry`, no added axioms; numerical instances proved rather
   than evaluated; a dependency-free reproduction of the numerical programme.

## E. State-of-the-art positioning (from `RELATED_WORK.md`)

| Line of work | Strongest representatives | What remains open, and what we add |
|---|---|---|
| VQC generalization | Caro et al. 2022 (`√(T/N)` from covering numbers); Abbas et al. 2021 (effective dimension); Bu et al. 2021–22; Gil-Fuster et al. 2024 (memorization warning) | Capacity is priced, privacy is not, and no lower bound for the same class. We reuse the covering-number rate (theirs, not ours) and add the privacy term and both matching lower bounds. |
| Classical private ERM / private minimax | CMS 2011; BST 2014; Bun–Ullman–Vadhan 2014; Steinke–Ullman 2015 | The `Õ(√(T/n)) + Õ(T/(εn))` shape is classical. We instantiate it in a quantum model class with explicit constants and prove matching i.i.d. minimax lower bounds *inside that class*. |
| Quantum DP / noise as privacy | Zhou–Ying 2017; Aaronson–Rothblum 2019; Hirche et al. 2022; Angrisani–Kashefi; Ju et al. 2023; Li et al. 2023; Pokharel et al. 2025; Sedrakyan et al. | "Shot noise gives privacy" is **not new**. We add the exact finite-`N` binomial constant (no Gaussian approximation), the exact federated `1/n` sensitivity, and the two-sided shots–privacy–accuracy inequality. |
| Privacy ⇒ generalization | Dwork et al. 2015 (classical); Dasgupta et al. (quantum) | **Not new**; ours is the classical-output special case, machine-checked, in federated form. |
| Federated QML + DP | Chen–Yoo 2021; Watkins et al. 2021; Rofougaran et al. 2023; Li et al. 2023 | Empirical; no population-risk bound. This is the hole the paper targets. |
| Machine-checked DP / learning theory | SampCert (Lean, verified samplers); AI4SLT (Lean empirical processes); Barthe et al. (couplings in EasyCrypt) | Mechanized DP and mechanized SLT exist separately; the quantum learning-theory mechanization is what is new, and is complementary to verified samplers. |

## F. Proposed manuscript structure

Title / Abstract / 1 Introduction (incl. contributions) / 2 Related work and positioning /
3 Setting, threat model and preliminaries / 4 Upper bounds (capacity; privacy⇒generalization;
end-to-end theorem; efficient mechanism; removing idealizations) / 5 Lower bounds (coupling group
privacy; i.i.d. private minimax; i.i.d. statistical minimax; fixed-design and local-model variants)
/ 6 Quantum-specific results (shot noise; shot budget; parameter shift and the plateau obstruction;
quantum messages) / 7 Privacy accounting / 8 Numerical study / 9 Discussion / 10 Limitations /
11 Conclusion / Author contributions and AI disclosure / Data and code availability / References.

Rationale for deviations from the default template: "Comparison with existing methods" is folded
into §2 and §8 because the comparison is partly with prior *theory* (no baseline to run) and partly
with alternative *mechanisms* (which are run, in §8).

## G. Required missing information

Marked in the manuscript with explicit placeholders.

1. `[AUTHOR TO VERIFY]` — author list, affiliations, ORCID, corresponding author, funding,
   acknowledgements. None are present in the supplied material; none were invented.
2. `[AUTHOR TO VERIFY]` — the bibliography is transcribed from `RELATED_WORK.md`, which records
   arXiv identifiers as returned by the arXiv/Crossref APIs at the time of that search, from
   abstracts rather than full texts in several cases. Identifiers, venues and years must be checked
   against the published records before submission, and the load-bearing comparisons (Aaronson–
   Rothblum; Ju et al.; Li et al.; Pokharel et al.; Sedrakyan et al.; Dasgupta et al.; Caro et al.)
   require full-text reading to confirm the delta claimed here.
3. `[CODE/DATA RELEASE REQUIRED]` — a public URL (repository, Zenodo DOI) for the Lean development
   and the experiment scripts; the manuscript states what must be released.
4. `[EXPERIMENT REQUIRED]` — the 20-qubit, `T = 40`, `n = 8000`, 100-round, 10-seed "paper" preset
   of the non-adversarial benchmark is implemented but has only been executed at smoke scale
   (4 qubits, 240 points, 3 seeds) on CPU. No claim is made from it.
5. `[EXPERIMENT REQUIRED]` — no hardware execution and no cross-checked third-party simulator run
   (the PennyLane/Qiskit backends in `experiments/backends.py` were not executed in the environment
   that produced the reported numbers; `compare_backends.py` is the script that would certify them).
6. `[FIGURE PRODUCTION REQUIRED]` — all results exist as tables and machine-readable JSON; no
   plotting library was available, so the manuscript specifies figures rather than embedding them.

## H. Anticipated referee objections

1. *"The upper bound is a known covering-number rate plus a known private-ERM rate."* Correct, and
   said so in the manuscript. The defensible claims are the matching lower bounds inside the same
   class, the coupling lemma, and the quantum-specific §6.
2. *"The explicit upper bound is numerically vacuous."* True at the simulated sample sizes: at
   `T = 8, n = 2000, m = n, δ = 0.05` it evaluates to 0.4–1.8 against a trivial bound of 1/2 for a
   `[0,1]` loss. It is non-vacuous at `T = 10, n = 10⁶` (proved: total overhead `≤ 1/20`). Stated
   explicitly, with the constant-improvement problem left open.
3. *"Shot noise as privacy is not new."* Agreed; the manuscript says so and narrows the claim to
   exactness and the two-sided budget, and reports the honest negative that free shot privacy is a
   per-release statement destroyed by composition at small `n`.
4. *"The hard family is a hand-picked architecture."* True. It is a legitimate member of the class
   the upper bounds cover, but representativeness is not established.
5. *"Uniform convergence may not describe trained quantum models"* (Gil-Fuster et al.). Conceded;
   the privacy-based generalization bound does not go through capacity and is unaffected.
6. *"Lower bounds are for pure `ε`-DP; practice uses `(ε,δ)`."* True; the `(ε,δ)` fingerprinting
   analogue is not formalized and is listed as open.
7. *"4 qubits, synthetic data, simulation only."* True; the numerics are calibration of constants,
   not evidence about hardware-scale training.
8. *"Formalization is engineering, not science."* Addressed by treating the artifact as a
   reproducibility instrument, not as the contribution, and by noting a correction the formal/
   numerical discipline actually produced (the earlier "shot bound is loose by 2–5×" reading was an
   artifact of evaluating at `p = 1/2`).

## I. Quantum suitability assessment

- **Technical significance.** Moderate-to-high. The i.i.d. private minimax bound inside a
  variational class, with the coupling lemma, is a real theorem with a real obstacle removed.
- **Conceptual significance.** Moderate. The reframing of federated QML privacy as a two-sided
  excess-risk question, and the shots-appear-twice inequality, are the conceptual content.
- **State-of-the-art improvement.** Clear on the lower-bound side and on the exactness of the
  shot-noise constants; modest on the upper-bound side, which recombines known ingredients.
- **Reproducibility.** High for the theory (machine-checked, no `sorry`, no added axioms) and for
  the numerics (dependency-free, deterministic, bit-identical re-run), conditional on a public
  release.
- **Clarity.** The main risk is size: the development covers far more than the core result. The
  manuscript foregrounds the two-sided rate and the shot budget and demotes the rest to a survey
  section and appendices.
- **Major risks.** (i) An editor may read the upper bound as incremental; (ii) the quantum-specific
  novelty is narrower than the volume of material suggests; (iii) numerics are small-scale and
  simulator-only; (iv) the citation base needs full-text verification.

**Honest verdict.** As it stands, the work is a *solid but borderline* Quantum submission: the
theory is genuine and verified, but the empirical component is a calibration study rather than
evidence at a relevant scale, and part of the quantum-specific material is anticipated in the
literature. What would move it clearly above the bar: (a) an `(ε,δ)` version of the coupling lemma
and the corresponding `Ω(√T/(εn))` bound, (b) a single hard instance forcing both rates
simultaneously, (c) improved constants making the explicit upper bound non-vacuous in the regime
simulated, (d) the 20-qubit benchmark actually executed with seeds and error bars, and (e) at least
one third-party-simulator cross-check. These are listed in the manuscript's limitations and in
`manuscript/SUBMISSION_NOTES.md`.
