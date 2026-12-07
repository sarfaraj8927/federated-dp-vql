# Is the research conference-ready? An assessment of where it stands (2026-09-26)

This assessment covers the project as it currently stands: the Lean development in
`RequestProject/QML/`, the manuscript in `manuscript/`, and the numerical results in
`experiments/`. No results were changed for this assessment. I re-checked that the project has no
`sorry`/`admit` and no `axiom` declarations, and I re-read the exact statements of the three
headline theorems (`federated_private_excess_risk`, `vqc_private_iid_minimax_explicit`,
`vqc_statistical_iid_minimax_explicit`) so that what follows describes what is actually proved.

## Short answer

**Yes, it could go to a conference, but which venue it goes to, and how it is framed, decide
whether it gets in.** As it stands it is a good fit for quantum-ML and quantum-computing venues
and for privacy or formal-methods venues. It is **not yet** competitive at a top general ML
conference (NeurIPS/ICML/ICLR/COLT) or at QIP. The reason is not a flaw in the proofs. Most of the
rate is already known from classical theory, and the empirical part is small.

## What reviewers will see as strengths

1. **A two-sided result.** The upper bound (`Õ(√(T/n)) + Õ(T/(εn))`) comes with matching lower
   bounds (`≥ T/(8εn)` for every ε-DP learner, `≥ (3/40)√(T/n)` for every learner). All of them sit
   in the same explicitly defined variational family and hold in the i.i.d. minimax setting. Prior
   federated-QML-with-DP work, as surveyed in `RELATED_WORK.md`, is empirical.
2. **The coupling form of group privacy.** It replaces the vacuous `e^{nε}` factor with
   `Mε·E[Hamming]` and is the technical step that makes the i.i.d. private lower bound work. This
   is the most reusable idea in the project.
3. **Quantum-specific statements with exact constants.** An exact finite-shot DP constant
   `N·log(1+Δ/μ)` with no Gaussian approximation. A single inequality in which the shot count
   appears twice, with opposite signs. The private-sample-complexity form of the barren-plateau
   obstruction, `n ≥ 1/(8εG)`.
4. **Full machine-checked verification.** 44 Lean modules, no `sorry`, standard axioms only. At
   quantum/ML venues this is unusual, and it is a credible answer to "are the proofs right?".

## What reviewers will see as weaknesses (in rough order of severity)

1. **The rate has a classical shape.** `√(T/n) + T/(εn)` is the textbook private-ERM rate for a
   `T`-parameter class. The upper bound combines known ingredients: the covering-number rate of
   Caro et al. and the exponential mechanism. The manuscript already says this openly. An ML
   referee will still ask what is *quantum* about the main theorem. In the hard family used for the
   lower bounds, the circuit's output has a closed form, so it effectively behaves like a classical
   model.
2. **The lower bounds are for pure ε-DP only.** Practical DP training (DP-SGD) uses (ε,δ)-DP, and
   there the privacy rate is known classically to be about `√T/(εn)`, not `T/(εn)`. So the headline
   Θ̃ statement does not describe the regime practitioners actually use. The (ε,δ) coupling lemma
   and fingerprinting lower bound are not yet formalised.
3. **No single instance forces both rates at once.** The two lower bounds use different
   parameters of the same family. The additive `Θ̃(…) + Θ̃(…)` is therefore established term by
   term, which is a standard and acceptable reading. It should be stated that way.
4. **The algorithm that meets the bound is inefficient.** It is the exponential mechanism over a
   grid of size `(2m+1)^T`. The efficient output-perturbation variant needs a quadratic-growth
   assumption. The noisy-gradient analysis proves convergence to stationarity, not the optimal
   excess-risk rate.
5. **"Federated" plays a thin role.** The rates depend on the pooled `n`. The multi-party
   structure mostly shows up as "each party privatises its own block". The one genuinely federated
   result is the local-versus-central separation. It should be given more prominence or the word
   "federated" toned down.
6. **The empirical evidence is small.** 4 qubits, synthetic data, a dependency-free simulator
   only. The 20-qubit benchmark has been implemented but has not been run. No third-party simulator
   cross-check has been run. No figures have been made. At simulable sample sizes the explicit upper
   bound is numerically vacuous. The fitted private-rate exponent (`1.153 ± 0.045` against the
   predicted 1) is slightly off. These are numerical results; they are not machine-checked.
7. **The privacy-implies-generalization bound `e^ε − 1` is weak** (vacuous once `ε ≳ 0.7`), and
   it is known in the literature. It should be presented as a remark, not a contribution.
8. **The bibliography still has to be checked** against the published full texts, especially the
   closest prior work on shot noise as privacy and on quantum privacy implying generalization
   (see `manuscript/SUBMISSION_NOTES.md`).

## Venue fit, as the work stands now

| Venue type | Fit now | Comment |
|---|---|---|
| Quantum ML conferences/workshops (e.g. QTML) | **Good** | The audience values rigorous QML generalization and privacy theory. Framing it as "first two-sided population-risk characterisation for private (federated) VQC training" works well here. |
| Broad quantum-computing conferences (e.g. IEEE Quantum Week / QCE) | **Good** | Fits theory-plus-numerics papers. The hardware plan and shot budget are relevant. |
| Quantum-information theory conferences (TQC; QIP) | TQC: possible; QIP: unlikely | QIP wants a new quantum-information idea. The core rate is classical in shape. |
| Privacy-theory workshops (e.g. TPDP) | **Good** (usually non-archival) | The coupling group-privacy lemma and the exact shot-noise constant are the selling points. Low risk, and useful feedback. |
| ML workshops at NeurIPS/ICML (quantum ML, privacy) | **Good** | Reasonable first public version. |
| Main track of NeurIPS/ICML/ICLR/AISTATS | Weak now | Needs weaknesses 1, 2, 4 and 6 fixed (see below). |
| COLT | Unlikely | The rate techniques are standard there. |
| Formal-methods venues (ITP, CPP) | **Good, as a separate paper** | "Mechanising differential privacy, private minimax lower bounds and quantum learning theory in Lean/Mathlib" is a real contribution for that community, independent of the novelty question in item 1. |

Check each venue's current call for papers for deadlines, page limits and whether it is archival.
I have not verified any dates.

## What would move it up a tier (in priority order)

1. **An (ε,δ) lower bound**: the coupling lemma for (ε,δ)-DP plus a fingerprinting-style
   `Ω(√T/(εn))` bound, matched by an (ε,δ) upper bound such as DP-SGD or Gaussian output
   perturbation. This fixes the largest mismatch with practice and is what an ML reviewer would ask
   for first.
2. **A genuinely quantum separation or dependence.** For example, a lower bound where the hard
   instance needs entangling structure, or a result where the light cone or the observable norm
   enters the rate in a way a classical `T`-parameter model cannot reproduce. This answers "what is
   quantum here?".
3. **Run the benchmark that is already implemented**: 20 qubits, real or standard data, 10 seeds,
   error bars, a PennyLane/Qiskit cross-check and figures. Report where the bound is and is not
   informative.
4. **An efficient algorithm with the optimal rate**, or at least noisy gradient descent with an
   excess-risk guarantee under a stated landscape condition such as PL.
5. **Tighten the framing**: lead with the lower bounds, the coupling lemma and the shot budget.
   Move the survey-like parts (the privacy calculus, readout error, the hardware plan) to an
   appendix or a companion paper.

## Recommended plan

- **Now:** submit a condensed version (the two-sided rate, the coupling lemma, the shot budget) to
  a quantum-ML venue or workshop. In parallel, write the Lean development up as a formalization
  paper for an ITP/CPP-type venue. The two papers barely overlap in audience.
- **Next 2–4 months:** items 1 and 3 above. With those done, a main-track ML or QCE/TQC submission
  becomes credible.
- **Before any submission:** check every citation against its full text, fill in the author and
  code-release placeholders, and produce the figures.

## Bottom line

The mathematics is sound and fully verified, and the question is timely. The contribution a
reviewer will credit is mostly the matching lower bounds, the coupling lemma and the exact
shot-noise accounting, not the upper-bound rate itself. At quantum-ML, quantum-computing,
privacy-workshop and formal-methods venues it has real potential now. For a top ML or QIP-level
venue it needs the (ε,δ) extension, a clearly quantum ingredient in the main theorem, and
experiments at scale.
