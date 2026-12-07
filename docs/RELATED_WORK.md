# Related work and positioning

*This document was written to close gap #1 of the review ("no literature review and no
citations").  Every entry below was located by searching the arXiv API and Crossref during the
preparation of this revision; titles, author lists, dates and identifiers are as returned by those
services.  Where a journal reference is given it is the one recorded in the arXiv metadata.  We
have read abstracts, not always full texts; claims about the precise technical content of a cited
paper are therefore stated at abstract level and hedged where appropriate.*

The short version: **the "privacy ⇒ generalization" mechanism and "measurement noise gives privacy
for free" phenomenon both already exist in the literature, in classical and in quantum form.**  The
paper's novelty claims have been rewritten accordingly (see `PAPER.md` §8 and §9).  What survives
as new is narrower and, we think, more defensible: exact non-asymptotic constants for the
*federated* quantum estimator, the coupling of shot budget, privacy budget and statistical
accuracy in a single risk bound, the two-sided rate story realized inside one variational model
class, and full machine-checking of every statement.

---

## 1. Classical differential privacy: the toolbox we use

| Result we use | Prior source |
|---|---|
| Post-processing, basic composition, group privacy, Laplace/exponential mechanism | Dwork & Roth, *The Algorithmic Foundations of Differential Privacy*, FnTTCS 2014; McSherry & Talwar, *Mechanism design via differential privacy*, FOCS 2007 |
| Rényi DP and the moments accountant | Mironov, *Rényi Differential Privacy*, arXiv:1702.07476; Abadi et al., *Deep Learning with Differential Privacy*, arXiv:1607.00133 |
| Concentrated / zero-concentrated DP and RDP→(ε,δ) conversion | Dwork & Rothblum, arXiv:1603.01887; Bun & Steinke, arXiv:1605.02065 |
| Private ERM, output and objective perturbation | Chaudhuri, Monteleoni & Sarwate, arXiv:0912.0071 (JMLR 2011); Bassily, Smith & Thakurta, arXiv:1405.7085; Talwar, Thakurta & Zhang, arXiv:1411.5417; Lowy & Razaviyayn, arXiv:2102.04704 |
| Privacy amplification by subsampling | Kasiviswanathan, Lee, Nissim, Raskhodnikova & Smith, arXiv:0803.0924; Balle, Barthe & Gaboardi, arXiv:1807.01647; Steinke, arXiv:2210.00597 |
| Amplification by shuffling | Erlingsson, Feldman, Mironov, Raghunathan, Talwar & Thakurta, arXiv:1811.12469; Feldman, McMillan & Talwar, arXiv:2012.12803 |
| Privacy implies generalization / adaptive data analysis | Dwork, Feldman, Hardt, Pitassi, Reingold & Roth, arXiv:1411.2664 |
| Lower bounds: packing, fingerprinting, price of approximate DP | Bun, Ullman & Vadhan, arXiv:1311.3158; Steinke & Ullman, arXiv:1501.06095; Kamath, Mouzakis & Singhal, arXiv:2205.08532 |

**Consequence for our claims.**  Nothing in `Privacy.lean`, `Composition.lean`, `ApproxDP.lean`,
`RenyiDP.lean`, `ExpMech.lean`, `LowerBounds.lean` is new as mathematics.  These files are a
verified re-derivation of standard material, needed because they are the substrate of the
quantum-specific statements.  `PAPER.md` now says so explicitly.

In particular the theorem `DP.dp_expected_generalization_le` (expected generalization gap
`≤ e^ε − 1`) is the folklore "privacy implies on-average generalization" argument, essentially
Dwork et al. (arXiv:1411.2664, and the monotonicity/resampling arguments in the follow-up
literature).  We claim only the formalization, and the extension to `(ε,δ)` (gap `≤ e^ε − 1 + δ`)
in `ApproxDP.lean`, which is also folklore.

## 2. Federated learning: threat model and heterogeneity

* Kairouz, McMahan et al., *Advances and Open Problems in Federated Learning*, arXiv:1912.04977 —
  the standard reference for the client-level threat model that reviewers expect.
* McMahan, Ramage, Talwar & Zhang, *Learning Differentially Private Recurrent Language Models*,
  arXiv:1710.06963 — client-level ("user-level") DP-FedAvg.
* Geyer, Klein & Nabi, arXiv:1712.07557 — client-level DP in FL.
* Zhang, Chen, Hong & Wu, *Understanding Clipping for Federated Learning: Convergence and
  Client-Level Differential Privacy*, arXiv:2106.13673.
* Karimireddy, Kale, Mohri, Reddi, Stich & Suresh, *SCAFFOLD*, arXiv:1910.06378 — client drift
  under non-IID data, the analysis style FL venues expect.
* Heikkilä, Koskela, Shimizu & Kaski, *Differentially private cross-silo federated learning*,
  arXiv:2007.05553 — the cross-silo (few, large clients) regime our parallel-composition result
  lives in.

**Consequence.**  Gap #4 of the review is real: the original analysis was record-level.  This
revision adds `ClientLevel.lean` (client-level neighbouring relation, group privacy for whole
client blocks, client-level parallel composition, and client-level privacy ⇒ generalization) and
`ClientDrift.lean` (a local-SGD drift bound under bounded gradient dissimilarity, replacing the
worst-case total-variation term as the *only* heterogeneity statement; the TV term is kept because
it covers a different, distribution-shift, question).

## 3. Generalization of variational quantum models

* Caro, Huang, Cerezo, Sharma, Sornborger, Cincio & Coles, *Generalization in quantum machine
  learning from few training data*, arXiv:2111.05292 (Nat. Commun. 13, 4919 (2022)) — **the
  `√(T/N)` rate for a model with `T` trainable gates, and `√(K/N)` when only `K` gates move.**
* Caro, Gil-Fuster, Meyer, Eisert & Sweke, *Encoding-dependent generalization bounds for
  parametrized quantum circuits*, arXiv:2106.03880.
* Abbas, Sutter, Zoufal, Lucchi, Figalli & Woerner, *The power of quantum neural networks*,
  arXiv:2011.00027 (Nat. Comput. Sci. 1, 403 (2021)) — effective dimension.
* Bu, Koh, Li, Luo & Zhang, *On the statistical complexity of quantum circuits*, arXiv:2101.06154
  (Phys. Rev. A 105, 062431 (2022)); *Rademacher complexity of noisy quantum circuits*,
  arXiv:2103.03139.
* Du, Tu, Yuan & Tao, *Efficient measure for the expressivity of variational quantum algorithms*,
  arXiv:2104.09961.
* Gil-Fuster, Eisert & Bravo-Prieto, *Understanding quantum machine learning also requires
  rethinking generalization*, arXiv:2306.13461 (Nat. Commun. 15, 2277 (2024)) — **a warning**:
  quantum models can memorize random labels, so uniform-convergence bounds, while valid, can be
  vacuous for the models people actually train.

**Consequence.**  Our `federated_vqc_generalization` is a covering-number bound of exactly the
Caro et al. type: the `√(T log(…)/n)` rate is *theirs*, not ours, and `PAPER.md` now says so.  Two
things remain ours: (i) the bound is stated so that it applies verbatim to the output of an
*arbitrary* privatized multi-party protocol (any number of rounds, any aggregation, any noise),
because it is uniform over the parameter cube; (ii) it is machine-checked from a C\*-algebraic
formulation of the circuit, hence dimension-free in the qubit count.  We now also state the
Gil-Fuster et al. objection explicitly in the limitations section rather than leaving the uniform
bound unqualified.

## 4. Quantum differential privacy, and noise as a privacy resource

This is the neighbourhood the review flagged as most dangerous, and it is dense.

* Zhou & Ying, *Differential Privacy in Quantum Computation*, IEEE CSF 2017,
  doi:10.1109/CSF.2017.23 — the trace-distance-based definition of QDP.
* Aaronson & Rothblum, *Gentle Measurement of Quantum States and Differential Privacy*,
  arXiv:1904.08747 (STOC 2019) — **α-gentle measurements are O(α)-DP and ε-DP product measurements
  are O(ε√n)-gentle**; the canonical "measurement noise and privacy are the same resource" result.
* Hirche, Rouzé & Stilck França, *Quantum Differential Privacy: An Information Theory
  Perspective*, arXiv:2202.10717 — QDP as a divergence; explicitly notes that near-term quantum
  computers are noisy and that **this yields natural differential privacy as a feature**; treats
  depolarizing and other noise models, local QDP, Rényi QDP, hypothesis-testing interpretation.
* Angrisani & Kashefi, *Quantum Local Differential Privacy and Quantum Statistical Query Model*,
  arXiv:2203.03591 (IEEE Trans. Inf. Theory 71(5), 2025).
* Angrisani, Doosti & Kashefi, *Differential Privacy Amplification in Quantum and Quantum-inspired
  Algorithms*, arXiv:2203.03604.
* Nuradha, Goldfeld & Wilde, *Quantum Pufferfish Privacy*, arXiv:2306.13054.
* Alabi & Nuradha, *When Does Quantum Differential Privacy Compose?*, arXiv:2601.00337 — shows
  POVM-based approximate QDP **fails to compose in general**, and recovers composition for
  tensor-product channels on product neighbours.
* Du, Hsieh, Liu, Tao & Liu, *Quantum noise protects quantum classifiers against adversaries*,
  arXiv:2003.09416 (Phys. Rev. Research 3, 023153 (2021)) — depolarizing noise as a robustness /
  privacy resource.
* Ju, Qin, Zhong, Zhang, Pan & Liu, *Harnessing Inherent Noises for Privacy Preservation in
  Quantum Machine Learning*, arXiv:2312.11126 — **uses shot noise and incoherent noise as the DP
  mechanism for QML**, via a Gaussian approximation to the gradient distribution, and tunes the
  number of circuit repetitions to hit a target privacy level.
* Li, Zhao, Zhang, Zhong, Pan & Zhang, *Differential Privacy Preserving Quantum Computing via
  Projection Operator Measurements*, arXiv:2312.08210 — **QDP budget obtained from shot noise**,
  including with depolarizing noise.
* Pokharel, Rahman, Shaon, Morris & Nguyen, *Differentially Private Federated Quantum Learning via
  Quantum Noise*, arXiv:2508.20310 — **federated** QML with DP from measurement shots and
  depolarizing strength.
* Sedrakyan, Grosshans & Kashefi, *Private training in quantum machine learning*,
  arXiv:2606.29293 — DP-SGD for hybrid variational models; **argues that quantum noise is not a
  satisfactory replacement for the calibrated noise of DP-SGD**, and uses deterministic gradient
  norm bounds for quantum models to control clipping bias.
* Dasgupta, Warsi & Hayashi, *Privacy Implies Stability: Information-Theoretic Generalization
  Bounds for Quantum Learning*, arXiv:2602.01177 — **QDP ⇒ generalization** via an
  information-theoretic stability framework, with a trusted/untrusted data-processor distinction.
* Guan, Fang, Huang & Ying, *Detecting Violations of Differential Privacy for Quantum Algorithms*,
  arXiv:2309.04819 — algorithmic verification of QDP (different sense of "verification" from ours:
  model checking of a given circuit, not proof-assistant certification of theorems).

**Consequence — the honest scorecard for our quantum results.**

1. *"Shot noise is itself a DP mechanism"* is **not new**.  Aaronson–Rothblum, Hirche et al., Ju
   et al., Li et al. and Pokharel et al. all state versions of it.  What our `ShotNoise.lean`
   contributes is: an **exact** finite-`N` statement for the raw binomial count with privacy
   parameter `N log(1 + Δ/μ)` (no Gaussian approximation and no asymptotics — Ju et al. work
   through a Gaussian approximation of the gradient), combined with the **exact `1/n` per-record
   sensitivity of the federated observable estimator**, giving the clean sufficient condition
   `N ≤ εμn` for free `ε`-DP in the multi-party setting; and a machine-checked proof.
2. *"Quantum messages do not change the budget"* (`QuantumChannel.lean`) sits next to Zhou–Ying,
   Hirche et al. and Alabi–Nuradha.  Our definition is a likelihood-ratio condition on positive
   observables of a unital C\*-algebra; measurement by any POVM yields classical ε-DP, and channels
   are free post-processing.  Given Alabi–Nuradha's composition counterexample, we now state
   explicitly that our results are *single-release* statements plus a tensor-product parallel
   composition, and make no general composition claim for the quantum-message definition.
3. *"Privacy ⇒ generalization for quantum learners"* is **anticipated** by Dasgupta et al. (2026)
   in a strictly more general quantum setting.  Our statement is the classical-output special
   case; it is elementary and verified, and we now present it as such.
4. What we believe remains genuinely new is the **shots–privacy–accuracy budget**
   (`FiniteShot.lean`): a single inequality in which the number of shots `N` appears twice, once
   as the source of the privacy guarantee and once as the estimation error of the empirical risk
   that the learner can actually evaluate, so that the two effects are traded off inside one
   population-risk bound.  Sedrakyan et al. argue qualitatively that shot noise is a poor
   substitute for calibrated noise; our budget makes that trade-off quantitative and exhibits the
   regime in which the qualitative objection is or is not binding.

## 5. Federated / distributed QML

* Chen & Yoo, *Federated Quantum Machine Learning*, arXiv:2103.12010 — the first QFL framework.
* Watkins, Chen & Yoo, *Quantum machine learning with differential privacy*, arXiv:2103.06232.
* Rofougaran, Yoo, Tseng & Chen, *Federated Quantum Machine Learning with Differential Privacy*,
  arXiv:2310.06973 — QFL + QDP together, empirically.
* Li, Lu & Deng, *Quantum federated learning through blind quantum computing*, arXiv:2103.08403.
* Li, Kumar, Song, Chakrabarti et al., *Privacy-preserving quantum federated learning via gradient
  hiding*, arXiv:2312.04447.
* Mathur, Gupta & Das, *When Federated Learning Meets Quantum Computing: Survey*, arXiv:2504.08814.

**Consequence.**  The QFL+DP combination is empirically established; to our knowledge (and this is
now stated as a knowledge-limited claim) what is missing in this line is a *generalization/excess
risk theory*: none of these works states a population-risk bound for the released model.  That is
the hole this paper aims at.

## 6. Trainability: barren plateaus

* McClean, Boixo, Smelyanskiy, Babbush & Neven, *Barren plateaus in quantum neural network
  training landscapes*, arXiv:1803.11173 (Nat. Commun. 9, 4812 (2018)).
* Cerezo, Sone, Volkoff, Cincio & Coles, *Cost function dependent barren plateaus*,
  arXiv:2001.00550 (Nat. Commun. 12, 1791 (2021)).
* Larocca et al., *Diagnosing barren plateaus with tools from quantum optimal control*,
  arXiv:2105.14377.

Our `barren plateau ⇒ sample complexity` statement (`ShotNoise.lean`) converts the vanishing
gradient magnitude `G` into the requirement `n ≥ 1/(8εG)` for a private learner.  We are not aware
of this exact statement in the barren-plateau literature; Abbas et al. (arXiv:2011.00027) connect
the Fisher spectrum to barren plateaus, and Sedrakyan et al. (arXiv:2606.29293) connect gradient
norms to DP-SGD clipping bias, which is the closest neighbour.  We phrase the claim as
"we are not aware of", not as "new".

## 7. Parameter-shift gradients

* Mitarai, Negoro, Kitagawa & Fujii, *Quantum Circuit Learning*, arXiv:1803.00745 (Phys. Rev. A 98,
  032309 (2018)).
* Schuld, Bergholm, Gogolin, Izaac & Killoran, *Evaluating analytic gradients on quantum
  hardware*, arXiv:1811.11184 (Phys. Rev. A 99, 032331 (2019)).

`ParamShift.lean` verifies the two-term shift rule and derives per-record gradient sensitivities;
the rule itself is entirely standard.

## 8. Machine-checked mathematics of privacy and learning

* de Medeiros, Naveed, Lepoint, Kahsai, Ravitch, Zetzsche, Joshi, Tassarotti, Albarghouthi &
  Tristan, *Verified Foundations for Differential Privacy* (SampCert), arXiv:2412.01671 — a
  12k-line **Lean** development of DP foundations with verified discrete Laplace and Gaussian
  samplers, deployed at AWS.  **This is the closest artifact to ours on the privacy side.**
* Barthe, Gaboardi, Grégoire, Hsu & Strub, *Proving Differential Privacy via Probabilistic
  Couplings*, arXiv:1601.05047 (and the apRHL/EasyCrypt line).
* Tassarotti, Vajjha, Banerjee & Tristan, *A Formal Proof of PAC Learnability for Decision
  Stumps*, arXiv:1911.00385.
* Zhang, Lee & Liu, *AI4SLT: Empirical Processes in Lean 4 for Formal Statistical Learning
  Theory*, arXiv:2602.02285 — Lean 4 empirical-process theory, Dudley's entropy integral.

**Consequence.**  Our artifact claim must be narrowed: mechanized DP foundations exist (SampCert),
and mechanized statistical learning theory exists (AI4SLT, and Mathlib's measure theory).  What is
new here is the *combination*, and the domain: a machine-checked development of privacy *and*
generalization *for a quantum model class*, including the C\*-algebraic circuit Lipschitz bounds,
the shot-noise mechanism and the parameter-shift rule.  We are not aware of a prior mechanization
of quantum learning theory.  Where SampCert verifies samplers, we verify the statistical
consequences; the two are complementary and a natural joint follow-up is to instantiate our
mechanisms with SampCert's verified discrete samplers.

---

## 9. Revised novelty statement

Ordered from safest to most exposed.

| Claim | Status after this literature check |
|---|---|
| Machine-checked development of privacy + generalization for a variational quantum class | New as an artifact, to our knowledge; complementary to SampCert (privacy foundations) and AI4SLT (SLT foundations) |
| Shots–privacy–accuracy budget in one population-risk inequality (`FiniteShot.lean`) | We are not aware of an equivalent statement; closest are Ju et al. (shot noise → ε) and Sedrakyan et al. (qualitative negative result) |
| Exact finite-`N` binomial DP with exact `1/n` federated sensitivity | Sharper/more explicit than Ju et al.'s Gaussian approximation; the phenomenon is not new |
| Lower bounds realized *inside* a variational family (`VQCLowerBound.lean`) | The packing/Assouad techniques are standard (BST14, BUV14); realizing them in a VQC class so that upper and lower bounds concern the same class is, to our knowledge, not in the QML literature |
| Barren plateau ⇒ private sample complexity `n ≳ 1/(εG)` | Not aware of the exact statement; adjacent to Abbas et al. and Sedrakyan et al. |
| Client-level DP for QFL with drift analysis | Classically standard (McMahan et al., Karimireddy et al.); new only as the quantum/federated instantiation |
| Uniform `√(T/n)` bound for VQCs | **Not new** — Caro et al. 2022.  Our version is mechanism-agnostic and verified |
| Privacy ⇒ generalization | **Not new** — Dwork et al. 2015 classically, Dasgupta et al. 2026 quantumly |
| Private ERM excess risk `Õ(√(T/n)) + Õ(T/(εn))` | **Not new in form** — CMS11/BST14 shape; new only in the quantum instantiation and constants |

## 10. Caveats about this literature review

* Searches were run against the arXiv API and Crossref.  Venues that do not deposit preprints
  (some IEEE/ACM security venues) are under-represented; Zhou & Ying was found through Crossref
  for exactly that reason.
* We read abstracts and, for the most load-bearing entries (Aaronson–Rothblum, Hirche et al., Ju
  et al., Sedrakyan et al., Dasgupta et al., SampCert), the abstract plus the parts of the paper
  reachable through the listing metadata.  A camera-ready version of this paper requires reading
  those papers in full and comparing constants, in particular for item 4.1 above.
* "To our knowledge" statements in `PAPER.md` are now scoped to this search and dated.
