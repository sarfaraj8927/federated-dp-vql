# What the uploaded literature review implies, and what was done about it

Source: `Federated_DP_VQL_Literature_Review_2020_2026-Converted.pdf`, dated 27 September 2026. It
covers 2020 to 27 September 2026.

The review's bottom line agrees with how this project is framed. Federated DP quantum ML is **not**
new. What is missing is a two-sided, high-probability population excess-risk theory for an explicit
federated DP variational quantum model class, with matching lower bounds and corollaries for quantum
hardware. This file maps each point the review raises to the state of the project. It then says what
was changed in this round and what is still open.

Legend: **done** = machine-checked in Lean (no `sorry`, no added axioms); **text** = a change to the
manuscript or compendium wording only; **open** = not done.

---

## 1. The review's gaps (its Section 10) against the project

| Gap in the review | Status in the project | Where |
|---|---|---|
| A. One population-risk theorem for an explicit VQC class, with capacity and privacy visible separately | **done** (earlier rounds) | private learner `QML.privateERM` (e.g. `privateERM_excess_empRisk`) plus uniform convergence; manuscript §4 |
| B. Matching lower bounds inside the VQC class: `T/(εn)` for privacy and `√(T/n)` for statistics | **done** (earlier rounds) | `vqc_private_iid_minimax_explicit`, `vqc_statistical_iid_minimax_explicit`, `vqc_approxDP_two_sided_minimax`; manuscript §5 |
| C. The coupling argument that beats worst-case group privacy | **done**, in pure and approximate forms | `DP.IsApproxDP.expect_diff_le_coupling`; manuscript Lemma 8 |
| D. Can approximate DP give `√T/(εn)` for dense circuits? | **open**. Stated as an open problem, as the review recommends. The `(ε,δ)` lower bound we prove is for a sparse instance, where `T/(εn)` is forced | manuscript §5.5 and Limitations |
| E. Hardware noise inside one population-risk inequality | **done** (earlier rounds) | `QML.shots_privacy_accuracy_budget`, `QML.hardware_design` |
| F. The barren plateau as an obstruction to learning from private data | **done** (earlier rounds): `n ≥ 1/(8εG)` | `barren_plateau_private_sample_complexity`; manuscript §6.3 |

## 2. The review's specific requests for the shot-noise result (its §7.3), done in this round

The review says the shot-noise idea itself is already known (Ju et al. 2023; Pokharel et al. 2025).
It says the contribution has to be **the exact likelihood-ratio theorem, a proof that it is tight
rather than only an upper bound, and its integration into the population risk**. Integration was
already done (gap E). Tightness was missing, so this round proves it.

New file `RequestProject/QML/ShotTightness.lean`, machine-checked:

| Lean name | Statement |
|---|---|
| `QML.DP.not_isDP_shotMechanism_of_lt` | Suppose two neighbouring data sets give single-shot probabilities `μ` and `μ+Δ`. Then the `N`-shot release is **not** `ε'`-DP for any `ε' < N log(1+Δ/μ)`. The outcome "all shots `+1`" has likelihood ratio exactly `(1+Δ/μ)^N`. |
| `QML.DP.shotMechanism_privacy_exact` | Take any `n ≥ 1`, `μ > 0` and `Δ ≥ 0` with `μ+Δ ≤ 1−μ`. Some data model satisfies every hypothesis of the existing theorem `isDP_shotMechanism`, and for it `N log(1+Δ/μ)` is the smallest valid privacy parameter. So the constant cannot be improved. |
| `QML.DP.shotNoise_federated_exact_upper` | For the federated averaged estimator `p = (1 + mean f)/2`, the probability floor `p ∈ [μ,1−μ]` alone implies that `f` takes values in `[2μ−1, 1−2μ]`. So the per-record sensitivity is `(1−2μ)/n`, not just `1/n`. The release is therefore `N log(1 + (1−2μ)/(μn))`-DP, with no bound on the observable assumed. |
| `QML.DP.shotNoise_federated_exact` | For every `n ≥ 1` and `0 < μ ≤ 1/2`, some observable meets the floor and attains that constant. So `N log(1 + (1−2μ)/(μn))` is the **exact** worst-case privacy parameter of the federated shot release. |

This also corrects a small overstatement in the old manuscript, which called the federated
sensitivity "exactly `1/n`". The exact value under the floor is `(1−2μ)/n`. The value `1/n` is an
upper bound, and it is approached only as `μ → 0`. The manuscript's numerical study had already
seen the general constant matched to four decimals. That observation is now a theorem.

Axioms used by the four results: only `propext`, `Classical.choice` and `Quot.sound`.

## 3. The review's anticipated reviewer objections (its Section 12)

| Objection | Response now in the manuscript |
|---|---|
| "`T` is just a parameter dimension." | **text**: The manuscript now says that for the upper bound this is correct and intended. The lower bounds are the part that needs the circuit, because they are proved for a measured quantum observable inside the same class. |
| "Caro et al. already give `√(T/N)`." | Already addressed: that is our statistical term. What is new is the privacy/federated extension and the two-sided characterisation. |
| "Federated DP QML already exists." | **text**: The related-work list now also includes Ullah et al. 2024, Thien et al. 2025 and Chen & Chen 2025 (Q-DPTS), described as empirical or accounting/convergence work. |
| "Quantum noise already gives privacy." | **text + done**: Ju et al. and Pokharel et al. are now described in terms of what they actually do. Our contribution is stated as an exact likelihood-ratio theorem *matched by a converse* (§2 above). |
| "Approximate DP should give `√T`, not `T`." | Already handled as the review recommends: `T/(εn)` is the pure-DP result and the sparse-instance `(ε,δ)` result. `√T/(εn)` for dense circuits is an explicit open problem. Asi et al. 2021 is now cited as the classical template. |
| "Population risk cannot be inferred from experiments." | Already the manuscript's stance: the experiments calibrate constants and are never offered as evidence for a theorem. |
| "Gate count is not universal" (Wang & Wu 2025) | **text**: Now cited, with the sentence that our `T`-dependence is a statement about the explicit class we fix, not a universal law. |

## 4. References added to `manuscript/refs.bib` (taken from the review)

Cai–Ye–Deng 2021; Sogabe–Jain–Matviichuk 2022; Khanal–Rivas 2024; Hu–Gao 2024; Yang–Xie–Xu 2025;
Wang–Wu 2025; Arora–Marinov–Ullah 2020; Asi–Feldman–Koren–Talwar 2021; Lowy–Razaviyayn 2022;
He–Wang–Tao 2021; Niu–Wei 2023; Shi–Kang–Shen 2023; Hu–Gong–Guo 2023; Ullah–Shah–Anjum 2024;
Thien–Duong–Pham 2025; Chen–Chen 2025; Wang et al. 2021 (noise-induced barren plateaus);
Schumann–Wilhelm–Ciani 2024.

The bibliographic data were copied from the review and were **not** independently checked against
the publishers. The block in `refs.bib` is marked `[AUTHOR TO VERIFY]`. Several are arXiv preprints,
and the review itself asks that they be labelled as such until their peer-review status is confirmed.

## 5. Still open (from the review's research agenda, its Section 13)

1. **Dense circuits under `(ε,δ)`-DP.** Prove or refute a `√T/(εn)` privacy term for dense variational
   classes. This needs a fingerprinting-code lower bound and a Gaussian-noise upper bound. It is the
   highest-value open theorem.
2. **Client-level lower bound.** The review asks for separate record-level and client-level theorems
   whose rates can be compared. Only the client-level *upper* side (`ClientLevel.lean`) is proved.
   The earlier roadmap guessed the rate `T/(εm)` for `m` clients. That guess is **not established**:
   with i.i.d. records inside each client it need not be the right rate. It should be treated as a
   question, not a claim.
3. **Effective dimension instead of `T`.** Quantum Fisher information, metric entropy or
   encoding-dependent complexity (Caro et al. 2021; Khanal–Rivas 2024).
4. **Heterogeneous clients in the lower bound.** Extend the hard family to non-i.i.d. parties.
5. **Shared entanglement and composition.**
6. **Experiments at scale**, unchanged from `IMPROVEMENT_ROADMAP.md` item 5.

Suggested next step: item 1, or item 2 stated carefully as a question. Both reuse the coupling
machinery already in the project.
