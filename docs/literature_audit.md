# Literature audit & formalization friction log

*MIT-protocol artifact: every friction point between Lean formalization, manuscript
prose, and prior literature is logged here with a Case A/B classification.*

- **Case A — Formalization drift:** Lean definition or manuscript claim deviates
  from the cited literature; fix the formalization/text to align.
- **Case B — Unstated literature assumption:** the prior paper relied on an implicit
  regularity condition; make it explicit (potentially a contribution).

Frozen baseline: `docs/BASELINE.md` (HEAD `a80f44b9`, audit 2026-12-18).

## Friction entries

### F1 — Federated shot sensitivity: “exactly `1/n`” corrected to `(1−2μ)/n` — Case A (resolved in repo)
The probability floor `p ∈ [μ,1−μ]` forces `f ∈ [2μ−1, 1−2μ]`, so per-record
sensitivity is `(1−2μ)/n`, with `1/n` only an upper bound approached as `μ→0`.
Proved in `RequestProject/QML/ShotTightness.lean`
(`shotNoise_federated_exact_upper`, `shotNoise_federated_exact`); manuscript
Proposition (`prop:fedsens`) updated to “at most `1/n`”. Lesson recorded in
`manuscript/README.md`: the numerical study had matched the general constant to
four decimals before the theorem existed.

### F2 — Qiskit cross-validation overclaim in §8 — Case A (fixed 2026-12-18, PDF stale)
`main.tex` stated third-party backends “(PennyLane, Qiskit) were cross-validated”;
`analysis/ANALYSIS.md:69` records Qiskit as *skipped (not installed)*, PennyLane
agreeing to `2.2e-16`. Fixed to PennyLane-only wording. `main.pdf` must be
recompiled before circulation (D15).

### F3 — Abstract/intro lower-bound provisos dropped — Case A (fixed 2026-12-18)
Abstract omitted `T≤2εn` / `T≤4n` side conditions required by
`PrivateMinimax.lean` / `StatMinimax.lean` (else the optimal margin `γ>1` and the
stated bound can exceed the maximum possible excess risk); approx bound omitted
`T≤6εn`. Theorem statements already had them. Fixed in abstract + intro list.

### F4 — “Within a factor two” numerical claim — Case A (fixed 2026-12-18)
Recomputed from `results_v2.json`: privacy-margin ratios reach **2.16** over the
32 configurations (DP-SGD 2.07 at a tabled configuration). Wording corrected to
factor 2.2 / range statements throughout §8 and the abstract.

### F5 — Client-level rate guess `T/(8εm)` — Case B / open (do not assert)
`docs/LITERATURE_REVIEW_RESPONSE.md` §5 warns the guessed client-level rate need
not hold with i.i.d. records inside a client. Only the client-level *upper* side
is proved (`ClientLevel.lean`). Any client-level lower bound (plan item N2) must
derive the correct rate on paper first, as a function of `m`, `n/m`, and
within-client dependence.

### F6 — Bibliography unverified at abstract level — OPEN (submission blocker)
`manuscript/refs.bib` carries 15 `[AUTHOR TO VERIFY]` markers on load-bearing
entries: `talwar2015nearly`, `lowy2021private`, `alabi2026compose`,
`ju2023inherent`, `li2023projection`, `pokharel2025federated`,
`sedrakyan2026private`, `dasgupta2026privacy`, `guan2023detecting`,
`rofougaran2023federated`, `li2023gradienthiding`, `mathur2025survey`,
`larocca2022diagnosing`, `zhang2026ai4slt`, `moura2021lean4`.
Protocol per entry: arXiv ID → publisher/Crossref record → full-text read →
record exact constant/theorem used and our claimed delta → remove marker.
Priority order: Ju et al. (Gaussian-approx delta), Pokharel et al. (federated
shots), Sedrakyan et al. (negative scope), Dasgupta et al. (privacy⇒gen scope),
Alabi–Nuradha (composition failure scope), Caro et al., SampCert, AI4SLT.
Until then every “to our knowledge” claim stays scoped and dated
(`docs/RELATED_WORK.md` §10).

**Batch 1 done (2026-12-18, arXiv abs pages checked):**
- `ju2023inherent` — Keyi Ju, Xiaoqi Qin, Hui Zhong, Xinyue Zhang, Miao Pan,
  Baoling Liu; arXiv:2312.11126 (submitted 18 Dec 2023, v2 7 Mar 2024).
  Abstract confirms Gaussian-distribution gradient analysis + tuning circuit
  repetitions for target privacy level (manuscript delta wording supported at
  abstract level; full-text constant comparison still pending for camera-ready).
- `pokharel2025federated` — Atit Pokharel, Ratun Rahman, Shaba Shaon,
  Thomas Morris, Dinh C. Nguyen; arXiv:2508.20310 (27 Aug 2025), accepted
  IEEE QCE 2025. Abstract confirms shots + depolarizing-strength tuning.
- `sedrakyan2026private` — Tigran Sedrakyan, Frédéric Grosshans, Elham Kashefi;
  arXiv:2606.29293 (28 Jun 2026, v2 2 Jul 2026). Abstract confirms
  “quantum noise is not a satisfactory replacement for calibrated DP-SGD noise”
  + deterministic gradient-norm bounds → clipping-bias control.
- `dasgupta2026privacy` — Ayanava Dasgupta, Naqueeb Ahmad Warsi, Masahito
  Hayashi; arXiv:2602.01177 (1 Feb 2026, v3 5 Jun 2026). Abstract confirms
  trusted-setting QDP⇒generalization + untrusted ITA separation.
Markers removed for these four.

**Batch 2 done (2026-12-18, arXiv/Crossref checked): all remaining markers cleared.**
- `alabi2026compose` — Daniel Alabi, Theshani Nuradha; arXiv:2601.00337
  (1 Jan 2026, v2 11 Aug 2026), accepted ITC 2026. Abstract confirms
  POVM-approximate-QDP composition failure in general + tensor-product restoration.
- `li2023projection` — Yuqing Li, Yusheng Zhao, Xinyue Zhang, Hui Zhong,
  Miao Pan, Chi Zhang; arXiv:2312.08210 (Dec 2023, v2 Apr 2024).
- `guan2023detecting` — Ji Guan, Wang Fang, Mingyu Huang, Mingsheng Ying;
  arXiv:2309.04819; Proc. ACM CCS 2023, doi:10.1145/3576915.3623108.
- `rofougaran2023federated` — Rod Rofougaran, Shinjae Yoo, Huan-Hsin Tseng,
  Samuel Yen-Chi Chen; arXiv:2310.06973 (Oct 2023).
- `li2023gradienthiding` — Changhao Li, Niraj Kumar, Zhixin Song,
  Shouvanik Chakrabarti, Marco Pistoia; arXiv:2312.04447;
  Quantum Sci. Technol. 9(3) 2024, doi:10.1088/2058-9565/ad40cc.
- `mathur2025survey` — Aakar Mathur, Ashish Gupta, Sajal K. Das;
  arXiv:2504.08814; IEEE Commun. Surveys Tutorials, doi:10.1109/COMST.2025.3634143.
  Title completed with subtitle “Survey and Research Opportunities”.
- `larocca2022diagnosing` — Martin Larocca, Piotr Czarnik, Kunal Sharma,
  Gopikrishnan Muraleedharan, Patrick J. Coles, M. Cerezo; arXiv:2105.14377;
  Quantum 6, 824 (2022).
- `zhang2026ai4slt` — Yuanhe Zhang, Jason D. Lee, Fanghui Liu;
  arXiv:2602.02285 (Feb 2026, v2 Jun 2026), accepted ICML 2026.
- `moura2021lean4` — entry already complete; verified against Crossref
  (CADE-28, LNCS, doi:10.1007/978-3-030-79876-5_37). No change needed.
- **Conflation corrections (Case A):** `talwar2015nearly` paired the title
  “Nearly Optimal Private LASSO” with arXiv:1411.5417, whose actual title is
  “Private Empirical Risk Minimization Beyond the Worst Case: The Effect of
  the Constraint Set Geometry” (Kunal Talwar, Abhradeep Thakurta, Li Zhang,
  2014). Entry corrected and renamed `talwar2014erm` (was uncited).
  `lowy2021private` paired “Private Federated Learning Without a Trusted
  Server” with arXiv:2102.04704 (actually the output-perturbation paper);
  the federated paper is arXiv:2106.09779 (Andrew Lowy, Meisam Razaviyayn,
  ICLR 2023). Entry corrected to 2106.09779 with full title.

**Batch 3 done (2026-12-19, arXiv API + Crossref records; Semantic Scholar was rate-limited):**
The entries added from the uploaded literature review and never individually flagged were
re-verified. Of the 18 entries, 11 were correct as copied (two gained venue notes) and 7 had
real errors, all fixed in `refs.bib`:

| Entry | Verified record | Correction |
|---|---|---|
| `cai2021sample` | arXiv:2107.09078: "Sample Complexity of Learning **Parametric** Quantum Circuits" | title completed |
| `sogabe2022vc` | J. Phys. Complexity, doi:10.1088/2632-072X/ac9f9b: Chih-Chieh Chen, Masaru Sogabe, Kodai Shiba, Katsuyoshi Sakamoto, Tomah Sogabe | author list replaced (was Sogabe/Jain/Matviichuk) |
| `niu2023stability` | arXiv:2306.03824: Zhenyu Sun, Xiaochun Niu, Ermin Wei | authors corrected |
| `shi2023flatter` | arXiv:2305.00873: Yifan Shi, Kang Wei, Li Shen, Yingqi Liu, Xueqian Wang, Bo Yuan, Dacheng Tao | author list completed ("Kang, W." was Wei, Kang) |
| `hu2023sparsified` | IEEE TMC, doi:10.1109/TMC.2023.3343288: Rui Hu, Yuanxiong Guo, Yanmin Gong | author order corrected |
| `ullah2024quantum` | IEEE FIT, doi:10.1109/fit63703.2024.10838402: Shoaib Ullah, Madam Hussain Shah, Adeel Anjum | author names and venue completed |
| `thien2025gradient` | arXiv:2509.05377: Duc-Thien Phan, Minh-Duong Nguyen, Quoc-Viet Pham, Huilong Pi | authors corrected (first author is Phan, not "Thien, P. D.") |

Also completed: `yang2025stability` and `wang2025tight` author names; venue notes for
`khanal2024qfi` (J. Supercomputing, doi:10.1007/s11227-025-06966-9) and `lowy2022large`
(J. Privacy and Confidentiality; ALT 2023); DOI for `wang2021nibp`. Confirmed correct as
written: `hu2024sampling`, `arora2020private`, `asi2021private`, `he2021tighter`,
`chen2025qdpts`, `wang2021nibp` (record), `schumann2024emergence`.

**Batch 4 done (2026-12-19, full texts read): the V2/V5 constant comparisons.** Every load-bearing
delta in the manuscript was checked against the full text of the cited paper (PDF text extracted and
searched, not just the abstract):

| Claim in the manuscript | Full-text finding | Verdict |
|---|---|---|
| Ju et al.: DP budget "through a Gaussian approximation of the gradient distribution" | The paper assumes the circuit output is Gaussian (Lindeberg-Levy CLT) and proves the gradient is Gaussian with variance bounds tied to the privacy budget eps | confirmed |
| Li et al.: DP budget from shot noise in QML | Projection-operator measurement error ("shot noise") -> QDP privacy budget, incl. depolarizing noise | confirmed |
| Pokharel et al.: "tune shots and depolarizing noise to reach a target DP level in federated QML" | "By tuning noise variance through measurement shots and depolarizing channel strength, our approach achieves desired DP levels" | confirmed verbatim |
| Aaronson-Rothblum: equivalence of gentle measurement and privacy | Gentleness => DP in the easy direction, and DP => gentleness under QSampling; presented as the central connection | confirmed |
| Dasgupta et al.: privacy implies generalization quantumly | A stability-privacy-generalization framework for quantum learning algorithms, with a direct privacy-to-generalization theorem | confirmed |

No manuscript wording had to change; the limitations paragraph now records that the comparison was
performed. All five `refs.bib` records were already verified in batches 1-2.

### F7 — Convention traps relevant to this paper (standing watchlist)
- `log` in shot-noise constant `N·log(1+Δ/μ)`: natural log (`Real.log`) — verify
  against Ju et al./Li et al. conventions before asserting the exactness delta (F6).
- Hoeffding/log factors in upper bound: base-e `log(2(2m+1)^T/δ)` throughout;
  check no `log₂` slips in any future `(ε,δ)`/Rényi accounting import.
- Inner-product linearity: Mathlib (`inner` conjugate-linear in first argument)
  vs physics bra-ket in circuit expectations — relevant to `QubitModel.lean`
  closed forms; keep the mapping table in `docs/VERIFICATION.md` updated.
- Normalization: empirical risk is an average (sensitivity `1/n`), population
  risk likewise; shot estimator `p=(1+mean f)/2` — off-by-factor-2 slips are the
  historical failure mode here (see F1).

## Drift-audit findings register (2026-12-18, independent read-only audit)

22 findings D01–D22 + 6 clean areas (C01 constants exact; C02 coupling lemmas;
C03 shot tightness; C04 shot budget; C05 headline numerics incl. the correct
120-repetition composition claim; C06 module/line counts). Status:

- **Blockers:** D01 placeholders in `main.tex`; D02 unverified bibliography.
- **Major, fixed in text:** D03/D04 provisos; D11 factor-two claim; D15 stale PDF
  (pending recompile); D16 `STATUS.md` superseded sections; D17 page-count trio +
  nonexistent `compendium/`/`experiment_plan.pdf`; D18 `Q1_ROADMAP` G1 resolved.
- **Major, documented not fixed:** D16–D18 (superseded docs — banner/fix in the
  submission-hygiene pass; `docs/BASELINE.md` is now the authority).
- **Minor, fixed in text:** D05–D10 hypothesis completions; D12 `6.7e-16`;
  D13 wall-clock; D14 drift ranges; D19 claim-map wording + appendix dpgen rows;
  D20 README paths; D21 repetition counts; D22 figure cross-references.
- **Minor, open:** D19 harmonise `VERIFICATION.md` uc/privlower rows and add
  ShotTightness rows (next docs pass); D17 recount pages after PDF recompile.

## How to add entries

Append below with: date, Case A/B, locations (file:line), literature anchor,
resolution or explicit “open”. A theorem that resists proof stops here first —
classify before touching any definition (see `AGENTS.md`).
