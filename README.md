# Federated, differentially private variational quantum learning

**A two-sided excess-risk theory, machine-checked in Lean 4, for training a variational quantum
circuit collaboratively under differential privacy.**

Paper: *Excess risk in federated differentially private variational quantum learning: matching upper and lower bounds* &#8212; preprint DOI [10.5281/zenodo.25528349](https://doi.org/10.5281/zenodo.25528349) (all versions: [10.5281/zenodo.25528348](https://doi.org/10.5281/zenodo.25528348)).

Several parties hold private data and want to train a variational quantum circuit together without
exposing that data. The question this repository answers is: *how well does the released model
perform on unseen data?* It gives matching upper and lower bounds in one explicitly defined
hypothesis class, with no convexity assumption and no appeal to the structure of the training
algorithm.

For a circuit with `T` trainable gates and parameters in the cube `[−B, B]^T`, trained on `n` pooled
records split among parties that each privatize their own block, the excess population risk on
unseen data is

```
Õ( √(T/n) )  +  Õ( T/(εn) )
```

The statistical term scales with the number of trainable gates, not with the Hilbert-space
dimension. The second term is the unavoidable price of ε-differential privacy, and both terms are
matched by lower bounds.

## What is proved

1. **A private learner that attains the rate.** The exponential mechanism over a grid of the
   parameter cube, with sensitivity computed exactly as `1/n`, is proved ε-DP and gives the bound
   above with probability `1−δ`, for every parameter in the cube. An efficient output-perturbation
   variant (noisy gradient descent) is developed alongside it.
2. **Matching lower bounds in the same class.** Every ε-DP learner suffers at least `T/(8εn)`;
   every learner at all suffers at least `(3/40)√(T/n)`; the privacy bound survives approximate
   privacy as `T/(24εn)`.
3. **Quantum-specific structure.** Measurement shot noise is an exact privacy mechanism
   (`N·log(1+Δ/μ)`-DP) with an explicit shots/privacy/accuracy budget; barren plateaus impose
   `n ≥ 1/(8εG)`; POVM releases, quantum channels, light cones, and readout error are handled.
4. **A full privacy calculus**: post-processing, basic/parallel/sequential/adaptive composition,
   Rényi DP, Gaussian and discrete Laplace mechanisms, amplification by subsampling, and
   client-level privacy.

Every theorem and definition above is formalized in Lean 4 with Mathlib, with no `sorry` and no
extra axioms. `docs/VERIFICATION.md` maps each claim in the paper to its Lean declaration and to the
results file that supports it; `experiments/reconcile.py` re-derives the printed tables from the raw
data and fails on any disagreement.

## Layout

| Path | Contents |
|---|---|
| `RequestProject/` | Lean 4 + Mathlib development (~11.7k lines, 47 modules): the full theory |
| `manuscript/` | The paper: `main.tex`, `refs.bib`, compiled `main.pdf`, pre-submission audit, submission notes |
| `experiments/` | Dependency-free Python study of the hard family: rates, shot-noise privacy, composition, non-i.i.d. parties, ablations. Raw results in `results*.json`, generated report in `REPORT.txt` |
| `kaggle/` | GPU follow-up code kept separate from canonical results: batched state-vector simulator with adjoint gradients, federated DP-SGD benchmark, barren-plateau sweep, and Kaggle instructions. The PyTorch/CUDA pilot was executed on a Tesla T4 (results in `kaggle/results/`); the paper-scale preset has not been run |
| `hardware/iqm/` | Hardware-track tests for IQM (synthetic, fake-backend, and IQM device modes; raw per-shot JSON; standard-library analysis): H2 expectation fidelity (measuring the offset `b`), H3 device evaluation of a simulator-trained model on real public data (embedded UCI Iris or a user CSV), and H4 shot-noise privacy. Synthetic paths were checked locally; fake/device paths have not been run on hardware |
| `plan/` | Experimental programme and the phased migration plan to superconducting hardware (IQM), with machine-checked sizing rules |
| `analysis/` | Experiment log and analysis of the CPU-scale runs: what was run, the numbers, and what they mean (`ANALYSIS.md`, `analysis.tex`) |
| `docs/` | Long-form notes: problem statement, experiment catalogue, status, roadmap, related work, literature review, and a hardware/simulation stack assessment |

## Reproducing

**Lean development** (pinned to `leanprover/lean4:v4.28.0`):

```bash
lake exe cache get    # fetch prebuilt Mathlib
lake build            # ~8k jobs; budget 16 GB RAM and a few hours on first build
```

A phone or small laptop will not build Mathlib. Use an x86 Linux machine or a cloud VM with at
least 16 GB of RAM.

**Experiments** (standard library only, no quantum SDK required):

```bash
python3 experiments/run_all.py           # full run, 7–20 min on one core depending on the machine
python3 experiments/run_all.py --quick   # smoke test
python3 experiments/reconcile.py         # re-check every number printed in the manuscript
python3 experiments/check_claim_map.py   # re-check every Lean name in docs/VERIFICATION.md
python3 experiments/exp_shot_frontier.py # shot-budget frontier for the privacy analysis
python3 experiments/exp_dense_coupling.py # dense-vs-sparse coupling scaling (item 2)
python3 experiments/exp_benchmark.py --preset cpu8 --eps 0.5,1,3,inf  # CPU-scale benchmark (adjoint gradients)
python3 experiments/make_figures.py      # vector figures for the manuscript (needs matplotlib)
./scripts/check.sh                       # all three checks at once
```

**Optional GPU and hardware follow-ups** (separate folders; they write only their own `--out` files and never touch `experiments/`):

```bash
# Kaggle/CUDA instructions and pre-registered presets: kaggle/README.md
python3 kaggle/kaggle_gpu_experiments.py self-test --device cuda --out selftest_cuda.json

# H4 shot-noise privacy on IQM (synthetic mode needs only the standard library; see hardware/iqm/README.md)
python3 hardware/iqm/exp_h4_shot_privacy.py --mode synthetic --preset quick --out h4_synthetic.json
```

**Manuscript:**

```bash
cd manuscript && tectonic main.tex       # or: pdflatex + bibtex, twice
```

## Status and scope

This repository is a research artifact, not a finished product. Known limitations, stated plainly:

- The numerical study is a classical simulation of a small, separable hard family. It validates the
  rates and constants; it does not demonstrate a quantum advantage.
- The paper-scale benchmark (20 qubits, `T=40`, `n=8000`, 100 rounds, 10 seeds) has not been run.
  A shorter 20-qubit pilot (`n=2000`, 20 rounds, 2 seeds) and the barren-plateau sweep to
  `q=20` were executed on a Kaggle Tesla T4 via the PyTorch/CUDA simulator; outputs are in
  `kaggle/results/` and summarized in `kaggle/README.md`.
- Hardware validation is planned (`plan/experiment_plan.tex`, phases H0–H6) and has not been
  executed on hardware. The H4 IQM script and raw-record analysis live in `hardware/iqm/`; its
  synthetic path was checked locally, while the IQM fake/device paths have not been run on IQM
  hardware. The theory does not depend on hardware validation.
- Author, affiliation, funding, and code-release metadata in the manuscript are still placeholders.

The honest framing is: a quantum-specific privacy theory with matching bounds, verified by machine
and validated at simulation scale — not a claim of quantum advantage.

## License

- Code (Lean, Python): Apache License 2.0 — see `LICENSE-CODE`.
- Manuscript and documentation: CC BY 4.0 — see `LICENSE-TEXT`.
