# Supplementary documents

Long-form notes that support the paper and the code. The paper itself is in `../manuscript/`;
the Lean development is in `../RequestProject/`.

| File | What it is |
|---|---|
| `PAPER.md` | The paper as a single linear narrative: setting, threat model, upper bounds, lower bounds, quantum-specific results, numerics |
| `ABSTRACT.md` | Standalone abstract and one-page summary |
| `EXPERIMENTS.md` | The full experimental catalogue: what each experiment tests, how it is run, what it shows |
| `STATUS.md` | Verified status of the formal development and the claims, with the property-by-property table |
| `RESEARCH_SKETCH.md` | Early problem statement and the reasoning that led to the final theorem set |
| `IMPROVEMENT_ROADMAP.md` | What would move the work from a specialist venue to a top journal: the open theory problems, ranked |
| `RELATED_WORK.md` | Annotated bibliography with per-entry verification flags |
| `LITERATURE_REVIEW_RESPONSE.md` | Response to the literature review, including which claims changed and why |
| `SIMULATION_PLAN.md` | Simulation design: what can be simulated at what scale, and what cannot |
| `NVIDIA_STACK.md` | GPU/software stack assessment for the paper-scale benchmark |
| `CONFERENCE_ASSESSMENT.md` | An honest venue assessment: what is strong, what reviewers will object to |
| `VERIFICATION.md` | Claim-to-proof map: every formal claim to its Lean declaration, every empirical claim to its JSON cell |
| `SHOT_NOISE_ONLY.md` | Item 1A: the shot-budget law, the composition wall, and what a noise-free learner would require |
| `SHADOWS_AUDIT.md` | Why the one-release shadow escape does not deliver the additive rate, and what prior art occupies it |
| `DENSE_EPS_DELTA.md` | Item 2: the dense `(ε,δ)` open problem, the coupling scaling, the risk-normalisation crux, and a three-week sprint plan |

Documents are point-in-time records, and a few of them refer to artifacts that are not part of this
repository (for example an extended compendium kept separately). Where they disagree with
`STATUS.md`, `STATUS.md` and the Lean development are authoritative.
