# Zenodo submission (archival DOI)

**Status: deposited 2026-12-22.** Record: [10.5281/zenodo.25528349](https://doi.org/10.5281/zenodo.25528349)
(concept DOI for all versions: [10.5281/zenodo.25528348](https://doi.org/10.5281/zenodo.25528348)).
The record is the manuscript PDF (`Excess_risk_federated_DP_VQL_v1.pdf`), type *Preprint*,
license CC BY 4.0. The DOI is recorded in `README.md`, `CITATION.cff` and `.zenodo.json` (ORCID).

The record can be updated in metadata, and a corrected PDF requires a new version
(same concept DOI).

The data/code availability statement in `manuscript/main.tex` currently points to the
GitHub repository only. A Zenodo DOI is the archival identifier that a journal
submission wants in addition.

## Metadata (already in the repository)

| File | Purpose |
|---|---|
| `.zenodo.json` | Zenodo reads this automatically when archiving a GitHub release: title, creators, license, keywords, related identifier (the GitHub repo) |
| `CITATION.cff` | Citation metadata (GitHub shows a "Cite this repository" button; Zenodo and many tools read it) |

Both were filled from the manuscript: six authors, Vidyasagar University affiliation
(Debayan Ganguly's affiliation is deliberately empty until the author supplies it),
Apache-2.0 for the code, with the CC BY 4.0 manuscript license noted in the description.

## Option A - GitHub release via the Zenodo integration (recommended)

1. Sign in at <https://zenodo.org> with the GitHub account `sarfaraj8927`.
2. Zenodo → Settings → GitHub → toggle the repository `federated-dp-vql` on.
3. On GitHub, create a release: tag `v1.0`, target `main`.
4. Zenodo archives that release automatically and mints a DOI (it takes the
   metadata from `.zenodo.json`).

## Option B - manual upload

```bash
git archive --format=zip --prefix=federated-dp-vql-1.0/ -o zenodo_submission.zip HEAD
```

Then Zenodo → New upload → type *Software* → fill the fields from `.zenodo.json` →
upload the zip → Publish. One license per record: pick Apache-2.0 (the code); the
CC BY 4.0 of the manuscript text is stated in the description.

## After the DOI exists

- Add it to the availability statement in `manuscript/main.tex`, e.g.
  `archived at \url{https://doi.org/10.5281/zenodo.XXXXXXX}`.
- Add the DOI badge to `README.md`.
- Recompile `manuscript/main.pdf` and rebuild the arXiv bundle
  (`python scripts/make_arxiv.py --check`).

## Checklist

- [ ] Zenodo account linked to GitHub
- [ ] release `v1.0` created (or manual upload)
- [ ] DOI minted
- [ ] DOI in `main.tex` + `README.md`
- [ ] manuscript recompiled, arXiv bundle rebuilt
