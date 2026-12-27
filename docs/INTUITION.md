# Three-question intuition pass (writing gate, not manuscript text)

*Added 2026-12-28, adapted from Phase 5 of the received QEC blueprint
(`docs/RIGOR_AUDIT.md` §1). For every headline theorem of `manuscript/main.tex`
this file records, in plain language sourced from the manuscript's own framing:
(1) the analogy — what the result protects against or charges for;
(2) the failure mode — what breaks physically/mathematically if a hypothesis
fails; (3) the hardware cost — what the result demands of a real run.
It is a pre-writing checklist for future manuscript edits. It adds no claim:
every entry below is a restatement of text already in `main.tex`, and the
Lean declarations in `VERIFICATION.md` remain the proofs.*

| Theorem (`main.tex`) | (1) Analogy | (2) Failure mode if a hypothesis fails | (3) Hardware cost of using it |
|---|---|---|---|
| Uniform convergence over the cube (`thm:uc`) | A census charged per question asked: with `(2m+1)^T` grid questions, `n` samples buy accuracy `√(T log n / n)` regardless of Hilbert-space dimension | Loss not Lipschitz in `θ`, or unbounded: the net argument collapses and no finite grid controls the cube | Grid resolution `m` sets the parameter precision the device must resolve; shot noise must be beaten down separately (`thm:shotbudget`) |
| Privacy implies generalization (`thm:dpgen`) | A sealed envelope: if each party's release hides their block, the released model cannot have memorized it, so train/test gap is `≤ e^ε - 1` with no dependence on `T` or `n` | A party's release depends on other parties' blocks (server sees raw data): the exchangeability argument breaks and memorization returns | None on the device — it is a property of the protocol wiring, which is why the manuscript prefers it over capacity arguments |
| End-to-end excess risk (`thm:upper`) | Two bills itemized: a statistical bill `√(T/n)` for learning at all, and a privacy bill `T/(εn)` for learning privately; privacy is free once `ε ≳ √(T/n)` | Sensitivity not exactly `1/n` (unbounded loss): the exponential mechanism's exact `ε` accounting fails | The mechanism enumerates the grid (`(2m+1)^T`) — a theoretical device; on hardware the output-perturbation variant is the runnable mechanism |
| Private minimax lower bound (`thm:privlower`) | A customs tariff: flipping one of `T` hidden bits changes the data detectably, but an `ε`-DP release may react only `e^ε`-fold per coordinate, so someone must pay `T/(8εn)` | Neighbour definition weakened (e.g. parties not independent): the coupling step `Mε·nγ/T` no longer bounds the reaction | None — it is a floor every device/protocol must respect, including hardware-in-the-loop training (§H5) |
| Statistical minimax lower bound (`thm:statlower`) | A needle tax: one record names the flipped gate only with probability `1/T`, so `√(T/n)` is charged even with no privacy at all | Records not i.i.d. (within-party correlation): the `χ²` tensorization changes — this is exactly the client-level section's subject | None — a floor on samples, hence on total shots across the campaign |
| Client-level saturation (`thm:clientsaturating`) | A per-party locked door: at `γ = 1` the bound is `½(1 - εm)` and — unlike the record-level `T/(8εn)` — it does not decay as `n` grows at fixed party count and fixed `ε`, because insensitivity to one whole party destroys the signal no matter how much pooled data there is | Quoting it when `ε·m ≥ 1` (right-hand side `≤ 0`, vacuous), or reading a blanket `T/(εm)` into the i.i.d.-records model, where the manuscript states that reading is false | Party/block sizing: few parties with large blocks hurt at any `n`; informs how many parties must actually hold data before client-level claims bite |
| Shot noise is a DP mechanism (`thm:shotdp`, `prop:fedsens`) | A noisy photocopier: one record moves the true probability by `Δ = 1/n`, and with a probability floor `μ` the `N`-shot count's likelihood ratio is capped at `(1 + Δ/μ)^N` — free privacy while `N ≤ εμn` | Outcomes correlated across shots (drift, crosstalk), or `p_S` outside `[μ, 1-μ]`: independence and the floor both fail — this is what plan H4 tests on IQM | `N` shots per release is the whole cost; the H4 script (`hardware/iqm/`) measures whether a real device's shots behave this way |
| Shot constants are exact (`thm:shotexact`) | The photocopier's worst page is the all-`+1` sheet: its likelihood ratio `(p_S/p_{S'})^N` saturates the bound, so no smaller constant can be promised in general | Extreme neighbours `p = μ, μ + Δ` not realizable for the estimator in use: the federated form shows the floor itself tightens `Δ` to `(1-2μ)/n` | None beyond `thm:shotdp`; exactness is what makes the H4 comparison (theorem bound vs. endpoint loss) a pass/fail test rather than a fit |
| Shots–privacy–accuracy budget (`thm:shotbudget`) | One dial, two gauges: the same `N` that buys privacy (`N ≤ εμn`) starves accuracy (`nN ≳ log(2/δ)/(2t²)`), leaving a shot-error floor `t ≳ (1/n)√(log(2/β)/(2εμ))` in the free regime | Shots not independent across records (shared calibration/device state): Hoeffding over `nN` outcomes overstates concentration — cf. the batching caveat in `hardware/iqm/README.md` | Total shot budget `n·N` per evaluation; on IQM this is the queue-time driver, hence the quick/full presets |
| Barren-plateau obstruction (`thm:plateau`) | A flat desert with a privacy toll booth: resolving a signal of size `G` to accuracy `G/2` (probability `≥ 2/3`, `0 < ε ≤ 1/8`) needs `n ≥ 1/(8εG)` records — with `G = 2^-Ω(q)` on a plateau, `n` grows exponentially in qubits | Quoting it for a scheme that never has to *resolve* the gradient (the theorem models gradient release as mean estimation on bits with sensitivity fixed by `‖O‖`): the manuscript states this caveat explicitly | Gradient-estimation shots scale against `1/G`; the `kaggle/` barren sweep measures how gradient variance decays with qubits in simulation |

## How to use this gate

Before adding or editing a headline theorem in `main.tex`, add its row here
first and check the manuscript text answers all three questions for a
non-specialist reader. If (2) cannot be stated, the hypotheses are probably
not yet explicit enough for `VERIFICATION.md`. If (3) cannot be stated, the
result should not be quoted in the hardware plan (`plan/experiment_plan.tex`)
as if it were runnable on a device.
