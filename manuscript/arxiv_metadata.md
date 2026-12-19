# arXiv submission metadata (suggested)

Fill the arXiv upload form from this sheet; the source bundle is
`arxiv_submission.zip`, built and self-checked by
`python scripts/make_arxiv.py --check`.

## Title

How well does a privately, collaboratively trained quantum model perform on
unseen data? A two-sided excess-risk theory for federated differentially
private variational quantum learning

## Authors

Sarfaraj Khan, Jasmine Sultana, Soamdeep Singha, Pabitra Pal, Partha Chowdhuri,
Debayan Ganguly

## Primary category

- `quant-ph` (Quantum Physics)

Cross-list:

- `cs.LG` (Machine Learning)

## Abstract

Several parties hold private data and wish to train a variational quantum circuit collaboratively
under a differential-privacy constraint. How accurately can the released model be expected to
perform on unseen data? Existing generalization theory for variational models prices circuit
capacity but not privacy; private-learning theory prices privacy but carries no quantum structure;
and the federated quantum machine learning literature that combines the two is empirical and states
no population-risk guarantee. We give a two-sided answer for an explicit variational hypothesis
class. For a circuit with T trainable gates and parameters in the cube [-B,B]^T, trained on n
pooled records split among parties that each privatize their own block, we exhibit an
eps-differentially private algorithm whose excess population risk relative to every parameter of
the cube is, with probability at least 1-delta and with no convexity assumed,
O~(sqrt(T/n)) + O~(T/(eps n)). In the same hypothesis class and in the i.i.d. minimax setting we
prove matching impossibility results: every eps-differentially private learner suffers excess
population risk at least T/(8 eps n), and every learner at all suffers at least (3/40)sqrt(T/n).
The privacy lower bound survives the relaxation to approximate privacy: for 0<eps<=1 and
delta<=eps, every (eps,delta)-differentially private learner suffers at least T/(24 eps n).
The private lower bounds rest on a coupling form of group privacy that removes the vacuous
worst-case factor exp(n eps) blocking the passage from a fixed hard data set to i.i.d. sampling.
Two results are specific to quantum devices: releasing a raw N-shot count is exactly
N log(1+Delta/mu)-differentially private with an optimal constant, and with the federated
sensitivity 1/n no artificial noise is required when N <= eps mu n, while the same N controls the
estimation error of the measured risk. Every theorem is machine-checked in Lean 4 with no sorry
and no added axioms. (Full abstract in main.tex; this box must be <= 1920 characters.)
