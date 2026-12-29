# IQM Garnet calibration snapshot (2026-12-29)

Extracted from a `use_metrics=True` backend on Resonance (calibration set
`e8bdd568-22ac-49fd-90a5-e096d220be55`, the same set used by all device runs in
`results/`). CZ errors below are the target's `InstructionProperties.error`
per coupling edge (native CZ duration 40 ns throughout).

## Per-edge CZ errors

| Edge | Error | Edge | Error |
|---|---|---|---|
| QB16–QB20 | 0.00369 | QB12–QB11 | 0.01933 |
| QB19–QB15 | 0.00393 | QB4–QB1 | 0.02644 |
| QB16–QB17 | 0.00425 | QB2–QB5 | 0.03006 |
| QB10–QB9 | 0.00530 | QB2–QB1 | 0.03655 |
| QB16–QB15 | 0.00544 | QB19–QB20 | 0.03740 |
| QB14–QB18 | 0.00559 | QB4–QB3 | 0.00629 |
| QB4–QB5 | 0.00615 | QB4–QB9 | 0.00660 |
| QB19–QB18 | 0.00685 | QB6–QB5 | 0.00740 |
| QB16–QB11 | 0.00739 | QB8–QB13 | 0.00883 |
| QB8–QB9 | 0.00910 | QB10–QB15 | 0.00931 |
| QB14–QB13 | 0.01041 | QB8–QB3 | 0.01078 |
| QB10–QB11 | 0.01121 | QB14–QB9 | 0.01118 |
| QB6–QB7 | 0.01129 | QB12–QB7 | 0.01249 |
| QB10–QB5 | 0.01324 | QB6–QB11 | 0.01345 |
| QB12–QB17 | 0.01510 | QB14–QB15 | 0.01679 |

Full edge list (30 edges): QB1:{QB2,QB4}, QB2:{QB1,QB5}, QB3:{QB4,QB8},
QB4:{QB1,QB3,QB5,QB9}, QB5:{QB2,QB4,QB6,QB10}, QB6:{QB5,QB7,QB11},
QB7:{QB6,QB12}, QB8:{QB3,QB9,QB13}, QB9:{QB4,QB8,QB10,QB14},
QB10:{QB5,QB9,QB11,QB15}, QB11:{QB6,QB10,QB12,QB16},
QB12:{QB7,QB11,QB17}, QB13:{QB8,QB14}, QB14:{QB9,QB13,QB15,QB18},
QB15:{QB10,QB14,QB16,QB19}, QB16:{QB11,QB15,QB17,QB20},
QB17:{QB12,QB16}, QB18:{QB14,QB19}, QB19:{QB15,QB18,QB20},
QB20:{QB16,QB19}. Notably QB2–QB3 is not an edge (the QB1–QB4 chain still
needed routing there), while QB4–QB1 is native.

## Best connected 4-qubit paths (summed CZ error)

1. QB19–QB15–QB16–QB20 — 0.01306 (edges 0.00393 + 0.00544 + 0.00369)
2. QB17–QB16–QB15–QB19 — 0.01361
3. QB16–QB15–QB19–QB18 — 0.01622
4. QB14–QB18–QB19–QB15 — 0.01637

For comparison, the measured QB1–QB2–QB3–QB4 chain traverses errors 0.0366
(QB1–QB2) and 0.0063 (QB3–QB4) plus a routed QB2–QB3 link.

## How it was obtained

`IQMProvider(url, quantum_computer="garnet").get_backend(calibration_set_id=..., use_metrics=True)`
populates the target's per-edge `InstructionProperties` (duration 40 ns,
error as above); without `use_metrics=True` all properties are `None`.
No jobs were submitted to extract this (free metadata read).
