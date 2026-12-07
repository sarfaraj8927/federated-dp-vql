#!/usr/bin/env bash
# Cheap, dependency-free checks. Run before committing a change to the manuscript or the docs.
set -euo pipefail
cd "$(dirname "$0")/.."

echo "== manuscript tables vs results_v2.json =="
python3 experiments/reconcile.py --strict

echo "== claim map vs Lean declarations =="
python3 experiments/check_claim_map.py

echo "== shot-budget frontier =="
python3 experiments/exp_shot_frontier.py >/dev/null
echo "ok"
