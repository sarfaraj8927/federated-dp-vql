#!/usr/bin/env bash
# Cheap, dependency-free checks. Run before committing a change to the manuscript or the docs.
# Tier-0 (Termux-runnable) gates only: the kernel audit lives in CI
# (.github/workflows/verify.yml); never claim a lake build from here.
set -euo pipefail
cd "$(dirname "$0")/.."

echo "== static scan: zero sorry/admit/custom axiom in Lean sources =="
if grep -rnE '\b(sorry|admit|sorryAx)\b' RequestProject/; then
  echo "CRITICAL: unresolved sorry/admit detected"; exit 1
fi
if grep -rnE '^[[:space:]]*axiom[[:space:]]' RequestProject/; then
  echo "CRITICAL: custom axiom declaration detected"; exit 1
fi
echo "ok"

echo "== manuscript tables vs results_v2.json =="
python3 experiments/reconcile.py --strict

echo "== claim map vs Lean declarations (namespace-aware) =="
python3 experiments/check_claim_map.py

echo "== concrete-instance recomputations vs Lean numeric instances =="
python3 experiments/check_instances.py

echo "== shot-budget frontier =="
python3 experiments/exp_shot_frontier.py >/dev/null
echo "ok"

echo "== Python syntax (experiments/, kaggle/, hardware/iqm/) =="
python3 -m py_compile experiments/*.py kaggle/*.py hardware/iqm/*.py
echo "ok"

echo "== hardware synthetic smokes (H2 fidelity + H3 device-eval on public Iris) =="
SMOKE_DIR="$(python3 -c 'import tempfile; print(tempfile.mkdtemp(prefix="h4smoke_"))')"
trap 'rm -rf "$SMOKE_DIR"' EXIT
python3 hardware/iqm/exp_h2_fidelity.py --mode synthetic --vectors 3 --shots 64 \
  --cal-shots 50 --out "$SMOKE_DIR/h2.json" >/dev/null
python3 hardware/iqm/exp_h3_device_eval.py --mode synthetic --theta-random-seed 5 \
  --max-records 4 --shots 64 --cal-shots 50 --bootstrap 50 --b 0.03 \
  --out "$SMOKE_DIR/h3.json" >/dev/null
echo "ok"

echo "== JSON validity (canonical results + Kaggle notebook) =="
python3 - <<'PYEOF'
import glob, json, sys
bad = []
for path in sorted(glob.glob("experiments/*.json")) + ["kaggle/kaggle_gpu_experiments.ipynb"]:
    try:
        with open(path, encoding="utf-8") as fh:
            json.load(fh)
    except Exception as exc:
        bad.append(f"{path}: {exc}")
if bad:
    print("INVALID JSON:")
    print("\n".join(bad))
    sys.exit(1)
print("ok")
PYEOF

echo "== forbidden promotional claim scan (manuscript) =="
# 'quantum advantage' is never an admissible claim in this repo (AGENTS.md).
# 'optimal'/'efficient' occur only in proved/prior-art/aspirational contexts;
# they are counted for human review, not gated here.
if grep -niE 'quantum advantage' manuscript/main.tex; then
  echo "CRITICAL: forbidden unproved claim in manuscript"; exit 1
fi
for w in optimal efficient; do
  n=$(grep -oiE "\b$w\b" manuscript/main.tex | wc -l)
  echo "review-count $w: $n (must each be proved, prior-art, or aspirational -- check by eye)"
done

echo "== canonical-results hazard guard =="
if git diff --quiet -- experiments/results_v2.json experiments/REPORT.txt 2>/dev/null; then
  echo "ok (canonical results match HEAD)"
else
  echo "WARNING: experiments/results_v2.json and/or REPORT.txt differ from HEAD."
  echo "         run_all.py overwrites them; restore with 'git checkout -- experiments/'"
  echo "         unless this change is a deliberate, reviewed regeneration."
fi
echo "ok"
