#!/usr/bin/env python3
"""H4: shot noise as a privacy mechanism on IQM hardware (two-neighbour test).

This script implements phase H4 of ``plan/experiment_plan.tex``.  It is a
device-measurement test of the per-release shot-noise privacy law on fixed
synthetic data, **not** a variational-circuit training run:

* one qubit is prepared in an amplitude-encoded Bernoulli state
  ``RY(2 asin(sqrt(p)))|0>`` whose outcome ``'1'`` has ideal probability
  ``p = k/n`` (pooled observable ``f = 2x - 1`` in ``[-1, 1]``);
* two neighbouring pooled data sets differ in one record, so
  ``p_B - p_A = Delta = 1/n`` (defaults: ``n=200``, ``p_A=0.30``,
  ``p_B=0.305``, ``Delta=0.005``, ``mu=0.25``, ``eps_target=1.0``, and
  free-privacy threshold ``eps*mu*n = 50`` shots);
* raw per-shot records are stored in shot order at several shot counts ``N``
  around the threshold, together with pre/post readout calibration circuits;
* the analysis estimates the readout flip rates ``r0 = P(1|0)`` and
  ``r1 = P(0|1)``, checks the interval hypothesis with
  ``mu_r = (1-2r)mu + r`` and ``Delta_r = (1-2r)Delta``, compares the theorem
  bound ``N log(1 + Delta_r/mu_r)`` with the exact endpoint pair binomial
  privacy loss, and tests the independent-shot model with Pearson chi-square
  goodness-of-fit (greedy expected-count >= 5 bins, ``df = bins - 2``) and a
  lag-1 serial-correlation test.

Three execution modes are provided:

``synthetic``
    Pure standard-library simulation with a configurable symmetric readout
    error (default 0.02).  It runs anywhere (including the authoring Termux
    environment) and writes a manifest/raw-record JSON with
    ``is_hardware_result: false``.  It is a code-path and analysis check.

``fake``
    Local noisy simulation on an IQM fake backend (``IQMFakeGarnet``,
    ``IQMFakeApollo``, ``IQMFakeAdonis``, ``IQMFakeAphrodite``,
    ``IQMFakeDeneb``) using that backend's ``noise_model`` in Qiskit Aer with
    ``memory=True``.  Requires ``iqm-client[qiskit]``; see
    ``hardware/iqm/README.md``.  Also sets ``is_hardware_result: false``.

``device``
    Execution on IQM Resonance (or an on-premises IQM server) through the
    current ``iqm-client`` Qiskit adapter (``IQMProvider``).  Authentication
    comes from the environment (``IQM_TOKEN`` or ``IQM_TOKENS_FILE``); no token
    is accepted on the command line or stored in the output.  Only a completed
    ``device`` run has ``is_hardware_result: true``.

Threat model and standing decision
----------------------------------
This experiment follows route (i) of ``Rule 1`` in
``plan/experiment_plan.tex``: public or synthetic data only.  No private
records leave the host and no privacy budget is spent.  In any deployment the
formal privacy budget is carried by a classical discrete mechanism
(``QML.DP.dlap``, seeded on the host); device shot noise is measured as
additional, unclaimed privacy and is not counted in the formal budget.

Outputs
-------
The runner writes only the path passed to ``--out`` (and an optional
``<out>.partial.json`` checkpoint that is removed after a successful run).
The canonical folder ``experiments/`` is never touched.  The analysis is a
pure function of the manifest plus raw records: every raw shot string lives in
``jobs[].circuits[].memory``.

Honest status
-------------
The synthetic path is executable with the Python standard library.  The fake
and device paths are written against the current IQM/GitHub API
(``iqm-client>=37.1.0`` with Qiskit extras) and were not executed on IQM
hardware in the authoring environment.  Do not describe a synthetic or fake
JSON as hardware evidence.
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import math
import os
import platform
import random
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.dirname(os.path.dirname(HERE))

SCHEMA_VERSION = "1.0"
EXPERIMENT_NAME = "H4_shot_noise_privacy_iqm"
PI = math.pi
Z_95 = 1.959963984540054

PRESETS = {
    "quick": {
        "shots": [8, 16, 32, 64, 128, 256],
        "repeats": 25,
        "cal_shots": 1000,
    },
    "full": {
        "shots": [16, 32, 64, 128, 256, 512, 1024],
        "repeats": 200,
        "cal_shots": 3000,
    },
}

FAKE_BACKENDS = {
    "garnet": "IQMFakeGarnet",
    "apollo": "IQMFakeApollo",
    "adonis": "IQMFakeAdonis",
    "aphrodite": "IQMFakeAphrodite",
    "deneb": "IQMFakeDeneb",
}

DEFAULT_N = 200
DEFAULT_K_A = 60
DEFAULT_K_B = 61
DEFAULT_MU = 0.25
DEFAULT_EPS_TARGET = 1.0
DEFAULT_SEED = 17
DEFAULT_R_SYN = 0.02
DEFAULT_BOOTSTRAP = 2000


# ---------------------------------------------------------------------------
# small utilities
# ---------------------------------------------------------------------------


def utc_now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def git_commit():
    try:
        out = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=REPO_ROOT, stderr=subprocess.DEVNULL
        )
        return out.decode().strip()
    except Exception:
        return None


def package_version(name):
    try:
        from importlib.metadata import version

        return version(name)
    except Exception:
        return None


def environment_info():
    return {
        "timestamp_utc": utc_now(),
        "python": sys.version.split()[0],
        "platform": platform.platform(),
        "git_commit": git_commit(),
        "command": " ".join(sys.argv),
        "packages": {
            "qiskit": package_version("qiskit"),
            "qiskit-aer": package_version("qiskit-aer"),
            "iqm-client": package_version("iqm-client"),
        },
    }


def atomic_json_dump(obj, path):
    directory = os.path.dirname(os.path.abspath(path))
    os.makedirs(directory, exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(obj, f, indent=2, allow_nan=False)
        f.write("\n")
    os.replace(tmp, path)


def load_json(path):
    with open(path, encoding="utf-8") as f:
        return json.load(f)


def derive_seed(base_seed, label):
    """Deterministic 63-bit seed from a base seed and a text label (SHA-256)."""
    digest = hashlib.sha256(("%d:%s" % (int(base_seed), label)).encode("utf-8")).digest()
    return int.from_bytes(digest[:8], "big") & ((1 << 63) - 1)


def parse_int_list(text):
    vals = []
    for tok in text.split(","):
        tok = tok.strip()
        if tok:
            vals.append(int(tok))
    if not vals:
        raise ValueError("empty comma-separated integer list")
    return vals


def wilson_ci(k, n, z=Z_95):
    """Two-sided Wilson score interval for a binomial proportion."""
    if n <= 0:
        return [0.0, 1.0]
    p = k / n
    den = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / den
    half = z * math.sqrt(p * (1.0 - p) / n + z * z / (4.0 * n * n)) / den
    return [max(0.0, center - half), min(1.0, center + half)]


def _gammaincc(a, x):
    """Regularized upper incomplete gamma Q(a, x), for chi-square survival."""
    if x <= 0.0:
        return 1.0
    if a <= 0.0:
        raise ValueError("a must be positive")
    if x < a + 1.0:
        # Series for P(a, x); return 1 - P.
        ap = a
        term = 1.0 / a
        total = term
        for _ in range(10000):
            ap += 1.0
            term *= x / ap
            total += term
            if abs(term) < abs(total) * 1e-15:
                break
        log_pref = -x + a * math.log(x) - math.lgamma(a)
        p = total * math.exp(log_pref)
        return max(0.0, min(1.0, 1.0 - p))
    # Lentz continued fraction for Q(a, x).
    tiny = 1e-300
    b = x + 1.0 - a
    c = 1.0 / tiny
    d = 1.0 / b if abs(b) > tiny else 1.0 / tiny
    h = d
    for i in range(1, 10000):
        an = -i * (i - a)
        b += 2.0
        d = an * d + b
        if abs(d) < tiny:
            d = tiny
        c = b + an / c
        if abs(c) < tiny:
            c = tiny
        d = 1.0 / d
        delta = d * c
        h *= delta
        if abs(delta - 1.0) < 1e-15:
            break
    log_pref = -x + a * math.log(x) - math.lgamma(a)
    return max(0.0, min(1.0, math.exp(log_pref) * h))


def chi2_sf(stat, df):
    """Survival function P(Chi^2_df >= stat)."""
    if df <= 0 or stat < 0:
        return None
    if stat == 0:
        return 1.0
    return _gammaincc(df / 2.0, stat / 2.0)


def binom_logpmf(n, k, p):
    if not (0.0 < p < 1.0):
        raise ValueError("p must lie strictly inside (0, 1)")
    return (
        math.lgamma(n + 1)
        - math.lgamma(k + 1)
        - math.lgamma(n - k + 1)
        + k * math.log(p)
        + (n - k) * math.log(1.0 - p)
    )


def binom_pmf(n, k, p):
    return math.exp(binom_logpmf(n, k, p))


def exact_endpoint_pair_privacy_loss(n, p, q):
    """Exact max_k |log P_p(k) - log P_q(k)| for two Binomial(n, .) laws.

    The log-likelihood ratio is linear in k, so the maximum absolute value is
    attained at k=0 or k=n:
    ``max(|n log(q/p)|, |n log((1-q)/(1-p))|)``.
    """
    if not (0.0 < p < 1.0 and 0.0 < q < 1.0):
        raise ValueError("p and q must lie strictly inside (0, 1)")
    return max(abs(n * math.log(q / p)), abs(n * math.log((1.0 - q) / (1.0 - p))))


def fisher_exact_two_sided(table):
    """Two-sided Fisher exact test for a 2x2 table [[a, b], [c, d]]."""
    a, b = table[0]
    c, d = table[1]
    row1 = a + b
    row2 = c + d
    col1 = a + c
    n = row1 + row2
    if n == 0 or row1 == 0 or row2 == 0 or col1 == 0 or col1 == n:
        return 1.0

    def logp(x):
        return (
            math.lgamma(col1 + 1)
            - math.lgamma(x + 1)
            - math.lgamma(col1 - x + 1)
            + math.lgamma(n - col1 + 1)
            - math.lgamma(row1 - x + 1)
            - math.lgamma(row2 - (col1 - x) + 1)
            - (math.lgamma(n + 1) - math.lgamma(row1 + 1) - math.lgamma(row2 + 1))
        )

    lo = max(0, row1 - (n - col1))
    hi = min(row1, col1)
    p_obs = math.exp(logp(a))
    total = 0.0
    tol = p_obs * (1.0 + 1e-12) + 1e-300
    for x in range(lo, hi + 1):
        px = math.exp(logp(x))
        if px <= tol:
            total += px
    return max(0.0, min(1.0, total))


def percentile(sorted_vals, q):
    if not sorted_vals:
        return None
    if len(sorted_vals) == 1:
        return sorted_vals[0]
    pos = (len(sorted_vals) - 1) * q
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    if lo == hi:
        return sorted_vals[lo]
    frac = pos - lo
    return sorted_vals[lo] * (1.0 - frac) + sorted_vals[hi] * frac


def bootstrap_ci95(values):
    vals = sorted(values)
    return [percentile(vals, 0.025), percentile(vals, 0.975)]


def holm_adjust(entries, alpha=0.05):
    """Attach Holm-Bonferroni adjusted p-values and rejections to entries.

    ``entries`` is a list of dicts with ``test_id`` and ``p_value`` (or None).
    Entries with ``p_value is None`` are outside the family.  Returns the Holm
    family size.
    """
    finite = [e for e in entries if e.get("p_value") is not None]
    m = len(finite)
    for e in entries:
        e["in_holm_family"] = e.get("p_value") is not None
        e["p_holm"] = None
        e["reject_holm_0.05"] = False
        e["holm_rank"] = None
    order = sorted(finite, key=lambda e: (e["p_value"], e["test_id"]))
    running = 0.0
    for rank, e in enumerate(order, start=1):
        adjusted = min(1.0, (m - rank + 1) * e["p_value"])
        running = max(running, adjusted)
        e["p_holm"] = running
        e["holm_rank"] = rank
        e["reject_holm_0.05"] = bool(running <= alpha)
    for e in entries:
        if "holm_family_size" not in e:
            e["holm_family_size"] = m
        elif e["in_holm_family"]:
            e["holm_family_size"] = m
    return m


# ---------------------------------------------------------------------------
# configuration, circuits and job planning
# ---------------------------------------------------------------------------


def build_config(args):
    preset = PRESETS[args.preset]
    shots = parse_int_list(args.shots) if args.shots else list(preset["shots"])
    shots = sorted(set(shots))
    if any(n <= 1 for n in shots):
        raise SystemExit("every shot count must be at least 2")
    repeats = int(args.repeats if args.repeats is not None else preset["repeats"])
    cal_shots = int(args.cal_shots if args.cal_shots is not None else preset["cal_shots"])
    if repeats < 1 or cal_shots < 1:
        raise SystemExit("repeats and cal-shots must be positive")
    n = int(args.n if args.n is not None else DEFAULT_N)
    k_a = int(args.k_a if args.k_a is not None else DEFAULT_K_A)
    k_b = int(args.k_b if args.k_b is not None else DEFAULT_K_B)
    mu = float(args.mu if args.mu is not None else DEFAULT_MU)
    eps_target = float(args.eps_target if args.eps_target is not None else DEFAULT_EPS_TARGET)
    seed = int(args.seed if args.seed is not None else DEFAULT_SEED)
    bootstrap = int(args.bootstrap if args.bootstrap is not None else DEFAULT_BOOTSTRAP)
    if bootstrap < 10:
        raise SystemExit("--bootstrap must be at least 10")
    r_syn = float(args.r_syn if args.r_syn is not None else DEFAULT_R_SYN)
    if not (0.0 <= r_syn <= 0.5):
        raise SystemExit("--r-syn must lie in [0, 0.5]")
    if n < 1 or not (0 <= k_a < n) or not (0 <= k_b < n):
        raise SystemExit("require n >= 1 and 0 <= k_A, k_B < n")
    if k_b != k_a + 1:
        raise SystemExit("neighbouring data sets require k_B = k_A + 1 (one-record change)")
    p_a = k_a / n
    p_b = k_b / n
    delta = 1.0 / n
    if not (0.0 < mu < 0.5):
        raise SystemExit("mu must lie in (0, 0.5)")
    if eps_target <= 0.0:
        raise SystemExit("eps-target must be positive")
    if not (mu <= p_a <= 1.0 - mu and mu <= p_b <= 1.0 - mu):
        raise SystemExit(
            "p_A and p_B must both lie in [mu, 1-mu]; got p_A=%.6g, p_B=%.6g, mu=%.6g"
            % (p_a, p_b, mu)
        )
    threshold = eps_target * mu * n
    derived = {
        "data_job_order": derive_seed(seed, "data_job_order"),
        "circuit_order_by_N": {
            str(nn): derive_seed(seed, "circuit_order_N%d" % nn) for nn in shots
        },
        "bootstrap": derive_seed(seed, "bootstrap"),
    }
    cfg = {
        "preset": args.preset,
        "model": {
            "n": n,
            "k_A": k_a,
            "k_B": k_b,
            "p_A_ideal": p_a,
            "p_B_ideal": p_b,
            "sensitivity_Delta": delta,
            "mu": mu,
            "eps_target": eps_target,
            "free_shot_threshold_eps_mu_n": threshold,
            "neighbour_rule": "k_B = k_A + 1; one-record replacement gives p_B - p_A = 1/n",
            "observable": "f(x) = 2x - 1 in [-1, 1]; success probability p = (1 + mean f)/2 = k/n",
        },
        "shot_grid": shots,
        "repeats": repeats,
        "cal_shots": cal_shots,
        "seed": seed,
        "derived_seeds": derived,
        "bootstrap_replicates": bootstrap,
        "bootstrap_confidence": 0.95,
        "bootstrap_seed": derived["bootstrap"],
        "shot_design_rule": {
            "name": "H4 free-privacy threshold sweep",
            "threshold_rule": (
                "N <= eps_target * mu * n is the single-release free-privacy threshold of "
                "QML.DP.shotNoise_free_privacy_federated (plan/experiment_plan.tex H4)"
            ),
            "threshold": threshold,
            "shots_at_or_below_threshold": [nn for nn in shots if nn <= threshold],
            "shots_above_threshold": [nn for nn in shots if nn > threshold],
            "purpose": (
                "raw per-shot records for binomial GOF, lag-1 serial correlation, "
                "readout calibration and privacy-constant comparison; this is not a "
                "QML.shotCount_design held-out-risk campaign"
            ),
            "total_shots_formula": "2 * repeats * sum(shot_grid) + 4 * cal_shots",
            "total_shots_planned": 2 * repeats * sum(shots) + 4 * cal_shots,
            "jobs_planned": len(shots) + 2,
        },
        "planned_job_kinds": (
            "calibration_pre, one data job per N in shuffled order, calibration_post"
        ),
    }
    if args.mode == "synthetic":
        cfg["synthetic_readout_error"] = r_syn
    return cfg


def qasm_synthetic_single(template_id, p=None):
    lines = [
        "OPENQASM 2.0;",
        'include "qelib1.inc";',
        "qreg q[1];",
        "creg c[1];",
    ]
    ops = []
    if template_id == "cal1":
        lines.append("x q[0];")
        ops.append({"name": "x", "params": [], "qubit": "synthetic_q0", "physical_qubit_index": 0})
    elif template_id in ("data_A", "data_B"):
        theta = 2.0 * math.asin(math.sqrt(p))
        lines.append("ry(%.17g) q[0];" % theta)
        ops.append(
            {
                "name": "ry",
                "params": [theta],
                "qubit": "synthetic_q0",
                "physical_qubit_index": 0,
            }
        )
    lines.append("measure q[0] -> c[0];")
    ops.append(
        {"name": "measure", "params": [], "qubit": "synthetic_q0", "physical_qubit_index": 0}
    )
    return "\n".join(lines) + "\n", ops


def make_assertions():
    return {
        "C1_trainable_gate_count": {
            "logical": 0,
            "transpiled": 0,
            "passed": True,
            "note": "fixed state preparation; the circuit has no trainable parameter",
        },
        "C2_parameter_shift_rule": {
            "applicable": False,
            "passed": None,
            "note": "not applicable: there is no trainable gate and no gradient is estimated",
        },
        "C3_light_cone_size": {
            "logical": 1,
            "transpiled": 1,
            "passed": True,
            "note": "single-qubit observable; the transpiled/submitted circuit has no two-qubit gate",
        },
    }


def build_synthetic_templates(config, qubit_name="synthetic_q0", phys_idx=0):
    model = config["model"]
    specs = [
        ("cal0", "calibration_prepare_0", None, 0.0, "identity", None),
        ("cal1", "calibration_prepare_1", None, 1.0, "X", None),
        ("data_A", "neighbour_dataset_A", "A", model["p_A_ideal"],
         "RY(2*asin(sqrt(p_A)))", model["p_A_ideal"]),
        ("data_B", "neighbour_dataset_B", "B", model["p_B_ideal"],
         "RY(2*asin(sqrt(p_B)))", model["p_B_ideal"]),
    ]
    templates = []
    for template_id, purpose, dataset, ideal_p, prep, encoded_p in specs:
        qasm, ops = qasm_synthetic_single(template_id, encoded_p)
        templates.append(
            {
                "template_id": template_id,
                "purpose": purpose,
                "dataset": dataset,
                "preparation": prep,
                "encoded_probability": encoded_p,
                "ideal_success_probability": ideal_p,
                "logical_qasm": qasm,
                "transpiled_qasm": qasm,
                "logical_qasm_format": "qasm2",
                "transpiled_qasm_format": "qasm2",
                "qasm_format": "qasm2",
                "layout": {
                    "virtual_qubit": 0,
                    "physical_qubit_index": phys_idx,
                    "qubit_name": qubit_name,
                    "initial_layout_physical_indices": [phys_idx],
                    "note": "synthetic ideal execution; readout error is applied by the sampler",
                },
                "transpiled_operations": ops,
                "assertions": make_assertions(),
            }
        )
    return templates, {}


def _qasm_export(qc):
    try:
        from qiskit.qasm2 import dumps as qasm2_dumps

        return qasm2_dumps(qc), "qasm2"
    except Exception as exc2:
        try:
            from qiskit import qasm3

            return qasm3.dumps(qc), "qasm3"
        except Exception as exc3:
            return None, "unavailable: %s; %s" % (exc2, exc3)


def _transpile_one(logical_qc, backend, phys_idx, qubit_name, seed):
    """Transpile a 1q circuit, relocate into a full-width physical circuit."""
    from qiskit import QuantumCircuit, transpile

    transpiled = transpile(
        logical_qc,
        backend=backend,
        initial_layout=[int(phys_idx)],
        optimization_level=0,
        seed_transpiler=int(seed),
    )
    layout = getattr(transpiled, "layout", None)
    if layout is None:
        raise RuntimeError("transpiled circuit has no layout object")
    initial = layout.initial_index_layout(filter_ancillas=True)
    if not initial or initial[0] is None or int(initial[0]) != int(phys_idx):
        raise RuntimeError(
            "layout assertion failed: virtual 0 maps to %r, expected physical %d"
            % (initial, int(phys_idx))
        )
    copied_ops = []
    active_indices = set()
    measure_count = 0
    for inst in transpiled.data:
        op = inst.operation
        name = op.name
        if name in ("barrier", "delay"):
            continue
        if len(inst.qubits) != 1:
            raise RuntimeError(
                "layout assertion failed: transpiled circuit contains a %d-qubit operation %r"
                % (len(inst.qubits), name)
            )
        src_idx = transpiled.find_bit(inst.qubits[0]).index
        active_indices.add(int(src_idx))
        if name == "measure":
            measure_count += 1
            continue
        if name in ("reset", "if_else") or getattr(op, "condition", None) is not None:
            raise RuntimeError("unsupported non-unitary/conditional operation %r" % name)
        if op.num_qubits != 1:
            raise RuntimeError("non-single-qubit operation %r" % name)
        copied_ops.append(op)
    if measure_count != 1:
        raise RuntimeError("expected exactly one measurement, found %d" % measure_count)

    num_qubits = int(backend.num_qubits)
    if int(phys_idx) < 0 or int(phys_idx) >= num_qubits:
        raise RuntimeError("physical qubit index out of range for backend")
    full = QuantumCircuit(num_qubits, 1, name=logical_qc.name)
    for op in copied_ops:
        full.append(op, [full.qubits[int(phys_idx)]])
    full.measure(int(phys_idx), 0)

    for inst in full.data:
        if len(inst.qubits) > 1:
            raise RuntimeError("submitted circuit contains a multi-qubit operation")
    ops_manifest = []
    for inst in full.data:
        op = inst.operation
        if op.name == "barrier":
            continue
        params = []
        for val in getattr(op, "params", []):
            try:
                params.append(float(val))
            except Exception:
                params.append(str(val))
        ops_manifest.append(
            {
                "name": op.name,
                "params": params,
                "qubit": qubit_name,
                "physical_qubit_index": int(phys_idx),
            }
        )
    return full, {
        "initial_layout_physical_indices": [int(x) if x is not None else None for x in initial],
        "transpiled_active_qubit_indices_before_relocation": sorted(active_indices),
        "transpiled_num_qubits_before_relocation": int(transpiled.num_qubits),
        "submitted_num_qubits": num_qubits,
        "transpiled_operations": ops_manifest,
        "gate_sequence": [op.name for op in copied_ops],
    }


def build_qiskit_templates(backend, phys_idx, qubit_name, config):
    from qiskit import QuantumCircuit

    model = config["model"]
    specs = [
        ("cal0", "calibration_prepare_0", None, 0.0, "identity", None),
        ("cal1", "calibration_prepare_1", None, 1.0, "X", None),
        ("data_A", "neighbour_dataset_A", "A", model["p_A_ideal"],
         "RY(2*asin(sqrt(p_A)))", model["p_A_ideal"]),
        ("data_B", "neighbour_dataset_B", "B", model["p_B_ideal"],
         "RY(2*asin(sqrt(p_B)))", model["p_B_ideal"]),
    ]
    templates = []
    runtime = {}
    base_seed = config["seed"]
    for template_id, purpose, dataset, ideal_p, prep, encoded_p in specs:
        logical = QuantumCircuit(1, 1, name="h4_%s_logical" % template_id)
        if template_id == "cal1":
            logical.x(0)
        elif template_id in ("data_A", "data_B"):
            theta = 2.0 * math.asin(math.sqrt(encoded_p))
            logical.ry(theta, 0)
        logical.measure(0, 0)
        logical_qasm, logical_fmt = _qasm_export(logical)
        tseed = derive_seed(base_seed, "transpiler:%s" % template_id) % (2 ** 32 - 1)
        full, details = _transpile_one(logical, backend, phys_idx, qubit_name, tseed)
        full.name = "h4_%s_submitted" % template_id
        transpiled_qasm, transpiled_fmt = _qasm_export(full)
        templates.append(
            {
                "template_id": template_id,
                "purpose": purpose,
                "dataset": dataset,
                "preparation": prep,
                "encoded_probability": encoded_p,
                "ideal_success_probability": ideal_p,
                "transpiler_seed": tseed,
                "logical_qasm": logical_qasm,
                "logical_qasm_format": logical_fmt,
                "transpiled_qasm": transpiled_qasm,
                "transpiled_qasm_format": transpiled_fmt,
                "layout": {
                    "virtual_qubit": 0,
                    "physical_qubit_index": int(phys_idx),
                    "qubit_name": qubit_name,
                    **details,
                },
                "transpiled_operations": details["transpiled_operations"],
                "assertions": make_assertions(),
            }
        )
        runtime[template_id] = full
    return templates, runtime


def build_job_specs(config):
    shots = config["shot_grid"]
    repeats = config["repeats"]
    cal_shots = config["cal_shots"]
    data_order = list(shots)
    random.Random(config["derived_seeds"]["data_job_order"]).shuffle(data_order)

    specs = []

    def cal_job(job_id, kind):
        return {
            "job_id": job_id,
            "kind": kind,
            "shots_per_circuit": cal_shots,
            "circuits": [
                {
                    "circuit_id": "%s_cal0" % job_id,
                    "template_id": "cal0",
                    "dataset": None,
                    "purpose": "readout_0",
                    "repeat": None,
                },
                {
                    "circuit_id": "%s_cal1" % job_id,
                    "template_id": "cal1",
                    "dataset": None,
                    "purpose": "readout_1",
                    "repeat": None,
                },
            ],
        }

    specs.append(cal_job("calibration_pre", "calibration_pre"))
    for nshots in data_order:
        pair_rng = random.Random(config["derived_seeds"]["circuit_order_by_N"][str(nshots)])
        circuits = []
        for rep in range(repeats):
            order = ("A", "B") if pair_rng.random() < 0.5 else ("B", "A")
            for dataset in order:
                circuits.append(
                    {
                        "circuit_id": "data_N%d_%s_r%04d" % (nshots, dataset, rep),
                        "template_id": "data_%s" % dataset,
                        "dataset": dataset,
                        "purpose": "neighbour_A" if dataset == "A" else "neighbour_B",
                        "repeat": rep,
                    }
                )
        specs.append(
            {
                "job_id": "data_N%d" % nshots,
                "kind": "data",
                "shots_per_circuit": nshots,
                "circuits": circuits,
            }
        )
    specs.append(cal_job("calibration_post", "calibration_post"))
    return specs, data_order


def make_device_manifest(mode, args, backend, phys_idx, calibration_set_id):
    if mode == "synthetic":
        return {
            "mode": "synthetic",
            "is_hardware_result": False,
            "device_name": "synthetic_ideal_plus_symmetric_readout",
            "backend_class": "stdlib_simulation",
            "qubit_name": "synthetic_q0",
            "physical_qubit_index": 0,
            "calibration_set_id": "synthetic",
            "requested_calibration_set_id": None,
            "calibration_set_id_source": "synthetic",
            "available_qubit_names": ["synthetic_q0"],
            "device_num_qubits": 1,
            "rng_seeded": True,
            "run_path": "Python random.Random Bernoulli sampler with symmetric readout error",
        }
    info = {
        "mode": mode,
        "is_hardware_result": bool(mode == "device"),
        "device_name": getattr(backend, "name", None),
        "backend_class": backend.__class__.__name__,
        "qubit_name": args.qubit_name,
        "physical_qubit_index": int(phys_idx),
        "calibration_set_id": calibration_set_id,
        "requested_calibration_set_id": args.calibration_set_id,
        "calibration_set_id_source": "backend",
        "device_num_qubits": int(getattr(backend, "num_qubits", 0)),
        "rng_seeded": bool(mode == "fake"),
    }
    if mode == "fake":
        info.update(
            {
                "fake_backend": args.fake_backend,
                "run_path": (
                    "qiskit_aer.AerSimulator(noise_model=fake_backend.noise_model, "
                    "memory=True, seed_simulator=...)"
                ),
            }
        )
    else:
        info.update(
            {
                "quantum_computer": (
                    args.quantum_computer or os.environ.get("IQM_QUANTUM_COMPUTER")
                ),
                "server_url": args.url or os.environ.get("IQM_SERVER_URL"),
                "use_timeslot": bool(args.use_timeslot),
                "run_path": "IQMProvider(url, quantum_computer).get_backend(...); backend.run(..., memory=True)",
                "auth_mode": (
                    "IQM_TOKEN"
                    if os.environ.get("IQM_TOKEN")
                    else ("IQM_TOKENS_FILE" if os.environ.get("IQM_TOKENS_FILE") else "environment-or-server-default")
                ),
                "token_stored_in_output": False,
            }
        )
    return info


# ---------------------------------------------------------------------------
# execution in the three modes
# ---------------------------------------------------------------------------


def _resolve_backend(mode, args):
    if mode == "synthetic":
        return None, 0, "synthetic_q0", "synthetic"
    if mode == "fake":
        try:
            import iqm.qiskit_iqm as qiskit_iqm
        except Exception as exc:
            raise SystemExit(
                "fake mode requires the current IQM Qiskit adapter. Install with "
                "'pip install -r hardware/iqm/requirements.txt' (see hardware/iqm/README.md). "
                "Import error: %s" % exc
            ) from exc
        cls_name = FAKE_BACKENDS[args.fake_backend]
        factory = getattr(qiskit_iqm, cls_name, None)
        if factory is None:
            raise SystemExit("IQM adapter does not export %s" % cls_name)
        backend = factory()
        try:
            phys_idx = int(backend.qubit_name_to_index(args.qubit_name))
        except Exception as exc:
            raise SystemExit(
                "qubit %r not found on %s; available: %r"
                % (args.qubit_name, cls_name, list(getattr(backend, "physical_qubits", [])))
            ) from exc
        arch = getattr(backend, "architecture", None)
        cal_id = getattr(arch, "calibration_set_id", None)
        if cal_id is None:
            cal_id = getattr(backend, "_calibration_set_id", None)
        return backend, phys_idx, args.qubit_name, None if cal_id is None else str(cal_id)
    try:
        from iqm.qiskit_iqm import IQMProvider
    except Exception as exc:
        raise SystemExit(
            "device mode requires iqm-client with Qiskit extras. Install with "
            "'pip install -r hardware/iqm/requirements.txt'. Import error: %s" % exc
        ) from exc
    if args.url is None and os.environ.get("IQM_SERVER_URL") is None:
        raise SystemExit(
            "device mode needs --url or IQM_SERVER_URL "
            "(for IQM Resonance use https://resonance.iqm.tech/)"
        )
    provider = IQMProvider(args.url, quantum_computer=args.quantum_computer)
    try:
        backend = provider.get_backend(calibration_set_id=args.calibration_set_id)
    except Exception as exc:
        raise SystemExit(
            "could not open IQM backend (check IQM_TOKEN/IQM_TOKENS_FILE, server URL, "
            "quantum computer and calibration set id): %s" % exc
        ) from exc
    try:
        phys_idx = int(backend.qubit_name_to_index(args.qubit_name))
    except Exception as exc:
        raise SystemExit(
            "qubit %r not found on IQM backend; available: %r"
            % (args.qubit_name, list(getattr(backend, "physical_qubits", [])))
        ) from exc
    cal_id = getattr(backend, "_calibration_set_id", None)
    if cal_id is None:
        arch = getattr(backend, "architecture", None)
        cal_id = getattr(arch, "calibration_set_id", None)
    if cal_id is None:
        raise SystemExit("could not determine the backend calibration set id")
    return backend, phys_idx, args.qubit_name, str(cal_id)


def _normalise_memory(raw_memory, expected_shots):
    try:
        items = list(raw_memory)
    except TypeError as exc:
        raise RuntimeError("result memory is not iterable") from exc
    if len(items) != int(expected_shots):
        raise RuntimeError(
            "result memory has %d shots, expected %d" % (len(items), int(expected_shots))
        )
    bits = []
    for item in items:
        if isinstance(item, str):
            s = item.strip()
            if s.startswith("0b"):
                s = s[2:]
            if s not in ("0", "1"):
                raise RuntimeError("expected one-bit memory entry, got %r" % (item,))
            bits.append(s)
        else:
            s = str(int(item))
            if s not in ("0", "1"):
                raise RuntimeError("expected one-bit memory entry, got %r" % (item,))
            bits.append(s)
    return "".join(bits)


def _extract_result_memory(result, index, expected_shots):
    mem = None
    errors = []
    try:
        mem = result.get_memory(index)
    except Exception as exc:
        errors.append(repr(exc))
    if mem is None:
        try:
            mem = result.results[index].data.memory
        except Exception as exc:
            errors.append(repr(exc))
    if mem is None:
        raise RuntimeError(
            "could not extract memory for circuit %d: %s" % (index, "; ".join(errors))
        )
    return _normalise_memory(mem, expected_shots)


def _result_calibration_set_id(result):
    try:
        results = getattr(result, "results", [])
        if results:
            val = getattr(results[0], "calibration_set_id", None)
            if val is not None:
                return str(val)
    except Exception:
        pass
    try:
        val = getattr(result, "calibration_set_id", None)
        if val is not None:
            return str(val)
    except Exception:
        pass
    return None


def _copy_qiskit_circuits(runtime_circuits, spec):
    circuits = []
    for cspec in spec["circuits"]:
        qc = runtime_circuits[cspec["template_id"]].copy()
        qc.name = cspec["circuit_id"]
        circuits.append(qc)
    return circuits


def run_synthetic_job(spec, config, templates_by_id, r_syn):
    t0 = time.time()
    job_circuits = []
    for cspec in spec["circuits"]:
        tmpl = templates_by_id[cspec["template_id"]]
        ideal_p = float(tmpl["ideal_success_probability"])
        observed_p = (1.0 - 2.0 * r_syn) * ideal_p + r_syn
        shots = int(spec["shots_per_circuit"])
        cseed = derive_seed(
            config["seed"], "synthetic:%s:%s" % (spec["job_id"], cspec["circuit_id"])
        )
        rng = random.Random(cseed)
        memory = "".join("1" if rng.random() < observed_p else "0" for _ in range(shots))
        job_circuits.append(
            {
                "circuit_id": cspec["circuit_id"],
                "template_id": cspec["template_id"],
                "dataset": cspec["dataset"],
                "purpose": cspec["purpose"],
                "repeat": cspec["repeat"],
                "shots": shots,
                "rng_seed": cseed,
                "memory": memory,
            }
        )
    return {
        "job_id": spec["job_id"],
        "kind": spec["kind"],
        "shots_per_circuit": int(spec["shots_per_circuit"]),
        "n_circuits": len(job_circuits),
        "total_shots": sum(c["shots"] for c in job_circuits),
        "circuits": job_circuits,
        "execution": {
            "mode": "synthetic",
            "synthetic_readout_error": float(r_syn),
            "sdk_job_id": None,
            "calibration_set_id": "synthetic",
            "calibration_set_id_source": "synthetic",
            "submitted_utc": utc_now(),
            "completed_utc": utc_now(),
            "wall_seconds": time.time() - t0,
        },
    }


def run_fake_job(spec, config, runtime_circuits, backend, cal_id):
    try:
        from qiskit_aer import AerSimulator
    except Exception as exc:
        raise SystemExit(
            "fake mode requires qiskit-aer (installed by iqm-client[qiskit]): %s" % exc
        ) from exc
    t0 = time.time()
    shots = int(spec["shots_per_circuit"])
    circuits = _copy_qiskit_circuits(runtime_circuits, spec)
    sim_seed = derive_seed(config["seed"], "aer:%s" % spec["job_id"]) % (2 ** 31 - 1)
    simulator = AerSimulator(noise_model=backend.noise_model, seed_simulator=sim_seed)
    result = simulator.run(circuits, shots=shots, memory=True, seed_simulator=sim_seed).result()
    if hasattr(result, "success") and not result.success:
        raise RuntimeError("Aer simulation failed for job %s" % spec["job_id"])
    job_circuits = []
    for idx, cspec in enumerate(spec["circuits"]):
        memory = _extract_result_memory(result, idx, shots)
        job_circuits.append(
            {
                "circuit_id": cspec["circuit_id"],
                "template_id": cspec["template_id"],
                "dataset": cspec["dataset"],
                "purpose": cspec["purpose"],
                "repeat": cspec["repeat"],
                "shots": shots,
                "rng_seed": sim_seed,
                "memory": memory,
            }
        )
    return {
        "job_id": spec["job_id"],
        "kind": spec["kind"],
        "shots_per_circuit": shots,
        "n_circuits": len(job_circuits),
        "total_shots": sum(c["shots"] for c in job_circuits),
        "circuits": job_circuits,
        "execution": {
            "mode": "fake",
            "sdk_job_id": None,
            "simulator_seed": sim_seed,
            "calibration_set_id": cal_id,
            "calibration_set_id_source": "fake_backend_architecture",
            "observed_calibration_set_id": None,
            "submitted_utc": utc_now(),
            "completed_utc": utc_now(),
            "wall_seconds": time.time() - t0,
        },
    }


def run_device_job(spec, config, runtime_circuits, backend, phys_idx, qubit_name, cal_id, args):
    t0 = time.time()
    shots = int(spec["shots_per_circuit"])
    circuits = _copy_qiskit_circuits(runtime_circuits, spec)
    submitted = utc_now()
    try:
        job = backend.run(
            circuits,
            shots=shots,
            memory=True,
            use_timeslot=bool(args.use_timeslot),
            qubit_index_to_name={int(phys_idx): qubit_name},
        )
    except Exception as exc:
        raise RuntimeError("IQM submission failed for job %s: %s" % (spec["job_id"], exc)) from exc
    sdk_job_id = None
    try:
        jid_attr = getattr(job, "job_id", None)
        sdk_job_id = str(jid_attr() if callable(jid_attr) else jid_attr)
    except Exception:
        sdk_job_id = None
    try:
        if float(args.job_timeout) > 0:
            result = job.result(timeout=float(args.job_timeout))
        else:
            result = job.result()
    except Exception as exc:
        raise RuntimeError(
            "IQM result retrieval failed for job %s (sdk_job_id=%r): %s"
            % (spec["job_id"], sdk_job_id, exc)
        ) from exc
    if hasattr(result, "success") and not result.success:
        raise RuntimeError("IQM job %s reported success=False" % spec["job_id"])
    observed_cal = _result_calibration_set_id(result)
    if observed_cal is None:
        raise RuntimeError(
            "could not read calibration_set_id from the IQM result for job %s; refusing "
            "to certify a single-calibration device run" % spec["job_id"]
        )
    if cal_id is not None and observed_cal != cal_id:
        raise RuntimeError(
            "calibration set changed during run: backend %s, result %s; aborting rather "
            "than mixing calibration snapshots" % (cal_id, observed_cal)
        )
    job_circuits = []
    for idx, cspec in enumerate(spec["circuits"]):
        memory = _extract_result_memory(result, idx, shots)
        job_circuits.append(
            {
                "circuit_id": cspec["circuit_id"],
                "template_id": cspec["template_id"],
                "dataset": cspec["dataset"],
                "purpose": cspec["purpose"],
                "repeat": cspec["repeat"],
                "shots": shots,
                "rng_seed": None,
                "memory": memory,
            }
        )
    return {
        "job_id": spec["job_id"],
        "kind": spec["kind"],
        "shots_per_circuit": shots,
        "n_circuits": len(job_circuits),
        "total_shots": sum(c["shots"] for c in job_circuits),
        "circuits": job_circuits,
        "execution": {
            "mode": "device",
            "sdk_job_id": sdk_job_id,
            "use_timeslot": bool(args.use_timeslot),
            "calibration_set_id": observed_cal or cal_id,
            "calibration_set_id_source": "result" if observed_cal else "backend",
            "observed_calibration_set_id": observed_cal,
            "submitted_utc": submitted,
            "completed_utc": utc_now(),
            "wall_seconds": time.time() - t0,
            "device_rng_seeded": False,
        },
    }


# ---------------------------------------------------------------------------
# statistical helpers for the analysis
# ---------------------------------------------------------------------------


def chi2_gof_binomial(counts, n_shots, p_hat, min_expected=5.0):
    """Pearson chi-square GOF against Binomial(n_shots, p_hat).

    ``counts`` is the list of per-circuit counts of outcome '1' across the
    repeats.  Adjacent categories are merged greedily until expected >=
    ``min_expected``; a trailing tail is folded into the last bin.  With
    ``p_hat`` estimated from the same data, ``df = bins - 2``.
    """
    r = len(counts)
    result = {
        "applicable": False,
        "n_circuits": r,
        "shots_per_circuit": int(n_shots),
        "p_hat": p_hat,
        "n_bins": None,
        "df": None,
        "statistic": None,
        "p_value": None,
        "bins": [],
        "min_expected": min_expected,
    }
    if r < 2 or not (0.0 < p_hat < 1.0):
        result["reason"] = "insufficient repeats or p_hat at a boundary"
        return result
    observed = [0] * (n_shots + 1)
    for k in counts:
        if k < 0 or k > n_shots:
            raise ValueError("count out of range for binomial GOF")
        observed[k] += 1
    expected = [r * binom_pmf(n_shots, k, p_hat) for k in range(n_shots + 1)]

    bins = []
    start = 0
    cur_obs = 0.0
    cur_exp = 0.0
    for k in range(n_shots + 1):
        cur_obs += observed[k]
        cur_exp += expected[k]
        if cur_exp >= min_expected:
            bins.append([start, k, cur_obs, cur_exp])
            start = k + 1
            cur_obs = 0.0
            cur_exp = 0.0
    if start <= n_shots:
        if bins:
            bins[-1][1] = n_shots
            bins[-1][2] += cur_obs
            bins[-1][3] += cur_exp
        else:
            bins.append([0, n_shots, cur_obs, cur_exp])
    result["bins"] = [
        {
            "k_min": int(b[0]),
            "k_max": int(b[1]),
            "observed": int(round(b[2])),
            "expected": b[3],
        }
        for b in bins
    ]
    result["n_bins"] = len(bins)
    if len(bins) < 3:
        result["reason"] = "fewer than 3 bins after greedy expected-count merge"
        return result
    if any(b[3] <= 0.0 for b in bins):
        result["reason"] = "non-positive expected bin count"
        return result
    stat = sum((b[2] - b[3]) ** 2 / b[3] for b in bins)
    df = len(bins) - 2
    result["statistic"] = stat
    result["df"] = df
    result["p_value"] = chi2_sf(stat, df)
    result["applicable"] = result["p_value"] is not None
    if not result["applicable"]:
        result["reason"] = "chi-square survival function unavailable"
    return result


def serial_lag1_test(memories):
    """Pearson chi-square test of independence for consecutive shots."""
    n00 = n01 = n10 = n11 = 0
    for mem in memories:
        for a, b in zip(mem, mem[1:]):
            if a == "0" and b == "0":
                n00 += 1
            elif a == "0" and b == "1":
                n01 += 1
            elif a == "1" and b == "0":
                n10 += 1
            elif a == "1" and b == "1":
                n11 += 1
            else:
                raise ValueError("memory must contain only 0/1 bits")
    total = n00 + n01 + n10 + n11
    result = {
        "applicable": False,
        "n_circuits": len(memories),
        "n_pairs": total,
        "transition_counts": {"00": n00, "01": n01, "10": n10, "11": n11},
        "lag1_correlation": None,
        "chi2": None,
        "df": 1,
        "p_value": None,
    }
    if total == 0:
        result["reason"] = "no consecutive shot pairs"
        return result
    row0 = n00 + n01
    row1 = n10 + n11
    col0 = n00 + n10
    col1 = n01 + n11
    cells = [[n00, n01], [n10, n11]]
    rows = [row0, row1]
    cols = [col0, col1]
    stat = 0.0
    for i in range(2):
        for j in range(2):
            exp = rows[i] * cols[j] / total
            if exp <= 0.0:
                result["reason"] = "zero expected transition cell"
                return result
            stat += (cells[i][j] - exp) ** 2 / exp
    denom = math.sqrt(row0 * row1 * col0 * col1)
    rho = (n00 * n11 - n01 * n10) / denom if denom > 0 else None
    result["lag1_correlation"] = rho
    result["chi2"] = stat
    result["p_value"] = chi2_sf(stat, 1)
    result["applicable"] = result["p_value"] is not None
    if not result["applicable"]:
        result["reason"] = "chi-square survival function unavailable"
    return result


# ---------------------------------------------------------------------------
# pure analysis of manifest + raw records
# ---------------------------------------------------------------------------


def analyze_experiment(record, alpha=0.05):
    cfg = record["config"]
    model = cfg["model"]
    shots_grid = sorted(int(x) for x in cfg["shot_grid"])
    repeats = int(cfg["repeats"])
    n_records = int(model["n"])
    mu = float(model["mu"])
    eps_target = float(model["eps_target"])
    delta = float(model["sensitivity_Delta"])
    n_boot = int(cfg["bootstrap_replicates"])
    boot_seed = int(cfg["bootstrap_seed"])

    cal_bits = {}
    data_memories = {}
    data_counts = {}
    unknown_jobs = []
    for job in record["jobs"]:
        kind = job["kind"]
        if kind in ("calibration_pre", "calibration_post"):
            phase = "pre" if kind.endswith("pre") else "post"
            bucket = cal_bits.setdefault(phase, {"cal0": [], "cal1": []})
            for circuit in job["circuits"]:
                tid = circuit["template_id"]
                if tid not in ("cal0", "cal1"):
                    raise ValueError("unexpected calibration template %r" % tid)
                if len(circuit["memory"]) != int(circuit["shots"]):
                    raise ValueError("calibration memory length mismatch")
                bucket[tid].append(circuit["memory"])
        elif kind == "data":
            for circuit in job["circuits"]:
                ds = circuit["dataset"]
                if ds not in ("A", "B"):
                    raise ValueError("data circuit missing dataset A/B")
                nsh = int(circuit["shots"])
                mem = circuit["memory"]
                if len(mem) != nsh:
                    raise ValueError("data memory length mismatch")
                data_memories.setdefault((ds, nsh), []).append(mem)
                data_counts.setdefault((ds, nsh), []).append(mem.count("1"))
        else:
            unknown_jobs.append(kind)

    if unknown_jobs:
        raise ValueError("unknown job kinds: %r" % unknown_jobs)
    for phase in ("pre", "post"):
        if phase not in cal_bits:
            raise ValueError("missing calibration_%s job" % phase)
        for tid in ("cal0", "cal1"):
            if not cal_bits[phase][tid]:
                raise ValueError("missing calibration %s circuit in %s" % (tid, phase))
    for nsh in shots_grid:
        for ds in ("A", "B"):
            if (ds, nsh) not in data_memories:
                raise ValueError("missing data for dataset %s at N=%d" % (ds, nsh))
            mems = data_memories[(ds, nsh)]
            if len(mems) != repeats:
                raise ValueError(
                    "dataset %s N=%d has %d repeats, expected %d"
                    % (ds, nsh, len(mems), repeats)
                )

    def cal_phase_summary(phase):
        bits0 = "".join(cal_bits[phase]["cal0"])
        bits1 = "".join(cal_bits[phase]["cal1"])
        n0 = len(bits0)
        flips0 = bits0.count("1")
        n1 = len(bits1)
        ones1 = bits1.count("1")
        flips1 = n1 - ones1
        r0 = flips0 / n0
        r1 = flips1 / n1
        return {
            "n_cal0": n0,
            "flips_0_to_1": flips0,
            "r0_P1given0": r0,
            "r0_wilson_ci95": wilson_ci(flips0, n0),
            "n_cal1": n1,
            "flips_1_to_0": flips1,
            "r1_P0given1": r1,
            "r1_wilson_ci95": wilson_ci(flips1, n1),
            "r_sym": 0.5 * (r0 + r1),
            "note": "measured on |0> and |1> calibration circuits in this phase",
        }

    pre = cal_phase_summary("pre")
    post = cal_phase_summary("post")
    n0_tot = pre["n_cal0"] + post["n_cal0"]
    f0_tot = pre["flips_0_to_1"] + post["flips_0_to_1"]
    n1_tot = pre["n_cal1"] + post["n_cal1"]
    f1_tot = pre["flips_1_to_0"] + post["flips_1_to_0"]
    r0 = f0_tot / n0_tot
    r1 = f1_tot / n1_tot
    r_sym = 0.5 * (r0 + r1)
    pooled = {
        "n_cal0": n0_tot,
        "flips_0_to_1": f0_tot,
        "r0_P1given0": r0,
        "r0_wilson_ci95": wilson_ci(f0_tot, n0_tot),
        "n_cal1": n1_tot,
        "flips_1_to_0": f1_tot,
        "r1_P0given1": r1,
        "r1_wilson_ci95": wilson_ci(f1_tot, n1_tot),
        "r_sym": r_sym,
    }

    p_asym = fisher_exact_two_sided(
        [[f0_tot, n0_tot - f0_tot], [f1_tot, n1_tot - f1_tot]]
    )
    p_drift_r0 = fisher_exact_two_sided(
        [
            [pre["flips_0_to_1"], pre["n_cal0"] - pre["flips_0_to_1"]],
            [post["flips_0_to_1"], post["n_cal0"] - post["flips_0_to_1"]],
        ]
    )
    p_drift_r1 = fisher_exact_two_sided(
        [
            [pre["flips_1_to_0"], pre["n_cal1"] - pre["flips_1_to_0"]],
            [post["flips_1_to_0"], post["n_cal1"] - post["flips_1_to_0"]],
        ]
    )
    cal_tests = [
        {
            "test_id": "calibration_asymmetry_r0_vs_r1",
            "family": "calibration",
            "description": "Fisher exact test of r0 = P(1|0) vs r1 = P(0|1), pooled pre+post",
            "p_value": p_asym,
            "details": {
                "table": [[f0_tot, n0_tot - f0_tot], [f1_tot, n1_tot - f1_tot]],
                "r0_minus_r1": r0 - r1,
            },
        },
        {
            "test_id": "calibration_drift_r0_pre_vs_post",
            "family": "calibration",
            "description": "Fisher exact test of r0 drift between calibration_pre and calibration_post",
            "p_value": p_drift_r0,
            "details": {
                "table": [
                    [pre["flips_0_to_1"], pre["n_cal0"] - pre["flips_0_to_1"]],
                    [post["flips_0_to_1"], post["n_cal0"] - post["flips_0_to_1"]],
                ],
                "r0_pre_minus_post": pre["r0_P1given0"] - post["r0_P1given0"],
            },
        },
        {
            "test_id": "calibration_drift_r1_pre_vs_post",
            "family": "calibration",
            "description": "Fisher exact test of r1 drift between calibration_pre and calibration_post",
            "p_value": p_drift_r1,
            "details": {
                "table": [
                    [pre["flips_1_to_0"], pre["n_cal1"] - pre["flips_1_to_0"]],
                    [post["flips_1_to_0"], post["n_cal1"] - post["flips_1_to_0"]],
                ],
                "r1_pre_minus_post": pre["r1_P0given1"] - post["r1_P0given1"],
            },
        },
    ]

    mu_r = (1.0 - 2.0 * r_sym) * mu + r_sym
    delta_r = (1.0 - 2.0 * r_sym) * delta
    readout_valid = 0.0 < mu_r < 0.5 and delta_r >= 0.0 and (mu_r + delta_r) <= (1.0 - mu_r)
    ratio_ideal = delta / mu
    ratio_readout = (delta_r / mu_r) if mu_r > 0 else None
    readout_model = {
        "r_sym_pooled": r_sym,
        "r_sym_source": "pooled calibration_pre + calibration_post; (r0 + r1) / 2",
        "mu": mu,
        "Delta": delta,
        "mu_r": mu_r,
        "Delta_r": delta_r,
        "ideal_ratio_Delta_over_mu": ratio_ideal,
        "readout_ratio_Delta_r_over_mu_r": ratio_readout,
        "readout_improves_ratio": (
            None if ratio_readout is None else bool(ratio_readout <= ratio_ideal + 1e-15)
        ),
        "theorem_hypotheses_fit": bool(readout_valid),
        "symmetric_formula": "mu_r = (1 - 2 r_sym) mu + r_sym; Delta_r = (1 - 2 r_sym) Delta",
        "corrected_p_formula": "(p_hat_observed - r0) / (1 - r0 - r1)",
        "caveat": (
            "The Lean readout theorem assumes a symmetric flip rate r; r0, r1, their "
            "asymmetry test and the pre/post drift tests are reported explicitly."
        ),
    }

    # Pooled per-dataset empirical single-shot probabilities.
    dataset_stats = {}
    total_data_shots = 0
    total_data_circuits = 0
    for ds in ("A", "B"):
        tot_shots = 0
        tot_ones = 0
        n_circ = 0
        for nsh in shots_grid:
            mems = data_memories[(ds, nsh)]
            n_circ += len(mems)
            tot_shots += len(mems) * nsh
            tot_ones += sum(data_counts[(ds, nsh)])
        total_data_shots += tot_shots
        total_data_circuits += n_circ
        p_hat = tot_ones / tot_shots
        denom = 1.0 - r0 - r1
        p_corr_asym = (p_hat - r0) / denom if denom > 0 else None
        sym_denom = 1.0 - 2.0 * r_sym
        p_corr_sym = (p_hat - r_sym) / sym_denom if sym_denom > 0 else None
        dataset_stats[ds] = {
            "n_circuits": n_circ,
            "total_shots": tot_shots,
            "ones": tot_ones,
            "p_hat_observed": p_hat,
            "wilson_ci95": wilson_ci(tot_ones, tot_shots),
            "p_hat_corrected_asymmetric": p_corr_asym,
            "p_hat_corrected_symmetric": p_corr_sym,
        }

    # Per-stratum tests (GOF and lag-1 serial correlation).
    tests = list(cal_tests)
    binomial_diagnostics = []
    for nsh in shots_grid:
        for ds in ("A", "B"):
            mems = data_memories[(ds, nsh)]
            counts = data_counts[(ds, nsh)]
            p_n = sum(counts) / (len(counts) * nsh)
            gof = chi2_gof_binomial(counts, nsh, p_n)
            serial = serial_lag1_test(mems)
            gof_id = "chi2_gof_%s_N%d" % (ds, nsh)
            serial_id = "serial_lag1_%s_N%d" % (ds, nsh)
            gof_test = {
                "test_id": gof_id,
                "family": "binomial_gof",
                "description": (
                    "Pearson chi-square GOF of %d counts against Binomial(%d, p_hat), "
                    "greedy expected>=5 bins, df=bins-2" % (len(counts), nsh)
                ),
                "p_value": gof["p_value"],
                "applicable": bool(gof["applicable"]),
            }
            if not gof["applicable"]:
                gof_test["reason"] = gof.get("reason")
            serial_test = {
                "test_id": serial_id,
                "family": "binomial_serial",
                "description": (
                    "Pearson chi-square test of independence of consecutive shot outcomes "
                    "within each circuit (pooled 2x2 transition table), df=1"
                ),
                "p_value": serial["p_value"],
                "applicable": bool(serial["applicable"]),
            }
            if not serial["applicable"]:
                serial_test["reason"] = serial.get("reason")
            tests.append(gof_test)
            tests.append(serial_test)
            binomial_diagnostics.append(
                {
                    "dataset": ds,
                    "N": nsh,
                    "n_circuits": len(counts),
                    "p_hat_at_N": p_n,
                    "p_hat_wilson_ci95": wilson_ci(sum(counts), len(counts) * nsh),
                    "chi2_gof": gof,
                    "chi2_gof_test_id": gof_id,
                    "serial_lag1": serial,
                    "serial_lag1_test_id": serial_id,
                }
            )

    family_size = holm_adjust(tests, alpha=alpha)
    test_by_id = {t["test_id"]: t for t in tests}

    # Cluster bootstrap over circuits within each shot-count stratum.
    boot_pooled = {"A": [], "B": [], "difference": []}
    boot_pN = {"A": {nsh: [] for nsh in shots_grid}, "B": {nsh: [] for nsh in shots_grid}}
    rng = random.Random(boot_seed)
    for _ in range(n_boot):
        pooled_draw = {}
        stratum_draw = {"A": {}, "B": {}}
        for ds in ("A", "B"):
            tot_s = 0
            tot_n = 0
            for nsh in shots_grid:
                counts = data_counts[(ds, nsh)]
                r_len = len(counts)
                draw_sum = 0
                for _ in range(r_len):
                    draw_sum += counts[rng.randrange(r_len)]
                p_n = draw_sum / (r_len * nsh)
                stratum_draw[ds][nsh] = p_n
                boot_pN[ds][nsh].append(p_n)
                tot_s += draw_sum
                tot_n += r_len * nsh
            pooled_draw[ds] = tot_s / tot_n
            boot_pooled[ds].append(pooled_draw[ds])
        boot_pooled["difference"].append(pooled_draw["B"] - pooled_draw["A"])

    p_a_hat = dataset_stats["A"]["p_hat_observed"]
    p_b_hat = dataset_stats["B"]["p_hat_observed"]
    for ds in ("A", "B"):
        dataset_stats[ds]["bootstrap_ci95_p_hat_cluster"] = bootstrap_ci95(
            boot_pooled[ds]
        )
        interval_lo = mu_r
        interval_hi = 1.0 - mu_r
        wlo, whi = dataset_stats[ds]["wilson_ci95"]
        dataset_stats[ds]["interval_check"] = {
            "interval": [interval_lo, interval_hi],
            "mu_r": mu_r,
            "point_inside": bool(interval_lo <= dataset_stats[ds]["p_hat_observed"] <= interval_hi),
            "wilson_ci95_inside": bool(wlo >= interval_lo and whi <= interval_hi),
            "note": "raw observed probability compared with [mu_r, 1-mu_r]",
        }
    difference_stats = {
        "estimate_p_B_minus_p_A": p_b_hat - p_a_hat,
        "bootstrap_ci95_cluster": bootstrap_ci95(boot_pooled["difference"]),
        "expected_ideal_Delta": delta,
        "expected_readout_Delta_r": delta_r,
    }

    # Privacy-loss comparison per N.
    privacy_rows = []
    for nsh in shots_grid:
        bound_ideal = nsh * math.log(1.0 + delta / mu)
        bound_readout = nsh * math.log(1.0 + delta_r / mu_r) if readout_valid and mu_r > 0 else None
        floor_endpoint = None
        if readout_valid and (mu_r > 0.0) and (1.0 - mu_r - delta_r) > 0.0:
            floor_endpoint = exact_endpoint_pair_privacy_loss(nsh, mu_r, mu_r + delta_r)
        emp_loss = None
        emp_ci = None
        if 0.0 < p_a_hat < 1.0 and 0.0 < p_b_hat < 1.0:
            emp_loss = exact_endpoint_pair_privacy_loss(nsh, p_a_hat, p_b_hat)
            miss = 0
            for draw_a, draw_b in zip(boot_pooled["A"], boot_pooled["B"]):
                if 0.0 < draw_a < 1.0 and 0.0 < draw_b < 1.0:
                    miss += 1
            if miss == n_boot:
                vals = [
                    exact_endpoint_pair_privacy_loss(nsh, draw_a, draw_b)
                    for draw_a, draw_b in zip(boot_pooled["A"], boot_pooled["B"])
                ]
                emp_ci = bootstrap_ci95(vals)
        pa_n = sum(data_counts[("A", nsh)]) / (repeats * nsh)
        pb_n = sum(data_counts[("B", nsh)]) / (repeats * nsh)
        stratum_loss = None
        if 0.0 < pa_n < 1.0 and 0.0 < pb_n < 1.0:
            stratum_loss = exact_endpoint_pair_privacy_loss(nsh, pa_n, pb_n)
        row = {
            "N": nsh,
            "below_or_at_free_threshold": bool(nsh <= eps_target * mu * n_records),
            "theorem_bound_ideal": bound_ideal,
            "theorem_bound_readout": bound_readout,
            "exact_endpoint_loss_at_floor_mu_r": floor_endpoint,
            "exact_endpoint_loss_at_floor_le_readout_bound": (
                None if floor_endpoint is None or bound_readout is None
                else bool(floor_endpoint <= bound_readout + 1e-12)
            ),
            "readout_bound_le_ideal_bound": (
                None if bound_readout is None else bool(bound_readout <= bound_ideal + 1e-12)
            ),
            "empirical_endpoint_loss_from_pooled_p_hats": emp_loss,
            "empirical_endpoint_loss_bootstrap_ci95": emp_ci,
            "empirical_loss_le_readout_bound": (
                None if emp_loss is None or bound_readout is None
                else bool(emp_loss <= bound_readout + 1e-12)
            ),
            "stratum_p_hat_A": pa_n,
            "stratum_p_hat_B": pb_n,
            "stratum_empirical_endpoint_loss": stratum_loss,
        }
        privacy_rows.append(row)

    calibration = {
        "pre": pre,
        "post": post,
        "pooled": pooled,
        "asymmetry_test_id": "calibration_asymmetry_r0_vs_r1",
        "drift_test_ids": [
            "calibration_drift_r0_pre_vs_post",
            "calibration_drift_r1_pre_vs_post",
        ],
        "drift_differences": {
            "r0_pre_minus_post": pre["r0_P1given0"] - post["r0_P1given0"],
            "r1_pre_minus_post": pre["r1_P0given1"] - post["r1_P0given1"],
            "r_sym_pre_minus_post": pre["r_sym"] - post["r_sym"],
        },
    }

    rejected = [t for t in tests if t.get("reject_holm_0.05")]
    binomial_rejected = [
        t for t in rejected if t["family"] in ("binomial_gof", "binomial_serial")
    ]
    calibration_rejected = [t for t in rejected if t["family"] == "calibration"]
    binomial_tests_all = [t for t in tests if t["family"] in ("binomial_gof", "binomial_serial")]
    non_applicable_binomial = [
        t["test_id"] for t in binomial_tests_all if t.get("p_value") is None
    ]
    interval_confirmed = all(
        dataset_stats[ds]["interval_check"]["wilson_ci95_inside"] for ds in ("A", "B")
    )
    reasons = []
    if binomial_rejected:
        outcome = "b"
        reasons.append(
            "at least one binomial GOF or lag-1 serial-correlation test rejects after Holm correction"
        )
    else:
        if calibration_rejected:
            reasons.append(
                "readout asymmetry or calibration drift rejects after Holm correction"
            )
        if not interval_confirmed:
            reasons.append("the raw p_hat Wilson 95% CI is not fully inside [mu_r, 1-mu_r]")
        if non_applicable_binomial:
            reasons.append(
                "binomial diagnostics not applicable: %s" % ", ".join(non_applicable_binomial)
            )
        if not readout_valid:
            reasons.append("readout-adjusted theorem hypotheses do not fit (mu_r, Delta_r invalid)")
        if reasons:
            outcome = "inconclusive"
        else:
            outcome = "a"
            reasons.append(
                "no binomial GOF or lag-1 test rejects after Holm correction; interval and calibration checks pass"
            )

    exit_criterion = {
        "outcome": outcome,
        "label": {
            "a": "binomial model not rejected on these diagnostics; interval and calibration checks pass",
            "b": "binomial model rejected by at least one Holm-adjusted diagnostic",
            "inconclusive": "diagnostics insufficient or calibration/interval issue prevents a clean a/b call",
        }[outcome],
        "reasons": reasons,
        "binomial_model_rejected_holm": bool(binomial_rejected),
        "binomial_rejected_test_ids": [t["test_id"] for t in binomial_rejected],
        "calibration_rejected_holm": bool(calibration_rejected),
        "calibration_rejected_test_ids": [t["test_id"] for t in calibration_rejected],
        "interval_confirmed_for_both_datasets": bool(interval_confirmed),
        "non_applicable_binomial_test_ids": non_applicable_binomial,
        "scope": (
            "H4 exit criterion only. It is a hardware conclusion only when the top-level "
            "is_hardware_result is true (mode=device). The formal budget in deployment "
            "still rests on the seeded classical discrete mechanism."
        ),
        "rule": (
            "outcome b if any binomial GOF/lag-1 test rejects at Holm 0.05; otherwise "
            "outcome a only if no calibration test rejects, both interval CIs lie inside "
            "[mu_r, 1-mu_r], and all binomial diagnostics are applicable; else inconclusive"
        ),
    }

    analysis = {
        "counts_summary": {
            "jobs": len(record["jobs"]),
            "data_circuits": total_data_circuits,
            "data_shots": total_data_shots,
            "calibration_shots": n0_tot + n1_tot,
            "total_shots": total_data_shots + n0_tot + n1_tot,
            "shot_grid": shots_grid,
            "repeats": repeats,
            "cal_shots": int(cfg["cal_shots"]),
        },
        "calibration": calibration,
        "readout_model": readout_model,
        "datasets": dataset_stats,
        "difference_B_minus_A": difference_stats,
        "privacy_comparison": privacy_rows,
        "binomial_diagnostics": binomial_diagnostics,
        "tests": tests,
        "multiple_testing": {
            "method": "Holm-Bonferroni",
            "alpha": alpha,
            "family_size": family_size,
            "n_tests_listed": len(tests),
            "n_not_applicable": len(non_applicable_binomial),
            "rejected_test_ids": sorted(t["test_id"] for t in rejected),
            "rejected_count": len(rejected),
        },
        "bootstrap": {
            "method": (
                "percentile cluster bootstrap: resample circuits with replacement within "
                "each (dataset, N) stratum"
            ),
            "replicates": n_boot,
            "confidence": float(cfg.get("bootstrap_confidence", 0.95)),
            "seed": boot_seed,
        },
        "exit_criterion": exit_criterion,
    }
    if "synthetic_truth" in record:
        truth = record["synthetic_truth"]
        analysis["synthetic_recovery"] = {
            "r_sym_hat_minus_r_syn": r_sym - float(truth["r_syn"]),
            "p_hat_A_minus_observed_design": (
                dataset_stats["A"]["p_hat_observed"] - float(truth["p_observed_A_design"])
            ),
            "p_hat_B_minus_observed_design": (
                dataset_stats["B"]["p_hat_observed"] - float(truth["p_observed_B_design"])
            ),
            "p_hat_A_corrected_asymmetric_minus_encoded": (
                None
                if dataset_stats["A"]["p_hat_corrected_asymmetric"] is None
                else dataset_stats["A"]["p_hat_corrected_asymmetric"]
                - float(truth["p_A_encoded"])
            ),
            "p_hat_B_corrected_asymmetric_minus_encoded": (
                None
                if dataset_stats["B"]["p_hat_corrected_asymmetric"] is None
                else dataset_stats["B"]["p_hat_corrected_asymmetric"]
                - float(truth["p_B_encoded"])
            ),
        }
    return analysis


# ---------------------------------------------------------------------------
# manifest assembly and second-moment bookkeeping
# ---------------------------------------------------------------------------


def build_master_manifest(cfg, device, templates, config, args, started_utc):
    model = cfg["model"]
    shots_grid = cfg["shot_grid"]
    repeats = cfg["repeats"]
    delta = model["sensitivity_Delta"]
    mu = model["mu"]
    eps_target = model["eps_target"]
    total_records = 2 * repeats * len(shots_grid)
    total_ideal_basic = sum(
        2 * repeats * nsh * math.log(1.0 + delta / mu) for nsh in shots_grid
    )
    threat_model = {
        "route": "(i)",
        "route_name": "public or synthetic data only",
        "rule": "plan/experiment_plan.tex Rule 1 (Gate 0 threat model)",
        "description": (
            "H4 submits only fixed one-qubit state-preparation circuits encoding synthetic "
            "pooled probabilities p_A and p_B; no private records are sent to the device."
        ),
        "private_records_submitted": False,
        "privacy_budget_spent": False,
        "note": "H4 is a device-physics test of the per-release shot law, not a private training run.",
    }
    standing = {
        "formal_budget_mechanism": "QML.DP.dlap (classical discrete Laplace, seeded on the host)",
        "shot_noise_status": "measured additional, unclaimed privacy; not counted in the formal budget",
        "reasons": [
            "correlated errors",
            "calibration drift",
            "device RNG outside the experiment's control",
        ],
        "reference": "plan/experiment_plan.tex H4 standing decision",
    }
    composition = {
        "method": (
            "conservative basic composition across released numbers; circuits batched in "
            "one job share a calibration snapshot and device state"
        ),
        "single_release_rule": (
            "one raw N-shot count from one data set; A and B are neighbouring alternatives "
            "and are not simultaneously released as a composition pair"
        ),
        "per_release_ideal_bound_formula": "N * log(1 + Delta/mu)",
        "per_release_readout_bound_formula": "N * log(1 + Delta_r/mu_r)",
        "free_privacy_rule": "N <= eps_target * mu * n (ideal, one release)",
        "free_privacy_threshold": float(eps_target * mu * model["n"]),
        "data_releases_per_dataset_per_N": repeats,
        "stored_circuit_records": total_records,
        "calibration_release_note": "calibration circuits are public device characterization, not data releases",
        "actual_private_records_submitted": 0,
        "route_i_private_budget_spent": False,
        "illustrative_if_all_stored_data_records_composed_basic": {
            "n_release_records": total_records,
            "ideal_upper_bound_total": total_ideal_basic,
            "note": (
                "upper bound if every stored synthetic data circuit count were treated as a "
                "separate release under basic composition; illustrative only because A and B "
                "are neighbouring alternatives"
            ),
        },
    }
    resolution = {
        "formula": "b + t + gap (QML.hardware_design)",
        "b": {
            "measured": False,
            "value": None,
            "note": (
                "H4 does not measure the systematic device offset b; phases H1/H2 are "
                "required before reading a risk number at b+t+gap."
            ),
        },
        "t": {
            "measured": None,
            "value": None,
            "note": (
                "no population-risk shot-error parameter t is claimed; H4 reports "
                "binomial probabilities and confidence intervals for the privacy-law test."
            ),
        },
        "gap": {
            "measured": False,
            "value": None,
            "note": "not applicable: synthetic/public data and no held-out population-risk evaluation.",
        },
        "readable_resolution": None,
        "note": "No risk number is read at resolution b+t+gap in H4.",
    }
    circuit_manifest = {
        "encoding": {
            "state_preparation": "RY(2 asin(sqrt(p)))|0> for data; identity for |0>; X for |1>",
            "outcome_1_probability": "p for the ideal data circuit; readout calibration uses |0> and |1>",
            "endianness": "one qubit and one classical bit; Qiskit memory string '0'/'1' is the measured bit",
            "ry_convention": "RY(theta) = exp(-i theta Y / 2); prob(1) = sin^2(theta/2) = p",
            "trainable_gates": 0,
            "note": (
                "fixed state preparation for the H4 pooled-Bernoulli test, not a VQC "
                "training run or a parameter-shift circuit"
            ),
        },
        "templates": templates,
    }
    seed_protocol = {
        "base_seed": cfg["seed"],
        "derivation": "SHA-256 of '<base_seed>:<label>', first 8 bytes masked to 63 bits",
        "derived_seeds": cfg["derived_seeds"],
        "synthetic_circuit_label": "synthetic:<job_id>:<circuit_id>",
        "fake_job_label": "aer:<job_id> (Aer seed is reduced modulo 2^31-1)",
        "transpiler_label": "transpiler:<template_id> (reduced modulo 2^32-1)",
        "bootstrap_label": "bootstrap",
        "device_rng_note": (
            "Device shot randomness is outside experiment control and cannot be seeded; "
            "classical ordering and bootstrap draws are seeded and recorded."
        ),
    }
    notes = [
        "H4 tests the per-release shot-noise privacy law on fixed synthetic data; it is not a VQC training run.",
        "Only a completed device-mode JSON with is_hardware_result=true is an IQM hardware result; synthetic and fake outputs are code-path checks.",
        "Threat-model route (i): public/synthetic data only; no private records and no privacy budget spent.",
        "Standing decision: the formal budget in deployment is carried by a seeded classical discrete mechanism; device shot noise is measured as additional, unclaimed privacy.",
        "No b+t+gap population-risk resolution is claimed by H4; b is not measured here (requires H1/H2).",
        "The readout theorem uses a symmetric flip rate r_sym=(r0+r1)/2; asymmetry and pre/post drift are tested and reported.",
        "The batch shares calibration/device state; basic composition is the conservative accounting choice.",
    ]
    manifest = {
        "experiment": EXPERIMENT_NAME,
        "schema_version": SCHEMA_VERSION,
        "preset": cfg["preset"],
        "status": "in_progress",
        "is_hardware_result": bool(device["is_hardware_result"]),
        "started_utc": started_utc,
        "config": cfg,
        "seed_protocol": seed_protocol,
        "threat_model": threat_model,
        "standing_decision": standing,
        "device": device,
        "circuits": circuit_manifest,
        "composition_accounting": composition,
        "resolution": resolution,
        "notes": notes,
    }
    if args.mode == "synthetic":
        r_syn = float(cfg["synthetic_readout_error"])
        p_a = float(model["p_A_ideal"])
        p_b = float(model["p_B_ideal"])
        manifest["synthetic_truth"] = {
            "r_syn": r_syn,
            "p_A_encoded": p_a,
            "p_B_encoded": p_b,
            "p_observed_A_design": (1.0 - 2.0 * r_syn) * p_a + r_syn,
            "p_observed_B_design": (1.0 - 2.0 * r_syn) * p_b + r_syn,
            "delta_observed_design": (1.0 - 2.0 * r_syn) * delta,
            "note": "synthetic truth exists only in synthetic mode; absent from fake and device manifests",
        }
    return manifest


def config_fingerprint(mode, cfg, device, templates):
    payload = {
        "mode": mode,
        "model": cfg["model"],
        "shot_grid": cfg["shot_grid"],
        "repeats": cfg["repeats"],
        "cal_shots": cfg["cal_shots"],
        "seed": cfg["seed"],
        "bootstrap_replicates": cfg["bootstrap_replicates"],
        "bootstrap_seed": cfg["bootstrap_seed"],
        "synthetic_readout_error": cfg.get("synthetic_readout_error"),
        "device": {
            "device_name": device.get("device_name"),
            "backend_class": device.get("backend_class"),
            "fake_backend": device.get("fake_backend"),
            "quantum_computer": device.get("quantum_computer"),
            "server_url": device.get("server_url"),
            "qubit_name": device.get("qubit_name"),
            "physical_qubit_index": device.get("physical_qubit_index"),
            "calibration_set_id": device.get("calibration_set_id"),
            "requested_calibration_set_id": device.get("requested_calibration_set_id"),
        },
        "templates": [
            {
                "template_id": t["template_id"],
                "logical_qasm": t["logical_qasm"],
                "transpiled_qasm": t["transpiled_qasm"],
                "initial_layout": t["layout"].get("initial_layout_physical_indices"),
            }
            for t in templates
        ],
    }
    blob = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(blob).hexdigest()


# ---------------------------------------------------------------------------
# reporting
# ---------------------------------------------------------------------------


def _fmt_p(p_holm, p_raw=None):
    if p_holm is None:
        return "n/a"
    if p_raw is None:
        return "%.4g" % p_holm
    return "%.4g (raw %.4g)" % (p_holm, p_raw)


def print_report(result):
    cfg = result["config"]
    model = cfg["model"]
    analysis = result["analysis"]
    dev = result["device"]
    print("\nH4: shot-noise privacy on IQM -- preset %r, mode %r" % (result["preset"], dev["mode"]))
    if not result["is_hardware_result"]:
        print("   ** NOT A HARDWARE RESULT: synthetic/fake code path; is_hardware_result=false **")
    else:
        print("   ** IQM device execution: is_hardware_result=true **")
    print(
        "   device=%r  qubit=%s (index %s)  calibration_set=%s"
        % (
            dev.get("device_name"),
            dev.get("qubit_name"),
            dev.get("physical_qubit_index"),
            dev.get("calibration_set_id"),
        )
    )
    print(
        "   n=%d  p_A=%.4f  p_B=%.4f  Delta=%.4f  mu=%.2f  eps_target=%.2f  "
        "free threshold eps*mu*n=%.2f"
        % (
            model["n"],
            model["p_A_ideal"],
            model["p_B_ideal"],
            model["sensitivity_Delta"],
            model["mu"],
            model["eps_target"],
            model["free_shot_threshold_eps_mu_n"],
        )
    )
    cs = analysis["counts_summary"]
    print(
        "   shots=%s  repeats=%d  cal_shots=%d  jobs=%d  data_circuits=%d  total_shots=%d"
        % (
            cs["shot_grid"],
            cs["repeats"],
            cs["cal_shots"],
            cs["jobs"],
            cs["data_circuits"],
            cs["total_shots"],
        )
    )
    cal = analysis["calibration"]
    rm = analysis["readout_model"]
    print("\nCalibration (readout flips):")
    for phase, label in (("pre", "pre "), ("post", "post"), ("pooled", "pool")):
        c = cal[phase]
        print(
            "   %s  r0=P(1|0)=%.4f [%.4f, %.4f]  r1=P(0|1)=%.4f [%.4f, %.4f]  r_sym=%.4f"
            % (
                label,
                c["r0_P1given0"],
                c["r0_wilson_ci95"][0],
                c["r0_wilson_ci95"][1],
                c["r1_P0given1"],
                c["r1_wilson_ci95"][0],
                c["r1_wilson_ci95"][1],
                c["r_sym"],
            )
        )
    tb = {t["test_id"]: t for t in analysis["tests"]}
    asym = tb["calibration_asymmetry_r0_vs_r1"]
    d0 = tb["calibration_drift_r0_pre_vs_post"]
    d1 = tb["calibration_drift_r1_pre_vs_post"]
    print(
        "   asymmetry r0-r1=%.4f  Fisher p_holm=%s"
        % (
            cal["pooled"]["r0_P1given0"] - cal["pooled"]["r1_P0given1"],
            _fmt_p(asym["p_holm"], asym["p_value"]),
        )
    )
    print(
        "   drift pre-post: r0=%.4f (%s)  r1=%.4f (%s)"
        % (
            cal["drift_differences"]["r0_pre_minus_post"],
            _fmt_p(d0["p_holm"], d0["p_value"]),
            cal["drift_differences"]["r1_pre_minus_post"],
            _fmt_p(d1["p_holm"], d1["p_value"]),
        )
    )
    print(
        "   r_sym=%.5f -> mu_r=%.5f  Delta_r=%.6f  ratio Delta_r/mu_r=%.6f (ideal %.6f)  improves=%s"
        % (
            rm["r_sym_pooled"],
            rm["mu_r"],
            rm["Delta_r"],
            rm["readout_ratio_Delta_r_over_mu_r"],
            rm["ideal_ratio_Delta_over_mu"],
            rm["readout_improves_ratio"],
        )
    )
    print("\nPooled empirical single-shot probabilities:")
    for ds in ("A", "B"):
        d = analysis["datasets"][ds]
        ic = d["interval_check"]
        print(
            "   %s: shots=%d  ones=%d  p_hat=%.5f  Wilson95=[%.5f, %.5f]  bootstrap95=[%.5f, %.5f]  "
            "corr_asym=%s  interval=[%.4f, %.4f] inside=%s ci_inside=%s"
            % (
                ds,
                d["total_shots"],
                d["ones"],
                d["p_hat_observed"],
                d["wilson_ci95"][0],
                d["wilson_ci95"][1],
                d["bootstrap_ci95_p_hat_cluster"][0],
                d["bootstrap_ci95_p_hat_cluster"][1],
                "n/a" if d["p_hat_corrected_asymmetric"] is None
                else "%.5f" % d["p_hat_corrected_asymmetric"],
                ic["interval"][0],
                ic["interval"][1],
                ic["point_inside"],
                ic["wilson_ci95_inside"],
            )
        )
    diff = analysis["difference_B_minus_A"]
    print(
        "   p_B-p_A=%.5f  bootstrap95=[%.5f, %.5f]  expected Delta_r=%.5f"
        % (
            diff["estimate_p_B_minus_p_A"],
            diff["bootstrap_ci95_cluster"][0],
            diff["bootstrap_ci95_cluster"][1],
            diff["expected_readout_Delta_r"],
        )
    )

    print("\nPrivacy loss across N (endpoint = worst-case pair binomial loss; Holm tests):")
    diag = {(d["dataset"], d["N"]): d for d in analysis["binomial_diagnostics"]}
    print(
        "   %-5s %-10s %-10s %-10s %-10s %-10s %-8s %-8s %-8s %-8s"
        % ("N", "ideal bnd", "read bnd", "floor loss", "emp loss", "emp<=bnd", "GOF A", "GOF B", "lag1 A", "lag1 B")
    )
    for row in analysis["privacy_comparison"]:
        nsh = row["N"]
        da = diag[("A", nsh)]
        db = diag[("B", nsh)]
        ta = tb[da["chi2_gof_test_id"]]
        tb_ = tb[db["chi2_gof_test_id"]]
        sa = tb[da["serial_lag1_test_id"]]
        sb = tb[db["serial_lag1_test_id"]]
        print(
            "   %-5d %-10.5f %-10s %-10s %-10.5f %-10s %-8s %-8s %-8s %-8s"
            % (
                nsh,
                row["theorem_bound_ideal"],
                "n/a" if row["theorem_bound_readout"] is None else "%.5f" % row["theorem_bound_readout"],
                "n/a" if row["exact_endpoint_loss_at_floor_mu_r"] is None
                else "%.5f" % row["exact_endpoint_loss_at_floor_mu_r"],
                row["empirical_endpoint_loss_from_pooled_p_hats"],
                row["empirical_loss_le_readout_bound"],
                "n/a" if ta["p_holm"] is None else "%.4g" % ta["p_holm"],
                "n/a" if tb_["p_holm"] is None else "%.4g" % tb_["p_holm"],
                "n/a" if sa["p_holm"] is None else "%.4g" % sa["p_holm"],
                "n/a" if sb["p_holm"] is None else "%.4g" % sb["p_holm"],
            )
        )
    mt = analysis["multiple_testing"]
    ex = analysis["exit_criterion"]
    floor_ok = [
        row["exact_endpoint_loss_at_floor_le_readout_bound"]
        for row in analysis["privacy_comparison"]
    ]
    print(
        "   Deterministic theorem check: exact endpoint loss at floor mu_r <= "
        "N log(1+Delta_r/mu_r) at every N: %s"
        % (all(v is True for v in floor_ok) if floor_ok else "n/a")
    )
    print(
        "   Note: 'emp loss' is a plug-in estimate from pooled p_hat_A/B. Its seeded bootstrap CI "
        "is stored in the JSON and is wide when Delta is small; it is a sampling diagnostic, not "
        "itself a formal privacy loss."
    )
    print(
        "\nMultiple testing: %s alpha=%.2f family=%d listed=%d not_applicable=%d rejected=%d"
        % (
            mt["method"],
            mt["alpha"],
            mt["family_size"],
            mt["n_tests_listed"],
            mt["n_not_applicable"],
            mt["rejected_count"],
        )
    )
    print("H4 exit criterion outcome: %s -- %s" % (ex["outcome"], ex["label"]))
    for reason in ex["reasons"]:
        print("   -", reason)
    if not result["is_hardware_result"]:
        print("   Note: this outcome is from a non-hardware path and is not IQM evidence.")
    print(
        "   Standing decision: the formal budget is carried by a seeded classical discrete "
        "mechanism; shot noise is measured additional, unclaimed privacy."
    )
    if "synthetic_truth" in result:
        rec = analysis.get("synthetic_recovery", {})
        print(
            "   Synthetic recovery: r_sym_hat-r_syn=%.5f  p_A_hat-truth=%.5f  p_B_hat-truth=%.5f"
            % (
                rec["r_sym_hat_minus_r_syn"],
                rec["p_hat_A_minus_observed_design"],
                rec["p_hat_B_minus_observed_design"],
            )
        )


# ---------------------------------------------------------------------------
# runner
# ---------------------------------------------------------------------------


def run(args):
    started = utc_now()
    wall_start = time.time()
    mode = args.mode
    config = build_config(args)
    specs, data_order = build_job_specs(config)
    planned_job_ids = [s["job_id"] for s in specs]

    backend, phys_idx, qubit_name, cal_id = _resolve_backend(mode, args)
    device = make_device_manifest(mode, args, backend, phys_idx, cal_id)
    if mode == "device":
        backend_cal = getattr(backend, "_calibration_set_id", None)
        if backend_cal is not None:
            device["calibration_set_id"] = str(backend_cal)
    if mode == "synthetic":
        templates, runtime = build_synthetic_templates(
            config, qubit_name=device["qubit_name"], phys_idx=0
        )
    else:
        templates, runtime = build_qiskit_templates(backend, phys_idx, qubit_name, config)

    fingerprint = config_fingerprint(mode, config, device, templates)
    partial_path = args.out + ".partial.json"
    partial = None
    if args.resume and os.path.exists(partial_path):
        partial = load_json(partial_path)
        if partial.get("fingerprint") != fingerprint:
            raise SystemExit(
                "refusing to resume: %s has a different config/backend/calibration "
                "fingerprint. Use a new --out or omit --resume." % partial_path
            )
        print("Resuming from %s (%d/%d jobs complete)"
              % (partial_path, len(partial.get("jobs", {})), len(planned_job_ids)), flush=True)
    resumed = partial is not None
    if partial is None:
        manifest_base = build_master_manifest(
            config, device, templates, config, args, started
        )
        partial = {
            "schema_version": SCHEMA_VERSION,
            "experiment": EXPERIMENT_NAME,
            "fingerprint": fingerprint,
            "created_utc": started,
            "updated_utc": started,
            "planned_job_ids": planned_job_ids,
            "data_job_order": data_order,
            "manifest": manifest_base,
            "jobs": {},
        }
        atomic_json_dump(partial, partial_path)
    else:
        if partial.get("planned_job_ids") != planned_job_ids:
            raise SystemExit("refusing to resume: job plan differs from checkpoint")
        manifest_base = partial["manifest"]

    templates_by_id = {t["template_id"]: t for t in templates}
    r_syn = float(config.get("synthetic_readout_error", 0.0))
    print("== H4 shot-privacy experiment: mode=%s preset=%s ==" % (mode, config["preset"]), flush=True)
    print("   device=%r qubit=%s index=%d cal_set=%s"
          % (device.get("device_name"), qubit_name, phys_idx, device.get("calibration_set_id")),
          flush=True)
    print("   jobs=%d total_shots=%d fingerprint=%s"
          % (len(planned_job_ids), config["shot_design_rule"]["total_shots_planned"], fingerprint[:12]),
          flush=True)
    for idx, spec in enumerate(specs, start=1):
        jid = spec["job_id"]
        if jid in partial["jobs"]:
            print("   [%d/%d] %s already in checkpoint" % (idx, len(planned_job_ids), jid), flush=True)
            continue
        print(
            "   [%d/%d] running %s (%d circuits x %d shots) ..."
            % (idx, len(planned_job_ids), jid, len(spec["circuits"]), spec["shots_per_circuit"]),
            flush=True,
        )
        t0 = time.time()
        if mode == "synthetic":
            job = run_synthetic_job(spec, config, templates_by_id, r_syn)
        elif mode == "fake":
            job = run_fake_job(spec, config, runtime, backend, device["calibration_set_id"])
        else:
            job = run_device_job(
                spec,
                config,
                runtime,
                backend,
                phys_idx,
                qubit_name,
                device["calibration_set_id"],
                args,
            )
        job["wall_seconds"] = time.time() - t0
        partial["jobs"][jid] = job
        partial["updated_utc"] = utc_now()
        atomic_json_dump(partial, partial_path)
        print("      done in %.2fs (job seed/cal=%s)"
              % (job["wall_seconds"], job["execution"].get("calibration_set_id")), flush=True)

    missing_jobs = [jid for jid in planned_job_ids if jid not in partial["jobs"]]
    if missing_jobs:
        raise RuntimeError("jobs missing after execution: %r" % missing_jobs)
    jobs = [partial["jobs"][jid] for jid in planned_job_ids]
    result = dict(manifest_base)
    result["status"] = "complete"
    result["completed_utc"] = utc_now()
    result["resumed_from_checkpoint"] = bool(resumed)
    result["this_process_wall_seconds"] = time.time() - wall_start
    result["total_job_wall_seconds"] = sum(
        float(j.get("wall_seconds", 0.0)) for j in jobs
    )
    result["data_job_order"] = data_order
    result["jobs"] = jobs
    result["environment"] = environment_info()
    result["analysis"] = analyze_experiment(result)
    if mode == "device":
        all_device = all(j["execution"]["mode"] == "device" for j in jobs)
        all_cal = all(
            j["execution"].get("calibration_set_id") == device["calibration_set_id"]
            for j in jobs
        )
        if not (all_device and all_cal):
            raise RuntimeError("device run failed internal calibration/mode consistency check")
    atomic_json_dump(result, args.out)
    if os.path.exists(partial_path):
        os.remove(partial_path)
    print("\nWrote %s" % args.out)
    print_report(result)
    return result


def build_parser():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--mode", choices=["synthetic", "fake", "device"], default="synthetic",
                    help="execution mode (default synthetic; only device gives is_hardware_result=true)")
    ap.add_argument("--preset", choices=sorted(PRESETS), default="quick")
    ap.add_argument("--out", required=True, help="output JSON path; only this file and <out>.partial.json are written")
    ap.add_argument("--resume", action="store_true",
                    help="resume from <out>.partial.json if present (fingerprint-checked)")
    ap.add_argument("--shots", default=None,
                    help="comma-separated shot counts (overrides preset), e.g. 8,16,32,64,128,256")
    ap.add_argument("--repeats", type=int, default=None,
                    help="circuits per dataset per N (overrides preset)")
    ap.add_argument("--cal-shots", dest="cal_shots", type=int, default=None,
                    help="shots per calibration circuit (overrides preset)")
    ap.add_argument("--seed", type=int, default=None, help="base seed for classical draws (default 17)")
    ap.add_argument("--bootstrap", type=int, default=None,
                    help="cluster-bootstrap replicates (default 2000)")
    ap.add_argument("--n", type=int, default=None, help="pooled records n (default 200)")
    ap.add_argument("--k-a", dest="k_a", type=int, default=None, help="successes in data set A (default 60)")
    ap.add_argument("--k-b", dest="k_b", type=int, default=None,
                    help="successes in data set B (default 61; must equal k_A + 1)")
    ap.add_argument("--mu", type=float, default=None, help="probability floor mu (default 0.25)")
    ap.add_argument("--eps-target", dest="eps_target", type=float, default=None,
                    help="target epsilon for the free-privacy threshold (default 1.0)")
    ap.add_argument("--r-syn", dest="r_syn", type=float, default=None,
                    help="symmetric readout error in synthetic mode (default 0.02)")
    ap.add_argument("--fake-backend", dest="fake_backend", choices=sorted(FAKE_BACKENDS),
                    default="garnet",
                    help=(
                        "IQM fake backend for --mode fake (deneb is a star architecture with a "
                        "computational resonator; the single-qubit relocation assertion may reject "
                        "MOVE gates there)"
                    ))
    ap.add_argument("--qubit-name", dest="qubit_name", default="QB1",
                    help="IQM physical qubit name for fake/device mode (default QB1)")
    ap.add_argument("--url", default=None,
                    help="IQM server URL for device mode (fallback env IQM_SERVER_URL)")
    ap.add_argument("--quantum-computer", dest="quantum_computer", default=None,
                    help="IQM quantum computer id/alias (fallback env IQM_QUANTUM_COMPUTER)")
    ap.add_argument("--calibration-set-id", dest="calibration_set_id", default=None,
                    help="optional IQM calibration set UUID to pin")
    ap.add_argument("--use-timeslot", action="store_true",
                    help="submit device job to the timeslot queue (default on-demand queue)")
    ap.add_argument("--job-timeout", dest="job_timeout", type=float, default=3600.0,
                    help="seconds to wait for each device job result (<=0 uses the IQM client default timeout)")
    return ap


def main():
    parser = build_parser()
    args = parser.parse_args()
    run(args)


if __name__ == "__main__":
    main()
