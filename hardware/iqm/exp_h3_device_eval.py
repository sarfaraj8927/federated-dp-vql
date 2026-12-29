#!/usr/bin/env python3
"""H3: device evaluation of a simulator-trained model on public data (IQM).

Phase H3 of ``plan/experiment_plan.tex`` -- the plan's "essential migration":
take a fixed parameter vector ``theta`` (trained in simulation, e.g. a
privatized federated DP-SGD model from ``kaggle/`` Experiment 2), evaluate its
risk on the device against the exact simulator value on the *same* public
test records, and report the resolution ``b + t + gap`` of
``QML.hardware_design``.

Data are real and public by construction:

* default: the Iris data set embedded in ``public_iris.py`` (UCI Machine
  Learning Repository, Fisher 1936; 150 records, 4 features, 3 classes),
  binarized as ``positive class vs rest``;
* or ``--data-csv``: a user-supplied public CSV (numeric feature columns plus
  a label column). The file's SHA-256, row count, columns, and the per-feature
  min/max scaling to angles in ``[-pi, pi]`` are recorded in the manifest.

Encoding and loss follow ``experiments/vqc.py`` / ``exp_benchmark.py``
exactly: angle encoding ``RY`` per wire (wire ``i`` uses feature
``i mod d``), ansatz rotations, ``<Z_0>`` observable, loss
``(1 - y*<Z0>)/2`` with ``y in {-1, +1}``.

Threat model: route (iii) when ``theta`` comes from a privatized training
run (its ``epsilon`` is recorded when the theta file provides it), else
route (i) public/synthetic evaluation of a fixed vector. Either way the
*device* evaluation runs on public records only and spends no privacy
budget; the formal budget, if any, was spent by the classical mechanism
during simulator training (standing decision, ``plan/experiment_plan.tex``).

Resolution: ``b`` is read from an H2 results file (``--h2-results``, our own
``exp_h2_fidelity.py`` JSON) or ``--b``; ``t`` is the Hoeffding shot term
``sqrt(log(2/delta)/(2*n_test*N))`` and ``gap`` the test-set term
``sqrt(log(2/delta)/(2*n_test))`` (``QML.testSetSize_design`` form). If ``b``
is unknown the readable resolution is ``null`` -- the script does not invent
one.  Modes/auth/resume mirror ``exp_h4_shot_privacy.py``; only a completed
``device`` run has ``is_hardware_result: true``.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import math
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(REPO_ROOT, "experiments"))

import iqm_harness as H  # noqa: E402
import public_iris  # noqa: E402

SCHEMA_VERSION = "1.0"
EXPERIMENT_NAME = "H3_device_evaluation_iqm"

PRESETS = {
    "quick": {"max_records": 24, "shots": 1024, "cal_shots": 1000},
    "full": {"max_records": 150, "shots": 4096, "cal_shots": 3000},
}


def make_gates(q, layers):
    return [("ry" if k % 2 == 0 else "rz", k % q) for k in range(2 * q * layers)]


def load_iris(positive_class):
    if positive_class not in public_iris.IRIS_CLASSES:
        raise SystemExit("--positive-class must be one of %r" % (public_iris.IRIS_CLASSES,))
    X = [list(map(float, row)) for row in public_iris.IRIS_FEATURES]
    labels = list(public_iris.IRIS_LABELS)
    y = [1 if lab == positive_class else -1 for lab in labels]
    meta = {
        "dataset": "UCI Iris (embedded, public_iris.py)",
        "uci_file_sha256": public_iris.UCI_FILE_SHA256,
        "n_rows_total": len(X),
        "feature_names": list(public_iris.IRIS_FEATURE_NAMES),
        "positive_class": positive_class,
        "label_counts": {c: labels.count(c) for c in sorted(set(labels))},
        "binary_counts": {"+1": y.count(1), "-1": y.count(-1)},
    }
    return X, y, labels, meta


def load_csv(path, label_col, positive_value):
    with open(path, "rb") as fh:
        raw = fh.read()
    sha = hashlib.sha256(raw).hexdigest()
    rows = list(csv.DictReader(raw.decode("utf-8").splitlines()))
    if not rows or label_col not in rows[0]:
        raise SystemExit("CSV %s has no %r column" % (path, label_col))
    feature_names = [c for c in rows[0] if c != label_col]
    if not feature_names:
        raise SystemExit("CSV %s has no feature columns" % path)
    X, y, labels = [], [], []
    for r_i, row in enumerate(rows):
        try:
            X.append([float(row[c]) for c in feature_names])
        except (TypeError, ValueError) as exc:
            raise SystemExit("non-numeric feature in CSV row %d: %s" % (r_i, exc))
        lab = str(row[label_col]).strip()
        labels.append(lab)
        y.append(1 if lab == str(positive_value) else -1)
    kinds = sorted(set(labels))
    meta = {
        "dataset": "public CSV (--data-csv)",
        "csv_path": os.path.abspath(path),
        "csv_file_sha256": sha,
        "n_rows_total": len(X),
        "feature_names": feature_names,
        "label_column": label_col,
        "positive_value": str(positive_value),
        "label_values": kinds,
        "binary_counts": {"+1": y.count(1), "-1": y.count(-1)},
    }
    return X, y, labels, meta


def scale_features(X):
    d = len(X[0])
    mins = [min(row[j] for row in X) for j in range(d)]
    maxs = [max(row[j] for row in X) for j in range(d)]
    scaled = []
    for row in X:
        scaled.append([
            (-math.pi + 2.0 * math.pi * (row[j] - mins[j]) / (maxs[j] - mins[j]))
            if maxs[j] > mins[j] else 0.0
            for j in range(d)])
    return scaled, mins, maxs


def load_theta(args, T):
    meta = {"source": None, "epsilon": None, "theta_random_seed": None}
    if args.theta_random_seed is not None:
        rng = random.Random(int(args.theta_random_seed))
        theta = [rng.uniform(-math.pi, math.pi) for _ in range(T)]
        meta.update({"source": "random smoke theta (--theta-random-seed); untrained, not a DP model",
                     "theta_random_seed": int(args.theta_random_seed)})
        return theta, meta
    if not args.theta_file:
        raise SystemExit(
            "H3 needs --theta-file (JSON list, {theta: [...], epsilon: ...}, or a "
            "kaggle/ benchmark JSON with per_seed records) or --theta-random-seed "
            "for a labelled smoke run")
    data = H.load_json(args.theta_file)
    theta = None
    if isinstance(data, list):
        theta = data
    elif isinstance(data, dict) and isinstance(data.get("theta"), list):
        theta = data["theta"]
        meta["epsilon"] = data.get("epsilon")
    elif isinstance(data, dict) and isinstance(data.get("per_seed"), list) and data["per_seed"]:
        entry = data["per_seed"][int(args.theta_seed_index)]
        theta = entry.get("theta") or entry.get("final_theta")
        meta["epsilon"] = entry.get("epsilon", data.get("epsilon"))
        meta["per_seed_index"] = int(args.theta_seed_index)
    if theta is None:
        raise SystemExit(
            "could not find a theta vector in %s (expected a list, {theta: [...]}, "
            "or kaggle per_seed records)" % args.theta_file)
    theta = [float(v) for v in theta]
    if len(theta) != T:
        raise SystemExit(
            "theta length %d does not match T=%d (q=%d, layers=%d); adjust --qubits/--layers"
            % (len(theta), T, args.qubits, args.layers))
    meta.update({"source": "file %s" % os.path.abspath(args.theta_file),
                 "file_sha256": hashlib.sha256(
                     open(args.theta_file, "rb").read()).hexdigest()})
    return theta, meta


def load_b(args):
    if args.b is not None:
        return float(args.b), {"source": "--b value", "b": float(args.b)}
    if args.h2_results:
        data = H.load_json(args.h2_results)
        val = None
        try:
            val = float(data["analysis"]["verdict"]["b_hat_raw"])
        except (KeyError, TypeError, ValueError):
            raise SystemExit(
                "--h2-results %s does not contain analysis.verdict.b_hat_raw "
                "(expected an exp_h2_fidelity.py output)" % args.h2_results)
        sha = hashlib.sha256(open(args.h2_results, "rb").read()).hexdigest()
        return val, {"source": "H2 results file", "path": os.path.abspath(args.h2_results),
                     "file_sha256": sha, "b_hat_raw": val,
                     "h2_is_hardware_result": bool(data.get("is_hardware_result"))}
    return None, {"source": None, "b": None,
                 "note": "no --b/--h2-results given; resolution not readable"}


def build_logical_circuits(q, gates, entangle, records_scaled):
    from qiskit import QuantumCircuit

    circuits = {"cal0": None, "cal1": None}
    cal0 = QuantumCircuit(q, 1, name="cal0")
    cal0.measure(0, 0)
    circuits["cal0"] = cal0
    cal1 = QuantumCircuit(q, 1, name="cal1")
    cal1.x(0)
    cal1.measure(0, 0)
    circuits["cal1"] = cal1
    for rec in records_scaled:
        qc = QuantumCircuit(q, 1, name=rec["circuit_id"])
        feat = rec["scaled"]
        for i in range(q):
            qc.ry(feat[i % len(feat)], i)
        for k, (kind, wire) in enumerate(gates):
            if kind == "ry":
                qc.ry(rec["theta"][k], wire)
            else:
                qc.rz(rec["theta"][k], wire)
            if (k + 1) % q == 0:
                if entangle == "ring":
                    pairs = [(i, (i + 1) % q) for i in range(q)]
                elif entangle == "chain":
                    pairs = [(i, i + 1) for i in range(q - 1)]
                else:
                    pairs = []
                for c, t in pairs:
                    qc.cx(c, t)
        qc.measure(0, 0)
        circuits[rec["circuit_id"]] = qc
    return circuits


def analyze(record, delta=0.05):
    cfg = record["config"]
    shots = int(cfg["shots"])
    recs = {r["circuit_id"]: r for r in record["records"]}
    cal_bits = {}
    data_mem = {}
    for job in record["jobs"]:
        if job["kind"] in ("calibration_pre", "calibration_post"):
            phase = "pre" if job["kind"].endswith("pre") else "post"
            bucket = cal_bits.setdefault(phase, {"cal0": [], "cal1": []})
            for c in job["circuits"]:
                bucket[c["template_id"]].append(c["memory"])
        elif job["kind"] == "data":
            for c in job["circuits"]:
                data_mem[c["circuit_id"]] = c["memory"]
    n0 = n1 = f0 = f1 = 0
    for phase in ("pre", "post"):
        if phase not in cal_bits:
            raise ValueError("missing calibration_%s job" % phase)
        b0 = "".join(cal_bits[phase]["cal0"])
        b1 = "".join(cal_bits[phase]["cal1"])
        n0 += len(b0); f0 += b0.count("1")
        n1 += len(b1); f1 += len(b1) - b1.count("1")
    r0, r1 = f0 / n0, f1 / n1
    denom = 1.0 - r0 - r1

    per_record = []
    loss_sim, loss_raw, loss_corr, diffs = [], [], [], []
    err_sim = err_raw = 0
    for cid in sorted(recs):
        rec = recs[cid]
        mem = data_mem.get(cid)
        if mem is None or len(mem) != shots:
            raise ValueError("memory missing/length mismatch for %s" % cid)
        ones = mem.count("1")
        p1 = ones / shots
        est = 1.0 - 2.0 * p1
        p_corr = (p1 - r0) / denom if denom > 0 else None
        est_corr = (1.0 - 2.0 * p_corr) if p_corr is not None else None
        exact = float(rec["exact_z"])
        y = int(rec["y"])
        ls = (1.0 - y * exact) / 2.0
        lr = (1.0 - y * est) / 2.0
        lc = (1.0 - y * est_corr) / 2.0 if est_corr is not None else None
        loss_sim.append(ls); loss_raw.append(lr)
        if lc is not None:
            loss_corr.append(lc)
        diffs.append(lr - ls)
        err_sim += (1 if (exact >= 0) else -1) != y
        err_raw += (1 if (est >= 0) else -1) != y
        per_record.append({
            "circuit_id": cid, "dataset_index": int(rec["dataset_index"]),
            "label": rec["label"], "y": y, "exact_z": exact,
            "ones": ones, "est_z_raw": est, "est_z_corrected": est_corr,
            "loss_simulator": ls, "loss_device_raw": lr, "loss_device_corrected": lc})
    n = len(per_record)
    def mean(v):
        return sum(v) / len(v) if v else None
    # paired bootstrap over records for the risk difference and risks
    rng = random.Random(int(cfg.get("bootstrap_seed", 1)))
    n_boot = int(cfg.get("bootstrap_replicates", 2000))
    boot = {"diff_raw": [], "risk_sim": [], "risk_raw": []}
    for _ in range(n_boot):
        idx = [rng.randrange(n) for _ in range(n)]
        boot["diff_raw"].append(sum(diffs[i] for i in idx) / n)
        boot["risk_sim"].append(sum(loss_sim[i] for i in idx) / n)
        boot["risk_raw"].append(sum(loss_raw[i] for i in idx) / n)

    b_val = record.get("b_value_for_resolution")
    delta_f = float(delta)
    t_shot = math.sqrt(math.log(2.0 / delta_f) / (2.0 * n * shots)) if n else None
    gap = math.sqrt(math.log(2.0 / delta_f) / (2.0 * n)) if n else None
    readable = (b_val + t_shot + gap) if (b_val is not None and t_shot is not None) else None
    diff_mean = mean(diffs)
    agreement = (abs(diff_mean) <= readable) if (readable is not None and diff_mean is not None) else None
    return {
        "counts_summary": {
            "records_evaluated": n, "shots_per_circuit": shots,
            "cal_shots_per_circuit": int(cfg["cal_shots"]),
            "total_shots": sum(int(j.get("total_shots", 0)) for j in record["jobs"]),
            "jobs": len(record["jobs"])},
        "calibration_pooled": {
            "r0_P1given0": r0, "r1_P0given1": r1, "r_sym": 0.5 * (r0 + r1),
            "r0_wilson_ci95": H.wilson_ci(f0, n0), "r1_wilson_ci95": H.wilson_ci(f1, n1),
            "n_cal0": n0, "n_cal1": n1},
        "per_record": per_record,
        "risks": {
            "simulator_risk": mean(loss_sim),
            "device_risk_raw": mean(loss_raw),
            "device_risk_readout_corrected": mean(loss_corr),
            "simulator_error_rate": err_sim / n if n else None,
            "device_error_rate_raw": err_raw / n if n else None,
            "difference_device_minus_simulator_raw": diff_mean,
            "difference_bootstrap_ci95": H.bootstrap_ci95(boot["diff_raw"]),
            "simulator_risk_bootstrap_ci95": H.bootstrap_ci95(boot["risk_sim"]),
            "device_risk_bootstrap_ci95": H.bootstrap_ci95(boot["risk_raw"]),
            "bootstrap_replicates": n_boot,
            "bootstrap_seed": int(cfg.get("bootstrap_seed", 1)),
        },
        "resolution": {
            "formula": "b + t + gap (QML.hardware_design)",
            "b": b_val,
            "b_source": record.get("b_source_for_resolution"),
            "t_shot": t_shot,
            "t_formula": "sqrt(log(2/delta)/(2*n_test*N))",
            "gap_test_set": gap,
            "gap_formula": "sqrt(log(2/delta)/(2*n_test)) (QML.testSetSize_design form)",
            "delta": delta_f,
            "readable_resolution": readable,
            "agree_within_resolution": agreement,
            "note": ("resolution is readable only when b is supplied (--b/--h2-results); "
                     "t and gap are design-rule terms at the stated delta"),
        },
        "verdict": {
            "device_simulator_agree_within_resolution": agreement,
            "interpretation": (
                "agreement within b+t+gap supports transfer of the simulator risk "
                "reading to the device for this theta/subset/calibration snapshot; "
                "a gap beyond resolution is itself the finding (plan H3 abort rule)"
                if agreement else
                "no readable resolution (b unknown) or disagreement beyond resolution; "
                "see resolution block"),
        },
    }


def print_report(result):
    dev = result["device"]
    an = result["analysis"]
    rk = an["risks"]
    print("\nH3 device evaluation -- preset %r, mode %r" % (result["preset"], dev["mode"]))
    if not result["is_hardware_result"]:
        print("   ** NOT A HARDWARE RESULT: synthetic/fake code path **")
    else:
        print("   ** IQM device execution: is_hardware_result=true **")
    print("   dataset=%r records=%d theta_source=%r epsilon=%r" % (
        result["dataset"]["dataset"], an["counts_summary"]["records_evaluated"],
        result["theta"]["source"], result["theta"].get("epsilon")))
    print("   simulator risk=%.4f device risk raw=%.4f corrected=%s diff=%.4f CI=%s" % (
        rk["simulator_risk"], rk["device_risk_raw"],
        "n/a" if rk["device_risk_readout_corrected"] is None
        else "%.4f" % rk["device_risk_readout_corrected"],
        rk["difference_device_minus_simulator_raw"],
        ["%.4f" % v for v in rk["difference_bootstrap_ci95"]]))
    res = an["resolution"]
    print("   resolution b=%s t=%.4f gap=%.4f readable=%s agree=%s" % (
        res["b"], res["t_shot"], res["gap_test_set"],
        "null" if res["readable_resolution"] is None else "%.4f" % res["readable_resolution"],
        res["agree_within_resolution"]))


def run(args):
    started = H.utc_now()
    wall0 = time.time()
    preset = PRESETS[args.preset]
    q = int(args.qubits)
    layers = int(args.layers)
    T = 2 * q * layers
    shots = int(args.shots if args.shots is not None else preset["shots"])
    cal_shots = int(args.cal_shots if args.cal_shots is not None else preset["cal_shots"])
    max_records = int(args.max_records if args.max_records is not None else preset["max_records"])
    if q < 1 or layers < 1 or shots < 1 or cal_shots < 1 or max_records < 1:
        raise SystemExit("qubits/layers/shots/cal-shots/max-records must be positive")
    if not (0.0 < float(args.delta) < 1.0):
        raise SystemExit("--delta must lie in (0,1)")

    theta, theta_meta = load_theta(args, T)
    if args.data_csv:
        X, y, labels, ds_meta = load_csv(args.data_csv, args.label_col, args.positive_value)
    else:
        X, y, labels, ds_meta = load_iris(args.positive_class)
    scaled_all, mins, maxs = scale_features(X)
    ds_meta.update({"feature_mins": mins, "feature_maxs": maxs,
                    "scaling": "angle = -pi + 2pi*(x-min)/(max-min) per feature, fit on the full public set",
                    "encoding": "vqc.Circuit.run: wire i gets RY(scaled[i mod d]) for i<q"})
    order_all = list(range(len(X)))
    random.Random(H.derive_seed(int(args.seed), "h3_subset")).shuffle(order_all)
    subset = sorted(order_all[:max_records])
    # execution order shuffled independently (drift fairness), subset recorded
    exec_order = list(subset)
    random.Random(H.derive_seed(int(args.seed), "h3_exec_order")).shuffle(exec_order)

    import vqc
    gates = make_gates(q, layers)
    ent = {"ring": True, "chain": "chain", "none": False}[args.entangle]
    circ = vqc.Circuit(q, gates, entangle=ent)
    records = []
    for pos, idx in enumerate(subset):
        exact = vqc.expectation_z(circ.run(theta, scaled_all[idx]), q, 0)
        records.append({
            "circuit_id": "rec_%03d_idx%03d" % (pos, idx),
            "dataset_index": int(idx), "label": labels[idx], "y": int(y[idx]),
            "scaled": scaled_all[idx], "exact_z": exact, "theta": theta})
    rec_by_id = {r["circuit_id"]: r for r in records}
    specs = [
        {"job_id": "calibration_pre", "kind": "calibration_pre", "shots_per_circuit": cal_shots,
         "circuits": [{"circuit_id": "cal_pre_cal0", "template_id": "cal0", "record_id": None},
                      {"circuit_id": "cal_pre_cal1", "template_id": "cal1", "record_id": None}]},
        {"job_id": "data", "kind": "data", "shots_per_circuit": shots,
         "circuits": [{"circuit_id": rec_by_id_by_index(records, i)["circuit_id"],
                       "template_id": rec_by_id_by_index(records, i)["circuit_id"],
                       "record_id": rec_by_id_by_index(records, i)["circuit_id"]}
                      for i in exec_order]},
        {"job_id": "calibration_post", "kind": "calibration_post", "shots_per_circuit": cal_shots,
         "circuits": [{"circuit_id": "cal_post_cal0", "template_id": "cal0", "record_id": None},
                      {"circuit_id": "cal_post_cal1", "template_id": "cal1", "record_id": None}]},
    ]
    planned_ids = [s["job_id"] for s in specs]
    b_val, b_source = load_b(args)
    config = {
        "preset": args.preset, "mode": args.mode, "qubits": q, "layers": layers, "T": T,
        "entangle": args.entangle, "shots": shots, "cal_shots": cal_shots,
        "max_records": max_records, "seed": int(args.seed), "delta": float(args.delta),
        "bootstrap_replicates": int(args.bootstrap),
        "bootstrap_seed": H.derive_seed(int(args.seed), "h3_bootstrap"),
        "synthetic_readout_error": float(args.r_syn) if args.mode == "synthetic" else None,
        "synthetic_expectation_offset": float(args.syn_offset) if args.mode == "synthetic" else None,
        "total_shots_planned": max_records * shots + 4 * cal_shots,
        "jobs_planned": 3,
    }

    backend, phys_idx, phys_names, cal_id = H.resolve_backend(
        args.mode, q, fake_backend=args.fake_backend,
        physical_qubits_arg=args.physical_qubits, url=args.url,
        quantum_computer=args.quantum_computer,
        calibration_set_id=args.calibration_set_id)
    device = H.device_manifest(
        args.mode, backend, phys_idx, phys_names, cal_id,
        fake_backend=args.fake_backend, url=args.url,
        quantum_computer=args.quantum_computer,
        calibration_set_id=args.calibration_set_id, use_timeslot=args.use_timeslot)
    if args.mode == "device":
        bc = getattr(backend, "_calibration_set_id", None)
        if bc is not None:
            device["calibration_set_id"] = str(bc)

    transpiled = {}
    layout_details = []
    exemplar_qasm = None
    if args.mode != "synthetic":
        logical = build_logical_circuits(q, gates, args.entangle, records)
        uniq_names = ["cal0", "cal1"] + [r["circuit_id"] for r in records]
        trans_list, layout_details = H.transpile_circuits(
            [logical[n] for n in uniq_names], backend, phys_idx, int(args.seed),
            optimization_level=int(getattr(args, "opt_level", 0)))
        transpiled = dict(zip(uniq_names, trans_list))
        exemplar_qasm, _f = H.qasm_export(transpiled[records[0]["circuit_id"]])

    fp_payload = {
        "experiment": EXPERIMENT_NAME, "config": config, "dataset": ds_meta,
        "theta_meta": theta_meta, "theta": theta,
        "subset": subset, "exec_order": exec_order, "b_source": b_source,
        "device": {k: device.get(k) for k in
                   ("mode", "device_name", "fake_backend", "quantum_computer",
                    "server_url", "physical_qubit_names", "physical_qubit_indices",
                    "calibration_set_id")},
        "layout": layout_details,
    }
    fingerprint = H.fingerprint(fp_payload)
    partial_path = args.out + ".partial.json"
    partial = None
    resumed = False
    if args.resume and os.path.exists(partial_path):
        partial = H.load_json(partial_path)
        if partial.get("fingerprint") != fingerprint:
            raise SystemExit("refusing to resume: fingerprint mismatch at %s" % partial_path)
        resumed = True
        print("Resuming from %s (%d/%d jobs)" % (partial_path, len(partial.get("jobs", {})),
                                                 len(planned_ids)), flush=True)
    if partial is None:
        partial = {"schema_version": SCHEMA_VERSION, "experiment": EXPERIMENT_NAME,
                   "fingerprint": fingerprint, "created_utc": started,
                   "updated_utc": started, "planned_job_ids": planned_ids, "jobs": {}}
        H.atomic_json_dump(partial, partial_path)
    elif partial.get("planned_job_ids") != planned_ids:
        raise SystemExit("refusing to resume: job plan differs from checkpoint")

    print("== H3 device eval: mode=%s preset=%s q=%d T=%d records=%d shots=%d ==" % (
        args.mode, args.preset, q, T, len(records), shots), flush=True)
    for idx, spec in enumerate(specs, start=1):
        jid = spec["job_id"]
        if jid in partial["jobs"]:
            print("   [%d/%d] %s already in checkpoint" % (idx, len(planned_ids), jid), flush=True)
            continue
        print("   [%d/%d] running %s (%d circuits x %d shots) ..." % (
            idx, len(planned_ids), jid, len(spec["circuits"]), spec["shots_per_circuit"]),
            flush=True)
        t0 = time.time()
        if args.mode == "synthetic":
            probs = []
            for c in spec["circuits"]:
                if c["template_id"] == "cal0":
                    probs.append(0.0)
                elif c["template_id"] == "cal1":
                    probs.append(1.0)
                else:
                    probs.append((1.0 - rec_by_id[c["record_id"]]["exact_z"]) / 2.0)
            offset = 0.0 if spec["kind"].startswith("calibration") else float(args.syn_offset)
            memories, seeds = H.run_synthetic_batch(
                probs, spec["shots_per_circuit"], int(args.seed), jid,
                r_syn=float(args.r_syn), offset_z=offset)
            execution = {"mode": "synthetic",
                         "synthetic_readout_error": float(args.r_syn),
                         "synthetic_expectation_offset": float(args.syn_offset),
                         "sdk_job_id": None, "calibration_set_id": "synthetic",
                         "calibration_set_id_source": "synthetic",
                         "submitted_utc": H.utc_now()}
        else:
            circuits_t = []
            for c in spec["circuits"]:
                tc = transpiled[c["template_id"]].copy()
                tc.name = c["circuit_id"]
                circuits_t.append(tc)
            if args.mode == "fake":
                memories, execution = H.run_fake_batch(
                    circuits_t, spec["shots_per_circuit"], backend,
                    int(args.seed), jid, device["calibration_set_id"])
                seeds = [execution.get("simulator_seed")] * len(circuits_t)
            else:
                memories, execution = H.run_device_batch(
                    circuits_t, spec["shots_per_circuit"], backend, jid,
                    device["calibration_set_id"], use_timeslot=args.use_timeslot,
                    job_timeout=args.job_timeout)
                seeds = [None] * len(circuits_t)
            execution["submitted_utc"] = execution.get("submitted_utc", H.utc_now())
        job_circuits = []
        for c, mem, sd in zip(spec["circuits"], memories, seeds):
            job_circuits.append({
                "circuit_id": c["circuit_id"], "template_id": c["template_id"],
                "record_id": c["record_id"], "shots": int(spec["shots_per_circuit"]),
                "rng_seed": sd, "memory": mem})
        job = {"job_id": jid, "kind": spec["kind"],
               "shots_per_circuit": int(spec["shots_per_circuit"]),
               "n_circuits": len(job_circuits),
               "total_shots": sum(c["shots"] for c in job_circuits),
               "circuits": job_circuits, "execution": execution,
               "wall_seconds": time.time() - t0}
        partial["jobs"][jid] = job
        partial["updated_utc"] = H.utc_now()
        H.atomic_json_dump(partial, partial_path)
        print("      done in %.2fs" % job["wall_seconds"], flush=True)

    jobs = [partial["jobs"][jid] for jid in planned_ids]
    route = "(iii)" if theta_meta.get("epsilon") is not None else "(i)"
    manifest = {
        "experiment": EXPERIMENT_NAME, "schema_version": SCHEMA_VERSION,
        "preset": args.preset, "mode": args.mode, "status": "complete",
        "is_hardware_result": bool(device["is_hardware_result"]),
        "started_utc": started, "completed_utc": H.utc_now(),
        "resumed_from_checkpoint": bool(resumed),
        "this_process_wall_seconds": time.time() - wall0,
        "total_job_wall_seconds": sum(float(j.get("wall_seconds", 0.0)) for j in jobs),
        "config": config, "device": device,
        "dataset": ds_meta,
        "theta": dict(theta_meta, vector=theta),
        "b_value_for_resolution": b_val,
        "b_source_for_resolution": b_source,
        "threat_model": {
            "route": route,
            "route_name": ("privatized model evaluated on public data" if route == "(iii)"
                           else "public data only, fixed theta"),
            "private_records_submitted": False,
            "privacy_budget_spent_on_device": False,
            "theta_epsilon_recorded": theta_meta.get("epsilon"),
            "note": ("evaluation spends no budget; any DP guarantee was spent by the "
                     "classical mechanism during simulator training (standing decision)"),
        },
        "circuits": {
            "conventions": ("experiments/vqc.py + exp_benchmark loss (1-y<Z0>)/2; "
                            "wire i encoding RY(scaled[i mod d]); observable wire 0"),
            "gates": [{"index": k, "kind": kind, "wire": wire}
                      for k, (kind, wire) in enumerate(gates)],
            "entangle": args.entangle,
            "exemplar_circuit_id": records[0]["circuit_id"],
            "exemplar_qasm": exemplar_qasm,
            "layout_details": layout_details,
        },
        "records": [{"circuit_id": r["circuit_id"], "dataset_index": r["dataset_index"],
                     "label": r["label"], "y": r["y"], "scaled": r["scaled"],
                     "exact_z": r["exact_z"]} for r in records],
        "subset_indices": subset,
        "execution_order_indices": exec_order,
        "jobs": jobs,
        "environment": H.environment_info(extra_packages=("scikit-learn",)),
        "notes": [
            "Real public data (UCI Iris embedded or user CSV); provenance and scaling in dataset block.",
            "Only a completed device-mode JSON with is_hardware_result=true is hardware evidence.",
            "Resolution readable only when b supplied; see analysis.resolution.",
        ],
    }
    manifest["analysis"] = analyze(manifest, delta=float(args.delta))
    H.atomic_json_dump(manifest, args.out)
    if os.path.exists(partial_path):
        os.remove(partial_path)
    print("\nWrote %s" % args.out)
    print_report(manifest)
    return manifest


def rec_by_id_by_index(records, idx):
    for r in records:
        if r["dataset_index"] == idx:
            return r
    raise KeyError(idx)


def build_parser():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    H.add_common_args(ap)
    ap.add_argument("--max-records", dest="max_records", type=int, default=None,
                    help="public records to evaluate (overrides preset)")
    ap.add_argument("--bootstrap", type=int, default=2000,
                    help="paired record-bootstrap replicates for risk differences")
    ap.add_argument("--delta", type=float, default=0.05,
                    help="confidence delta for t/gap design-rule terms")
    ap.add_argument("--theta-file", dest="theta_file", default=None,
                    help="JSON theta: list, {theta, epsilon}, or kaggle per_seed output")
    ap.add_argument("--theta-seed-index", dest="theta_seed_index", type=int, default=0,
                    help="per_seed index when --theta-file is a kaggle benchmark JSON")
    ap.add_argument("--theta-random-seed", dest="theta_random_seed", type=int, default=None,
                    help="smoke option: seeded random untrained theta (labelled non-DP)")
    ap.add_argument("--data-csv", dest="data_csv", default=None,
                    help="public CSV with numeric features + label column (default: embedded UCI Iris)")
    ap.add_argument("--label-col", dest="label_col", default="label")
    ap.add_argument("--positive-value", dest="positive_value", default="1",
                    help="label value mapped to y=+1 (CSV mode)")
    ap.add_argument("--positive-class", dest="positive_class", default="virginica",
                    help="Iris class mapped to y=+1 (embedded mode)")
    ap.add_argument("--b", type=float, default=None, help="systematic offset b for resolution")
    ap.add_argument("--h2-results", dest="h2_results", default=None,
                    help="H2 results JSON to read b_hat_raw from")
    return ap


def main():
    run(build_parser().parse_args())


if __name__ == "__main__":
    main()
