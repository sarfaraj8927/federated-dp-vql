#!/usr/bin/env python3
"""H2: expectation-value fidelity on IQM -- measure the systematic offset b.

Phase H2 of ``plan/experiment_plan.tex``.  Entry in the plan assumes H1 kept
the calibration stable; this script is standalone and measures its own
pre/post readout calibration on the measured wire, but it does **not**
replace H1 (no randomized benchmarking) and it does not by itself establish
the full H1 budget.

Procedure: for seeded random parameter vectors of the repository ansatz
(``experiments/vqc.py`` conventions: angle encoding absent here, ``RY/RZ``
trainable rotations, ring/chain CNOT entanglers after every ``q`` rotations,
observable ``Z_0``), the exact ``<Z_0>`` is computed with the reference
state-vector simulator, the same circuits are executed at a fixed shot count
``N`` (synthetic / IQM fake backend / IQM device), and the deviations
``device_estimate - exact`` give

* ``b_hat = max_i |deviation_i|`` (the plan's abort threshold is ``b > 0.1``
  on a ``[-1, 1]`` observable),
* the mean deviation (bias that readout mitigation may remove),
* the RMS deviation (scatter that more shots reduce),
* mitigated values after readout correction with the measured flip rates.

Threat model route (i): no data of any kind is submitted; circuits are fixed
parameter vectors.  Modes, authentication, resume, and JSON contract mirror
``exp_h4_shot_privacy.py``.  Only a completed ``device`` run has
``is_hardware_result: true``.
"""

from __future__ import annotations

import argparse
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

SCHEMA_VERSION = "1.0"
EXPERIMENT_NAME = "H2_expectation_fidelity_iqm"

PRESETS = {
    "quick": {"vectors": 12, "shots": 1024, "cal_shots": 1000},
    "full": {"vectors": 50, "shots": 4096, "cal_shots": 3000},
}


def make_gates(q, layers):
    return [("ry" if k % 2 == 0 else "rz", k % q) for k in range(2 * q * layers)]


def make_vqc_circuit(q, gates, entangle):
    import vqc

    ent = {"ring": True, "chain": "chain", "none": False}[entangle]
    return vqc.Circuit(q, gates, entangle=ent)


def exact_expectation(q, gates, entangle, theta):
    circ = make_vqc_circuit(q, gates, entangle)
    return circ_expectation(circ, theta)


def circ_expectation(circ, theta):
    import vqc

    state = circ.run(list(theta), None)
    return vqc.expectation_z(state, circ.qubits, 0)


def build_vectors(config):
    q = config["qubits"]
    T = 2 * q * config["layers"]
    vectors = []
    for idx in range(config["vectors"]):
        seed = H.derive_seed(config["seed"], "h2_vector:%d" % idx)
        rng = random.Random(seed)
        theta = [rng.uniform(-math.pi, math.pi) for _ in range(T)]
        vectors.append({"vector_id": "vec_%03d" % idx, "rng_seed": seed, "theta": theta})
    return vectors


def manual_qasm(q, gates, entangle, theta, name):
    lines = ["OPENQASM 2.0;", 'include "qelib1.inc";',
             "qreg q[%d];" % q, "creg c[1];"]
    for k, (kind, wire) in enumerate(gates):
        lines.append("%s(%.17g) q[%d];" % (kind, theta[k], wire))
        if (k + 1) % q == 0:
            if entangle == "ring":
                pairs = [(i, (i + 1) % q) for i in range(q)]
            elif entangle == "chain":
                pairs = [(i, i + 1) for i in range(q - 1)]
            else:
                pairs = []
            for c, t in pairs:
                lines.append("cx q[%d],q[%d];" % (c, t))
    lines.append("measure q[0] -> c[0];")
    return "\n".join(lines) + "\n"


def build_logical_circuits(q, gates, entangle, vectors):
    from qiskit import QuantumCircuit

    circuits = {}
    cal0 = QuantumCircuit(q, 1, name="cal0")
    cal0.measure(0, 0)
    circuits["cal0"] = cal0
    cal1 = QuantumCircuit(q, 1, name="cal1")
    cal1.x(0)
    cal1.measure(0, 0)
    circuits["cal1"] = cal1
    for vec in vectors:
        qc = QuantumCircuit(q, 1, name=vec["vector_id"])
        for k, (kind, wire) in enumerate(gates):
            if kind == "ry":
                qc.ry(vec["theta"][k], wire)
            else:
                qc.rz(vec["theta"][k], wire)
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
        circuits[vec["vector_id"]] = qc
    return circuits


def build_job_specs(config, vectors):
    order = list(vectors)
    random.Random(H.derive_seed(config["seed"], "h2_data_order")).shuffle(order)
    specs = [
        {"job_id": "calibration_pre", "kind": "calibration_pre",
         "shots_per_circuit": config["cal_shots"],
         "circuits": [
             {"circuit_id": "cal_pre_cal0", "template_id": "cal0", "vector_id": None},
             {"circuit_id": "cal_pre_cal1", "template_id": "cal1", "vector_id": None}]},
        {"job_id": "data", "kind": "data", "shots_per_circuit": config["shots"],
         "circuits": [{"circuit_id": "%s_run" % v["vector_id"],
                       "template_id": v["vector_id"], "vector_id": v["vector_id"]}
                      for v in order]},
        {"job_id": "calibration_post", "kind": "calibration_post",
         "shots_per_circuit": config["cal_shots"],
         "circuits": [
             {"circuit_id": "cal_post_cal0", "template_id": "cal0", "vector_id": None},
             {"circuit_id": "cal_post_cal1", "template_id": "cal1", "vector_id": None}]},
    ]
    return specs, [v["vector_id"] for v in order]


def analyze(record):
    cfg = record["config"]
    vectors = {v["vector_id"]: v for v in record["vectors"]}
    shots = int(cfg["shots"])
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
                data_mem[c["vector_id"]] = c["memory"]
        else:
            raise ValueError("unknown job kind %r" % job["kind"])
    for phase in ("pre", "post"):
        if phase not in cal_bits:
            raise ValueError("missing calibration_%s job" % phase)

    def cal_summary(phase):
        b0 = "".join(cal_bits[phase]["cal0"])
        b1 = "".join(cal_bits[phase]["cal1"])
        f0, f1 = b0.count("1"), len(b1) - b1.count("1")
        r0, r1 = f0 / len(b0), f1 / len(b1)
        return {"r0_P1given0": r0, "r0_wilson_ci95": H.wilson_ci(f0, len(b0)),
                "r1_P0given1": r1, "r1_wilson_ci95": H.wilson_ci(f1, len(b1)),
                "r_sym": 0.5 * (r0 + r1), "n_cal0": len(b0), "n_cal1": len(b1)}

    pre, post = cal_summary("pre"), cal_summary("post")
    n0 = pre["n_cal0"] + post["n_cal0"]
    f0 = int(round(pre["r0_P1given0"] * pre["n_cal0"] + post["r0_P1given0"] * post["n_cal0"]))
    n1 = pre["n_cal1"] + post["n_cal1"]
    f1 = int(round(pre["r1_P0given1"] * pre["n_cal1"] + post["r1_P0given1"] * post["n_cal1"]))
    r0, r1 = f0 / n0, f1 / n1
    pooled = {"r0_P1given0": r0, "r1_P0given1": r1, "r_sym": 0.5 * (r0 + r1),
              "r0_wilson_ci95": H.wilson_ci(f0, n0), "r1_wilson_ci95": H.wilson_ci(f1, n1),
              "n_cal0": n0, "n_cal1": n1}
    denom = 1.0 - r0 - r1

    per_vector = []
    devs, devs_corr = [], []
    within3 = 0
    for vid in sorted(vectors):
        mem = data_mem.get(vid)
        if mem is None:
            raise ValueError("missing data circuit for %s" % vid)
        if len(mem) != shots:
            raise ValueError("memory length mismatch for %s" % vid)
        ones = mem.count("1")
        p1 = ones / shots
        est = 1.0 - 2.0 * p1
        exact = float(vectors[vid]["exact_z"])
        p_corr = (p1 - r0) / denom if denom > 0 else None
        est_corr = (1.0 - 2.0 * p_corr) if p_corr is not None else None
        sigma = math.sqrt(max(0.0, 1.0 - exact * exact) / shots)
        dev = est - exact
        dev_corr = (est_corr - exact) if est_corr is not None else None
        zscore = dev / sigma if sigma > 0 else None
        if zscore is not None and abs(zscore) <= 3.0:
            within3 += 1
        devs.append(dev)
        if dev_corr is not None:
            devs_corr.append(dev_corr)
        per_vector.append({
            "vector_id": vid, "exact_z": exact, "ones": ones, "shots": shots,
            "est_z_raw": est, "est_z_readout_corrected": est_corr,
            "deviation_raw": dev, "deviation_corrected": dev_corr,
            "shot_sigma": sigma, "z_score": zscore,
            "p1_wilson_ci95": H.wilson_ci(ones, shots),
        })

    def stats(vals):
        if not vals:
            return {"max_abs": None, "mean": None, "rms": None, "n": 0}
        return {"max_abs": max(abs(v) for v in vals),
                "mean": sum(vals) / len(vals),
                "rms": math.sqrt(sum(v * v for v in vals) / len(vals)),
                "n": len(vals)}

    raw_stats, corr_stats = stats(devs), stats(devs_corr)
    b_hat = raw_stats["max_abs"]
    verdict = {
        "b_hat_raw": b_hat,
        "b_hat_corrected": corr_stats["max_abs"],
        "bias_mean_deviation_raw": raw_stats["mean"],
        "rms_deviation_raw": raw_stats["rms"],
        "frac_within_3sigma_shot": (within3 / len(per_vector)) if per_vector else None,
        "plan_abort_threshold_b_gt_0.1": bool(b_hat is not None and b_hat > 0.1),
        "interpretation": (
            "b_hat is the empirical systematic-offset budget for THIS ansatz depth, "
            "qubit subset, shot count and calibration snapshot (plan H2: report "
            "mitigated and unmitigated values; b > 0.1 on [-1,1] makes risk claims "
            "uninformative). It feeds the resolution b+t+gap in H3/H5."
        ),
    }
    return {
        "counts_summary": {
            "vectors": len(per_vector), "shots_per_circuit": shots,
            "cal_shots_per_circuit": int(cfg["cal_shots"]),
            "total_shots": sum(int(j.get("total_shots", 0)) for j in record["jobs"]),
            "jobs": len(record["jobs"]),
        },
        "calibration": {"pre": pre, "post": post, "pooled": pooled},
        "per_vector": per_vector,
        "deviation_summary_raw": raw_stats,
        "deviation_summary_corrected": corr_stats,
        "verdict": verdict,
    }


def print_report(result):
    dev = result["device"]
    an = result["analysis"]
    v = an["verdict"]
    print("\nH2 expectation fidelity -- preset %r, mode %r" % (result["preset"], dev["mode"]))
    if not result["is_hardware_result"]:
        print("   ** NOT A HARDWARE RESULT: synthetic/fake code path **")
    else:
        print("   ** IQM device execution: is_hardware_result=true **")
    print("   device=%r qubits=%s cal=%s" % (dev.get("device_name"),
          dev.get("physical_qubit_names"), dev.get("calibration_set_id")))
    cal = an["calibration"]["pooled"]
    print("   readout pooled: r0=%.4f r1=%.4f r_sym=%.4f" % (
        cal["r0_P1given0"], cal["r1_P0given1"], cal["r_sym"]))
    print("   b_hat raw=%.4f corrected=%s bias(mean dev)=%.4f rms=%.4f within3sigma=%.3f" % (
        v["b_hat_raw"],
        "n/a" if v["b_hat_corrected"] is None else "%.4f" % v["b_hat_corrected"],
        v["bias_mean_deviation_raw"], v["rms_deviation_raw"],
        v["frac_within_3sigma_shot"]))
    print("   plan abort region (b_hat > 0.1): %s" % v["plan_abort_threshold_b_gt_0.1"])
    if not result["is_hardware_result"]:
        print("   Note: synthetic/fake outcome is not IQM evidence.")


def run(args):
    started = H.utc_now()
    wall0 = time.time()
    preset = PRESETS[args.preset]
    q = int(args.qubits)
    layers = int(args.layers)
    if q < 1 or layers < 1:
        raise SystemExit("qubits and layers must be positive")
    shots = int(args.shots if args.shots is not None else preset["shots"])
    cal_shots = int(args.cal_shots if args.cal_shots is not None else preset["cal_shots"])
    n_vectors = int(preset["vectors"])
    if shots < 1 or cal_shots < 1:
        raise SystemExit("shots and cal-shots must be positive")
    config = {
        "preset": args.preset, "mode": args.mode, "qubits": q, "layers": layers,
        "T": 2 * q * layers, "entangle": args.entangle,
        "shots": shots, "cal_shots": cal_shots, "vectors": n_vectors,
        "seed": int(args.seed),
        "synthetic_readout_error": float(args.r_syn) if args.mode == "synthetic" else None,
        "synthetic_expectation_offset": float(args.syn_offset) if args.mode == "synthetic" else None,
        "shot_design_rule": {
            "rule": "fixed shot count per parameter vector (plan H2 entry: N from QML.shotCount_design)",
            "total_shots_planned": n_vectors * shots + 4 * cal_shots,
            "jobs_planned": 3,
        },
    }
    gates = make_gates(q, layers)
    vectors = build_vectors(config)
    circ = make_vqc_circuit(q, gates, args.entangle)
    for vec in vectors:
        vec["exact_z"] = circ_expectation(circ, vec["theta"])
    specs, order_ids = build_job_specs(config, vectors)
    planned_ids = [s["job_id"] for s in specs]

    backend, phys_idx, phys_names, cal_id = H.resolve_backend(
        args.mode, q, fake_backend=args.fake_backend,
        physical_qubits_arg=args.physical_qubits, url=args.url,
        quantum_computer=args.quantum_computer,
        calibration_set_id=args.calibration_set_id)
    device = H.device_manifest(
        args.mode, backend, phys_idx, phys_names, cal_id,
        fake_backend=args.fake_backend, url=args.url,
        quantum_computer=args.quantum_computer,
        calibration_set_id=args.calibration_set_id,
        use_timeslot=args.use_timeslot)
    if args.mode == "device":
        bc = getattr(backend, "_calibration_set_id", None)
        if bc is not None:
            device["calibration_set_id"] = str(bc)

    logical = None
    transpiled = {}
    layout_details = []
    exemplar_qasm = None
    if args.mode == "synthetic":
        v0 = vectors[0]
        exemplar_qasm = manual_qasm(q, gates, args.entangle, v0["theta"], v0["vector_id"])
    else:
        logical = build_logical_circuits(q, gates, args.entangle, vectors)
        # transpile every unique circuit once, in a stable order
        uniq_names = ["cal0", "cal1"] + [v["vector_id"] for v in vectors]
        uniq = [logical[n] for n in uniq_names]
        trans_list, layout_details = H.transpile_circuits(
            uniq, backend, phys_idx, int(args.seed),
            optimization_level=int(getattr(args, "opt_level", 0)))
        transpiled = dict(zip(uniq_names, trans_list))
        exemplar_qasm, _fmt = H.qasm_export(transpiled[vectors[0]["vector_id"]])

    fp_payload = {
        "experiment": EXPERIMENT_NAME, "config": config,
        "device": {k: device.get(k) for k in
                   ("mode", "device_name", "fake_backend", "quantum_computer",
                    "server_url", "physical_qubit_names", "physical_qubit_indices",
                    "calibration_set_id")},
        "vectors": [{"vector_id": v["vector_id"], "theta": v["theta"]} for v in vectors],
        "order_ids": order_ids, "layout": layout_details,
    }
    fingerprint = H.fingerprint(fp_payload)
    partial_path = args.out + ".partial.json"
    partial = None
    resumed = False
    if args.resume and os.path.exists(partial_path):
        partial = H.load_json(partial_path)
        if partial.get("fingerprint") != fingerprint:
            raise SystemExit(
                "refusing to resume: %s has a different config/device fingerprint" % partial_path)
        resumed = True
        print("Resuming from %s (%d/%d jobs)" % (partial_path, len(partial.get("jobs", {})),
                                                 len(planned_ids)), flush=True)
    if partial is None:
        partial = {"schema_version": SCHEMA_VERSION, "experiment": EXPERIMENT_NAME,
                   "fingerprint": fingerprint, "created_utc": started,
                   "updated_utc": started, "planned_job_ids": planned_ids,
                   "jobs": {}}
        H.atomic_json_dump(partial, partial_path)
    elif partial.get("planned_job_ids") != planned_ids:
        raise SystemExit("refusing to resume: job plan differs from checkpoint")

    print("== H2 fidelity: mode=%s preset=%s q=%d T=%d vectors=%d shots=%d ==" % (
        args.mode, args.preset, q, config["T"], n_vectors, shots), flush=True)
    vec_by_id = {v["vector_id"]: v for v in vectors}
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
                    probs.append((1.0 - vec_by_id[c["vector_id"]]["exact_z"]) / 2.0)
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
                "vector_id": c["vector_id"], "shots": int(spec["shots_per_circuit"]),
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
    manifest = {
        "experiment": EXPERIMENT_NAME, "schema_version": SCHEMA_VERSION,
        "preset": args.preset, "mode": args.mode, "status": "complete",
        "is_hardware_result": bool(device["is_hardware_result"]),
        "started_utc": started, "completed_utc": H.utc_now(),
        "resumed_from_checkpoint": bool(resumed),
        "this_process_wall_seconds": time.time() - wall0,
        "total_job_wall_seconds": sum(float(j.get("wall_seconds", 0.0)) for j in jobs),
        "config": config, "device": device,
        "threat_model": {
            "route": "(i)", "route_name": "no data submitted (device characterization)",
            "private_records_submitted": False, "privacy_budget_spent": False,
            "note": "H2 submits fixed parameter-vector circuits only.",
        },
        "circuits": {
            "conventions": ("experiments/vqc.py: wire 0 is the observable wire; "
                            "encoding RY(feature[i]) precedes gates when a feature is given "
                            "(absent in H2); entanglers after every q rotations; "
                            "P(1) = (1 - <Z0>)/2; est <Z0> = 1 - 2*ones/N"),
            "gates": [{"index": k, "kind": kind, "wire": wire}
                      for k, (kind, wire) in enumerate(gates)],
            "entangle": args.entangle,
            "exemplar_vector_id": vectors[0]["vector_id"],
            "exemplar_qasm": exemplar_qasm,
            "layout_details": layout_details,
            "assertions": {
                "C1_trainable_gates": {"count": config["T"],
                                       "note": "fixed parameter vectors; no training on device"},
                "C3_light_cone": {"note": "observable Z_0; cone depends on entangle pattern"},
            },
        },
        "vectors": vectors,
        "data_job_order": order_ids,
        "jobs": jobs,
        "environment": H.environment_info(),
        "notes": [
            "H2 measures b for this ansatz depth/qubit subset/calibration snapshot only.",
            "Only a completed device-mode JSON with is_hardware_result=true is hardware evidence.",
            "H1 remains the entry condition in the plan; this script measures its own readout calibration.",
        ],
    }
    manifest["analysis"] = analyze(manifest)
    H.atomic_json_dump(manifest, args.out)
    if os.path.exists(partial_path):
        os.remove(partial_path)
    print("\nWrote %s" % args.out)
    print_report(manifest)
    return manifest


def build_parser():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    H.add_common_args(ap)
    ap.add_argument("--vectors", type=int, default=None,
                    help="parameter vectors to evaluate (overrides preset)")
    return ap


def main():
    args = build_parser().parse_args()
    # --vectors override applied inside run() via preset patch
    if args.vectors is not None:
        PRESETS[args.preset] = dict(PRESETS[args.preset])
        PRESETS[args.preset]["vectors"] = int(args.vectors)
    run(args)


if __name__ == "__main__":
    main()
