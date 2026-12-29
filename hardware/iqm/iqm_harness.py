"""Shared IQM execution harness for the H2/H3 hardware scripts.

Modes (same contract as ``exp_h4_shot_privacy.py``):

* ``synthetic`` -- standard-library Bernoulli sampling from exact probabilities
  supplied by the caller, with a configurable symmetric readout flip rate and
  an optional additive expectation offset. No Qiskit/IQM import.
* ``fake`` -- Qiskit Aer with an IQM fake backend's ``noise_model``
  (``IQMFakeGarnet``/``Apollo``/``Adonis``/``Aphrodite``/``Deneb``),
  ``memory=True``, seeded simulator.
* ``device`` -- IQM Resonance/on-premises via ``IQMProvider``. Authentication
  from the environment (``IQM_TOKEN`` / ``IQM_TOKENS_FILE``); the token is
  never accepted on the command line or written to any output.

Only ``device`` runs are hardware results. Circuit construction follows the
notebook pattern of the official IQM repository
(``transpile(qc, backend=backend)`` then ``backend.run(...)``); the logical
wire-0 observable is preserved and asserted through the transpiler layout.
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import random
import time

FAKE_BACKENDS = {
    "garnet": "IQMFakeGarnet",
    "apollo": "IQMFakeApollo",
    "adonis": "IQMFakeAdonis",
    "aphrodite": "IQMFakeAphrodite",
    "deneb": "IQMFakeDeneb",
}


def derive_seed(base_seed, label):
    digest = hashlib.sha256(("%d:%s" % (int(base_seed), label)).encode("utf-8")).digest()
    return int.from_bytes(digest[:8], "big") & ((1 << 63) - 1)


def wilson_ci(k, n, z=1.959963984540054):
    if n <= 0:
        return [0.0, 1.0]
    p = k / n
    den = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / den
    half = z * math.sqrt(p * (1.0 - p) / n + z * z / (4.0 * n * n)) / den
    return [max(0.0, center - half), min(1.0, center + half)]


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
    return [percentile(sorted(values), 0.025), percentile(sorted(values), 0.975)]


def utc_now():
    import datetime

    return datetime.datetime.now(datetime.timezone.utc).isoformat()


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


def _fake_factory(name):
    try:
        import iqm.qiskit_iqm as qiskit_iqm
    except Exception as exc:
        raise SystemExit(
            "fake mode requires the current IQM Qiskit adapter. Install with "
            "'pip install -r hardware/iqm/requirements.txt'. Import error: %s" % exc
        ) from exc
    factory = getattr(qiskit_iqm, FAKE_BACKENDS[name], None)
    if factory is None:
        raise SystemExit("IQM adapter does not export %s" % FAKE_BACKENDS[name])
    return factory


def resolve_backend(mode, n_qubits, fake_backend="garnet", physical_qubits_arg=None,
                    url=None, quantum_computer=None, calibration_set_id=None):
    """Return (backend_or_None, physical_indices, physical_names, calibration_id).

    Physical qubit selection: explicit ``physical_qubits_arg`` (comma-separated
    IQM names) if given, else the first ``n_qubits`` ``QB*`` names in backend
    order. Synthetic mode returns ``(None, list(range(n_qubits)), [...], "synthetic")``.
    """
    if mode == "synthetic":
        return (None, list(range(n_qubits)),
                ["synthetic_q%d" % i for i in range(n_qubits)], "synthetic")
    if mode == "fake":
        backend = _fake_factory(fake_backend)()
        available = list(getattr(backend, "physical_qubits", []))
    else:
        try:
            from iqm.qiskit_iqm import IQMProvider
        except Exception as exc:
            raise SystemExit(
                "device mode requires iqm-client with Qiskit extras. Install with "
                "'pip install -r hardware/iqm/requirements.txt'. Import error: %s" % exc
            ) from exc
        if url is None and os.environ.get("IQM_SERVER_URL") is None:
            raise SystemExit(
                "device mode needs --url or IQM_SERVER_URL "
                "(for IQM Resonance use https://resonance.iqm.tech/)"
            )
        provider = IQMProvider(url, quantum_computer=quantum_computer)
        try:
            backend = provider.get_backend(calibration_set_id=calibration_set_id)
        except Exception as exc:
            raise SystemExit(
                "could not open IQM backend (check IQM_TOKEN/IQM_TOKENS_FILE, server URL, "
                "quantum computer and calibration set id): %s" % exc
            ) from exc
        available = list(getattr(backend, "physical_qubits", []))
    qb_names = [n for n in available if str(n).startswith("QB")] or available
    if physical_qubits_arg:
        names = [s.strip() for s in physical_qubits_arg.split(",") if s.strip()]
        if len(names) != n_qubits:
            raise SystemExit(
                "--physical-qubits needs exactly %d names, got %r" % (n_qubits, names))
        missing = [n for n in names if n not in available]
        if missing:
            raise SystemExit(
                "physical qubits %r not on backend; available: %r" % (missing, available))
    else:
        if len(qb_names) < n_qubits:
            raise SystemExit(
                "backend offers only %d QB* qubits, need %d; available: %r"
                % (len(qb_names), n_qubits, available))
        names = qb_names[:n_qubits]
    indices = [int(backend.qubit_name_to_index(n)) for n in names]
    cal_id = getattr(backend, "_calibration_set_id", None)
    if cal_id is None:
        arch = getattr(backend, "architecture", None)
        cal_id = getattr(arch, "calibration_set_id", None)
    if mode == "device" and cal_id is None:
        raise SystemExit("could not determine the backend calibration set id")
    return backend, indices, names, (None if cal_id is None else str(cal_id))


def device_manifest(mode, backend, indices, names, cal_id, fake_backend=None,
                    url=None, quantum_computer=None, calibration_set_id=None,
                    use_timeslot=False):
    if mode == "synthetic":
        return {
            "mode": "synthetic",
            "is_hardware_result": False,
            "device_name": "synthetic_ideal_plus_readout",
            "backend_class": "stdlib_simulation",
            "physical_qubit_names": names,
            "physical_qubit_indices": indices,
            "calibration_set_id": "synthetic",
            "requested_calibration_set_id": None,
            "calibration_set_id_source": "synthetic",
            "available_qubit_names": names,
            "rng_seeded": True,
            "run_path": "Python random.Random Bernoulli sampler from exact probabilities",
        }
    info = {
        "mode": mode,
        "is_hardware_result": bool(mode == "device"),
        "device_name": getattr(backend, "name", None),
        "backend_class": backend.__class__.__name__,
        "physical_qubit_names": names,
        "physical_qubit_indices": [int(i) for i in indices],
        "calibration_set_id": cal_id,
        "requested_calibration_set_id": calibration_set_id,
        "calibration_set_id_source": "backend",
        "device_num_qubits": int(getattr(backend, "num_qubits", 0)),
        "rng_seeded": bool(mode == "fake"),
    }
    if mode == "fake":
        info.update({
            "fake_backend": fake_backend,
            "run_path": ("qiskit_aer.AerSimulator(noise_model=fake_backend.noise_model, "
                         "memory=True, seed_simulator=...)"),
        })
    else:
        info.update({
            "quantum_computer": quantum_computer or os.environ.get("IQM_QUANTUM_COMPUTER"),
            "server_url": url or os.environ.get("IQM_SERVER_URL"),
            "use_timeslot": bool(use_timeslot),
            "run_path": "IQMProvider(url, quantum_computer).get_backend(...); backend.run(..., memory=True)",
            "auth_mode": ("IQM_TOKEN" if os.environ.get("IQM_TOKEN")
                          else ("IQM_TOKENS_FILE" if os.environ.get("IQM_TOKENS_FILE")
                                else "environment-or-server-default")),
            "token_stored_in_output": False,
        })
    return info


def qasm_export(qc):
    try:
        from qiskit.qasm2 import dumps as qasm2_dumps

        return qasm2_dumps(qc), "qasm2"
    except Exception as exc2:
        try:
            from qiskit import qasm3

            return qasm3.dumps(qc), "qasm3"
        except Exception as exc3:
            return None, "unavailable: %s; %s" % (exc2, exc3)


def transpile_circuits(logical_circuits, backend, phys_indices, base_seed,
                       optimization_level=0):
    """Transpile with a fixed initial layout; assert logical 0 -> phys_indices[0].

    Returns (transpiled_circuits, layout_details). The submitted circuits keep
    their logical names; wire 0 remains the measured observable wire.
    """
    from qiskit import transpile

    transpiled = []
    details = []
    for idx, qc in enumerate(logical_circuits):
        seed = derive_seed(base_seed, "transpiler:%s:%d" % (qc.name, idx)) % (2 ** 32 - 1)
        tc = transpile(qc, backend=backend, initial_layout=list(phys_indices),
                       optimization_level=int(optimization_level),
                       seed_transpiler=int(seed))
        layout = getattr(tc, "layout", None)
        if layout is None:
            raise RuntimeError("transpiled circuit %s has no layout object" % qc.name)
        initial = [x for x in layout.initial_index_layout(filter_ancillas=True)
                   if x is not None]
        if initial[:len(phys_indices)] != list(phys_indices):
            raise RuntimeError(
                "layout assertion failed for %s: initial layout %r does not start "
                "with requested physical indices %r" % (qc.name, initial, phys_indices))
        if any(len(inst.qubits) > 2 for inst in tc.data):
            raise RuntimeError("transpiled circuit %s contains a >2-qubit operation" % qc.name)
        transpiled.append(tc)
        details.append({
            "circuit_name": qc.name,
            "transpiler_seed": int(seed),
            "optimization_level": int(optimization_level),
            "initial_layout_physical_indices": [int(x) for x in initial],
            "transpiled_num_qubits": int(tc.num_qubits),
            "transpiled_num_clbits": int(tc.num_clbits),
        })
    return transpiled, details


def _normalise_bits(raw_memory, expected_shots):
    items = list(raw_memory)
    if len(items) != int(expected_shots):
        raise RuntimeError(
            "result memory has %d shots, expected %d" % (len(items), int(expected_shots)))
    bits = []
    for item in items:
        s = str(item).strip()
        if s.startswith("0b"):
            s = s[2:]
        if len(s) == 1 and s in ("0", "1"):
            bits.append(s)
        elif len(s) > 1 and set(s) <= {"0", "1"}:
            bits.append(s[-1])  # clbit 0 is rightmost in Qiskit bitstrings
        elif s in ("0", "1"):
            bits.append(s)
        else:
            try:
                v = int(s)
            except ValueError as exc:
                raise RuntimeError("expected 0/1 memory entry, got %r" % (item,)) from exc
            if v not in (0, 1):
                raise RuntimeError("expected 0/1 memory entry, got %r" % (item,))
            bits.append(str(v))
    return "".join(bits)


def extract_memory(result, index, expected_shots):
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
            "could not extract memory for circuit %d: %s" % (index, "; ".join(errors)))
    return _normalise_bits(mem, expected_shots)


def result_calibration_set_id(result):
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


def run_synthetic_batch(probs, shots, base_seed, job_label, r_syn=0.02, offset_z=0.0):
    """Bernoulli-sample measured-wire outcomes from exact P(1) probabilities.

    The synthetic device model flips each outcome independently with
    probability ``r_syn`` and shifts the expectation by ``offset_z`` (applied
    in probability space as p -> clip(p - offset_z/2)) before sampling.
    """
    memories = []
    seeds = []
    for i, p1 in enumerate(probs):
        p_obs = (1.0 - 2.0 * r_syn) * float(p1) + r_syn - 0.5 * float(offset_z)
        p_obs = min(1.0, max(0.0, p_obs))
        cseed = derive_seed(base_seed, "synthetic:%s:%d" % (job_label, i))
        rng = random.Random(cseed)
        memories.append("".join("1" if rng.random() < p_obs else "0"
                                for _ in range(int(shots))))
        seeds.append(cseed)
    return memories, seeds


def run_fake_batch(circuits_t, shots, backend, base_seed, job_label, cal_id):
    try:
        from qiskit_aer import AerSimulator
    except Exception as exc:
        raise SystemExit(
            "fake mode requires qiskit-aer (installed by iqm-client[qiskit]): %s" % exc
        ) from exc
    sim_seed = derive_seed(base_seed, "aer:%s" % job_label) % (2 ** 31 - 1)
    simulator = AerSimulator(noise_model=backend.noise_model, seed_simulator=sim_seed)
    result = simulator.run(circuits_t, shots=int(shots), memory=True,
                           seed_simulator=sim_seed).result()
    if hasattr(result, "success") and not result.success:
        raise RuntimeError("Aer simulation failed for job %s" % job_label)
    memories = [extract_memory(result, i, shots) for i in range(len(circuits_t))]
    execution = {
        "mode": "fake",
        "sdk_job_id": None,
        "simulator_seed": sim_seed,
        "calibration_set_id": cal_id,
        "calibration_set_id_source": "fake_backend_architecture",
        "observed_calibration_set_id": None,
    }
    return memories, execution


def run_device_batch(circuits_t, shots, backend, job_label, cal_id,
                     use_timeslot=False, job_timeout=3600.0):
    submitted = utc_now()
    try:
        job = backend.run(circuits_t, shots=int(shots), memory=True,
                          use_timeslot=bool(use_timeslot))
    except Exception as exc:
        raise RuntimeError("IQM submission failed for job %s: %s" % (job_label, exc)) from exc
    sdk_job_id = None
    try:
        jid_attr = getattr(job, "job_id", None)
        sdk_job_id = str(jid_attr() if callable(jid_attr) else jid_attr)
    except Exception:
        sdk_job_id = None
    try:
        if float(job_timeout) > 0:
            result = job.result(timeout=float(job_timeout))
        else:
            result = job.result()
    except Exception as exc:
        raise RuntimeError(
            "IQM result retrieval failed for job %s (sdk_job_id=%r): %s"
            % (job_label, sdk_job_id, exc)) from exc
    if hasattr(result, "success") and not result.success:
        raise RuntimeError("IQM job %s reported success=False" % job_label)
    observed_cal = result_calibration_set_id(result)
    if observed_cal is None:
        raise RuntimeError(
            "could not read calibration_set_id from the IQM result for job %s; "
            "refusing to certify a single-calibration device run" % job_label)
    if cal_id is not None and observed_cal != cal_id:
        raise RuntimeError(
            "calibration set changed during run: backend %s, result %s; aborting"
            % (cal_id, observed_cal))
    memories = [extract_memory(result, i, shots) for i in range(len(circuits_t))]
    execution = {
        "mode": "device",
        "sdk_job_id": sdk_job_id,
        "use_timeslot": bool(use_timeslot),
        "calibration_set_id": observed_cal,
        "calibration_set_id_source": "result",
        "observed_calibration_set_id": observed_cal,
        "submitted_utc": submitted,
        "device_rng_seeded": False,
    }
    return memories, execution


def environment_info(extra_packages=()):
    import platform
    import subprocess
    import sys

    def pkg(name):
        try:
            from importlib.metadata import version

            return version(name)
        except Exception:
            return None

    here = os.path.dirname(os.path.abspath(__file__))
    repo_root = os.path.dirname(os.path.dirname(here))
    commit = None
    try:
        out = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo_root,
                                      stderr=subprocess.DEVNULL)
        commit = out.decode().strip()
    except Exception:
        pass
    packages = {"qiskit": pkg("qiskit"), "qiskit-aer": pkg("qiskit-aer"),
                "iqm-client": pkg("iqm-client")}
    for name in extra_packages:
        packages[name] = pkg(name)
    return {
        "timestamp_utc": utc_now(),
        "python": sys.version.split()[0],
        "platform": platform.platform(),
        "git_commit": commit,
        "command": " ".join(sys.argv),
        "packages": packages,
    }


def fingerprint(payload):
    blob = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(blob).hexdigest()


def add_common_args(ap):
    ap.add_argument("--mode", choices=["synthetic", "fake", "device"], default="synthetic",
                    help="execution mode (default synthetic; only device gives is_hardware_result=true)")
    ap.add_argument("--preset", default="quick", help="preset name (quick/full)")
    ap.add_argument("--out", required=True,
                    help="output JSON path; only this file and <out>.partial.json are written")
    ap.add_argument("--resume", action="store_true",
                    help="resume from <out>.partial.json if present (fingerprint-checked)")
    ap.add_argument("--seed", type=int, default=17, help="base seed for classical draws")
    ap.add_argument("--qubits", type=int, default=4, help="logical qubits q")
    ap.add_argument("--layers", type=int, default=2,
                    help="ansatz layers; T = 2*q*layers trainable gates")
    ap.add_argument("--opt-level", dest="opt_level", type=int, default=0,
                    choices=[0, 1, 2, 3],
                    help="Qiskit transpiler optimization level (default 0 = contract "
                         "baseline; recorded in the layout details)")
    ap.add_argument("--entangle", choices=["ring", "chain", "none"], default="ring",
                    help="entangler pattern after every q rotations (vqc.py convention)")
    ap.add_argument("--shots", type=int, default=None,
                    help="shots per data circuit (overrides preset)")
    ap.add_argument("--cal-shots", dest="cal_shots", type=int, default=None,
                    help="shots per calibration circuit (overrides preset)")
    ap.add_argument("--r-syn", dest="r_syn", type=float, default=0.02,
                    help="symmetric readout flip rate in synthetic mode")
    ap.add_argument("--syn-offset", dest="syn_offset", type=float, default=0.0,
                    help="additive expectation offset in synthetic mode (simulates systematic bias b)")
    ap.add_argument("--fake-backend", dest="fake_backend", choices=sorted(FAKE_BACKENDS),
                    default="garnet", help="IQM fake backend for --mode fake")
    ap.add_argument("--physical-qubits", dest="physical_qubits", default=None,
                    help="comma-separated IQM physical qubit names (default: first q QB*)")
    ap.add_argument("--url", default=None,
                    help="IQM server URL for device mode (fallback env IQM_SERVER_URL)")
    ap.add_argument("--quantum-computer", dest="quantum_computer", default=None,
                    help="IQM quantum computer id/alias (fallback env IQM_QUANTUM_COMPUTER)")
    ap.add_argument("--calibration-set-id", dest="calibration_set_id", default=None,
                    help="optional IQM calibration set UUID to pin")
    ap.add_argument("--use-timeslot", action="store_true",
                    help="submit device job to the timeslot queue")
    ap.add_argument("--job-timeout", dest="job_timeout", type=float, default=3600.0,
                    help="seconds to wait for each device job result (<=0 uses IQM client default)")
    return ap
