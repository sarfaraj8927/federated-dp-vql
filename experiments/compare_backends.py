"""Cross-validate the simulator backends against each other.

Run with

    python3 experiments/compare_backends.py

It builds a small hardware-efficient ansatz, draws random parameter vectors and data points,
and compares the expectation value `<Z_0>` produced by every *available* backend with the one
produced by the dependency-free reference simulator.  Backends whose framework is not installed
are reported as skipped rather than failing.

Why this script exists: the three stacks differ in qubit ordering (Qiskit is little-endian),
in rotation sign conventions, and in how the observable is specified.  A silent convention
mismatch produces a perfectly plausible learning curve that answers a different question.  No
backend should be used to produce a number in `EXPERIMENTS.md` until it has passed this check.

It also checks the parameter-shift gradient against a central finite difference, which catches
generator/factor-of-two mistakes.

The GPU backends of ``nvidia_backends.py`` (CUDA-Q, PennyLane-Lightning-GPU, Aer-GPU) are included
in the sweep and reported as unavailable when there is no GPU or no installation, so the same
command certifies a GPU machine.  Note the tolerance: a backend running in fp32 will not reach
``1e-9`` and should be re-run in fp64 before it is trusted for the light-cone ablation, which is a
test of *exact* cancellation.
"""

import math
import os
import random
import sys

if hasattr(sys.stdout, "reconfigure"):        # Windows consoles default to cp1252
    sys.stdout.reconfigure(encoding="utf-8")

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import backends  # noqa: E402
import vqc       # noqa: E402

TOL = 1e-9
GRAD_TOL = 1e-6

QUBITS = 4
GATES = [("ry", 0), ("rz", 1), ("ry", 2), ("rz", 3), ("ry", 1), ("rx", 2)]
TRIALS = 20


def random_case(rng):
    theta = [rng.uniform(-math.pi, math.pi) for _ in GATES]
    feature = [rng.uniform(-math.pi, math.pi) for _ in range(QUBITS)]
    return theta, feature


GPU_NAMES = ("cudaq", "lightning.gpu", "aer.gpu")


def _make(name):
    if name in GPU_NAMES:
        import nvidia_backends
        return nvidia_backends.make_gpu_backend(name, QUBITS, GATES)
    return backends.make_backend(name, QUBITS, GATES)


def check_against_reference(name, rng):
    ref = backends.ReferenceBackend(QUBITS, GATES)
    try:
        other = _make(name)
    except ImportError as exc:
        return None, "not installed (%s)" % exc.name
    except Exception as exc:                       # noqa: BLE001 - e.g. no GPU visible
        return None, "unavailable (%s)" % exc
    worst = 0.0
    for _ in range(TRIALS):
        theta, feature = random_case(rng)
        worst = max(worst, abs(ref.expval(theta, feature) - other.expval(theta, feature)))
    return worst, "max |Δ<Z₀>| = %.3e" % worst


def check_parameter_shift(rng, eps=1e-5):
    """Parameter-shift gradient vs. central finite differences, on the reference backend."""
    ref = backends.ReferenceBackend(QUBITS, GATES)
    worst = 0.0
    for _ in range(5):
        theta, feature = random_case(rng)
        exact = backends.parameter_shift_gradient(ref, theta, feature)
        for k in range(len(theta)):
            plus, minus = list(theta), list(theta)
            plus[k] += eps
            minus[k] -= eps
            fd = (ref.expval(plus, feature) - ref.expval(minus, feature)) / (2 * eps)
            worst = max(worst, abs(exact[k] - fd))
    return worst


def check_shot_estimator(rng, shots=200000):
    """The sampled estimator is unbiased: its mean must approach the analytic value."""
    ref = backends.ReferenceBackend(QUBITS, GATES)
    theta, feature = random_case(rng)
    exact = ref.expval(theta, feature)
    sampled = ref.expval_shots(theta, feature, shots, rng)
    # Hoeffding: |sampled − exact| ≤ sqrt(2 log(2/δ)/shots) with prob 1−δ, δ = 1e-6.
    tol = math.sqrt(2 * math.log(2e6) / shots)
    return abs(sampled - exact), tol


def main():
    rng = random.Random(20240605)
    print("Cross-validation of simulator backends")
    print("  circuit: %d qubits, %d trainable gates, CNOT ring" % (QUBITS, len(GATES)))
    print()

    ok = True
    checked = 0
    for name in ["pennylane", "qiskit"] + list(GPU_NAMES):
        worst, msg = check_against_reference(name, rng)
        if worst is None:
            print("  %-10s SKIPPED  %s" % (name, msg))
        elif worst <= TOL:
            checked += 1
            print("  %-10s OK       %s" % (name, msg))
        else:
            ok = False
            print("  %-10s FAIL     %s  (tolerance %.1e)" % (name, msg, TOL))

    g = check_parameter_shift(rng)
    print("  %-10s %s  max |shift − finite diff| = %.3e"
          % ("grad", "OK      " if g <= GRAD_TOL else "FAIL    ", g))
    ok = ok and g <= GRAD_TOL

    dev, tol = check_shot_estimator(rng)
    print("  %-10s %s  |sampled − analytic| = %.3e (tolerance %.3e)"
          % ("shots", "OK      " if dev <= tol else "FAIL    ", dev, tol))
    ok = ok and dev <= tol

    if vqc.HAVE_NUMPY:
        a1 = vqc.check_adjoint_vs_param_shift()
        a2 = vqc.check_adjoint_batch_vs_param_shift()
        worst = max(a1, a2)
        print("  %-10s %s  max |adjoint − param shift| = %.3e (single), %.3e (batched)"
              % ("adjoint", "OK      " if worst <= GRAD_TOL else "FAIL    ", a1, a2))
        ok = ok and worst <= GRAD_TOL
    else:
        print("  %-10s SKIPPED  numpy not installed" % "adjoint")

    print()
    if ok:
        print("result: internal checks pass; %d external backend(s) cross-validated" % checked)
    else:
        print("result: MISMATCH -- do not use")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
