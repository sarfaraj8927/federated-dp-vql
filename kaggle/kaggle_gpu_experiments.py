#!/usr/bin/env python3
"""GPU-bound experiments for Kaggle (CUDA): Experiment 2 and Experiment 6b.

This folder is deliberately separate from ``experiments/`` so that nothing here
can overwrite the canonical CPU results (``experiments/results_v2.json`` and
``experiments/REPORT.txt``).  Every run writes only the JSON file passed with
``--out`` (and an optional checkpoint file).

What runs on a GPU
------------------
* ``benchmark`` --- Experiment 2 of ``docs/EXPERIMENTS.md`` /
  ``experiments/exp_benchmark.py``: federated DP-SGD on a non-adversarial task,
  with the same circuit conventions, data generator, clipping order, host
  float64 Laplace noise, and seeds as the reference script.  The paper preset
  is 20 qubits, ``T = 40``, ``n = 8000``, 100 rounds, 10 seeds.  A smaller
  ``kaggle`` preset is provided because the full grid is a multi-session job on
  a single Kaggle GPU (see ``kaggle/README.md``).
* ``barren`` --- Experiment 6b (``experiments/exp_ablations.py::part_barren``):
  gradient variance of a random hardware-efficient ansatz at qubit counts that
  a CPU state vector cannot reach comfortably.  The ansatz and RNG draw order
  match the CPU script exactly; only the simulator is batched on the GPU.
* ``self-test`` --- certifies the batched simulator against the reference
  simulator in ``experiments/vqc.py`` (when the repository is present) and the
  batched adjoint gradient against parameter shift.

Implementation
--------------
The simulation uses a real/imaginary decomposition of the state vector, so it
does not depend on complex-number kernels on the GPU.  Per-record gradients
use reverse-mode (adjoint) differentiation with a memory-saving backward
sweep: the forward state is uncomputed gate by gate while the costate is
propagated, so no layer-by-layer state history is stored.  The batched adjoint
costs one forward and one backward pass instead of ``2T`` forward passes; the
privacy accounting is unchanged because it depends on the sensitivity of the
loss, not on how the derivative is computed (``docs/NVIDIA_STACK.md`` §3).

Conventions match ``experiments/vqc.py`` / ``RequestProject/QML/Circuit.lean``:
wire 0 is the most significant state-vector bit, features are angle-encoded
with ``RY(x[i mod len(x)])``, every ``q`` rotations are followed by a ring of
CNOTs ``i -> (i + 1) mod q``, rotations are ``exp(-i theta P / 2)``, and the
observable is ``Z`` on wire 0.

**Status of this code.**  The NumPy fallback was tested in this repository's
Termux environment; the PyTorch/CUDA path is written for Kaggle and has not
been executed on a GPU by the author of the patch.  Run ``self-test`` first on
the GPU and keep its output with the experiment JSON.

Usage: see ``kaggle/README.md`` and ``kaggle/kaggle_gpu_experiments.ipynb``.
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

import numpy as np

PI = math.pi
HERE = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.dirname(HERE)
EXPERIMENTS_DIR = os.path.join(REPO_ROOT, "experiments")


# ---------------------------------------------------------------------------
# small utilities copied/adapted from experiments/fitting.py
# ---------------------------------------------------------------------------


def _ls_fit(xs, ys):
    """Ordinary least squares slope, intercept, R^2 and slope standard error."""
    n = len(xs)
    if n < 2:
        raise ValueError("need at least two points for a fit")
    xb = sum(xs) / n
    yb = sum(ys) / n
    den = sum((x - xb) ** 2 for x in xs)
    if den == 0.0:
        raise ValueError("degenerate design: all abscissae equal")
    slope = sum((x - xb) * (y - yb) for x, y in zip(xs, ys)) / den
    intercept = yb - slope * xb
    resid = [y - (intercept + slope * x) for x, y in zip(xs, ys)]
    ss_res = sum(r * r for r in resid)
    ss_tot = sum((y - yb) ** 2 for y in ys)
    r2 = 1.0 - ss_res / ss_tot if ss_tot > 0 else float("nan")
    dof = max(n - 2, 1)
    stderr = math.sqrt(ss_res / dof / den)
    return {
        "slope": slope,
        "intercept": intercept,
        "r2": r2,
        "stderr": stderr,
        "max_abs_residual": max(abs(r) for r in resid),
        "n_points": n,
    }


def slope_tolerance(xs, eta):
    """Constant of ``QML.abs_lsSlope_sub_le`` (same as experiments/fitting.py)."""
    n = len(xs)
    xb = sum(xs) / n
    den = sum((x - xb) ** 2 for x in xs)
    if den == 0.0:
        return float("inf")
    return eta * sum(abs(x - xb) for x in xs) / den


def loglog_fit(xs, ys):
    """Fit ``y = C x^a``; mirrors experiments/fitting.py."""
    pairs = [(x, y) for x, y in zip(xs, ys) if x > 0 and y > 0]
    dropped = len(xs) - len(pairs)
    if len(pairs) < 2:
        return {
            "exponent": float("nan"), "constant": float("nan"), "r2": float("nan"),
            "stderr": float("nan"), "max_abs_residual": float("nan"),
            "n_points": len(pairs), "dropped": dropped,
            "proved_slope_tolerance": float("inf"),
        }
    lx = [math.log(x) for x, _ in pairs]
    ly = [math.log(y) for _, y in pairs]
    out = _ls_fit(lx, ly)
    out["exponent"] = out.pop("slope")
    out["constant"] = math.exp(out.pop("intercept"))
    out["dropped"] = dropped
    out["proved_slope_tolerance"] = slope_tolerance(lx, out["max_abs_residual"])
    return out


# ---------------------------------------------------------------------------
# batched state-vector simulator (PyTorch on GPU, NumPy fallback for testing)
# ---------------------------------------------------------------------------


def _utc_now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def git_commit():
    try:
        out = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=REPO_ROOT, stderr=subprocess.DEVNULL
        )
        return out.decode().strip()
    except Exception:
        return None


def _version(pkg):
    try:
        from importlib.metadata import version
        return version(pkg)
    except Exception:
        return None


def environment_info(sim=None):
    info = {
        "timestamp_utc": _utc_now(),
        "python": sys.version.split()[0],
        "platform": platform.platform(),
        "numpy": np.__version__,
        "git_commit": git_commit(),
        "command": " ".join(sys.argv),
    }
    try:
        import torch
        info["torch"] = torch.__version__
        info["torch_cuda_available"] = bool(torch.cuda.is_available())
        if torch.cuda.is_available():
            info["cuda_device_count"] = torch.cuda.device_count()
            info["cuda_device_name"] = torch.cuda.get_device_name(torch.cuda.current_device())
            try:
                free, total = torch.cuda.mem_get_info(torch.cuda.current_device())
                info["cuda_memory_total_gb"] = round(total / 1024 ** 3, 3)
                info["cuda_memory_free_gb"] = round(free / 1024 ** 3, 3)
            except Exception:
                pass
    except Exception:
        info["torch"] = None
    if sim is not None:
        info.update(sim.describe())
    return info


class BatchedStateVectorSimulator:
    """Batched real/imag state-vector simulator for the repository's VQC.

    Parameters
    ----------
    qubits : int
    gates : list of (kind, wire), kind in {"rx", "ry", "rz"}
    entangle : bool or "chain" (same meaning as ``vqc.Circuit.entangle``)
    device : ``"auto" | "cuda" | "mps" | "cpu" | "numpy"``
        ``"auto"`` uses CUDA if PyTorch sees a GPU, else CPU PyTorch if
        installed, else the NumPy fallback.  ``"numpy"`` forces the fallback.
    dtype : ``"auto" | "float32" | "float64"``
        ``auto`` selects float32 for CUDA/MPS and float64 for CPU/NumPy.
    chunk_memory_mb : int
        Soft cap (MiB) on one real-array ``chunk x 2**qubits`` allocation; it
        fixes the batch size so that q=20--24 fits on a 16 GB Kaggle GPU.
    """

    def __init__(self, qubits, gates, entangle=True, device="auto", dtype="auto",
                 chunk_memory_mb=256.0):
        self.qubits = int(qubits)
        self.gates = [(str(k), int(w)) for k, w in gates]
        self.entangle = entangle
        self.n_params = len(self.gates)
        self.n_states = 1 << self.qubits

        dev_arg = str(device).lower()
        dt_arg = str(dtype).lower()
        if dev_arg not in ("auto", "cuda", "mps", "cpu", "numpy"):
            raise ValueError("unknown device %r" % (device,))
        if dt_arg not in ("auto", "float32", "float64"):
            raise ValueError("unknown dtype %r" % (dtype,))

        self.use_torch = False
        self.device = "numpy"
        self.dtype = np.float64
        self.is_fp64 = True
        self.torch = None

        if dev_arg != "numpy":
            try:
                import torch
                self.torch = torch
            except Exception:
                if dev_arg in ("cuda", "mps", "cpu"):
                    raise RuntimeError(
                        "PyTorch is not installed; use --device numpy for the local fallback."
                    )
                torch = None
            if self.torch is not None:
                if dev_arg == "auto":
                    resolved = "cuda" if torch.cuda.is_available() else "cpu"
                else:
                    resolved = dev_arg
                if resolved == "cuda" and not torch.cuda.is_available():
                    raise RuntimeError("CUDA was requested but torch.cuda.is_available() is False")
                if resolved == "mps" and not (
                        getattr(torch.backends, "mps", None)
                        and torch.backends.mps.is_available()):
                    raise RuntimeError("MPS was requested but is not available")
                self.use_torch = True
                self.device = resolved
                if dt_arg == "auto":
                    self.is_fp64 = resolved == "cpu"
                else:
                    self.is_fp64 = dt_arg == "float64"
                self.dtype = torch.float64 if self.is_fp64 else torch.float32
        else:
            self.is_fp64 = True
            self.dtype = np.float64

        elem_size = 8 if self.is_fp64 else 4
        bytes_per_row = self.n_states * elem_size
        max_rows = max(1, int((float(chunk_memory_mb) * 1024 * 1024) // bytes_per_row))
        power = 1 << (max_rows.bit_length() - 1)
        self.chunk = max(1, min(power, 512))
        self.chunk_memory_mb = chunk_memory_mb

    # -- backend helpers ---------------------------------------------------

    def describe(self):
        return {
            "simulator": "torch" if self.use_torch else "numpy",
            "device": self.device,
            "dtype": "float64" if self.is_fp64 else "float32",
            "qubits": self.qubits,
            "n_params": self.n_params,
            "chunk_rows": self.chunk,
            "chunk_memory_mb": self.chunk_memory_mb,
        }

    def _zeros(self, shape):
        if self.use_torch:
            return self.torch.zeros(shape, dtype=self.dtype, device=self.device)
        return np.zeros(shape, dtype=np.float64)

    def _ones(self, shape):
        if self.use_torch:
            return self.torch.ones(shape, dtype=self.dtype, device=self.device)
        return np.ones(shape, dtype=np.float64)

    def _zeros_like(self, x):
        if self.use_torch:
            return self.torch.zeros_like(x)
        return np.zeros_like(x)

    def _copy(self, x):
        if self.use_torch:
            return x.clone()
        return x.copy()

    def _assign(self, dst, value):
        if self.use_torch:
            dst.copy_(value)
        else:
            dst[...] = value

    def _sum_axes(self, x):
        if self.use_torch:
            return x.sum(dim=(1, 3))
        return x.sum(axis=(1, 3))

    def _to_numpy(self, x):
        if self.use_torch:
            return x.detach().cpu().numpy().astype(np.float64)
        return np.asarray(x, dtype=np.float64)

    def _as_backend_array(self, arr, dtype=None):
        dt = self.dtype if dtype is None else dtype
        if self.use_torch:
            return self.torch.as_tensor(arr, dtype=dt, device=self.device)
        return np.asarray(arr, dtype=np.float64)

    def entangler_pairs(self):
        q = self.qubits
        if self.entangle == "chain":
            return [(i, i + 1) for i in range(q - 1)]
        if self.entangle:
            return [(i, (i + 1) % q) for i in range(q)]
        return []

    def _resolve_features(self, features, R=None):
        """Return an (R, q) float array applying the feature[i mod len] rule."""
        arr = np.asarray(features, dtype=np.float64)
        if arr.ndim == 1:
            arr = arr.reshape(1, -1)
        if R is not None and arr.shape[0] != R:
            raise ValueError("feature batch has wrong number of rows")
        d = arr.shape[1]
        if d == self.qubits:
            return arr
        cols = [i % d for i in range(self.qubits)]
        return arr[:, cols]

    # -- state operations --------------------------------------------------

    def _rot(self, re, im, target, kind, angle):
        """Apply a 1q rotation in place to batched real/imag state arrays.

        ``angle`` is either a Python float (shared across the batch) or a
        backend vector of shape (R,) (one angle per row).
        """
        R = re.shape[0]
        head = 1 << target
        tail = 1 << (self.qubits - 1 - target)
        if self.use_torch:
            rv = re.view(R, head, 2, tail)
            iv = im.view(R, head, 2, tail)
        else:
            rv = re.reshape(R, head, 2, tail)
            iv = im.reshape(R, head, 2, tail)

        if isinstance(angle, (int, float)):
            c = math.cos(angle / 2.0)
            s = math.sin(angle / 2.0)
        else:
            if self.use_torch:
                c = self.torch.cos(angle * 0.5).view(R, 1, 1)
                s = self.torch.sin(angle * 0.5).view(R, 1, 1)
            else:
                ang = np.asarray(angle, dtype=np.float64)
                c = np.cos(ang * 0.5).reshape(R, 1, 1)
                s = np.sin(ang * 0.5).reshape(R, 1, 1)

        r0 = rv[:, :, 0, :]
        r1 = rv[:, :, 1, :]
        i0 = iv[:, :, 0, :]
        i1 = iv[:, :, 1, :]

        if kind == "ry":
            # [[c, -s], [s, c]] -- real, so re and im decouple.
            nr0 = c * r0 - s * r1
            nr1 = s * r0 + c * r1
            self._assign(r0, nr0)
            self._assign(r1, nr1)
            ni0 = c * i0 - s * i1
            ni1 = s * i0 + c * i1
            self._assign(i0, ni0)
            self._assign(i1, ni1)
        elif kind == "rx":
            # [[c, -i s], [-i s, c]]
            nr0 = c * r0 + s * i1
            nr1 = c * r1 + s * i0
            ni0 = c * i0 - s * r1
            ni1 = c * i1 - s * r0
            self._assign(r0, nr0)
            self._assign(r1, nr1)
            self._assign(i0, ni0)
            self._assign(i1, ni1)
        elif kind == "rz":
            # diag(e^{-i theta/2}, e^{i theta/2})
            nr0 = c * r0 + s * i0
            nr1 = c * r1 - s * i1
            ni0 = c * i0 - s * r0
            ni1 = c * i1 + s * r1
            self._assign(r0, nr0)
            self._assign(r1, nr1)
            self._assign(i0, ni0)
            self._assign(i1, ni1)
        else:
            raise ValueError("unknown rotation %r" % (kind,))
        return re, im

    def _cnot(self, re, im, control, target):
        R = re.shape[0]
        q = self.qubits
        if self.use_torch:
            rv = re.view(R, 1 << min(control, target), 2,
                         1 << (abs(control - target) - 1), 2,
                         1 << (q - 1 - max(control, target)))
            iv = im.view(rv.shape)
        else:
            rv = re.reshape(R, 1 << min(control, target), 2,
                            1 << (abs(control - target) - 1), 2,
                            1 << (q - 1 - max(control, target)))
            iv = im.reshape(rv.shape)
        if control < target:
            # index 2 is control, index 4 is target; swap where control == 1
            a_r, b_r = rv[:, :, 1, :, 0, :], rv[:, :, 1, :, 1, :]
            a_i, b_i = iv[:, :, 1, :, 0, :], iv[:, :, 1, :, 1, :]
        else:
            # index 2 is target, index 4 is control; swap where control == 1
            a_r, b_r = rv[:, :, 0, :, 1, :], rv[:, :, 1, :, 1, :]
            a_i, b_i = iv[:, :, 0, :, 1, :], iv[:, :, 1, :, 1, :]
        tmp_r = self._copy(a_r)
        tmp_i = self._copy(a_i)
        self._assign(a_r, b_r)
        self._assign(b_r, tmp_r)
        self._assign(a_i, b_i)
        self._assign(b_i, tmp_i)
        return re, im

    def _encode(self, features):
        """Product-state encoding: RY(x_i) on wire i, wire 0 = MSB."""
        arr = self._resolve_features(features)
        R = arr.shape[0]
        if self.use_torch:
            x = self._as_backend_array(arr)
            re = self._ones((R, 1))
            for i in range(self.qubits):
                c = self.torch.cos(x[:, i:i + 1] * 0.5)
                s = self.torch.sin(x[:, i:i + 1] * 0.5)
                re = self.torch.stack([re * c, re * s], dim=-1).reshape(R, -1)
            im = self._zeros(re.shape)
        else:
            x = arr
            re = np.ones((R, 1), dtype=np.float64)
            for i in range(self.qubits):
                c = np.cos(x[:, i:i + 1] * 0.5)
                s = np.sin(x[:, i:i + 1] * 0.5)
                re = np.stack([re * c, re * s], axis=-1).reshape(R, -1)
            im = np.zeros_like(re)
        return re, im

    def _forward_trainable(self, re, im, angles):
        pairs = self.entangler_pairs()
        for k, (kind, target) in enumerate(self.gates):
            self._rot(re, im, target, kind, angles[k])
            if self.entangle and (k + 1) % self.qubits == 0:
                for c, t in pairs:
                    self._cnot(re, im, c, t)
        return re, im

    def _expval_from_state(self, re, im):
        half = self.n_states // 2
        if self.use_torch:
            p0 = (re[:, :half].square() + im[:, :half].square()).sum(dim=1)
            p1 = (re[:, half:].square() + im[:, half:].square()).sum(dim=1)
            return self._to_numpy(p0 - p1)
        p0 = np.sum(re[:, :half] ** 2 + im[:, :half] ** 2, axis=1)
        p1 = np.sum(re[:, half:] ** 2 + im[:, half:] ** 2, axis=1)
        return p0 - p1

    # -- public API --------------------------------------------------------

    def expval_features(self, theta, features):
        """``<Z_0>`` for one shared parameter vector and a batch of features."""
        if len(theta) != self.n_params:
            raise ValueError("theta has %d entries, expected %d" % (len(theta), self.n_params))
        theta = [float(v) for v in theta]
        arr = self._resolve_features(features)
        R = arr.shape[0]
        out = np.empty(R, dtype=np.float64)
        for start in range(0, R, self.chunk):
            stop = min(start + self.chunk, R)
            re, im = self._encode(arr[start:stop])
            self._forward_trainable(re, im, theta)
            out[start:stop] = self._expval_from_state(re, im)
        return out

    def expval_theta_batch(self, thetas):
        """``<Z_0>`` for a batch of parameter vectors and zero features.

        Used by the barren-plateau sweep, where each sample has its own random
        parameters and the input features are all zero.
        """
        arr = np.asarray(thetas, dtype=np.float64)
        if arr.ndim == 1:
            arr = arr.reshape(1, -1)
        R, T = arr.shape
        if T != self.n_params:
            raise ValueError("theta batch has width %d, expected %d" % (T, self.n_params))
        out = np.empty(R, dtype=np.float64)
        for start in range(0, R, self.chunk):
            stop = min(start + self.chunk, R)
            rc = stop - start
            re = self._zeros((rc, self.n_states))
            im = self._zeros((rc, self.n_states))
            if self.use_torch:
                re[:, 0] = 1.0
                th = self._as_backend_array(arr[start:stop])
                angles = [th[:, k] for k in range(T)]
            else:
                re[:, 0] = 1.0
                angles = [arr[start:stop, k] for k in range(T)]
            self._forward_trainable(re, im, angles)
            out[start:stop] = self._expval_from_state(re, im)
        return out

    def _generator_expect(self, chi_re, chi_im, phi_re, phi_im, wire, kind):
        """Im(<chi|P_wire|phi>) per row, P in {X, Y, Z} (the rotation generator)."""
        R = chi_re.shape[0]
        head = 1 << wire
        tail = 1 << (self.qubits - 1 - wire)
        if self.use_torch:
            c0r = chi_re.view(R, head, 2, tail)[:, :, 0, :]
            c1r = chi_re.view(R, head, 2, tail)[:, :, 1, :]
            c0i = chi_im.view(R, head, 2, tail)[:, :, 0, :]
            c1i = chi_im.view(R, head, 2, tail)[:, :, 1, :]
            p0r = phi_re.view(R, head, 2, tail)[:, :, 0, :]
            p1r = phi_re.view(R, head, 2, tail)[:, :, 1, :]
            p0i = phi_im.view(R, head, 2, tail)[:, :, 0, :]
            p1i = phi_im.view(R, head, 2, tail)[:, :, 1, :]
        else:
            c0r = chi_re.reshape(R, head, 2, tail)[:, :, 0, :]
            c1r = chi_re.reshape(R, head, 2, tail)[:, :, 1, :]
            c0i = chi_im.reshape(R, head, 2, tail)[:, :, 0, :]
            c1i = chi_im.reshape(R, head, 2, tail)[:, :, 1, :]
            p0r = phi_re.reshape(R, head, 2, tail)[:, :, 0, :]
            p1r = phi_re.reshape(R, head, 2, tail)[:, :, 1, :]
            p0i = phi_im.reshape(R, head, 2, tail)[:, :, 0, :]
            p1i = phi_im.reshape(R, head, 2, tail)[:, :, 1, :]
        if kind == "rz":
            val = (c0r * p0i - c0i * p0r) - (c1r * p1i - c1i * p1r)
        elif kind == "rx":
            val = (c0r * p1i - c0i * p1r) + (c1r * p0i - c1i * p0r)
        elif kind == "ry":
            val = -(c0r * p1r + c0i * p1i) + (c1r * p0r + c1i * p0i)
        else:
            raise ValueError("unknown rotation %r" % (kind,))
        # views above have shape (R, head, tail); sum over the two spatial axes
        if self.use_torch:
            return val.sum(dim=(1, 2))
        return val.sum(axis=(1, 2))

    def adjoint_gradients(self, theta, features):
        """Per-record gradients of ``<Z_0>`` w.r.t. every parameter.

        Returns a NumPy array of shape ``(R, T)``.  One forward and one backward
        sweep per chunk produce all ``T`` coordinates; the backward sweep
        uncomputes the forward state instead of storing intermediate states.
        """
        if len(theta) != self.n_params:
            raise ValueError("theta has %d entries, expected %d" % (len(theta), self.n_params))
        theta = [float(v) for v in theta]
        arr = self._resolve_features(features)
        R, T = arr.shape[0], self.n_params
        out = np.empty((R, T), dtype=np.float64)
        pairs = self.entangler_pairs()
        for start in range(0, R, self.chunk):
            stop = min(start + self.chunk, R)
            rc = stop - start
            re, im = self._encode(arr[start:stop])
            self._forward_trainable(re, im, theta)

            # phi is the forward state; chi starts as Z_0 |final>.
            phi_re, phi_im = re, im
            chi_re = self._copy(re)
            chi_im = self._copy(im)
            half = self.n_states // 2
            if self.use_torch:
                chi_re[:, half:] *= -1.0
                chi_im[:, half:] *= -1.0
            else:
                chi_re[:, half:] *= -1.0
                chi_im[:, half:] *= -1.0
            grads = self._zeros((rc, T))
            for k in range(T - 1, -1, -1):
                if self.entangle and (k + 1) % self.qubits == 0:
                    for c, t in reversed(pairs):
                        self._cnot(chi_re, chi_im, c, t)
                        self._cnot(phi_re, phi_im, c, t)
                kind, wire = self.gates[k]
                g = self._generator_expect(chi_re, chi_im, phi_re, phi_im, wire, kind)
                if self.use_torch:
                    grads[:, k] = g
                else:
                    grads[:, k] = g
                self._rot(chi_re, chi_im, wire, kind, -theta[k])
                self._rot(phi_re, phi_im, wire, kind, -theta[k])
            out[start:stop] = self._to_numpy(grads)
        return out


# ---------------------------------------------------------------------------
# Experiment 2: federated DP-SGD benchmark
# ---------------------------------------------------------------------------


BENCHMARK_PRESETS = {
    # Mirrors experiments/exp_benchmark.py's smoke preset (code-path check only).
    "smoke": dict(qubits=4, T=8, n=240, n_test=240, parties=4, rounds=6, seeds=3,
                  epsilons=[0.1, 0.3, 1.0, 3.0, 10.0, None], task="boundary"),
    # A 20-qubit Kaggle pilot: reaches the paper's qubit count and ansatz size
    # with a shorter training grid that fits a single GPU session.
    "kaggle": dict(qubits=20, T=40, n=2000, n_test=1000, parties=20, rounds=20, seeds=2,
                   epsilons=[0.5, 1.0, 3.0, None], task="boundary"),
    # The paper-scale preset of experiments/exp_benchmark.py.  On one Kaggle
    # T4/P100 this is a multi-session job for the full eps x seeds grid; use
    # --eps-grid/--seeds and the checkpoint file to split it across sessions.
    "paper": dict(qubits=20, T=40, n=8000, n_test=4000, parties=20, rounds=100, seeds=10,
                  epsilons=[0.1, 0.3, 1.0, 3.0, 10.0, None], task="boundary"),
}

BARREN_PRESETS = {
    "smoke": dict(qubit_range=[2, 4, 6], samples=8, eps=1.0),
    "kaggle": dict(qubit_range=[8, 10, 12, 14, 16, 18, 20], samples=150, eps=1.0),
    "kaggle_high": dict(qubit_range=[14, 16, 18, 20, 22, 24], samples=100, eps=1.0),
}


def _eps_key(eps):
    return "inf" if eps is None else ("%.12g" % eps)


def parse_eps_grid(text):
    vals = []
    for token in text.split(","):
        token = token.strip().lower()
        if token == "":
            continue
        if token in ("inf", "infinity", "nonprivate", "none"):
            vals.append(None)
        else:
            vals.append(float(token))
    if not vals:
        raise ValueError("empty epsilon grid")
    return vals


def _resolve_benchmark_config(args):
    cfg = dict(BENCHMARK_PRESETS[args.preset])
    cfg["epsilons"] = list(cfg["epsilons"])
    if args.qubits is not None:
        cfg["qubits"] = args.qubits
    if args.gates is not None:
        cfg["T"] = args.gates
    if args.n is not None:
        cfg["n"] = args.n
    if args.n_test is not None:
        cfg["n_test"] = args.n_test
    if args.parties is not None:
        cfg["parties"] = args.parties
    if args.rounds is not None:
        cfg["rounds"] = args.rounds
    if args.seeds is not None:
        cfg["seeds"] = args.seeds
    if args.task is not None:
        cfg["task"] = args.task
    if args.eps_grid is not None:
        cfg["epsilons"] = parse_eps_grid(args.eps_grid)
    cfg["rounds"] = int(cfg["rounds"])
    cfg["seeds"] = int(cfg["seeds"])
    cfg["n"] = int(cfg["n"])
    cfg["n_test"] = int(cfg["n_test"])
    cfg["parties"] = int(cfg["parties"])
    cfg["qubits"] = int(cfg["qubits"])
    cfg["T"] = int(cfg["T"])
    # keep the exact algorithm constants of experiments/exp_benchmark.py
    cfg["lr"] = 8.0 if args.lr is None else float(args.lr)
    cfg["clip"] = 1.0
    cfg["B"] = PI
    cfg["seed_base"] = 101 if args.seed_base is None else int(args.seed_base)
    cfg["task"] = str(cfg["task"])
    cfg["epsilons"] = [
        None if e is None else float(e) for e in cfg["epsilons"]
    ]
    return cfg


def _config_signature(cfg, exclude=(), extra=None):
    """Hash the part of a configuration that must stay fixed inside a checkpoint.

    The benchmark grid (``epsilons``, ``seeds``) and the barren sweep qubit range
    are deliberately editable between sessions so that a long run can be split
    across Kaggle sessions: completed cells are skipped and new cells appended.
    Everything that changes the data, circuit, learning algorithm, or numeric
    precision stays in the signature.
    """
    base = {k: v for k, v in cfg.items() if k not in exclude}
    if extra is not None:
        base = {"config": base, "resolved": extra}
    payload = json.dumps(base, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(payload.encode()).hexdigest()


def load_features(n, d, rng):
    """Synthetic 'downscaled image' features in [-pi, pi]^d (same as exp_benchmark)."""
    data = []
    centre = [0.4 * math.sin(1.7 * j) for j in range(d)]
    for _ in range(n):
        x = [rng.gauss(0.0, 1.0) for _ in range(d)]
        s = sum(xi * ci for xi, ci in zip(x, centre)) + 0.35 * sum(
            math.sin(xi) * math.cos(x[(j + 1) % d]) for j, xi in enumerate(x))
        y = 1 if s > 0 else -1
        if rng.random() < 0.05:
            y = -y
        data.append(([max(-PI, min(PI, 0.9 * xi)) for xi in x], y))
    return data


def make_dataset(sim, task, teacher, n_train, n_test, q, seed_base):
    """Draw train/test data with the same RNG order as experiments/exp_benchmark.py."""
    rng = random.Random(seed_base)
    if task == "teacher":
        train = []
        test = []
        for count, target in ((n_train, train), (n_test, test)):
            for _ in range(count):
                x = [rng.gauss(0.0, 1.0) for _ in range(q)]
                x = [max(-PI, min(PI, 0.9 * xi)) for xi in x]
                target.append(x)
        xs = np.asarray(train + test, dtype=np.float64)
        labels = np.where(sim.expval_features(teacher, xs) >= 0.0, 1, -1)
        y_train = labels[:n_train].astype(np.float64)
        y_test = labels[n_train:].astype(np.float64)
        return xs[:n_train], y_train, xs[n_train:], y_test
    else:
        train = load_features(n_train, q, rng)
        test = load_features(n_test, q, rng)
        xs_train = np.asarray([x for x, _ in train], dtype=np.float64)
        y_train = np.asarray([y for _, y in train], dtype=np.float64)
        xs_test = np.asarray([x for x, _ in test], dtype=np.float64)
        y_test = np.asarray([y for _, y in test], dtype=np.float64)
        return xs_train, y_train, xs_test, y_test


def laplace(rng, scale):
    # Host float64 Laplace draw, exactly as experiments/exp_benchmark.py.
    u = rng.random() - 0.5
    return -scale * math.copysign(1.0, u) * math.log(1.0 - 2.0 * abs(u))


def clip_and_average(grads, labels, clip=1.0):
    """Per-record L1 clip then pooled average (NumPy float64 on the host)."""
    loss_grads = -labels[:, None] * grads / 2.0
    norms = np.abs(loss_grads).sum(axis=1)
    factors = np.ones_like(norms)
    mask = norms > clip
    factors[mask] = clip / norms[mask]
    clipped = loss_grads * factors[:, None]
    return clipped.sum(axis=0) / loss_grads.shape[0]


def federated_dpsgd_gpu(sim, xs_train, y_train, eps_total, rounds, lr, rng,
                        clip=1.0, B=PI):
    """Mirror of ``exp_benchmark.federated_dpsgd`` with batched GPU gradients."""
    T = sim.n_params
    n = xs_train.shape[0]
    theta = [rng.uniform(-0.3, 0.3) for _ in range(T)]
    eps_round = None if eps_total is None else eps_total / rounds
    for _ in range(rounds):
        grads = sim.adjoint_gradients(theta, xs_train)
        grad = clip_and_average(grads, y_train, clip=clip).tolist()
        if eps_round is not None:
            scale = 2.0 * clip / (n * eps_round)
            grad = [g + laplace(rng, scale) for g in grad]
        theta = [max(-B, min(B, theta[k] - lr * grad[k])) for k in range(T)]
    return theta


def evaluate_model(sim, theta, xs, ys):
    mu = sim.expval_features(theta, xs)
    risk = float(np.mean((1.0 - ys * mu) / 2.0))
    pred = np.where(mu >= 0.0, 1.0, -1.0)
    error = float(np.mean(pred != ys))
    return error, risk


def _atomic_json_dump(obj, path):
    if path is None:
        return
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "w") as f:
        json.dump(obj, f, indent=2)
        f.write("\n")
    os.replace(tmp, path)


def _load_checkpoint(path):
    if path and os.path.exists(path):
        with open(path) as f:
            return json.load(f)
    return None


def _benchmark_backend_descriptor(sim):
    d = sim.describe()
    return {"simulator": d["simulator"], "device": d["device"], "dtype": d["dtype"]}


def run_benchmark(args):
    cfg = _resolve_benchmark_config(args)
    q, T = cfg["qubits"], cfg["T"]
    gates = [("ry" if k % 2 == 0 else "rz", k % q) for k in range(T)]
    sim = BatchedStateVectorSimulator(
        q, gates, entangle=True, device=args.device, dtype=args.dtype,
        chunk_memory_mb=args.chunk_memory_mb,
    )
    resolved_backend = _benchmark_backend_descriptor(sim)
    sig = _config_signature(cfg, exclude=("epsilons", "seeds"),
                            extra=resolved_backend)

    rng = random.Random(cfg["seed_base"])
    if cfg["task"] == "teacher":
        trng = random.Random(cfg["seed_base"] * 7919 + 13)
        teacher = [trng.uniform(-PI, PI) for _ in gates]
        task = "teacher"
    else:
        teacher = None
        task = "boundary"
    xs_train, y_train, xs_test, y_test = make_dataset(
        sim, task, teacher, cfg["n"], cfg["n_test"], q, cfg["seed_base"]
    )

    ckpt_path = args.checkpoint
    if ckpt_path is None and args.out:
        ckpt_path = args.out + ".checkpoint.json"
    ckpt = None
    if ckpt_path and not args.fresh:
        ckpt = _load_checkpoint(ckpt_path)
        if ckpt is not None and ckpt.get("config_signature") != sig:
            raise SystemExit(
                "Checkpoint %s belongs to a different resolved config or backend. "
                "Use --fresh or a different checkpoint/output path." % ckpt_path
            )
    if ckpt is None:
        ckpt = {
            "config_signature": sig,
            "resolved_backend": resolved_backend,
            "records": {},
            "started_utc": _utc_now(),
            "status": "running",
        }
    else:
        ckpt["status"] = "running"
    ckpt["updated_utc"] = _utc_now()
    if ckpt_path:
        _atomic_json_dump(ckpt, ckpt_path)

    print("== Kaggle GPU Experiment 2: federated DP-SGD ==", flush=True)
    print("   simulator:", sim.describe(), flush=True)
    print("   config:", cfg, flush=True)
    print("   training records: %d, test: %d, parties: %d"
          % (xs_train.shape[0], xs_test.shape[0], cfg["parties"]), flush=True)
    total_requested = len(cfg["epsilons"]) * cfg["seeds"]
    done = 0
    wall_start = time.time()
    for eps in cfg["epsilons"]:
        for s in range(cfg["seeds"]):
            key = "%s|%d" % (_eps_key(eps), s)
            if key in ckpt["records"]:
                done += 1
                print("   [skip] eps=%s seed=%d (checkpoint)" % (_eps_key(eps), s), flush=True)
                continue
            t0 = time.time()
            run_rng = random.Random(1000 * s + cfg["seed_base"])
            theta = federated_dpsgd_gpu(
                sim, xs_train, y_train, eps, cfg["rounds"], cfg["lr"], run_rng,
                clip=cfg["clip"], B=cfg["B"],
            )
            err, risk = evaluate_model(sim, theta, xs_test, y_test)
            rec = {
                "epsilon": eps,
                "seed": s,
                "test_error": err,
                "test_risk": risk,
                "wall_seconds": time.time() - t0,
                "backend": resolved_backend,
                "theta": theta,
            }
            ckpt["records"][key] = rec
            ckpt["updated_utc"] = _utc_now()
            if ckpt_path:
                _atomic_json_dump(ckpt, ckpt_path)
            done += 1
            print("   [%d/%d] eps=%s seed=%d error=%.4f risk=%.4f (%.1fs)"
                  % (done, total_requested, _eps_key(eps), s, err, risk,
                     rec["wall_seconds"]), flush=True)

    requested_keys = {
        "%s|%d" % (_eps_key(eps), s)
        for eps in cfg["epsilons"] for s in range(cfg["seeds"])
    }
    requested_complete = all(k in ckpt["records"] for k in requested_keys)
    ckpt["status"] = "complete" if requested_complete else "partial"
    ckpt["completed_utc"] = _utc_now()
    if ckpt_path:
        _atomic_json_dump(ckpt, ckpt_path)

    # Aggregate every cell present in the checkpoint (which may include cells
    # requested in an earlier session with a different --eps-grid/--seeds).
    groups = {}
    for rec in ckpt["records"].values():
        groups.setdefault(rec["epsilon"], []).append(rec)
    ordered_eps = sorted([e for e in groups if e is not None])
    if None in groups:
        ordered_eps.append(None)
    rows = []
    per_seed = []
    for eps in ordered_eps:
        recs = sorted(groups[eps], key=lambda r: r["seed"])
        row = {
            "epsilon": eps,
            "test_error": sum(r["test_error"] for r in recs) / len(recs),
            "test_risk": sum(r["test_risk"] for r in recs) / len(recs),
            "seeds": len(recs),
        }
        rows.append(row)
        for r in recs:
            per_seed.append({
                "epsilon": eps, "seed": r["seed"],
                "test_error": r["test_error"], "test_risk": r["test_risk"],
                "wall_seconds": r.get("wall_seconds"),
                "backend": r.get("backend"),
            })
    base = [r for r in rows if r["epsilon"] is None]
    base_risk = base[0]["test_risk"] if base else None
    for r in rows:
        r["degradation"] = (None if base_risk is None else r["test_risk"] - base_risk)
        r["privacy_term_T_over_eps_n"] = (
            None if r["epsilon"] is None else T / (r["epsilon"] * cfg["n"])
        )
    out = {
        "experiment": "E2_federated_dpsgd_benchmark",
        "preset": args.preset,
        "backend": sim.describe()["simulator"] + "-" + sim.describe()["device"]
                   + "-" + sim.describe()["dtype"],
        "task": cfg["task"],
        "config": cfg,
        "requested": {
            "epsilons": cfg["epsilons"],
            "seeds": cfg["seeds"],
            "cells": total_requested,
            "complete": requested_complete,
        },
        "rows": rows,
        "per_seed": sorted(per_seed,
                           key=lambda x: (x["epsilon"] is None,
                                          x["epsilon"] or 0.0, x["seed"])),
        "completed": requested_complete,
        "total_completed_records": len(ckpt["records"]),
        "environment": environment_info(sim),
        "total_wall_seconds": time.time() - wall_start,
        "notes": [
            "Runs only when the CPU/NumPy path is used for smoke tests; a CUDA run is "
            "identified by environment.simulator == 'torch' and environment.device == 'cuda'.",
            "DP noise is drawn in float64 on the host with Python random.Random; "
            "per-record clipping precedes averaging, exactly as in experiments/exp_benchmark.py.",
            "Per-record gradients use reverse-mode adjoint differentiation (value-identical "
            "to parameter-shift on an exact simulator); report this in any methods note, "
            "see docs/NVIDIA_STACK.md section 3.",
            "The 'kaggle' preset is a shorter 20-qubit pilot, not the paper-scale grid; "
            "'paper' with its full eps x seeds grid is a multi-session job on one Kaggle GPU.",
            "Checkpoints may be resumed across sessions with a changed --eps-grid or --seeds; "
            "the output aggregates every cell stored in the checkpoint.",
        ],
    }
    if args.preset == "smoke":
        out["notes"].insert(
            0, "SMOKE TEST: this configuration checks the code path only and is not "
               "evidence about hardware-scale behaviour."
        )
    _atomic_json_dump(out, args.out)
    _print_benchmark_report(out)
    return out


def _print_benchmark_report(res):
    cfg = res["config"]
    print("\nFederated DP-SGD -- preset %r, backend %r" % (res["preset"], res["backend"]))
    print("   %d qubits, %d gates, n=%d, n_test=%d, parties=%d, rounds=%d, seeds=%d, task=%s"
          % (cfg["qubits"], cfg["T"], cfg["n"], cfg["n_test"], cfg["parties"],
             cfg["rounds"], cfg["seeds"], cfg["task"]))
    print("   %-8s %-10s %-10s %-12s %-14s %s"
          % ("eps", "test err", "test risk", "degradation", "T/(eps n)", "ratio"))
    for r in res["rows"]:
        pt = r["privacy_term_T_over_eps_n"]
        ratio = None if (pt in (None, 0) or r["degradation"] is None) else r["degradation"] / pt
        print("   %-8s %-10.4f %-10.4f %-12.4f %-14s %s"
              % ("inf" if r["epsilon"] is None else "%.2f" % r["epsilon"],
                 r["test_error"], r["test_risk"],
                 float("nan") if r["degradation"] is None else r["degradation"],
                 "n/a" if pt is None else "%.6g" % pt,
                 "n/a" if ratio is None else "%.3f" % ratio))
    if res.get("notes"):
        print("   note:", res["notes"][0])


# ---------------------------------------------------------------------------
# Experiment 6b: barren-plateau sweep
# ---------------------------------------------------------------------------


def random_ansatz(qubits, layers, rng):
    gates = []
    for _ in range(layers):
        for w in range(qubits):
            gates.append((rng.choice(("rx", "ry", "rz")), w))
    return gates


def _parse_qubit_range(text):
    vals = []
    for tok in text.split(","):
        tok = tok.strip()
        if tok:
            vals.append(int(tok))
    if not vals:
        raise ValueError("empty qubit range")
    if any(q < 1 for q in vals):
        raise ValueError("qubits must be >= 1")
    return vals


def run_barren(args):
    preset = dict(BARREN_PRESETS[args.preset])
    qubit_range = list(preset["qubit_range"])
    samples = int(preset["samples"])
    eps = float(preset["eps"])
    if args.qubits is not None:
        qubit_range = _parse_qubit_range(args.qubits)
    if args.samples is not None:
        samples = int(args.samples)
    if args.eps is not None:
        eps = float(args.eps)
    seed = 5 if args.seed is None else int(args.seed)
    if samples < 2:
        raise ValueError("samples must be >= 2 for a variance estimate")
    cfg = {
        "qubit_range": qubit_range,
        "samples": samples,
        "eps": eps,
        "seed": seed,
        "layers": "layers = qubits (matching experiments/exp_ablations.py)",
        "entangle": "ring",
        "coord_rule": "one random parameter coordinate per sample",
    }
    sig = _config_signature(cfg, exclude=("qubit_range",))
    ckpt_path = args.checkpoint
    if ckpt_path is None and args.out:
        ckpt_path = args.out + ".checkpoint.json"
    ckpt = None
    if ckpt_path and not args.fresh:
        ckpt = _load_checkpoint(ckpt_path)
        if ckpt is not None and ckpt.get("config_signature") != sig:
            raise SystemExit(
                "Checkpoint %s belongs to a different resolved config. "
                "Use --fresh or a different checkpoint/output path." % ckpt_path
            )
    if ckpt is None:
        ckpt = {
            "config_signature": sig, "config": cfg, "rows": {},
            "resolved_backend": None,
            "started_utc": _utc_now(), "status": "running",
        }
    else:
        ckpt["status"] = "running"
    if ckpt_path:
        _atomic_json_dump(ckpt, ckpt_path)

    print("== Kaggle GPU Experiment 6b: barren plateau ==", flush=True)
    print("   qubit_range=%s samples=%d eps=%g seed=%d device=%s dtype=%s"
          % (qubit_range, samples, eps, seed, args.device, args.dtype), flush=True)
    wall_start = time.time()
    for q in qubit_range:
        rng = random.Random(seed + q)
        gates = random_ansatz(q, layers=q, rng=rng)
        T = len(gates)
        sim = BatchedStateVectorSimulator(
            q, gates, entangle=True, device=args.device, dtype=args.dtype,
            chunk_memory_mb=args.chunk_memory_mb,
        )
        resolved = _benchmark_backend_descriptor(sim)
        if ckpt.get("resolved_backend") is None:
            ckpt["resolved_backend"] = resolved
            if ckpt_path:
                _atomic_json_dump(ckpt, ckpt_path)
        elif ckpt["resolved_backend"] != resolved:
            raise SystemExit(
                "Checkpoint %s was produced with backend %r; refusing to mix it "
                "with %r. Use --fresh or a different output path."
                % (ckpt_path, ckpt["resolved_backend"], resolved)
            )
        if str(q) in ckpt["rows"]:
            print("   [skip] q=%d (checkpoint)" % q, flush=True)
            continue
        t0 = time.time()
        # Mirror part_barren's draw order: coord first, then theta, per sample.
        coords = []
        thetas = []
        for _ in range(samples):
            coords.append(rng.randrange(T))
            thetas.append([rng.uniform(-PI, PI) for _ in range(T)])
        theta_plus = np.array([list(th) for th in thetas], dtype=np.float64)
        theta_minus = theta_plus.copy()
        for i, c in enumerate(coords):
            theta_plus[i, c] += PI / 2.0
            theta_minus[i, c] -= PI / 2.0
        # expval_theta_batch handles its own chunking; the two shifted batches
        # are evaluated one after the other to keep peak GPU memory bounded.
        plus = sim.expval_theta_batch(theta_plus)
        minus = sim.expval_theta_batch(theta_minus)
        vals = 0.5 * (plus - minus)
        m = float(np.mean(vals))
        var = float(np.var(vals, ddof=1))
        typ = math.sqrt(var)
        row = {
            "qubits": q,
            "gates": T,
            "samples": samples,
            "grad_mean": m,
            "grad_variance": var,
            "typical_gradient": typ,
            "required_n_private": (1.0 / (8.0 * eps * typ)) if typ > 0 else float("inf"),
            "eps": eps,
            "wall_seconds": time.time() - t0,
            "environment": sim.describe(),
        }
        ckpt["rows"][str(q)] = row
        ckpt["updated_utc"] = _utc_now()
        if ckpt_path:
            _atomic_json_dump(ckpt, ckpt_path)
        print("   q=%d gates=%d var=%.3e typical=%.3e n_private=%.1f (%.1fs)"
              % (q, T, var, typ, row["required_n_private"], row["wall_seconds"]),
              flush=True)
    requested_complete = all(str(q) in ckpt["rows"] for q in qubit_range)
    ckpt["status"] = "complete" if requested_complete else "partial"
    ckpt["completed_utc"] = _utc_now()
    if ckpt_path:
        _atomic_json_dump(ckpt, ckpt_path)

    rows = [ckpt["rows"][k] for k in sorted(ckpt["rows"], key=lambda s: int(s))]
    xs = [2.0 ** r["qubits"] for r in rows]
    fit_var = loglog_fit(xs, [r["grad_variance"] for r in rows])
    fit_n = loglog_fit(xs, [r["required_n_private"] for r in rows])
    out = {
        "experiment": "E6b_barren_plateau_gradient_variance",
        "preset": args.preset,
        "config": cfg,
        "requested": {
            "qubit_range": qubit_range,
            "complete": requested_complete,
        },
        "rows": rows,
        "fit_variance_vs_2q": fit_var,
        "fit_required_n_vs_2q": fit_n,
        "completed": requested_complete,
        "resolved_backend": ckpt.get("resolved_backend"),
        "environment": environment_info(),
        "total_wall_seconds": time.time() - wall_start,
        "notes": [
            "Circuit, parameter draw order and parameter-shift gradient mirror "
            "experiments/exp_ablations.py::part_barren.  The required sample size is "
            "the proved obstruction n >= 1/(8 eps G) of QML.barren_plateau_private_sample_complexity.",
            "Fits are ordinary least squares on log(variance) vs log(2^q), matching "
            "experiments/fitting.py; the extrapolation is not a measurement.",
            "The PyTorch path is a state-vector simulator: q is bounded by GPU memory "
            "(about q <= 24 on a 16 GB card; see kaggle/README.md).",
            "Checkpoints may be resumed with a changed --qubits list; the output aggregates "
            "every qubit count stored in the checkpoint.",
        ],
    }
    if args.preset == "smoke":
        out["notes"].insert(
            0, "SMOKE TEST: small qubit range and sample count; code-path check only."
        )
    _atomic_json_dump(out, args.out)
    _print_barren_report(out)
    return out


def _print_barren_report(res):
    print("\nBarren-plateau sweep -- preset %r" % res["preset"])
    print("   %-8s %-8s %-12s %-12s %-16s %s"
          % ("q", "gates", "variance", "typical |g|", "n >= 1/(8 eps G)", "wall(s)"))
    for r in res["rows"]:
        print("   %-8d %-8d %-12.3e %-12.3e %-16.1f %.1f"
              % (r["qubits"], r["gates"], r["grad_variance"], r["typical_gradient"],
                 r["required_n_private"], r.get("wall_seconds", float("nan"))))
    for name, key in (("variance", "fit_variance_vs_2q"), ("required n", "fit_required_n_vs_2q")):
        f = res[key]
        print("   fit %-10s exponent in 2^q = %.3f (stderr %.3f, R^2 %.4f)"
              % (name, f["exponent"], f["stderr"], f["r2"]))


# ---------------------------------------------------------------------------
# self-test
# ---------------------------------------------------------------------------


def _reference_vqc():
    try:
        if EXPERIMENTS_DIR not in sys.path:
            sys.path.insert(0, EXPERIMENTS_DIR)
        import vqc  # type: ignore
        return vqc
    except Exception:
        return None


def run_self_test(args):
    """Certify the batched simulator and adjoint gradients before any curve."""
    vqc = _reference_vqc()
    results = {"tests": [], "reference_available": vqc is not None}
    ok_all = True
    for q, T in ((3, 6), (4, 8), (5, 12)):
        rng = random.Random(100 + q)
        gates = [("ry" if k % 2 == 0 else "rz", k % q) for k in range(T)]
        sim = BatchedStateVectorSimulator(
            q, gates, entangle=True, device=args.device, dtype=args.dtype,
            chunk_memory_mb=args.chunk_memory_mb,
        )
        thetas = [[rng.uniform(-PI, PI) for _ in range(T)] for _ in range(3)]
        features = [[rng.uniform(-PI, PI) for _ in range(q)] for _ in range(4)]
        theta = thetas[0]

        # 1) forward values, batched adjoint vs parameter shift in the same simulator
        exp = sim.expval_features(theta, features)
        ps = np.zeros((len(features), T))
        for k in range(T):
            tp, tm = list(theta), list(theta)
            tp[k] += PI / 2.0
            tm[k] -= PI / 2.0
            ps[:, k] = 0.5 * (sim.expval_features(tp, features)
                              - sim.expval_features(tm, features))
        adj = sim.adjoint_gradients(theta, features)
        err_adj = float(np.max(np.abs(adj - ps)))

        # 2) per-row theta batch equals shared-theta evaluation (same vectors)
        row_thetas = [[rng.uniform(-PI, PI) for _ in range(T)] for _ in range(3)]
        per_row = sim.expval_theta_batch(row_thetas)
        zero_features = [[0.0] * q for _ in range(3)]
        shared = np.array([
            sim.expval_features(row_thetas[i], zero_features[i:i + 1])[0]
            for i in range(3)
        ])
        err_batch = float(np.max(np.abs(per_row - shared)))

        # 3) cross-check against the authoritative pure-Python/NumPy reference
        err_ref_fwd = None
        err_ref_grad = None
        if vqc is not None and hasattr(vqc, "HAVE_NUMPY") and vqc.HAVE_NUMPY:
            circ = vqc.Circuit(q, gates, entangle=True)
            ref_fwd = np.array([vqc.np_model_output(circ, list(theta), list(x))
                                for x in features])
            err_ref_fwd = float(np.max(np.abs(exp - ref_fwd)))
            ref_grad = np.array(vqc.adjoint_gradients_batch(circ, list(theta), features))
            err_ref_grad = float(np.max(np.abs(adj - ref_grad)))

        tol_fwd = 1e-7 if sim.is_fp64 else 1e-4
        tol_grad = 2e-6 if sim.is_fp64 else 1e-3
        passed = (err_adj <= tol_grad and err_batch <= tol_fwd
                  and (err_ref_fwd is None or err_ref_fwd <= tol_fwd)
                  and (err_ref_grad is None or err_ref_grad <= tol_grad))
        ok_all = ok_all and passed
        rec = {
            "qubits": q, "gates": T,
            "max_abs_adjoint_vs_parameter_shift": err_adj,
            "max_abs_theta_batch_vs_shared": err_batch,
            "max_abs_forward_vs_vqc": err_ref_fwd,
            "max_abs_gradient_vs_vqc": err_ref_grad,
            "tolerance": {"forward": tol_fwd, "gradient": tol_grad},
            "passed": bool(passed),
            "simulator": sim.describe(),
        }
        results["tests"].append(rec)
        print("self-test q=%d T=%d: adj_err=%.3e batch_err=%.3e vqc_fwd=%s vqc_grad=%s -> %s"
              % (q, T, err_adj, err_batch,
                 "n/a" if err_ref_fwd is None else "%.3e" % err_ref_fwd,
                 "n/a" if err_ref_grad is None else "%.3e" % err_ref_grad,
                 "PASS" if passed else "FAIL"), flush=True)

    results["passed"] = bool(ok_all)
    results["environment"] = environment_info()
    results["notes"] = [
        "This certifies the simulator and gradients, not any experiment curve.",
        "A green self-test on CPU/NumPy does not certify a later CUDA run; run "
        "self-test with --device cuda on Kaggle and keep the JSON with the results.",
    ]
    _atomic_json_dump(results, args.out)
    if not ok_all:
        raise SystemExit("self-test failed")
    print("SELF-TEST PASSED" + ("" if vqc is not None else " (reference vqc.py absent; internal checks only)"))
    return results


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def build_parser():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = ap.add_subparsers(dest="command", required=True)

    def common(p, with_chunk=True):
        p.add_argument("--device", default="auto",
                       choices=["auto", "cuda", "mps", "cpu", "numpy"],
                       help="auto -> CUDA if available, else CPU torch, else NumPy")
        p.add_argument("--dtype", default="auto", choices=["auto", "float32", "float64"],
                       help="auto -> float32 on CUDA, float64 on CPU/NumPy")
        p.add_argument("--out", default=None,
                       help="JSON output path (only this file, its .tmp and optional checkpoint are written)")
        if with_chunk:
            p.add_argument("--chunk-memory-mb", type=float, default=256.0,
                           help="soft cap per real state-array allocation (default 256 MiB)")

    st = sub.add_parser("self-test", help="certify simulator and adjoint gradients")
    common(st)

    bm = sub.add_parser("benchmark", help="Experiment 2: federated DP-SGD")
    common(bm)
    bm.add_argument("--preset", default="kaggle", choices=sorted(BENCHMARK_PRESETS))
    bm.add_argument("--task", default=None, choices=["boundary", "teacher"])
    bm.add_argument("--eps-grid", default=None,
                    help="comma-separated epsilons, use 'inf' for the non-private baseline")
    bm.add_argument("--qubits", type=int, default=None)
    bm.add_argument("--gates", type=int, default=None, help="number of trainable gates T")
    bm.add_argument("--n", type=int, default=None)
    bm.add_argument("--n-test", dest="n_test", type=int, default=None)
    bm.add_argument("--parties", type=int, default=None)
    bm.add_argument("--rounds", type=int, default=None)
    bm.add_argument("--seeds", type=int, default=None)
    bm.add_argument("--seed-base", dest="seed_base", type=int, default=None)
    bm.add_argument("--lr", type=float, default=None)
    bm.add_argument("--checkpoint", default=None,
                    help="checkpoint JSON path; default: <out>.checkpoint.json if --out is given")
    bm.add_argument("--fresh", action="store_true", help="ignore an existing checkpoint")

    ba = sub.add_parser("barren", help="Experiment 6b: barren-plateau gradient variance")
    common(ba)
    ba.add_argument("--preset", default="kaggle", choices=sorted(BARREN_PRESETS))
    ba.add_argument("--qubits", default=None, help="comma-separated qubit counts, e.g. 8,12,16,20")
    ba.add_argument("--samples", type=int, default=None)
    ba.add_argument("--eps", type=float, default=None)
    ba.add_argument("--seed", type=int, default=None)
    ba.add_argument("--checkpoint", default=None,
                    help="checkpoint JSON path; default: <out>.checkpoint.json if --out is given")
    ba.add_argument("--fresh", action="store_true", help="ignore an existing checkpoint")
    return ap


def main(argv=None):
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.command == "self-test":
        return run_self_test(args)
    if args.command == "benchmark":
        return run_benchmark(args)
    if args.command == "barren":
        return run_barren(args)
    parser.error("unknown command")


if __name__ == "__main__":
    main()
