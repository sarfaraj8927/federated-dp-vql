"""Least-squares fitting utilities (pure Python, no dependencies).

The experiments do not only ask "does the measured curve stay inside the proved band?" but
"does its *slope* match the predicted exponent?".  On a log-log plot a power law
``y = C x^a`` is the straight line ``log y = log C + a log x``, so the exponent is the slope of
the ordinary least-squares fit of ``log y`` against ``log x``.

Two facts about that estimator are machine-checked in
``RequestProject/QML/SlopeFit.lean``:

  * ``QML.lsSlope_of_affine`` -- on exact power-law data the fitted slope *is* the exponent;
  * ``QML.abs_lsSlope_sub_le`` -- if every measured ``log y`` is within ``eta`` of the ideal
    line, the fitted slope is within ``eta * (sum |x_i - xbar|) / (sum (x_i - xbar)^2)`` of the
    true exponent.  ``slope_tolerance`` below evaluates that proved constant, so a measured
    slope can be compared with a prediction at a resolution that is itself proved.
"""

import math


def mean(xs):
    return sum(xs) / len(xs)


def ls_slope(xs, ys):
    """Ordinary least-squares slope of ``ys`` against ``xs``."""
    xb, yb = mean(xs), mean(ys)
    num = sum((x - xb) * (y - yb) for x, y in zip(xs, ys))
    den = sum((x - xb) ** 2 for x in xs)
    if den == 0.0:
        raise ValueError("degenerate design: all abscissae equal")
    return num / den


def ls_fit(xs, ys):
    """Slope, intercept, R^2 and the residual standard error of the slope."""
    slope = ls_slope(xs, ys)
    xb, yb = mean(xs), mean(ys)
    intercept = yb - slope * xb
    resid = [y - (intercept + slope * x) for x, y in zip(xs, ys)]
    ss_res = sum(r * r for r in resid)
    ss_tot = sum((y - yb) ** 2 for y in ys)
    r2 = 1.0 - ss_res / ss_tot if ss_tot > 0 else float("nan")
    den = sum((x - xb) ** 2 for x in xs)
    dof = max(len(xs) - 2, 1)
    stderr = math.sqrt(ss_res / dof / den) if den > 0 else float("nan")
    return {
        "slope": slope,
        "intercept": intercept,
        "r2": r2,
        "stderr": stderr,
        "max_abs_residual": max(abs(r) for r in resid),
        "n_points": len(xs),
    }


def loglog_fit(xs, ys):
    """Fit ``y = C x^a``; returns the exponent ``a``, the constant ``C`` and fit diagnostics.

    Points with a non-positive coordinate are dropped (they carry no information on a log
    scale) and reported in ``dropped``.
    """
    pairs = [(x, y) for x, y in zip(xs, ys) if x > 0 and y > 0]
    dropped = len(xs) - len(pairs)
    lx = [math.log(x) for x, _ in pairs]
    ly = [math.log(y) for _, y in pairs]
    out = ls_fit(lx, ly)
    out["exponent"] = out.pop("slope")
    out["constant"] = math.exp(out.pop("intercept"))
    out["dropped"] = dropped
    # the proved tolerance of QML.abs_lsSlope_sub_le at eta = max residual
    out["proved_slope_tolerance"] = slope_tolerance(lx, out["max_abs_residual"])
    return out


def slope_tolerance(xs, eta):
    """The constant of ``QML.abs_lsSlope_sub_le``: ``eta * sum|x-xbar| / sum(x-xbar)^2``.

    If every ordinate lies within ``eta`` of an ideal line of slope ``a``, the fitted slope is
    provably within this distance of ``a``.
    """
    xb = mean(xs)
    den = sum((x - xb) ** 2 for x in xs)
    if den == 0.0:
        return float("inf")
    return eta * sum(abs(x - xb) for x in xs) / den
