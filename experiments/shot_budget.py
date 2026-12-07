"""Size a simulation from the proved design rules.

    python3 experiments/shot_budget.py

The rules are the theorems of `RequestProject/QML/SimulationDesign.lean`:

  * test set    `QML.testSetSize_design` : n_test ≥ log(2/δ) / (2 t²)
        makes the held-out empirical risk a `t`-accurate estimate of the population risk,
        except with probability δ;
  * shots       `QML.shotCount_design`   : n · N ≥ log(2/δ) / (2 t²)
        makes the shot-estimated risk a `t`-accurate estimate of the exact (state-vector)
        risk, except with probability δ.  Only the *product* n·N appears: at a fixed target
        accuracy for the reported risk, the total number of circuit executions is what
        matters, not how it is split between data points and repetitions.
  * combined    `QML.simulation_design`  : the printed number is within t_shot + t_sample of
        the population risk, so a simulated curve may be compared with a proved bound at that
        resolution and no finer.

Everything here is elementary arithmetic on those formulas; the formulas themselves are what
is machine-checked.
"""

import math


def test_set_size(t, delta):
    """Smallest n_test satisfying log(2/δ) ≤ 2 n t²."""
    return math.ceil(math.log(2.0 / delta) / (2.0 * t * t))


def total_shots(t, delta):
    """Smallest total number of circuit executions n·N satisfying log(2/δ) ≤ 2 nN t²."""
    return math.ceil(math.log(2.0 / delta) / (2.0 * t * t))


def shots_per_point(t, delta, n):
    return math.ceil(total_shots(t, delta) / n)


def per_point_accuracy(shots, delta):
    """Accuracy of a *single* data point's expectation value from `shots` measurements.

    This is the quantity that matters for a gradient step, where the errors of different data
    points do not average out inside one coordinate.
    """
    return math.sqrt(math.log(2.0 / delta) / (2.0 * shots))


def main():
    print("Simulation sizing from the proved design rules")
    print()
    print("Risk estimates (errors average over the whole test set):")
    print("  %-8s %-8s %-12s %-14s %-10s" % ("acc t", "conf 1-δ", "n_test", "total shots", "N at n=1000"))
    for t in [0.05, 0.02, 0.01, 0.005, 0.001]:
        for delta in [0.05]:
            print("  %-8.3f %-8.2f %-12d %-14d %-10d"
                  % (t, 1 - delta, test_set_size(t, delta), total_shots(t, delta),
                     shots_per_point(t, delta, 1000)))
    print()
    print("  (the Lean instances `shotCount_design_numeric` / `testSetSize_design_numeric`")
    print("   are the row t = 0.01, δ = 0.05: 20000 test points, 20 shots on each of 1000")
    print("   training points.)")
    print()
    print("Per-point expectation values (what a gradient step needs):")
    print("  %-10s %-12s" % ("shots N", "accuracy"))
    for shots in [100, 1000, 10000, 100000]:
        print("  %-10d %-12.4f" % (shots, per_point_accuracy(shots, 0.05)))
    print()
    print("Reading: a *reported risk* at 1% accuracy is cheap (2·10⁴ circuit executions in")
    print("total), because the shot errors of different data points average out.  A *gradient")
    print("coordinate* at 1% accuracy is expensive (≈2·10⁴ shots per data point per")
    print("parameter-shift evaluation).  This is the asymmetry that makes an exact")
    print("state-vector simulator the right default for the optimisation loop, with sampling")
    print("switched on only where shot noise is itself the object of study.")


if __name__ == "__main__":
    main()
