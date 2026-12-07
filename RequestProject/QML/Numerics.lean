import RequestProject.QML.PrivateERM

/-!
# Is the bound numerically vacuous?

Covering-number bounds with a `T log n` metric-entropy term are often numerically vacuous at the
circuit sizes people actually run.  This file checks that ours is not, by *proving* a numerical
instance of the excess-risk bound of `QML.federated_private_excess_risk`.

At `T = 10` trainable gates, `n = 10^6` pooled records, grid resolution `m = n`, confidence
`δ = 1/20`, privacy `ε = 1`, mechanism-confidence `β = 10^{-6}` and `L = B = 1`, the total
overhead over the best parameter in the cube is at most `1/20`:

`excess_risk_bound_nonvacuous`.

The dominant contribution is the statistical term `2√(log(2(2m+1)^T/δ)/(2n)) ≈ 0.0176`; the price
of privacy `2 log((2m+1)^T/β)/(ε n) ≈ 3.3 · 10^{-4}` is two orders of magnitude smaller, which is
the "privacy is essentially free" regime `ε ≳ √(T/n)`.

The `#eval`s at the end of the file are floating-point illustrations only (they are *not* part of
the verified content); the theorem above is the verified statement.
-/

namespace QML

/-- If `x ≤ 2.718^k` then `log x ≤ k`: a crude but sufficient numerical bound on logarithms. -/
lemma log_le_nat {x : ℝ} {k : ℕ} (hx : 0 < x) (h : x ≤ (2.718 : ℝ) ^ k) : Real.log x ≤ k := by
  have he : (2.718 : ℝ) ^ k ≤ Real.exp 1 ^ k :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) k
  have hxe : x ≤ Real.exp (k : ℝ) := by
    calc x ≤ (2.718 : ℝ) ^ k := h
      _ ≤ Real.exp 1 ^ k := he
      _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul]; ring_nf
  calc Real.log x ≤ Real.log (Real.exp (k : ℝ)) := Real.log_le_log hx hxe
    _ = k := Real.log_exp _

/-- **The end-to-end excess-risk bound is not numerically vacuous.**

This is the overhead term of `QML.federated_private_excess_risk` evaluated at
`T = 10`, `n = m = 10^6`, `δ = 1/20`, `ε = 1`, `β = 10^{-6}`, `L = B = 1`: with probability
`0.95` over the sample, the released model's population risk exceeds the best achievable
population risk over the cube by at most `0.05`. -/
theorem excess_risk_bound_nonvacuous :
    2 * Real.sqrt (Real.log (2 * (((2 * 1000000 + 1) ^ 10 : ℕ) : ℝ) / (1 / 20))
        / (2 * (1000000 : ℝ)))
      + 5 * 1 * ((10 : ℝ) * 1 / (1000000 : ℝ))
      + 2 * Real.log ((((2 * 1000000 + 1) ^ 10 : ℕ) : ℝ) / (1 / 1000000)) / (1 * (1000000 : ℝ))
      + 1 / 1000000 ≤ 1 / 20 := by
  have hNcast : (((2 * 1000000 + 1) ^ 10 : ℕ) : ℝ) = (2000001 : ℝ) ^ 10 := by
    push_cast
    norm_num
  have hlogbase : Real.log 2000001 ≤ 15 := log_le_nat (by norm_num) (by norm_num)
  have hlogpow : Real.log ((2000001 : ℝ) ^ 10) = 10 * Real.log 2000001 := by
    rw [Real.log_pow]
    push_cast
    ring
  have h1 : Real.log (2 * ((2000001 : ℝ) ^ 10) / (1 / 20)) ≤ 154 := by
    have hrw : 2 * ((2000001 : ℝ) ^ 10) / (1 / 20) = 40 * (2000001 : ℝ) ^ 10 := by ring
    rw [hrw, Real.log_mul (by norm_num) (by positivity), hlogpow]
    have h40 : Real.log 40 ≤ 4 := log_le_nat (by norm_num) (by norm_num)
    linarith
  have h2 : Real.log (((2000001 : ℝ) ^ 10) / (1 / 1000000)) ≤ 164 := by
    have hrw : ((2000001 : ℝ) ^ 10) / (1 / 1000000) = 1000000 * (2000001 : ℝ) ^ 10 := by ring
    rw [hrw, Real.log_mul (by norm_num) (by positivity), hlogpow]
    have h6 : Real.log 1000000 ≤ 14 := log_le_nat (by norm_num) (by norm_num)
    linarith
  have hsq : Real.sqrt (Real.log (2 * ((2000001 : ℝ) ^ 10) / (1 / 20)) / (2 * (1000000 : ℝ)))
      ≤ 9 / 1000 := by
    have harg : Real.log (2 * ((2000001 : ℝ) ^ 10) / (1 / 20)) / (2 * (1000000 : ℝ))
        ≤ (9 / 1000 : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by norm_num)]
      nlinarith [h1]
    calc Real.sqrt (Real.log (2 * ((2000001 : ℝ) ^ 10) / (1 / 20)) / (2 * (1000000 : ℝ)))
        ≤ Real.sqrt ((9 / 1000 : ℝ) ^ 2) := Real.sqrt_le_sqrt harg
      _ = 9 / 1000 := Real.sqrt_sq (by norm_num)
  rw [hNcast]
  linarith [hsq, h2]

/-! ### Floating-point illustrations (not part of the verified content)

The statistical term `2√((T log(2n+1) + log(2/δ))/(2n))`, the privacy term
`2(T log(2n+1) + log(1/β))/(ε n)` and their sum, at a few realistic parameter settings. -/

private def statTerm (T n : Float) (δ : Float) : Float :=
  2 * Float.sqrt ((T * Float.log (2 * n + 1) + Float.log (2 / δ)) / (2 * n))

private def privTerm (T n ε β : Float) : Float :=
  2 * (T * Float.log (2 * n + 1) + Float.log (1 / β)) / (ε * n)

-- `T = 10`, `n = 10^6`, `δ = 0.05`, `ε = 1`, `β = 10^{-6}`:  (0.01725, 0.000318)
#eval (statTerm 10 1000000 0.05, privTerm 10 1000000 1 0.000001)

-- `T = 100`, `n = 10^5`, `δ = 0.05`, `ε = 1`:  (0.15648, 0.024642)
#eval (statTerm 100 100000 0.05, privTerm 100 100000 1 0.00001)

-- `T = 100`, `n = 10^5`, `δ = 0.05`, `ε = 0.1` (strong privacy):  (0.15648, 0.246424)
#eval (statTerm 100 100000 0.05, privTerm 100 100000 0.1 0.00001)

end QML
