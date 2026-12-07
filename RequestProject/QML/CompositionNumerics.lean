import RequestProject.QML.RenyiDP
import RequestProject.QML.Numerics

/-!
# Verified numerics for the composition theorems

`RequestProject/QML/RenyiDP.lean` proves that a `K`-round protocol whose rounds are `ε`-DP is
`(ε_total, δ)`-DP with `ε_total ≤ ε √(2 K log(1/δ)) + (3/2) K ε²`, whereas basic composition only
gives `K ε`.  This file checks — by machine-verified arithmetic, not floating point — that at
realistic federated-training parameters the improvement is real: at `K = 100` rounds of
`ε = 0.05` each with `δ = 10⁻⁵`, basic composition reports a total budget of `5`, while the
advanced bound is at most `3`.  The `#eval`s in `experiments/` are illustrations; this is a proof.
-/

namespace QML

namespace DP

/-- If `2.7183^k ≤ x` then `k ≤ log x`: the companion of `QML.log_le_nat`. -/
lemma nat_le_log {x : ℝ} {k : ℕ} (h : (2.7183 : ℝ) ^ k ≤ x) : (k : ℝ) ≤ Real.log x := by
  have he : Real.exp 1 ^ k ≤ (2.7183 : ℝ) ^ k :=
    pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) k
  have hxe : Real.exp (k : ℝ) ≤ x := by
    calc Real.exp (k : ℝ) = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (2.7183 : ℝ) ^ k := he
      _ ≤ x := h
  calc (k : ℝ) = Real.log (Real.exp (k : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hxe

/-- The regime hypothesis `ε √K ≤ √(2 log(1/δ))` of `advanced_composition_sqrt` holds at
`ε = 1/20`, `K = 100`, `δ = 10⁻⁵`. -/
theorem advanced_composition_regime_numeric :
    (1 / 20 : ℝ) * Real.sqrt (100 : ℕ) ≤ Real.sqrt (2 * Real.log (1 / (1 / 100000))) := by
  have hL : (2 : ℝ) ≤ Real.log (1 / (1 / 100000 : ℝ)) := by
    have h : (1 : ℝ) / (1 / 100000) = 100000 := by norm_num
    rw [h]
    have := nat_le_log (x := (100000 : ℝ)) (k := 2) (by norm_num)
    exact_mod_cast this
  have hs1 : Real.sqrt ((100 : ℕ) : ℝ) = 10 := by
    have : ((100 : ℕ) : ℝ) = 10 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hs2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.log (1 / (1 / 100000 : ℝ))) := by
    have h4 : (4 : ℝ) ≤ 2 * Real.log (1 / (1 / 100000 : ℝ)) := by linarith
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := by rw [Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (2 * Real.log (1 / (1 / 100000 : ℝ))) := Real.sqrt_le_sqrt (by norm_num; linarith)
  rw [hs1]
  linarith

/-- **Advanced composition beats basic composition, verified numerically.**  At `K = 100` rounds
of `ε = 1/20` each with `δ = 10⁻⁵`, the advanced-composition budget of
`QML.DP.advanced_composition_sqrt` is at most `3`, against the `K ε = 5` of basic composition. -/
theorem advanced_composition_numeric :
    (1 / 20 : ℝ) * Real.sqrt (2 * (100 : ℕ) * Real.log (1 / (1 / 100000)))
        + (3 / 2) * (100 : ℕ) * (1 / 20 : ℝ) ^ 2 ≤ 3
      ∧ (3 : ℝ) < (100 : ℕ) * (1 / 20 : ℝ) := by
  constructor
  · have hlog : Real.log (1 / (1 / 100000 : ℝ)) ≤ 12 := by
      have h : (1 : ℝ) / (1 / 100000) = 100000 := by norm_num
      rw [h]
      exact_mod_cast log_le_nat (x := (100000 : ℝ)) (k := 12) (by norm_num) (by norm_num)
    have harg : 2 * ((100 : ℕ) : ℝ) * Real.log (1 / (1 / 100000 : ℝ)) ≤ 2400 := by
      push_cast
      linarith
    have hsqrt : Real.sqrt (2 * ((100 : ℕ) : ℝ) * Real.log (1 / (1 / 100000 : ℝ))) ≤ 49 := by
      calc Real.sqrt (2 * ((100 : ℕ) : ℝ) * Real.log (1 / (1 / 100000 : ℝ)))
          ≤ Real.sqrt (49 ^ 2) := Real.sqrt_le_sqrt (by norm_num; linarith)
        _ = 49 := Real.sqrt_sq (by norm_num)
    push_cast
    push_cast at hsqrt
    nlinarith [hsqrt]
  · norm_num

end DP

end QML
