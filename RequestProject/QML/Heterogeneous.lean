import RequestProject.QML.Privacy

/-!
# Heterogeneous parties

The defining difficulty of federated learning is that the parties' data distributions differ from
one another and from the deployment distribution.  All the bounds proved elsewhere in this
development are stated for a pooled i.i.d. sample; this file quantifies the extra term incurred
when party `j` samples from `D j` while the model is deployed on `Dtarget`.

* `abs_expect_sub_expect_le_tv` : for a `[0,1]`-valued loss, the risks under two distributions
  differ by at most their total-variation distance;
* `popRisk_target_le_mixture` : the risk on the deployment distribution exceeds the weighted
  mixture risk of the parties by at most `Σ_j w_j · TV(D j, Dtarget)`.

Consequently every bound of the form `R_mixture ≤ R̂ + gap` becomes
`R_target ≤ R̂ + gap + Σ_j w_j TV(D j, Dtarget)`: heterogeneity contributes an additive,
sample-size-independent bias, and no amount of data removes it.
-/

namespace QML

namespace FinDist

open Finset

variable {α : Type*} [Fintype α]

/-- Total-variation distance between two finite distributions. -/
noncomputable def tv (q q' : FinDist α) : ℝ := (1 / 2) * ∑ a, |q.prob a - q'.prob a|

lemma tv_nonneg (q q' : FinDist α) : 0 ≤ tv q q' := by
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => abs_nonneg _)

lemma tv_comm (q q' : FinDist α) : tv q q' = tv q' q := by
  unfold tv
  congr 1
  exact Finset.sum_congr rfl fun a _ => abs_sub_comm _ _

/-- **Risks under two distributions differ by at most their total-variation distance** (for a
loss with values in `[0,1]`; the sharp constant, obtained by centring the loss). -/
theorem abs_expect_sub_expect_le_tv (q q' : FinDist α) {f : α → ℝ} (hf0 : ∀ a, 0 ≤ f a)
    (hf1 : ∀ a, f a ≤ 1) : |q.expect f - q'.expect f| ≤ tv q q' := by
  have hzero : ∑ a, (q.prob a - q'.prob a) = 0 := by
    rw [Finset.sum_sub_distrib, q.prob_sum, q'.prob_sum, sub_self]
  have hrw : q.expect f - q'.expect f = ∑ a, (q.prob a - q'.prob a) * (f a - 1 / 2) := by
    have hexpand : ∑ a, (q.prob a - q'.prob a) * (f a - 1 / 2)
        = ∑ a, ((q.prob a * f a - q'.prob a * f a) - (1 / 2) * (q.prob a - q'.prob a)) :=
      Finset.sum_congr rfl fun a _ => by ring
    rw [hexpand, Finset.sum_sub_distrib, ← Finset.mul_sum, hzero]
    simp only [FinDist.expect, mul_zero, sub_zero]
    rw [Finset.sum_sub_distrib]
  rw [hrw]
  calc |∑ a, (q.prob a - q'.prob a) * (f a - 1 / 2)|
      ≤ ∑ a, |(q.prob a - q'.prob a) * (f a - 1 / 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, |q.prob a - q'.prob a| * (1 / 2) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_le]
        constructor <;> [linarith [hf0 a]; linarith [hf1 a]]
    _ = tv q q' := by rw [tv, ← Finset.sum_mul]; ring

end FinDist

namespace DP

open Finset FinDist

variable {Z : Type*} [Fintype Z]

/-- **Heterogeneity bias.**  If party `j` (of weight `w j`) samples from `D j` and the model is
deployed on `Dtarget`, the deployment risk exceeds the weighted risk of the parties by at most the
weighted total-variation distance between the local distributions and the target. -/
theorem popRisk_target_le_mixture {m : ℕ} (D : Fin m → FinDist Z) (Dtarget : FinDist Z)
    (w : Fin m → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw : ∑ j, w j = 1) {g : Z → ℝ}
    (hg : UnitLoss g) :
    Dtarget.expect g ≤ (∑ j, w j * (D j).expect g) + ∑ j, w j * tv (D j) Dtarget := by
  have hsplit : Dtarget.expect g = ∑ j, w j * Dtarget.expect g := by
    rw [← Finset.sum_mul, hw, one_mul]
  rw [hsplit, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h : |Dtarget.expect g - (D j).expect g| ≤ tv (D j) Dtarget := by
    rw [tv_comm]
    exact abs_expect_sub_expect_le_tv Dtarget (D j) (fun a => hg.nonneg a) (fun a => hg.le_one a)
  have h2 : Dtarget.expect g ≤ (D j).expect g + tv (D j) Dtarget := by
    linarith [(abs_le.1 h).2]
  calc w j * Dtarget.expect g ≤ w j * ((D j).expect g + tv (D j) Dtarget) :=
        mul_le_mul_of_nonneg_left h2 (hw0 j)
    _ = w j * (D j).expect g + w j * tv (D j) Dtarget := by ring

end DP

end QML
