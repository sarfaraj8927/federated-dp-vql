import RequestProject.QML.Privacy

/-!
# Privacy amplification by subsampling

Differentially private training algorithms are competitive only because each step touches a random
*subsample* of the data: a record that is not sampled leaks nothing, so the effective privacy
parameter of one step is `log (1 + q (e^ε − 1)) ≈ q ε` rather than `ε`.  This is the amplification
result of Kasiviswanathan–Lee–Nissim–Raskhodnikova–Smith and Balle–Barthe–Gaboardi (see
`RELATED_WORK.md` §1); its absence was gap #5 of the review, and it is what makes the `T/(εn)`
terms of the rest of the development competitive with the state of the art.

We work with the **add/remove** neighbouring relation, which is the relation for which
subsampling amplification takes its clean form (and the relation under which Poisson subsampling
is usually analysed).  A data set is a vector of `Option Z`: `none` marks an absent record.

* `QML.DP.RemovalNeighbouring`, `QML.DP.IsRemovalDP` — the relation and the corresponding privacy
  definition;
* `QML.DP.poissonSub` — the Poisson-subsampled mechanism: include each record independently with
  probability `q`, then run the base mechanism on the subsample;
* `QML.DP.isRemovalDP_poissonSub` — **amplification**: if the base mechanism is `ε`-DP then the
  subsampled mechanism is `log (1 + q (e^ε − 1))`-DP, which is at most `q ε ⋅ e^ε` and `≈ q ε` for
  small `ε`;
* `QML.DP.amplified_le` — the elementary estimate `log (1 + q (e^ε − 1)) ≤ q (e^ε − 1)`.
-/

namespace QML

namespace DP

open Finset

variable {Z Ω : Type*} [Fintype Ω] {n : ℕ}

/-- `S'` is obtained from `S` by *removing* one record (replacing it with `none`). -/
def RemovalNeighbouring (S S' : Fin n → Option Z) : Prop :=
  ∃ i, (∀ j, j ≠ i → S j = S' j) ∧ S' i = none

/-- Differential privacy for the add/remove relation. -/
def IsRemovalDP (A : (Fin n → Option Z) → FinDist Ω) (ε : ℝ) : Prop :=
  ∀ S S' : Fin n → Option Z, RemovalNeighbouring S S' → ∀ o,
    (A S).prob o ≤ Real.exp ε * (A S').prob o

/-- Keep the records selected by the coin vector `b`, delete the others. -/
def maskBy (b : Fin n → Bool) (S : Fin n → Option Z) : Fin n → Option Z :=
  fun j => if b j then S j else none

/-- The probability of the coin vector `b` when each record is kept independently with
probability `q`. -/
noncomputable def coinWeight (q : ℝ) (b : Fin n → Bool) : ℝ :=
  ∏ j, (if b j then q else 1 - q)

lemma coinWeight_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Fin n → Bool) :
    0 ≤ coinWeight q b :=
  Finset.prod_nonneg fun j _ => by by_cases h : b j <;> simp [h] <;> linarith

lemma sum_coinWeight {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∑ b : Fin n → Bool, coinWeight q b = 1 := by
  classical
  have := (FinDist.pi (fun _ : Fin n =>
    ({ prob := fun c : Bool => if c then q else 1 - q
       prob_nonneg := by intro c; by_cases h : c <;> simp [h] <;> linarith
       prob_sum := by simp } : FinDist Bool))).prob_sum
  simpa [FinDist.pi, coinWeight] using this

/-- **The Poisson-subsampled mechanism**: keep each record independently with probability `q`,
then run `A` on the subsample. -/
noncomputable def poissonSub (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (A : (Fin n → Option Z) → FinDist Ω) : (Fin n → Option Z) → FinDist Ω := fun S =>
  { prob := fun o => ∑ b : Fin n → Bool, coinWeight q b * (A (maskBy b S)).prob o
    prob_nonneg := fun o =>
      Finset.sum_nonneg fun b _ =>
        mul_nonneg (coinWeight_nonneg hq0 hq1 b) ((A (maskBy b S)).prob_nonneg o)
    prob_sum := by
      rw [Finset.sum_comm]
      calc ∑ b : Fin n → Bool, ∑ o, coinWeight q b * (A (maskBy b S)).prob o
          = ∑ b : Fin n → Bool, coinWeight q b := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← Finset.mul_sum, (A (maskBy b S)).prob_sum, mul_one]
        _ = 1 := sum_coinWeight hq0 hq1 }

/-- Splitting the coin weight at coordinate `i`. -/
lemma coinWeight_update {q : ℝ} (i : Fin n) (b : Fin n → Bool) (c : Bool) :
    coinWeight q (Function.update b i c)
      = (if c then q else 1 - q) * ∏ j ∈ Finset.univ.erase i, (if b j then q else 1 - q) := by
  classical
  simp only [coinWeight]
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i), Function.update_self, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- **Privacy amplification by subsampling.**  If the base mechanism is `ε`-differentially private
for the add/remove relation, then keeping each record independently with probability `q` before
running it yields a `log (1 + q (e^ε − 1))`-differentially private mechanism. -/
theorem isRemovalDP_poissonSub {q ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 ≤ ε)
    (A : (Fin n → Option Z) → FinDist Ω) (hA : IsRemovalDP A ε) :
    IsRemovalDP (poissonSub q hq0 hq1 A) (Real.log (1 + q * (Real.exp ε - 1))) := by
  classical
  intro S S' hnb o
  obtain ⟨i, hagree, hnone⟩ := hnb
  set E := Real.exp ε with hE
  have hE1 : 1 ≤ E := Real.one_le_exp hε
  -- the value of the base mechanism on the subsample of `S'` does not depend on the `i`-th coin
  have hmaskS' : ∀ b : Fin n → Bool, maskBy b S' = maskBy (Function.update b i false) S' := by
    intro b
    funext j
    by_cases hj : j = i
    · subst hj; simp [maskBy, hnone]
    · simp [maskBy, Function.update_of_ne hj]
  -- off the `i`-th coordinate the two data sets agree
  have hmaskEq : ∀ b : Fin n → Bool, b i = false → maskBy b S = maskBy b S' := by
    intro b hb
    funext j
    by_cases hj : j = i
    · subst hj; simp [maskBy, hb]
    · simp [maskBy, hagree j hj]
  -- turning the `i`-th coin off is a removal
  have hrem : ∀ b : Fin n → Bool,
      RemovalNeighbouring (maskBy b S) (maskBy (Function.update b i false) S) := by
    intro b
    refine ⟨i, fun j hj => ?_, by simp [maskBy]⟩
    simp [maskBy, Function.update_of_ne hj]
  set P : (Fin n → Bool) → ℝ := fun b => ∏ j ∈ Finset.univ.erase i, (if b j then q else 1 - q)
    with hP
  set g : (Fin n → Bool) → ℝ := fun b => (A (maskBy (Function.update b i false) S')).prob o
    with hg
  have hPnonneg : ∀ b, 0 ≤ P b := by
    intro b
    exact Finset.prod_nonneg fun j _ => by by_cases h : b j <;> simp [h] <;> linarith
  have hgnonneg : ∀ b, 0 ≤ g b := fun b => (A _).prob_nonneg o
  -- rewrite both sides as sums over coin vectors with the `i`-th coin split off
  have hsplit : ∀ (F : (Fin n → Bool) → ℝ),
      ∑ b : Fin n → Bool, coinWeight q b * F b
        = ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => b i = false),
            ((1 - q) * P b * F b + q * P b * F (Function.update b i true)) := by
    intro F
    have hsum : ∑ b : Fin n → Bool, coinWeight q b * F b
        = ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => b i = false),
            coinWeight q b * F b
          + ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => b i = true),
            coinWeight q b * F b := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun b : Fin n → Bool => b i = false)]
      congr 1
      refine Finset.sum_congr ?_ fun b _ => rfl
      ext b
      simp [Bool.not_eq_false]
    rw [hsum, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hbi : b i = false := by simpa using (Finset.mem_filter.1 hb).2
      have : coinWeight q b = (1 - q) * P b := by
        have := coinWeight_update (q := q) i b false
        rw [Function.update_eq_self_iff.2 hbi.symm] at this
        simpa [hP] using this
      rw [this]
    · -- reindex the `b i = true` half by turning the coin off
      refine Finset.sum_nbij' (fun b => Function.update b i false)
        (fun b => Function.update b i true) ?_ ?_ ?_ ?_ ?_
      · intro b hb
        simp
      · intro b hb
        simp
      · intro b hb
        have hbi : b i = true := by simpa using (Finset.mem_filter.1 hb).2
        funext j
        by_cases hj : j = i
        · subst hj; simp [hbi]
        · simp [Function.update_of_ne hj]
      · intro b hb
        have hbi : b i = false := by simpa using (Finset.mem_filter.1 hb).2
        funext j
        by_cases hj : j = i
        · subst hj; simp [hbi]
        · simp [Function.update_of_ne hj]
      · intro b hb
        have hbi : b i = true := by simpa using (Finset.mem_filter.1 hb).2
        have hupd : Function.update (Function.update b i false) i true = b := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [hbi]
          · simp [Function.update_of_ne hj]
        have hw : coinWeight q b = q * P (Function.update b i false) := by
          have h1 := coinWeight_update (q := q) i b true
          rw [Function.update_eq_self_iff.2 hbi.symm] at h1
          have h2 : P (Function.update b i false) = P b := by
            refine Finset.prod_congr rfl fun j hj => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [h2]
          simpa [hP] using h1
        rw [hupd, hw]
  have hlhs : (poissonSub q hq0 hq1 A S).prob o
      = ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => b i = false),
          ((1 - q) * P b * (A (maskBy b S)).prob o
            + q * P b * (A (maskBy (Function.update b i true) S)).prob o) :=
    hsplit (fun b => (A (maskBy b S)).prob o)
  have hrhs : (poissonSub q hq0 hq1 A S').prob o
      = ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => b i = false),
          ((1 - q) * P b * g b + q * P b * g b) := by
    have h0 : (poissonSub q hq0 hq1 A S').prob o
        = ∑ b : Fin n → Bool, coinWeight q b * (A (maskBy b S')).prob o := rfl
    rw [h0, hsplit (fun b => (A (maskBy b S')).prob o)]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbi : b i = false := by simpa using (Finset.mem_filter.1 hb).2
    have h1 : (A (maskBy b S')).prob o = g b := by
      simp only [hg]
      rw [← hmaskS' b]
    have h2 : (A (maskBy (Function.update b i true) S')).prob o = g b := by
      have hmm : maskBy (Function.update b i true) S' = maskBy (Function.update b i false) S' := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [maskBy, hnone]
        · simp [maskBy, Function.update_of_ne hj]
      simp only [hg]
      rw [hmm]
    rw [h1, h2]
  -- termwise comparison
  have hterm : ∀ b ∈ Finset.univ.filter (fun b : Fin n → Bool => b i = false),
      ((1 - q) * P b * (A (maskBy b S)).prob o
        + q * P b * (A (maskBy (Function.update b i true) S)).prob o)
      ≤ (1 + q * (E - 1)) * ((1 - q) * P b * g b + q * P b * g b) := by
    intro b hb
    have hbi : b i = false := by simpa using (Finset.mem_filter.1 hb).2
    have hbself : Function.update b i false = b := Function.update_eq_self_iff.2 hbi.symm
    have hg_eq : (A (maskBy b S)).prob o = g b := by
      simp only [hg]
      rw [hbself, ← hmaskEq b hbi]
    have hup : (A (maskBy (Function.update b i true) S)).prob o ≤ E * g b := by
      have hrem' := hrem (Function.update b i true)
      have hupd : Function.update (Function.update b i true) i false = b := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [hbi]
        · simp [Function.update_of_ne hj]
      have := hA _ _ hrem' o
      rw [hupd] at this
      calc (A (maskBy (Function.update b i true) S)).prob o
          ≤ E * (A (maskBy b S)).prob o := this
        _ = E * g b := by rw [hg_eq]
    have hPb := hPnonneg b
    have hgb := hgnonneg b
    have hkey : q * P b * (A (maskBy (Function.update b i true) S)).prob o
        ≤ q * P b * (E * g b) := mul_le_mul_of_nonneg_left hup (mul_nonneg hq0 hPb)
    rw [hg_eq]
    nlinarith [hkey]
  have hsum_le := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum_le
  have hexp : Real.exp (Real.log (1 + q * (E - 1))) = 1 + q * (E - 1) := by
    refine Real.exp_log ?_
    nlinarith [mul_nonneg hq0 (by linarith : (0:ℝ) ≤ E - 1)]
  rw [hexp, hlhs, hrhs]
  exact hsum_le

/-- The amplified parameter is at most `q (e^ε − 1) ≈ q ε`: subsampling at rate `q` really does
divide the privacy cost by roughly `1/q`. -/
lemma amplified_le {q ε : ℝ} (hq0 : 0 ≤ q) (hε : 0 ≤ ε) :
    Real.log (1 + q * (Real.exp ε - 1)) ≤ q * (Real.exp ε - 1) := by
  have h1 : 0 ≤ q * (Real.exp ε - 1) :=
    mul_nonneg hq0 (by simpa using Real.one_le_exp hε)
  have := Real.add_one_le_exp (q * (Real.exp ε - 1))
  have hpos : 0 < 1 + q * (Real.exp ε - 1) := by linarith
  calc Real.log (1 + q * (Real.exp ε - 1))
      ≤ Real.log (Real.exp (q * (Real.exp ε - 1))) := by
        refine Real.log_le_log hpos ?_
        linarith
    _ = q * (Real.exp ε - 1) := Real.log_exp _

end DP

end QML
