/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Classical.PriceFisher

/-!
# From "who survives" to "what spreads": viability meets the Price equation

OWRV modules decide which types survive (`Survives`, kernels). `PriceFisher.price` decides how
a population's mean trait moves under selection. Here selection is survival itself: fitness is
the indicator `surv S i = 1` if type `i` satisfies the survival predicate `S`, else `0`.
Transmission is exact (`z' = z`).

* `select_shift`: the mean trait among survivors minus the mean before is exactly
  `Cov(surv, z) / P(survive)`.
* `neutral`: a trait uncorrelated with survival does not move.
* `necessary_fixes`: if the trait is necessary for survival (`S i → z i = 1`, compare
  `OpenWorldViability.FiveOrgan`, "Kern ⊆ P"), then every survivor carries it: its survivor mean is
  `1` after one round.
* `necessary_raises`: for a 0–1 bounded trait that is necessary, survival can only raise its
  mean.

Reading. A necessary capacity is driven to fixation among survivors in one round of selection,
and the size of the jump is the covariance divided by the survival rate. The converse fails: a
trait can rise because it is correlated with survival without being necessary. A rise in a trait
is therefore evidence of correlation, not of necessity. That is the selection-side form of
`not_necessary_iff`. These are statements about the model population only.
-/

namespace OWRV.SurvivalSelection
open Finset OWRV.PriceFisher

variable {ι : Type*} [Fintype ι]

/-- Survival as fitness: `1` if the type survives, `0` otherwise. -/
noncomputable def surv (S : ι → Prop) [DecidablePred S] : ι → ℝ := fun i => if S i then 1 else 0

/-- **Selection by survival shifts a trait by `Cov(surv, z) / P(survive)`.** -/
theorem select_shift (n z : ι → ℝ) (S : ι → Prop) [DecidablePred S] (hN : tot n ≠ 0)
    (hW : ∑ i, n i * surv S i ≠ 0) :
    mean (fun i => n i * surv S i) z - mean n z = cov n (surv S) z / mean n (surv S) := by
  have h := price n (surv S) z z hN hW
  simp only [sub_self, mul_zero, sum_const_zero, zero_div, add_zero] at h
  have hP : mean n (surv S) ≠ 0 := by unfold mean; exact div_ne_zero hW hN
  rw [← h]; field_simp

/-- **A trait uncorrelated with survival does not move.** -/
theorem neutral (n z : ι → ℝ) (S : ι → Prop) [DecidablePred S] (hN : tot n ≠ 0)
    (hW : ∑ i, n i * surv S i ≠ 0) (hc : cov n (surv S) z = 0) :
    mean (fun i => n i * surv S i) z = mean n z := by
  have := select_shift n z S hN hW
  rw [hc, zero_div] at this
  linarith

/-- **A necessary trait is carried by every survivor.** -/
theorem necessary_fixes (n z : ι → ℝ) (S : ι → Prop) [DecidablePred S]
    (hnec : ∀ i, S i → z i = 1) (hW : ∑ i, n i * surv S i ≠ 0) :
    mean (fun i => n i * surv S i) z = 1 := by
  have key : ∑ i, n i * surv S i * z i = ∑ i, n i * surv S i := by
    refine sum_congr rfl fun i _ => ?_
    unfold surv
    split_ifs with h
    · rw [hnec i h]; ring
    · ring
  simp only [mean, tot]
  rw [key]
  exact div_self hW

/-- **Survival can only raise a necessary trait bounded by `1`.** -/
theorem necessary_raises (n z : ι → ℝ) (S : ι → Prop) [DecidablePred S]
    (hn : ∀ i, 0 ≤ n i) (hN : 0 < tot n) (hz : ∀ i, z i ≤ 1)
    (hnec : ∀ i, S i → z i = 1) (hW : ∑ i, n i * surv S i ≠ 0) :
    mean n z ≤ mean (fun i => n i * surv S i) z := by
  rw [necessary_fixes n z S hnec hW]
  unfold mean
  rw [div_le_one hN]
  unfold tot
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (hn i) (hz i)

end OWRV.SurvivalSelection
