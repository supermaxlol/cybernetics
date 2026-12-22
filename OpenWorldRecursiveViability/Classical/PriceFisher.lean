/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# PriceFisher: how a population changes (Price equation, Fisher's theorem, replicator = Bayes)

Finite population of types `i` with abundances `n i`, fitness `w i` (offspring per individual), trait `z i`,
and mean offspring trait `z' i`. After one generation the abundances are `n i * w i`.

* `price`: the Price equation  `w̄ (z̄' - z̄) = Cov(w, z) + E(w (z' - z))`, with population moments
  weighted by `n`. Change = selection + transmission. Exact for any finite population.
* `fisher`: with `z = w` and exact transmission, mean fitness never falls:  `w̄ ≤ w̄'`, and
  `w̄ (w̄' - w̄) = Var(w)` (`fisher_eq`). Fisher's fundamental theorem in its one-generation form.
* `rep`: the discrete replicator step `x i ↦ x i * w i / Σ x w`. It is literally Bayes' rule with prior `x`
  and likelihood `w` (`rep_sum`, `rep_mean_up`): selection is learning about the environment.

Statements about the model.
-/

namespace OWRV.PriceFisher
open Finset

variable {ι : Type*} [Fintype ι]

/-- Total abundance. -/
noncomputable def tot (n : ι → ℝ) : ℝ := ∑ i, n i
/-- `n`-weighted mean of `z`. -/
noncomputable def mean (n z : ι → ℝ) : ℝ := (∑ i, n i * z i) / tot n
/-- `n`-weighted covariance (centred). -/
noncomputable def cov (n w z : ι → ℝ) : ℝ :=
  (∑ i, n i * (w i - mean n w) * (z i - mean n z)) / tot n

lemma centred (n w z : ι → ℝ) (a b : ℝ) :
    ∑ i, n i * (w i - a) * (z i - b)
      = ∑ i, n i * w i * z i - a * ∑ i, n i * z i - b * ∑ i, n i * w i + a * b * ∑ i, n i := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Price equation.** -/
theorem price (n w z z' : ι → ℝ) (hN : tot n ≠ 0) (hW : ∑ i, n i * w i ≠ 0) :
    mean n w * (mean (fun i => n i * w i) z' - mean n z)
      = cov n w z + (∑ i, n i * w i * (z' i - z i)) / tot n := by
  have h2 : ∑ i, n i * w i * (z' i - z i) = ∑ i, n i * w i * z' i - ∑ i, n i * w i * z i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have hW' : tot (fun i => n i * w i) ≠ 0 := hW
  unfold cov
  rw [centred, h2]
  unfold mean at *
  unfold tot at *
  field_simp
  ring

/-- Fisher, exact form: `w̄ (w̄' - w̄) = Var(w)`. -/
theorem fisher_eq (n w : ι → ℝ) (hN : tot n ≠ 0) (hW : ∑ i, n i * w i ≠ 0) :
    mean n w * (mean (fun i => n i * w i) w - mean n w) = cov n w w := by
  have := price n w w w hN hW
  simpa using this

lemma var_nonneg (n w : ι → ℝ) (hn : ∀ i, 0 ≤ n i) (hN : 0 < tot n) : 0 ≤ cov n w w := by
  unfold cov
  refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) hN.le
  rw [mul_assoc]; exact mul_nonneg (hn i) (mul_self_nonneg _)

/-- **Fisher's fundamental theorem (one generation):** with non-negative abundances and positive total
offspring, mean fitness does not decrease. -/
theorem fisher (n w : ι → ℝ) (hn : ∀ i, 0 ≤ n i) (hN : 0 < tot n) (hW : 0 < ∑ i, n i * w i) :
    mean n w ≤ mean (fun i => n i * w i) w := by
  have hm : 0 < mean n w := div_pos hW hN
  have h := fisher_eq n w hN.ne' hW.ne'
  have hv := var_nonneg n w hn hN
  have : 0 ≤ mean (fun i => n i * w i) w - mean n w := by
    by_contra hc; rw [not_le] at hc; nlinarith
  linarith

/-- The replicator step (= Bayes' rule: prior `x`, likelihood `w`, evidence `Σ x w`). -/
noncomputable def rep (x w : ι → ℝ) : ι → ℝ := fun i => x i * w i / ∑ j, x j * w j

theorem rep_sum (x w : ι → ℝ) (h : ∑ j, x j * w j ≠ 0) : ∑ i, rep x w i = 1 := by
  unfold rep; rw [← Finset.sum_div]; exact div_self h

/-- Selection raises mean fitness: the replicator step is Fisher's theorem on frequencies. -/
theorem rep_mean_up (x w : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (h1 : ∑ i, x i = 1) (hW : 0 < ∑ i, x i * w i) :
    ∑ i, x i * w i ≤ ∑ i, rep x w i * w i := by
  have hN : 0 < tot x := by unfold tot; rw [h1]; exact one_pos
  have hf := fisher x w hx hN hW
  have e1 : mean x w = ∑ i, x i * w i := by unfold mean tot; rw [h1, div_one]
  have e2 : mean (fun i => x i * w i) w = ∑ i, rep x w i * w i := by
    unfold mean tot rep; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2] at hf; exact hf

end OWRV.PriceFisher
