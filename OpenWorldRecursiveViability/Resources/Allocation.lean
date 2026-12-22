/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Allocation: how to divide a scarce resource under uncertainty (Gibbs, Kelly, bet hedging)

A unit of resource is split over outcomes `i` with shares `q i` (a probability vector). Outcome `i` happens with
probability `p i` and multiplies the share placed on it by `o i`. The long-run (geometric) growth rate is
`G q = Σ p i * log (q i * o i)`.

* `gibbs`: `Σ p log q ≤ Σ p log p` for probability vectors (from `log x ≤ x - 1`).
* `kelly`: the proportional split `q = p` maximises long-run growth, whatever the payoffs `o`
  ("match investment to the odds of need", the Kelly / proportional bet-hedging rule).
* `jensen_log`: `Σ p log g ≤ log (Σ p g)`: geometric growth is at most arithmetic growth, so variance costs growth.
  This is why a lineage can prefer a lower-mean, lower-variance strategy (bet hedging).

Statements about the model (independent rounds, known `p`, no transaction cost).
-/

namespace OWRV.Allocation
open Finset Real

variable {ι : Type*} [Fintype ι]

def Prob (p : ι → ℝ) : Prop := (∀ i, 0 < p i) ∧ ∑ i, p i = 1

/-- **Gibbs' inequality.** -/
theorem gibbs {p q : ι → ℝ} (hp : Prob p) (hq : Prob q) :
    ∑ i, p i * log (q i) ≤ ∑ i, p i * log (p i) := by
  have key : ∀ i, p i * log (q i) - p i * log (p i) ≤ q i - p i := fun i => by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (hq.1 i) (hp.1 i))
    rw [Real.log_div (hq.1 i).ne' (hp.1 i).ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (hp.1 i).le
    rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ (hp.1 i).ne'] at h2
    linarith
  have := Finset.sum_le_sum fun i (_ : i ∈ univ) => key i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp.2, hq.2, sub_self] at this
  linarith

/-- Long-run growth of the split `q` against payoffs `o`. -/
noncomputable def G (p o q : ι → ℝ) : ℝ := ∑ i, p i * log (q i * o i)

/-- **Kelly / proportional allocation is optimal.** -/
theorem kelly {p q o : ι → ℝ} (hp : Prob p) (hq : Prob q) (ho : ∀ i, 0 < o i) : G p o q ≤ G p o p := by
  unfold G
  have e : ∀ r : ι → ℝ, (∀ i, 0 < r i) →
      ∑ i, p i * log (r i * o i) = ∑ i, p i * log (r i) + ∑ i, p i * log (o i) := fun r hr => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.log_mul (hr i).ne' (ho i).ne']; ring
  rw [e q hq.1, e p hp.1]
  linarith [gibbs hp hq]

/-- **Variance costs growth:** the mean of logs is at most the log of the mean. -/
theorem jensen_log {p g : ι → ℝ} (hp : Prob p) (hg : ∀ i, 0 < g i) :
    ∑ i, p i * log (g i) ≤ log (∑ i, p i * g i) := by
  set m := ∑ i, p i * g i
  have hm : 0 < m := by
    obtain ⟨i⟩ : Nonempty ι := by
      by_contra h; rw [not_nonempty_iff] at h; have := hp.2; simp at this
    exact Finset.sum_pos (fun i _ => mul_pos (hp.1 i) (hg i)) ⟨i, mem_univ i⟩
  have key : ∀ i, p i * log (g i) - p i * log m ≤ p i * g i / m - p i := fun i => by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (hg i) hm)
    rw [Real.log_div (hg i).ne' hm.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (hp.1 i).le
    have : p i * (g i / m - 1) = p i * g i / m - p i := by field_simp
    nlinarith
  have := Finset.sum_le_sum fun i (_ : i ∈ univ) => key i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, ← Finset.sum_div,
    div_self hm.ne'] at this
  linarith

end OWRV.Allocation
