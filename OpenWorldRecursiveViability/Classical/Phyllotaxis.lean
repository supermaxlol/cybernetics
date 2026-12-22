/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# The golden angle (N9)

With `φ` the golden ratio:

* `golden_angle`: `2π − 2π/φ = 2π/φ²`. The two ways of writing the golden angle agree, since
  `1 − 1/φ = 1/φ²` (`one_sub_inv`).
* `golden_fraction_eq`: the golden angle is the fraction `2 − φ` of a full turn.
* `never_aligns`: for every `n ≥ 1`, `n` golden-angle steps never come back to a whole number of
  turns: `n (2 − φ)` is not an integer. So no leaf ever sits exactly above an earlier one.
* `fib_ratio`: `F(n+1)/F(n) → φ`, so the Fibonacci spiral counts approximate the same number.

What this does not show: that plants use the golden angle *because* it packs best. The
packing-optimality claim needs a model of growth (Douady–Couder) and is not proved here. The
claim in the source chat that the golden ratio is "the best source of randomness" is false and
is not stated here. Statements about numbers.
-/

namespace OWRV.Phyllotaxis

open Real Filter Topology
open scoped goldenRatio

theorem one_sub_inv : 1 - φ⁻¹ = (φ ^ 2)⁻¹ := by
  rw [← inv_pow, inv_goldenRatio, neg_sq, goldenConj_sq]; ring

theorem golden_angle : 2 * π - 2 * π / φ = 2 * π / φ ^ 2 := by
  have h := one_sub_inv
  rw [div_eq_mul_inv, div_eq_mul_inv, ← h]; ring

theorem golden_fraction_eq : (φ ^ 2)⁻¹ = 2 - φ := by
  rw [← one_sub_inv, inv_goldenRatio, ← one_sub_goldenConj]; ring

/-- **Golden-angle steps never return to a whole turn.** -/
theorem never_aligns {n : ℕ} (hn : 0 < n) (m : ℤ) : (n : ℝ) * (2 - φ) ≠ m := by
  intro h
  apply goldenRatio_irrational
  refine ⟨(2 - (m : ℚ) / n), ?_⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  rw [← h, mul_div_cancel_left₀ _ hn']; ring

theorem fib_ratio : Tendsto (fun n ↦ (Nat.fib (n + 1) / Nat.fib n : ℝ)) atTop (𝓝 φ) :=
  tendsto_fib_succ_div_fib_atTop

end OWRV.Phyllotaxis
