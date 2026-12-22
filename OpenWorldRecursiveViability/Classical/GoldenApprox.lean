/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# The golden angle never comes close to alignment (N9, extension)

`φ` the golden ratio, `ψ = 1 − φ` its conjugate.

* `norm_identity`: `(qφ − p)(qψ − p) = p² − pq − q²` for all reals `p, q`.
* `norm_ne_zero`: for integers `p, q` with `q ≠ 0`, `p² − pq − q² ≠ 0`.
* `golden_far`: for integers `p, q`, `q ≠ 0`: `|qφ − p| ≥ 1 / (1 + |q| √5)`.
* `leaf_far`: after `n ≥ 1` golden-angle steps (fraction `2 − φ` of a turn each), the total
  turn is at least `1/(1 + n√5)` away from every whole number of turns.

So the `n`-th leaf is never closer than about `1/(√5 n)` of a turn to the direction of the
first. This quantifies the exact non-alignment in `Phyllotaxis.never_aligns`. It does not prove
that this spacing is optimal for packing, which needs a growth model. Statements about numbers.
-/

namespace OWRV.GoldenApprox

open Real
open scoped goldenRatio

theorem norm_identity (p q : ℝ) : (q * φ - p) * (q * ψ - p) = p ^ 2 - p * q - q ^ 2 := by
  linear_combination q ^ 2 * goldenRatio_mul_goldenConj - p * q * goldenRatio_add_goldenConj

theorem norm_ne_zero {p q : ℤ} (hq : q ≠ 0) : p ^ 2 - p * q - q ^ 2 ≠ 0 := by
  intro h
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have h0 : ((q : ℝ) * φ - p) * ((q : ℝ) * ψ - p) = 0 := by
    rw [norm_identity]; exact_mod_cast h
  rcases mul_eq_zero.1 h0 with h1 | h1
  · apply goldenRatio_irrational
    refine ⟨(p : ℚ) / q, ?_⟩
    push_cast
    rw [show (p : ℝ) = q * φ by linarith, mul_div_cancel_left₀ _ hq']
  · apply goldenConj_irrational
    refine ⟨(p : ℚ) / q, ?_⟩
    push_cast
    rw [show (p : ℝ) = q * ψ by linarith, mul_div_cancel_left₀ _ hq']

/-- **Golden multiples stay away from integers.** -/
theorem golden_far {p q : ℤ} (hq : q ≠ 0) :
    1 / (1 + |(q : ℝ)| * √5) ≤ |(q : ℝ) * φ - p| := by
  set x := |(q : ℝ) * φ - p|
  have hpos : 0 < 1 + |(q : ℝ)| * √5 := by positivity
  have hk : (1 : ℝ) ≤ |((p ^ 2 - p * q - q ^ 2 : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (norm_ne_zero hq)
  have hconj : |(q : ℝ) * ψ - p| ≤ x + |(q : ℝ)| * √5 := by
    have e : (q : ℝ) * ψ - p = ((q : ℝ) * φ - p) - q * √5 := by
      rw [← goldenRatio_sub_goldenConj]; ring
    rw [e]
    calc _ ≤ x + |(q : ℝ) * √5| := abs_sub _ _
      _ = x + |(q : ℝ)| * √5 := by rw [abs_mul, abs_of_nonneg (sqrt_nonneg 5)]
  have hprod : 1 ≤ x * (x + |(q : ℝ)| * √5) := by
    calc (1 : ℝ) ≤ |((p ^ 2 - p * q - q ^ 2 : ℤ) : ℝ)| := hk
      _ = x * |(q : ℝ) * ψ - p| := by push_cast; rw [← norm_identity, abs_mul]
      _ ≤ x * (x + |(q : ℝ)| * √5) := mul_le_mul_of_nonneg_left hconj (abs_nonneg _)
  rw [div_le_iff₀ hpos]
  rcases le_or_gt 1 x with h1 | h1
  · nlinarith [abs_nonneg (q : ℝ), sqrt_nonneg 5]
  · nlinarith [abs_nonneg (q : ℝ), sqrt_nonneg 5, abs_nonneg ((q : ℝ) * φ - p)]

/-- **The `n`-th leaf stays a definite distance from every earlier-aligned direction.** -/
theorem leaf_far {n : ℕ} (hn : 0 < n) (m : ℤ) :
    1 / (1 + n * √5) ≤ |(n : ℝ) * (2 - φ) - m| := by
  have hq : ((n : ℤ)) ≠ 0 := by exact_mod_cast hn.ne'
  have := golden_far (p := 2 * n - m) hq
  have e : (n : ℝ) * (2 - φ) - m = -((n : ℝ) * φ - ((2 * n - m : ℤ) : ℝ)) := by push_cast; ring
  rw [e, abs_neg]
  simpa using this

end OWRV.GoldenApprox
