/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Classical.GoldenApprox

/-!
# The golden bound is sharp (N9, sharpness)

`GoldenApprox.golden_far` gives `|q| · |qφ − p| ≳ 1/√5` for all integers `p, q ≠ 0`. Fibonacci
numbers show that the constant `1/√5` cannot be improved.

* `fib_err`: `F(n+1) − φ F(n) = ψⁿ` (Binet).
* `fib_prod`: `F(n) · (F(n+1) − φ F(n)) = ((−1)ⁿ − ψ²ⁿ)/√5`.
* `fib_sharp`: `F(n) · |F(n) φ − F(n+1)| ≤ (1 + ψ²ⁿ)/√5`.
* `fib_tendsto`: `F(n) · |F(n) φ − F(n+1)| → 1/√5`.

For leaves: the `F(n)`-th leaf comes within about `1/(√5 F(n))` of a turn of alignment, which is
the order of the lower bound `1/(1 + n√5)` in `GoldenApprox.leaf_far`. Whether this makes the
golden angle optimal for packing is not proved here. Hurwitz's theorem for all irrationals is in
`Hurwitz`. Statements about numbers.
-/

namespace OWRV.GoldenSharp

open Real Filter Topology
open scoped goldenRatio

theorem fib_err (n : ℕ) : (Nat.fib (n + 1) : ℝ) - φ * Nat.fib n = ψ ^ n := by
  have hs : (√5 : ℝ) ≠ 0 := by positivity
  have key : (φ ^ (n + 1) - ψ ^ (n + 1)) - φ * (φ ^ n - ψ ^ n) = ψ ^ n * √5 := by
    rw [← goldenRatio_sub_goldenConj]; ring
  rw [coe_fib_eq, coe_fib_eq]
  calc (φ ^ (n + 1) - ψ ^ (n + 1)) / √5 - φ * ((φ ^ n - ψ ^ n) / √5)
      = ((φ ^ (n + 1) - ψ ^ (n + 1)) - φ * (φ ^ n - ψ ^ n)) / √5 := by ring
    _ = ψ ^ n := by rw [key, mul_div_cancel_right₀ _ hs]

theorem fib_prod (n : ℕ) :
    (Nat.fib n : ℝ) * (Nat.fib (n + 1) - φ * Nat.fib n) = ((-1) ^ n - ψ ^ (2 * n)) / √5 := by
  have h1 : φ ^ n * ψ ^ n = (-1) ^ n := by rw [← mul_pow, goldenRatio_mul_goldenConj]
  rw [fib_err, coe_fib_eq, ← h1]
  ring

theorem fib_abs (n : ℕ) :
    (Nat.fib n : ℝ) * |Nat.fib n * φ - Nat.fib (n + 1)| = |(-1) ^ n - ψ ^ (2 * n)| / √5 := by
  have hs : (0 : ℝ) < √5 := by positivity
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.fib n)), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.fib n))]
  have e : (Nat.fib n : ℝ) * (Nat.fib n * φ - Nat.fib (n + 1))
      = -((Nat.fib n : ℝ) * (Nat.fib (n + 1) - φ * Nat.fib n)) := by ring
  rw [e, abs_neg, fib_prod, abs_div, abs_of_pos hs]

theorem psi_sq_lt : ψ ^ 2 < 1 := by
  nlinarith [neg_one_lt_goldenConj, goldenConj_neg]

theorem psi_pow_bounds (n : ℕ) : 0 ≤ ψ ^ (2 * n) ∧ ψ ^ (2 * n) ≤ 1 := by
  rw [pow_mul]
  exact ⟨pow_nonneg (sq_nonneg _) n, pow_le_one₀ (sq_nonneg _) psi_sq_lt.le⟩

theorem abs_bounds (n : ℕ) :
    1 - ψ ^ (2 * n) ≤ |(-1) ^ n - ψ ^ (2 * n)| ∧ |(-1) ^ n - ψ ^ (2 * n)| ≤ 1 + ψ ^ (2 * n) := by
  obtain ⟨h0, h1⟩ := psi_pow_bounds n
  rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h]
  · exact ⟨le_abs.2 (Or.inl (le_refl _)), abs_le.2 ⟨by linarith, by linarith⟩⟩
  · exact ⟨le_abs.2 (Or.inr (by linarith)), abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **Fibonacci denominators come within `(1 + ψ²ⁿ)/√5`.** -/
theorem fib_sharp (n : ℕ) :
    (Nat.fib n : ℝ) * |Nat.fib n * φ - Nat.fib (n + 1)| ≤ (1 + ψ ^ (2 * n)) / √5 := by
  rw [fib_abs]
  exact div_le_div_of_nonneg_right (abs_bounds n).2 (by positivity)

/-- **The constant `1/√5` is attained in the limit.** -/
theorem fib_tendsto :
    Tendsto (fun n : ℕ => (Nat.fib n : ℝ) * |Nat.fib n * φ - Nat.fib (n + 1)|) atTop
      (𝓝 (1 / √5)) := by
  have hp : Tendsto (fun n : ℕ => ψ ^ (2 * n)) atTop (𝓝 0) := by
    simp only [pow_mul]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) psi_sq_lt
  have hlo : Tendsto (fun n : ℕ => (1 - ψ ^ (2 * n)) / √5) atTop (𝓝 (1 / √5)) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hp).div_const (√5)
    rwa [sub_zero] at this
  have hhi : Tendsto (fun n : ℕ => (1 + ψ ^ (2 * n)) / √5) atTop (𝓝 (1 / √5)) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).add hp).div_const (√5)
    rwa [add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun n => ?_) (fun n => ?_)
  · rw [fib_abs]; exact div_le_div_of_nonneg_right (abs_bounds n).1 (by positivity)
  · exact fib_sharp n

end OWRV.GoldenSharp
