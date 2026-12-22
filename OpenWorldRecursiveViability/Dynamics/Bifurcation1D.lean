/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Normal forms of the basic one-dimensional bifurcations (N4)

* Saddle-node, `x' = μ + x²`: equilibria exist iff `μ ≤ 0` (`sn_exists_iff`); for `μ < 0` they
  are `±√(−μ)`, the lower one stable (slope `< 0`) and the upper one unstable (slope `> 0`).
* Pitchfork, `x' = μ x − x³`: for `μ > 0` the equilibria are `0` and `±√μ` (`pf_eq_iff`); `0`
  has slope `μ > 0` (unstable) and `±√μ` have slope `−2μ < 0` (stable). For `μ ≤ 0`, `0` is the
  only equilibrium.
* Logistic map `f x = r x (1 − x)`: for `r > 3` the points `(r + 1 ± √((r−3)(r+1)))/(2r)` are
  swapped by `f`, and they are distinct: a genuine period-2 orbit (`logistic_two_cycle`).

Statements about the model equations; no claim that a given natural system sits at one.
-/

namespace OWRV.Bifurcation1D

open Real

/-! ### Saddle-node -/

theorem sn_exists_iff (μ : ℝ) : (∃ x : ℝ, μ + x ^ 2 = 0) ↔ μ ≤ 0 := by
  constructor
  · rintro ⟨x, h⟩; nlinarith [sq_nonneg x]
  · intro h
    exact ⟨√(-μ), by rw [sq_sqrt (by linarith)]; ring⟩

theorem sn_lower_stable {μ : ℝ} (h : μ < 0) : 2 * (-√(-μ)) < 0 := by
  have := sqrt_pos.2 (by linarith : 0 < -μ); linarith

theorem sn_upper_unstable {μ : ℝ} (h : μ < 0) : 0 < 2 * √(-μ) := by
  have := sqrt_pos.2 (by linarith : 0 < -μ); linarith

/-! ### Pitchfork -/

theorem pf_eq_iff {μ : ℝ} (h : 0 < μ) (x : ℝ) :
    μ * x - x ^ 3 = 0 ↔ x = 0 ∨ x = √μ ∨ x = -√μ := by
  have hs : √μ ^ 2 = μ := sq_sqrt h.le
  constructor
  · intro e
    have : x * (x - √μ) * (x + √μ) = 0 := by linear_combination -e - x * hs
    rcases mul_eq_zero.1 this with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl)
    · ring
    · linear_combination (-√μ) * hs
    · linear_combination √μ * hs

theorem pf_only_zero {μ : ℝ} (h : μ ≤ 0) {x : ℝ} (e : μ * x - x ^ 3 = 0) : x = 0 := by
  have : x * (μ - x ^ 2) = 0 := by linarith [e]
  rcases mul_eq_zero.1 this with h1 | h1
  · exact h1
  · nlinarith [sq_nonneg x]

theorem pf_branch_stable {μ : ℝ} (h : 0 < μ) : μ - 3 * √μ ^ 2 = -2 * μ := by
  rw [sq_sqrt h.le]; ring

/-! ### Logistic period doubling -/

/-- **The logistic map has a genuine 2-cycle for `r > 3`.** -/
theorem logistic_two_cycle {r : ℝ} (hr : 3 < r) :
    let s := √((r - 3) * (r + 1))
    let a := (r + 1 + s) / (2 * r)
    let b := (r + 1 - s) / (2 * r)
    r * a * (1 - a) = b ∧ r * b * (1 - b) = a ∧ a ≠ b := by
  intro s a b
  have hr0 : r ≠ 0 := by linarith
  have hs : s ^ 2 = (r - 3) * (r + 1) := sq_sqrt (by nlinarith)
  have hspos : 0 < s := sqrt_pos.2 (by nlinarith)
  refine ⟨?_, ?_, ?_⟩
  · simp only [a, b]
    field_simp
    linear_combination -hs
  · simp only [a, b]
    field_simp
    linear_combination -hs
  · simp only [a, b]
    intro h
    field_simp at h
    linarith

end OWRV.Bifurcation1D
