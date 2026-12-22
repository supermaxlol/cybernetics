/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# The Hopf normal form: a stable circle of radius `√μ` (N5)

`x' = μx − ωy − x(x² + y²)`, `y' = ωx + μy − y(x² + y²)`.

* `eigen`: the linear part has eigenvalues `μ ± iω`; at `μ = 0` they cross the imaginary axis.
* `radial_identity`: `x x' + y y' = ρ(μ − ρ)` with `ρ = x² + y²`, so `ρ' = 2ρ(μ − ρ)`.
* For `μ > 0`: the circle `ρ = μ` is invariant (`circle_invariant`), orbits inside it move
  outward (`inside_grows`) and orbits outside move inward (`outside_shrinks`): a stable limit
  cycle of radius `√μ`.
* For `μ ≤ 0`: every non-zero state moves inward (`no_cycle`); there is no cycle.

Statements about the normal form, not about any given oscillator.
-/

namespace OWRV.HopfLinear

open Complex

theorem eigen (μ ω : ℝ) : ((μ : ℂ) + ω * I - μ) ^ 2 + (ω : ℂ) ^ 2 = 0 := by
  linear_combination (ω : ℂ) ^ 2 * I_sq

/-- Rate of change of `(x² + y²)/2` along the flow. -/
def radial (μ ω x y : ℝ) : ℝ :=
  x * (μ * x - ω * y - x * (x ^ 2 + y ^ 2)) + y * (ω * x + μ * y - y * (x ^ 2 + y ^ 2))

theorem radial_identity (μ ω x y : ℝ) :
    radial μ ω x y = (x ^ 2 + y ^ 2) * (μ - (x ^ 2 + y ^ 2)) := by
  unfold radial; ring

theorem circle_invariant {μ ω x y : ℝ} (h : x ^ 2 + y ^ 2 = μ) : radial μ ω x y = 0 := by
  rw [radial_identity, h, sub_self, mul_zero]

theorem inside_grows {μ ω x y : ℝ} (h0 : 0 < x ^ 2 + y ^ 2) (h : x ^ 2 + y ^ 2 < μ) :
    0 < radial μ ω x y := by
  rw [radial_identity]; exact mul_pos h0 (by linarith)

theorem outside_shrinks {μ ω x y : ℝ} (h : μ < x ^ 2 + y ^ 2) (h0 : 0 < x ^ 2 + y ^ 2) :
    radial μ ω x y < 0 := by
  rw [radial_identity]; exact mul_neg_of_pos_of_neg h0 (by linarith)

/-- **No cycle below the bifurcation.** -/
theorem no_cycle {μ ω x y : ℝ} (hμ : μ ≤ 0) (h0 : 0 < x ^ 2 + y ^ 2) : radial μ ω x y < 0 :=
  outside_shrinks (by linarith) h0

end OWRV.HopfLinear
