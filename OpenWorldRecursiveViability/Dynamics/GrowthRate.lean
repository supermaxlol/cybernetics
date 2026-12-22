/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# The long-run growth rate of a linear process is its spectral radius (N3)

For an element `a` of a complex Banach algebra (for example a square matrix, or a bounded
operator on a Hilbert space):

* `growth_rate`: `‖aⁿ‖^{1/n} → ρ(a)` (Gelfand's formula, taken from Mathlib).
* `eventually_rate_lt`: if `ρ(a) < r` then eventually `‖aⁿ‖^{1/n} < r`, so `‖aⁿ‖ < rⁿ`
  from some point on: the spectral radius alone sets the exponential rate.

So "the leading eigenvalue sets the growth rate" (a population projection matrix, a linear
reaction network, a linearised map) is exact for linear models. Statements about the algebra.
-/

namespace OWRV.GrowthRate

open Filter Topology
open scoped ENNReal NNReal

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- **Gelfand: the growth rate is the spectral radius.** -/
theorem growth_rate (a : A) :
    Tendsto (fun n : ℕ => (‖a ^ n‖₊ : ℝ≥0∞) ^ (1 / n : ℝ)) atTop (𝓝 (spectralRadius ℂ a)) :=
  spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius a

/-- **Any rate above the spectral radius is eventually beaten.** -/
theorem eventually_rate_lt (a : A) {r : ℝ≥0∞} (h : spectralRadius ℂ a < r) :
    ∀ᶠ n : ℕ in atTop, (‖a ^ n‖₊ : ℝ≥0∞) ^ (1 / n : ℝ) < r :=
  (growth_rate a).eventually (gt_mem_nhds h)

end OWRV.GrowthRate
