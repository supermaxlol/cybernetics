/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Volume contraction for nonlinear maps: the Jacobian bound (N2, nonlinear part)

`E` a finite-dimensional real space with an additive Haar measure `μ`. `f : E → E` has
derivative `f' x` at each point of a measurable set `s`.

* `image_le`: if `|det f'(x)| ≤ c` on `s`, then `μ (f '' s) ≤ c · μ s`. No injectivity needed.
  (Change of variables, from Mathlib.)
* `invariant_null`: if moreover `c < 1`, `μ s < ∞` and `f` maps `s` onto itself, then
  `μ s = 0`. A dissipative map (Jacobian determinant below one in absolute value) has no
  invariant set of positive finite volume: its attractors take up no volume.

This is the discrete-time Liouville statement in the nonlinear case. The flow version
(`d/dt log vol = div v`) is not proved; for linear flows see `Liouville`. Statements about the model.
-/

namespace OWRV.JacobianContraction

open MeasureTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Volume grows at most by the Jacobian bound.** -/
theorem image_le {f : E → E} {f' : E → E →L[ℝ] E} {s : Set E} (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) {c : ℝ}
    (hc : ∀ x ∈ s, |(f' x).det| ≤ c) : μ (f '' s) ≤ ENNReal.ofReal c * μ s := by
  refine (addHaar_image_le_lintegral_abs_det_fderiv μ hs hf').trans ?_
  rw [← setLIntegral_const]
  exact setLIntegral_mono' hs fun x hx => ENNReal.ofReal_le_ofReal (hc x hx)

/-- **Invariant sets of a dissipative map have zero volume.** -/
theorem invariant_null {f : E → E} {f' : E → E →L[ℝ] E} {s : Set E} (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) {c : ℝ} (hc1 : c < 1)
    (hc : ∀ x ∈ s, |(f' x).det| ≤ c) (hfin : μ s ≠ ∞) (hinv : f '' s = s) : μ s = 0 := by
  have h := image_le μ hs hf' hc
  rw [hinv] at h
  by_contra h0
  have hlt : ENNReal.ofReal c < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hc1
  have : ENNReal.ofReal c * μ s < 1 * μ s := (ENNReal.mul_lt_mul_iff_left h0 hfin).2 hlt
  rw [one_mul] at this
  exact absurd h (not_le.2 this)

end OWRV.JacobianContraction
