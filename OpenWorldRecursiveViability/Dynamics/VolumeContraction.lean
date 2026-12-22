/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Volume contraction under a linear map (N2)

`E` a finite-dimensional real space with an additive Haar measure `μ` (Lebesgue measure on
`ℝⁿ`, for example). `A : E →ₗ E` a linear step map.

* `image_pow`: `μ (Aᵏ '' s) = |det A|ᵏ · μ s` (Liouville for discrete linear maps).
* `volume_shrinks`: if `|det A| < 1` (a dissipative step), every finite-volume set is squeezed
  towards volume `0`.
* `volume_preserved`: if `|det A| = 1` (a conservative step), volumes never change.
* `invariant_null`: a finite-volume set that a dissipative map carries onto itself has volume `0`.
  An attractor of a dissipative linear system takes up no volume.

Linear maps only here; the nonlinear (Jacobian-determinant) version is in `JacobianContraction`.
Statements about the model.
-/

namespace OWRV.VolumeContraction

open MeasureTheory Filter Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem image_pow (A : E →ₗ[ℝ] E) (s : Set E) (k : ℕ) :
    μ ((A ^ k) '' s) = ENNReal.ofReal |LinearMap.det A| ^ k * μ s := by
  rw [Measure.addHaar_image_linearMap, map_pow, abs_pow, ENNReal.ofReal_pow (abs_nonneg _)]

/-- **Dissipative steps squeeze volume to zero.** -/
theorem volume_shrinks {A : E →ₗ[ℝ] E} (hA : |LinearMap.det A| < 1) {s : Set E} (hs : μ s ≠ ∞) :
    Tendsto (fun k : ℕ => μ ((A ^ k) '' s)) atTop (𝓝 0) := by
  simp_rw [image_pow]
  have h1 : ENNReal.ofReal |LinearMap.det A| < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hA
  simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h1) (Or.inr hs)

/-- **Conservative steps preserve volume.** -/
theorem volume_preserved {A : E →ₗ[ℝ] E} (hA : |LinearMap.det A| = 1) (s : Set E) (k : ℕ) :
    μ ((A ^ k) '' s) = μ s := by
  rw [image_pow, hA, ENNReal.ofReal_one, one_pow, one_mul]

theorem image_pow_of_invariant {A : E →ₗ[ℝ] E} {s : Set E} (h : A '' s = s) (k : ℕ) :
    (A ^ k) '' s = s := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_eq_comp, LinearMap.coe_comp, Set.image_comp, h, ih]

/-- **An invariant set of a dissipative map has no volume.** -/
theorem invariant_null {A : E →ₗ[ℝ] E} (hA : |LinearMap.det A| < 1) {s : Set E} (hs : μ s ≠ ∞)
    (h : A '' s = s) : μ s = 0 := by
  have := volume_shrinks μ hA hs
  simp_rw [image_pow_of_invariant h] at this
  exact tendsto_nhds_unique tendsto_const_nhds this

end OWRV.VolumeContraction
