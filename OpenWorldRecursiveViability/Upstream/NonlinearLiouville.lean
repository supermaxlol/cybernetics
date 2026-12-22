/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Analysis/ODE/LiouvilleVolume.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Dynamics.Flow
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.Maps.Proper.Basic
import OpenWorldRecursiveViability.Upstream.TauIntegralCurveGlobalFlow

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.CocompactMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import OpenWorldRecursiveViability.Upstream.TauDetBasic
import OpenWorldRecursiveViability.Upstream.TauFlowOfLipschitz
import OpenWorldRecursiveViability.Upstream.TauFlowVariational
import OpenWorldRecursiveViability.Upstream.TauIntegralCurveBasic

/-!
# Liouville's Theorem and Volume Preservation for Divergence-Free Flows

This module establishes Liouville's theorem for `C¹` flows on finite-dimensional real normed
spaces, together with completeness from proper first integrals, invariant-set restriction of
measure-preserving flows, and concrete planar examples.

1. **Normed-space manifold bridge and completeness from proper first integrals**:
   A `C^n` map `v : E → E` defines a `C^n` tangent bundle section on the self-modelled normed
   space `E` (`ODE.contMDiff_tangentBundle_of_contDiff`). When `v` is `C¹` on a real Banach space
   and admits a proper Fréchet-differentiable first integral `G : E → ℝ` with `DG(x)(v(x)) = 0`,
   every maximal integral curve stays in a compact fibre of `G`, yielding completeness
   (`ODE.isCompleteVectorField_of_proper_firstIntegral`), and the resulting `TauCeti.globalFlow`
   solves the classical ODE `d/dt Φ(t, x) = v(Φ(t, x))` everywhere
   (`ODE.hasDerivAt_globalFlow_normedSpace`).
2. **Liouville's differential equation and Jacobian determinant identity**:
   For any `C¹` vector field `v` on a finite-dimensional real normed space `E` and any continuous
   flow `Φ : Flow ℝ E` whose orbits solve `v`, local compact-support bump truncation reduces `Φ`
   on bounded spacetime cylinders to the globally Lipschitz flow `TauCeti.flowOfLipschitz`.
   Combining the variational equation with Jacobi's determinant derivative formula yields the
   classical Liouville equation
   `d/dt det(DΦ_t(x)) = tr(Dv(Φ_t(x))) · det(DΦ_t(x))` (`ODE.hasDerivAt_det_fderiv_flow`). In
   particular, if `tr(Dv) = 0` everywhere, then `Φ_t` is differentiable everywhere with unit
   Jacobian determinant (`ODE.det_fderiv_flow_eq_one`).
3. **Liouville volume preservation and invariant-set restriction**:
   By the Haar change-of-variables formula
   (`MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image`), every flow solving a
   divergence-free `C¹` vector field preserves every additive Haar measure
   (`ODE.measurePreserving_flow_of_trace_fderiv_eq_zero`), in particular `TauCeti.globalFlow`
   (`ODE.measurePreserving_globalFlow_of_trace_fderiv_eq_zero`) and Lebesgue volume on `Fin n → ℝ`
   expressed via coordinate partial derivatives
   (`ODE.measurePreserving_flow_pi_of_divergence_eq_zero`). For any measure-preserving flow,
   restricting the measure to a measurable flow-invariant set preserves the restricted measure
   (`ODE.measurePreserving_flow_restrict_of_invariant`).
4. **Planar examples**:
   The planar harmonic oscillator `v(x) = (-x₁, x₀)` on `Fin 2 → ℝ` is divergence-free with proper
   first integral `x₀² + x₁²`, so its complete global flow preserves 2D Lebesgue measure
   (`ODE.measurePreserving_planarRotation_volume`). Conversely, the radial dilation vector field
   `v(x) = x` on `Fin 2 → ℝ` has positive divergence `2`, and its global flow `Φ_t(x) = e^t x`
   does not preserve 2D Lebesgue measure at `t = 1`
   (`ODE.not_measurePreserving_scalingFlow_volume`).

## Main declarations

- `ODE.contMDiff_tangentBundle_of_contDiff`: `C^n` vector fields on `E` yield `C^n` tangent
  bundle sections for the self-model `𝓘(ℝ, E)`.
- `ODE.isCompleteVectorField_of_proper_firstIntegral`: completeness of a `C¹` vector field on a
  real Banach space admitting a proper differentiable first integral.
- `ODE.hasDerivAt_globalFlow_normedSpace`: classical derivative equation for `TauCeti.globalFlow`
  on a real Banach space.
- `ODE.hasDerivAt_det_fderiv_flow`: Liouville's differential equation for the Jacobian
  determinant of a flow solving a `C¹` vector field on a finite-dimensional real normed space.
- `ODE.det_fderiv_flow_eq_one`: unit Jacobian determinant for flows of divergence-free `C¹` vector
  fields.
- `ODE.measurePreserving_flow_of_trace_fderiv_eq_zero`: Liouville's theorem for additive Haar
  measures on a finite-dimensional real normed space.
- `ODE.measurePreserving_globalFlow_of_trace_fderiv_eq_zero`: Liouville's theorem specialized to
  `TauCeti.globalFlow`.
- `ODE.measurePreserving_flow_pi_of_divergence_eq_zero`: coordinate-form Liouville theorem on
  `Fin n → ℝ` with Lebesgue measure.
- `ODE.measurePreserving_flow_restrict_of_invariant`: restriction of a measure-preserving flow to
  a measurable invariant set.
- `ODE.measurePreserving_planarRotation_volume`: volume preservation for the planar harmonic
  oscillator on `Fin 2 → ℝ`.
- `ODE.not_measurePreserving_scalingFlow_volume`: failure of volume preservation for radial
  dilation on `Fin 2 → ℝ`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Manifold NNReal

namespace ODE

/-! ### 1. Normed-Space Manifold Bridge and Completeness -/

section Completeness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A `C^n` map `v : E → E` defines a `C^n` section of the tangent bundle of `E` equipped with its
self-model `𝓘(ℝ, E)`. -/
theorem contMDiff_tangentBundle_of_contDiff {v : E → E} {n : ℕ∞ω} (hv : ContDiff ℝ n v) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent n
      (fun x : E ↦ (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
  contMDiff_vectorSpace_iff_contDiff.mpr hv

/-- A `C¹` vector field on a real Banach space admitting a proper Fréchet-differentiable first
integral `G : E → ℝ` with `DG(x)(v(x)) = 0` everywhere is complete. -/
theorem isCompleteVectorField_of_proper_firstIntegral [CompleteSpace E] {v : E → E}
    (hv : ContDiff ℝ 1 v) {G : E → ℝ} (hG_proper : IsProperMap G)
    (hG_diff : Differentiable ℝ G) (hGv : ∀ x, fderiv ℝ G x (v x) = 0) :
    TauCeti.IsCompleteVectorField (I := 𝓘(ℝ, E)) v := by
  have hvm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun x : E ↦ (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_tangentBundle_of_contDiff hv
  refine TauCeti.isCompleteVectorField_of_isProperMap hvm hG_proper fun x t ht ↦ ?_
  set J := maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) v x
  set γ := maximalIntegralCurve (I := 𝓘(ℝ, E)) v x
  have hJ_open : IsOpen J := isOpen_maximalIntegralCurveInterval
  have hJ_pre : IsPreconnected J := isPreconnected_maximalIntegralCurveInterval
  have h0 : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval_of_mem ht
  have hγ_int : IsIntegralCurveOn γ (fun _ y ↦ v y) J :=
    TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp
      (isMIntegralCurveOn_maximalIntegralCurve hvm)
  have hderiv : ∀ s ∈ J, HasDerivAt (G ∘ γ) 0 s := by
    intro s hs
    have hγs : HasDerivAt γ (v (γ s)) s :=
      (hγ_int s hs).hasDerivAt (hJ_open.mem_nhds hs)
    have hcomp := (hG_diff (γ s)).hasFDerivAt.comp_hasDerivAt s hγs
    simpa only [hGv (γ s)] using hcomp
  have hconst : (G ∘ γ) t = (G ∘ γ) 0 := hJ_open.is_const_of_deriv_eq_zero hJ_pre
    (fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hderiv s hs).deriv) ht h0
  change G (γ t) = G (γ 0) at hconst
  rw [hconst]
  exact congrArg G maximalIntegralCurve_zero

/-- On a real Banach space, the orbits of `TauCeti.globalFlow` solve the classical autonomous
ordinary differential equation `d/dt Φ(t, x) = v(Φ(t, x))` for all `x` and `t`. -/
theorem hasDerivAt_globalFlow_normedSpace [CompleteSpace E] {v : E → E}
    (hv : ContDiff ℝ 1 v) (hcomplete : TauCeti.IsCompleteVectorField (I := 𝓘(ℝ, E)) v)
    (x : E) (t : ℝ) :
    HasDerivAt
      (fun s ↦ TauCeti.globalFlow (I := 𝓘(ℝ, E)) v
        (contMDiff_tangentBundle_of_contDiff hv) hcomplete s x)
      (v (TauCeti.globalFlow (I := 𝓘(ℝ, E)) v
        (contMDiff_tangentBundle_of_contDiff hv) hcomplete t x)) t := by
  have hint := TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp
    ((TauCeti.isMIntegralCurve_globalFlow (I := 𝓘(ℝ, E))
      (contMDiff_tangentBundle_of_contDiff hv) hcomplete x).isMIntegralCurveOn univ)
  exact (hint t (mem_univ t)).hasDerivAt univ_mem

end Completeness

/-! ### 2. Local Compact-Support Cutoff and Liouville's Equation -/

section LiouvilleODE

open scoped Matrix.Norms.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A `C¹` vector field with compact support on a real normed space is globally Lipschitz. -/
private theorem exists_lipschitzWith_of_contDiff_hasCompactSupport {w : E → E}
    (hw : ContDiff ℝ 1 w) (hsupp : HasCompactSupport w) :
    ∃ K : ℝ≥0, LipschitzWith K w := by
  have hcont : Continuous (fun y ↦ fderiv ℝ w y) := hw.continuous_fderiv one_ne_zero
  have htsupp_comp : IsCompact (tsupport w) := hsupp
  obtain ⟨C, hC⟩ := htsupp_comp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨Real.toNNReal (max C 0), lipschitzWith_of_nnnorm_fderiv_le
    (hw.differentiable one_ne_zero) fun y ↦ ?_⟩
  change ‖fderiv ℝ w y‖ ≤ (Real.toNNReal (max C 0) : ℝ)
  rw [Real.coe_toNNReal _ (le_max_right C 0)]
  by_cases hy : y ∈ tsupport w
  · exact (hC y hy).trans (le_max_left C 0)
  · have hev : w =ᶠ[𝓝 y] fun _ ↦ (0 : E) := by
      have hopen : (tsupport w)ᶜ ∈ 𝓝 y := (isClosed_tsupport w).isOpen_compl.mem_nhds hy
      filter_upwards [hopen] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hf0 : fderiv ℝ w y = 0 := by
      rw [hev.fderiv_eq]
      exact congrFun (fderiv_const (𝕜 := ℝ) (E := E) (0 : E)) y
    simp [hf0]

/-- Locally around any basepoint `x₀` and time horizon `T > 0`, a continuous flow solving a `C¹`
vector field `v` agrees on `[-T, T] × B(x₀, 1)` with `TauCeti.flowOfLipschitz w hw` for a
globally Lipschitz `C¹` compact-support cutoff `w` that agrees with `v` on a neighbourhood of the
compact image `Φ([-T, T] × closedBall x₀ 1)`. -/
private theorem exists_cutoff_flowOfLipschitz {v : E → E} (hv : ContDiff ℝ 1 v)
    (Φ : Flow ℝ E) (hΦ_deriv : ∀ x t, HasDerivAt (fun s ↦ Φ s x) (v (Φ t x)) t)
    (x₀ : E) {T : ℝ} (hT : 0 < T) :
    ∃ (w : E → E) (K : ℝ≥0) (hw_lip : LipschitzWith K w),
      ContDiff ℝ 1 w ∧
      (∀ s ∈ Icc (-T) T, ∀ x ∈ ball x₀ 1,
        Φ s x = TauCeti.flowOfLipschitz w hw_lip s x) ∧
      (∀ s ∈ Icc (-T) T, w =ᶠ[𝓝 (Φ s x₀)] v) := by
  have hcomp : IsCompact (Icc (-T) T ×ˢ closedBall x₀ 1) :=
    isCompact_Icc.prod (isCompact_closedBall x₀ 1)
  have himg_comp : IsCompact ((Function.uncurry Φ) '' (Icc (-T) T ×ˢ closedBall x₀ 1)) :=
    hcomp.image Φ.cont'
  obtain ⟨R₀, hR₀⟩ := himg_comp.isBounded.subset_ball (0 : E)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hmem_ball : ∀ s ∈ Icc (-T) T, ∀ x ∈ closedBall x₀ 1, Φ s x ∈ ball (0 : E) R := by
    intro s hs x hx
    have h1 : Φ s x ∈ ball (0 : E) R₀ := hR₀ ⟨(s, x), ⟨hs, hx⟩, rfl⟩
    exact Metric.ball_subset_ball (le_max_left R₀ 1) h1
  let χ : ContDiffBump (0 : E) :=
    { rIn := R
      rOut := R + 1
      rIn_pos := hR_pos
      rIn_lt_rOut := lt_add_one R }
  let w : E → E := fun y ↦ χ y • v y
  have hw_c1 : ContDiff ℝ 1 w := χ.contDiff.smul hv
  have hw_supp : HasCompactSupport w := χ.hasCompactSupport.smul_right
  obtain ⟨K, hw_lip⟩ := exists_lipschitzWith_of_contDiff_hasCompactSupport hw_c1 hw_supp
  refine ⟨w, K, hw_lip, hw_c1, ?_, ?_⟩
  · intro s hs x hx
    have hint : IsIntegralCurveOn (fun τ ↦ Φ τ x) (fun _ y ↦ w y) (Icc (-T) T) := by
      intro τ hτ
      have hball : Φ τ x ∈ ball (0 : E) R := hmem_ball τ hτ x (ball_subset_closedBall hx)
      have hχ1 : χ (Φ τ x) = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hball)
      have hw_eq : w (Φ τ x) = v (Φ τ x) := by simp [w, hχ1]
      dsimp only
      rw [hw_eq]
      exact (hΦ_deriv x τ).hasDerivWithinAt
    have hsub : uIcc 0 s ⊆ Icc (-T) T := by
      have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, by linarith⟩
      exact ordConnected_Icc.uIcc_subset h0 hs
    have heq := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hw_lip hint hsub
    simpa only [Φ.map_zero_apply] using heq
  · intro s hs
    have hball : Φ s x₀ ∈ ball (0 : E) R :=
      hmem_ball s hs x₀ (mem_closedBall_self zero_le_one)
    filter_upwards [isOpen_ball.mem_nhds hball] with y hy
    have hχ1 : χ y = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hy)
    simp [w, hχ1]

/-- Matrix-level Liouville derivative: if `A : ℝ → Matrix n n ℝ` satisfies `A'(t) = B * A(t)`
with `A(t)` invertible, then `(det ∘ A)'(t) = trace(B) * det(A(t))`. -/
private theorem hasDerivAt_det_matrix_of_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {B : Matrix n n ℝ} {t : ℝ}
    (hA : HasDerivAt A (B * A t) t) (hinv : IsUnit (A t).det) :
    HasDerivAt (fun s ↦ (A s).det) (Matrix.trace B * (A t).det) t := by
  have hdet := (Matrix.hasFDerivAt_det hinv).comp_hasDerivAt t hA
  refine hdet.congr_deriv ?_
  change (A t).det * Matrix.trace ((A t)⁻¹ * (B * A t)) = Matrix.trace B * (A t).det
  have hcyc : Matrix.trace ((A t)⁻¹ * (B * A t)) = Matrix.trace B := by
    rw [Matrix.trace_mul_cycle', ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hinv, Matrix.one_mul]
  rw [hcyc, mul_comm]

/-- **Liouville's differential equation for the Jacobian determinant of a flow.**
If `v : E → E` is `C¹` on a finite-dimensional real normed space `E` and `Φ : Flow ℝ E` solves
`d/ds Φ(s, x) = v(Φ(s, x))`, then for every `x : E` and `t : ℝ`, `Φ t` is differentiable at `x`
and `s ↦ (fderiv ℝ (Φ s) x).det` satisfies the scalar linear ODE
`d/ds (det DΦ_s(x)) = tr(Dv(Φ_s(x))) · det DΦ_s(x)` at `t`. -/
theorem hasDerivAt_det_fderiv_flow {v : E → E} (hv : ContDiff ℝ 1 v) (Φ : Flow ℝ E)
    (hΦ_deriv : ∀ x t, HasDerivAt (fun s ↦ Φ s x) (v (Φ t x)) t) (x : E) (t : ℝ) :
    DifferentiableAt ℝ (Φ t) x ∧
      HasDerivAt (fun s ↦ (fderiv ℝ (Φ s) x).det)
        (LinearMap.trace ℝ E (fderiv ℝ v (Φ t x)).toLinearMap *
          (fderiv ℝ (Φ t) x).det) t := by
  set T : ℝ := |t| + 1
  have hT : 0 < T := by positivity
  have ht_Ioo : t ∈ Ioo (-T) T := by
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le t]
    · linarith [le_abs_self t]
  have ht_Icc : t ∈ Icc (-T) T := Ioo_subset_Icc_self ht_Ioo
  obtain ⟨w, K, hw_lip, hw_c1, hΦ_eq, hw_ev⟩ :=
    exists_cutoff_flowOfLipschitz hv Φ hΦ_deriv x hT
  set ψ := TauCeti.flowOfLipschitz w hw_lip
  have hΦ_eq_ev : ∀ s ∈ Icc (-T) T, Φ s =ᶠ[𝓝 x] ψ s := by
    intro s hs
    filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with y hy
    exact hΦ_eq s hs y hy
  have hΦ_diff : ∀ s ∈ Icc (-T) T, DifferentiableAt ℝ (Φ s) x := fun s hs ↦
    (TauCeti.differentiable_flowOfLipschitz_apply hw_lip hw_c1 s x).congr_of_eventuallyEq
      (hΦ_eq_ev s hs)
  have hfderiv_eq : ∀ s ∈ Icc (-T) T, fderiv ℝ (Φ s) x = fderiv ℝ (ψ s) x :=
    fun s hs ↦ (hΦ_eq_ev s hs).fderiv_eq
  -- Set up matrix representation in a finite basis of `E`.
  let b := Module.finBasis ℝ E
  let M : (E →L[ℝ] E) →L[ℝ]
      Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    { (LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ) with
      cont := ((LinearMap.toMatrix b b).toLinearMap.comp
        (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional }
  have hM_apply : ∀ f : E →L[ℝ] E, M f = LinearMap.toMatrix b b f.toLinearMap := fun _ ↦ rfl
  have hM_comp : ∀ f g : E →L[ℝ] E, M (f.comp g) = M f * M g := fun f g ↦ by
    simp only [hM_apply]
    exact LinearMap.toMatrix_comp b b b f.toLinearMap g.toLinearMap
  have hM_det : ∀ f : E →L[ℝ] E, (M f).det = f.det := fun f ↦ by
    rw [hM_apply, LinearMap.det_toMatrix]
  -- Differentiability of `s ↦ M (fderiv ℝ (ψ s) x)` via the variational equation.
  have hvar := TauCeti.hasDerivAt_fderiv_flowOfLipschitz hw_lip hw_c1 x t
  have hA_deriv : HasDerivAt (fun s ↦ M (fderiv ℝ (ψ s) x))
      (M (fderiv ℝ w (ψ t x)) * M (fderiv ℝ (ψ t) x)) t := by
    have hcomp := M.hasFDerivAt.comp_hasDerivAt t hvar
    exact hcomp.congr_deriv (hM_comp _ _)
  have hψ_inv : (fderiv ℝ (ψ t) x).IsInvertible :=
    Flow.isInvertible_fderiv ψ
      (TauCeti.differentiable_flowOfLipschitz_apply hw_lip hw_c1 (-t) (ψ t x))
      (TauCeti.differentiable_flowOfLipschitz_apply hw_lip hw_c1 t x)
  have hA_unit : IsUnit (M (fderiv ℝ (ψ t) x)).det := by
    obtain ⟨e, he⟩ := hψ_inv
    refine IsUnit.of_mul_eq_one (M (e.symm : E →L[ℝ] E)).det ?_
    rw [← Matrix.det_mul, ← hM_comp, ← he]
    have hcomp_id : (e : E →L[ℝ] E).comp (e.symm : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
      ext y; simp
    rw [hcomp_id, hM_det]
    exact LinearMap.det_id
  have hdet_ψ : HasDerivAt (fun s ↦ (fderiv ℝ (ψ s) x).det)
      (Matrix.trace (M (fderiv ℝ w (ψ t x))) * (fderiv ℝ (ψ t) x).det) t := by
    simpa only [hM_det] using hasDerivAt_det_matrix_of_mul hA_deriv hA_unit
  have hΦt_eq : Φ t x = ψ t x := hΦ_eq t ht_Icc x (Metric.mem_ball_self zero_lt_one)
  have hfw_eq : fderiv ℝ w (ψ t x) = fderiv ℝ v (Φ t x) := by
    rw [← hΦt_eq]
    exact (hw_ev t ht_Icc).fderiv_eq
  have htr : Matrix.trace (M (fderiv ℝ w (ψ t x))) =
      LinearMap.trace ℝ E (fderiv ℝ v (Φ t x)).toLinearMap := by
    rw [hfw_eq, hM_apply, ← LinearMap.trace_eq_matrix_trace ℝ b]
  have hdet_ev : (fun s ↦ (fderiv ℝ (Φ s) x).det) =ᶠ[𝓝 t]
      (fun s ↦ (fderiv ℝ (ψ s) x).det) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht_Ioo] with s hs
    rw [hfderiv_eq s (Ioo_subset_Icc_self hs)]
  refine ⟨hΦ_diff t ht_Icc, ?_⟩
  have hdet_Φ := hdet_ψ.congr_of_eventuallyEq hdet_ev
  rw [htr, ← hfderiv_eq t ht_Icc] at hdet_Φ
  exact hdet_Φ

/-- **Unit Jacobian determinant for divergence-free flows.**
If `v : E → E` is `C¹` with zero trace (`tr(Dv(x)) = 0` for all `x`) on a finite-dimensional real
normed space `E`, and `Φ : Flow ℝ E` solves `v`, then for every `t : ℝ` and `x : E`, `Φ t` is
differentiable at `x` with `(fderiv ℝ (Φ t) x).det = 1`. -/
theorem det_fderiv_flow_eq_one {v : E → E} (hv : ContDiff ℝ 1 v) (Φ : Flow ℝ E)
    (hΦ_deriv : ∀ x t, HasDerivAt (fun s ↦ Φ s x) (v (Φ t x)) t)
    (hdiv : ∀ x, LinearMap.trace ℝ E (fderiv ℝ v x).toLinearMap = 0)
    (t : ℝ) (x : E) :
    DifferentiableAt ℝ (Φ t) x ∧ (fderiv ℝ (Φ t) x).det = 1 := by
  have h0 : ∀ s, HasDerivAt (fun τ ↦ (fderiv ℝ (Φ τ) x).det) 0 s := by
    intro s
    have h := (hasDerivAt_det_fderiv_flow hv Φ hΦ_deriv x s).2
    simpa only [hdiv (Φ s x), zero_mul] using h
  have hconst : (fderiv ℝ (Φ t) x).det = (fderiv ℝ (Φ 0) x).det :=
    is_const_of_deriv_eq_zero (fun s ↦ (h0 s).differentiableAt) (fun s ↦ (h0 s).deriv) t 0
  have hid : (fderiv ℝ (Φ 0) x).det = 1 := by
    rw [Φ.map_zero, fderiv_id]
    exact LinearMap.det_id
  exact ⟨(hasDerivAt_det_fderiv_flow hv Φ hΦ_deriv x t).1, hconst.trans hid⟩

end LiouvilleODE

/-! ### 3. Liouville's Theorem for Additive Haar Measures -/

section MeasurePreservation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Liouville's theorem for additive Haar measures.**
Every continuous flow `Φ : Flow ℝ E` solving a divergence-free `C¹` vector field `v : E → E` on a
finite-dimensional real normed space preserves every additive Haar measure `μ` on `E`. -/
theorem measurePreserving_flow_of_trace_fderiv_eq_zero {v : E → E} (hv : ContDiff ℝ 1 v)
    (Φ : Flow ℝ E) (hΦ_deriv : ∀ x t, HasDerivAt (fun s ↦ Φ s x) (v (Φ t x)) t)
    (hdiv : ∀ x, LinearMap.trace ℝ E (fderiv ℝ v x).toLinearMap = 0) (t : ℝ) :
    MeasurePreserving (Φ t) μ μ := by
  refine ⟨(Φ.continuous_toFun t).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (Φ.continuous_toFun t).measurable hs]
  have hpre : Φ t ⁻¹' s = Φ (-t) '' s := by
    simpa only [neg_neg] using (Φ.image_eq_preimage_symm (-t) s).symm
  rw [hpre]
  have hf' : ∀ x ∈ s, HasFDerivWithinAt (Φ (-t)) (fderiv ℝ (Φ (-t)) x) s x := fun x _ ↦
    (det_fderiv_flow_eq_one hv Φ hΦ_deriv hdiv (-t) x).1.hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (Φ (-t)) s := (Φ.toHomeomorph (-t)).injective.injOn
  have hjac := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image μ hs hf' hinj
  rw [← hjac]
  have hdet1 : ∀ x, ENNReal.ofReal |(fderiv ℝ (Φ (-t)) x).det| = 1 := fun x ↦ by
    rw [(det_fderiv_flow_eq_one hv Φ hΦ_deriv hdiv (-t) x).2]
    norm_num
  simp [hdet1]

/-- **Liouville's theorem for `TauCeti.globalFlow`.**
If `v : E → E` is a complete `C¹` divergence-free vector field on a finite-dimensional real normed
space `E`, then `TauCeti.globalFlow` preserves every additive Haar measure `μ` on `E`. -/
theorem measurePreserving_globalFlow_of_trace_fderiv_eq_zero {v : E → E} (hv : ContDiff ℝ 1 v)
    (hcomplete : TauCeti.IsCompleteVectorField (I := 𝓘(ℝ, E)) v)
    (hdiv : ∀ x, LinearMap.trace ℝ E (fderiv ℝ v x).toLinearMap = 0) (t : ℝ) :
    MeasurePreserving
      (TauCeti.globalFlow (I := 𝓘(ℝ, E)) v
        (contMDiff_tangentBundle_of_contDiff hv) hcomplete t) μ μ :=
  measurePreserving_flow_of_trace_fderiv_eq_zero hv _
    (hasDerivAt_globalFlow_normedSpace hv hcomplete) hdiv t

/-- **Coordinate-form Liouville theorem on `Fin n → ℝ`.**
If `v : (Fin n → ℝ) → (Fin n → ℝ)` is `C¹` with zero coordinate divergence
`∑ i, (Dv(x)(e_i))_i = 0`, then any continuous flow `Φ` solving `v` preserves `n`-dimensional
Lebesgue measure `volume`. -/
theorem measurePreserving_flow_pi_of_divergence_eq_zero {n : ℕ}
    {v : (Fin n → ℝ) → (Fin n → ℝ)} (hv : ContDiff ℝ 1 v) (Φ : Flow ℝ (Fin n → ℝ))
    (hΦ_deriv : ∀ x t, HasDerivAt (fun s ↦ Φ s x) (v (Φ t x)) t)
    (hdiv : ∀ x, ∑ i : Fin n, fderiv ℝ v x (Pi.single i 1) i = 0) (t : ℝ) :
    MeasurePreserving (Φ t) volume volume := by
  refine measurePreserving_flow_of_trace_fderiv_eq_zero hv Φ hΦ_deriv (fun x ↦ ?_) t
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n))]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr, ContinuousLinearMap.coe_coe]
  exact hdiv x

end MeasurePreservation

/-! ### 4. Restriction to Measurable Invariant Sets -/

section InvariantRestriction

/-- **Restriction of a measure-preserving flow to a measurable invariant set.**
If a continuous flow `Φ : Flow ℝ X` preserves a measure `μ` at every time and maps a measurable
set `K` into itself at every time (both forward and backward), then `Φ t` preserves the restricted
measure `μ.restrict K` for every `t : ℝ`. -/
theorem measurePreserving_flow_restrict_of_invariant {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {Φ : Flow ℝ X} {K : Set X}
    (hK : MeasurableSet K) (hinv : ∀ t : ℝ, MapsTo (Φ t) K K)
    (hmp : ∀ t : ℝ, MeasurePreserving (Φ t) μ μ) (t : ℝ) :
    MeasurePreserving (Φ t) (μ.restrict K) (μ.restrict K) := by
  have hpre : Φ t ⁻¹' K = K := by
    ext x
    constructor
    · intro hx
      have := hinv (-t) hx
      simpa only [← Φ.map_add, neg_add_cancel, Φ.map_zero_apply] using this
    · intro hx
      exact hinv t hx
  simpa only [hpre] using (hmp t).restrict_preimage hK

end InvariantRestriction

/-! ### 5. Planar Examples -/

section Examples

/-- The planar harmonic oscillator vector field `v(x) = (-x₁, x₀)` on `Fin 2 → ℝ`. -/
private def planarRotationField (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-x 1, x 0]

private theorem contDiff_planarRotationField : ContDiff ℝ 1 planarRotationField := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).neg
  · exact contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)

private theorem hasFDerivAt_planarRotationField (x : Fin 2 → ℝ) :
    HasFDerivAt planarRotationField
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        match i with
        | 0 => -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2))
        | 1 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)) x := by
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).hasFDerivAt.neg
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).hasFDerivAt

private theorem isProperMap_sq_sum_fin2 :
    IsProperMap (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2) := by
  have hcont : Continuous (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2) :=
    ((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)
  refine isProperMap_iff_tendsto_cocompact.mpr ⟨hcont, ?_⟩
  refine Filter.tendsto_cocompact_cocompact_of_norm fun ε ↦ ?_
  refine ⟨max 0 (Real.sqrt (max ε 0)), fun x hx ↦ ?_⟩
  have hmax : max 0 (Real.sqrt (max ε 0)) < ‖x‖ := hx
  have hsq_lt : max ε 0 < ‖x‖ ^ 2 := by
    have h1 : Real.sqrt (max ε 0) < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) hmax
    have h2 : (Real.sqrt (max ε 0)) ^ 2 < ‖x‖ ^ 2 := by nlinarith [Real.sqrt_nonneg (max ε 0)]
    rwa [Real.sq_sqrt (le_max_right ε 0)] at h2
  have hnorm_le : ‖x‖ ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 := by
    have hle : ‖x‖ ≤ max |x 0| |x 1| := by
      refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg (x 0)))).mpr fun i ↦ ?_
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    have h0 : |x 0| ^ 2 = x 0 ^ 2 := sq_abs (x 0)
    have h1 : |x 1| ^ 2 = x 1 ^ 2 := sq_abs (x 1)
    rcases le_total |x 0| |x 1| with h01 | h01
    · rw [max_eq_right h01] at hle
      nlinarith [sq_nonneg (x 0), abs_nonneg (x 1), norm_nonneg x]
    · rw [max_eq_left h01] at hle
      nlinarith [sq_nonneg (x 1), abs_nonneg (x 0), norm_nonneg x]
  have hpos : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
  rw [Real.norm_of_nonneg hpos]
  exact lt_of_le_of_lt (le_max_left ε 0) (lt_of_lt_of_le hsq_lt hnorm_le)

/-- **Planar harmonic oscillator.**
The vector field `v(x) = (-x₁, x₀)` on `Fin 2 → ℝ` is `C¹`, divergence-free, and admits the proper
first integral `x ↦ x₀² + x₁²`, so it is complete and its global flow preserves 2D Lebesgue
measure `volume`. -/
theorem measurePreserving_planarRotation_volume :
    ∃ (hv : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0]))
      (hcomplete : TauCeti.IsCompleteVectorField (I := 𝓘(ℝ, Fin 2 → ℝ))
        (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0])),
      ∀ t : ℝ, MeasurePreserving
        (TauCeti.globalFlow (I := 𝓘(ℝ, Fin 2 → ℝ))
          (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0])
          (contMDiff_tangentBundle_of_contDiff hv) hcomplete t)
        volume volume := by
  have hv : ContDiff ℝ 1 planarRotationField := contDiff_planarRotationField
  have hG_diff : Differentiable ℝ (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2) :=
    ((differentiable_apply 0).pow 2).add ((differentiable_apply 1).pow 2)
  have hGv : ∀ x : Fin 2 → ℝ,
      fderiv ℝ (fun y : Fin 2 → ℝ ↦ y 0 ^ 2 + y 1 ^ 2) x (planarRotationField x) = 0 := by
    intro x
    have hf0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2)
        (((2 : ℕ) • x 0 ^ (2 - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).hasFDerivAt.pow 2
    have hf1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1 ^ 2)
        (((2 : ℕ) • x 1 ^ (2 - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).hasFDerivAt.pow 2
    rw [(hf0.fun_add hf1).fderiv]
    simp [planarRotationField]
    ring
  have hcomplete : TauCeti.IsCompleteVectorField (I := 𝓘(ℝ, Fin 2 → ℝ)) planarRotationField :=
    isCompleteVectorField_of_proper_firstIntegral hv isProperMap_sq_sum_fin2 hG_diff hGv
  refine ⟨hv, hcomplete, fun t ↦ ?_⟩
  refine measurePreserving_flow_pi_of_divergence_eq_zero hv
    (TauCeti.globalFlow (I := 𝓘(ℝ, Fin 2 → ℝ)) planarRotationField
      (contMDiff_tangentBundle_of_contDiff hv) hcomplete)
    (hasDerivAt_globalFlow_normedSpace hv hcomplete) (fun x ↦ ?_) t
  rw [(hasFDerivAt_planarRotationField x).fderiv]
  simp [Fin.sum_univ_two]

/-- **Radial dilation counterexample on `Fin 2 → ℝ`.**
The radial dilation flow `Φ_t(x) = e^t • x` solves the `C¹` vector field `v(x) = x` of constant
positive divergence `2`, and fails to preserve 2D Lebesgue measure at `t = 1`. This shows that the
zero-divergence hypothesis in Liouville's theorem is necessary. -/
theorem not_measurePreserving_scalingFlow_volume :
    ∃ Φ : Flow ℝ (Fin 2 → ℝ),
      (∀ x t, HasDerivAt (fun s ↦ Φ s x) (Φ t x) t) ∧
      ¬ MeasurePreserving (Φ 1) (volume : Measure (Fin 2 → ℝ)) volume := by
  let Φ : Flow ℝ (Fin 2 → ℝ) :=
    { toFun := fun t x ↦ Real.exp t • x
      cont' := (Real.continuous_exp.comp continuous_fst).smul continuous_snd
      map_add' := fun t₁ t₂ x ↦ by rw [Real.exp_add, mul_smul]
      map_zero' := fun x ↦ by simp }
  refine ⟨Φ, fun x t ↦ ?_, fun hmp ↦ ?_⟩
  · simpa only [Φ] using (Real.hasDerivAt_exp t).smul_const x
  · let Q : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Icc (0 : ℝ) 1
    have hQ_meas : MeasurableSet Q :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hQ_vol : (volume : Measure (Fin 2 → ℝ)) Q = 1 := by
      rw [show Q = Set.pi Set.univ fun _ : Fin 2 ↦ Icc (0 : ℝ) 1 from rfl, volume_pi_pi]
      simp [Real.volume_Icc]
    have hpre_eq : Φ 1 ⁻¹' Q =
        Set.pi Set.univ fun _ : Fin 2 ↦ Icc (0 : ℝ) (Real.exp (-1)) := by
      ext x
      simp only [Φ, mem_preimage, Q, Set.mem_pi, mem_univ, forall_const, Pi.smul_apply,
        smul_eq_mul, mem_Icc]
      constructor
      · intro hx i
        obtain ⟨hlo, hhi⟩ := hx i
        refine ⟨nonneg_of_mul_nonneg_right hlo (Real.exp_pos 1), ?_⟩
        calc x i = Real.exp (-1) * (Real.exp 1 * x i) := by
              rw [← mul_assoc, ← Real.exp_add]; simp
          _ ≤ Real.exp (-1) * 1 :=
              mul_le_mul_of_nonneg_left hhi (Real.exp_pos (-1)).le
          _ = Real.exp (-1) := mul_one _
      · intro hx i
        obtain ⟨hlo, hhi⟩ := hx i
        refine ⟨mul_nonneg (Real.exp_pos 1).le hlo, ?_⟩
        calc Real.exp 1 * x i ≤ Real.exp 1 * Real.exp (-1) :=
              mul_le_mul_of_nonneg_left hhi (Real.exp_pos 1).le
          _ = 1 := by rw [← Real.exp_add]; simp
    have hpre_vol : (volume : Measure (Fin 2 → ℝ)) (Φ 1 ⁻¹' Q) =
        ENNReal.ofReal (Real.exp (-1)) ^ 2 := by
      rw [hpre_eq, volume_pi_pi]
      simp [Real.volume_Icc, pow_two]
    have heq : (volume : Measure (Fin 2 → ℝ)) (Φ 1 ⁻¹' Q) =
        (volume : Measure (Fin 2 → ℝ)) Q := hmp.measure_preimage hQ_meas.nullMeasurableSet
    rw [hpre_vol, hQ_vol] at heq
    have hlt : ENNReal.ofReal (Real.exp (-1)) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hlt2 : ENNReal.ofReal (Real.exp (-1)) ^ 2 < 1 := by
      calc ENNReal.ofReal (Real.exp (-1)) ^ 2
          = ENNReal.ofReal (Real.exp (-1)) * ENNReal.ofReal (Real.exp (-1)) := pow_two _
        _ < 1 * 1 := ENNReal.mul_lt_mul hlt hlt
        _ = 1 := one_mul 1
    exact hlt2.ne heq

end Examples

end ODE
