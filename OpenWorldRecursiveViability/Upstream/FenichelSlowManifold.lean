/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Analysis/ODE/FenichelSingularPerturbation.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Compactness.Compact

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fenichel Slow-Manifold Interfaces for Slow--Fast ODE Systems

Coordinate-free calculus interfaces for normally hyperbolic slow--fast ordinary differential
equation systems in graph form
$$
  x' = \varepsilon F(x, y, \varepsilon), \qquad y' = G(x, y, \varepsilon)
$$
(equivalently, $\mathrm{d}x/\mathrm{d}t = F(x, y, \varepsilon)$ and
$\varepsilon\,\mathrm{d}y/\mathrm{d}t = G(x, y, \varepsilon)$ in slow time), covering normal
hyperbolicity, locally invariant slow-manifold graphs, Hadamard first-order parameter remainders,
trajectory lifting onto locally invariant slow graphs, uniform compact Taylor-remainder bounds, and
concrete linear base-case and fold sharpness witnesses under standard Lean axioms.

## Main declarations

- `ODE.IsHyperbolicEnd`, `ODE.isHyperbolicEnd_def`, `ODE.isHyperbolicEnd_iff`: coordinate-free
  hyperbolicity (absence of purely imaginary eigenvalues) for a real continuous linear endomorphism.
- `ODE.IsSlowManifoldGraph`, `ODE.isSlowManifoldGraph_def`, `ODE.isSlowManifoldGraph_iff`:
  `C^k` locally invariant slow-manifold graph `y = h(x, ε)` perturbing a critical manifold
  `y = h₀(x)` over a compact set `K ⊆ U`.
- `ODE.exists_continuous_quotient_sub_zero_of_contDiffOn`: Hadamard first-order remainder
  `h(x, ε) = h(x, 0) + ε • r(x, ε)` for `C¹` parameter-dependent maps on `V × (-ε₀, ε₀)`.
- `ODE.IsSlowManifoldGraph.lifts_solution`: lifting of any slow-time trajectory in `K` to a
  solution of the full slow--fast system `ε • y'(t) = G(x(t), y(t), ε)`.
- `ODE.IsSlowManifoldGraph.taylor_remainder`: continuous first-order remainder
  `h(x, ε) = h₀(x) + ε • r(x, ε)` with uniform bound on compact parameter slices
  `K × [-ε₀/2, ε₀/2]`.
- `ODE.fenichel_linear_exact_slowManifold_witness`,
  `ODE.not_fenichel_without_hyperbolicity_witness`: linear base-case and fold sharpness witnesses
  under standard Lean axioms.
-/


open Filter MeasureTheory Metric Set Topology
open scoped intervalIntegral

noncomputable section

universe u v

namespace ODE

/-! ### 1. Hyperbolicity and Locally Invariant Slow-Manifold Graphs -/

section Definitions

/-- A real continuous linear endomorphism `A : Y →L[ℝ] Y` is **hyperbolic** (has no spectrum on
the imaginary axis `i ℝ`) if for every `ω : ℝ` and `u, v : Y`, the equations `A u = -ω • v` and
`A v = ω • u` imply `u = 0` and `v = 0`. -/
def IsHyperbolicEnd {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Y →L[ℝ] Y) : Prop :=
  ∀ ω : ℝ, ∀ u v : Y, A u = -ω • v → A v = ω • u → u = 0 ∧ v = 0

/-- Unapplied defining equation for `ODE.IsHyperbolicEnd`. -/
theorem isHyperbolicEnd_def {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Y →L[ℝ] Y) :
    IsHyperbolicEnd A =
      (∀ ω : ℝ, ∀ u v : Y, A u = -ω • v → A v = ω • u → u = 0 ∧ v = 0) := by
  rfl

/-- Equational characterization of `ODE.IsHyperbolicEnd`. -/
@[simp, grind =]
theorem isHyperbolicEnd_iff {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Y →L[ℝ] Y} :
    IsHyperbolicEnd A ↔
      ∀ ω : ℝ, ∀ u v : Y, A u = -ω • v → A v = ω • u → u = 0 ∧ v = 0 :=
  Iff.rfl

/-- A parameter-dependent map `h : E → ℝ → Y` is a **`C^k` locally invariant slow-manifold graph**
over `K ⊆ U` for the slow--fast system `x' = ε F(x, y, ε)`, `y' = G(x, y, ε)` perturbing the
critical graph `y = h₀(x)` on `(-ε₀, ε₀)` if there is an open set `V` with `K ⊆ V ⊆ U` such that:
1. `Function.uncurry h` is `C^k` on `V × (-ε₀, ε₀)` and takes values in `W`;
2. `h(x, 0) = h₀(x)` for all `x ∈ V`;
3. the slow--fast tangency equation `ε • D_x h(x, ε)(F(x, h(x, ε), ε)) = G(x, h(x, ε), ε)` holds
   for all `x ∈ K` and `ε ∈ (-ε₀, ε₀)`. -/
def IsSlowManifoldGraph {E : Type u} {Y : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : E → Y → ℝ → E) (G : E → Y → ℝ → Y) (h₀ : E → Y)
    (K U : Set E) (W : Set Y) (k : ℕ) (ε₀ : ℝ) (h : E → ℝ → Y) : Prop :=
  (∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
    ContDiffOn ℝ (k : ℕ) (Function.uncurry h) (V ×ˢ Ioo (-ε₀) ε₀) ∧
    (∀ x ∈ V, ∀ ε ∈ Ioo (-ε₀) ε₀, h x ε ∈ W) ∧
    ∀ x ∈ V, h x 0 = h₀ x) ∧
  (∀ x ∈ K, ∀ ε ∈ Ioo (-ε₀) ε₀,
    ε • fderiv ℝ (fun z ↦ h z ε) x (F x (h x ε) ε) = G x (h x ε) ε)

/-- Unapplied defining equation for `ODE.IsSlowManifoldGraph`. -/
theorem isSlowManifoldGraph_def {E : Type u} {Y : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : E → Y → ℝ → E) (G : E → Y → ℝ → Y) (h₀ : E → Y)
    (K U : Set E) (W : Set Y) (k : ℕ) (ε₀ : ℝ) (h : E → ℝ → Y) :
    IsSlowManifoldGraph F G h₀ K U W k ε₀ h =
      ((∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
        ContDiffOn ℝ (k : ℕ) (Function.uncurry h) (V ×ˢ Ioo (-ε₀) ε₀) ∧
        (∀ x ∈ V, ∀ ε ∈ Ioo (-ε₀) ε₀, h x ε ∈ W) ∧
        ∀ x ∈ V, h x 0 = h₀ x) ∧
      (∀ x ∈ K, ∀ ε ∈ Ioo (-ε₀) ε₀,
        ε • fderiv ℝ (fun z ↦ h z ε) x (F x (h x ε) ε) = G x (h x ε) ε)) := by
  rfl

/-- Equational characterization of `ODE.IsSlowManifoldGraph`. -/
@[simp, grind =]
theorem isSlowManifoldGraph_iff {E : Type u} {Y : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : E → Y → ℝ → E} {G : E → Y → ℝ → Y} {h₀ : E → Y}
    {K U : Set E} {W : Set Y} {k : ℕ} {ε₀ : ℝ} {h : E → ℝ → Y} :
    IsSlowManifoldGraph F G h₀ K U W k ε₀ h ↔
      (∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
        ContDiffOn ℝ (k : ℕ) (Function.uncurry h) (V ×ˢ Ioo (-ε₀) ε₀) ∧
        (∀ x ∈ V, ∀ ε ∈ Ioo (-ε₀) ε₀, h x ε ∈ W) ∧
        ∀ x ∈ V, h x 0 = h₀ x) ∧
      (∀ x ∈ K, ∀ ε ∈ Ioo (-ε₀) ε₀,
        ε • fderiv ℝ (fun z ↦ h z ε) x (F x (h x ε) ε) = G x (h x ε) ε) :=
  Iff.rfl

namespace IsSlowManifoldGraph

variable {E : Type u} {Y : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {F : E → Y → ℝ → E} {G : E → Y → ℝ → Y} {h₀ : E → Y}
  {K U : Set E} {W : Set Y} {k : ℕ} {ε₀ : ℝ} {h : E → ℝ → Y}

/-- At `ε = 0`, a slow-manifold graph coincides with the critical graph `h₀` on `K`. -/
theorem eval_zero (hh : IsSlowManifoldGraph F G h₀ K U W k ε₀ h) {x : E} (hx : x ∈ K) :
    h x 0 = h₀ x := by
  obtain ⟨⟨_, _, hKV, _, _, _, h0⟩, _⟩ := hh
  exact h0 x (hKV hx)

/-- Values of a slow-manifold graph over `K × (-ε₀, ε₀)` lie in `W`. -/
theorem mem_codomain (hh : IsSlowManifoldGraph F G h₀ K U W k ε₀ h)
    {x : E} (hx : x ∈ K) {ε : ℝ} (hε : ε ∈ Ioo (-ε₀) ε₀) :
    h x ε ∈ W := by
  obtain ⟨⟨_, _, hKV, _, _, hmem, _⟩, _⟩ := hh
  exact hmem x (hKV hx) ε hε

/-- Tangency PDE `ε • D_x h(x, ε)(F(x, h(x, ε), ε)) = G(x, h(x, ε), ε)` on `K × (-ε₀, ε₀)`. -/
theorem tangency (hh : IsSlowManifoldGraph F G h₀ K U W k ε₀ h)
    {x : E} (hx : x ∈ K) {ε : ℝ} (hε : ε ∈ Ioo (-ε₀) ε₀) :
    ε • fderiv ℝ (fun z ↦ h z ε) x (F x (h x ε) ε) = G x (h x ε) ε :=
  hh.2 x hx ε hε

end IsSlowManifoldGraph

end Definitions

/-! ### 2. Hadamard Parameter Remainder and Slow-Trajectory Lifting (Standard Lean Axioms) -/

section CalculusInterfaces

/-- **Hadamard first-order parameter remainder**: if `h : E → ℝ → Y` is `C¹` on an open product
`V × (-ε₀, ε₀)` with `ε₀ > 0` and `[CompleteSpace Y]`, then there exists a jointly continuous map
`r : E → ℝ → Y` on `V × (-ε₀, ε₀)` such that `h x ε = h x 0 + ε • r x ε` for all `x ∈ V` and
`ε ∈ (-ε₀, ε₀)`. -/
theorem exists_continuous_quotient_sub_zero_of_contDiffOn
    {E : Type u} {Y : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {V : Set E} {ε₀ : ℝ} {h : E → ℝ → Y}
    (hV : IsOpen V)
    (hh : ContDiffOn ℝ (1 : ℕ) (Function.uncurry h) (V ×ˢ Ioo (-ε₀) ε₀)) :
    ∃ r : E → ℝ → Y,
      ContinuousOn (Function.uncurry r) (V ×ˢ Ioo (-ε₀) ε₀) ∧
      ∀ x ∈ V, ∀ ε ∈ Ioo (-ε₀) ε₀, h x ε = h x 0 + ε • r x ε := by
  let Ω : Set (E × ℝ) := V ×ˢ Ioo (-ε₀) ε₀
  have hΩ_open : IsOpen Ω := hV.prod isOpen_Ioo
  let dh : E → ℝ → Y := fun x s ↦ fderiv ℝ (Function.uncurry h) (x, s) (0, (1 : ℝ))
  have hdh_cont : ContinuousOn (Function.uncurry dh) Ω := by
    have hf : ContinuousOn (fderiv ℝ (Function.uncurry h)) Ω :=
      hh.continuousOn_fderiv_of_isOpen hΩ_open le_rfl
    exact ((ContinuousLinearMap.apply ℝ Y ((0 : E), (1 : ℝ))).continuous).comp_continuousOn hf
  have hderiv_s : ∀ x ∈ V, ∀ s ∈ Ioo (-ε₀) ε₀, HasDerivAt (fun t ↦ h x t) (dh x s) s := by
    intro x hx s hs
    have hdiff : DifferentiableAt ℝ (Function.uncurry h) (x, s) :=
      (hh.contDiffAt (hΩ_open.mem_nhds ⟨hx, hs⟩)).differentiableAt one_ne_zero
    have hpath : HasDerivAt (fun t : ℝ ↦ (x, t)) ((0 : E), (1 : ℝ)) s :=
      (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
    exact hdiff.hasFDerivAt.comp_hasDerivAt s hpath
  have hscale_mem : ∀ {ε t : ℝ}, ε ∈ Ioo (-ε₀) ε₀ → t ∈ Icc (0 : ℝ) 1 →
      t * ε ∈ Ioo (-ε₀) ε₀ := by
    intro ε t hε ht
    have hε_abs : |ε| < ε₀ := abs_lt.mpr hε
    have habs : |t * ε| < ε₀ := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg ε) ht.2).trans_lt hε_abs
    exact abs_lt.mp habs
  let r : E → ℝ → Y := fun x ε ↦ ∫ t in (0 : ℝ)..1, dh x (t * ε)
  refine ⟨r, ?_, ?_⟩
  · intro p₀ hp₀
    rcases p₀ with ⟨x₀, ε₁⟩
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    have hη2 : 0 < η / 2 := half_pos hη
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ∃ δ > 0,
        ∀ x ε t', dist (x, ε) (x₀, ε₁) < δ → |t' - t| < δ →
          (x, ε) ∈ Ω → t' ∈ Icc (0 : ℝ) 1 →
            ‖dh x (t' * ε) - dh x₀ (t' * ε₁)‖ < η / 2 := by
      intro t ht
      let Φ : (E × ℝ) × ℝ → E × ℝ := fun q ↦ (q.1.1, q.2 * q.1.2)
      have hΦ_cont : Continuous Φ :=
        (continuous_fst.comp continuous_fst).prodMk
          (continuous_snd.mul (continuous_snd.comp continuous_fst))
      have hΦ_mem : Φ ((x₀, ε₁), t) ∈ Ω := ⟨hp₀.1, hscale_mem hp₀.2 ht⟩
      have hcomp_cont : ContinuousAt (fun q ↦ Function.uncurry dh (Φ q)) ((x₀, ε₁), t) :=
        (hdh_cont.continuousAt (hΩ_open.mem_nhds hΦ_mem)).comp hΦ_cont.continuousAt
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcomp_cont (η / 4) (by positivity)
      refine ⟨δ, hδ_pos, fun x ε t' hdist ht' _ _ ↦ ?_⟩
      have h1 : ‖dh x (t' * ε) - dh x₀ (t * ε₁)‖ < η / 4 := by
        have hq : dist ((x, ε), t') ((x₀, ε₁), t) < δ :=
          max_lt hdist (by simpa [Real.dist_eq] using ht')
        simpa [Φ, dist_eq_norm] using hδ hq
      have h2 : ‖dh x₀ (t' * ε₁) - dh x₀ (t * ε₁)‖ < η / 4 := by
        have hq : dist ((x₀, ε₁), t') ((x₀, ε₁), t) < δ :=
          max_lt (by simpa using hδ_pos) (by simpa [Real.dist_eq] using ht')
        simpa [Φ, dist_eq_norm] using hδ hq
      calc ‖dh x (t' * ε) - dh x₀ (t' * ε₁)‖
          = ‖(dh x (t' * ε) - dh x₀ (t * ε₁)) - (dh x₀ (t' * ε₁) - dh x₀ (t * ε₁))‖ := by
              congr 1; abel
        _ ≤ ‖dh x (t' * ε) - dh x₀ (t * ε₁)‖ + ‖dh x₀ (t' * ε₁) - dh x₀ (t * ε₁)‖ :=
              norm_sub_le _ _
        _ < η / 4 + η / 4 := add_lt_add h1 h2
        _ = η / 2 := by ring
    choose δ hδ_pos hδ_spec using hpt
    have hcover : Icc (0 : ℝ) 1 ⊆ ⋃ t : Icc (0 : ℝ) 1, Metric.ball t.1 (δ t.1 t.2) :=
      fun t ht ↦ Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hδ_pos t ht)⟩
    obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
      (fun t : Icc (0 : ℝ) 1 ↦ Metric.ball t.1 (δ t.1 t.2))
      (fun _ ↦ Metric.isOpen_ball) hcover
    have hs_ne : s.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 := hs (left_mem_Icc.mpr zero_le_one)
      simp [hempty] at h0
    let δ₀ : ℝ := s.inf' hs_ne fun t ↦ δ t.1 t.2
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hs_ne).mpr fun t _ ↦ hδ_pos t.1 t.2
    refine ⟨δ₀, hδ₀_pos, fun p hp hdist ↦ ?_⟩
    rcases p with ⟨x, ε⟩
    have hcont_x : ContinuousOn (fun t : ℝ ↦ dh x (t * ε)) (Icc 0 1) :=
      hdh_cont.comp (continuousOn_const.prodMk (continuousOn_id.mul continuousOn_const))
        fun t ht ↦ ⟨hp.1, hscale_mem hp.2 ht⟩
    have hcont_x₀ : ContinuousOn (fun t : ℝ ↦ dh x₀ (t * ε₁)) (Icc 0 1) :=
      hdh_cont.comp (continuousOn_const.prodMk (continuousOn_id.mul continuousOn_const))
        fun t ht ↦ ⟨hp₀.1, hscale_mem hp₀.2 ht⟩
    have hdiff_int : r x ε - r x₀ ε₁ =
        ∫ t in (0 : ℝ)..1, (dh x (t * ε) - dh x₀ (t * ε₁)) :=
      (intervalIntegral.integral_sub (hcont_x.intervalIntegrable_of_Icc zero_le_one)
        (hcont_x₀.intervalIntegrable_of_Icc zero_le_one)).symm
    have hbd : ∀ t ∈ Ioc (0 : ℝ) 1, ‖dh x (t * ε) - dh x₀ (t * ε₁)‖ ≤ η / 2 := fun t ht ↦ by
      have htIcc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      obtain ⟨tᵢ, htᵢ_mem, ht_ball⟩ := Set.mem_iUnion₂.mp (hs htIcc)
      have hδ₀_le : δ₀ ≤ δ tᵢ.1 tᵢ.2 := Finset.inf'_le (fun u : Icc (0 : ℝ) 1 ↦ δ u.1 u.2) htᵢ_mem
      have h1 := hδ_spec tᵢ.1 tᵢ.2 x ε t (hdist.trans_le hδ₀_le)
        (by simpa [Real.dist_eq] using Metric.mem_ball.mp ht_ball) hp htIcc
      exact h1.le
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, dist_eq_norm, hdiff_int]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := η / 2)
      (f := fun t ↦ dh x (t * ε) - dh x₀ (t * ε₁)) (a := (0 : ℝ)) (b := 1)
      fun t ht ↦ by
        rw [uIoc_of_le zero_le_one] at ht
        exact hbd t ht
    have hle' : ‖∫ t in (0 : ℝ)..1, (dh x (t * ε) - dh x₀ (t * ε₁))‖ ≤ η / 2 := by
      simpa using hle
    linarith
  · intro x hx ε hε
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ h x (s * ε)) (ε • dh x (t * ε)) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hlin : HasDerivAt (fun s : ℝ ↦ s * ε) ε t := by
        simpa using (hasDerivAt_id t).mul_const ε
      exact (hderiv_s x hx (t * ε) (hscale_mem hε ht)).scomp t hlin
    have hint : IntervalIntegrable (fun t : ℝ ↦ ε • dh x (t * ε)) volume 0 1 := by
      have hcont : ContinuousOn (fun t : ℝ ↦ ε • dh x (t * ε)) (Icc 0 1) :=
        continuousOn_const.smul
          (hdh_cont.comp (continuousOn_const.prodMk (continuousOn_id.mul continuousOn_const))
            fun t ht ↦ ⟨hx, hscale_mem hε ht⟩)
      exact hcont.intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    rw [intervalIntegral.integral_smul] at hftc
    simp only [one_mul, zero_mul] at hftc
    change h x ε = h x 0 + ε • ∫ t in (0 : ℝ)..1, dh x (t * ε)
    rw [hftc]; abel

/-- **Trajectory lifting onto a locally invariant slow-manifold graph**: if `h` is a `C^k`
(`k ≥ 1`) slow-manifold graph over `K ⊆ U` and `x : ℝ → E` solves the reduced slow ODE
`x'(t) = F(x(t), h(x(t), ε), ε)` while remaining in `K`, then `y(t) := h(x(t), ε)` satisfies
`HasDerivAt y (fderiv ℝ (fun z ↦ h z ε) (x t) (F (x t) (y t) ε)) t` and the full fast equation
`ε • deriv y t = G(x(t), y(t), ε)` for every `t : ℝ`. -/
theorem IsSlowManifoldGraph.lifts_solution
    {E : Type u} {Y : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : E → Y → ℝ → E} {G : E → Y → ℝ → Y} {h₀ : E → Y}
    {K U : Set E} {W : Set Y} {k : ℕ} {ε₀ ε : ℝ} {h : E → ℝ → Y}
    (hk : 1 ≤ k) (hh : IsSlowManifoldGraph F G h₀ K U W k ε₀ h)
    (hε : ε ∈ Ioo (-ε₀) ε₀) {x : ℝ → E}
    (hx_mem : ∀ t, x t ∈ K)
    (hx_ode : ∀ t, HasDerivAt x (F (x t) (h (x t) ε) ε) t) :
    let y : ℝ → Y := fun t ↦ h (x t) ε
    (∀ t, DifferentiableAt ℝ y t) ∧
      ∀ t, ε • deriv y t = G (x t) (y t) ε := by
  intro y
  obtain ⟨⟨V, hV_open, hKV, _, hh_cd, _, _⟩, htang⟩ := hh
  have hh_slice : ∀ z ∈ V, DifferentiableAt ℝ (fun w ↦ h w ε) z := by
    intro z hz
    have hcd1 : ContDiffAt ℝ (1 : ℕ) (Function.uncurry h) (z, ε) :=
      (hh_cd.contDiffAt ((hV_open.prod isOpen_Ioo).mem_nhds ⟨hz, hε⟩)).of_le
        (by exact_mod_cast hk)
    have hcomp : DifferentiableAt ℝ (fun w : E ↦ Function.uncurry h (w, ε)) z := by
      change DifferentiableAt ℝ (Function.uncurry h ∘ fun w : E ↦ (w, ε)) z
      exact (hcd1.differentiableAt one_ne_zero).comp z
        (differentiableAt_id.prodMk (differentiableAt_const ε))
    exact hcomp
  have hy_hasDeriv : ∀ t,
      HasDerivAt y (fderiv ℝ (fun z ↦ h z ε) (x t) (F (x t) (y t) ε)) t := fun t ↦
    (hh_slice (x t) (hKV (hx_mem t))).hasFDerivAt.comp_hasDerivAt t (hx_ode t)
  refine ⟨fun t ↦ (hy_hasDeriv t).differentiableAt, fun t ↦ ?_⟩
  rw [(hy_hasDeriv t).deriv]
  exact htang (x t) (hx_mem t) ε hε

end CalculusInterfaces

/-! ### 3. Uniform First-Order Remainder on Compact Bases -/

section TaylorRemainder

/-- **First-order Taylor remainder for a locally invariant slow-manifold graph**: any `C^k`
(`k ≥ 1`) slow-manifold graph `h` over a compact set `K` admits a jointly continuous remainder
`r : E → ℝ → Y` on `K × (-ε₀, ε₀)` such that `h(x, ε) = h₀(x) + ε • r(x, ε)` and `‖r(x, ε)‖`
is uniformly bounded on `K × [-ε₀ / 2, ε₀ / 2]`. -/
theorem IsSlowManifoldGraph.taylor_remainder
    {E : Type u} {Y : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {F : E → Y → ℝ → E} {G : E → Y → ℝ → Y} {h₀ : E → Y}
    {K U : Set E} {W : Set Y} {k : ℕ} {ε₀ : ℝ} {h : E → ℝ → Y}
    (hK : IsCompact K) (hε₀ : 0 < ε₀) (hk : 1 ≤ k)
    (hh : IsSlowManifoldGraph F G h₀ K U W k ε₀ h) :
    ∃ r : E → ℝ → Y, ∃ M ≥ (0 : ℝ),
      ContinuousOn (Function.uncurry r) (K ×ˢ Ioo (-ε₀) ε₀) ∧
      (∀ x ∈ K, ∀ ε ∈ Ioo (-ε₀) ε₀, h x ε = h₀ x + ε • r x ε) ∧
      (∀ x ∈ K, ∀ ε ∈ Icc (-(ε₀ / 2)) (ε₀ / 2), ‖r x ε‖ ≤ M) := by
  have ⟨⟨V, hV_open, hKV, _, hh_cd, _, h0⟩, _⟩ := hh
  have hh_cd1 : ContDiffOn ℝ (1 : ℕ) (Function.uncurry h) (V ×ˢ Ioo (-ε₀) ε₀) :=
    hh_cd.of_le (by exact_mod_cast hk)
  obtain ⟨r, hr_cont, hr_eq⟩ :=
    exists_continuous_quotient_sub_zero_of_contDiffOn hV_open hh_cd1
  have hcomp : IsCompact (K ×ˢ Icc (-(ε₀ / 2)) (ε₀ / 2)) := hK.prod isCompact_Icc
  have hsub : K ×ˢ Icc (-(ε₀ / 2)) (ε₀ / 2) ⊆ V ×ˢ Ioo (-ε₀) ε₀ :=
    Set.prod_mono hKV fun ε hε ↦ ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hnorm_cont : ContinuousOn (fun p : E × ℝ ↦ ‖r p.1 p.2‖)
      (K ×ˢ Icc (-(ε₀ / 2)) (ε₀ / 2)) :=
    (hr_cont.mono hsub).norm
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hnorm_cont
  refine ⟨r, max M 0, le_max_right M 0,
    hr_cont.mono (Set.prod_mono hKV Subset.rfl),
    fun x hx ε hε ↦ ?_,
    fun x hx ε hε ↦ ?_⟩
  · rw [← h0 x (hKV hx)]
    exact hr_eq x (hKV hx) ε hε
  · have h1 : ‖‖r x ε‖‖ ≤ M := hM (x, ε) ⟨hx, hε⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left M 0)

end TaylorRemainder

/-! ### 4. Unmarked Base-Case and Hypothesis-Sharpness Witnesses (Standard Lean Axioms) -/

section Witnesses

/-- **Unmarked linear base-case witness** under standard Lean axioms: for the linear slow--fast
system `x' = ε x`, `y' = y - x` (`h₀(x) = x`), the fast linearization `D_y G = id` is hyperbolic
and `h(x, ε) = x / (1 - ε)` is an exact `C¹` locally invariant slow-manifold graph on
`[-1, 1] × (-1/2, 1/2)`. -/
theorem fenichel_linear_exact_slowManifold_witness :
    let F : ℝ → ℝ → ℝ → ℝ := fun x _ _ ↦ x
    let G : ℝ → ℝ → ℝ → ℝ := fun x y _ ↦ y - x
    let h₀ : ℝ → ℝ := id
    let h : ℝ → ℝ → ℝ := fun x ε ↦ x / (1 - ε)
    (∀ x : ℝ, IsHyperbolicEnd (fderiv ℝ (fun y : ℝ ↦ G x y 0) (h₀ x))) ∧
      IsSlowManifoldGraph F G h₀ (Icc (-1) 1) univ univ 1 (1 / 2) h := by
  intro F G h₀ h
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · have hfd : fderiv ℝ (fun y : ℝ ↦ y - x) x = ContinuousLinearMap.id ℝ ℝ :=
      ((hasFDerivAt_id x).sub (hasFDerivAt_const x x)).congr_fderiv (by simp) |>.fderiv
    dsimp only [G, h₀, id_eq]
    rw [isHyperbolicEnd_iff, hfd]
    intro ω u v hu hv
    simp only [ContinuousLinearMap.id_apply, smul_eq_mul] at hu hv
    have hsq : u ^ 2 + v ^ 2 = 0 := by linear_combination u * hu + v * hv
    have hu0 : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have hv0 : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    exact ⟨hu0, hv0⟩
  · refine ⟨univ, isOpen_univ, subset_univ _, subset_univ _, ?_, fun _ _ _ _ ↦ mem_univ _,
      fun x _ ↦ by simp [h, h₀]⟩
    have hcd_num : ContDiffOn ℝ (1 : ℕ) (fun p : ℝ × ℝ ↦ p.1)
        (univ ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)) := contDiff_fst.contDiffOn
    have hcd_den : ContDiffOn ℝ (1 : ℕ) (fun p : ℝ × ℝ ↦ 1 - p.2)
        (univ ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)) := (contDiff_const.sub contDiff_snd).contDiffOn
    exact hcd_num.div hcd_den fun p hp ↦ by linarith [hp.2.2]
  · intro x _ ε hε
    have hne : (1 : ℝ) - ε ≠ 0 := by linarith [hε.2]
    have hd : HasDerivAt (fun z : ℝ ↦ z / (1 - ε)) (1 / (1 - ε)) x := by
      simpa using (hasDerivAt_id x).div_const (1 - ε)
    have hfd : fderiv ℝ (fun z : ℝ ↦ h z ε) x x = (1 / (1 - ε)) * x := by
      have h0 : fderiv ℝ (fun z : ℝ ↦ h z ε) x = ContinuousLinearMap.smulRight 1 (1 / (1 - ε)) :=
        hd.hasFDerivAt.fderiv
      rw [h0]
      simp [smul_eq_mul, mul_comm]
    simp only [F, G, smul_eq_mul, hfd, h]
    field_simp [hne]
    ring

/-- **Unmarked hypothesis-sharpness witness** under standard Lean axioms: dropping normal
hyperbolicity (`IsHyperbolicEnd`) allows the smooth fold system `x' = 0`, `y' = y² + ε` with
critical manifold `h₀(x) = 0`, where `D_y G(0, 0, 0) = 0` is non-hyperbolic and no locally
invariant slow-manifold graph exists over `{0}` for any `ε₀ > 0`. -/
theorem not_fenichel_without_hyperbolicity_witness :
    let F : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let G : ℝ → ℝ → ℝ → ℝ := fun _ y ε ↦ y ^ 2 + ε
    let h₀ : ℝ → ℝ := fun _ ↦ 0
    (¬ IsHyperbolicEnd (fderiv ℝ (fun y : ℝ ↦ G 0 y 0) (h₀ 0))) ∧
      ¬ ∃ ε₀ > (0 : ℝ), ∃ h : ℝ → ℝ → ℝ,
        IsSlowManifoldGraph F G h₀ {0} univ univ 1 ε₀ h := by
  intro F G h₀
  refine ⟨?_, ?_⟩
  · have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 + (0 : ℝ)) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).add_const (0 : ℝ))
    have hfd : fderiv ℝ (fun y : ℝ ↦ G 0 y 0) (h₀ 0) = 0 := by
      have h0 : fderiv ℝ (fun y : ℝ ↦ y ^ 2 + (0 : ℝ)) (0 : ℝ) = 0 := by
        simpa using hd.hasFDerivAt.fderiv
      exact h0
    rw [isHyperbolicEnd_iff, hfd]
    intro hhyp
    have h1 := hhyp 0 1 0 (by simp) (by simp)
    norm_num at h1
  · rintro ⟨ε₀, hε₀, h, hh⟩
    have htang := hh.tangency (mem_singleton 0) (show ε₀ / 2 ∈ Ioo (-ε₀) ε₀ by
      exact ⟨by linarith, by linarith⟩)
    simp only [F, G, map_zero, smul_zero] at htang
    have hsq : 0 ≤ h 0 (ε₀ / 2) ^ 2 := sq_nonneg _
    linarith

end Witnesses

end ODE

end
