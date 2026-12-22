/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Analysis/ODE/DifferentialInclusion.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OpenWorldRecursiveViability.Upstream.TauConvexSubdifferential

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Set-Valued Differential Inclusions, Conservative Fields, and Lyapunov Functions

This module develops foundational theory for autonomous set-valued differential inclusions
$\dot{\gamma}(t) \in -H(\gamma(t))$ on real normed and inner product spaces:

1. **Marchaud set-valued maps and $\delta$-enlargements** (`ODE.IsLocallyBoundedSetValued`,
   `ODE.HasClosedGraphSetValued`, `ODE.IsMarchaudMap`, `ODE.setValuedEnlargement`): locally
   bounded, closed-graph, nonempty convex-valued set-valued maps, uniform compact bounds,
   compactness of values and upper hemicontinuity on proper spaces, graphical $\delta$-enlargements,
   and closure under continuous single-valued maps, continuous perturbations, Cartesian products,
   continuous linear equivalences, and intersections with continuously varying closed balls.
2. **Absolutely continuous curves and differential inclusion solutions**
   (`ODE.IsAbsolutelyContinuousOn`, `ODE.IsDiffInclusionSolOn`, `ODE.IsDiffInclusionSol`): Bochner
   integral characterization of absolute continuity on compact intervals, almost-everywhere
   differentiability via the Lebesgue differentiation theorem, Lipschitz–AC bridges on
   finite-dimensional spaces, finite-horizon and global solutions of $\dot{\gamma} \in -H(\gamma)$,
   time-shift and concatenation invariance, local Lipschitz regularity, and convex normal-cone
   orthogonality along viable curves (`ODE.inner_eq_zero_of_mem_normalCone_of_hasDerivAt`).
3. **Path-differentiability and conservative set-valued fields** (`ODE.IsConservativeField`):
   Bolte–Pauwels chain-rule characterization along locally Lipschitz absolutely continuous curves,
   conservative-field realizations for continuously differentiable functions and locally Lipschitz
   convex functions (via `TauCeti.subdifferential`), and closure under subset restriction, addition,
   scalar multiplication, negation, and Euclidean products (`WithLp 2 (H₁ × H₂)`).
4. **Lyapunov functions for differential inclusions** (`ODE.IsDiffInclusionLyapunovOn`,
   `ODE.IsDiffInclusionLyapunov`): domain-restricted and global Lyapunov predicates requiring strict
   descent outside a closed stable set `A` and nonincrease on `A`, monotonicity along solutions,
   integral-dissipation sufficiency (`ODE.isDiffInclusionLyapunovOn_of_integral_dissipation`), and
   `[Nontrivial]` positive/negative witnesses for every predicate.

## Main declarations

- `ODE.IsLocallyBoundedSetValued`, `ODE.HasClosedGraphSetValued`, `ODE.IsMarchaudMap`,
  `ODE.setValuedEnlargement`: Marchaud set-valued maps and graphical $\delta$-enlargements.
- `ODE.IsLocallyBoundedSetValued.exists_bound_on_isCompact`,
  `ODE.IsLocallyBoundedSetValued.exists_nhds_bound_on_isCompact`,
  `ODE.HasClosedGraphSetValued.isClosed_zeroSet`, `ODE.IsMarchaudMap.isCompact_apply`,
  `ODE.IsMarchaudMap.exists_delta_subset_thickening`,
  `ODE.IsMarchaudMap.exists_enlargement_subset_thickening`: compactness, closedness, and upper
  hemicontinuity of Marchaud maps.
- `ODE.isMarchaudMap_singleton_of_continuous`, `ODE.IsMarchaudMap.add_continuous`,
  `ODE.IsMarchaudMap.prod`, `ODE.IsMarchaudMap.comp_continuousLinearEquiv`,
  `ODE.isMarchaudMap_inter_closedBall_of_hasClosedGraph`: closure rules for Marchaud maps.
- `ODE.IsAbsolutelyContinuousOn`, `ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt`,
  `ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le`,
  `ODE.lipschitzOnWith_isAbsolutelyContinuousOn`: Bochner-integral absolute continuity and
  finite-dimensional Lipschitz equivalence.
- `ODE.IsDiffInclusionSolOn`, `ODE.IsDiffInclusionSol`, `ODE.IsDiffInclusionSol.shift`,
  `ODE.IsDiffInclusionSol.concat`, `ODE.IsDiffInclusionSol.lipschitzOnWith_of_isLocallyBounded`,
  `ODE.inner_eq_zero_of_mem_normalCone_of_hasDerivAt`: finite-horizon and global differential
  inclusion solutions and normal-cone orthogonality.
- `ODE.IsConservativeField`, `ODE.isConservativeField_of_hasGradientAt`,
  `ODE.isConservativeField_subdifferential_of_convex`, `ODE.IsConservativeField.add`,
  `ODE.IsConservativeField.smul`, `ODE.IsConservativeField.prod_withLp`: conservative set-valued
  fields and calculus rules.
- `ODE.IsDiffInclusionLyapunovOn`, `ODE.IsDiffInclusionLyapunov`,
  `ODE.IsDiffInclusionLyapunovOn.antitone`,
  `ODE.isDiffInclusionLyapunovOn_of_integral_dissipation`: Lyapunov predicates and integral
  dissipation criterion.
-/

section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped NNReal Topology InnerProductSpace Pointwise

namespace ODE

/-! ## Marchaud Set-Valued Maps and Graphical Enlargements -/

section SetValuedMetric

variable {E : Type*} [NormedAddCommGroup E]

/-- A set-valued map `H : E → Set E` is *locally bounded* if every point admits a neighborhood on
which the norms of all elements in the image sets are uniformly bounded. -/
def IsLocallyBoundedSetValued (H : E → Set E) : Prop :=
  ∀ x : E, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U, ∀ v ∈ H y, ‖v‖ ≤ M

/-- Characterization of `ODE.IsLocallyBoundedSetValued`. -/
@[simp, grind =]
theorem isLocallyBoundedSetValued_iff {H : E → Set E} :
    IsLocallyBoundedSetValued H ↔
      ∀ x : E, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U, ∀ v ∈ H y, ‖v‖ ≤ M :=
  Iff.rfl

/-- A set-valued map `H : E → Set E` has a *closed graph* if `{(x, v) | v ∈ H x}` is closed in
`E × E`. -/
def HasClosedGraphSetValued (H : E → Set E) : Prop :=
  IsClosed {p : E × E | p.2 ∈ H p.1}

/-- Characterization of `ODE.HasClosedGraphSetValued`. -/
@[simp, grind =]
theorem hasClosedGraphSetValued_iff {H : E → Set E} :
    HasClosedGraphSetValued H ↔ IsClosed {p : E × E | p.2 ∈ H p.1} :=
  Iff.rfl

/-- The graphical `δ`-enlargement `H_δ(x)` of a set-valued map `H : E → Set E`: all vectors `v`
within distance `δ` of some `w ∈ H y` at some basepoint `y` within distance `δ` of `x`. -/
def setValuedEnlargement (H : E → Set E) (δ : ℝ) (x : E) : Set E :=
  {v : E | ∃ y : E, dist y x ≤ δ ∧ ∃ w ∈ H y, dist v w ≤ δ}

/-- Definitional characterization of `ODE.setValuedEnlargement`. -/
theorem setValuedEnlargement_def (H : E → Set E) (δ : ℝ) (x : E) :
    setValuedEnlargement H δ x =
      {v : E | ∃ y : E, dist y x ≤ δ ∧ ∃ w ∈ H y, dist v w ≤ δ} :=
  rfl

/-- Membership characterization for `ODE.setValuedEnlargement`. -/
@[simp, grind =]
theorem mem_setValuedEnlargement_iff {H : E → Set E} {δ : ℝ} {x v : E} :
    v ∈ setValuedEnlargement H δ x ↔
      ∃ y : E, dist y x ≤ δ ∧ ∃ w ∈ H y, dist v w ≤ δ :=
  Iff.rfl

/-- Every value `H x` is contained in its graphical `δ`-enlargement whenever `0 ≤ δ`. -/
theorem subset_setValuedEnlargement {H : E → Set E} {δ : ℝ} (hδ : 0 ≤ δ) (x : E) :
    H x ⊆ setValuedEnlargement H δ x :=
  fun v hv ↦ ⟨x, by simpa using hδ, v, hv, by simpa using hδ⟩

/-- Graphical enlargements are monotone in the perturbation radius `δ`. -/
theorem setValuedEnlargement_mono {H : E → Set E} {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) (x : E) :
    setValuedEnlargement H δ₁ x ⊆ setValuedEnlargement H δ₂ x :=
  fun _ ⟨y, hy, w, hw, hvw⟩ ↦ ⟨y, hy.trans h, w, hw, hvw.trans h⟩

/-- Every locally bounded set-valued map is uniformly bounded on a positive neighborhood of any
compact set `K`. -/
theorem IsLocallyBoundedSetValued.exists_nhds_bound_on_isCompact {H : E → Set E}
    (hH : IsLocallyBoundedSetValued H) {K : Set E} (hK : IsCompact K) :
    ∃ ρ > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ∀ y : E, dist y x ≤ ρ → ∀ v ∈ H y, ‖v‖ ≤ M := by
  have hball : ∀ x : E, ∃ r > 0, ∃ M : ℝ, ∀ y ∈ ball x (2 * r), ∀ v ∈ H y, ‖v‖ ≤ M := by
    intro x
    obtain ⟨U, hU, M, hM⟩ := hH x
    obtain ⟨ε, hε, hballU⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨ε / 2, half_pos hε, M, fun y hy v hv ↦ hM y (hballU ?_) v hv⟩
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hy
  choose r hr_pos M hM using hball
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : E ↦ ball x (r x))
    (fun _ ↦ isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_ball_self (hr_pos x)⟩)
  by_cases hte : t.Nonempty
  · refine ⟨(t.inf' hte r) / 2, half_pos ((Finset.lt_inf'_iff hte).mpr fun x _ ↦ hr_pos x),
      max 0 (t.sup' hte M), le_max_left _ _, fun x hx y hyx v hv ↦ ?_⟩
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (ht hx)
    have hrz : (t.inf' hte r) / 2 < r z :=
      (half_lt_self ((Finset.lt_inf'_iff hte).mpr fun w _ ↦ hr_pos w)).trans_le
        (Finset.inf'_le r hz)
    have hyz : y ∈ ball z (2 * r z) := by
      rw [mem_ball] at hxz ⊢; linarith [dist_triangle y x z]
    exact (hM z y hyz v hv).trans ((Finset.le_sup' M hz).trans (le_max_right _ _))
  · rw [Finset.not_nonempty_iff_eq_empty] at hte
    exact ⟨1, zero_lt_one, 0, le_rfl, fun x hx ↦ by have := ht hx; simp [hte] at this⟩

/-- Every locally bounded set-valued map is uniformly bounded on any compact set `K`. -/
theorem IsLocallyBoundedSetValued.exists_bound_on_isCompact {H : E → Set E}
    (hH : IsLocallyBoundedSetValued H) {K : Set E} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K, ∀ v ∈ H y, ‖v‖ ≤ M := by
  obtain ⟨ρ, hρ, M, hM0, hM⟩ := hH.exists_nhds_bound_on_isCompact hK
  exact ⟨M, hM0, fun y hy v hv ↦ hM y hy y (by simpa using hρ.le) v hv⟩

/-- Each value `H x` of a closed-graph set-valued map is closed. -/
theorem HasClosedGraphSetValued.isClosed_apply {H : E → Set E}
    (hH : HasClosedGraphSetValued H) (x : E) : IsClosed (H x) :=
  hH.preimage (continuous_const.prodMk continuous_id)

/-- The zero set `{x | 0 ∈ H x}` of a closed-graph set-valued map is closed. -/
theorem HasClosedGraphSetValued.isClosed_zeroSet {H : E → Set E}
    (hH : HasClosedGraphSetValued H) : IsClosed {x : E | (0 : E) ∈ H x} :=
  hH.preimage (continuous_id.prodMk continuous_const)

/-- Sequential closed-graph property: if `x n → x`, `v n → v`, and `v n ∈ H (x n)`, then
`v ∈ H x`. -/
theorem HasClosedGraphSetValued.mem_of_tendsto {H : E → Set E}
    (hH : HasClosedGraphSetValued H) {x v : E} {xs vs : ℕ → E}
    (hx : Tendsto xs atTop (𝓝 x)) (hv : Tendsto vs atTop (𝓝 v))
    (hmem : ∀ n, vs n ∈ H (xs n)) : v ∈ H x :=
  IsClosed.mem_of_tendsto (s := {p : E × E | p.2 ∈ H p.1}) hH
    (hx.prodMk_nhds hv) (Eventually.of_forall hmem)

end SetValuedMetric

section MarchaudMaps

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A set-valued map `H : E → Set E` is a *Marchaud map* if it has nonempty convex values, a
closed graph, and is locally bounded. -/
def IsMarchaudMap (H : E → Set E) : Prop :=
  (∀ x : E, (H x).Nonempty) ∧ (∀ x : E, Convex ℝ (H x)) ∧
    HasClosedGraphSetValued H ∧ IsLocallyBoundedSetValued H

/-- Characterization of `ODE.IsMarchaudMap`. -/
@[simp, grind =]
theorem isMarchaudMap_iff {H : E → Set E} :
    IsMarchaudMap H ↔
      (∀ x : E, (H x).Nonempty) ∧ (∀ x : E, Convex ℝ (H x)) ∧
        HasClosedGraphSetValued H ∧ IsLocallyBoundedSetValued H :=
  Iff.rfl

/-- Nonemptiness projection for `ODE.IsMarchaudMap`. -/
theorem IsMarchaudMap.nonempty {H : E → Set E} (hH : IsMarchaudMap H) (x : E) :
    (H x).Nonempty := hH.1 x

/-- Convexity projection for `ODE.IsMarchaudMap`. -/
theorem IsMarchaudMap.convex {H : E → Set E} (hH : IsMarchaudMap H) (x : E) :
    Convex ℝ (H x) := hH.2.1 x

/-- Closed-graph projection for `ODE.IsMarchaudMap`. -/
theorem IsMarchaudMap.hasClosedGraph {H : E → Set E} (hH : IsMarchaudMap H) :
    HasClosedGraphSetValued H := hH.2.2.1

/-- Local-boundedness projection for `ODE.IsMarchaudMap`. -/
theorem IsMarchaudMap.isLocallyBounded {H : E → Set E} (hH : IsMarchaudMap H) :
    IsLocallyBoundedSetValued H := hH.2.2.2

/-- Each value `H x` of a Marchaud map is closed. -/
theorem IsMarchaudMap.isClosed_apply {H : E → Set E} (hH : IsMarchaudMap H) (x : E) :
    IsClosed (H x) := hH.hasClosedGraph.isClosed_apply x

/-- On a proper real normed space, every value `H x` of a Marchaud map is compact. -/
theorem IsMarchaudMap.isCompact_apply [ProperSpace E] {H : E → Set E}
    (hH : IsMarchaudMap H) (x : E) : IsCompact (H x) := by
  obtain ⟨U, hU, M, hM⟩ := hH.isLocallyBounded x
  exact (isCompact_closedBall (0 : E) M).of_isClosed_subset (hH.isClosed_apply x)
    fun v hv ↦ by simpa [mem_closedBall, dist_zero_right] using hM x (mem_of_mem_nhds hU) v hv

/-- **Upper hemicontinuity** of a Marchaud map on a proper real normed space: at every `x` and
`ε > 0`, there exists `δ > 0` such that `H y ⊆ Metric.thickening ε (H x)` whenever
`dist y x < δ`. -/
theorem IsMarchaudMap.exists_delta_subset_thickening [ProperSpace E] {H : E → Set E}
    (hH : IsMarchaudMap H) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : E, dist y x < δ → H y ⊆ Metric.thickening ε (H x) := by
  by_contra h
  push Not at h
  obtain ⟨U, hU, M, hM⟩ := hH.isLocallyBounded x
  obtain ⟨r, hr_pos, hrU⟩ := Metric.mem_nhds_iff.mp hU
  have hseq : ∀ n : ℕ, ∃ y : E, dist y x < min r (1 / ((n : ℝ) + 1)) ∧
      ∃ v ∈ H y, v ∉ Metric.thickening ε (H x) := by
    intro n
    obtain ⟨y, hy, hsub⟩ := h (min r (1 / ((n : ℝ) + 1))) (lt_min hr_pos (by positivity))
    obtain ⟨v, hvH, hvnot⟩ := Set.not_subset.mp hsub
    exact ⟨y, hy, v, hvH, hvnot⟩
  choose ys hys vs hvs hvnot using hseq
  have hys_lim : Tendsto ys atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    refine ⟨N, fun n hn ↦ (hys n).trans_le ((min_le_right _ _).trans ?_)⟩
    have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    exact (one_div_le_one_div_of_le (by positivity) hle).trans hN.le
  have hvs_ball : ∀ n, vs n ∈ closedBall (0 : E) M := fun n ↦ by
    have hyU : ys n ∈ U := hrU (mem_ball.mpr ((hys n).trans_le (min_le_left _ _)))
    simpa [mem_closedBall, dist_zero_right] using hM (ys n) hyU (vs n) (hvs n)
  obtain ⟨v, _, φ, hφ_mono, hv_lim⟩ := (isCompact_closedBall (0 : E) M).tendsto_subseq hvs_ball
  have hv_mem : v ∈ H x :=
    hH.hasClosedGraph.mem_of_tendsto (hys_lim.comp hφ_mono.tendsto_atTop) hv_lim fun n ↦ hvs (φ n)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv_lim ε hε
  exact hvnot (φ N) (Metric.mem_thickening_iff.mpr ⟨v, hv_mem, hN N le_rfl⟩)

/-- **Upper hemicontinuity of graphical enlargements**: for a Marchaud map `H` on a proper real
normed space, at any `x` and `ε > 0`, there exists `δ > 0` such that
`setValuedEnlargement H δ x ⊆ Metric.thickening ε (H x)`. -/
theorem IsMarchaudMap.exists_enlargement_subset_thickening [ProperSpace E] {H : E → Set E}
    (hH : IsMarchaudMap H) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, setValuedEnlargement H δ x ⊆ Metric.thickening ε (H x) := by
  obtain ⟨δ₁, hδ₁, hsub⟩ := hH.exists_delta_subset_thickening x (half_pos hε)
  refine ⟨min (δ₁ / 2) (ε / 2), lt_min (half_pos hδ₁) (half_pos hε), ?_⟩
  rintro v ⟨y, hy, w, hw, hvw⟩
  have hy' : dist y x < δ₁ := hy.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁))
  obtain ⟨u, hu, hwu⟩ := Metric.mem_thickening_iff.mp (hsub y hy' hw)
  exact Metric.mem_thickening_iff.mpr ⟨u, hu, by
    calc dist v u ≤ dist v w + dist w u := dist_triangle v w u
      _ < min (δ₁ / 2) (ε / 2) + ε / 2 := add_lt_add_of_le_of_lt hvw hwu
      _ ≤ ε / 2 + ε / 2 := add_le_add_left (min_le_right _ _) _
      _ = ε := add_halves ε⟩

/-- Every continuous single-valued map `f : E → E` defines a Marchaud singleton set-valued map. -/
theorem isMarchaudMap_singleton_of_continuous {f : E → E} (hf : Continuous f) :
    IsMarchaudMap (fun x ↦ {f x}) := by
  refine ⟨fun x ↦ Set.singleton_nonempty (f x), fun x ↦ convex_singleton (f x), ?_, ?_⟩
  · change IsClosed {p : E × E | p.2 = f p.1}
    exact isClosed_eq continuous_snd (hf.comp continuous_fst)
  · intro x
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf.continuousAt 1 zero_lt_one
    refine ⟨ball x δ, ball_mem_nhds x hδ, ‖f x‖ + 1, fun y hy v hv ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hv; subst hv
    have hlt := hball (mem_ball.mp hy); rw [dist_eq_norm] at hlt
    linarith [norm_sub_norm_le (f y) (f x)]

/-- Adding a continuous single-valued map `f` to a Marchaud map `H` yields a Marchaud map. -/
theorem IsMarchaudMap.add_continuous {H : E → Set E} (hH : IsMarchaudMap H)
    {f : E → E} (hf : Continuous f) :
    IsMarchaudMap (fun x ↦ (fun v ↦ v + f x) '' H x) := by
  refine ⟨fun x ↦ (hH.nonempty x).image _, fun x ↦ ?_, ?_, ?_⟩
  · simpa only [add_comm _ (f x)] using (hH.convex x).translate (f x)
  · have hcont : Continuous (fun p : E × E ↦ (p.1, p.2 - f p.1)) :=
      continuous_fst.prodMk (continuous_snd.sub (hf.comp continuous_fst))
    have heq : {p : E × E | p.2 ∈ (fun v ↦ v + f p.1) '' H p.1} =
        (fun p : E × E ↦ (p.1, p.2 - f p.1)) ⁻¹' {q : E × E | q.2 ∈ H q.1} := by
      ext ⟨x, v⟩; simp only [mem_ofPred_eq, mem_image, mem_preimage]
      exact ⟨fun ⟨w, hw, hwf⟩ ↦ by simpa [← hwf] using hw,
        fun h ↦ ⟨v - f x, h, sub_add_cancel v (f x)⟩⟩
    rw [HasClosedGraphSetValued, heq]
    exact hH.hasClosedGraph.preimage hcont
  · intro x
    obtain ⟨U₁, hU₁, M₁, hM₁⟩ := hH.isLocallyBounded x
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf.continuousAt 1 zero_lt_one
    refine ⟨U₁ ∩ ball x δ, Filter.inter_mem hU₁ (ball_mem_nhds x hδ), M₁ + (‖f x‖ + 1), ?_⟩
    rintro y ⟨hy₁, hy₂⟩ _ ⟨w, hw, rfl⟩
    have hlt := hball (mem_ball.mp hy₂); rw [dist_eq_norm] at hlt
    exact (norm_add_le w (f y)).trans
      (add_le_add (hM₁ y hy₁ w hw) (by linarith [norm_sub_norm_le (f y) (f x)]))

/-- The Cartesian product of two Marchaud maps is a Marchaud map on `E × F`. -/
theorem IsMarchaudMap.prod {H₁ : E → Set E} {H₂ : F → Set F}
    (h₁ : IsMarchaudMap H₁) (h₂ : IsMarchaudMap H₂) :
    IsMarchaudMap (fun p : E × F ↦ H₁ p.1 ×ˢ H₂ p.2) := by
  refine ⟨fun p ↦ (h₁.nonempty p.1).prod (h₂.nonempty p.2),
    fun p ↦ (h₁.convex p.1).prod (h₂.convex p.2), ?_, ?_⟩
  · have h1 : IsClosed {q : (E × F) × (E × F) | q.2.1 ∈ H₁ q.1.1} :=
      h₁.hasClosedGraph.preimage
        ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
    have h2 : IsClosed {q : (E × F) × (E × F) | q.2.2 ∈ H₂ q.1.2} :=
      h₂.hasClosedGraph.preimage
        ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
    simpa only [HasClosedGraphSetValued, Set.mem_prod, Set.ofPred_and] using h1.inter h2
  · rintro ⟨x₁, x₂⟩
    obtain ⟨U₁, hU₁, M₁, hM₁⟩ := h₁.isLocallyBounded x₁
    obtain ⟨U₂, hU₂, M₂, hM₂⟩ := h₂.isLocallyBounded x₂
    refine ⟨U₁ ×ˢ U₂, ?_, max M₁ M₂, ?_⟩
    · rw [nhds_prod_eq]; exact Filter.prod_mem_prod hU₁ hU₂
    · rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩ ⟨v₁, v₂⟩ ⟨hv₁, hv₂⟩
      rw [Prod.norm_def]
      exact max_le ((hM₁ y₁ hy₁ v₁ hv₁).trans (le_max_left _ _))
        ((hM₂ y₂ hy₂ v₂ hv₂).trans (le_max_right _ _))

/-- Transporting a Marchaud map along a continuous linear equivalence `e : E ≃L[ℝ] F` preserves
the Marchaud property. -/
theorem IsMarchaudMap.comp_continuousLinearEquiv {H : E → Set E} (hH : IsMarchaudMap H)
    (e : E ≃L[ℝ] F) : IsMarchaudMap (fun y : F ↦ e '' H (e.symm y)) := by
  refine ⟨fun y ↦ (hH.nonempty _).image e,
    fun y ↦ (hH.convex _).linear_image e.toLinearMap, ?_, ?_⟩
  · have hcont : Continuous (fun p : F × F ↦ (e.symm p.1, e.symm p.2)) :=
      (e.symm.continuous.comp continuous_fst).prodMk (e.symm.continuous.comp continuous_snd)
    have heq : {p : F × F | p.2 ∈ e '' H (e.symm p.1)} =
        (fun p : F × F ↦ (e.symm p.1, e.symm p.2)) ⁻¹' {q : E × E | q.2 ∈ H q.1} := by
      ext ⟨y, v⟩; simp only [mem_ofPred_eq, mem_image, mem_preimage]
      exact ⟨fun ⟨w, hw, hwe⟩ ↦ by simpa [← hwe] using hw,
        fun h ↦ ⟨e.symm v, h, e.apply_symm_apply v⟩⟩
    rw [HasClosedGraphSetValued, heq]
    exact hH.hasClosedGraph.preimage hcont
  · intro y
    obtain ⟨U, hU, M, hM⟩ := hH.isLocallyBounded (e.symm y)
    refine ⟨e.symm ⁻¹' U, e.symm.continuous.continuousAt.preimage_mem_nhds hU,
      ‖(e : E →L[ℝ] F)‖ * max 0 M, ?_⟩
    rintro z hz _ ⟨w, hw, rfl⟩
    exact (e.toContinuousLinearMap.le_opNorm w).trans
      (mul_le_mul_of_nonneg_left ((hM (e.symm z) hz w hw).trans (le_max_right _ _))
        (norm_nonneg _))

/-- Intersecting a convex-valued, closed-graph set-valued map `H` (not necessarily locally bounded,
such as a normal cone) with a closed ball of continuous radius `r` yields a Marchaud map whenever
all intersections are nonempty. -/
theorem isMarchaudMap_inter_closedBall_of_hasClosedGraph {H : E → Set E} {r : E → ℝ}
    (hconv : ∀ x, Convex ℝ (H x)) (hgraph : HasClosedGraphSetValued H) (hr : Continuous r)
    (hne : ∀ x, (H x ∩ closedBall (0 : E) (r x)).Nonempty) :
    IsMarchaudMap (fun x ↦ H x ∩ closedBall (0 : E) (r x)) := by
  refine ⟨hne, fun x ↦ (hconv x).inter (convex_closedBall 0 (r x)), ?_, ?_⟩
  · have hball : IsClosed {p : E × E | p.2 ∈ closedBall (0 : E) (r p.1)} := by
      simpa only [mem_closedBall, dist_zero_right] using
        isClosed_le (f := fun p : E × E ↦ ‖p.2‖) (g := fun p : E × E ↦ r p.1)
          (continuous_norm.comp continuous_snd) (hr.comp continuous_fst)
    simpa only [HasClosedGraphSetValued, Set.mem_inter_iff, Set.ofPred_and] using hgraph.inter hball
  · intro x
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hr.continuousAt 1 zero_lt_one
    refine ⟨ball x δ, ball_mem_nhds x hδ, r x + 1, fun y hy v hv ↦ ?_⟩
    have hvle : ‖v‖ ≤ r y := by simpa [mem_closedBall, dist_zero_right] using hv.2
    have hlt := hball (mem_ball.mp hy); rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).2]

end MarchaudMaps

/-! ## Absolutely Continuous Curves and Differential Inclusion Solutions -/

section Solutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bochner-integral characterization of absolute continuity on `[a, b]`: there exists an
interval-integrable velocity `v : ℝ → E` such that `γ t = γ a + ∫ s in a..t, v s` for all
`t ∈ Set.Icc a b`. -/
def IsAbsolutelyContinuousOn (γ : ℝ → E) (a b : ℝ) : Prop :=
  ∃ v : ℝ → E, IntervalIntegrable v volume a b ∧
    ∀ t ∈ Set.Icc a b, γ t = γ a + ∫ s in a..t, v s

/-- Characterization of `ODE.IsAbsolutelyContinuousOn`. -/
@[simp, grind =]
theorem isAbsolutelyContinuousOn_iff {γ : ℝ → E} {a b : ℝ} :
    IsAbsolutelyContinuousOn γ a b ↔
      ∃ v : ℝ → E, IntervalIntegrable v volume a b ∧
        ∀ t ∈ Set.Icc a b, γ t = γ a + ∫ s in a..t, v s :=
  Iff.rfl

/-- An absolutely continuous curve in the sense of `ODE.IsAbsolutelyContinuousOn` is continuous on
`Set.Icc a b`. -/
theorem IsAbsolutelyContinuousOn.continuousOn {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hγ : IsAbsolutelyContinuousOn γ a b) : ContinuousOn γ (Set.Icc a b) := by
  obtain ⟨v, hv, hrep⟩ := hγ
  have hcont : ContinuousOn (fun t ↦ ∫ s in a..t, v s) (uIcc a b) :=
    intervalIntegral.continuousOn_primitive_interval' hv left_mem_uIcc
  rw [uIcc_of_le hab] at hcont
  exact (continuousOn_const.add hcont).congr hrep

/-- In a complete space, any Bochner density `v` of `γ` on `[a, b]` (`a ≤ b`) satisfies
`HasDerivAt γ (v t) t` almost everywhere on `Set.Icc a b`. -/
theorem IsAbsolutelyContinuousOn.ae_hasDerivAt [CompleteSpace E] {γ v : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hv : IntervalIntegrable v volume a b)
    (hrep : ∀ t ∈ Set.Icc a b, γ t = γ a + ∫ s in a..t, v s) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), HasDerivAt γ (v t) t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have hae_a : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
  have hae_b : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hv.ae_hasDerivAt_integral, hae_a, hae_b] with t ht hta htb htmem
  have hmem_u : t ∈ uIcc a b := by rwa [uIcc_of_le hab]
  have hderiv : HasDerivAt (fun x ↦ γ a + ∫ s in a..x, v s) (v t) t := by
    convert (hasDerivAt_const t (γ a)).add (ht hmem_u a left_mem_uIcc) using 1
    simp
  have hIoo : Set.Ioo a b ∈ 𝓝 t :=
    Ioo_mem_nhds (htmem.1.lt_of_ne' hta) (htmem.2.lt_of_ne htb)
  exact hderiv.congr_of_eventuallyEq
    (Filter.mem_of_superset hIoo fun x hx ↦ hrep x (Set.Ioo_subset_Icc_self hx))

/-- If `γ t = γ a + ∫ s in a..t, v s` on `[a, b]` and `‖v t‖ ≤ M` almost everywhere on
`Set.Icc a b`, then `γ` is `M`-Lipschitz on `Set.Icc a b`. -/
theorem IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le {γ v : ℝ → E} {a b : ℝ} {M : ℝ≥0}
    (hv : IntervalIntegrable v volume a b)
    (hrep : ∀ t ∈ Set.Icc a b, γ t = γ a + ∫ s in a..t, v s)
    (hbdd : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), ‖v t‖ ≤ M) :
    LipschitzOnWith M γ (Set.Icc a b) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s hs t ht
  have hab : a ≤ b := hs.1.trans hs.2
  have hsub : γ t - γ s = ∫ u in s..t, v u := by
    rw [hrep t ht, hrep s hs, add_sub_add_left_eq_sub]
    have hva_s : IntervalIntegrable v volume a s :=
      hv.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab]))
    have hvs_t : IntervalIntegrable v volume s t :=
      hv.mono_set (Set.uIcc_subset_uIcc (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab]))
    rw [← intervalIntegral.integral_add_adjacent_intervals hva_s hvs_t, add_sub_cancel_left]
  rw [dist_comm, dist_eq_norm, hsub, Real.dist_eq, abs_sub_comm]
  have hae_uIoc : ∀ᵐ u ∂volume, u ∈ Set.uIoc s t → ‖v u‖ ≤ M := by
    rw [ae_restrict_iff' measurableSet_Icc] at hbdd
    filter_upwards [hbdd] with u hu hmem
    have hsub_u : Set.uIoc s t ⊆ Set.Icc a b :=
      Set.uIoc_subset_uIcc.trans (by
        rw [← Set.uIcc_of_le hab]
        exact Set.uIcc_subset_uIcc (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab]))
    exact hu (hsub_u hmem)
  exact intervalIntegral.norm_integral_le_of_norm_le_const_ae hae_uIoc

/-- Helper: right-sided difference quotient tends to the derivative `v` at `t`. -/
private lemma tendsto_right_slope_of_hasDerivAt {γ : ℝ → E} {v : E} {t : ℝ}
    (hγ : HasDerivAt γ v t) :
    Tendsto (fun h : ℝ ↦ h⁻¹ • (γ (t + h) - γ t)) (𝓝[>] 0) (𝓝 v) := by
  have h1 := hasDerivAt_iff_tendsto_slope.mp hγ
  have h0 : Tendsto (fun h : ℝ ↦ h) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝[≠] t) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa only [add_zero] using (tendsto_const_nhds (x := t)).add h0,
      Filter.eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) ↦
        ne_of_gt (lt_add_of_pos_right t hh)⟩
  exact (h1.comp h2).congr fun h ↦ by simp [slope, vsub_eq_sub, add_sub_cancel_left]

/-- Helper: left-sided difference quotient tends to the derivative `v` at `t`. -/
private lemma tendsto_left_slope_of_hasDerivAt {γ : ℝ → E} {v : E} {t : ℝ}
    (hγ : HasDerivAt γ v t) :
    Tendsto (fun h : ℝ ↦ (-h)⁻¹ • (γ (t - h) - γ t)) (𝓝[>] 0) (𝓝 v) := by
  have h1 := hasDerivAt_iff_tendsto_slope.mp hγ
  have h0 : Tendsto (fun h : ℝ ↦ h) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun h : ℝ ↦ t - h) (𝓝[>] 0) (𝓝[≠] t) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub h0,
      Filter.eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) ↦
        ne_of_lt (sub_lt_self t hh)⟩
  exact (h1.comp h2).congr fun h ↦ by simp [slope, vsub_eq_sub, sub_sub_cancel_left]

/-- On a finite-dimensional real normed space, every `K`-Lipschitz curve on `Set.Icc a b` (`a ≤ b`)
is absolutely continuous in the Bochner-integral sense, with a velocity `v` satisfying
`HasDerivAt γ (v t) t` and `‖v t‖ ≤ K` almost everywhere on `Set.Icc a b`. -/
theorem lipschitzOnWith_isAbsolutelyContinuousOn [FiniteDimensional ℝ E]
    {γ : ℝ → E} {K : ℝ≥0} {a b : ℝ} (hab : a ≤ b) (hγ : LipschitzOnWith K γ (Set.Icc a b)) :
    ∃ v : ℝ → E, IntervalIntegrable v volume a b ∧
      (∀ t ∈ Set.Icc a b, γ t = γ a + ∫ s in a..t, v s) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc a b)), HasDerivAt γ (v t) t ∧ ‖v t‖ ≤ K) := by
  let B := Module.finBasis ℝ E
  let coord : Fin (Module.finrank ℝ E) → ℝ → ℝ := fun i t ↦ B.repr (γ t) i
  have hcoord_ac : ∀ i, AbsolutelyContinuousOnInterval (coord i) a b := by
    intro i
    let L : E →L[ℝ] ℝ := (B.coord i).toContinuousLinearMap
    have hC : LipschitzOnWith (‖L‖₊ * K) (coord i) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact L.lipschitzWith.comp_lipschitzOnWith hγ
    exact hC.absolutelyContinuousOnInterval
  let v : ℝ → E := fun s ↦ ∑ i, deriv (coord i) s • B i
  have hv_i : ∀ i, IntervalIntegrable (fun s ↦ deriv (coord i) s • B i) volume a b := fun i ↦
    ⟨(hcoord_ac i).intervalIntegrable_deriv.1.smul_const (B i),
      (hcoord_ac i).intervalIntegrable_deriv.2.smul_const (B i)⟩
  have hv_int : IntervalIntegrable v volume a b := by
    convert IntervalIntegrable.sum Finset.univ fun i _ ↦ hv_i i
    ext s; simp [v]
  have hrep : ∀ t ∈ Set.Icc a b, γ t = γ a + ∫ s in a..t, v s := by
    intro t ht
    have hsub : Set.uIcc a t ⊆ Set.uIcc a b :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab])
    have hint_eq : ∫ s in a..t, v s = ∑ i, (∫ s in a..t, deriv (coord i) s) • B i := by
      rw [intervalIntegral.integral_finsetSum (fun i _ ↦ (hv_i i).mono_set hsub)]
      exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_smul_const _ _
    have hftc : ∀ i, ∫ s in a..t, deriv (coord i) s = coord i t - coord i a := fun i ↦
      ((hcoord_ac i).mono hsub).integral_deriv_eq_sub
    rw [hint_eq]
    calc γ t = ∑ i, coord i t • B i := (B.sum_repr (γ t)).symm
      _ = ∑ i, (coord i a + (coord i t - coord i a)) • B i :=
          Finset.sum_congr rfl fun i _ ↦ by ring_nf
      _ = (∑ i, coord i a • B i) + ∑ i, (coord i t - coord i a) • B i := by
          simp_rw [add_smul, Finset.sum_add_distrib]
      _ = γ a + ∑ i, (∫ s in a..t, deriv (coord i) s) • B i := by
          rw [B.sum_repr (γ a)]; congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hftc i]
  refine ⟨v, hv_int, hrep, ?_⟩
  have hae_ne : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), t ≠ b := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ b by simp [ae_iff, measure_singleton]] with t ht _
    exact ht
  filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt hab hv_int hrep,
    ae_restrict_mem measurableSet_Icc, hae_ne] with t hdt htmem htb
  refine ⟨hdt, le_of_tendsto (tendsto_right_slope_of_hasDerivAt hdt).norm ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (htmem.2.lt_of_ne htb))] with h ⟨hh0, hhb⟩
  have hth : t + h ∈ Set.Icc a b := ⟨htmem.1.trans (by linarith), by linarith⟩
  have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hγ) (t + h) hth t htmem
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh0, ← dist_eq_norm]
  rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh0] at hdist
  calc h⁻¹ * dist (γ (t + h)) (γ t) ≤ h⁻¹ * ((K : ℝ) * h) :=
        mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hh0.le)
    _ = K := by field_simp [hh0.ne']

/-- Finite-horizon solution of the differential inclusion $\dot{\gamma}(t) \in -H(\gamma(t))$ on
`[0, T]` (`T > 0`). -/
def IsDiffInclusionSolOn (H : E → Set E) (T : ℝ) (γ : ℝ → E) : Prop :=
  ∃ v : ℝ → E, IntervalIntegrable v volume 0 T ∧
    (∀ t ∈ Set.Icc 0 T, γ t = γ 0 + ∫ s in (0 : ℝ)..t, v s) ∧
    ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), -v t ∈ H (γ t)

/-- Characterization of `ODE.IsDiffInclusionSolOn`. -/
@[simp, grind =]
theorem isDiffInclusionSolOn_iff {H : E → Set E} {T : ℝ} {γ : ℝ → E} :
    IsDiffInclusionSolOn H T γ ↔
      ∃ v : ℝ → E, IntervalIntegrable v volume 0 T ∧
        (∀ t ∈ Set.Icc 0 T, γ t = γ 0 + ∫ s in (0 : ℝ)..t, v s) ∧
        ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), -v t ∈ H (γ t) :=
  Iff.rfl

/-- Global forward solution of the differential inclusion $\dot{\gamma}(t) \in -H(\gamma(t))$ on
`[0, ∞)`: `γ` is continuous on `Set.Ici 0` and solves the inclusion on `[0, T]` for every `T > 0`.
-/
def IsDiffInclusionSol (H : E → Set E) (γ : ℝ → E) : Prop :=
  ContinuousOn γ (Set.Ici 0) ∧ ∀ T > 0, IsDiffInclusionSolOn H T γ

/-- Characterization of `ODE.IsDiffInclusionSol`. -/
@[simp, grind =]
theorem isDiffInclusionSol_iff {H : E → Set E} {γ : ℝ → E} :
    IsDiffInclusionSol H γ ↔
      ContinuousOn γ (Set.Ici 0) ∧
        ∀ T > 0, ∃ v : ℝ → E, IntervalIntegrable v volume 0 T ∧
          (∀ t ∈ Set.Icc 0 T, γ t = γ 0 + ∫ s in (0 : ℝ)..t, v s) ∧
          ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), -v t ∈ H (γ t) :=
  Iff.rfl

/-- Restricting a finite-horizon differential inclusion solution from `[0, T₂]` to `[0, T₁]`. -/
theorem IsDiffInclusionSolOn.mono {H : E → Set E} {T₁ T₂ : ℝ} {γ : ℝ → E}
    (hγ : IsDiffInclusionSolOn H T₂ γ) (h0 : 0 ≤ T₁) (h12 : T₁ ≤ T₂) :
    IsDiffInclusionSolOn H T₁ γ := by
  obtain ⟨v, hv, hrep, hae⟩ := hγ
  have hsub : Set.Icc 0 T₁ ⊆ Set.Icc 0 T₂ := Set.Icc_subset_Icc_right h12
  refine ⟨v, hv.mono_set (by rw [uIcc_of_le h0, uIcc_of_le (h0.trans h12)]; exact hsub),
    fun t ht ↦ hrep t (hsub ht), ae_restrict_of_ae_restrict_of_subset hsub hae⟩

/-- Time-shifting a finite-horizon solution by `s ≥ 0`: if `γ` solves the inclusion on `[0, T + s]`,
then `t ↦ γ (t + s)` solves it on `[0, T]`. -/
theorem IsDiffInclusionSolOn.shift {H : E → Set E} {T s : ℝ} {γ : ℝ → E}
    (hs : 0 ≤ s) (hT : 0 ≤ T) (hγ : IsDiffInclusionSolOn H (T + s) γ) :
    IsDiffInclusionSolOn H T (fun t ↦ γ (t + s)) := by
  obtain ⟨v, hv, hrep, hae⟩ := hγ
  have hsub : Set.uIcc (0 + s) (T + s) ⊆ Set.uIcc 0 (T + s) := by
    rw [zero_add, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc_left hs
  have hv_shift : IntervalIntegrable (fun u ↦ v (u + s)) volume 0 T := by
    simpa only [add_sub_cancel_right] using (hv.mono_set hsub).comp_add_right s
  refine ⟨fun u ↦ v (u + s), hv_shift, fun t ht ↦ ?_, ?_⟩
  · dsimp only
    have ht0 : t + s ∈ Set.Icc 0 (T + s) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hs0 : s ∈ Set.Icc 0 (T + s) := ⟨hs, by linarith⟩
    rw [intervalIntegral.integral_comp_add_right v s, zero_add, hrep (t + s) ht0, hrep s hs0,
      add_assoc]
    congr 1
    have hv1 : IntervalIntegrable v volume 0 s :=
      hv.mono_set (by
        rw [uIcc_of_le hs, uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc_right (by linarith))
    have hv2 : IntervalIntegrable v volume s (t + s) :=
      hv.mono_set (by
        rw [uIcc_of_le (by linarith [ht.1]), uIcc_of_le (by linarith)]
        exact Set.Icc_subset_Icc hs (by linarith [ht.2]))
    exact (intervalIntegral.integral_add_adjacent_intervals hv1 hv2).symm
  · rw [ae_restrict_iff' measurableSet_Icc] at hae ⊢
    have hcomp := (measurePreserving_add_right (volume : Measure ℝ) s).quasiMeasurePreserving.ae hae
    filter_upwards [hcomp] with t ht htmem
    exact ht ⟨by linarith [htmem.1], by linarith [htmem.2]⟩

/-- Time-shift invariance of global differential inclusion solutions. -/
theorem IsDiffInclusionSol.shift {H : E → Set E} {γ : ℝ → E}
    (hγ : IsDiffInclusionSol H γ) {s : ℝ} (hs : 0 ≤ s) :
    IsDiffInclusionSol H (fun t ↦ γ (t + s)) :=
  ⟨hγ.1.comp (continuous_id.add continuous_const).continuousOn fun _ ht ↦ add_nonneg ht hs,
    fun T hT ↦ (hγ.2 (T + s) (by linarith)).shift hs hT.le⟩

/-- Concatenation of two global differential inclusion solutions `γ₁`, `γ₂` at time `s ≥ 0` with
matching state `γ₂ 0 = γ₁ s`. -/
theorem IsDiffInclusionSol.concat {H : E → Set E} {γ₁ γ₂ : ℝ → E}
    (h₁ : IsDiffInclusionSol H γ₁) (h₂ : IsDiffInclusionSol H γ₂)
    {s : ℝ} (hs : 0 ≤ s) (hmatch : γ₂ 0 = γ₁ s) :
    IsDiffInclusionSol H (fun t ↦ if t ≤ s then γ₁ t else γ₂ (t - s)) := by
  set γ : ℝ → E := fun t ↦ if t ≤ s then γ₁ t else γ₂ (t - s)
  have hγ_le : ∀ t ≤ s, γ t = γ₁ t := fun t ht ↦ ite_eq_left ht
  have hγ_ge : ∀ t ≥ s, γ t = γ₂ (t - s) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [γ, hmatch]
    · exact ite_eq_right (not_le_of_gt hlt)
  have hcont : ContinuousOn γ (Set.Ici 0) := by
    have h1 : ContinuousOn (fun t ↦ γ₁ t) (Set.Icc 0 s) := h₁.1.mono Set.Icc_subset_Ici_self
    have h2 : ContinuousOn (fun t ↦ γ₂ (t - s)) (Set.Ici s) :=
      h₂.1.comp (continuous_id.sub continuous_const).continuousOn fun t ht ↦
        Set.mem_Ici.mpr (sub_nonneg.mpr ht)
    have hunion : Set.Ici (0 : ℝ) = Set.Icc 0 s ∪ Set.Ici s := by
      ext t; simp only [mem_Ici, mem_union, mem_Icc]; constructor
      · intro ht
        rcases le_total t s with h | h
        · exact Or.inl ⟨ht, h⟩
        · exact Or.inr h
      · rintro (⟨ht, _⟩ | ht)
        · exact ht
        · exact hs.trans ht
    rw [hunion]
    exact ContinuousOn.union_of_isClosed (h1.congr fun t ht ↦ hγ_le t ht.2)
      (h2.congr fun t ht ↦ hγ_ge t ht) isClosed_Icc isClosed_Ici
  refine ⟨hcont, fun T hT ↦ ?_⟩
  rcases le_or_gt T s with hTs | hsT
  · obtain ⟨v₁, hv₁, hrep₁, hae₁⟩ := h₁.2 T hT
    refine ⟨v₁, hv₁, fun t ht ↦ ?_, ?_⟩
    · rw [hγ_le t (ht.2.trans hTs), hγ_le 0 hs]; exact hrep₁ t ht
    · filter_upwards [hae₁, ae_restrict_mem measurableSet_Icc] with t ht htmem
      rwa [hγ_le t (htmem.2.trans hTs)]
  · obtain ⟨v₁, hv₁, hrep₁, hae₁⟩ := h₁.2 T hT
    obtain ⟨v₂, hv₂, hrep₂, hae₂⟩ := h₂.2 (T - s) (sub_pos.mpr hsT)
    let v : ℝ → E := fun u ↦ if u ≤ s then v₁ u else v₂ (u - s)
    have hv₁_s : IntervalIntegrable v₁ volume 0 s :=
      hv₁.mono_set (by rw [uIcc_of_le hs, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right hsT.le)
    have hv₂_shift : IntervalIntegrable (fun u ↦ v₂ (u - s)) volume s T := by
      simpa only [zero_add, sub_add_cancel] using hv₂.comp_sub_right s
    have hv_0s : IntervalIntegrable v volume 0 s :=
      hv₁_s.congr_ae <| (ae_restrict_iff' measurableSet_uIoc).mpr <|
        Eventually.of_forall fun u hu ↦ by rw [uIoc_of_le hs] at hu; exact (ite_eq_left hu.2).symm
    have hv_sT : IntervalIntegrable v volume s T :=
      hv₂_shift.congr_ae <| (ae_restrict_iff' measurableSet_uIoc).mpr <|
        Eventually.of_forall fun u hu ↦ by
          rw [uIoc_of_le hsT.le] at hu; exact (ite_eq_right (not_le_of_gt hu.1)).symm
    refine ⟨v, hv_0s.trans hv_sT, fun t ht ↦ ?_, ?_⟩
    · rw [hγ_le 0 hs]
      rcases le_or_gt t s with hts | hst
      · rw [hγ_le t hts, hrep₁ t ht]; congr 1
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
        rw [uIoc_of_le ht.1] at hu; exact (ite_eq_left (hu.2.trans hts)).symm
      · rw [hγ_ge t hst.le, hrep₂ (t - s) ⟨sub_nonneg.mpr hst.le, sub_le_sub_right ht.2 s⟩,
          hmatch, hrep₁ s ⟨hs, hsT.le⟩, add_assoc]
        congr 1
        have h1 : ∫ u in (0 : ℝ)..s, v₁ u = ∫ u in (0 : ℝ)..s, v u :=
          intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ by
            rw [uIoc_of_le hs] at hu; exact (ite_eq_left hu.2).symm)
        have h2 : ∫ u in (0 : ℝ)..(t - s), v₂ u = ∫ u in s..t, v u := by
          have hsub_int : ∫ u in s..t, v₂ (u - s) = ∫ u in (0 : ℝ)..(t - s), v₂ u := by
            simpa only [sub_self] using
              intervalIntegral.integral_comp_sub_right v₂ s (a := s) (b := t)
          rw [← hsub_int]
          exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ by
            rw [uIoc_of_le hst.le] at hu; exact (ite_eq_right (not_le_of_gt hu.1)).symm)
        have hv_st : IntervalIntegrable v volume s t :=
          hv_sT.mono_set (by
            rw [uIcc_of_le hst.le, uIcc_of_le hsT.le]; exact Set.Icc_subset_Icc_right ht.2)
        rw [h1, h2, intervalIntegral.integral_add_adjacent_intervals hv_0s hv_st]
    · rw [ae_restrict_iff' measurableSet_Icc] at hae₁ hae₂ ⊢
      have hcomp :=
        (measurePreserving_sub_right (volume : Measure ℝ) s).quasiMeasurePreserving.ae hae₂
      filter_upwards [hae₁, hcomp] with t ht₁ ht₂ htmem
      by_cases hts : t ≤ s
      · simpa [v, γ, hts] using ht₁ htmem
      · have hgt : s < t := not_le.mp hts
        simpa [v, γ, hts] using ht₂ ⟨sub_nonneg.mpr hgt.le, sub_le_sub_right htmem.2 s⟩

/-- Any finite-horizon differential inclusion solution for a locally bounded set-valued map `H` is
Lipschitz on `[0, T]`. -/
theorem IsDiffInclusionSolOn.lipschitzOnWith_of_isLocallyBounded {H : E → Set E}
    (hH : IsLocallyBoundedSetValued H) {T : ℝ} (hT : 0 ≤ T) {γ : ℝ → E}
    (hγ : IsDiffInclusionSolOn H T γ) :
    ∃ M : ℝ≥0, LipschitzOnWith M γ (Set.Icc 0 T) := by
  obtain ⟨v, hv, hrep, hae⟩ := hγ
  have hcont : ContinuousOn γ (Set.Icc 0 T) :=
    IsAbsolutelyContinuousOn.continuousOn hT ⟨v, hv, hrep⟩
  obtain ⟨M, hM0, hM⟩ := hH.exists_bound_on_isCompact (isCompact_Icc.image_of_continuousOn hcont)
  refine ⟨⟨M, hM0⟩, IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv hrep ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
  change ‖v t‖ ≤ M
  rw [← norm_neg]
  exact hM (γ t) (Set.mem_image_of_mem γ htmem) (-v t) ht

/-- Any global differential inclusion solution for a locally bounded set-valued map `H` is
Lipschitz on every `[0, T]` (`T > 0`). -/
theorem IsDiffInclusionSol.lipschitzOnWith_of_isLocallyBounded {H : E → Set E}
    (hH : IsLocallyBoundedSetValued H) {γ : ℝ → E} (hγ : IsDiffInclusionSol H γ)
    {T : ℝ} (hT : 0 < T) :
    ∃ M : ℝ≥0, LipschitzOnWith M γ (Set.Icc 0 T) :=
  IsDiffInclusionSolOn.lipschitzOnWith_of_isLocallyBounded hH hT.le (hγ.2 T hT)

/-- In a complete space, any global differential inclusion solution satisfies
`HasDerivAt γ (deriv γ t) t ∧ -deriv γ t ∈ H (γ t)` almost everywhere on `Set.Icc 0 T`. -/
theorem IsDiffInclusionSol.ae_hasDerivAt_neg_mem [CompleteSpace E] {H : E → Set E}
    {γ : ℝ → E} (hγ : IsDiffInclusionSol H γ) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      HasDerivAt γ (deriv γ t) t ∧ -deriv γ t ∈ H (γ t) := by
  obtain ⟨v, hv, hrep, hae⟩ := hγ.2 T hT
  filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv hrep, hae] with t hdt hmem
  rw [hdt.deriv]; exact ⟨hdt, hmem⟩

end Solutions

/-! ## Normal-Cone Orthogonality and Conservative Set-Valued Fields -/

section LocallyLipschitzHelper

/-- Helper: a locally Lipschitz map `f : E → ℝ` is globally Lipschitz on any compact subset `K`. -/
private lemma exists_lipschitzOnWith_of_locallyLipschitz {E : Type*} [NormedAddCommGroup E]
    {f : E → ℝ} (hf : ∀ x : E, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L f (ball x r))
    {K : Set E} (hK : IsCompact K) :
    ∃ L : ℝ≥0, LipschitzOnWith L f K := by
  have hcont : ContinuousOn f K := fun x _ ↦ by
    obtain ⟨r, hr, _, hL⟩ := hf x
    exact (hL.continuousOn.continuousAt (ball_mem_nhds x hr)).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_iff_isCompact_univ.mp hK).exists_bound_of_continuousOn
    (f := fun p : K ↦ f p) (continuousOn_iff_continuous_domRestrict.mp hcont).continuousOn
  have hf_bdd : ∀ x ∈ K, ‖f x‖ ≤ max 0 C := fun x hx ↦
    (hC ⟨x, hx⟩ trivial).trans (le_max_right _ _)
  choose r hr_pos L hL using hf
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : E ↦ ball x (r x / 2))
    (fun _ ↦ isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_ball_self (half_pos (hr_pos x))⟩)
  by_cases hte : t.Nonempty
  · set δ : ℝ := (t.inf' hte r) / 2
    have hδ : 0 < δ := half_pos ((Finset.lt_inf'_iff hte).mpr fun x _ ↦ hr_pos x)
    set L₀ : ℝ := max (t.sup' hte fun x ↦ (L x : ℝ)) (2 * max 0 C / δ)
    have hL₀ : 0 ≤ L₀ := le_trans (by positivity) (le_max_right _ _)
    refine ⟨⟨L₀, hL₀⟩, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
    by_cases hxy : dist x y < δ
    · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (ht hx)
      have hrz : δ ≤ r z / 2 := div_le_div_of_nonneg_right (Finset.inf'_le r hz) zero_le_two
      have hxz' : x ∈ ball z (r z) := by rw [mem_ball] at hxz ⊢; linarith [hr_pos z]
      have hyz' : y ∈ ball z (r z) := by
        rw [mem_ball] at hxz ⊢; linarith [dist_triangle y x z, dist_comm x y]
      exact ((lipschitzOnWith_iff_dist_le_mul.mp (hL z)) x hxz' y hyz').trans
        (mul_le_mul_of_nonneg_right
          ((Finset.le_sup' (fun w ↦ (L w : ℝ)) hz).trans (le_max_left _ _)) dist_nonneg)
    · push Not at hxy
      have hdist_f : dist (f x) (f y) ≤ 2 * max 0 C := by
        rw [Real.dist_eq]
        have hx' := Real.norm_eq_abs (f x) ▸ hf_bdd x hx
        have hy' := Real.norm_eq_abs (f y) ▸ hf_bdd y hy
        linarith [abs_sub (f x) (f y)]
      calc dist (f x) (f y) ≤ 2 * max 0 C := hdist_f
        _ = (2 * max 0 C / δ) * δ := by field_simp [hδ.ne']
        _ ≤ L₀ * dist x y := mul_le_mul (le_max_right _ _) hxy hδ.le hL₀
  · rw [Finset.not_nonempty_iff_eq_empty] at hte
    exact ⟨0, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx ↦ by have := ht hx; simp [hte] at this⟩

end LocallyLipschitzHelper

section ConservativeFields

variable {H H₁ H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- **Normal-cone velocity orthogonality**: if a curve `γ : ℝ → H` stays in `S` on `Set.Ici 0`,
is differentiable at `t > 0` with velocity `v`, and `n` lies in the normal cone of `S` at `γ t`
(`∀ y ∈ S, ⟪n, y - γ t⟫_ℝ ≤ 0`), then `⟪n, v⟫_ℝ = 0`. -/
theorem inner_eq_zero_of_mem_normalCone_of_hasDerivAt {S : Set H} {γ : ℝ → H} {v n : H}
    {t : ℝ} (ht : 0 < t) (hS : ∀ s ∈ Set.Ici (0 : ℝ), γ s ∈ S)
    (hγ : HasDerivAt γ v t) (hn : ∀ y ∈ S, ⟪n, y - γ t⟫_ℝ ≤ 0) :
    ⟪n, v⟫_ℝ = 0 := by
  have hle : ⟪n, v⟫_ℝ ≤ 0 := by
    have hinner := ((continuous_const (y := n)).inner (𝕜 := ℝ) continuous_id).continuousAt.tendsto
      |>.comp (tendsto_right_slope_of_hasDerivAt hγ)
    refine le_of_tendsto hinner ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    dsimp only [Function.comp_apply, id_eq]
    rw [inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh.le)
      (hn _ (hS _ (add_nonneg ht.le hh.le)))
  have hge : 0 ≤ ⟪n, v⟫_ℝ := by
    have hinner := ((continuous_const (y := n)).inner (𝕜 := ℝ) continuous_id).continuousAt.tendsto
      |>.comp (tendsto_left_slope_of_hasDerivAt hγ)
    refine ge_of_tendsto hinner ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with h ⟨hh0, hht⟩
    dsimp only [Function.comp_apply, id_eq]
    rw [inner_smul_right, inv_neg]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr hh0.le))
      (hn _ (hS _ (sub_nonneg.mpr hht.le)))
  exact le_antisymm hle hge

/-- **Bolte–Pauwels conservative set-valued field**: `D : H → Set H` is a conservative field for
`f : H → ℝ` if for every `T > 0` and every absolutely continuous curve `γ` on `[0, T]` with
essentially bounded velocity `v`, the composition `f ∘ γ` admits an interval-integrable derivative
`g` on `[0, T]` satisfying `f (γ t) = f (γ 0) + ∫ s in 0..t, g s` and `g t = ⟪d, v t⟫_ℝ` for all
`d ∈ D (γ t)` at almost every `t ∈ [0, T]`. -/
def IsConservativeField (f : H → ℝ) (D : H → Set H) : Prop :=
  ∀ T > 0, ∀ (γ v : ℝ → H),
    (∃ M : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖v t‖ ≤ M) →
    IntervalIntegrable v volume 0 T →
    (∀ t ∈ Set.Icc 0 T, γ t = γ 0 + ∫ s in (0 : ℝ)..t, v s) →
    ∃ g : ℝ → ℝ, IntervalIntegrable g volume 0 T ∧
      (∀ t ∈ Set.Icc 0 T, f (γ t) = f (γ 0) + ∫ s in (0 : ℝ)..t, g s) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ∀ d ∈ D (γ t), g t = ⟪d, v t⟫_ℝ

/-- Characterization of `ODE.IsConservativeField`. -/
@[simp, grind =]
theorem isConservativeField_iff {f : H → ℝ} {D : H → Set H} :
    IsConservativeField f D ↔
      ∀ T > 0, ∀ (γ v : ℝ → H),
        (∃ M : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖v t‖ ≤ M) →
        IntervalIntegrable v volume 0 T →
        (∀ t ∈ Set.Icc 0 T, γ t = γ 0 + ∫ s in (0 : ℝ)..t, v s) →
        ∃ g : ℝ → ℝ, IntervalIntegrable g volume 0 T ∧
          (∀ t ∈ Set.Icc 0 T, f (γ t) = f (γ 0) + ∫ s in (0 : ℝ)..t, g s) ∧
          ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ∀ d ∈ D (γ t), g t = ⟪d, v t⟫_ℝ :=
  Iff.rfl

/-- Helper: composition `f ∘ γ` is `AbsolutelyContinuousOnInterval` when `f` is locally Lipschitz
and `γ` is Bochner-AC with essentially bounded velocity. -/
private lemma comp_absolutelyContinuousOnInterval_of_locallyLipschitz
    {f : H → ℝ} (hloc : ∀ x : H, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L f (ball x r))
    {T : ℝ} (hT : 0 < T) {γ v : ℝ → H}
    (hM : ∃ M : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖v t‖ ≤ M)
    (hv : IntervalIntegrable v volume 0 T)
    (hrep : ∀ t ∈ Set.Icc 0 T, γ t = γ 0 + ∫ s in (0 : ℝ)..t, v s) :
    AbsolutelyContinuousOnInterval (f ∘ γ) 0 T := by
  obtain ⟨M, hM⟩ := hM
  let Mnn : ℝ≥0 := ⟨max 0 M, le_max_left _ _⟩
  have hγ_lip : LipschitzOnWith Mnn γ (Set.Icc 0 T) :=
    IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv hrep
      (hM.mono fun _ ht ↦ ht.trans (le_max_right _ _))
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_locallyLipschitz hloc
    (isCompact_Icc.image_of_continuousOn hγ_lip.continuousOn)
  have hcomp_lip : LipschitzOnWith (L * Mnn) (f ∘ γ) (uIcc 0 T) := by
    rw [uIcc_of_le hT.le]; exact hL.comp hγ_lip (Set.mapsTo_image γ _)
  exact hcomp_lip.absolutelyContinuousOnInterval

/-- Every continuously differentiable function `f : H → ℝ` with continuous gradient `∇f` has the
singleton conservative field `x ↦ {∇f x}`. -/
theorem isConservativeField_of_hasGradientAt [CompleteSpace H] {f : H → ℝ} {gradf : H → H}
    (hgrad : ∀ x : H, HasGradientAt f (gradf x) x) (hcont : Continuous gradf) :
    IsConservativeField f (fun x ↦ {gradf x}) := by
  have hloc : ∀ x : H, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L f (ball x r) := by
    intro x
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt 1 zero_lt_one
    refine ⟨r, hr, ⟨‖gradf x‖ + 1, by positivity⟩,
      (convex_ball x r).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
        (fun y _ ↦ (hgrad y).hasFDerivAt.hasFDerivWithinAt) fun y hy ↦ ?_⟩
    have hlt := hball (mem_ball.mp hy); rw [dist_eq_norm] at hlt
    change ‖(InnerProductSpace.toDual ℝ H) (gradf y)‖ ≤ ‖gradf x‖ + 1
    rw [LinearIsometryEquiv.norm_map]; linarith [norm_sub_norm_le (gradf y) (gradf x)]
  intro T hT γ v hM hv hrep
  have hcomp_ac := comp_absolutelyContinuousOnInterval_of_locallyLipschitz hloc hT hM hv hrep
  refine ⟨deriv (f ∘ γ), hcomp_ac.intervalIntegrable_deriv, fun t ht ↦ ?_, ?_⟩
  · have hsub : AbsolutelyContinuousOnInterval (f ∘ γ) 0 t :=
      hcomp_ac.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right ht.2)
    have hftc := hsub.integral_deriv_eq_sub
    simp only [Function.comp_apply] at hftc
    linarith
  · filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv hrep] with t hdt d hd
    rw [Set.mem_singleton_iff] at hd; subst hd
    have hchain : HasDerivAt (f ∘ γ) ⟪gradf (γ t), v t⟫_ℝ t := by
      simpa only [InnerProductSpace.toDual_apply_apply] using
        (hgrad (γ t)).hasFDerivAt.comp_hasDerivAt t hdt
    exact hchain.deriv

/-- Every locally Lipschitz function `f : H → ℝ` has its convex subdifferential
`TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal))` as a conservative set-valued field. -/
theorem isConservativeField_subdifferential_of_convex [CompleteSpace H] {f : H → ℝ}
    (hloc : ∀ x : H, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L f (ball x r)) :
    IsConservativeField f
      (fun x ↦ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x) := by
  intro T hT γ v hM hv hrep
  have hcomp_ac := comp_absolutelyContinuousOnInterval_of_locallyLipschitz hloc hT hM hv hrep
  refine ⟨deriv (f ∘ γ), hcomp_ac.intervalIntegrable_deriv, fun t ht ↦ ?_, ?_⟩
  · have hsub : AbsolutelyContinuousOnInterval (f ∘ γ) 0 t :=
      hcomp_ac.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right ht.2)
    have hftc := hsub.integral_deriv_eq_sub
    simp only [Function.comp_apply] at hftc
    linarith
  · have hae_fg : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), DifferentiableAt ℝ (f ∘ γ) t := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hcomp_ac.ae_differentiableAt] with t ht htmem
      exact ht (by rwa [uIcc_of_le hT.le])
    filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv hrep, hae_fg]
      with t hdt hdiff d hd
    have hsubg : ∀ y : H, f (γ t) + ⟪y - γ t, d⟫_ℝ ≤ f y := by
      simpa only [innerₗ_apply_apply] using (TauCeti.mem_subdifferential_coe_iff (innerₗ H) f).mp hd
    have hge : ⟪d, v t⟫_ℝ ≤ deriv (f ∘ γ) t := by
      refine le_of_tendsto_of_tendsto
        ((continuous_const.inner (𝕜 := ℝ) continuous_id).continuousAt.tendsto.comp
          (tendsto_right_slope_of_hasDerivAt hdt))
        (tendsto_right_slope_of_hasDerivAt hdiff.hasDerivAt) ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      dsimp only [Function.comp_apply, id_eq]
      rw [inner_smul_right, real_inner_comm, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (by linarith [hsubg (γ (t + h))]) (inv_nonneg.mpr hh.le)
    have hle : deriv (f ∘ γ) t ≤ ⟪d, v t⟫_ℝ := by
      refine le_of_tendsto_of_tendsto
        (tendsto_left_slope_of_hasDerivAt hdiff.hasDerivAt)
        ((continuous_const.inner (𝕜 := ℝ) continuous_id).continuousAt.tendsto.comp
          (tendsto_left_slope_of_hasDerivAt hdt)) ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      dsimp only [Function.comp_apply, id_eq]
      rw [inner_smul_right, real_inner_comm, smul_eq_mul, inv_neg]
      have hmul := mul_le_mul_of_nonpos_left
        (show ⟪γ (t - h) - γ t, d⟫_ℝ ≤ f (γ (t - h)) - f (γ t) by linarith [hsubg (γ (t - h))])
        (neg_nonpos.mpr (inv_nonneg.mpr hh.le))
      simpa only [neg_mul] using hmul
    exact le_antisymm hle hge

/-- Shrinking the set-valued map preserves `ODE.IsConservativeField`. -/
theorem IsConservativeField.mono {f : H → ℝ} {D D' : H → Set H}
    (hf : IsConservativeField f D) (hsub : ∀ x : H, D' x ⊆ D x) :
    IsConservativeField f D' := by
  intro T hT γ v hM hv hrep
  obtain ⟨g, hg_int, hg_rep, hg_ae⟩ := hf T hT γ v hM hv hrep
  exact ⟨g, hg_int, hg_rep, hg_ae.mono fun t ht d hd ↦ ht d (hsub (γ t) hd)⟩

/-- Sum rule for conservative set-valued fields: `D₁ + D₂` is a conservative field for `f₁ + f₂`.
-/
theorem IsConservativeField.add {f₁ f₂ : H → ℝ} {D₁ D₂ : H → Set H}
    (h₁ : IsConservativeField f₁ D₁) (h₂ : IsConservativeField f₂ D₂) :
    IsConservativeField (fun x ↦ f₁ x + f₂ x) (fun x ↦ D₁ x + D₂ x) := by
  intro T hT γ v hM hv hrep
  obtain ⟨g₁, hg₁_int, hg₁_rep, hg₁_ae⟩ := h₁ T hT γ v hM hv hrep
  obtain ⟨g₂, hg₂_int, hg₂_rep, hg₂_ae⟩ := h₂ T hT γ v hM hv hrep
  refine ⟨fun t ↦ g₁ t + g₂ t, hg₁_int.add hg₂_int, fun t ht ↦ ?_, ?_⟩
  · dsimp only
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT.le])
    rw [intervalIntegral.integral_add (hg₁_int.mono_set hsub) (hg₂_int.mono_set hsub),
      hg₁_rep t ht, hg₂_rep t ht]
    ring
  · filter_upwards [hg₁_ae, hg₂_ae] with t ht₁ ht₂ d hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Set.mem_add.mp hd
    rw [inner_add_left, ht₁ d₁ hd₁, ht₂ d₂ hd₂]

/-- Scalar multiplication rule for conservative set-valued fields. -/
theorem IsConservativeField.smul {f : H → ℝ} {D : H → Set H} (c : ℝ)
    (hf : IsConservativeField f D) :
    IsConservativeField (fun x ↦ c * f x) (fun x ↦ c • D x) := by
  intro T hT γ v hM hv hrep
  obtain ⟨g, hg_int, hg_rep, hg_ae⟩ := hf T hT γ v hM hv hrep
  refine ⟨fun t ↦ c * g t, hg_int.const_mul c, fun t ht ↦ ?_, ?_⟩
  · dsimp only; rw [intervalIntegral.integral_const_mul, hg_rep t ht]; ring
  · filter_upwards [hg_ae] with t ht d hd
    obtain ⟨d₀, hd₀, rfl⟩ := Set.mem_smul_set.mp hd
    rw [real_inner_smul_left, ht d₀ hd₀]

/-- Negation rule for conservative set-valued fields. -/
theorem IsConservativeField.neg {f : H → ℝ} {D : H → Set H}
    (hf : IsConservativeField f D) :
    IsConservativeField (fun x ↦ -f x) (fun x ↦ -D x) := by
  have heq : (fun x ↦ -D x) = (fun x ↦ (-1 : ℝ) • D x) := by
    funext x; ext v
    simp only [Set.mem_neg, Set.mem_smul_set, neg_one_smul]
    exact ⟨fun h ↦ ⟨-v, h, neg_neg v⟩, fun ⟨w, hw, hwv⟩ ↦ by simpa [← hwv] using hw⟩
  rw [heq]
  simpa only [neg_one_mul] using hf.smul (-1)

/-- Separable Euclidean product rule for conservative set-valued fields on `WithLp 2 (H₁ × H₂)`.
-/
theorem IsConservativeField.prod_withLp [CompleteSpace H₁] [CompleteSpace H₂]
    {f₁ : H₁ → ℝ} {D₁ : H₁ → Set H₁} {f₂ : H₂ → ℝ} {D₂ : H₂ → Set H₂}
    (h₁ : IsConservativeField f₁ D₁) (h₂ : IsConservativeField f₂ D₂) :
    IsConservativeField (fun p : WithLp 2 (H₁ × H₂) ↦ f₁ p.ofLp.1 + f₂ p.ofLp.2)
      (fun p ↦ WithLp.toLp 2 '' (D₁ p.ofLp.1 ×ˢ D₂ p.ofLp.2)) := by
  intro T hT γ v ⟨M, hM⟩ hv hrep
  let p₁ : WithLp 2 (H₁ × H₂) →L[ℝ] H₁ :=
    (ContinuousLinearMap.fst ℝ H₁ H₂).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).toContinuousLinearMap
  let p₂ : WithLp 2 (H₁ × H₂) →L[ℝ] H₂ :=
    (ContinuousLinearMap.snd ℝ H₁ H₂).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).toContinuousLinearMap
  have hp₁_int : IntervalIntegrable (fun t ↦ (v t).ofLp.1) volume 0 T :=
    ⟨p₁.integrable_comp hv.1, p₁.integrable_comp hv.2⟩
  have hp₂_int : IntervalIntegrable (fun t ↦ (v t).ofLp.2) volume 0 T :=
    ⟨p₂.integrable_comp hv.1, p₂.integrable_comp hv.2⟩
  have hrep₁ : ∀ t ∈ Set.Icc 0 T,
      (γ t).ofLp.1 = (γ 0).ofLp.1 + ∫ s in (0 : ℝ)..t, (v s).ofLp.1 := by
    intro t ht
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT.le])
    have := congrArg p₁ (hrep t ht)
    rw [map_add, ← p₁.intervalIntegral_comp_comm (hv.mono_set hsub)] at this
    exact this
  have hrep₂ : ∀ t ∈ Set.Icc 0 T,
      (γ t).ofLp.2 = (γ 0).ofLp.2 + ∫ s in (0 : ℝ)..t, (v s).ofLp.2 := by
    intro t ht
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT.le])
    have := congrArg p₂ (hrep t ht)
    rw [map_add, ← p₂.intervalIntegral_comp_comm (hv.mono_set hsub)] at this
    exact this
  have hM₁ : ∃ M₁ : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖(v t).ofLp.1‖ ≤ M₁ :=
    ⟨max 0 M, hM.mono fun t ht ↦
      (WithLp.norm_fst_le (x := v t)).trans (ht.trans (le_max_right _ _))⟩
  have hM₂ : ∃ M₂ : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖(v t).ofLp.2‖ ≤ M₂ :=
    ⟨max 0 M, hM.mono fun t ht ↦
      (WithLp.norm_snd_le (x := v t)).trans (ht.trans (le_max_right _ _))⟩
  obtain ⟨g₁, hg₁_int, hg₁_rep, hg₁_ae⟩ :=
    h₁ T hT (fun t ↦ (γ t).ofLp.1) (fun t ↦ (v t).ofLp.1) hM₁ hp₁_int hrep₁
  obtain ⟨g₂, hg₂_int, hg₂_rep, hg₂_ae⟩ :=
    h₂ T hT (fun t ↦ (γ t).ofLp.2) (fun t ↦ (v t).ofLp.2) hM₂ hp₂_int hrep₂
  refine ⟨fun t ↦ g₁ t + g₂ t, hg₁_int.add hg₂_int, fun t ht ↦ ?_, ?_⟩
  · dsimp only
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT.le])
    rw [intervalIntegral.integral_add (hg₁_int.mono_set hsub) (hg₂_int.mono_set hsub),
      hg₁_rep t ht, hg₂_rep t ht]
    ring
  · filter_upwards [hg₁_ae, hg₂_ae] with t ht₁ ht₂ d hd
    obtain ⟨⟨d₁, d₂⟩, ⟨hd₁, hd₂⟩, rfl⟩ := hd
    rw [WithLp.prod_inner_apply, ht₁ d₁ hd₁, ht₂ d₂ hd₂]

/-- Integral chain rule for a conservative field along an essentially bounded AC curve with an a.e.
selector `d t ∈ D (γ t)`. -/
theorem IsConservativeField.integral_eq_sub {f : H → ℝ} {D : H → Set H}
    (hf : IsConservativeField f D) {T : ℝ} (hT : 0 < T) {γ v d : ℝ → H}
    (hM : ∃ M : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖v t‖ ≤ M)
    (hv : IntervalIntegrable v volume 0 T)
    (hrep : ∀ t ∈ Set.Icc 0 T, γ t = γ 0 + ∫ s in (0 : ℝ)..t, v s)
    (hd : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), d t ∈ D (γ t)) :
    IntervalIntegrable (fun t ↦ ⟪d t, v t⟫_ℝ) volume 0 T ∧
      ∀ t ∈ Set.Icc 0 T, f (γ t) = f (γ 0) + ∫ s in (0 : ℝ)..t, ⟪d s, v s⟫_ℝ := by
  obtain ⟨g, hg_int, hg_rep, hg_ae⟩ := hf T hT γ v hM hv hrep
  have hae_eq : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), g t = ⟪d t, v t⟫_ℝ := by
    filter_upwards [hg_ae, hd] with t hgt hdt; exact hgt (d t) hdt
  have hcongr_uIoc : g =ᵐ[volume.restrict (Set.uIoc 0 T)] fun t ↦ ⟪d t, v t⟫_ℝ := by
    rw [Set.uIoc_of_le hT.le]
    exact ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hae_eq
  refine ⟨hg_int.congr_ae hcongr_uIoc, fun t ht ↦ ?_⟩
  rw [hg_rep t ht]; congr 1
  refine intervalIntegral.integral_congr_ae ?_
  rw [ae_restrict_iff' measurableSet_Icc] at hae_eq
  filter_upwards [hae_eq] with s hs hsmem
  rw [Set.uIoc_of_le ht.1] at hsmem
  exact hs ⟨hsmem.1.le, hsmem.2.trans ht.2⟩

end ConservativeFields

/-! ## Lyapunov Functions for Differential Inclusions -/

section Lyapunov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Domain-restricted Lyapunov function `Ψ` for the differential inclusion
$\dot{\gamma} \in -H(\gamma)$ on `X` relative to a closed stable set `A`. -/
def IsDiffInclusionLyapunovOn (H : E → Set E) (X A : Set E) (Ψ : E → ℝ) : Prop :=
  IsClosed A ∧ ContinuousOn Ψ X ∧
    (∀ T > 0, ∀ γ : ℝ → E, IsDiffInclusionSolOn H T γ →
      (∀ t ∈ Set.Icc 0 T, γ t ∈ X) → γ 0 ∉ A → Ψ (γ T) < Ψ (γ 0)) ∧
    (∀ T > 0, ∀ γ : ℝ → E, IsDiffInclusionSolOn H T γ →
      (∀ t ∈ Set.Icc 0 T, γ t ∈ X) → γ 0 ∈ A → Ψ (γ T) ≤ Ψ (γ 0))

/-- Characterization of `ODE.IsDiffInclusionLyapunovOn`. -/
@[simp, grind =]
theorem isDiffInclusionLyapunovOn_iff {H : E → Set E} {X A : Set E} {Ψ : E → ℝ} :
    IsDiffInclusionLyapunovOn H X A Ψ ↔
      IsClosed A ∧ ContinuousOn Ψ X ∧
        (∀ T > 0, ∀ γ : ℝ → E, IsDiffInclusionSolOn H T γ →
          (∀ t ∈ Set.Icc 0 T, γ t ∈ X) → γ 0 ∉ A → Ψ (γ T) < Ψ (γ 0)) ∧
        (∀ T > 0, ∀ γ : ℝ → E, IsDiffInclusionSolOn H T γ →
          (∀ t ∈ Set.Icc 0 T, γ t ∈ X) → γ 0 ∈ A → Ψ (γ T) ≤ Ψ (γ 0)) :=
  Iff.rfl

/-- Global Lyapunov function `Ψ` for the differential inclusion $\dot{\gamma} \in -H(\gamma)$
relative to a closed stable set `A`. -/
def IsDiffInclusionLyapunov (H : E → Set E) (A : Set E) (Ψ : E → ℝ) : Prop :=
  IsClosed A ∧ Continuous Ψ ∧
    (∀ T > 0, ∀ γ : ℝ → E, IsDiffInclusionSolOn H T γ → γ 0 ∉ A → Ψ (γ T) < Ψ (γ 0)) ∧
    (∀ T > 0, ∀ γ : ℝ → E, IsDiffInclusionSolOn H T γ → γ 0 ∈ A → Ψ (γ T) ≤ Ψ (γ 0))

/-- Characterization of `ODE.IsDiffInclusionLyapunov`. -/
@[simp, grind =]
theorem isDiffInclusionLyapunov_iff {H : E → Set E} {A : Set E} {Ψ : E → ℝ} :
    IsDiffInclusionLyapunov H A Ψ ↔
      IsClosed A ∧ Continuous Ψ ∧
        (∀ T > 0, ∀ γ : ℝ → E, IsDiffInclusionSolOn H T γ → γ 0 ∉ A → Ψ (γ T) < Ψ (γ 0)) ∧
        (∀ T > 0, ∀ γ : ℝ → E, IsDiffInclusionSolOn H T γ → γ 0 ∈ A → Ψ (γ T) ≤ Ψ (γ 0)) :=
  Iff.rfl

/-- A global Lyapunov function is a domain-restricted Lyapunov function on any subset `X`. -/
theorem IsDiffInclusionLyapunov.isDiffInclusionLyapunovOn {H : E → Set E} {A : Set E} {Ψ : E → ℝ}
    (hΨ : IsDiffInclusionLyapunov H A Ψ) (X : Set E) :
    IsDiffInclusionLyapunovOn H X A Ψ :=
  ⟨hΨ.1, hΨ.2.1.continuousOn, fun T hT γ hγ _ h0 ↦ hΨ.2.2.1 T hT γ hγ h0,
    fun T hT γ hγ _ h0 ↦ hΨ.2.2.2 T hT γ hγ h0⟩

/-- Equivalence between `ODE.IsDiffInclusionLyapunov` and `ODE.IsDiffInclusionLyapunovOn` on
`Set.univ`. -/
theorem isDiffInclusionLyapunov_iff_on_univ {H : E → Set E} {A : Set E} {Ψ : E → ℝ} :
    IsDiffInclusionLyapunov H A Ψ ↔ IsDiffInclusionLyapunovOn H Set.univ A Ψ := by
  simp [IsDiffInclusionLyapunov, IsDiffInclusionLyapunovOn, continuousOn_univ]

/-- Along any finite-horizon differential inclusion solution `γ` in `X`, a Lyapunov function `Ψ` is
monotonically nonincreasing: `Ψ (γ t) ≤ Ψ (γ s)` for `0 ≤ s ≤ t ≤ T`. -/
theorem IsDiffInclusionLyapunovOn.antitone {H : E → Set E} {X A : Set E} {Ψ : E → ℝ}
    (hΨ : IsDiffInclusionLyapunovOn H X A Ψ) {T : ℝ} {γ : ℝ → E}
    (hγ : IsDiffInclusionSolOn H T γ) (hX : ∀ u ∈ Set.Icc 0 T, γ u ∈ X)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Ψ (γ t) ≤ Ψ (γ s) := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · have hshift : IsDiffInclusionSolOn H (t - s) (fun u ↦ γ (u + s)) := by
      have hmono : IsDiffInclusionSolOn H ((t - s) + s) γ := by
        simpa only [sub_add_cancel] using hγ.mono (by linarith) ht
      exact hmono.shift hs (sub_nonneg.mpr hst)
    have hX_shift : ∀ u ∈ Set.Icc 0 (t - s), γ (u + s) ∈ X := fun u hu ↦
      hX (u + s) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    by_cases hmem : γ s ∈ A
    · simpa [sub_add_cancel] using
        hΨ.2.2.2 (t - s) (sub_pos.mpr hlt) _ hshift hX_shift (by simpa using hmem)
    · exact (by simpa [sub_add_cancel] using
        hΨ.2.2.1 (t - s) (sub_pos.mpr hlt) _ hshift hX_shift (by simpa using hmem) :
        Ψ (γ t) < Ψ (γ s)).le

/-- Strict descent along a global solution `γ` in `X` starting outside `A`. -/
theorem IsDiffInclusionLyapunovOn.lt_of_isDiffInclusionSol {H : E → Set E} {X A : Set E}
    {Ψ : E → ℝ} (hΨ : IsDiffInclusionLyapunovOn H X A Ψ) {γ : ℝ → E}
    (hγ : IsDiffInclusionSol H γ) (hX : ∀ t ≥ 0, γ t ∈ X) (h0 : γ 0 ∉ A)
    {t : ℝ} (ht : 0 < t) : Ψ (γ t) < Ψ (γ 0) :=
  hΨ.2.2.1 t ht γ (hγ.2 t ht) (fun s hs ↦ hX s hs.1) h0

/-- Nonincrease along a global solution `γ` in `X` starting in `A`. -/
theorem IsDiffInclusionLyapunovOn.le_of_isDiffInclusionSol {H : E → Set E} {X A : Set E}
    {Ψ : E → ℝ} (hΨ : IsDiffInclusionLyapunovOn H X A Ψ) {γ : ℝ → E}
    (hγ : IsDiffInclusionSol H γ) (hX : ∀ t ≥ 0, γ t ∈ X) (h0 : γ 0 ∈ A)
    {t : ℝ} (ht : 0 ≤ t) : Ψ (γ t) ≤ Ψ (γ 0) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · exact le_rfl
  · exact hΨ.2.2.2 t hpos γ (hγ.2 t hpos) (fun s hs ↦ hX s hs.1) h0

/-- **Integral dissipation sufficiency criterion**: if `φ : E → ℝ` is continuous and nonnegative on
`X`, strictly positive on `X \ A`, and satisfies `Ψ (γ T) - Ψ (γ 0) ≤ - ∫ s in 0..T, φ (γ s)` along
every finite-horizon solution `γ` staying in `X`, then `Ψ` is a Lyapunov function on `X` relative
to `A`. -/
theorem isDiffInclusionLyapunovOn_of_integral_dissipation {H : E → Set E} {X A : Set E}
    {Ψ φ : E → ℝ} (hA : IsClosed A) (hΨ_cont : ContinuousOn Ψ X) (hφ_cont : ContinuousOn φ X)
    (hφ_nn : ∀ x ∈ X, 0 ≤ φ x) (hφ_pos : ∀ x ∈ X, x ∉ A → 0 < φ x)
    (hdiss : ∀ T > 0, ∀ γ : ℝ → E, IsDiffInclusionSolOn H T γ →
      (∀ t ∈ Set.Icc 0 T, γ t ∈ X) → Ψ (γ T) - Ψ (γ 0) ≤ - ∫ s in (0 : ℝ)..T, φ (γ s)) :
    IsDiffInclusionLyapunovOn H X A Ψ := by
  refine ⟨hA, hΨ_cont, fun T hT γ hγ hX h0 ↦ ?_, fun T hT γ hγ hX _ ↦ ?_⟩
  · have hγ_cont : ContinuousOn γ (Set.Icc 0 T) :=
      IsAbsolutelyContinuousOn.continuousOn hT.le ⟨hγ.choose, hγ.choose_spec.1, hγ.choose_spec.2.1⟩
    have hint_pos : 0 < ∫ s in (0 : ℝ)..T, φ (γ s) :=
      intervalIntegral.integral_pos hT (hφ_cont.comp hγ_cont hX)
        (fun s hs ↦ hφ_nn (γ s) (hX s (Set.Ioc_subset_Icc_self hs)))
        ⟨0, ⟨le_rfl, hT.le⟩, hφ_pos (γ 0) (hX 0 ⟨le_rfl, hT.le⟩) h0⟩
    linarith [hdiss T hT γ hγ hX]
  · have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..T, φ (γ s) :=
      intervalIntegral.integral_nonneg hT.le fun s hs ↦ hφ_nn (γ s) (hX s hs)
    linarith [hdiss T hT γ hγ hX]

end Lyapunov

/-! ## Non-Vacuity Witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `[Nontrivial]` positive and negative witnesses for `ODE.IsMarchaudMap`. -/
theorem exists_isMarchaudMap_and_not :
    (∃ H : E → Set E, IsMarchaudMap H) ∧ (∃ H : E → Set E, ¬ IsMarchaudMap H) :=
  ⟨⟨fun _ ↦ {0}, isMarchaudMap_singleton_of_continuous continuous_const⟩,
    ⟨fun _ ↦ ∅, fun h ↦ by simpa using h.nonempty 0⟩⟩

variable [Nontrivial E]

/-- `[Nontrivial]` positive and negative witnesses for `ODE.IsLocallyBoundedSetValued`. -/
theorem exists_isLocallyBoundedSetValued_and_not :
    (∃ H : E → Set E, IsLocallyBoundedSetValued H) ∧
      (∃ H : E → Set E, ¬ IsLocallyBoundedSetValued H) := by
  refine ⟨⟨fun _ ↦ {0}, fun _ ↦ ⟨Set.univ, Filter.univ_mem, 0, fun _ _ v hv ↦ by
    rw [Set.mem_singleton_iff] at hv; simp [hv]⟩⟩, ⟨fun _ ↦ Set.univ, fun h ↦ ?_⟩⟩
  obtain ⟨U, hU, M, hM⟩ := h 0
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let c : ℝ := (max 0 M + 1) / ‖v‖
  have hle := hM 0 (mem_of_mem_nhds hU) (c • v) trivial
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hle
  have heq : c * ‖v‖ = max 0 M + 1 := div_mul_cancel₀ _ hnorm.ne'
  linarith [le_max_right (0 : ℝ) M]

/-- `[Nontrivial]` positive and negative witnesses for `ODE.HasClosedGraphSetValued`. -/
theorem exists_hasClosedGraphSetValued_and_not :
    (∃ H : E → Set E, HasClosedGraphSetValued H) ∧
      (∃ H : E → Set E, ¬ HasClosedGraphSetValued H) := by
  classical
  refine ⟨⟨fun _ ↦ Set.univ, by simp [HasClosedGraphSetValued]⟩, ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun x ↦ if x = 0 then {0} else {v}, fun hclosed ↦ ?_⟩
  have hxs : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • v) atTop (𝓝 (0 : E)) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [zero_smul] using h0.smul_const v
  have hmem : ∀ n : ℕ, v ∈ (if ((n : ℝ) + 1)⁻¹ • v = 0 then ({0} : Set E) else {v}) := by
    intro n
    have hne : ((n : ℝ) + 1)⁻¹ • v ≠ 0 := smul_ne_zero (inv_ne_zero (by positivity)) hv
    rw [ite_eq_right hne]; exact Set.mem_singleton v
  have hv0 := hclosed.mem_of_tendsto hxs tendsto_const_nhds hmem
  rw [ite_eq_left rfl, Set.mem_singleton_iff] at hv0
  exact hv hv0

omit [NormedSpace ℝ E] [Nontrivial E] in
/-- Helper: indicator curve `t ↦ if t = 0 then 0 else v` (`v ≠ 0`) is not continuous on `[0, 1]`. -/
private lemma not_continuousOn_step_indicator {v : E} (hv : v ≠ 0) :
    ¬ ContinuousOn (fun t : ℝ ↦ if t = 0 then (0 : E) else v) (Set.Icc 0 1) := by
  intro hcont
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[Set.Icc (0 : ℝ) 1] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      Eventually.of_forall fun n ↦ ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩⟩
  have h1 : Tendsto (fun n : ℕ ↦ if ((n : ℝ) + 1)⁻¹ = 0 then (0 : E) else v) atTop (𝓝 (0 : E)) := by
    have h := (hcont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp hlim
    simpa only [Function.comp_def, ↓reduceIte] using h
  have h2 : Tendsto (fun n : ℕ ↦ if ((n : ℝ) + 1)⁻¹ = 0 then (0 : E) else v) atTop (𝓝 v) :=
    tendsto_const_nhds.congr fun n ↦ by rw [ite_eq_right (inv_ne_zero (by positivity))]
  exact hv (tendsto_nhds_unique h1 h2).symm

/-- `[Nontrivial]` positive and negative witnesses for `ODE.IsAbsolutelyContinuousOn`. -/
theorem exists_isAbsolutelyContinuousOn_and_not :
    (∃ γ : ℝ → E, IsAbsolutelyContinuousOn γ 0 1) ∧
      (∃ γ : ℝ → E, ¬ IsAbsolutelyContinuousOn γ 0 1) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨⟨fun _ ↦ 0, fun _ ↦ 0, intervalIntegrable_const, fun _ _ ↦ by simp⟩,
    ⟨fun t ↦ if t = 0 then 0 else v, fun hac ↦
      not_continuousOn_step_indicator hv (hac.continuousOn zero_le_one)⟩⟩

/-- `[Nontrivial]` positive and negative witnesses for `ODE.IsDiffInclusionSol`. -/
theorem exists_isDiffInclusionSol_and_not :
    (∃ (H : E → Set E) (γ : ℝ → E), IsDiffInclusionSol H γ) ∧
      (∃ (H : E → Set E) (γ : ℝ → E), ¬ IsDiffInclusionSol H γ) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨⟨fun _ ↦ {0}, fun _ ↦ 0, continuousOn_const, fun _ _ ↦
      ⟨fun _ ↦ 0, intervalIntegrable_const, fun _ _ ↦ by simp,
        Eventually.of_forall fun _ ↦ by simp⟩⟩,
    ⟨fun _ ↦ {0}, fun t ↦ if t = 0 then 0 else v, fun h ↦
      not_continuousOn_step_indicator hv (h.1.mono fun _ ht ↦ ht.1)⟩⟩

omit [Nontrivial E] in
/-- Solutions of the linear contraction inclusion $\dot{\gamma} = -\gamma$ on `[0, T]` satisfy
`γ T = Real.exp (-T) • γ 0`. -/
private lemma eq_exp_neg_smul_of_sol_id [CompleteSpace E] {T : ℝ} (hT : 0 < T) {γ : ℝ → E}
    (hγ : IsDiffInclusionSolOn (fun x ↦ {x}) T γ) :
    γ T = Real.exp (-T) • γ 0 := by
  obtain ⟨v, hv, hrep, hae⟩ := hγ
  have hcont : ContinuousOn γ (Set.Icc 0 T) :=
    IsAbsolutelyContinuousOn.continuousOn hT.le ⟨v, hv, hrep⟩
  have hveq : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), v t = -γ t :=
    hae.mono fun t ht ↦ by rw [Set.mem_singleton_iff] at ht; simpa using congrArg Neg.neg ht
  have hrep_neg : ∀ t ∈ Set.Icc 0 T, γ t = γ 0 + ∫ s in (0 : ℝ)..t, -γ s := by
    intro t ht
    rw [hrep t ht]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    rw [ae_restrict_iff' measurableSet_Icc] at hveq
    filter_upwards [hveq] with s hs hsmem
    rw [Set.uIoc_of_le ht.1] at hsmem; exact hs ⟨hsmem.1.le, hsmem.2.trans ht.2⟩
  have hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt γ (-γ t) t := by
    intro t ht
    have hcont_neg : ContinuousOn (fun s ↦ -γ s) (Set.uIcc 0 T) := by
      rw [uIcc_of_le hT.le]; exact hcont.neg
    have hc : ContinuousAt (fun s ↦ -γ s) t :=
      hcont_neg.continuousAt (by rw [uIcc_of_le hT.le]; exact Icc_mem_nhds ht.1 ht.2)
    have hsub : IntervalIntegrable (fun s ↦ -γ s) volume 0 t :=
      hcont_neg.intervalIntegrable.mono_set
        (Set.uIcc_subset_uIcc left_mem_uIcc
          (by rw [uIcc_of_le hT.le]; exact Set.Ioo_subset_Icc_self ht))
    have hmeas : StronglyMeasurableAtFilter (fun s ↦ -γ s) (𝓝 t) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (hcont_neg.mono (by rw [uIcc_of_le hT.le]; exact Set.Ioo_subset_Icc_self)) t ht
    have h1 : HasDerivAt (fun x ↦ γ 0 + ∫ s in (0 : ℝ)..x, -γ s) (-γ t) t := by
      convert (hasDerivAt_const t (γ 0)).add
        (intervalIntegral.integral_hasDerivAt_right hsub hmeas hc) using 1
      simp
    exact h1.congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun x hx ↦
        hrep_neg x (Set.Ioo_subset_Icc_self hx))
  let F : ℝ → E := fun s ↦ Real.exp s • γ s
  have hF_cont : ContinuousOn F (Set.Icc 0 T) := (Real.continuous_exp.continuousOn).smul hcont
  have hF_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt F 0 t := fun t ht ↦ by
    convert (Real.hasDerivAt_exp t).smul (hderiv t ht) using 1
    rw [smul_neg, neg_add_cancel]
  have hF_const_Ioo : ∀ x ∈ Set.Ioo 0 T, ∀ y ∈ Set.Ioo 0 T, F x = F y := fun x hx y hy ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht ↦ (hF_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hF_deriv t ht).deriv) hx hy
  have hmid : T / 2 ∈ Set.Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  have hFT : F T = F (T / 2) := by
    have h1 : Tendsto F (𝓝[Set.Ioo 0 T] T) (𝓝 (F T)) :=
      (hF_cont T ⟨hT.le, le_rfl⟩).tendsto.mono_left (nhdsWithin_mono T Set.Ioo_subset_Icc_self)
    have h2 : Tendsto F (𝓝[Set.Ioo 0 T] T) (𝓝 (F (T / 2))) :=
      tendsto_const_nhds.congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (hF_const_Ioo x hx _ hmid).symm)
    have hne : (𝓝[Set.Ioo 0 T] T).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hT.ne]
      exact ⟨hT.le, le_rfl⟩
    exact tendsto_nhds_unique h1 h2
  have hF0 : F 0 = F (T / 2) := by
    have h1 : Tendsto F (𝓝[Set.Ioo 0 T] 0) (𝓝 (F 0)) :=
      (hF_cont 0 ⟨le_rfl, hT.le⟩).tendsto.mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
    have h2 : Tendsto F (𝓝[Set.Ioo 0 T] 0) (𝓝 (F (T / 2))) :=
      tendsto_const_nhds.congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (hF_const_Ioo x hx _ hmid).symm)
    have hne : (𝓝[Set.Ioo 0 T] 0).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hT.ne]
      exact ⟨le_rfl, hT.le⟩
    exact tendsto_nhds_unique h1 h2
  have hconst : Real.exp T • γ T = Real.exp 0 • γ 0 := hFT.trans hF0.symm
  rw [Real.exp_zero, one_smul] at hconst
  calc γ T = Real.exp (-T) • (Real.exp T • γ T) := by
        rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    _ = Real.exp (-T) • γ 0 := by rw [hconst]

/-- `[Nontrivial]` positive and negative witnesses for `ODE.IsDiffInclusionLyapunov`. -/
theorem exists_isDiffInclusionLyapunov_and_not [CompleteSpace E] :
    (∃ (H : E → Set E) (A : Set E) (Ψ : E → ℝ), IsDiffInclusionLyapunov H A Ψ) ∧
      (∃ (H : E → Set E) (A : Set E) (Ψ : E → ℝ), ¬ IsDiffInclusionLyapunov H A Ψ) := by
  refine ⟨⟨fun x ↦ {x}, {0}, fun x ↦ ‖x‖, isClosed_singleton, continuous_norm,
    fun T hT γ hγ h0 ↦ ?_, fun T hT γ hγ h0 ↦ ?_⟩, ?_⟩
  · dsimp only
    rw [eq_exp_neg_smul_of_sol_id hT hγ, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hpos : 0 < ‖γ 0‖ := norm_pos_iff.mpr (by simpa using h0)
    have hexp : Real.exp (-T) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT)
    nlinarith
  · dsimp only; rw [Set.mem_singleton_iff] at h0
    rw [eq_exp_neg_smul_of_sol_id hT hγ, h0, smul_zero]
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨fun _ ↦ {0}, {0}, fun _ ↦ 0, fun h ↦ ?_⟩
    have hsol : IsDiffInclusionSolOn (fun _ ↦ {(0 : E)}) 1 (fun _ ↦ v) :=
      ⟨fun _ ↦ 0, intervalIntegrable_const, fun _ _ ↦ by simp, Eventually.of_forall fun _ ↦ by simp⟩
    exact lt_irrefl (0 : ℝ) (h.2.2.1 1 zero_lt_one (fun _ ↦ v) hsol (by simpa using hv))

/-- `[Nontrivial]` positive and negative witnesses for `ODE.IsDiffInclusionLyapunovOn`. -/
theorem exists_isDiffInclusionLyapunovOn_and_not [CompleteSpace E] :
    (∃ (H : E → Set E) (X A : Set E) (Ψ : E → ℝ), IsDiffInclusionLyapunovOn H X A Ψ) ∧
      (∃ (H : E → Set E) (X A : Set E) (Ψ : E → ℝ), ¬ IsDiffInclusionLyapunovOn H X A Ψ) := by
  obtain ⟨⟨H₁, A₁, Ψ₁, h₁⟩, ⟨H₂, A₂, Ψ₂, h₂⟩⟩ :=
    exists_isDiffInclusionLyapunov_and_not (E := E)
  exact ⟨⟨H₁, Set.univ, A₁, Ψ₁, h₁.isDiffInclusionLyapunovOn Set.univ⟩,
    ⟨H₂, Set.univ, A₂, Ψ₂, fun h ↦ h₂ (isDiffInclusionLyapunov_iff_on_univ.mpr h)⟩⟩

end Witnesses

section ConservativeWitnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]

/-- `[Nontrivial]` positive and negative witnesses for `ODE.IsConservativeField`. -/
theorem exists_isConservativeField_and_not :
    (∃ (f : H → ℝ) (D : H → Set H), IsConservativeField f D) ∧
      (∃ (f : H → ℝ) (D : H → Set H), ¬ IsConservativeField f D) := by
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ {0}, fun _ _ _ _ _ _ _ ↦
    ⟨fun _ ↦ 0, intervalIntegrable_const, fun _ _ ↦ by simp,
      Eventually.of_forall fun _ d hd ↦ by simp [Set.mem_singleton_iff.mp hd]⟩⟩, ?_⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  refine ⟨fun _ ↦ 0, fun _ ↦ {v₀}, fun hcons ↦ ?_⟩
  have hrep : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v₀ = (0 : ℝ) • v₀ + ∫ _ in (0 : ℝ)..t, v₀ := fun t _ ↦ by
    rw [zero_smul, zero_add, intervalIntegral.integral_const, sub_zero]
  obtain ⟨g, _, hg_rep, hg_ae⟩ :=
    hcons 1 zero_lt_one (fun t ↦ t • v₀) (fun _ ↦ v₀)
      ⟨‖v₀‖, Eventually.of_forall fun _ ↦ le_rfl⟩ intervalIntegrable_const hrep
  have hg_const : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), g t = ⟪v₀, v₀⟫_ℝ :=
    hg_ae.mono fun _ ht ↦ ht v₀ (Set.mem_singleton v₀)
  have hint_eq : ∫ s in (0 : ℝ)..1, g s = ⟪v₀, v₀⟫_ℝ := by
    have hcongr : ∫ s in (0 : ℝ)..1, g s = ∫ _ in (0 : ℝ)..1, ⟪v₀, v₀⟫_ℝ := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [ae_restrict_iff' measurableSet_Icc] at hg_const
      filter_upwards [hg_const] with s hs hsmem
      rw [Set.uIoc_of_le zero_le_one] at hsmem
      exact hs ⟨hsmem.1.le, hsmem.2⟩
    rw [hcongr]; simp
  have h0 := hg_rep 1 ⟨zero_le_one, le_rfl⟩
  dsimp only at h0
  rw [hint_eq, zero_add] at h0
  have hpos : 0 < ⟪v₀, v₀⟫_ℝ := real_inner_self_pos.mpr hv₀
  linarith

end ConservativeWitnesses

end ODE
