/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Analysis/ODE/Krasovskii.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import OpenWorldRecursiveViability.Upstream.DifferentialInclusion
import OpenWorldRecursiveViability.Upstream.BasicCondition
import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import OpenWorldRecursiveViability.Upstream.TauConvexCaratheodory

/-!
# Outer Limit Sets and Krasovskii Set-Valued Regularization

This module develops sequential outer limits and Krasovskii set-valued regularization for
set-valued vector fields $F : E \to \mathcal{P}(E)$ relative to a constraint set $S \subseteq E$:

1. **Sequential outer limit set** (`ODE.outerLimitSet`): all limits $\lim_{n \to \infty} v_n$ with
   $v_n \in F(x_n)$, $x_n \in S$, and $x_n \to x$.
2. **Krasovskii regularization** (`ODE.krasovskiiRegularization`):
   $\mathcal{K}_S F(x) = \bigcap_{\delta > 0} \overline{\mathrm{co}} \bigcup_{y \in B(x,\delta)
   \cap S} F(y)$, with closed and convex values, outer semicontinuity, closed graph, and
   preservation of local boundedness.
3. **Carathéodory–Krasovskii identity on proper spaces**: compactness and nonemptiness of
   `outerLimitSet`, compactness of `convexHull ℝ (outerLimitSet F S x)`, the exact identity
   `krasovskiiRegularization F S x = convexHull ℝ (outerLimitSet F S x)`, and the Marchaud
   property `ODE.IsMarchaudMap (krasovskiiRegularization F Set.univ)`.

## Main declarations

- `ODE.outerLimitSet`, `ODE.outerLimitSet_def`, `ODE.mem_outerLimitSet_iff`.
- `ODE.krasovskiiRegularization`, `ODE.krasovskiiRegularization_def`,
  `ODE.mem_krasovskiiRegularization_iff`.
- `ODE.isClosed_krasovskiiRegularization`, `ODE.convex_krasovskiiRegularization`,
  `ODE.outerLimitSet_subset_krasovskiiRegularization`,
  `ODE.convexHull_outerLimitSet_subset_krasovskiiRegularization`.
- `ODE.isOuterSemicontinuousAt_krasovskiiRegularization`,
  `ODE.isOuterSemicontinuousOn_krasovskiiRegularization`,
  `ODE.hasClosedGraphSetValued_krasovskiiRegularization`.
- `ODE.isLocallyBounded_krasovskiiRegularization_of_isLocallyBoundedWithin`,
  `ODE.isLocallyBoundedOn_krasovskiiRegularization_of_isLocallyBoundedOn`,
  `ODE.isLocallyBounded_krasovskiiRegularization_of_isClosed`,
  `ODE.isLocallyBounded_krasovskiiRegularization`.
- `ODE.isClosed_outerLimitSet`, `ODE.isCompact_outerLimitSet`,
  `ODE.nonempty_outerLimitSet_of_nhds`, `ODE.nonempty_outerLimitSet`,
  `ODE.isCompact_convexHull_outerLimitSet`,
  `ODE.krasovskiiRegularization_eq_convexHull_outerLimitSet`,
  `ODE.nonempty_krasovskiiRegularization`, `ODE.isMarchaudMap_krasovskiiRegularization`.
-/

section

open Filter Function Metric Set
open scoped Topology

namespace ODE

section OuterLimitBasic

variable {E : Type*} [TopologicalSpace E]

/-- Sequential outer limit set of `F : E → Set E` within `S : Set E` at `x : E`: all limit
points `v` of sequences `vs n ∈ F (xs n)` along sequences `xs n ∈ S` converging to `x`. -/
def outerLimitSet (F : E → Set E) (S : Set E) (x : E) : Set E :=
  {v : E | ∃ (xs vs : ℕ → E), (∀ n, xs n ∈ S) ∧ Tendsto xs atTop (𝓝 x) ∧
    (∀ n, vs n ∈ F (xs n)) ∧ Tendsto vs atTop (𝓝 v)}

/-- Definitional characterization of `ODE.outerLimitSet`. -/
theorem outerLimitSet_def (F : E → Set E) (S : Set E) (x : E) :
    outerLimitSet F S x =
      {v : E | ∃ (xs vs : ℕ → E), (∀ n, xs n ∈ S) ∧ Tendsto xs atTop (𝓝 x) ∧
        (∀ n, vs n ∈ F (xs n)) ∧ Tendsto vs atTop (𝓝 v)} :=
  rfl

/-- Membership characterization for `ODE.outerLimitSet`. -/
@[simp, grind =]
theorem mem_outerLimitSet_iff {F : E → Set E} {S : Set E} {x v : E} :
    v ∈ outerLimitSet F S x ↔
      ∃ (xs vs : ℕ → E), (∀ n, xs n ∈ S) ∧ Tendsto xs atTop (𝓝 x) ∧
        (∀ n, vs n ∈ F (xs n)) ∧ Tendsto vs atTop (𝓝 v) :=
  Iff.rfl

end OuterLimitBasic

section KrasovskiiBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Krasovskii regularization of `F : E → Set E` relative to `S : Set E` at `x : E`:
`⋂ δ > 0, closure (convexHull ℝ (⋃ y ∈ Metric.ball x δ ∩ S, F y))`. -/
def krasovskiiRegularization (F : E → Set E) (S : Set E) (x : E) : Set E :=
  ⋂ δ > (0 : ℝ), closure (convexHull ℝ (⋃ y ∈ Metric.ball x δ ∩ S, F y))

/-- Definitional characterization of `ODE.krasovskiiRegularization`. -/
theorem krasovskiiRegularization_def (F : E → Set E) (S : Set E) (x : E) :
    krasovskiiRegularization F S x =
      ⋂ δ > (0 : ℝ), closure (convexHull ℝ (⋃ y ∈ Metric.ball x δ ∩ S, F y)) :=
  rfl

/-- Membership characterization for `ODE.krasovskiiRegularization`. -/
@[simp, grind =]
theorem mem_krasovskiiRegularization_iff {F : E → Set E} {S : Set E} {x v : E} :
    v ∈ krasovskiiRegularization F S x ↔
      ∀ δ > (0 : ℝ), v ∈ closure (convexHull ℝ (⋃ y ∈ Metric.ball x δ ∩ S, F y)) := by
  simp [krasovskiiRegularization]

/-- Each value `krasovskiiRegularization F S x` is closed. -/
theorem isClosed_krasovskiiRegularization (F : E → Set E) (S : Set E) (x : E) :
    IsClosed (krasovskiiRegularization F S x) :=
  isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closure

/-- Each value `krasovskiiRegularization F S x` is convex. -/
theorem convex_krasovskiiRegularization (F : E → Set E) (S : Set E) (x : E) :
    Convex ℝ (krasovskiiRegularization F S x) :=
  convex_iInter fun _ ↦ convex_iInter fun _ ↦ (convex_convexHull ℝ _).closure

/-- Every sequential outer limit belongs to the Krasovskii regularization. -/
theorem outerLimitSet_subset_krasovskiiRegularization (F : E → Set E) (S : Set E) (x : E) :
    outerLimitSet F S x ⊆ krasovskiiRegularization F S x := by
  rintro v ⟨xs, vs, hxsS, hxs, hvsF, hvs⟩
  rw [mem_krasovskiiRegularization_iff]
  intro δ hδ
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hxs δ hδ
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hvs ε hε
  set N := max N₁ N₂
  have hxN : xs N ∈ Metric.ball x δ ∩ S := ⟨hN₁ N (le_max_left _ _), hxsS N⟩
  refine ⟨vs N, subset_convexHull ℝ _ (Set.mem_biUnion hxN (hvsF N)), ?_⟩
  rw [dist_comm]; exact hN₂ N (le_max_right _ _)

/-- The convex hull of `outerLimitSet F S x` is contained in `krasovskiiRegularization F S x`. -/
theorem convexHull_outerLimitSet_subset_krasovskiiRegularization
    (F : E → Set E) (S : Set E) (x : E) :
    convexHull ℝ (outerLimitSet F S x) ⊆ krasovskiiRegularization F S x :=
  convexHull_min (outerLimitSet_subset_krasovskiiRegularization F S x)
    (convex_krasovskiiRegularization F S x)

/-- The Krasovskii regularization `krasovskiiRegularization F S` is outer semicontinuous at every
point `x : E`. -/
theorem isOuterSemicontinuousAt_krasovskiiRegularization (F : E → Set E) (S : Set E) (x : E) :
    Dynamics.IsOuterSemicontinuousAt (krasovskiiRegularization F S) x := by
  intro xs vs v hxs hmem hvs
  rw [mem_krasovskiiRegularization_iff]
  intro δ hδ
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hxs (δ / 2) (half_pos hδ)
  have hsub : ∀ n ≥ N₁,
      krasovskiiRegularization F S (xs n) ⊆
        closure (convexHull ℝ (⋃ y ∈ Metric.ball x δ ∩ S, F y)) := by
    intro n hn
    refine Set.Subset.trans (fun w hw ↦
      (mem_krasovskiiRegularization_iff.mp hw) (δ / 2) (half_pos hδ)) ?_
    refine closure_mono (convexHull_mono (Set.biUnion_subset_biUnion_left fun y hy ↦ ?_))
    refine ⟨?_, hy.2⟩
    have hyx : dist y x < δ := (dist_triangle y (xs n) x).trans_lt
      (by linarith [Metric.mem_ball.mp hy.1, hN₁ n hn])
    exact Metric.mem_ball.mpr hyx
  exact isClosed_closure.mem_of_tendsto hvs
    (eventually_atTop.mpr ⟨N₁, fun n hn ↦ hsub n hn (hmem n)⟩)

/-- The Krasovskii regularization `krasovskiiRegularization F S` is outer semicontinuous on `D`. -/
theorem isOuterSemicontinuousOn_krasovskiiRegularization (F : E → Set E) (S D : Set E) :
    Dynamics.IsOuterSemicontinuousOn (krasovskiiRegularization F S) D :=
  fun x _ ↦ (isOuterSemicontinuousAt_krasovskiiRegularization F S x).isOuterSemicontinuousWithinAt

/-- The Krasovskii regularization `krasovskiiRegularization F S` has closed graph on `E`. -/
theorem hasClosedGraphSetValued_krasovskiiRegularization (F : E → Set E) (S : Set E) :
    HasClosedGraphSetValued (krasovskiiRegularization F S) :=
  Dynamics.hasClosedGraphSetValued_iff_forall_isOuterSemicontinuousAt.mpr
    (isOuterSemicontinuousAt_krasovskiiRegularization F S)

/-- If `F` is locally bounded within `S` at `x`, then `krasovskiiRegularization F S` is locally
bounded at `x`. -/
theorem isLocallyBounded_krasovskiiRegularization_of_isLocallyBoundedWithin
    {F : E → Set E} {S : Set E} {x : E}
    (hF : Dynamics.IsLocallyBoundedSetValuedWithinAt F S x) :
    Dynamics.IsLocallyBoundedSetValuedWithinAt (krasovskiiRegularization F S) Set.univ x := by
  rw [Dynamics.isLocallyBoundedSetValuedWithinAt_iff_norm] at hF ⊢
  obtain ⟨U, hU, C, hC⟩ := hF
  obtain ⟨r, hr, hballU⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨Metric.ball x (r / 2), Metric.ball_mem_nhds x (half_pos hr), max C 0, ?_⟩
  intro z hz v hv
  have hsub : ⋃ y ∈ Metric.ball z (r / 2) ∩ S, F y ⊆ Metric.closedBall (0 : E) (max C 0) := by
    refine Set.iUnion₂_subset fun y hy w hw ↦ ?_
    have hyU : y ∈ U := hballU (Metric.mem_ball.mpr <| (dist_triangle y z x).trans_lt
      (by linarith [Metric.mem_ball.mp hy.1, Metric.mem_ball.mp hz.1]))
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hC y ⟨hyU, hy.2⟩ w hw).trans (le_max_left _ _)
  have hv_ball : v ∈ Metric.closedBall (0 : E) (max C 0) :=
    closure_minimal (convexHull_min hsub (convex_closedBall 0 (max C 0))) isClosed_closedBall
      (mem_krasovskiiRegularization_iff.mp hv (r / 2) (half_pos hr))
  simpa only [Metric.mem_closedBall, dist_zero_right] using hv_ball

/-- If `F` is locally bounded on `S`, then `krasovskiiRegularization F S` is locally bounded on `S`.
-/
theorem isLocallyBoundedOn_krasovskiiRegularization_of_isLocallyBoundedOn
    {F : E → Set E} {S : Set E} (hF : Dynamics.IsLocallyBoundedSetValuedOn F S) :
    Dynamics.IsLocallyBoundedSetValuedOn (krasovskiiRegularization F S) S :=
  fun x hx ↦ (isLocallyBounded_krasovskiiRegularization_of_isLocallyBoundedWithin
    (hF x hx)).mono (Set.subset_univ _)

/-- If `S` is closed and `F` is locally bounded on `S`, then `krasovskiiRegularization F S` is
locally bounded everywhere on `E`. -/
theorem isLocallyBounded_krasovskiiRegularization_of_isClosed
    {F : E → Set E} {S : Set E} (hS : IsClosed S)
    (hF : Dynamics.IsLocallyBoundedSetValuedOn F S) :
    IsLocallyBoundedSetValued (krasovskiiRegularization F S) := by
  rw [Dynamics.isLocallyBoundedSetValued_iff_on_univ, Dynamics.isLocallyBoundedSetValuedOn_iff]
  intro x _
  exact isLocallyBounded_krasovskiiRegularization_of_isLocallyBoundedWithin
    ((Dynamics.isLocallyBoundedSetValuedOn_iff_forall_of_isClosed hS).mp hF x)

/-- If `F` is locally bounded everywhere, then `krasovskiiRegularization F S` is locally bounded
everywhere for every `S`. -/
theorem isLocallyBounded_krasovskiiRegularization
    {F : E → Set E} (hF : IsLocallyBoundedSetValued F) (S : Set E) :
    IsLocallyBoundedSetValued (krasovskiiRegularization F S) := by
  rw [Dynamics.isLocallyBoundedSetValued_iff_on_univ] at hF ⊢
  intro x _
  exact isLocallyBounded_krasovskiiRegularization_of_isLocallyBoundedWithin
    ((hF x trivial).mono (Set.subset_univ _))

end KrasovskiiBasic

section OuterLimitClosed

variable {E : Type*} [PseudoMetricSpace E]

/-- On a pseudometric space, `outerLimitSet F S x` is closed. -/
theorem isClosed_outerLimitSet {F : E → Set E} {S : Set E} {x : E} :
    IsClosed (outerLimitSet F S x) := by
  refine IsSeqClosed.isClosed fun u v hu hlim ↦ ?_
  choose xs vs hxsS hxs hvsF hvs using fun n ↦ mem_outerLimitSet_iff.mp (hu n)
  have hstep : ∀ n : ℕ, ∃ k : ℕ, xs n k ∈ S ∧ dist (xs n k) x < 1 / ((n : ℝ) + 1) ∧
      ∃ w ∈ F (xs n k), dist w (u n) < 1 / ((n : ℝ) + 1) := fun n ↦ by
    have h1 := (hxs n).eventually (Metric.ball_mem_nhds x (by positivity : (0 : ℝ) < 1 / (n + 1)))
    have h2 := (hvs n).eventually (Metric.ball_mem_nhds (u n)
      (by positivity : (0 : ℝ) < 1 / (n + 1)))
    obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
    exact ⟨k, hxsS n k, Metric.mem_ball.mp hk1, vs n k, hvsF n k, Metric.mem_ball.mp hk2⟩
  choose ks hksS hks_dist ws hwsF hws_dist using hstep
  refine ⟨fun n ↦ xs n (ks n), ws, hksS, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, hwsF, ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ (hks_dist n).trans_le ?_⟩
    have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    exact (one_div_le_one_div_of_le (by positivity) hle).trans hN.le
  · rw [Metric.tendsto_atTop] at hlim ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hlim (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have h1 := hws_dist n
    have h2 : 1 / ((n : ℝ) + 1) < ε / 2 := by
      have hle : (N₂ : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right ((le_max_right _ _).trans hn) 1
      exact (one_div_le_one_div_of_le (by positivity) hle).trans_lt hN₂
    linarith [dist_triangle (ws n) (u n) v, hN₁ n ((le_max_left _ _).trans hn)]

end OuterLimitClosed

section KrasovskiiProper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

omit [NormedSpace ℝ E] in
/-- Under local boundedness within `S` at `x` on a proper space, `outerLimitSet F S x` is compact.
-/
theorem isCompact_outerLimitSet {F : E → Set E} {S : Set E} {x : E}
    (hF : Dynamics.IsLocallyBoundedSetValuedWithinAt F S x) :
    IsCompact (outerLimitSet F S x) := by
  rw [Dynamics.isLocallyBoundedSetValuedWithinAt_iff_norm] at hF
  obtain ⟨U, hU, C, hC⟩ := hF
  refine (isCompact_closedBall (0 : E) (max C 0)).of_isClosed_subset isClosed_outerLimitSet ?_
  rintro v ⟨xs, vs, hxsS, hxs, hvsF, hvs⟩
  have hev : ∀ᶠ n in atTop, ‖vs n‖ ≤ max C 0 := by
    filter_upwards [hxs.eventually hU] with n hn
    exact (hC (xs n) ⟨hn, hxsS n⟩ (vs n) (hvsF n)).trans (le_max_left _ _)
  simpa only [Metric.mem_closedBall, dist_zero_right] using le_of_tendsto hvs.norm hev

omit [NormedSpace ℝ E] in
/-- If `x ∈ closure S`, `F` is locally bounded within `S` at `x`, and `F` has nonempty values on
`U ∩ S` for some neighborhood `U` of `x`, then `outerLimitSet F S x` is nonempty. -/
theorem nonempty_outerLimitSet_of_nhds {F : E → Set E} {S U : Set E} {x : E}
    (hF : Dynamics.IsLocallyBoundedSetValuedWithinAt F S x) (hx : x ∈ closure S)
    (hU : U ∈ 𝓝 x) (hne : ∀ y ∈ U ∩ S, (F y).Nonempty) :
    (outerLimitSet F S x).Nonempty := by
  rw [Dynamics.isLocallyBoundedSetValuedWithinAt_iff_norm] at hF
  obtain ⟨V, hV, C, hC⟩ := hF
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU hV)
  have hseq : ∀ n : ℕ, ∃ y ∈ S, dist y x < min r (1 / ((n : ℝ) + 1)) := fun n ↦
    (Metric.mem_closure_iff.mp hx (min r (1 / ((n : ℝ) + 1))) (lt_min hr (by positivity))).imp
      fun y ⟨hyS, hxy⟩ ↦ ⟨hyS, by rwa [dist_comm]⟩
  choose xs hxsS hxs_dist using hseq
  have hxs_UV : ∀ n, xs n ∈ U ∩ V := fun n ↦ hball ((hxs_dist n).trans_le (min_le_left _ _))
  choose vs hvs using fun n ↦ hne (xs n) ⟨(hxs_UV n).1, hxsS n⟩
  have hvs_ball : ∀ n, vs n ∈ Metric.closedBall (0 : E) (max C 0) := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hC (xs n) ⟨(hxs_UV n).2, hxsS n⟩ (vs n) (hvs n)).trans (le_max_left _ _)
  obtain ⟨v, _, φ, hφ, hv_lim⟩ := (isCompact_closedBall (0 : E) (max C 0)).tendsto_subseq hvs_ball
  have hxs_lim : Tendsto xs atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ (hxs_dist n).trans_le ((min_le_right _ _).trans ?_)⟩
    have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    exact (one_div_le_one_div_of_le (by positivity) hle).trans hN.le
  exact ⟨v, fun k ↦ xs (φ k), fun k ↦ vs (φ k), fun k ↦ hxsS (φ k),
    hxs_lim.comp hφ.tendsto_atTop, fun k ↦ hvs (φ k), hv_lim⟩

omit [NormedSpace ℝ E] in
/-- If `x ∈ closure S`, `F` is locally bounded within `S` at `x`, and `F y` is nonempty for all
`y ∈ S`, then `outerLimitSet F S x` is nonempty. -/
theorem nonempty_outerLimitSet {F : E → Set E} {S : Set E} {x : E}
    (hF : Dynamics.IsLocallyBoundedSetValuedWithinAt F S x) (hx : x ∈ closure S)
    (hne : ∀ y ∈ S, (F y).Nonempty) :
    (outerLimitSet F S x).Nonempty :=
  nonempty_outerLimitSet_of_nhds hF hx Filter.univ_mem fun y hy ↦ hne y hy.2

/-- On a proper space, the convex hull of `outerLimitSet F S x` is compact whenever `F` is locally
bounded within `S` at `x`. -/
theorem isCompact_convexHull_outerLimitSet {F : E → Set E} {S : Set E} {x : E}
    (hF : Dynamics.IsLocallyBoundedSetValuedWithinAt F S x) :
    IsCompact (convexHull ℝ (outerLimitSet F S x)) := by
  have : FiniteDimensional ℝ E :=
    FiniteDimensional.of_isCompact_closedBall ℝ zero_lt_one (isCompact_closedBall (0 : E) 1)
  exact (isCompact_outerLimitSet hF).convexHull

/-- **Main Krasovskii identity**: on a proper real normed space, if `F` is locally bounded within
`S` at `x`, then `krasovskiiRegularization F S x = convexHull ℝ (outerLimitSet F S x)`. -/
theorem krasovskiiRegularization_eq_convexHull_outerLimitSet {F : E → Set E} {S : Set E} {x : E}
    (hF : Dynamics.IsLocallyBoundedSetValuedWithinAt F S x) :
    krasovskiiRegularization F S x = convexHull ℝ (outerLimitSet F S x) := by
  classical
  refine Subset.antisymm ?_ (convexHull_outerLimitSet_subset_krasovskiiRegularization F S x)
  have : FiniteDimensional ℝ E :=
    FiniteDimensional.of_isCompact_closedBall ℝ zero_lt_one (isCompact_closedBall (0 : E) 1)
  rw [Dynamics.isLocallyBoundedSetValuedWithinAt_iff_norm] at hF
  obtain ⟨U, hU, C, hC⟩ := hF
  obtain ⟨r, hr, hballU⟩ := Metric.mem_nhds_iff.mp hU
  intro v hv
  set m := Module.finrank ℝ E + 1
  have happrox : ∀ n : ℕ, ∃ w ∈ convexHull ℝ (⋃ y ∈ Metric.ball x (min r (1 / ((n : ℝ) + 1))) ∩ S,
      F y), dist w v < 1 / ((n : ℝ) + 1) := fun n ↦
    (Metric.mem_closure_iff.mp (mem_krasovskiiRegularization_iff.mp hv
      (min r (1 / ((n : ℝ) + 1))) (lt_min hr (by positivity))) (1 / ((n : ℝ) + 1))
      (by positivity)).imp fun w hw ↦ ⟨hw.1, by rw [dist_comm]; exact hw.2⟩
  choose ws hws_hull hws_dist using happrox
  have hrep : ∀ n : ℕ, ∃ (lam : Fin m → ℝ) (ys us : Fin m → E),
      (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧
      (∀ i, ys i ∈ Metric.ball x (min r (1 / ((n : ℝ) + 1))) ∩ S) ∧
      (∀ i, us i ∈ F (ys i)) ∧ ws n = ∑ i, lam i • us i := by
    intro n
    obtain ⟨ι, _, z, w, hzs, hz_aff, hw₀, hw₁, hwsum⟩ :=
      eq_pos_convex_span_of_mem_convexHull (hws_hull n)
    obtain ⟨i₀⟩ : Nonempty ι := by
      by_contra h
      simp [not_nonempty_iff.1 h] at hw₁
    have hcard : Fintype.card ι ≤ Fintype.card (Fin m) := by
      rw [Fintype.card_fin]
      exact hz_aff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
    have hzu : ∀ i : ι, ∃ y, y ∈ Metric.ball x (min r (1 / ((n : ℝ) + 1))) ∩ S ∧ z i ∈ F y := by
      intro i
      obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp (hzs (Set.mem_range_self i))
      exact ⟨y, hy, hzy⟩
    choose y₀ hy₀ hzy₀ using hzu
    refine ⟨Function.extend g w 0, Function.extend g y₀ (fun _ ↦ y₀ i₀),
      Function.extend g z (fun _ ↦ z i₀), fun j ↦ ?_, ?_, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · by_cases hj : ∃ i, g i = j
      · obtain ⟨i, rfl⟩ := hj; rw [g.injective.extend_apply]; exact (hw₀ i).le
      · rw [Function.extend_apply' _ _ _ hj]; exact le_rfl
    · rw [← hw₁]
      exact (Fintype.sum_of_injective g g.injective w (Function.extend g w 0)
        (fun j hj ↦ Function.extend_apply' w (0 : Fin m → ℝ) j hj)
        fun i ↦ (g.injective.extend_apply w 0 i).symm).symm
    · by_cases hj : ∃ i, g i = j
      · obtain ⟨i, rfl⟩ := hj; rw [g.injective.extend_apply]; exact hy₀ i
      · rw [Function.extend_apply' _ _ _ hj]; exact hy₀ i₀
    · by_cases hj : ∃ i, g i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [g.injective.extend_apply, g.injective.extend_apply]
        exact hzy₀ i
      · rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj]; exact hzy₀ i₀
    · rw [← hwsum]
      exact Fintype.sum_of_injective g g.injective (fun i ↦ w i • z i)
        (fun j ↦ Function.extend g w 0 j • Function.extend g z (fun _ ↦ z i₀) j)
        (fun j hj ↦ by
          simp only [Function.extend_apply' w (0 : Fin m → ℝ) j hj, Pi.zero_apply, zero_smul])
        fun i ↦ by simp only [g.injective.extend_apply]
  choose lam ys us hlam_nn hlam_sum hys_mem hus_mem hws_eq using hrep
  let Kcomp : Set ((Fin m → ℝ) × (Fin m → E)) :=
    Set.univ.pi (fun _ ↦ Set.Icc 0 1) ×ˢ
      Set.univ.pi (fun _ ↦ Metric.closedBall (0 : E) (max C 0))
  have hKcomp : IsCompact Kcomp :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : E) (max C 0))
  have hmem_comp : ∀ n : ℕ, (lam n, us n) ∈ Kcomp := fun n ↦ ⟨fun i _ ↦ ⟨hlam_nn n i, by
    rw [← hlam_sum n]
    exact Finset.single_le_sum (fun j _ ↦ hlam_nn n j) (Finset.mem_univ i)⟩, fun i _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hyU : ys n i ∈ U :=
      hballU ((Metric.mem_ball.mp (hys_mem n i).1).trans_le (min_le_left _ _))
    exact (hC (ys n i) ⟨hyU, (hys_mem n i).2⟩ (us n i) (hus_mem n i)).trans (le_max_left _ _)⟩
  obtain ⟨⟨lam_lim, u_lim⟩, hlim_mem, φ, hφ_mono, hφ_lim⟩ := hKcomp.tendsto_subseq hmem_comp
  have hlam_lim : Tendsto (fun k ↦ lam (φ k)) atTop (𝓝 lam_lim) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hu_lim : Tendsto (fun k ↦ us (φ k)) atTop (𝓝 u_lim) :=
    continuous_snd.continuousAt.tendsto.comp hφ_lim
  have hu_outer : ∀ i : Fin m, u_lim i ∈ outerLimitSet F S x := fun i ↦ by
    refine ⟨fun k ↦ ys (φ k) i, fun k ↦ us (φ k) i, fun k ↦ (hys_mem (φ k) i).2, ?_,
      fun k ↦ hus_mem (φ k) i, (continuous_apply i).continuousAt.tendsto.comp hu_lim⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ (Metric.mem_ball.mp (hys_mem (φ k) i).1).trans_le
      ((min_le_right _ _).trans ?_)⟩
    have hle : (N : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (hk.trans (hφ_mono.id_le k)) 1
    exact (one_div_le_one_div_of_le (by positivity) hle).trans hN.le
  have hws_lim : Tendsto (fun k ↦ ws (φ k)) atTop (𝓝 v) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ (hws_dist (φ k)).trans_le ?_⟩
    have hle : (N : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (hk.trans (hφ_mono.id_le k)) 1
    exact (one_div_le_one_div_of_le (by positivity) hle).trans hN.le
  have hsum_lim : Tendsto (fun k ↦ ∑ i, lam (φ k) i • us (φ k) i) atTop
      (𝓝 (∑ i, lam_lim i • u_lim i)) :=
    (by fun_prop : Continuous fun p : (Fin m → ℝ) × (Fin m → E) ↦ ∑ i, p.1 i • p.2 i)
      |>.continuousAt.tendsto.comp (hlam_lim.prodMk_nhds hu_lim)
  have hlam_sum_lim : ∑ i, lam_lim i = 1 :=
    tendsto_nhds_unique ((by fun_prop : Continuous fun p : Fin m → ℝ ↦ ∑ i, p i)
      |>.continuousAt.tendsto.comp hlam_lim)
      (tendsto_const_nhds.congr fun k ↦ (hlam_sum (φ k)).symm)
  have hveq : v = ∑ i, lam_lim i • u_lim i :=
    tendsto_nhds_unique hws_lim (hsum_lim.congr fun k ↦ (hws_eq (φ k)).symm)
  rw [hveq]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ (hlim_mem.1 i trivial).1) hlam_sum_lim
    fun i _ ↦ subset_convexHull ℝ _ (hu_outer i)

/-- Under local boundedness within `S` at `x ∈ closure S` and nonempty values on `S` on a proper
space, `krasovskiiRegularization F S x` is nonempty. -/
theorem nonempty_krasovskiiRegularization {F : E → Set E} {S : Set E} {x : E}
    (hF : Dynamics.IsLocallyBoundedSetValuedWithinAt F S x) (hx : x ∈ closure S)
    (hne : ∀ y ∈ S, (F y).Nonempty) :
    (krasovskiiRegularization F S x).Nonempty :=
  (nonempty_outerLimitSet hF hx hne).mono (outerLimitSet_subset_krasovskiiRegularization F S x)

/-- On a proper real normed space, the Krasovskii regularization `krasovskiiRegularization F univ`
of any locally bounded, nonempty-valued map `F` is a Marchaud map. -/
theorem isMarchaudMap_krasovskiiRegularization {F : E → Set E}
    (hF : IsLocallyBoundedSetValued F) (hne : ∀ x : E, (F x).Nonempty) :
    IsMarchaudMap (krasovskiiRegularization F Set.univ) := by
  refine ⟨fun x ↦ nonempty_krasovskiiRegularization ?_ (by simp) fun y _ ↦ hne y,
    convex_krasovskiiRegularization F Set.univ,
    hasClosedGraphSetValued_krasovskiiRegularization F Set.univ,
    isLocallyBounded_krasovskiiRegularization hF Set.univ⟩
  exact ((Dynamics.isLocallyBoundedSetValued_iff_on_univ.mp hF) x trivial).mono (Set.subset_univ _)

end KrasovskiiProper

end ODE
