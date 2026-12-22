/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Analysis/ODE/MarchaudViability.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import OpenWorldRecursiveViability.Upstream.Krasovskii
import OpenWorldRecursiveViability.Upstream.NagumoViability
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

import OpenWorldRecursiveViability.Upstream.Caratheodory
import OpenWorldRecursiveViability.Upstream.PerturbedInclusion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Marchaud Viability Theory and Global Linear-Growth Extension

This module develops Marchaud viability theory for differential inclusions
$\dot{\gamma}(t) \in F(\gamma(t))$ constrained to a closed domain $S \subseteq E$, building on
`PaperLib.Analysis.ODE.Krasovskii` and `PaperLib.Analysis.ODE.NagumoViability`:

1. **Viable differential inclusion solutions and necessity** (`ODE.IsViableDiffInclusionSolOn`,
   `ODE.IsViableDiffInclusionSol`, `ODE.ae_deriv_mem_tangentConeAt_of_viable`): positive-sign
   viable solutions on $[0, T]$ and $[0, \infty)$ bridged to `ODE.IsDiffInclusionSolOn` /
   `ODE.IsDiffInclusionSol`, and almost-everywhere Bouligand tangent-cone necessity along viable
   absolutely continuous curves.
2. **Marchaud local viability theorem** (`ODE.exists_viableDiffInclusionSolOn_of_closedBall`,
   `ODE.exists_viableDiffInclusionSolOn_of_nhds`,
   `ODE.exists_viableDiffInclusionSolOn_of_on_domain`,
   `ODE.exists_viableDiffInclusionSolOn_of_isMarchaudMap`): Aubin–Cellina / Goebel–Sanfelice–Teel
   local viability via maximal-step Bouligand Euler polygonal approximations and cell averaging.
3. **Global solution extension under linear growth**
   (`ODE.exists_viableDiffInclusionSol_of_linearGrowth`): $L^1$ Grönwall a priori bounds, uniform
   time-step patching on $[0, 1]$, and global extension to $[0, \infty)$.
4. **Active and sharpness witnesses**: set-valued radial contraction inside the closed unit disk in
   `EuclideanSpace ℝ (Fin 2)` and sharpness counterexamples for the tangency, closedness, and
   linear-growth hypotheses.

## Main declarations

- `ODE.IsViableDiffInclusionSolOn`, `ODE.IsViableDiffInclusionSol`,
  `ODE.isViableDiffInclusionSolOn_iff_ae_hasDerivAt`, `ODE.ae_deriv_mem_tangentConeAt_of_viable`.
- `ODE.exists_viableDiffInclusionSolOn_of_closedBall`,
  `ODE.exists_viableDiffInclusionSolOn_of_nhds`,
  `ODE.exists_viableDiffInclusionSolOn_of_on_domain`,
  `ODE.exists_viableDiffInclusionSolOn_of_isMarchaudMap`, `ODE.isMarchaudMap_neg_iff`.
- `ODE.exists_viableDiffInclusionSol_of_linearGrowth`.
- `ODE.exists_viableDiffInclusionSol_closedBall_fin_two`,
  `ODE.marchaud_viability_tangency_sharp`, `ODE.marchaud_viability_closedness_sharp`,
  `ODE.marchaud_viability_linearGrowth_sharp`.
-/

section

open Filter Function intervalIntegral MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal Pointwise Topology InnerProductSpace

namespace ODE

/-! ## Viable Differential Inclusion Solutions and Necessity -/

section ViableSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `γ : ℝ → E` is a *viable finite-horizon solution* of $\dot{\gamma} \in F(\gamma)$ on
`S` over `[0, T]` if it solves `ODE.IsDiffInclusionSolOn (fun x ↦ -F x) T γ` and stays in `S` on
`Set.Icc 0 T`. -/
def IsViableDiffInclusionSolOn (F : E → Set E) (S : Set E) (T : ℝ) (γ : ℝ → E) : Prop :=
  IsDiffInclusionSolOn (fun x ↦ -F x) T γ ∧ ∀ t ∈ Set.Icc 0 T, γ t ∈ S

/-- Definitional characterization of `ODE.IsViableDiffInclusionSolOn`. -/
theorem isViableDiffInclusionSolOn_def (F : E → Set E) (S : Set E) (T : ℝ) (γ : ℝ → E) :
    IsViableDiffInclusionSolOn F S T γ =
      (IsDiffInclusionSolOn (fun x ↦ -F x) T γ ∧ ∀ t ∈ Set.Icc 0 T, γ t ∈ S) :=
  rfl

/-- Characterization of `ODE.IsViableDiffInclusionSolOn`. -/
@[simp, grind =]
theorem isViableDiffInclusionSolOn_iff {F : E → Set E} {S : Set E} {T : ℝ} {γ : ℝ → E} :
    IsViableDiffInclusionSolOn F S T γ ↔
      IsDiffInclusionSolOn (fun x ↦ -F x) T γ ∧ ∀ t ∈ Set.Icc 0 T, γ t ∈ S :=
  Iff.rfl

/-- Projection to `ODE.IsDiffInclusionSolOn` for `ODE.IsViableDiffInclusionSolOn`. -/
theorem IsViableDiffInclusionSolOn.isDiffInclusionSolOn {F : E → Set E} {S : Set E} {T : ℝ}
    {γ : ℝ → E} (h : IsViableDiffInclusionSolOn F S T γ) :
    IsDiffInclusionSolOn (fun x ↦ -F x) T γ :=
  h.1

/-- Projection to `ODE.IsAbsolutelyContinuousOn` for `ODE.IsViableDiffInclusionSolOn`. -/
theorem IsViableDiffInclusionSolOn.isAbsolutelyContinuousOn {F : E → Set E} {S : Set E} {T : ℝ}
    {γ : ℝ → E} (h : IsViableDiffInclusionSolOn F S T γ) :
    IsAbsolutelyContinuousOn γ 0 T :=
  ⟨h.1.choose, h.1.choose_spec.1, h.1.choose_spec.2.1⟩

/-- Viability projection for `ODE.IsViableDiffInclusionSolOn`. -/
theorem IsViableDiffInclusionSolOn.mem_set {F : E → Set E} {S : Set E} {T : ℝ} {γ : ℝ → E}
    (h : IsViableDiffInclusionSolOn F S T γ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : γ t ∈ S :=
  h.2 t ht

/-- On a complete space with `0 ≤ T`, `IsViableDiffInclusionSolOn F S T γ` is equivalent to
absolute continuity on `[0, T]`, viability `γ t ∈ S` on `[0, T]`, and almost-everywhere
`HasDerivAt γ (deriv γ t) t ∧ deriv γ t ∈ F (γ t)`. -/
theorem isViableDiffInclusionSolOn_iff_ae_hasDerivAt [CompleteSpace E] {F : E → Set E}
    {S : Set E} {T : ℝ} (hT : 0 ≤ T) {γ : ℝ → E} :
    IsViableDiffInclusionSolOn F S T γ ↔
      IsAbsolutelyContinuousOn γ 0 T ∧ (∀ t ∈ Set.Icc 0 T, γ t ∈ S) ∧
        ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
          HasDerivAt γ (deriv γ t) t ∧ deriv γ t ∈ F (γ t) := by
  constructor
  · rintro ⟨⟨v, hv, hrep, hae⟩, hS⟩
    refine ⟨⟨v, hv, hrep⟩, hS, ?_⟩
    filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt hT hv hrep, hae] with t hdt hmem
    rw [hdt.deriv]
    exact ⟨hdt, by simpa only [Set.mem_neg, neg_neg] using hmem⟩
  · rintro ⟨⟨v, hv, hrep⟩, hS, hae⟩
    refine ⟨⟨v, hv, hrep, ?_⟩, hS⟩
    filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt hT hv hrep, hae] with t hdt ⟨_, hmem⟩
    rw [Set.mem_neg, neg_neg, ← hdt.deriv]; exact hmem

/-- Subinterval restriction for `ODE.IsViableDiffInclusionSolOn`. -/
theorem IsViableDiffInclusionSolOn.mono {F : E → Set E} {S : Set E} {T₁ T₂ : ℝ} {γ : ℝ → E}
    (h : IsViableDiffInclusionSolOn F S T₂ γ) (h0 : 0 ≤ T₁) (h12 : T₁ ≤ T₂) :
    IsViableDiffInclusionSolOn F S T₁ γ :=
  ⟨h.1.mono h0 h12, fun t ht ↦ h.2 t ⟨ht.1, ht.2.trans h12⟩⟩

/-- Time-shift invariance for `ODE.IsViableDiffInclusionSolOn`. -/
theorem IsViableDiffInclusionSolOn.shift {F : E → Set E} {S : Set E} {T s : ℝ} {γ : ℝ → E}
    (hs : 0 ≤ s) (hT : 0 ≤ T) (h : IsViableDiffInclusionSolOn F S (T + s) γ) :
    IsViableDiffInclusionSolOn F S T (fun t ↦ γ (t + s)) :=
  ⟨h.1.shift hs hT, fun t ht ↦ h.2 (t + s) ⟨add_nonneg ht.1 hs, by linarith [ht.2]⟩⟩

/-- Congruence on `Set.Icc 0 T` for `ODE.IsDiffInclusionSolOn`. -/
private lemma isDiffInclusionSolOn_congr {H : E → Set E} {T : ℝ} (hT : 0 ≤ T) {γ₁ γ₂ : ℝ → E}
    (heq : Set.EqOn γ₁ γ₂ (Set.Icc 0 T)) (h : IsDiffInclusionSolOn H T γ₁) :
    IsDiffInclusionSolOn H T γ₂ := by
  obtain ⟨v, hv, hrep, hae⟩ := h
  refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
  · rw [← heq ht, ← heq ⟨le_rfl, hT⟩]; exact hrep t ht
  · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
    rwa [← heq htmem]

/-- Concatenation of two finite-horizon viable solutions matching at `s ≥ 0`. -/
theorem IsViableDiffInclusionSolOn.concat {F : E → Set E} {S : Set E} {s T : ℝ}
    {γ₁ γ₂ : ℝ → E} (hs : 0 ≤ s) (hT : 0 ≤ T)
    (h₁ : IsViableDiffInclusionSolOn F S s γ₁) (h₂ : IsViableDiffInclusionSolOn F S T γ₂)
    (hmatch : γ₂ 0 = γ₁ s) :
    IsViableDiffInclusionSolOn F S (s + T) (fun t ↦ if t ≤ s then γ₁ t else γ₂ (t - s)) := by
  set γ : ℝ → E := fun t ↦ if t ≤ s then γ₁ t else γ₂ (t - s)
  have hγ_le : ∀ t ≤ s, γ t = γ₁ t := fun t ht ↦ ite_eq_left ht
  have hγ_ge : ∀ t ≥ s, γ t = γ₂ (t - s) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [γ, hmatch]
    · exact ite_eq_right (not_le_of_gt hlt)
  obtain ⟨v₁, hv₁, hrep₁, hae₁⟩ := h₁.1
  obtain ⟨v₂, hv₂, hrep₂, hae₂⟩ := h₂.1
  let v : ℝ → E := fun u ↦ if u ≤ s then v₁ u else v₂ (u - s)
  have hv_0s : IntervalIntegrable v volume 0 s := hv₁.congr_ae <| (ae_restrict_iff'
    measurableSet_uIoc).mpr <| Eventually.of_forall fun u hu ↦ by
      rw [uIoc_of_le hs] at hu; exact (ite_eq_left hu.2).symm
  have hv_sT : IntervalIntegrable v volume s (s + T) :=
    (by simpa only [zero_add, add_comm T s] using hv₂.comp_sub_right s :
      IntervalIntegrable (fun u ↦ v₂ (u - s)) volume s (s + T)).congr_ae <|
      (ae_restrict_iff' measurableSet_uIoc).mpr <| Eventually.of_forall fun u hu ↦ by
        rw [uIoc_of_le (by linarith : s ≤ s + T)] at hu
        exact (ite_eq_right (not_le_of_gt hu.1)).symm
  refine ⟨⟨v, hv_0s.trans hv_sT, fun t ht ↦ ?_, ?_⟩, fun t ht ↦ ?_⟩
  · rw [hγ_le 0 hs]
    rcases le_or_gt t s with hts | hst
    · rw [hγ_le t hts, hrep₁ t ⟨ht.1, hts⟩]; congr 1
      exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ by
        rw [uIoc_of_le ht.1] at hu; exact (ite_eq_left (hu.2.trans hts)).symm)
    · rw [hγ_ge t hst.le, hrep₂ (t - s) ⟨sub_nonneg.mpr hst.le, by linarith [ht.2]⟩,
        hmatch, hrep₁ s ⟨hs, le_rfl⟩, add_assoc]
      congr 1
      have h1 : ∫ u in (0 : ℝ)..s, v₁ u = ∫ u in (0 : ℝ)..s, v u :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ by
          rw [uIoc_of_le hs] at hu; exact (ite_eq_left hu.2).symm)
      have hsub : ∫ u in s..t, v₂ (u - s) = ∫ u in (0 : ℝ)..(t - s), v₂ u := by
        simpa only [sub_self] using intervalIntegral.integral_comp_sub_right v₂ s (a := s) (b := t)
      have h2 : ∫ u in s..t, v₂ (u - s) = ∫ u in s..t, v u :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ by
          rw [uIoc_of_le hst.le] at hu; exact (ite_eq_right (not_le_of_gt hu.1)).symm)
      rw [h1, ← hsub, h2, intervalIntegral.integral_add_adjacent_intervals hv_0s
        (hv_sT.mono_set (by
          rw [uIcc_of_le hst.le, uIcc_of_le (by linarith : s ≤ s + T)]
          exact Set.Icc_subset_Icc_right ht.2))]
  · rw [ae_restrict_iff' measurableSet_Icc] at hae₁ hae₂ ⊢
    filter_upwards [hae₁, (measurePreserving_sub_right (volume : Measure ℝ)
      s).quasiMeasurePreserving.ae hae₂] with t ht₁ ht₂ htmem
    by_cases hts : t ≤ s
    · simpa [v, γ, hts] using ht₁ ⟨htmem.1, hts⟩
    · simpa [v, γ, hts] using ht₂ ⟨sub_nonneg.mpr (not_le.mp hts).le, by linarith [htmem.2]⟩
  · by_cases hts : t ≤ s
    · rw [hγ_le t hts]; exact h₁.2 t ⟨ht.1, hts⟩
    · rw [hγ_ge t (not_le.mp hts).le]
      exact h₂.2 (t - s) ⟨by linarith [not_le.mp hts], by linarith [ht.2]⟩

/-- A curve `γ : ℝ → E` is a *global viable solution* of $\dot{\gamma} \in F(\gamma)$ on `S`
over `[0, ∞)` if it solves `ODE.IsDiffInclusionSol (fun x ↦ -F x) γ` and satisfies `γ t ∈ S`
for all `t ≥ 0`. -/
def IsViableDiffInclusionSol (F : E → Set E) (S : Set E) (γ : ℝ → E) : Prop :=
  IsDiffInclusionSol (fun x ↦ -F x) γ ∧ ∀ t ≥ (0 : ℝ), γ t ∈ S

/-- Definitional characterization of `ODE.IsViableDiffInclusionSol`. -/
theorem isViableDiffInclusionSol_def (F : E → Set E) (S : Set E) (γ : ℝ → E) :
    IsViableDiffInclusionSol F S γ =
      (IsDiffInclusionSol (fun x ↦ -F x) γ ∧ ∀ t ≥ (0 : ℝ), γ t ∈ S) :=
  rfl

/-- Characterization of `ODE.IsViableDiffInclusionSol`. -/
@[simp, grind =]
theorem isViableDiffInclusionSol_iff {F : E → Set E} {S : Set E} {γ : ℝ → E} :
    IsViableDiffInclusionSol F S γ ↔
      IsDiffInclusionSol (fun x ↦ -F x) γ ∧ ∀ t ≥ (0 : ℝ), γ t ∈ S :=
  Iff.rfl

/-- Projection to `ODE.IsDiffInclusionSol` for `ODE.IsViableDiffInclusionSol`. -/
theorem IsViableDiffInclusionSol.isDiffInclusionSol {F : E → Set E} {S : Set E} {γ : ℝ → E}
    (h : IsViableDiffInclusionSol F S γ) : IsDiffInclusionSol (fun x ↦ -F x) γ :=
  h.1

/-- Continuity on `Set.Ici 0` for `ODE.IsViableDiffInclusionSol`. -/
theorem IsViableDiffInclusionSol.continuousOn {F : E → Set E} {S : Set E} {γ : ℝ → E}
    (h : IsViableDiffInclusionSol F S γ) : ContinuousOn γ (Set.Ici 0) :=
  h.1.1

/-- Viability projection for `ODE.IsViableDiffInclusionSol`. -/
theorem IsViableDiffInclusionSol.mem_set {F : E → Set E} {S : Set E} {γ : ℝ → E}
    (h : IsViableDiffInclusionSol F S γ) {t : ℝ} (ht : 0 ≤ t) : γ t ∈ S :=
  h.2 t ht

/-- Finite-horizon restriction of a global viable solution. -/
theorem IsViableDiffInclusionSol.isViableDiffInclusionSolOn {F : E → Set E} {S : Set E}
    {γ : ℝ → E} (h : IsViableDiffInclusionSol F S γ) {T : ℝ} (hT : 0 < T) :
    IsViableDiffInclusionSolOn F S T γ :=
  ⟨h.1.2 T hT, fun _ ht ↦ h.2 _ ht.1⟩

/-- Time-shift invariance for `ODE.IsViableDiffInclusionSol`. -/
theorem IsViableDiffInclusionSol.shift {F : E → Set E} {S : Set E} {γ : ℝ → E}
    (h : IsViableDiffInclusionSol F S γ) {s : ℝ} (hs : 0 ≤ s) :
    IsViableDiffInclusionSol F S (fun t ↦ γ (t + s)) :=
  ⟨h.1.shift hs, fun t ht ↦ h.2 (t + s) (add_nonneg ht hs)⟩

/-- Concatenation of two global viable solutions matching at `s ≥ 0`. -/
theorem IsViableDiffInclusionSol.concat {F : E → Set E} {S : Set E} {γ₁ γ₂ : ℝ → E}
    (h₁ : IsViableDiffInclusionSol F S γ₁) (h₂ : IsViableDiffInclusionSol F S γ₂)
    {s : ℝ} (hs : 0 ≤ s) (hmatch : γ₂ 0 = γ₁ s) :
    IsViableDiffInclusionSol F S (fun t ↦ if t ≤ s then γ₁ t else γ₂ (t - s)) :=
  ⟨h₁.1.concat h₂.1 hs hmatch, fun t ht ↦ by
    dsimp only; by_cases hts : t ≤ s
    · rw [ite_eq_left hts]; exact h₁.2 t ht
    · rw [ite_eq_right hts]; exact h₂.2 (t - s) (sub_nonneg.mpr (le_of_not_ge hts))⟩

/-- Negating the values of a set-valued map preserves `ODE.IsMarchaudMap`. -/
theorem isMarchaudMap_neg_iff {F : E → Set E} :
    IsMarchaudMap (fun x ↦ -F x) ↔ IsMarchaudMap F := by
  have heq : (fun x ↦ -(fun y ↦ -F y) x) = F := by funext x; simp
  suffices h : ∀ G : E → Set E, IsMarchaudMap G → IsMarchaudMap (fun x ↦ -G x) from
    ⟨fun hneg ↦ heq ▸ h (fun x ↦ -F x) hneg, h F⟩
  intro G hG
  refine ⟨fun x ↦ (hG.nonempty x).neg, fun x ↦ (hG.convex x).neg, ?_, ?_⟩
  · have hcont : Continuous (fun p : E × E ↦ (p.1, -p.2)) :=
      continuous_fst.prodMk continuous_snd.neg
    have hpre : {p : E × E | p.2 ∈ -G p.1} =
        (fun p : E × E ↦ (p.1, -p.2)) ⁻¹' {q : E × E | q.2 ∈ G q.1} := by
      ext ⟨x, v⟩; simp [Set.mem_neg]
    rw [hasClosedGraphSetValued_iff, hpre]
    exact (hasClosedGraphSetValued_iff.mp hG.hasClosedGraph).preimage hcont
  · intro x
    obtain ⟨U, hU, M, hM⟩ := hG.isLocallyBounded x
    exact ⟨U, hU, M, fun y hy v hv ↦ by
      simpa only [norm_neg] using hM y hy (-v) (by simpa using hv)⟩

/-- **Viability necessity**: if `γ : ℝ → E` is absolutely continuous on `[0, T]` (`0 < T`) and
remains in `S` on `[0, T]`, then at Lebesgue-almost every `t ∈ [0, T]`, `γ` is differentiable at
`t` and `deriv γ t ∈ tangentConeAt ℝ≥0 S (γ t)`. -/
theorem ae_deriv_mem_tangentConeAt_of_viable [CompleteSpace E] {S : Set E} {T : ℝ} (hT : 0 < T)
    {γ : ℝ → E} (hac : IsAbsolutelyContinuousOn γ 0 T)
    (hmem : ∀ t ∈ Set.Icc 0 T, γ t ∈ S) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      HasDerivAt γ (deriv γ t) t ∧ deriv γ t ∈ tangentConeAt ℝ≥0 S (γ t) := by
  obtain ⟨v, hv, hrep⟩ := hac
  have hae_ne : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), t ≠ T := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact (show ∀ᵐ t : ℝ, t ≠ T by simp [ae_iff, measure_singleton]).mono fun _ ht _ ↦ ht
  filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv hrep,
    ae_restrict_mem measurableSet_Icc, hae_ne] with t hdt htmem htT
  rw [hdt.deriv]
  refine ⟨hdt, ?_⟩
  have hshift_deriv : HasDerivAt (fun s : ℝ ↦ γ (t + s)) (v t) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add t
    have hdt0 : HasDerivAt γ (v t) (t + 0) := by simpa only [add_zero] using hdt
    simpa only [Function.comp_def, smul_eq_mul, one_smul] using hdt0.scomp 0 h1
  refine hasDerivWithinAt_mem_tangentConeAt (by simp) hshift_deriv.hasDerivWithinAt ?_
  have hlt : 0 < T - t := sub_pos.mpr (htmem.2.lt_of_ne htT)
  have hnhds : Set.Ico (0 : ℝ) (T - t) ∈ 𝓝[≥] (0 : ℝ) :=
    Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds hlt))) fun s hs ↦ ⟨hs.1, hs.2⟩
  filter_upwards [hnhds] with s hs
  exact hmem (t + s) ⟨add_nonneg htmem.1 hs.1, by linarith [hs.2]⟩

end ViableSolutions

/-! ## Marchaud Local Viability Theorem -/

section MarchaudLocalViability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Helper: construct a finite Bouligand Euler polygonal grid reaching time `T` inside
`closedBall x₀ r₀ ∩ S` for tolerance `ε > 0`. -/
private lemma exists_euler_viability_grid {F : E → Set E} {S : Set E} (hS : IsClosed S)
    {x₀ : E} (hx₀ : x₀ ∈ S) {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hbdd : ∀ y ∈ Metric.closedBall x₀ r₀ ∩ S, ∀ v ∈ F y, ‖v‖ ≤ M)
    (htan : ∀ y ∈ Metric.closedBall x₀ r₀ ∩ S, (F y ∩ tangentConeAt ℝ≥0 S y).Nonempty)
    {ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) (hε_r : (M + 1) * ε ≤ r₀ / 4) :
    ∃ (N : ℕ) (step : ℕ → ℝ) (z d : ℕ → E),
      0 < N ∧ z 0 = x₀ ∧ (∀ k, 0 < step k) ∧ (∀ k, step k ≤ ε) ∧
      (∀ k, k ≥ N → step k = ε ∧ d k = 0 ∧ z (k + 1) = z k) ∧
      (∀ k, z (k + 1) = z k + step k • d k) ∧
      r₀ / (2 * (M + 1)) ≤ stepClock step N ∧
      (∀ k ≤ N, z k ∈ Metric.closedBall x₀ r₀ ∩ S) ∧
      (∀ k < N, ∃ w ∈ Metric.closedBall x₀ r₀ ∩ S, dist w (z k) < ε ∧
        ∃ v ∈ F w, dist (d k) v < ε) ∧
      (∀ k, ‖d k‖ ≤ M + ε) := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set T : ℝ := r₀ / (2 * (M + 1))
  have hT : 0 < T := by positivity
  have hMT : (M + 1) * T = r₀ / 2 := by
    dsimp only [T]; field_simp [show M + 1 ≠ 0 by positivity]
  let K : Set E := Metric.closedBall x₀ r₀ ∩ S
  let Hset : E → Set ℝ := fun z ↦
    {h : ℝ | 0 < h ∧ h ≤ ε ∧ ∃ y ∈ S, ∃ w ∈ K, dist w z < ε ∧
      ∃ v ∈ F w, dist (h⁻¹ • (y - z)) v < ε}
  have hH_ne : ∀ z ∈ K, (Hset z).Nonempty := fun z hz ↦ by
    obtain ⟨v, hvF, hvT⟩ := htan z hz
    obtain ⟨hs, ys, hs_pos, hs0, hysS, hlim⟩ := mem_tangentConeAt_nnreal_iff_seq.mp hvT
    obtain ⟨j, hj1, hj2⟩ := ((hs0.eventually (gt_mem_nhds hε)).and
      (hlim.eventually (Metric.ball_mem_nhds v hε))).exists
    exact ⟨hs j, hs_pos j, hj1.le, ys j, hysS j, z, hz, by simpa using hε, v, hvF,
      Metric.mem_ball.mp hj2⟩
  have hH_bdd : ∀ z : E, BddAbove (Hset z) := fun z ↦ ⟨ε, fun _ hh ↦ hh.2.1⟩
  have hstep_choice : ∀ z : E, ∃ (h : ℝ) (y w v : E),
      0 < h ∧ h ≤ ε ∧ (z ∈ K → y ∈ S ∧ w ∈ K ∧ dist w z < ε ∧ v ∈ F w ∧
        dist (h⁻¹ • (y - z)) v < ε ∧ sSup (Hset z) / 2 < h) := fun z ↦ by
    by_cases hz : z ∈ K
    · have hs_pos : 0 < sSup (Hset z) :=
        let ⟨h₀, hh₀⟩ := hH_ne z hz; hh₀.1.trans_le (le_csSup (hH_bdd z) hh₀)
      obtain ⟨h, ⟨hhp, hhle, y, hyS, w, hwK, hwz, v, hvF, hdv⟩, hlt⟩ :=
        exists_lt_of_lt_csSup (hH_ne z hz) (half_lt_self hs_pos)
      exact ⟨h, y, w, v, hhp, hhle, fun _ ↦ ⟨hyS, hwK, hwz, hvF, hdv, hlt⟩⟩
    · exact ⟨ε, z, z, 0, hε, le_rfl, fun hmem ↦ False.elim (hz hmem)⟩
  choose h_next y_next w_next v_next hh_pos hh_le hnext_spec using hstep_choice
  let state : ℕ → ℝ × E := Nat.rec (0, x₀) fun _ cur ↦ (cur.1 + h_next cur.2, y_next cur.2)
  let t : ℕ → ℝ := fun k ↦ (state k).1
  let z_raw : ℕ → E := fun k ↦ (state k).2
  have ht_nn : ∀ k, 0 ≤ t k := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact add_nonneg ih (hh_pos _).le
  have ht_mono : StrictMono t := strictMono_nat_of_lt_succ fun _ ↦ lt_add_of_pos_right _ (hh_pos _)
  have hstep_bound : ∀ k, z_raw k ∈ K → z_raw (k + 1) ∈ S ∧
      dist (z_raw (k + 1)) (z_raw k) ≤ (M + ε) * h_next (z_raw k) ∧
      ‖(h_next (z_raw k))⁻¹ • (z_raw (k + 1) - z_raw k)‖ ≤ M + ε := fun k hk_K ↦ by
    obtain ⟨hyS, hwK, _, hvF, hdv, _⟩ := hnext_spec (z_raw k) hk_K
    have hnorm_slope : ‖(h_next (z_raw k))⁻¹ • (z_raw (k + 1) - z_raw k)‖ ≤ M + ε := by
      have h1 := norm_sub_norm_le ((h_next (z_raw k))⁻¹ • (z_raw (k + 1) - z_raw k))
        (v_next (z_raw k))
      change ‖(h_next (z_raw k))⁻¹ • (y_next (z_raw k) - z_raw k)‖ - _ ≤ _ at h1
      rw [← dist_eq_norm] at h1; linarith [hbdd _ hwK _ hvF]
    have hh0 : 0 < h_next (z_raw k) := hh_pos _
    have hdist_step : dist (z_raw (k + 1)) (z_raw k) ≤ (M + ε) * h_next (z_raw k) := by
      have heq : z_raw (k + 1) - z_raw k =
          h_next (z_raw k) • ((h_next (z_raw k))⁻¹ • (z_raw (k + 1) - z_raw k)) := by
        rw [smul_smul, mul_inv_cancel₀ hh0.ne', one_smul]
      rw [dist_eq_norm]; conv_lhs => rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hh0]
      exact (mul_le_mul_of_nonneg_left hnorm_slope hh0.le).trans_eq (mul_comm _ _)
    exact ⟨hyS, hdist_step, hnorm_slope⟩
  have hinv_of_lt : ∀ m : ℕ, (∀ k ≤ m, t k < T + ε) →
      z_raw m ∈ K ∧ dist (z_raw m) x₀ ≤ (M + ε) * t m := fun m hm ↦ by
    induction m with
    | zero => simp [z_raw, state, hx₀, t, K, hr₀.le]
    | succ m ih =>
      obtain ⟨hyS, hstep_d, _⟩ := hstep_bound m (ih fun k hk ↦ hm k (hk.trans (Nat.le_succ m))).1
      have hdist : dist (z_raw (m + 1)) x₀ ≤ (M + ε) * t (m + 1) := by
        change _ ≤ (M + ε) * (t m + h_next (z_raw m)); rw [mul_add]
        exact (dist_triangle _ (z_raw m) x₀).trans
          (by linarith [(ih fun k hk ↦ hm k (hk.trans (Nat.le_succ m))).2])
      have := mul_le_mul (by linarith : M + ε ≤ M + 1) (hm (m + 1) le_rfl).le (ht_nn (m + 1))
        (by positivity)
      exact ⟨⟨Metric.mem_closedBall.mpr (by linarith), hyS⟩, hdist⟩
  have hreach : ∃ N : ℕ, T ≤ t N := by
    by_contra hnot; push Not at hnot
    have hK_all : ∀ k : ℕ, z_raw k ∈ K ∧ dist (z_raw k) x₀ ≤ (M + ε) * t k :=
      fun k ↦ hinv_of_lt k fun j _ ↦ (hnot j).trans (lt_add_of_pos_right T hε)
    have hdist_diff : ∀ m n : ℕ, m ≤ n → dist (z_raw m) (z_raw n) ≤ (M + ε) * (t n - t m) := by
      intro m n hmn; induction n, hmn using Nat.le_induction with
      | base => simp
      | succ n _ ih =>
        change _ ≤ (M + ε) * (t n + h_next (z_raw n) - t m)
        rw [show t n + h_next (z_raw n) - t m = (t n - t m) + h_next (z_raw n) by ring, mul_add]
        have hstep := (hstep_bound n (hK_all n).1).2.1; rw [dist_comm] at hstep
        exact (dist_triangle (z_raw m) (z_raw n) (z_raw (n + 1))).trans (add_le_add ih hstep)
    have ht_tend : Tendsto t atTop (𝓝 (iSup t)) :=
      tendsto_atTop_ciSup ht_mono.monotone ⟨T, fun _ ⟨k, hk⟩ ↦ hk ▸ (hnot k).le⟩
    have h_next_lim : Tendsto (fun k ↦ h_next (z_raw k)) atTop (𝓝 0) := by
      simpa [t, state] using (ht_tend.comp (tendsto_add_atTop_nat 1)).sub ht_tend
    have hz_cauchy : CauchySeq z_raw := by
      rw [Metric.cauchySeq_iff]; intro η hη
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht_tend.cauchySeq (η / (M + ε + 1)) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hle_abs : ∀ a b : ℕ, a ≤ b → dist (z_raw a) (z_raw b) ≤ (M + ε) * dist (t b) (t a) :=
        fun a b hab ↦ (hdist_diff a b hab).trans_eq (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (ht_mono.monotone hab))])
      have hbd : dist (z_raw m) (z_raw n) ≤ (M + ε) * dist (t m) (t n) := by
        rcases le_total m n with hmn | hnm
        · rw [dist_comm (t m)]; exact hle_abs m n hmn
        · rw [dist_comm (z_raw m)]; exact hle_abs n m hnm
      have hlt := hN m hm n hn
      calc dist (z_raw m) (z_raw n) ≤ (M + ε) * dist (t m) (t n) := hbd
        _ < (M + ε + 1) * (η / (M + ε + 1)) := by nlinarith [dist_nonneg (x := t m) (y := t n)]
        _ = η := by field_simp [show M + ε + 1 ≠ 0 by positivity]
    obtain ⟨z_star, hz_lim⟩ := cauchySeq_tendsto_of_complete hz_cauchy
    have hz_star_K : z_star ∈ K := ⟨Metric.mem_closedBall.mpr (le_of_tendsto
      (hz_lim.dist tendsto_const_nhds) (Eventually.of_forall fun k ↦ by
        have := mul_le_mul (by linarith : M + ε ≤ M + 1) (hnot k).le (ht_nn k) (by positivity)
        linarith [(hK_all k).2])),
      hS.mem_of_tendsto hz_lim (Eventually.of_forall fun k ↦ (hK_all k).1.2)⟩
    obtain ⟨v_star, hv_starF, hv_starT⟩ := htan z_star hz_star_K
    obtain ⟨hs, ys, hs_pos, hs0, hysS, hlim_s⟩ := mem_tangentConeAt_nnreal_iff_seq.mp hv_starT
    obtain ⟨j, hj_le, hj_dist⟩ := ((hs0.eventually (gt_mem_nhds hε)).and
      (hlim_s.eventually (Metric.ball_mem_nhds v_star (half_pos hε)))).exists
    set h_star : ℝ := hs j; set y_star : E := ys j
    have hev_dist : ∀ᶠ k in atTop, dist z_star (z_raw k) < ε :=
      (hz_lim.eventually (Metric.ball_mem_nhds z_star hε)).mono fun k hk ↦ by
        rw [dist_comm]; exact Metric.mem_ball.mp hk
    have hev_slope : ∀ᶠ k in atTop, dist (h_star⁻¹ • (y_star - z_raw k)) v_star < ε :=
      ((tendsto_const_nhds.smul (tendsto_const_nhds.sub hz_lim)).eventually
        (Metric.ball_mem_nhds (h_star⁻¹ • (y_star - z_star)) (half_pos hε))).mono fun k hk ↦
        (dist_triangle _ (h_star⁻¹ • (y_star - z_star)) v_star).trans_lt
          (by linarith [Metric.mem_ball.mp hk, Metric.mem_ball.mp hj_dist])
    obtain ⟨k, hk1, hk2, _⟩ := (hev_dist.and (hev_slope.and
      (h_next_lim.eventually (gt_mem_nhds (half_pos (hs_pos j)))))).exists
    have hle_sup := le_csSup (hH_bdd (z_raw k))
      ⟨hs_pos j, hj_le.le, y_star, hysS j, z_star, hz_star_K, hk1, v_star, hv_starF, hk2⟩
    linarith [(hnext_spec (z_raw k) (hK_all k).1).2.2.2.2.2]
  set N : ℕ := Nat.find hreach
  have hN_pos : 0 < N := by
    by_contra h0; have hspec : T ≤ t N := Nat.find_spec hreach
    rw [Nat.eq_zero_of_not_pos h0] at hspec; change T ≤ 0 at hspec; linarith
  have hlt_T : ∀ k < N, t k < T := fun k hk ↦ not_le.mp (Nat.find_min hreach hk)
  have hprefix : ∀ k ≤ N, z_raw k ∈ K := fun k hkN ↦ (hinv_of_lt k fun j hj ↦ by
    rcases j with _ | j
    · change 0 < T + ε; linarith
    · change t j + h_next (z_raw j) < T + ε
      linarith [hlt_T j (hj.trans hkN), hh_le (z_raw j)]).1
  let step : ℕ → ℝ := fun k ↦ if k < N then h_next (z_raw k) else ε
  let z : ℕ → E := fun k ↦ if k ≤ N then z_raw k else z_raw N
  let d : ℕ → E := fun k ↦ if k < N then (step k)⁻¹ • (z (k + 1) - z k) else 0
  have hstep_pos : ∀ k, 0 < step k := fun k ↦ by
    dsimp only [step]; split_ifs <;> [exact hh_pos _; exact hε]
  have hstep_le : ∀ k, step k ≤ ε := fun k ↦ by
    dsimp only [step]; split_ifs <;> [exact hh_le _; exact le_rfl]
  have hclk_eq : ∀ k ≤ N, stepClock step k = t k := fun k hk ↦ by
    induction k with
    | zero => simp [t, state]
    | succ k ih =>
      have hk_lt : k < N := hk
      rw [stepClock_succ, ih hk_lt.le, show step k = h_next (z_raw k) from ite_eq_left hk_lt]
  have hdk_eq : ∀ k < N, d k = (h_next (z_raw k))⁻¹ • (z_raw (k + 1) - z_raw k) := fun k hk ↦ by
    simp [d, step, z, hk, hk.le]
  refine ⟨N, step, z, d, hN_pos, by simp [z, z_raw, state], hstep_pos, hstep_le, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro k hk; refine ⟨ite_eq_right (not_lt.mpr hk), ite_eq_right (not_lt.mpr hk), ?_⟩
    dsimp only [z]; rw [ite_eq_right (by omega : ¬ k + 1 ≤ N)]
    split_ifs with hkle <;> [rw [le_antisymm hkle hk]; rfl]
  · intro k; by_cases hk : k < N
    · dsimp only [d]; rw [ite_eq_left hk, smul_smul, mul_inv_cancel₀ (hstep_pos k).ne', one_smul,
        add_sub_cancel]
    · have hk_ge : N ≤ k := not_lt.mp hk
      dsimp only [d]; rw [ite_eq_right hk, smul_zero, add_zero]
      dsimp only [z]; rw [ite_eq_right (by omega : ¬ k + 1 ≤ N)]
      split_ifs with hkle <;> [rw [le_antisymm hkle hk_ge]; rfl]
  · rw [hclk_eq N le_rfl]; exact Nat.find_spec hreach
  · intro k hk; dsimp only [z]; rw [ite_eq_left hk]; exact hprefix k hk
  · intro k hk
    obtain ⟨_, hwK, hwz, hvF, hdv, _⟩ := hnext_spec (z_raw k) (hprefix k hk.le)
    exact ⟨w_next (z_raw k), hwK, by simpa [z, ite_eq_left hk.le] using hwz, v_next (z_raw k),
      hvF, by simpa [hdk_eq k hk, z_raw, state] using hdv⟩
  · intro k; by_cases hk : k < N
    · rw [hdk_eq k hk]; exact (hstep_bound k (hprefix k hk.le)).2.2
    · dsimp only [d]; rw [ite_eq_right hk, norm_zero]; positivity

/-- **Marchaud local viability theorem (closed-ball form)**: on a finite-dimensional real normed
space `E`, if `S` is closed, `x₀ ∈ S`, `r₀ > 0`, `M ≥ 0`, and on `K = Metric.closedBall x₀ r₀ ∩ S`
the set-valued map `F` is convex-valued, bounded by `M`, outer semicontinuous on `K`, and meets
`tangentConeAt ℝ≥0 S y` at every `y ∈ K`, then there exists a viable solution `γ` on
`[0, r₀ / (2 * (M + 1))]` starting at `x₀` and staying in `Metric.closedBall x₀ (r₀ / 2) ∩ S`. -/
theorem exists_viableDiffInclusionSolOn_of_closedBall {F : E → Set E} {S : Set E}
    (hS : IsClosed S) {x₀ : E} (hx₀ : x₀ ∈ S) {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hconv : ∀ y ∈ Metric.closedBall x₀ r₀ ∩ S, Convex ℝ (F y))
    (hbdd : ∀ y ∈ Metric.closedBall x₀ r₀ ∩ S, ∀ v ∈ F y, ‖v‖ ≤ M)
    (hosc : Dynamics.IsOuterSemicontinuousOn F (Metric.closedBall x₀ r₀ ∩ S))
    (htan : ∀ y ∈ Metric.closedBall x₀ r₀ ∩ S, (F y ∩ tangentConeAt ℝ≥0 S y).Nonempty) :
    let T := r₀ / (2 * (M + 1))
    ∃ γ : ℝ → E, γ 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 T, γ t ∈ Metric.closedBall x₀ (r₀ / 2) ∩ S) ∧
      IsViableDiffInclusionSolOn F S T γ := by
  classical
  set T : ℝ := r₀ / (2 * (M + 1))
  have hT : 0 < T := by positivity
  let K : Set E := Metric.closedBall x₀ r₀ ∩ S
  set c₀ : ℝ := min (1 / 2) (r₀ / (4 * (M + 1)))
  have hc₀ : 0 < c₀ := lt_min (by norm_num) (by positivity)
  let eps : ℕ → ℝ := fun n ↦ c₀ / ((n : ℝ) + 1)
  have heps_pos : ∀ n, 0 < eps n := fun _ ↦ by positivity
  have heps_half : ∀ n, eps n ≤ 1 / 2 := fun n ↦
    (div_le_self hc₀.le (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans (min_le_left _ _)
  have heps_r : ∀ n, (M + 1) * eps n ≤ r₀ / 4 := fun n ↦ by
    have h1 : eps n ≤ r₀ / (4 * (M + 1)) :=
      (div_le_self hc₀.le (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans (min_le_right _ _)
    calc (M + 1) * eps n ≤ (M + 1) * (r₀ / (4 * (M + 1))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = r₀ / 4 := by field_simp [show M + 1 ≠ 0 by positivity]
  have heps_lim : Tendsto eps atTop (𝓝 0) := by
    simpa only [eps, mul_one_div, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c₀
  choose N step z d _ hz0 hstep_pos hstep_le htail hstep_eq hclk_ge hz_K
    hw_approx hd_bdd using fun n : ℕ ↦
    exists_euler_viability_grid hS hx₀ hr₀ hM hbdd htan (heps_pos n) (heps_half n) (heps_r n)
  let γn : ℕ → ℝ → E := fun n ↦ interpolatedPath (step n) (z n)
  have hstep_div : ∀ n, ¬ Summable (step n) := fun n hsum ↦ by
    obtain ⟨k, hk⟩ := (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds
      (heps_pos n))).exists_forall_of_atTop
    have h1 := hk (k + N n) (Nat.le_add_right k (N n))
    rw [(htail n (k + N n) (Nat.le_add_left _ _)).1] at h1; exact lt_irrefl _ h1
  have hstep_neg : ∀ n k, z n (k + 1) = z n k - step n k • (-d n k) := fun n k ↦ by
    rw [smul_neg, sub_neg_eq_add]; exact hstep_eq n k
  have hlip_eps : ∀ n, LipschitzOnWith ⟨M + eps n, by positivity⟩ (γn n) (Set.Ici 0) := fun n ↦
    lipschitzOnWith_interpolatedPath_Ici (hstep_pos n) (hstep_div n) (hstep_neg n) fun k ↦ by
      change ‖-d n k‖ ≤ M + eps n; rw [norm_neg]; exact hd_bdd n k
  have hlip_unif : ∀ n, LipschitzOnWith ⟨M + 1, by positivity⟩ (γn n) (Set.Ici 0) := fun n ↦
    (hlip_eps n).weaken (by exact_mod_cast show M + eps n ≤ M + 1 by linarith [heps_half n])
  have hmem_ball : ∀ n, ∀ t ≥ (0 : ℝ), γn n t ∈ Metric.closedBall x₀ r₀ := fun n t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [γn, hz0 n, hr₀.le]
    · set k := stepClockIndex (step n) t
      have hcell := stepClockIndex_spec (hstep_pos n) (hstep_div n) ht_pos
      have hle_N : ∀ j : ℕ, z n j ∈ K := fun j ↦ by
        by_cases hj : j ≤ N n
        · exact hz_K n j hj
        · have heq : ∀ m, z n (N n + m) = z n (N n) := fun m ↦ by
            induction m with
            | zero => simp
            | succ m ihm => rw [← add_assoc, (htail n (N n + m) (Nat.le_add_right _ _)).2.2, ihm]
          rw [show j = N n + (j - N n) by omega, heq]; exact hz_K n (N n) le_rfl
      dsimp only [γn]; rw [interpolatedPath_eq_on_Icc (hstep_pos n) (z n) ⟨hcell.1, hcell.2.le⟩]
      have hθ0 : 0 ≤ (t - stepClock (step n) k) / step n k :=
        div_nonneg (sub_nonneg.mpr hcell.1) (hstep_pos n k).le
      have hθ1 : (t - stepClock (step n) k) / step n k ≤ 1 :=
        (div_le_one (hstep_pos n k)).mpr (by linarith [hcell.2, stepClock_succ (step n) k])
      rw [show z n k + ((t - stepClock (step n) k) / step n k) • (z n (k + 1) - z n k) =
          (1 - (t - stepClock (step n) k) / step n k) • z n k +
            ((t - stepClock (step n) k) / step n k) • z n (k + 1) by
        rw [sub_smul, one_smul, smul_sub]; abel]
      exact (convex_closedBall x₀ r₀) (hle_N k).1 (hle_N (k + 1)).1 (sub_nonneg.mpr hθ1) hθ0
        (by ring)
  obtain ⟨φ, γ_lim, hφ_mono, _, hγ_lip, hγ_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith (isCompact_closedBall x₀ r₀) hmem_ball
      hlip_unif
  have hunifT := hγ_unif T hT.le
  have hγ0 : γ_lim 0 = x₀ := by
    have h0 := hunifT.tendsto_at ⟨le_rfl, hT.le⟩
    simp_rw [show ∀ m, γn (φ m) 0 = x₀ from fun m ↦ by simp [γn, hz0 (φ m)]] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  have hγ_S : ∀ t ∈ Set.Icc 0 T, γ_lim t ∈ S := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rwa [hγ0]
    · have hk_le : ∀ m, stepClockIndex (step (φ m)) t ≤ N (φ m) := fun m ↦ by
        by_contra hgt; push Not at hgt
        have hlt1 := (hclk_ge (φ m)).trans_lt (stepClock_strictMono (hstep_pos (φ m)) hgt)
        linarith [(stepClockIndex_spec (hstep_pos (φ m)) (hstep_div (φ m)) ht_pos).1, ht.2]
      have hdist_lim : Tendsto (fun m ↦ dist (γn (φ m) t)
          (z (φ m) (stepClockIndex (step (φ m)) t))) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_)
          (by simpa only [mul_zero] using (heps_lim.comp hφ_mono.tendsto_atTop).const_mul (M + 1))
        set k := stepClockIndex (step (φ m)) t
        have hspec := stepClockIndex_spec (hstep_pos (φ m)) (hstep_div (φ m)) ht_pos
        rw [dist_eq_norm]
        refine (norm_interpolatedPath_sub_le (hstep_pos (φ m)) (z (φ m))
          ⟨hspec.1, hspec.2.le⟩).trans ?_
        rw [hstep_eq (φ m) k, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (hstep_pos (φ m) k)]
        exact (mul_le_mul (hstep_le (φ m) k)
          ((hd_bdd (φ m) k).trans (by linarith [heps_half (φ m)]))
          (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
      have hz_lim : Tendsto (fun m ↦ z (φ m) (stepClockIndex (step (φ m)) t)) atTop
          (𝓝 (γ_lim t)) := by
        rw [Metric.tendsto_atTop]; intro η hη
        obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp (hunifT.tendsto_at ht) (η / 2) (half_pos hη)
        obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hdist_lim (η / 2) (half_pos hη)
        refine ⟨max M₁ M₂, fun m hm ↦ ?_⟩
        have h1 := hM₁ m ((le_max_left _ _).trans hm)
        have h2 := hM₂ m ((le_max_right _ _).trans hm)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm] at h2
        linarith [dist_triangle (z (φ m) (stepClockIndex (step (φ m)) t)) (γn (φ m) t) (γ_lim t)]
      exact hS.mem_of_tendsto hz_lim (Eventually.of_forall fun m ↦ (hz_K (φ m) _ (hk_le m)).2)
  have hγ_ball : ∀ t ∈ Set.Icc 0 T, γ_lim t ∈ Metric.closedBall x₀ (r₀ / 2) := fun t ht ↦ by
    rw [Metric.mem_closedBall, ← hγ0]
    have hdist_le : ∀ m, dist (γn (φ m) t) (γn (φ m) 0) ≤ (M + eps (φ m)) * t := fun m ↦ by
      have h := (lipschitzOnWith_iff_dist_le_mul.mp (hlip_eps (φ m))) t ht.1 0 (Set.mem_Ici.mpr le_rfl)
      change dist (γn (φ m) t) (γn (φ m) 0) ≤ (M + eps (φ m)) * dist t 0 at h
      simpa [Real.dist_eq, abs_of_nonneg ht.1] using h
    have hrhs : Tendsto (fun m ↦ (M + eps (φ m)) * t) atTop (𝓝 (M * t)) := by
      have h1 : Tendsto (fun m ↦ (M + (eps ∘ φ) m) * t) atTop (𝓝 ((M + 0) * t)) :=
        (tendsto_const_nhds.add (heps_lim.comp hφ_mono.tendsto_atTop)).mul_const t
      simpa only [add_zero, Function.comp_apply] using h1
    have hle_Mt := le_of_tendsto_of_tendsto
      ((hunifT.tendsto_at ht).dist (hunifT.tendsto_at ⟨le_rfl, hT.le⟩)) hrhs
      (Eventually.of_forall hdist_le)
    calc dist (γ_lim t) (γ_lim 0) ≤ M * t := hle_Mt
      _ ≤ (M + 1) * T := mul_le_mul (by linarith) ht.2 ht.1 (by positivity)
      _ = r₀ / 2 := by
        rw [show T = r₀ / (2 * (M + 1)) from rfl]; field_simp [show M + 1 ≠ 0 by positivity]
  have hγ_sol : IsViableDiffInclusionSolOn F S T γ_lim := by
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    have : ProperSpace E := FiniteDimensional.proper_real E
    obtain ⟨v, hv_int, hv_rep, hv_ae⟩ :=
      lipschitzOnWith_isAbsolutelyContinuousOn hT.le (hγ_lip.mono fun _ ht ↦ ht.1)
    refine ⟨⟨v, hv_int, hv_rep, ?_⟩, hγ_S⟩
    have hae_ne : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), t ≠ T := by
      rw [ae_restrict_iff' measurableSet_Icc]
      exact (show ∀ᵐ t : ℝ, t ≠ T by simp [ae_iff, measure_singleton]).mono fun _ ht _ ↦ ht
    filter_upwards [hv_ae, ae_restrict_mem measurableSet_Icc, hae_ne] with t ⟨hdt, _⟩ htmem htT
    rw [Set.mem_neg, neg_neg]
    have hγt_K : γ_lim t ∈ K :=
      ⟨Metric.closedBall_subset_closedBall (by linarith) (hγ_ball t htmem), hγ_S t htmem⟩
    have hFt_ne : (F (γ_lim t)).Nonempty :=
      let ⟨u, huF, _⟩ := htan (γ_lim t) hγt_K; ⟨u, huF⟩
    have hFt_cl : IsClosed (F (γ_lim t)) := (hosc (γ_lim t) hγt_K).isClosed_apply hγt_K
    rw [hFt_cl.mem_iff_infDist_zero hFt_ne]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
    rw [zero_add]
    have hbdd_K : Dynamics.IsLocallyBoundedSetValuedWithinAt F K (γ_lim t) := by
      rw [Dynamics.isLocallyBoundedSetValuedWithinAt_iff_norm]
      exact ⟨Set.univ, Filter.univ_mem, M, fun y hy w hw ↦ hbdd y hy.2 w hw⟩
    obtain ⟨δ, hδ, hsub⟩ :=
      ((hosc (γ_lim t) hγt_K).isUpperSemicontinuousSetValuedWithinAt hbdd_K) (ε / 4) (by positivity)
    have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < T - t :=
      Ioo_mem_nhdsGT (sub_pos.mpr (htmem.2.lt_of_ne htT))
    have h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < (δ / 4) / (M + 2) := Ioo_mem_nhdsGT (by positivity)
    have h3 : ∀ᶠ h in 𝓝[>] (0 : ℝ), dist (h⁻¹ • (γ_lim (t + h) - γ_lim t)) (v t) < ε / 4 :=
      ((HasDerivAt.tendsto_slope_zero_right hdt).eventually
        (Metric.ball_mem_nhds (v t) (by positivity))).mono fun _ hh ↦ Metric.mem_ball.mp hh
    obtain ⟨h, hh1, hh2, hh_slope⟩ := (h1.and (h2.and h3)).exists
    have hth_mem : t + h ∈ Set.Icc 0 T := ⟨by linarith [htmem.1], by linarith [hh1.2]⟩
    have heps_ev : ∀ᶠ m in atTop, eps (φ m) < min (ε / 4) ((δ / 4) / (M + 2)) :=
      (heps_lim.comp hφ_mono.tendsto_atTop).eventually
        (gt_mem_nhds (lt_min (by positivity) (by positivity)))
    have hunif_ev : ∀ᶠ m in atTop, ∀ s ∈ Set.Icc 0 T, dist (γn (φ m) s) (γ_lim s) < δ / 4 :=
      (Metric.tendstoUniformlyOn_iff.mp hunifT (δ / 4) (by positivity)).mono fun m hm s hs ↦ by
        rw [dist_comm]; exact hm s hs
    have hC_conv : Convex ℝ (-Metric.thickening (ε / 2) (F (γ_lim t))) :=
      ((hconv (γ_lim t) hγt_K).thickening (ε / 2)).neg
    have hmem_ev : ∀ᶠ m in atTop,
        h⁻¹ • (γn (φ m) (t + h) - γn (φ m) t) ∈ Metric.thickening (ε / 2) (F (γ_lim t)) := by
      filter_upwards [heps_ev, hunif_ev] with m hm_eps hm_unif
      have hneg_mem := neg_smul_sub_interpolatedPath_mem_of_convex (hstep_pos (φ m))
        (hstep_div (φ m)) (hstep_neg (φ m)) hC_conv htmem.1 (lt_add_of_pos_right t hh1.1)
        fun k _ hpos_w ↦ ?_
      · rw [add_sub_cancel_left] at hneg_mem; simpa only [Set.mem_neg, neg_neg] using hneg_mem
      · have hkN : k < N (φ m) := by
          by_contra hge; push Not at hge
          have hclk := (hclk_ge (φ m)).trans ((stepClock_strictMono (hstep_pos (φ m))).monotone hge)
          linarith [(le_max_right t _).trans_lt
            (hpos_w.trans_le ((min_le_left _ _).trans hth_mem.2))]
        set s : ℝ := max t (stepClock (step (φ m)) k)
        have hs_Icc : s ∈ Set.Icc 0 T :=
          ⟨htmem.1.trans (le_max_left _ _), hpos_w.le.trans ((min_le_left _ _).trans hth_mem.2)⟩
        have hs_cell : s ∈ Set.Icc (stepClock (step (φ m)) k) (stepClock (step (φ m)) (k + 1)) :=
          ⟨le_max_right _ _, hpos_w.le.trans (min_le_right _ _)⟩
        obtain ⟨w, hwK, hwz, u, huF, hdu⟩ := hw_approx (φ m) k hkN
        have heps_d : eps (φ m) < (δ / 4) / (M + 2) := hm_eps.trans_le (min_le_right _ _)
        have hM2 : ((δ / 4) / (M + 2)) * (M + 2) = δ / 4 := by
          field_simp [show M + 2 ≠ 0 by positivity]
        have hdist_wz : dist w (z (φ m) k) < δ / 4 :=
          hwz.trans (heps_d.trans_le (div_le_self (by positivity) (by linarith)))
        have hdist_zs : dist (z (φ m) k) (γn (φ m) s) < δ / 4 := by
          rw [dist_comm, dist_eq_norm]
          refine (norm_interpolatedPath_sub_le (hstep_pos (φ m)) (z (φ m)) hs_cell).trans_lt ?_
          rw [hstep_eq (φ m) k, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (hstep_pos (φ m) k)]
          have h1 : step (φ m) k * ‖d (φ m) k‖ ≤ eps (φ m) * (M + 1) :=
            mul_le_mul (hstep_le (φ m) k) ((hd_bdd (φ m) k).trans (by linarith [heps_half (φ m)]))
              (norm_nonneg _) (heps_pos (φ m)).le
          have h2 : eps (φ m) * (M + 1) < ((δ / 4) / (M + 2)) * (M + 2) :=
            mul_lt_mul_of_pos_of_nonneg' heps_d (by linarith) (by positivity) (by positivity)
          linarith
        have hdist_slim : dist (γn (φ m) s) (γ_lim s) < δ / 4 := hm_unif s hs_Icc
        have hdist_st : dist (γ_lim s) (γ_lim t) < δ / 4 := by
          have hst : dist s t ≤ h := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
            linarith [hpos_w.le.trans (min_le_left _ _)]
          have hlip_st := (lipschitzOnWith_iff_dist_le_mul.mp hγ_lip) s hs_Icc.1 t htmem.1
          change dist (γ_lim s) (γ_lim t) ≤ (M + 1) * dist s t at hlip_st
          have hmul : (M + 1) * dist s t < (M + 2) * ((δ / 4) / (M + 2)) := by
            have := mul_le_mul_of_nonneg_left hst (by positivity : 0 ≤ M + 1)
            nlinarith [hh2.2, dist_nonneg (x := s) (y := t)]
          rw [mul_comm] at hmul; linarith
        have htri1 := dist_triangle4 w (z (φ m) k) (γn (φ m) s) (γ_lim s)
        have htri2 := dist_triangle w (γ_lim s) (γ_lim t)
        obtain ⟨v₀, hv₀, huv₀⟩ := Metric.mem_thickening_iff.mp (hsub w hwK (by linarith) huF)
        have hdu_eps : dist (d (φ m) k) u < ε / 4 := hdu.trans (hm_eps.trans_le (min_le_left _ _))
        rw [Set.mem_neg, neg_neg]
        exact Metric.mem_thickening_iff.mpr ⟨v₀, hv₀, by linarith [dist_triangle (d (φ m) k) u v₀]⟩
    have hlim_q : Tendsto (fun m ↦ h⁻¹ • (γn (φ m) (t + h) - γn (φ m) t)) atTop
        (𝓝 (h⁻¹ • (γ_lim (t + h) - γ_lim t))) :=
      ((hunifT.tendsto_at hth_mem).sub (hunifT.tendsto_at htmem)).const_smul h⁻¹
    have hcl_mem : h⁻¹ • (γ_lim (t + h) - γ_lim t) ∈
        closure (Metric.thickening (ε / 2) (F (γ_lim t))) :=
      isClosed_closure.mem_of_tendsto hlim_q (hmem_ev.mono fun _ hm ↦ subset_closure hm)
    have hinf1 : Metric.infDist (h⁻¹ • (γ_lim (t + h) - γ_lim t)) (F (γ_lim t)) ≤ ε / 2 := by
      rw [Metric.infDist]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity)
        (Metric.mem_cthickening_iff.mp (closure_minimal
          (Metric.thickening_subset_cthickening _ _) Metric.isClosed_cthickening hcl_mem))
    have hinf2 := Metric.infDist_le_infDist_add_dist
      (x := v t) (y := h⁻¹ • (γ_lim (t + h) - γ_lim t)) (s := F (γ_lim t))
    rw [dist_comm] at hh_slope; linarith
  exact ⟨γ_lim, hγ0, fun t ht ↦ ⟨hγ_ball t ht, hγ_S t ht⟩, hγ_sol⟩

/-- **Marchaud local viability theorem (neighborhood form)**: if `S` is closed, `x₀ ∈ S`,
`U ∈ 𝓝 x₀`, and on `U ∩ S` the map `F` is convex-valued, locally bounded on `U ∩ S`, outer
semicontinuous on `U ∩ S`, and meets `tangentConeAt ℝ≥0 S y` at every `y ∈ U ∩ S`, then there
exists `T > 0` and a viable solution `γ` on `[0, T]` starting at `x₀` and staying in `U ∩ S`. -/
theorem exists_viableDiffInclusionSolOn_of_nhds {F : E → Set E} {S U : Set E}
    (hS : IsClosed S) {x₀ : E} (hx₀ : x₀ ∈ S) (hU : U ∈ 𝓝 x₀)
    (hconv : ∀ y ∈ U ∩ S, Convex ℝ (F y))
    (hbdd : Dynamics.IsLocallyBoundedSetValuedOn F (U ∩ S))
    (hosc : Dynamics.IsOuterSemicontinuousOn F (U ∩ S))
    (htan : ∀ y ∈ U ∩ S, (F y ∩ tangentConeAt ℝ≥0 S y).Nonempty) :
    ∃ T > (0 : ℝ), ∃ γ : ℝ → E, γ 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, γ t ∈ U ∩ S) ∧
      IsViableDiffInclusionSolOn F S T γ := by
  classical
  obtain ⟨r₀, hr₀, hballU⟩ := Metric.mem_nhds_iff.mp hU
  have hsub_K : Metric.closedBall x₀ (r₀ / 2) ∩ S ⊆ U ∩ S :=
    Set.inter_subset_inter_left S
      ((Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hballU)
  let K := Metric.closedBall x₀ (r₀ / 2) ∩ S
  have hK_compact : IsCompact K := (isCompact_closedBall x₀ (r₀ / 2)).inter_right hS
  have hcover : ∀ y : E, ∃ V : Set E, IsOpen V ∧ (y ∈ K → y ∈ V) ∧
      ∃ C : ℝ, ∀ z ∈ V ∩ K, ∀ v ∈ F z, ‖v‖ ≤ C := fun y ↦ by
    by_cases hy : y ∈ K
    · obtain ⟨V, hV, C, hC⟩ :=
        Dynamics.isLocallyBoundedSetValuedWithinAt_iff_norm.mp (hbdd y (hsub_K hy))
      obtain ⟨δ, hδ, hballV⟩ := Metric.mem_nhds_iff.mp hV
      exact ⟨Metric.ball y δ, isOpen_ball, fun _ ↦ Metric.mem_ball_self hδ, C,
        fun z hz v hv ↦ hC z ⟨hballV hz.1, hsub_K hz.2⟩ v hv⟩
    · exact ⟨∅, isOpen_empty, fun h ↦ False.elim (hy h), 0, fun _ hz ↦ False.elim hz.1⟩
  choose V hV_open hV_mem C hC using hcover
  obtain ⟨t, ht⟩ := hK_compact.elim_finite_subcover V hV_open fun y hy ↦
    Set.mem_iUnion.mpr ⟨y, hV_mem y hy⟩
  have hte : t.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := ht ⟨Metric.mem_closedBall_self (half_pos hr₀).le, hx₀⟩; simp [hemp] at this
  let M : ℝ := max 0 (t.sup' hte C)
  have hbdd_K : ∀ y ∈ K, ∀ v ∈ F y, ‖v‖ ≤ M := fun y hy v hv ↦ by
    obtain ⟨z, hzt, hyz⟩ := Set.mem_iUnion₂.mp (ht hy)
    exact (hC z y ⟨hyz, hy⟩ v hv).trans ((Finset.le_sup' C hzt).trans (le_max_right _ _))
  obtain ⟨γ, hγ0, hγ_mem, hγ_sol⟩ := exists_viableDiffInclusionSolOn_of_closedBall hS hx₀
    (half_pos hr₀) (le_max_left _ _) (fun y hy ↦ hconv y (hsub_K hy)) hbdd_K (hosc.mono hsub_K)
    (fun y hy ↦ htan y (hsub_K hy))
  exact ⟨(r₀ / 2) / (2 * (M + 1)), by positivity, γ, hγ0,
    fun t ht ↦ hsub_K ⟨Metric.closedBall_subset_closedBall (by linarith) (hγ_mem t ht).1,
      (hγ_mem t ht).2⟩, hγ_sol⟩

/-- **Marchaud local viability theorem (domain form)**: if `S` is closed, `x₀ ∈ S`, and on `S`
the map `F` is convex-valued, locally bounded on `S`, outer semicontinuous on `S`, and meets
`tangentConeAt ℝ≥0 S y` at every `y ∈ S`, then there exists `T > 0` and a viable solution `γ` on
`[0, T]` starting at `x₀`. -/
theorem exists_viableDiffInclusionSolOn_of_on_domain {F : E → Set E} {S : Set E}
    (hS : IsClosed S) {x₀ : E} (hx₀ : x₀ ∈ S)
    (hconv : ∀ y ∈ S, Convex ℝ (F y))
    (hbdd : Dynamics.IsLocallyBoundedSetValuedOn F S)
    (hosc : Dynamics.IsOuterSemicontinuousOn F S)
    (htan : ∀ y ∈ S, (F y ∩ tangentConeAt ℝ≥0 S y).Nonempty) :
    ∃ T > (0 : ℝ), ∃ γ : ℝ → E, γ 0 = x₀ ∧ IsViableDiffInclusionSolOn F S T γ := by
  obtain ⟨T, hT, γ, hγ0, _, hγ_sol⟩ := exists_viableDiffInclusionSolOn_of_nhds hS hx₀
    Filter.univ_mem (fun y hy ↦ hconv y hy.2) (hbdd.mono Set.inter_subset_right)
    (hosc.mono Set.inter_subset_right) (fun y hy ↦ htan y hy.2)
  exact ⟨T, hT, γ, hγ0, hγ_sol⟩

/-- **Marchaud local viability theorem (global Marchaud map form)**: if `S` is closed, `x₀ ∈ S`,
`fun x ↦ -F x` is a Marchaud map, and `(F y ∩ tangentConeAt ℝ≥0 S y).Nonempty` for all `y ∈ S`,
then there exists `T > 0` and a viable solution `γ` on `[0, T]` starting at `x₀`. -/
theorem exists_viableDiffInclusionSolOn_of_isMarchaudMap {F : E → Set E} {S : Set E}
    (hS : IsClosed S) (hF : IsMarchaudMap (fun x ↦ -F x)) {x₀ : E} (hx₀ : x₀ ∈ S)
    (htan : ∀ y ∈ S, (F y ∩ tangentConeAt ℝ≥0 S y).Nonempty) :
    ∃ T > (0 : ℝ), ∃ γ : ℝ → E, γ 0 = x₀ ∧ IsViableDiffInclusionSolOn F S T γ := by
  have hF' := isMarchaudMap_neg_iff.mp hF
  exact exists_viableDiffInclusionSolOn_of_on_domain hS hx₀ (fun y _ ↦ hF'.convex y)
    ((Dynamics.isLocallyBoundedSetValued_iff_on_univ.mp hF'.isLocallyBounded).mono
      (Set.subset_univ _))
    ((Dynamics.hasClosedGraphSetValued_iff_isOuterSemicontinuousOn_univ.mp hF'.hasClosedGraph).mono
      (Set.subset_univ _))
    htan

end MarchaudLocalViability

/-! ## Global Solution Extension under Linear Growth -/

section GlobalExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Helper: a priori $L^1$-Grönwall exponential growth bound along any viable solution under
linear growth `‖v‖ ≤ M * (1 + ‖x‖)`. -/
private lemma norm_le_exp_of_viable_linearGrowth {F : E → Set E} {S : Set E}
    {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hlin : ∀ x ∈ S, ∀ v ∈ F x, ‖v‖ ≤ M * (1 + ‖x‖))
    {γ : ℝ → E} (hγ : IsViableDiffInclusionSolOn F S T γ) :
    ∀ t ∈ Set.Icc 0 T, 1 + ‖γ t‖ ≤ (1 + ‖γ 0‖) * Real.exp (M * t) := by
  obtain ⟨⟨v, hv_int, hv_rep, hv_ae⟩, hγ_S⟩ := hγ
  have hcont : ContinuousOn (fun t ↦ 1 + ‖γ t‖) (Set.Icc 0 T) :=
    continuousOn_const.add (IsAbsolutelyContinuousOn.continuousOn hT ⟨v, hv_int, hv_rep⟩).norm
  have hgr : ∀ t ∈ Set.Icc 0 T,
      1 + ‖γ t‖ ≤ (1 + ‖γ 0‖) + ∫ s in (0 : ℝ)..t, M * (1 + ‖γ s‖) := by
    intro t ht
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT])
    have hv_norm_int : IntervalIntegrable (fun s ↦ ‖v s‖) volume 0 t :=
      (hv_int.mono_set hsub).norm
    have hrhs_int : IntervalIntegrable (fun s ↦ M * (1 + ‖γ s‖)) volume 0 t :=
      ((hcont.mono (Set.Icc_subset_Icc_right ht.2)).const_mul M).intervalIntegrable_of_Icc ht.1
    have hae_le : (fun s ↦ ‖v s‖) ≤ᵐ[volume.restrict (Set.Icc 0 t)]
        fun s ↦ M * (1 + ‖γ s‖) := by
      change ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)), ‖v s‖ ≤ M * (1 + ‖γ s‖)
      rw [ae_restrict_iff' measurableSet_Icc] at hv_ae ⊢
      filter_upwards [hv_ae] with s hs hsmem
      have hsI : s ∈ Set.Icc 0 T := ⟨hsmem.1, hsmem.2.trans ht.2⟩
      exact hlin (γ s) (hγ_S s hsI) (v s) (by simpa only [Set.mem_neg, neg_neg] using hs hsI)
    have hint_le := intervalIntegral.integral_mono_ae_restrict ht.1 hv_norm_int hrhs_int hae_le
    have hnorm_t : ‖γ t‖ ≤ ‖γ 0‖ + ∫ s in (0 : ℝ)..t, ‖v s‖ := by
      calc ‖γ t‖ = ‖γ 0 + ∫ s in (0 : ℝ)..t, v s‖ := by rw [hv_rep t ht]
        _ ≤ ‖γ 0‖ + ‖∫ s in (0 : ℝ)..t, v s‖ := norm_add_le _ _
        _ ≤ ‖γ 0‖ + ∫ s in (0 : ℝ)..t, ‖v s‖ :=
            add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht.1)
    linarith
  have hres := le_mul_exp_integral_of_le_add_integral_mul_l1 hcont
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hM) hgr
  intro t ht
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm M t] using hres t ht

/-- Helper: any constant curve `fun _ ↦ y₀` with `y₀ ∈ S` is a trivial viable solution on `[0, 0]`.
-/
private lemma isViableDiffInclusionSolOn_const_zero {F : E → Set E} {S : Set E}
    {y₀ : E} (hy₀ : y₀ ∈ S) : IsViableDiffInclusionSolOn F S 0 (fun _ ↦ y₀) := by
  refine ⟨⟨fun _ ↦ 0, intervalIntegrable_const, fun t _ ↦ by simp, ?_⟩, fun _ _ ↦ hy₀⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff, measure_singleton]] with t ht hmem
  exact False.elim (ht (le_antisymm hmem.2 hmem.1))

/-- Helper: construct a unit-horizon viable solution on `[0, 1]` under linear growth. -/
private lemma exists_viableDiffInclusionSolOn_of_linearGrowth_unit [FiniteDimensional ℝ E]
    {F : E → Set E} {S : Set E} (hS : IsClosed S) {M : ℝ} (hM : 0 ≤ M)
    (hconv : ∀ x ∈ S, Convex ℝ (F x)) (hosc : Dynamics.IsOuterSemicontinuousOn F S)
    (hlin : ∀ x ∈ S, ∀ v ∈ F x, ‖v‖ ≤ M * (1 + ‖x‖))
    (htan : ∀ x ∈ S, (F x ∩ tangentConeAt ℝ≥0 S x).Nonempty)
    {y₀ : E} (hy₀ : y₀ ∈ S) :
    ∃ η : ℝ → E, η 0 = y₀ ∧ IsViableDiffInclusionSolOn F S 1 η := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set R : ℝ := (1 + ‖y₀‖) * Real.exp M
  set M₁ : ℝ := M * (2 + R)
  have hM₁ : 0 ≤ M₁ := by positivity
  set τ : ℝ := 1 / (2 * (M₁ + 1))
  have hτ : 0 < τ := by positivity
  have hstep : ∀ k : ℕ, (k : ℝ) * τ ≤ 1 + τ →
      ∃ η : ℝ → E, η 0 = y₀ ∧ IsViableDiffInclusionSolOn F S ((k : ℝ) * τ) η := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fun _ ↦ y₀, rfl, by simpa using isViableDiffInclusionSolOn_const_zero (F := F) hy₀⟩
    | succ k ih =>
      have hk_le : (k : ℝ) * τ ≤ 1 := by
        have h1 : ((k + 1 : ℕ) : ℝ) * τ = (k : ℝ) * τ + τ := by push_cast; ring
        linarith
      obtain ⟨η₁, hη₁0, hη₁_sol⟩ := ih (hk_le.trans (by linarith))
      set yk : E := η₁ ((k : ℝ) * τ)
      have hyk_S : yk ∈ S := hη₁_sol.mem_set ⟨by positivity, le_rfl⟩
      have hyk_norm : ‖yk‖ ≤ R := by
        have hgr := norm_le_exp_of_viable_linearGrowth hM (by positivity) hlin hη₁_sol
          ((k : ℝ) * τ) ⟨by positivity, le_rfl⟩
        rw [hη₁0] at hgr
        have := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_of_le_one_right hM hk_le)) (by positivity : 0 ≤ 1 + ‖y₀‖)
        linarith
      have hbdd_ball : ∀ z ∈ Metric.closedBall yk 1 ∩ S, ∀ v ∈ F z, ‖v‖ ≤ M₁ := fun z hz v hv ↦ by
        have := Metric.mem_closedBall.mp hz.1; rw [dist_eq_norm] at this
        have hz_norm : ‖z‖ ≤ R + 1 := by linarith [norm_sub_norm_le z yk]
        exact (hlin z hz.2 v hv).trans (mul_le_mul_of_nonneg_left (by linarith) hM)
      obtain ⟨η₂, hη₂0, _, hη₂_sol⟩ := exists_viableDiffInclusionSolOn_of_closedBall hS hyk_S
        zero_lt_one hM₁ (fun z hz ↦ hconv z hz.2) hbdd_ball
        (hosc.mono Set.inter_subset_right) (fun z hz ↦ htan z hz.2)
      refine ⟨fun t ↦ if t ≤ (k : ℝ) * τ then η₁ t else η₂ (t - (k : ℝ) * τ), ?_, ?_⟩
      · dsimp only; rw [ite_eq_left (by positivity)]; exact hη₁0
      · rw [show ((k + 1 : ℕ) : ℝ) * τ = (k : ℝ) * τ + τ by push_cast; ring]
        exact hη₁_sol.concat (by positivity) hτ.le hη₂_sol hη₂0
  set N : ℕ := Nat.floor (1 / τ) + 1
  have hN_ge : 1 ≤ (N : ℝ) * τ := by
    have hlt : 1 / τ < (N : ℝ) := by push_cast [N]; exact Nat.lt_floor_add_one (1 / τ)
    simpa only [one_div, inv_mul_cancel₀ hτ.ne'] using (mul_le_mul_of_nonneg_right hlt.le hτ.le)
  have hN_le : (N : ℝ) * τ ≤ 1 + τ := by
    have hle : (Nat.floor (1 / τ) : ℝ) ≤ 1 / τ := Nat.floor_le (by positivity)
    calc (N : ℝ) * τ = (Nat.floor (1 / τ) : ℝ) * τ + τ := by push_cast [N]; ring
      _ ≤ (1 / τ) * τ + τ := by gcongr
      _ = 1 + τ := by field_simp [hτ.ne']
  obtain ⟨η, hη0, hη_sol⟩ := hstep N hN_le
  exact ⟨η, hη0, hη_sol.mono zero_le_one hN_ge⟩

/-- **Global viable solution extension under linear growth**: on a finite-dimensional real normed
space `E`, if `S` is closed, `F` is convex-valued on `S`, outer semicontinuous on `S`, satisfies
linear growth `‖v‖ ≤ M * (1 + ‖x‖)` on `S`, and meets `tangentConeAt ℝ≥0 S x` at every `x ∈ S`,
then for every `x₀ ∈ S` there exists a global viable solution `γ` on `[0, ∞)` with `γ 0 = x₀`. -/
theorem exists_viableDiffInclusionSol_of_linearGrowth [FiniteDimensional ℝ E]
    {F : E → Set E} {S : Set E} (hS : IsClosed S) {M : ℝ} (hM : 0 ≤ M)
    (hconv : ∀ x ∈ S, Convex ℝ (F x)) (hosc : Dynamics.IsOuterSemicontinuousOn F S)
    (hlin : ∀ x ∈ S, ∀ v ∈ F x, ‖v‖ ≤ M * (1 + ‖x‖))
    (htan : ∀ x ∈ S, (F x ∩ tangentConeAt ℝ≥0 S x).Nonempty)
    {x₀ : E} (hx₀ : x₀ ∈ S) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ IsViableDiffInclusionSol F S γ := by
  classical
  let seq : ∀ k : ℕ, {γ : ℝ → E // γ 0 = x₀ ∧ IsViableDiffInclusionSolOn F S (k : ℝ) γ} :=
    Nat.rec ⟨fun _ ↦ x₀, rfl, by simpa using isViableDiffInclusionSolOn_const_zero (F := F) hx₀⟩
      fun k cur ↦ by
      have hex := exists_viableDiffInclusionSolOn_of_linearGrowth_unit hS hM hconv hosc hlin htan
        (cur.2.2.mem_set ⟨Nat.cast_nonneg k, le_rfl⟩)
      refine ⟨fun t ↦ if t ≤ (k : ℝ) then cur.1 t else hex.choose (t - (k : ℝ)), ?_, ?_⟩
      · dsimp only; rw [ite_eq_left (Nat.cast_nonneg k)]; exact cur.2.1
      · rw [Nat.cast_succ]
        exact cur.2.2.concat (Nat.cast_nonneg k) zero_le_one hex.choose_spec.2 hex.choose_spec.1
  have hagree : ∀ k d : ℕ, ∀ t ≤ (k : ℝ), (seq (k + d)).1 t = (seq k).1 t := fun k d t ht ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      have hle : t ≤ ((k + d : ℕ) : ℝ) := ht.trans (by push_cast; linarith)
      calc (seq (k + (d + 1))).1 t = (seq ((k + d) + 1)).1 t := by rw [← add_assoc]
        _ = (seq (k + d)).1 t := ite_eq_left hle
        _ = (seq k).1 t := ih
  let γ : ℝ → E := fun t ↦ (seq (Nat.ceil (max t 0) + 1)).1 t
  have hγ_eqOn : ∀ T : ℝ, 0 ≤ T →
      Set.EqOn γ (seq (Nat.ceil T + 1)).1 (Set.Icc 0 T) := fun T hT t ht ↦ by
    have hle_ceil : Nat.ceil (max t 0) + 1 ≤ Nat.ceil T + 1 :=
      Nat.add_le_add_right (Nat.ceil_mono (max_le ht.2 hT)) 1
    have ht_le : t ≤ ((Nat.ceil (max t 0) + 1 : ℕ) : ℝ) := by
      have := Nat.le_ceil (max t 0); push_cast; linarith [le_max_left t 0]
    rw [show Nat.ceil T + 1 = (Nat.ceil (max t 0) + 1) +
        (Nat.ceil T + 1 - (Nat.ceil (max t 0) + 1)) by omega]
    exact (hagree _ _ t ht_le).symm
  have hγ_sol_T : ∀ T > (0 : ℝ), IsViableDiffInclusionSolOn F S T γ := fun T hT ↦ by
    have hT_le : T ≤ ((Nat.ceil T + 1 : ℕ) : ℝ) := by have := Nat.le_ceil T; push_cast; linarith
    have hsub := (seq (Nat.ceil T + 1)).2.2.mono hT.le hT_le
    refine ⟨isDiffInclusionSolOn_congr hT.le (hγ_eqOn T hT.le).symm hsub.1, fun t ht ↦ ?_⟩
    rw [hγ_eqOn T hT.le ht]; exact hsub.2 t ht
  have hγ0 : γ 0 = x₀ := by
    rw [hγ_eqOn 1 zero_le_one ⟨le_rfl, zero_le_one⟩]; exact (seq (Nat.ceil (1 : ℝ) + 1)).2.1
  have hγ_cont : ContinuousOn γ (Set.Ici 0) := fun t ht ↦ by
    have ht1 : (0 : ℝ) ≤ t + 1 := by linarith [Set.mem_Ici.mp ht]
    have hcont_seq := ((seq (Nat.ceil (t + 1) + 1)).2.2.mono ht1 (by
      have := Nat.le_ceil (t + 1); push_cast; linarith)).isAbsolutelyContinuousOn.continuousOn ht1
    have hcwa_γ : ContinuousWithinAt γ (Set.Icc 0 (t + 1)) t :=
      (hcont_seq t ⟨Set.mem_Ici.mp ht, by linarith⟩).congr
        (fun s hs ↦ hγ_eqOn (t + 1) ht1 hs) (hγ_eqOn (t + 1) ht1 ⟨ht, by linarith⟩)
    exact hcwa_γ.mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds
        (by linarith : t < t + 1)))) fun s hs ↦ ⟨hs.1, hs.2.le⟩)
  exact ⟨γ, hγ0, ⟨⟨hγ_cont, fun T hT ↦ (hγ_sol_T T hT).1⟩,
    fun t ht ↦ (hγ_sol_T (t + 1) (by linarith)).2 t ⟨ht, by linarith⟩⟩⟩

end GlobalExtension

/-! ## Active and Sharpness Witnesses -/

section Witnesses

/-- **Positive planar witness**: on `EuclideanSpace ℝ (Fin 2)` with the closed unit disk
`S = Metric.closedBall 0 1`, the set-valued radial contraction
`F x = {v | ∃ c ∈ Set.Icc (-2) (-1), v = c • x}` satisfies all hypotheses of
`exists_viableDiffInclusionSol_of_linearGrowth`, and admits global viable solutions from every
initial state `x₀ ∈ S`. -/
theorem exists_viableDiffInclusionSol_closedBall_fin_two :
    let E := EuclideanSpace ℝ (Fin 2)
    let S : Set E := Metric.closedBall (0 : E) 1
    let F : E → Set E := fun x ↦ {v : E | ∃ c ∈ Set.Icc (-2 : ℝ) (-1), v = c • x}
    IsClosed S ∧ (∀ x ∈ S, Convex ℝ (F x)) ∧ Dynamics.IsOuterSemicontinuousOn F S ∧
      (∀ x ∈ S, ∀ v ∈ F x, ‖v‖ ≤ 2 * (1 + ‖x‖)) ∧
      (∀ x ∈ S, (F x ∩ tangentConeAt ℝ≥0 S x).Nonempty) ∧
      (∀ x₀ ∈ S, ∃ γ : ℝ → E, γ 0 = x₀ ∧ IsViableDiffInclusionSol F S γ) := by
  intro E S F
  have hS : IsClosed S := isClosed_closedBall
  have hconv : ∀ x ∈ S, Convex ℝ (F x) := fun x _ ↦ by
    have heq : F x = (fun c : ℝ ↦ c • x) '' Set.Icc (-2 : ℝ) (-1) := by ext v; simp [F, eq_comm]
    rw [heq]; exact (convex_Icc (-2 : ℝ) (-1)).linear_image ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight x)
  have hosc : Dynamics.IsOuterSemicontinuousOn F S := by
    intro x _ xs vs v _ hxs hmem hvs
    choose cs hcs hvseq using hmem
    obtain ⟨c, hc_mem, φ, hφ, hc_lim⟩ := isCompact_Icc.tendsto_subseq hcs
    have hv_lim := hc_lim.smul (hxs.comp hφ.tendsto_atTop)
    exact ⟨c, hc_mem, tendsto_nhds_unique (hvs.comp hφ.tendsto_atTop)
      (hv_lim.congr fun k ↦ (hvseq (φ k)).symm)⟩
  have hlin : ∀ x ∈ S, ∀ v ∈ F x, ‖v‖ ≤ 2 * (1 + ‖x‖) := by
    rintro x _ v ⟨c, hc, rfl⟩
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |c| ≤ 2 := abs_le.mpr ⟨hc.1, by linarith [hc.2]⟩
    nlinarith [norm_nonneg x]
  have htan : ∀ x ∈ S, (F x ∩ tangentConeAt ℝ≥0 S x).Nonempty := fun x hx ↦ by
    refine ⟨-x, ⟨-1, ⟨by norm_num, by norm_num⟩, by simp⟩, ?_⟩
    have hderiv : HasDerivAt (fun s : ℝ ↦ (1 - s) • x) (-x) 0 := by
      have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).smul_const x
      simpa using h
    refine hasDerivWithinAt_mem_tangentConeAt (by simp) hderiv.hasDerivWithinAt ?_
    filter_upwards [Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))] with s hs
    have hs0 : 0 ≤ s := Set.mem_Ici.mp hs.1
    have hs1 : s < 1 := Set.mem_Iio.mp hs.2
    dsimp only [S]
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith)]
    have hx1 : ‖x‖ ≤ 1 := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hx
    nlinarith [norm_nonneg x]
  refine ⟨hS, hconv, hosc, hlin, htan, fun x₀ hx₀ ↦
    exists_viableDiffInclusionSol_of_linearGrowth hS (by norm_num) hconv hosc hlin htan hx₀⟩

/-- **Sharpness witness 1 (tangency condition is essential)**: on `EuclideanSpace ℝ (Fin 2)` with
`S = Metric.closedBall 0 1` and constant drift `F x = {e₀}` (`e₀ = (1, 0)`), `F` is Marchaud
and bounded, yet at `x₀ = e₀ ∈ S` the tangency intersection `F x₀ ∩ tangentConeAt ℝ≥0 S x₀` is
empty and no viable solution exists on `[0, T]` for any `T > 0`. -/
theorem marchaud_viability_tangency_sharp :
    let E := EuclideanSpace ℝ (Fin 2)
    let S : Set E := Metric.closedBall (0 : E) 1
    let e₀ : E := EuclideanSpace.single 0 1
    let F : E → Set E := fun _ ↦ {e₀}
    IsClosed S ∧ e₀ ∈ S ∧ IsMarchaudMap F ∧
      (F e₀ ∩ tangentConeAt ℝ≥0 S e₀ = ∅) ∧
      (∀ T > (0 : ℝ), ¬ ∃ γ : ℝ → E, γ 0 = e₀ ∧ IsViableDiffInclusionSolOn F S T γ) := by
  intro E S e₀ F
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow,
      EuclideanSpace.norm_sq_eq]
    simp [e₀]
  have he₀_S : e₀ ∈ S := by simp [S, Metric.mem_closedBall, dist_zero_right, he₀_norm]
  have hno_tan : F e₀ ∩ tangentConeAt ℝ≥0 S e₀ = ∅ := by
    ext v; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, F, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro rfl hvT
    obtain ⟨h, y, hh_pos, _, hyS, hlim⟩ := mem_tangentConeAt_nnreal_iff_seq.mp hvT
    have hnorm_lim : Tendsto (fun k ↦ ⟪e₀, (h k)⁻¹ • (y k - e₀)⟫_ℝ) atTop (𝓝 ⟪e₀, e₀⟫_ℝ) :=
      ((continuous_inner (𝕜 := ℝ)).comp (continuous_const.prodMk continuous_id)
        : Continuous fun v : E ↦ ⟪e₀, v⟫_ℝ).continuousAt.tendsto.comp hlim
    have hle0 : ∀ k, ⟪e₀, (h k)⁻¹ • (y k - e₀)⟫_ℝ ≤ 0 := fun k ↦ by
      rw [inner_smul_right, inner_sub_right]
      have hy1 : ‖y k‖ ≤ 1 := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hyS k
      have hcs := real_inner_le_norm e₀ (y k)
      have h1 : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hh_pos k).le)
        (by linarith [mul_le_of_le_one_right (norm_nonneg e₀) hy1])
    have hpos : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
    linarith [le_of_tendsto hnorm_lim (Eventually.of_forall hle0)]
  refine ⟨isClosed_closedBall, he₀_S, isMarchaudMap_singleton_of_continuous continuous_const,
    hno_tan, fun T hT ⟨γ, hγ0, ⟨⟨v, _, hv_rep, hv_ae⟩, hγ_S⟩⟩ ↦ ?_⟩
  have hveq : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), v s = e₀ := hv_ae.mono fun s hs ↦ by
    have hF : F (γ s) = ({e₀} : Set E) := rfl
    simpa [hF, Set.mem_neg, Set.mem_singleton_iff] using hs
  have hcongr : ∫ s in (0 : ℝ)..T, v s = ∫ _ in (0 : ℝ)..T, e₀ := intervalIntegral.integral_congr_ae
    (((ae_restrict_iff' measurableSet_Icc).mp hveq).mono fun s hs hsmem ↦ by
      rw [Set.uIoc_of_le hT.le] at hsmem; exact hs ⟨hsmem.1.le, hsmem.2⟩)
  have hγT : γ T = (1 + T) • e₀ := by
    rw [hv_rep T ⟨hT.le, le_rfl⟩, hγ0, add_smul, one_smul, hcongr,
      intervalIntegral.integral_const, sub_zero]
  have hmem := hγ_S T ⟨hT.le, le_rfl⟩; dsimp only [S] at hmem
  rw [hγT, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith),
    he₀_norm, mul_one] at hmem
  linarith

/-- **Sharpness witness 2 (closedness of `S` is essential)**: on `ℝ` with the open interval
`S = Set.Ioo (-1) 1` and `F x = {1}`, `F` is Marchaud and `1 ∈ F x ∩ tangentConeAt ℝ≥0 S x` for
all `x ∈ S`, yet no viable solution on `[0, 1]` exists starting at `0 ∈ S`. -/
theorem marchaud_viability_closedness_sharp :
    let S : Set ℝ := Set.Ioo (-1 : ℝ) 1
    let F : ℝ → Set ℝ := fun _ ↦ {1}
    ¬ IsClosed S ∧ (0 : ℝ) ∈ S ∧ IsMarchaudMap F ∧
      (∀ x ∈ S, (F x ∩ tangentConeAt ℝ≥0 S x).Nonempty) ∧
      ¬ ∃ γ : ℝ → ℝ, γ 0 = 0 ∧ IsViableDiffInclusionSolOn F S 1 γ := by
  intro S F
  refine ⟨fun hcl ↦ ?_, ⟨by norm_num, by norm_num⟩,
    isMarchaudMap_singleton_of_continuous continuous_const, fun x hx ↦ ?_,
    fun ⟨γ, hγ0, ⟨⟨v, _, hv_rep, hv_ae⟩, hγ_S⟩⟩ ↦ ?_⟩
  · have hmem : (1 : ℝ) ∈ closure S := by
      rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]; exact ⟨by norm_num, le_rfl⟩
    exact lt_irrefl (1 : ℝ) (hcl.closure_eq ▸ hmem).2
  · have hxint : x ∈ interior S := (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).interior_eq.symm ▸ hx
    rw [tangentConeAt_eq_univ_of_mem_interior hxint, Set.inter_univ]; exact Set.singleton_nonempty 1
  · have hveq : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), v s = 1 := hv_ae.mono fun s hs ↦ by
      rw [Set.mem_neg, Set.mem_singleton_iff] at hs; simpa using congrArg Neg.neg hs
    have hcongr : ∫ s in (0 : ℝ)..1, v s = ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_congr_ae (((ae_restrict_iff' measurableSet_Icc).mp hveq).mono
        fun s hs hsmem ↦ by
          rw [Set.uIoc_of_le zero_le_one] at hsmem; exact hs ⟨hsmem.1.le, hsmem.2⟩)
    have hγ1 : γ 1 = 1 := by rw [hv_rep 1 ⟨zero_le_one, le_rfl⟩, hγ0, zero_add, hcongr]; simp
    have h1 := hγ_S 1 ⟨zero_le_one, le_rfl⟩; rw [hγ1] at h1; exact lt_irrefl (1 : ℝ) h1.2

/-- **Sharpness witness 3 (linear growth is essential for global extension)**: on `ℝ` with
`S = Set.univ` and `F x = {x ^ 2}`, `F` satisfies all local Marchaud and tangency conditions, yet
starting at `x₀ = 1` there is no global viable solution (no solution exists on `[0, 1]`). -/
theorem marchaud_viability_linearGrowth_sharp :
    let F : ℝ → Set ℝ := fun x ↦ {x ^ 2}
    IsClosed (Set.univ : Set ℝ) ∧ (∀ x : ℝ, Convex ℝ (F x)) ∧
      Dynamics.IsOuterSemicontinuousOn F Set.univ ∧
      (∀ x : ℝ, (F x ∩ tangentConeAt ℝ≥0 Set.univ x).Nonempty) ∧
      ¬ ∃ γ : ℝ → ℝ, γ 0 = 1 ∧ IsViableDiffInclusionSol F Set.univ γ := by
  intro F
  refine ⟨isClosed_univ, fun x ↦ convex_singleton _,
    Dynamics.isOuterSemicontinuousOn_singleton (continuous_pow 2).continuousOn,
    fun x ↦ ⟨x ^ 2, rfl, by simp [tangentConeAt_univ]⟩, fun ⟨γ, hγ0, hγ_sol⟩ ↦ ?_⟩
  obtain ⟨v, hv_int, hv_rep, hv_ae⟩ := (hγ_sol.isViableDiffInclusionSolOn zero_lt_one).1
  have hcont := IsAbsolutelyContinuousOn.continuousOn zero_le_one ⟨v, hv_int, hv_rep⟩
  have hveq : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), v s = (γ s) ^ 2 :=
    hv_ae.mono fun s hs ↦ by
      rw [Set.mem_neg, Set.mem_singleton_iff] at hs; simpa using congrArg Neg.neg hs
  have hrep_sq : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = 1 + ∫ s in (0 : ℝ)..t, (γ s) ^ 2 := fun t ht ↦ by
    rw [hv_rep t ht, hγ0]; congr 1
    exact intervalIntegral.integral_congr_ae (((ae_restrict_iff' measurableSet_Icc).mp hveq).mono
      fun s hs hsmem ↦ by
        rw [Set.uIoc_of_le ht.1] at hsmem; exact hs ⟨hsmem.1.le, hsmem.2.trans ht.2⟩)
  have hge1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 ≤ γ t := fun t ht ↦ by
    rw [hrep_sq t ht]
    linarith [intervalIntegral.integral_nonneg (μ := volume) ht.1 fun s _ ↦ sq_nonneg (γ s)]
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt γ ((γ t) ^ 2) t := fun t ht ↦ by
    have hcont_sq : ContinuousOn (fun s ↦ (γ s) ^ 2) (Set.uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]; exact hcont.pow 2
    have hsub := (hcont_sq.intervalIntegrable (μ := volume)).mono_set (Set.uIcc_subset_uIcc
      left_mem_uIcc (by rw [uIcc_of_le zero_le_one]; exact Set.Ioo_subset_Icc_self ht))
    have h1 : HasDerivAt (fun x ↦ 1 + ∫ s in (0 : ℝ)..x, (γ s) ^ 2) ((γ t) ^ 2) t := by
      convert (hasDerivAt_const t (1 : ℝ)).add (intervalIntegral.integral_hasDerivAt_right hsub
        (((hcont.pow 2).mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hcont_sq.continuousAt (by rw [uIcc_of_le zero_le_one]; exact Icc_mem_nhds ht.1 ht.2)))
        using 1
      simp
    exact h1.congr_of_eventuallyEq (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun x hx ↦
      hrep_sq x (Set.Ioo_subset_Icc_self hx))
  let ψ : ℝ → ℝ := fun t ↦ t + (γ t)⁻¹
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
    continuousOn_id.add (hcont.inv₀ fun t ht ↦ by linarith [hge1 t ht])
  have hψ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ 0 t := fun t ht ↦ by
    have hne : γ t ≠ 0 := by linarith [hge1 t (Set.Ioo_subset_Icc_self ht)]
    exact ((hasDerivAt_id t).add ((hderiv t ht).inv hne)).congr_deriv
      (by rw [neg_div, div_self (pow_ne_zero 2 hne), add_neg_cancel])
  have hψ_const : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, ψ x = ψ y := fun x hx y hy ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht ↦ (hψ_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hψ_deriv t ht).deriv) hx hy
  have hψ_end : ∀ a ∈ ({0, 1} : Set ℝ), ψ a = ψ (1 / 2) := fun a ha ↦ by
    have ha_Icc : a ∈ Set.Icc (0 : ℝ) 1 := by rcases ha with rfl | rfl <;> norm_num
    have hne : (𝓝[Set.Ioo (0 : ℝ) 1] a).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]; exact ha_Icc
    exact tendsto_nhds_unique
      ((hψ_cont a ha_Icc).tendsto.mono_left (nhdsWithin_mono a Set.Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦
        (hψ_const x hx _ (by norm_num)).symm))
  have heq10 : ψ 1 = ψ 0 := (hψ_end 1 (by simp)).trans (hψ_end 0 (by simp)).symm
  dsimp only [ψ] at heq10; rw [hγ0, inv_one, zero_add] at heq10
  have hinv0 : (γ 1)⁻¹ = 0 := by linarith
  linarith [inv_pos.mpr (by linarith [hge1 1 ⟨zero_le_one, le_rfl⟩] : 0 < γ 1)]

end Witnesses

end ODE
