/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Dynamics/HybridSystem/BasicCondition.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import OpenWorldRecursiveViability.Upstream.DifferentialInclusion
import OpenWorldRecursiveViability.Upstream.HybridArc

/-!
# Set-Valued Semicontinuity, Hybrid Basic Conditions, and $\rho$-Enlargements

Regularity theory for set-valued mappings and hybrid inclusions:

1. **Outer semicontinuity and closed graphs**: `Dynamics.IsOuterSemicontinuousWithinAt`,
   `Dynamics.IsOuterSemicontinuousAt`, and `Dynamics.IsOuterSemicontinuousOn` formalize sequential
   outer semicontinuity relative to a domain $D$, proving closedness of values, closed-graph
   equivalence over first-countable spaces (`Dynamics.isOuterSemicontinuousOn_iff_isClosed_graph`),
   the direct equivalence with `ODE.HasClosedGraphSetValued`, and closure under continuous
   singletons, Cartesian products, continuous pre-composition, and homeomorphism images.
2. **Local boundedness relative to a domain**: `Dynamics.IsLocallyBoundedSetValuedWithinAt` and
   `Dynamics.IsLocallyBoundedSetValuedOn` capture neighborhood boundedness of
   $\bigcup_{z \in U \cap D} M(z)$, bridging directly to `ODE.IsLocallyBoundedSetValued` and
   establishing preservation under continuous singletons, products, continuous pre-composition, and
   Lipschitz post-composition.
3. **Upper/lower semicontinuity, continuity, and OSC/USC equivalence**:
   `Dynamics.IsUpperSemicontinuousSetValuedWithinAt`,
   `Dynamics.IsLowerSemicontinuousSetValuedWithinAt`, and
   `Dynamics.IsContinuousSetValuedWithinAt` (with `At`/`On` variants) establish unconditional
   equivalence between open-thickening, closed-thickening, and Minkowski closed-ball upper
   semicontinuity (`Dynamics.isUpperSemicontinuousSetValuedAt_iff_smul_closedBall`), prove the
   outer/upper semicontinuity bridge
   (`Dynamics.IsUpperSemicontinuousSetValuedWithinAt.isOuterSemicontinuousWithinAt`,
   `Dynamics.IsOuterSemicontinuousWithinAt.isUpperSemicontinuousSetValuedWithinAt`), characterize
   local boundedness of upper semicontinuous maps by boundedness of `M x`, and exhibit sharpness
   counterexamples.
4. **Hybrid basic conditions and $\rho$-enlargements**:
   `Dynamics.HybridInclusion.SatisfiesBasicConditions` formalizes the Hybrid Basic Conditions on
   `Dynamics.HybridInclusion`, with constructors from `ODE.IsMarchaudMap`, deterministic systems
   (`Dynamics.HybridInclusion.satisfiesBasicConditions_ofDeterministic`, and its characterization on
   proper spaces), Cartesian products (`Dynamics.HybridInclusion.prod`), continuous linear
   equivalences (`Dynamics.HybridInclusion.mapEquiv`), and the bouncing ball
   (`Dynamics.satisfiesBasicConditions_bouncingBallInclusion`). `Dynamics.HybridInclusion.enlarge`
   constructs the $\rho$-enlargement $\mathcal{H}_\rho = (C_\rho, F_\rho, D_\rho, G_\rho)$ with
   monotonicity, convexity, `Metric.cthickening` / `ODE.setValuedEnlargement` bridges, and solution
   inclusion (`Dynamics.HybridInclusion.IsSolution.enlarge`).
5. **Non-vacuity and non-tautology witnesses**: `[Nontrivial]` positive and negative witnesses on
   $\mathbb{R}$ and $\mathbb{R} \times \mathbb{R}$ for every new predicate.

## Main declarations

- `Dynamics.IsOuterSemicontinuousWithinAt`, `Dynamics.IsOuterSemicontinuousAt`,
  `Dynamics.IsOuterSemicontinuousOn`, `Dynamics.isOuterSemicontinuousOn_iff_isClosed_graph`,
  `Dynamics.hasClosedGraphSetValued_iff_isOuterSemicontinuousOn_univ`: sequential outer
  semicontinuity and closed-graph equivalences.
- `Dynamics.IsLocallyBoundedSetValuedWithinAt`, `Dynamics.IsLocallyBoundedSetValuedOn`,
  `Dynamics.isLocallyBoundedSetValued_iff_on_univ`: domain-relative local boundedness and bridge to
  `ODE.IsLocallyBoundedSetValued`.
- `Dynamics.IsUpperSemicontinuousSetValuedWithinAt`, `Dynamics.IsUpperSemicontinuousSetValuedAt`,
  `Dynamics.IsUpperSemicontinuousSetValuedOn`, `Dynamics.IsLowerSemicontinuousSetValuedWithinAt`,
  `Dynamics.IsLowerSemicontinuousSetValuedAt`, `Dynamics.IsLowerSemicontinuousSetValuedOn`,
  `Dynamics.IsContinuousSetValuedWithinAt`, `Dynamics.IsContinuousSetValuedAt`,
  `Dynamics.IsContinuousSetValuedOn`: set-valued semicontinuity and continuity predicates.
- `Dynamics.IsUpperSemicontinuousSetValuedWithinAt.isOuterSemicontinuousWithinAt`,
  `Dynamics.IsOuterSemicontinuousWithinAt.isUpperSemicontinuousSetValuedWithinAt`,
  `Dynamics.isOuterSemicontinuousWithinAt_iff_isUpperSemicontinuous`,
  `Dynamics.IsUpperSemicontinuousSetValuedWithinAt.isLocallyBounded_iff_isBounded`:
  outer/upper semicontinuity equivalence and boundedness characterization.
- `Dynamics.HybridInclusion.SatisfiesBasicConditions`, `Dynamics.HybridInclusion.prod`,
  `Dynamics.HybridInclusion.mapEquiv`, `Dynamics.HybridInclusion.enlarge`,
  `Dynamics.HybridInclusion.IsSolution.enlarge`: hybrid basic conditions and $\rho$-enlargement.
-/

section

open Filter Metric Set
open scoped Pointwise Topology

namespace Dynamics

open PaperLib.Dynamics

/-! ### Outer semicontinuity -/

section OuterSemicontinuous

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A set-valued map `M : X → Set Y` is *outer semicontinuous within `D` at `x`* if whenever
`xs n ∈ D` converges to `x` and `ys n ∈ M (xs n)` converges to `y`, we have `y ∈ M x`. -/
def IsOuterSemicontinuousWithinAt (M : X → Set Y) (D : Set X) (x : X) : Prop :=
  ∀ ⦃xs : ℕ → X⦄ ⦃ys : ℕ → Y⦄ ⦃y : Y⦄, (∀ n, xs n ∈ D) → Tendsto xs atTop (𝓝 x) →
    (∀ n, ys n ∈ M (xs n)) → Tendsto ys atTop (𝓝 y) → y ∈ M x
lemma isOuterSemicontinuousWithinAt_def (M : X → Set Y) (D : Set X) (x : X) :
    IsOuterSemicontinuousWithinAt M D x =
      (∀ ⦃xs : ℕ → X⦄ ⦃ys : ℕ → Y⦄ ⦃y : Y⦄, (∀ n, xs n ∈ D) → Tendsto xs atTop (𝓝 x) →
        (∀ n, ys n ∈ M (xs n)) → Tendsto ys atTop (𝓝 y) → y ∈ M x) := rfl
@[simp, grind =] lemma isOuterSemicontinuousWithinAt_iff {M : X → Set Y} {D : Set X} {x : X} :
    IsOuterSemicontinuousWithinAt M D x ↔
      ∀ ⦃xs : ℕ → X⦄ ⦃ys : ℕ → Y⦄ ⦃y : Y⦄, (∀ n, xs n ∈ D) → Tendsto xs atTop (𝓝 x) →
        (∀ n, ys n ∈ M (xs n)) → Tendsto ys atTop (𝓝 y) → y ∈ M x := Iff.rfl

/-- A set-valued map `M : X → Set Y` is *outer semicontinuous at `x`* if whenever `xs` converges to
`x` and `ys n ∈ M (xs n)` converges to `y`, we have `y ∈ M x`. -/
def IsOuterSemicontinuousAt (M : X → Set Y) (x : X) : Prop :=
  ∀ ⦃xs : ℕ → X⦄ ⦃ys : ℕ → Y⦄ ⦃y : Y⦄,
    Tendsto xs atTop (𝓝 x) → (∀ n, ys n ∈ M (xs n)) → Tendsto ys atTop (𝓝 y) → y ∈ M x
lemma isOuterSemicontinuousAt_def (M : X → Set Y) (x : X) :
    IsOuterSemicontinuousAt M x =
      (∀ ⦃xs : ℕ → X⦄ ⦃ys : ℕ → Y⦄ ⦃y : Y⦄,
        Tendsto xs atTop (𝓝 x) → (∀ n, ys n ∈ M (xs n)) → Tendsto ys atTop (𝓝 y) → y ∈ M x) := rfl
@[simp, grind =] lemma isOuterSemicontinuousAt_iff {M : X → Set Y} {x : X} :
    IsOuterSemicontinuousAt M x ↔
      ∀ ⦃xs : ℕ → X⦄ ⦃ys : ℕ → Y⦄ ⦃y : Y⦄,
        Tendsto xs atTop (𝓝 x) → (∀ n, ys n ∈ M (xs n)) → Tendsto ys atTop (𝓝 y) → y ∈ M x :=
  Iff.rfl

/-- A set-valued map `M : X → Set Y` is *outer semicontinuous on `D`* if it is outer semicontinuous
within `D` at every `x ∈ D`. -/
def IsOuterSemicontinuousOn (M : X → Set Y) (D : Set X) : Prop :=
  ∀ x ∈ D, IsOuterSemicontinuousWithinAt M D x
lemma isOuterSemicontinuousOn_def (M : X → Set Y) (D : Set X) :
    IsOuterSemicontinuousOn M D = (∀ x ∈ D, IsOuterSemicontinuousWithinAt M D x) := rfl
@[simp, grind =] lemma isOuterSemicontinuousOn_iff {M : X → Set Y} {D : Set X} :
    IsOuterSemicontinuousOn M D ↔ ∀ x ∈ D, IsOuterSemicontinuousWithinAt M D x := Iff.rfl
lemma isOuterSemicontinuousWithinAt_univ_iff {M : X → Set Y} {x : X} :
    IsOuterSemicontinuousWithinAt M Set.univ x ↔ IsOuterSemicontinuousAt M x :=
  ⟨fun h _ _ _ hxs hmem hys ↦ h (fun _ ↦ Set.mem_univ _) hxs hmem hys,
    fun h _ _ _ _ hxs hmem hys ↦ h hxs hmem hys⟩
lemma IsOuterSemicontinuousAt.isOuterSemicontinuousWithinAt {M : X → Set Y} {D : Set X} {x : X}
    (h : IsOuterSemicontinuousAt M x) : IsOuterSemicontinuousWithinAt M D x :=
  fun _ _ _ _ hxs hmem hys ↦ h hxs hmem hys
lemma IsOuterSemicontinuousWithinAt.mono {M : X → Set Y} {D₁ D₂ : Set X} {x : X}
    (h : IsOuterSemicontinuousWithinAt M D₂ x) (hsub : D₁ ⊆ D₂) :
    IsOuterSemicontinuousWithinAt M D₁ x :=
  fun _ _ _ hxsD hxs hmem hys ↦ h (fun n ↦ hsub (hxsD n)) hxs hmem hys
lemma IsOuterSemicontinuousOn.mono {M : X → Set Y} {D₁ D₂ : Set X}
    (h : IsOuterSemicontinuousOn M D₂) (hsub : D₁ ⊆ D₂) : IsOuterSemicontinuousOn M D₁ :=
  fun x hx ↦ (h x (hsub hx)).mono hsub
lemma IsOuterSemicontinuousWithinAt.congr {M₁ M₂ : X → Set Y} {D : Set X} {x : X}
    (h : IsOuterSemicontinuousWithinAt M₁ D x) (hD : ∀ z ∈ D, M₁ z = M₂ z) (hx : M₁ x = M₂ x) :
    IsOuterSemicontinuousWithinAt M₂ D x := fun _ _ _ hxsD hxs hmem hys ↦
  hx ▸ h hxsD hxs (fun n ↦ (hD _ (hxsD n)).symm ▸ hmem n) hys

/-- On a first-countable codomain, `M x` is closed whenever `M` is outer semicontinuous within `D`
at `x ∈ D`. -/
theorem IsOuterSemicontinuousWithinAt.isClosed_apply [FirstCountableTopology Y]
    {M : X → Set Y} {D : Set X} {x : X} (h : IsOuterSemicontinuousWithinAt M D x) (hx : x ∈ D) :
    IsClosed (M x) :=
  IsSeqClosed.isClosed fun _ _ hmem hys ↦ h (fun _ ↦ hx) tendsto_const_nhds hmem hys
lemma isOuterSemicontinuousWithinAt_const {S : Set Y} (hS : IsClosed S) (D : Set X) (x : X) :
    IsOuterSemicontinuousWithinAt (fun _ : X ↦ S) D x :=
  fun _ _ _ _ _ hmem hys ↦ hS.mem_of_tendsto hys (Eventually.of_forall hmem)

/-- A continuous single-valued map into a Hausdorff space induces an outer semicontinuous singleton
set-valued map. -/
theorem isOuterSemicontinuousWithinAt_singleton [T2Space Y] {f : X → Y} {D : Set X} {x : X}
    (hf : ContinuousWithinAt f D x) : IsOuterSemicontinuousWithinAt (fun z ↦ {f z}) D x := by
  intro xs ys y hxsD hxs hmem hys
  have hfxs : Tendsto (f ∘ xs) atTop (𝓝 (f x)) :=
    hf.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hxs, Eventually.of_forall hxsD⟩)
  have heq : ys = f ∘ xs := funext fun n ↦ Set.mem_singleton_iff.mp (hmem n)
  rw [heq] at hys
  exact Set.mem_singleton_iff.mpr (tendsto_nhds_unique hys hfxs)
lemma isOuterSemicontinuousOn_singleton [T2Space Y] {f : X → Y} {D : Set X}
    (hf : ContinuousOn f D) : IsOuterSemicontinuousOn (fun z ↦ {f z}) D :=
  fun x hx ↦ isOuterSemicontinuousWithinAt_singleton (hf x hx)
lemma isOuterSemicontinuousAt_singleton [T2Space Y] {f : X → Y} (hf : Continuous f) (x : X) :
    IsOuterSemicontinuousAt (fun z ↦ {f z}) x :=
  isOuterSemicontinuousWithinAt_univ_iff.mp
    (isOuterSemicontinuousWithinAt_singleton hf.continuousWithinAt)

/-- Outer semicontinuity is preserved under Cartesian products `x ↦ F₁ x ×ˢ F₂ x`. -/
theorem IsOuterSemicontinuousWithinAt.prod {F₁ : X → Set Y} {F₂ : X → Set Z} {D : Set X} {x : X}
    (h₁ : IsOuterSemicontinuousWithinAt F₁ D x) (h₂ : IsOuterSemicontinuousWithinAt F₂ D x) :
    IsOuterSemicontinuousWithinAt (fun z ↦ F₁ z ×ˢ F₂ z) D x :=
  fun _ _ _ hxsD hxs hmem hys ↦
    ⟨h₁ hxsD hxs (fun n ↦ (hmem n).1) (continuous_fst.continuousAt.tendsto.comp hys),
      h₂ hxsD hxs (fun n ↦ (hmem n).2) (continuous_snd.continuousAt.tendsto.comp hys)⟩
lemma IsOuterSemicontinuousOn.prod {F₁ : X → Set Y} {F₂ : X → Set Z} {D : Set X}
    (h₁ : IsOuterSemicontinuousOn F₁ D) (h₂ : IsOuterSemicontinuousOn F₂ D) :
    IsOuterSemicontinuousOn (fun z ↦ F₁ z ×ˢ F₂ z) D := fun x hx ↦ (h₁ x hx).prod (h₂ x hx)

/-- Pre-composition with a continuous map preserves outer semicontinuity. -/
theorem IsOuterSemicontinuousWithinAt.comp_continuousWithinAt {M : Z → Set Y} {E : Set Z}
    {g : X → Z} {D : Set X} {x : X} (hM : IsOuterSemicontinuousWithinAt M E (g x))
    (hg : ContinuousWithinAt g D x) (hmap : Set.MapsTo g D E) :
    IsOuterSemicontinuousWithinAt (fun z ↦ M (g z)) D x :=
  fun _ _ _ hxsD hxs hmem hys ↦
    hM (fun n ↦ hmap (hxsD n))
      (hg.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hxs, Eventually.of_forall hxsD⟩)) hmem hys
lemma IsOuterSemicontinuousOn.comp_continuousOn {M : Z → Set Y} {E : Set Z} {g : X → Z} {D : Set X}
    (hM : IsOuterSemicontinuousOn M E) (hg : ContinuousOn g D) (hmap : Set.MapsTo g D E) :
    IsOuterSemicontinuousOn (fun z ↦ M (g z)) D :=
  fun x hx ↦ (hM (g x) (hmap hx)).comp_continuousWithinAt (hg x hx) hmap

/-- Pushing forward an outer semicontinuous map along a homeomorphism preserves outer
semicontinuity. -/
theorem IsOuterSemicontinuousWithinAt.image_homeomorph {M : X → Set Y} {D : Set X} {x : X}
    (hM : IsOuterSemicontinuousWithinAt M D x) (e : Y ≃ₜ Z) :
    IsOuterSemicontinuousWithinAt (fun z ↦ e '' M z) D x := by
  intro xs ys y hxsD hxs hmem hys
  have hpre : ∀ n, e.symm (ys n) ∈ M (xs n) := fun n ↦ by
    obtain ⟨w, hw, hwe⟩ := hmem n; simpa [← hwe] using hw
  exact ⟨e.symm y, hM hxsD hxs hpre (e.symm.continuous.continuousAt.tendsto.comp hys),
    e.apply_symm_apply y⟩
lemma IsOuterSemicontinuousOn.image_homeomorph {M : X → Set Y} {D : Set X}
    (hM : IsOuterSemicontinuousOn M D) (e : Y ≃ₜ Z) :
    IsOuterSemicontinuousOn (fun z ↦ e '' M z) D := fun x hx ↦ (hM x hx).image_homeomorph e

/-- A set-valued map whose restricted graph `{(x, y) | x ∈ D ∧ y ∈ M x}` is closed is outer
semicontinuous on `D`. -/
theorem isOuterSemicontinuousOn_of_isClosed_graph {M : X → Set Y} {D : Set X}
    (hgr : IsClosed {p : X × Y | p.1 ∈ D ∧ p.2 ∈ M p.1}) : IsOuterSemicontinuousOn M D :=
  fun _ _ _ _ _ hxsD hxs hmem hys ↦
    (hgr.mem_of_tendsto (hxs.prodMk_nhds hys) (Eventually.of_forall fun n ↦ ⟨hxsD n, hmem n⟩)).2

/-- Over first-countable spaces with closed domain `D`, outer semicontinuity on `D` implies
closedness of the restricted graph `{(x, y) | x ∈ D ∧ y ∈ M x}`. -/
theorem IsOuterSemicontinuousOn.isClosed_graph [FirstCountableTopology X] [FirstCountableTopology Y]
    {M : X → Set Y} {D : Set X} (hM : IsOuterSemicontinuousOn M D) (hD : IsClosed D) :
    IsClosed {p : X × Y | p.1 ∈ D ∧ p.2 ∈ M p.1} := by
  refine IsSeqClosed.isClosed fun ps p hmem hlim ↦ ?_
  have hx : Tendsto (fun n ↦ (ps n).1) atTop (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hy : Tendsto (fun n ↦ (ps n).2) atTop (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  have hp1 : p.1 ∈ D := hD.mem_of_tendsto hx (Eventually.of_forall fun n ↦ (hmem n).1)
  exact ⟨hp1, hM p.1 hp1 (fun n ↦ (hmem n).1) hx (fun n ↦ (hmem n).2) hy⟩

/-- Over first-countable spaces with closed domain `D`, outer semicontinuity of `M` on `D` is
equivalent to closedness of `{(x, y) | x ∈ D ∧ y ∈ M x}`. -/
theorem isOuterSemicontinuousOn_iff_isClosed_graph [FirstCountableTopology X]
    [FirstCountableTopology Y] {M : X → Set Y} {D : Set X} (hD : IsClosed D) :
    IsOuterSemicontinuousOn M D ↔ IsClosed {p : X × Y | p.1 ∈ D ∧ p.2 ∈ M p.1} :=
  ⟨fun h ↦ h.isClosed_graph hD, isOuterSemicontinuousOn_of_isClosed_graph⟩

end OuterSemicontinuous

section OuterSemicontinuousODEBridge

variable {E : Type*} [NormedAddCommGroup E]

/-- Bridge to `ODE.HasClosedGraphSetValued`: on a normed group, closed graph is equivalent to
outer semicontinuity on `Set.univ`. -/
theorem hasClosedGraphSetValued_iff_isOuterSemicontinuousOn_univ {H : E → Set E} :
    ODE.HasClosedGraphSetValued H ↔ IsOuterSemicontinuousOn H Set.univ := by
  rw [ODE.hasClosedGraphSetValued_iff, isOuterSemicontinuousOn_iff_isClosed_graph isClosed_univ]
  simp

/-- Bridge to `ODE.HasClosedGraphSetValued`: on a normed group, closed graph is equivalent to
pointwise outer semicontinuity at every state. -/
theorem hasClosedGraphSetValued_iff_forall_isOuterSemicontinuousAt {H : E → Set E} :
    ODE.HasClosedGraphSetValued H ↔ ∀ x : E, IsOuterSemicontinuousAt H x := by
  rw [hasClosedGraphSetValued_iff_isOuterSemicontinuousOn_univ, isOuterSemicontinuousOn_iff]
  simp_rw [Set.mem_univ, true_imp_iff, isOuterSemicontinuousWithinAt_univ_iff]

end OuterSemicontinuousODEBridge

/-! ### Local boundedness relative to a domain -/

section LocallyBounded

variable {X Y Z : Type*} [TopologicalSpace X] [Bornology Y] [TopologicalSpace Z]

/-- A set-valued map `M : X → Set Y` is *locally bounded within `D` at `x`* if there exists
`U ∈ 𝓝 x` such that `⋃ z ∈ U ∩ D, M z` is bounded in `Y`. -/
def IsLocallyBoundedSetValuedWithinAt (M : X → Set Y) (D : Set X) (x : X) : Prop :=
  ∃ U ∈ 𝓝 x, Bornology.IsBounded (⋃ z ∈ U ∩ D, M z)
lemma isLocallyBoundedSetValuedWithinAt_def (M : X → Set Y) (D : Set X) (x : X) :
    IsLocallyBoundedSetValuedWithinAt M D x =
      (∃ U ∈ 𝓝 x, Bornology.IsBounded (⋃ z ∈ U ∩ D, M z)) := rfl
@[simp, grind =] lemma isLocallyBoundedSetValuedWithinAt_iff {M : X → Set Y} {D : Set X} {x : X} :
    IsLocallyBoundedSetValuedWithinAt M D x ↔
      ∃ U ∈ 𝓝 x, Bornology.IsBounded (⋃ z ∈ U ∩ D, M z) := Iff.rfl

/-- A set-valued map `M : X → Set Y` is *locally bounded on `D`* if it is locally bounded within
`D` at every `x ∈ D`. -/
def IsLocallyBoundedSetValuedOn (M : X → Set Y) (D : Set X) : Prop :=
  ∀ x ∈ D, IsLocallyBoundedSetValuedWithinAt M D x
lemma isLocallyBoundedSetValuedOn_def (M : X → Set Y) (D : Set X) :
    IsLocallyBoundedSetValuedOn M D = (∀ x ∈ D, IsLocallyBoundedSetValuedWithinAt M D x) := rfl
@[simp, grind =] lemma isLocallyBoundedSetValuedOn_iff {M : X → Set Y} {D : Set X} :
    IsLocallyBoundedSetValuedOn M D ↔ ∀ x ∈ D, IsLocallyBoundedSetValuedWithinAt M D x := Iff.rfl
lemma IsLocallyBoundedSetValuedWithinAt.mono {M : X → Set Y} {D₁ D₂ : Set X} {x : X}
    (h : IsLocallyBoundedSetValuedWithinAt M D₂ x) (hsub : D₁ ⊆ D₂) :
    IsLocallyBoundedSetValuedWithinAt M D₁ x := by
  obtain ⟨U, hU, hB⟩ := h
  exact ⟨U, hU, hB.subset (biUnion_subset_biUnion_left (inter_subset_inter_right U hsub))⟩
lemma IsLocallyBoundedSetValuedOn.mono {M : X → Set Y} {D₁ D₂ : Set X}
    (h : IsLocallyBoundedSetValuedOn M D₂) (hsub : D₁ ⊆ D₂) : IsLocallyBoundedSetValuedOn M D₁ :=
  fun x hx ↦ (h x (hsub hx)).mono hsub
lemma IsLocallyBoundedSetValuedWithinAt.isBounded_apply {M : X → Set Y} {D : Set X} {x : X}
    (h : IsLocallyBoundedSetValuedWithinAt M D x) (hx : x ∈ D) : Bornology.IsBounded (M x) := by
  obtain ⟨U, hU, hB⟩ := h
  exact hB.subset (subset_biUnion_of_mem ⟨mem_of_mem_nhds hU, hx⟩)

/-- For a closed domain `D`, local boundedness on `D` is equivalent to local boundedness relative
to `D` at every point `x : X`. -/
theorem isLocallyBoundedSetValuedOn_iff_forall_of_isClosed {M : X → Set Y} {D : Set X}
    (hD : IsClosed D) :
    IsLocallyBoundedSetValuedOn M D ↔ ∀ x : X, IsLocallyBoundedSetValuedWithinAt M D x := by
  refine ⟨fun h x ↦ ?_, fun h x _ ↦ h x⟩
  by_cases hx : x ∈ D
  · exact h x hx
  · exact ⟨Dᶜ, hD.isOpen_compl.mem_nhds hx, by simp⟩
lemma isLocallyBoundedSetValuedWithinAt_const {S : Set Y} (hS : Bornology.IsBounded S)
    (D : Set X) (x : X) : IsLocallyBoundedSetValuedWithinAt (fun _ : X ↦ S) D x :=
  ⟨Set.univ, Filter.univ_mem, hS.subset (by simp)⟩

/-- Pre-composition with a continuous map preserves local boundedness. -/
theorem IsLocallyBoundedSetValuedWithinAt.comp_continuousWithinAt {M : Z → Set Y} {E : Set Z}
    {g : X → Z} {D : Set X} {x : X} (hM : IsLocallyBoundedSetValuedWithinAt M E (g x))
    (hg : ContinuousWithinAt g D x) (hmap : Set.MapsTo g D E) :
    IsLocallyBoundedSetValuedWithinAt (fun z ↦ M (g z)) D x := by
  obtain ⟨V, hV, hB⟩ := hM
  obtain ⟨U, hU, hUD⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hg.preimage_mem_nhdsWithin hV)
  exact ⟨U, hU, hB.subset (iUnion₂_subset fun z hz ↦
    subset_biUnion_of_mem (u := M) ⟨hUD hz, hmap hz.2⟩)⟩
lemma IsLocallyBoundedSetValuedOn.comp_continuousOn {M : Z → Set Y} {E : Set Z} {g : X → Z}
    {D : Set X} (hM : IsLocallyBoundedSetValuedOn M E) (hg : ContinuousOn g D)
    (hmap : Set.MapsTo g D E) : IsLocallyBoundedSetValuedOn (fun z ↦ M (g z)) D :=
  fun x hx ↦ (hM (g x) (hmap hx)).comp_continuousWithinAt (hg x hx) hmap

end LocallyBounded

section LocallyBoundedMetric

variable {X Y₁ Y₂ : Type*} [TopologicalSpace X] [PseudoMetricSpace Y₁] [PseudoMetricSpace Y₂]

/-- A single-valued map continuous within `D` at `x` induces a locally bounded singleton map. -/
theorem isLocallyBoundedSetValuedWithinAt_singleton {f : X → Y₁} {D : Set X} {x : X}
    (hf : ContinuousWithinAt f D x) : IsLocallyBoundedSetValuedWithinAt (fun z ↦ {f z}) D x := by
  obtain ⟨U, hU, hUD⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (hf.preimage_mem_nhdsWithin (ball_mem_nhds (f x) zero_lt_one))
  exact ⟨U, hU, (isBounded_ball (x := f x) (r := 1)).subset
    (iUnion₂_subset fun z hz ↦ by simpa using hUD hz)⟩
lemma isLocallyBoundedSetValuedOn_singleton {f : X → Y₁} {D : Set X} (hf : ContinuousOn f D) :
    IsLocallyBoundedSetValuedOn (fun z ↦ {f z}) D :=
  fun x hx ↦ isLocallyBoundedSetValuedWithinAt_singleton (hf x hx)

/-- Local boundedness is preserved under Cartesian products `x ↦ F₁ x ×ˢ F₂ x`. -/
theorem IsLocallyBoundedSetValuedWithinAt.prod {F₁ : X → Set Y₁} {F₂ : X → Set Y₂} {D : Set X}
    {x : X} (h₁ : IsLocallyBoundedSetValuedWithinAt F₁ D x)
    (h₂ : IsLocallyBoundedSetValuedWithinAt F₂ D x) :
    IsLocallyBoundedSetValuedWithinAt (fun z ↦ F₁ z ×ˢ F₂ z) D x := by
  obtain ⟨U₁, hU₁, hB₁⟩ := h₁
  obtain ⟨U₂, hU₂, hB₂⟩ := h₂
  exact ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, (hB₁.prod hB₂).subset
    (iUnion₂_subset fun z hz ↦ Set.prod_mono (subset_biUnion_of_mem ⟨hz.1.1, hz.2⟩)
      (subset_biUnion_of_mem ⟨hz.1.2, hz.2⟩))⟩
lemma IsLocallyBoundedSetValuedOn.prod {F₁ : X → Set Y₁} {F₂ : X → Set Y₂} {D : Set X}
    (h₁ : IsLocallyBoundedSetValuedOn F₁ D) (h₂ : IsLocallyBoundedSetValuedOn F₂ D) :
    IsLocallyBoundedSetValuedOn (fun z ↦ F₁ z ×ˢ F₂ z) D := fun x hx ↦ (h₁ x hx).prod (h₂ x hx)

/-- Pushing forward a locally bounded map along a Lipschitz map preserves local boundedness. -/
theorem IsLocallyBoundedSetValuedWithinAt.image_lipschitzWith {M : X → Set Y₁} {D : Set X} {x : X}
    (hM : IsLocallyBoundedSetValuedWithinAt M D x) {K : NNReal} {e : Y₁ → Y₂}
    (he : LipschitzWith K e) : IsLocallyBoundedSetValuedWithinAt (fun z ↦ e '' M z) D x := by
  obtain ⟨U, hU, hB⟩ := hM
  exact ⟨U, hU, (he.isBounded_image hB).subset (by rw [← Set.image_iUnion₂])⟩
lemma IsLocallyBoundedSetValuedOn.image_lipschitzWith {M : X → Set Y₁} {D : Set X}
    (hM : IsLocallyBoundedSetValuedOn M D) {K : NNReal} {e : Y₁ → Y₂} (he : LipschitzWith K e) :
    IsLocallyBoundedSetValuedOn (fun z ↦ e '' M z) D := fun x hx ↦ (hM x hx).image_lipschitzWith he

end LocallyBoundedMetric

section LocallyBoundedNormAndODE

/-- Norm characterization of `IsLocallyBoundedSetValuedWithinAt` in a seminormed group. -/
theorem isLocallyBoundedSetValuedWithinAt_iff_norm {X Y : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup Y] {M : X → Set Y} {D : Set X} {x : X} :
    IsLocallyBoundedSetValuedWithinAt M D x ↔
      ∃ U ∈ 𝓝 x, ∃ C : ℝ, ∀ z ∈ U ∩ D, ∀ v ∈ M z, ‖v‖ ≤ C := by
  simp only [isLocallyBoundedSetValuedWithinAt_iff, isBounded_iff_forall_norm_le]
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ exists_congr fun C ↦ ?_
  exact ⟨fun h z hz v hv ↦ h v (Set.mem_biUnion hz hv), fun h v hv ↦ by
    obtain ⟨z, hz, hvz⟩ := Set.mem_iUnion₂.mp hv; exact h z hz v hvz⟩

/-- Bridge to `ODE.IsLocallyBoundedSetValued`: on a normed group, `ODE.IsLocallyBoundedSetValued H`
is equivalent to `IsLocallyBoundedSetValuedOn H Set.univ`. -/
theorem isLocallyBoundedSetValued_iff_on_univ {E : Type*} [NormedAddCommGroup E] {H : E → Set E} :
    ODE.IsLocallyBoundedSetValued H ↔ IsLocallyBoundedSetValuedOn H Set.univ := by
  simp only [ODE.isLocallyBoundedSetValued_iff, isLocallyBoundedSetValuedOn_iff, Set.mem_univ,
    true_imp_iff, isLocallyBoundedSetValuedWithinAt_iff_norm, Set.inter_univ]

end LocallyBoundedNormAndODE

/-! ### Upper semicontinuity, lower semicontinuity, and continuity -/

section UpperSemicontinuous

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- A set-valued map `M : X → Set Y` is *upper semicontinuous within `D` at `x`* if for every
`ν > 0` there exists `δ > 0` such that `M ζ ⊆ Metric.thickening ν (M x)` for all `ζ ∈ D` with
`dist ζ x < δ`. -/
def IsUpperSemicontinuousSetValuedWithinAt (M : X → Set Y) (D : Set X) (x : X) : Prop :=
  ∀ ν > 0, ∃ δ > 0, ∀ ζ ∈ D, dist ζ x < δ → M ζ ⊆ Metric.thickening ν (M x)
lemma isUpperSemicontinuousSetValuedWithinAt_def (M : X → Set Y) (D : Set X) (x : X) :
    IsUpperSemicontinuousSetValuedWithinAt M D x =
      (∀ ν > 0, ∃ δ > 0, ∀ ζ ∈ D, dist ζ x < δ → M ζ ⊆ Metric.thickening ν (M x)) := rfl
@[simp, grind =] lemma isUpperSemicontinuousSetValuedWithinAt_iff {M : X → Set Y} {D : Set X}
    {x : X} :
    IsUpperSemicontinuousSetValuedWithinAt M D x ↔
      ∀ ν > 0, ∃ δ > 0, ∀ ζ ∈ D, dist ζ x < δ → M ζ ⊆ Metric.thickening ν (M x) := Iff.rfl

/-- A set-valued map `M : X → Set Y` is *upper semicontinuous at `x`* if for every `ν > 0` there
exists `δ > 0` such that `M ζ ⊆ Metric.thickening ν (M x)` whenever `dist ζ x < δ`. -/
def IsUpperSemicontinuousSetValuedAt (M : X → Set Y) (x : X) : Prop :=
  ∀ ν > 0, ∃ δ > 0, ∀ ζ : X, dist ζ x < δ → M ζ ⊆ Metric.thickening ν (M x)
lemma isUpperSemicontinuousSetValuedAt_def (M : X → Set Y) (x : X) :
    IsUpperSemicontinuousSetValuedAt M x =
      (∀ ν > 0, ∃ δ > 0, ∀ ζ : X, dist ζ x < δ → M ζ ⊆ Metric.thickening ν (M x)) := rfl
@[simp, grind =] lemma isUpperSemicontinuousSetValuedAt_iff {M : X → Set Y} {x : X} :
    IsUpperSemicontinuousSetValuedAt M x ↔
      ∀ ν > 0, ∃ δ > 0, ∀ ζ : X, dist ζ x < δ → M ζ ⊆ Metric.thickening ν (M x) := Iff.rfl

/-- A set-valued map `M : X → Set Y` is *upper semicontinuous on `D`* if it is upper semicontinuous
within `D` at every `x ∈ D`. -/
def IsUpperSemicontinuousSetValuedOn (M : X → Set Y) (D : Set X) : Prop :=
  ∀ x ∈ D, IsUpperSemicontinuousSetValuedWithinAt M D x
lemma isUpperSemicontinuousSetValuedOn_def (M : X → Set Y) (D : Set X) :
    IsUpperSemicontinuousSetValuedOn M D =
      (∀ x ∈ D, IsUpperSemicontinuousSetValuedWithinAt M D x) := rfl
@[simp, grind =] lemma isUpperSemicontinuousSetValuedOn_iff {M : X → Set Y} {D : Set X} :
    IsUpperSemicontinuousSetValuedOn M D ↔
      ∀ x ∈ D, IsUpperSemicontinuousSetValuedWithinAt M D x := Iff.rfl
lemma isUpperSemicontinuousSetValuedWithinAt_univ_iff {M : X → Set Y} {x : X} :
    IsUpperSemicontinuousSetValuedWithinAt M Set.univ x ↔ IsUpperSemicontinuousSetValuedAt M x := by
  simp [isUpperSemicontinuousSetValuedWithinAt_iff, isUpperSemicontinuousSetValuedAt_iff]
lemma IsUpperSemicontinuousSetValuedWithinAt.mono {M : X → Set Y} {D₁ D₂ : Set X} {x : X}
    (h : IsUpperSemicontinuousSetValuedWithinAt M D₂ x) (hsub : D₁ ⊆ D₂) :
    IsUpperSemicontinuousSetValuedWithinAt M D₁ x := fun ν hν ↦ by
  obtain ⟨δ, hδ, hM⟩ := h ν hν; exact ⟨δ, hδ, fun ζ hζ hdist ↦ hM ζ (hsub hζ) hdist⟩

/-- Closed-thickening characterization of `IsUpperSemicontinuousSetValuedWithinAt`. -/
theorem isUpperSemicontinuousSetValuedWithinAt_iff_cthickening {M : X → Set Y} {D : Set X} {x : X} :
    IsUpperSemicontinuousSetValuedWithinAt M D x ↔
      ∀ ν > 0, ∃ δ > 0, ∀ ζ ∈ D, dist ζ x ≤ δ → M ζ ⊆ Metric.cthickening ν (M x) := by
  constructor
  · intro h ν hν
    obtain ⟨δ, hδ, hM⟩ := h ν hν
    exact ⟨δ / 2, half_pos hδ, fun ζ hζ hdist ↦
      (hM ζ hζ (hdist.trans_lt (half_lt_self hδ))).trans (thickening_subset_cthickening ν (M x))⟩
  · intro h ν hν
    obtain ⟨δ, hδ, hM⟩ := h (ν / 2) (half_pos hν)
    exact ⟨δ, hδ, fun ζ hζ hdist ↦
      (hM ζ hζ hdist.le).trans (cthickening_subset_thickening' hν (half_lt_self hν) (M x))⟩
lemma isUpperSemicontinuousSetValuedWithinAt_const (S : Set Y) (D : Set X) (x : X) :
    IsUpperSemicontinuousSetValuedWithinAt (fun _ : X ↦ S) D x :=
  fun _ hν ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ self_subset_thickening hν S⟩

/-- A continuous single-valued map induces an upper semicontinuous singleton map. -/
theorem isUpperSemicontinuousSetValuedWithinAt_singleton {f : X → Y} {D : Set X} {x : X}
    (hf : ContinuousWithinAt f D x) :
    IsUpperSemicontinuousSetValuedWithinAt (fun z ↦ {f z}) D x := by
  intro ν hν
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hf ν hν
  refine ⟨δ, hδ, fun ζ hζ hdist ↦ ?_⟩
  rw [thickening_singleton, Set.singleton_subset_iff, Metric.mem_ball]; exact hball hζ hdist
lemma isUpperSemicontinuousSetValuedOn_singleton {f : X → Y} {D : Set X} (hf : ContinuousOn f D) :
    IsUpperSemicontinuousSetValuedOn (fun z ↦ {f z}) D :=
  fun x hx ↦ isUpperSemicontinuousSetValuedWithinAt_singleton (hf x hx)

/-- Upper semicontinuity is preserved under Cartesian products `x ↦ F₁ x ×ˢ F₂ x`. -/
theorem IsUpperSemicontinuousSetValuedWithinAt.prod {F₁ : X → Set Y} {F₂ : X → Set Z}
    {D : Set X} {x : X} (h₁ : IsUpperSemicontinuousSetValuedWithinAt F₁ D x)
    (h₂ : IsUpperSemicontinuousSetValuedWithinAt F₂ D x) :
    IsUpperSemicontinuousSetValuedWithinAt (fun z ↦ F₁ z ×ˢ F₂ z) D x := by
  intro ν hν
  obtain ⟨δ₁, hδ₁, hM₁⟩ := h₁ ν hν
  obtain ⟨δ₂, hδ₂, hM₂⟩ := h₂ ν hν
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ζ hζ hdist p hp ↦ ?_⟩
  obtain ⟨w₁, hw₁, hd₁⟩ := Metric.mem_thickening_iff.mp
    (hM₁ ζ hζ (hdist.trans_le (min_le_left _ _)) hp.1)
  obtain ⟨w₂, hw₂, hd₂⟩ := Metric.mem_thickening_iff.mp
    (hM₂ ζ hζ (hdist.trans_le (min_le_right _ _)) hp.2)
  exact Metric.mem_thickening_iff.mpr ⟨(w₁, w₂), ⟨hw₁, hw₂⟩, max_lt hd₁ hd₂⟩

/-- Pre-composition with a continuous map preserves upper semicontinuity. -/
theorem IsUpperSemicontinuousSetValuedWithinAt.comp_continuousWithinAt {M : Z → Set Y}
    {E : Set Z} {g : X → Z} {D : Set X} {x : X}
    (hM : IsUpperSemicontinuousSetValuedWithinAt M E (g x)) (hg : ContinuousWithinAt g D x)
    (hmap : Set.MapsTo g D E) :
    IsUpperSemicontinuousSetValuedWithinAt (fun z ↦ M (g z)) D x := by
  intro ν hν
  obtain ⟨η, hη, hMη⟩ := hM ν hν
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hg η hη
  exact ⟨δ, hδ, fun ζ hζ hdist ↦ hMη (g ζ) (hmap hζ) (hball hζ hdist)⟩

end UpperSemicontinuous

section UpperSemicontinuousNormed

private lemma mem_singleton_add_closedBall_zero_iff {E : Type*} [SeminormedAddCommGroup E]
    {x ζ : E} {δ : ℝ} :
    ζ ∈ ({x} : Set E) + Metric.closedBall (0 : E) δ ↔ dist ζ x ≤ δ := by
  simp only [Set.mem_add, Set.mem_singleton_iff, Metric.mem_closedBall, dist_zero_right]
  refine ⟨fun ⟨_, h1, w, hw, h2⟩ ↦ by subst h1 h2; simpa [dist_eq_norm] using hw,
    fun h ↦ ⟨x, rfl, ζ - x, by rwa [← dist_eq_norm], add_sub_cancel x ζ⟩⟩

private lemma smul_closedBall_zero_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) :
    r • Metric.closedBall (0 : E) 1 = Metric.closedBall (0 : E) r := by
  ext y
  simp only [Set.mem_smul_set, Metric.mem_closedBall, dist_zero_right]
  refine ⟨fun ⟨z, hz, hy⟩ ↦ by
      rw [← hy, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      linarith [mul_le_mul_of_nonneg_left hz hr.le],
    fun hy ↦ ⟨r⁻¹ • y, ?_, smul_inv_smul₀ hr.ne' y⟩⟩
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
  exact (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hr.le)).trans_eq (inv_mul_cancel₀ hr.ne')

/-- Minkowski closed-ball characterization of `IsUpperSemicontinuousSetValuedWithinAt` into a
seminormed additive group. -/
theorem isUpperSemicontinuousSetValuedWithinAt_iff_add_closedBall {X Y : Type*}
    [PseudoMetricSpace X] [SeminormedAddCommGroup Y] {M : X → Set Y} {D : Set X} {x : X} :
    IsUpperSemicontinuousSetValuedWithinAt M D x ↔
      ∀ ν > 0, ∃ δ > 0, ∀ ζ ∈ D, dist ζ x ≤ δ → M ζ ⊆ M x + Metric.closedBall (0 : Y) ν := by
  constructor
  · intro h ν hν
    obtain ⟨δ, hδ, hM⟩ := h ν hν
    refine ⟨δ / 2, half_pos hδ, fun ζ hζ hdist y hy ↦ ?_⟩
    obtain ⟨z, hz, hdyz⟩ := Metric.mem_thickening_iff.mp
      (hM ζ hζ (hdist.trans_lt (half_lt_self hδ)) hy)
    exact ⟨z, hz, y - z,
      by rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]; exact hdyz.le,
      add_sub_cancel z y⟩
  · intro h
    rw [isUpperSemicontinuousSetValuedWithinAt_iff_cthickening]
    intro ν hν
    obtain ⟨δ, hδ, hM⟩ := h ν hν
    refine ⟨δ, hδ, fun ζ hζ hdist y hy ↦ ?_⟩
    obtain ⟨z, hz, w, hw, rfl⟩ := hM ζ hζ hdist hy
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    exact Metric.mem_cthickening_of_dist_le (z + w) z ν (M x) hz (by simpa [dist_eq_norm] using hw)

/-- Pointwise Minkowski closed-ball characterization of `IsUpperSemicontinuousSetValuedAt`. -/
theorem isUpperSemicontinuousSetValuedAt_iff_add_closedBall {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] {M : X → Set Y} {x : X} :
    IsUpperSemicontinuousSetValuedAt M x ↔
      ∀ ν > 0, ∃ δ > 0, ∀ ζ ∈ ({x} : Set X) + Metric.closedBall (0 : X) δ,
        M ζ ⊆ M x + Metric.closedBall (0 : Y) ν := by
  rw [← isUpperSemicontinuousSetValuedWithinAt_univ_iff,
    isUpperSemicontinuousSetValuedWithinAt_iff_add_closedBall]
  simp only [mem_singleton_add_closedBall_zero_iff, Set.mem_univ, true_imp_iff]

/-- Scaled unit-ball Minkowski characterization of `IsUpperSemicontinuousSetValuedAt`:
$\zeta \in x + \delta \mathbb{B} \implies M(\zeta) \subseteq M(x) + \nu \mathbb{B}$. -/
theorem isUpperSemicontinuousSetValuedAt_iff_smul_closedBall {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {M : X → Set Y} {x : X} :
    IsUpperSemicontinuousSetValuedAt M x ↔
      ∀ ν : ℝ, 0 < ν → ∃ δ : ℝ, 0 < δ ∧
        ∀ ζ ∈ ({x} : Set X) + δ • Metric.closedBall (0 : X) 1,
          M ζ ⊆ M x + ν • Metric.closedBall (0 : Y) 1 := by
  rw [isUpperSemicontinuousSetValuedAt_iff_add_closedBall]
  refine ⟨fun h ν hν ↦ ?_, fun h ν hν ↦ ?_⟩
  · obtain ⟨δ, hδ, hM⟩ := h ν hν
    exact ⟨δ, hδ, fun ζ hζ ↦ by
      rw [smul_closedBall_zero_one hδ] at hζ
      rw [smul_closedBall_zero_one hν]
      exact hM ζ hζ⟩
  · obtain ⟨δ, hδ, hM⟩ := h ν hν
    exact ⟨δ, hδ, fun ζ hζ ↦ by
      rw [← smul_closedBall_zero_one hν]
      exact hM ζ (by rwa [smul_closedBall_zero_one hδ])⟩

end UpperSemicontinuousNormed

section LowerSemicontinuous

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A set-valued map `M : X → Set Y` is *lower semicontinuous* within `D` at `x` if for every open
set `V ⊆ Y` meeting `M x`, `M ζ` meets `V` eventually along `𝓝[D] x`. -/
def IsLowerSemicontinuousSetValuedWithinAt (M : X → Set Y) (D : Set X) (x : X) : Prop :=
  ∀ ⦃V : Set Y⦄, IsOpen V → (M x ∩ V).Nonempty → ∀ᶠ ζ in 𝓝[D] x, (M ζ ∩ V).Nonempty
lemma isLowerSemicontinuousSetValuedWithinAt_def (M : X → Set Y) (D : Set X) (x : X) :
    IsLowerSemicontinuousSetValuedWithinAt M D x =
      (∀ ⦃V : Set Y⦄, IsOpen V → (M x ∩ V).Nonempty → ∀ᶠ ζ in 𝓝[D] x, (M ζ ∩ V).Nonempty) := rfl
@[simp, grind =] lemma isLowerSemicontinuousSetValuedWithinAt_iff {M : X → Set Y} {D : Set X}
    {x : X} :
    IsLowerSemicontinuousSetValuedWithinAt M D x ↔
      ∀ ⦃V : Set Y⦄, IsOpen V → (M x ∩ V).Nonempty → ∀ᶠ ζ in 𝓝[D] x, (M ζ ∩ V).Nonempty := Iff.rfl

/-- A set-valued map `M : X → Set Y` is *lower semicontinuous at `x`* if for every open set `V`
meeting `M x`, `M ζ` meets `V` eventually along `𝓝 x`. -/
def IsLowerSemicontinuousSetValuedAt (M : X → Set Y) (x : X) : Prop :=
  ∀ ⦃V : Set Y⦄, IsOpen V → (M x ∩ V).Nonempty → ∀ᶠ ζ in 𝓝 x, (M ζ ∩ V).Nonempty
lemma isLowerSemicontinuousSetValuedAt_def (M : X → Set Y) (x : X) :
    IsLowerSemicontinuousSetValuedAt M x =
      (∀ ⦃V : Set Y⦄, IsOpen V → (M x ∩ V).Nonempty → ∀ᶠ ζ in 𝓝 x, (M ζ ∩ V).Nonempty) := rfl
@[simp, grind =] lemma isLowerSemicontinuousSetValuedAt_iff {M : X → Set Y} {x : X} :
    IsLowerSemicontinuousSetValuedAt M x ↔
      ∀ ⦃V : Set Y⦄, IsOpen V → (M x ∩ V).Nonempty → ∀ᶠ ζ in 𝓝 x, (M ζ ∩ V).Nonempty := Iff.rfl

/-- A set-valued map `M : X → Set Y` is *lower semicontinuous on `D`* if it is lower semicontinuous
within `D` at every `x ∈ D`. -/
def IsLowerSemicontinuousSetValuedOn (M : X → Set Y) (D : Set X) : Prop :=
  ∀ x ∈ D, IsLowerSemicontinuousSetValuedWithinAt M D x
lemma isLowerSemicontinuousSetValuedOn_def (M : X → Set Y) (D : Set X) :
    IsLowerSemicontinuousSetValuedOn M D =
      (∀ x ∈ D, IsLowerSemicontinuousSetValuedWithinAt M D x) := rfl
@[simp, grind =] lemma isLowerSemicontinuousSetValuedOn_iff {M : X → Set Y} {D : Set X} :
    IsLowerSemicontinuousSetValuedOn M D ↔
      ∀ x ∈ D, IsLowerSemicontinuousSetValuedWithinAt M D x := Iff.rfl
lemma isLowerSemicontinuousSetValuedWithinAt_univ_iff {M : X → Set Y} {x : X} :
    IsLowerSemicontinuousSetValuedWithinAt M Set.univ x ↔ IsLowerSemicontinuousSetValuedAt M x := by
  simp [isLowerSemicontinuousSetValuedWithinAt_iff, isLowerSemicontinuousSetValuedAt_iff,
    nhdsWithin_univ]
lemma IsLowerSemicontinuousSetValuedWithinAt.mono {M : X → Set Y} {D₁ D₂ : Set X} {x : X}
    (h : IsLowerSemicontinuousSetValuedWithinAt M D₂ x) (hsub : D₁ ⊆ D₂) :
    IsLowerSemicontinuousSetValuedWithinAt M D₁ x :=
  fun _ hV hne ↦ (h hV hne).filter_mono (nhdsWithin_mono x hsub)
lemma isLowerSemicontinuousSetValuedWithinAt_const (S : Set Y) (D : Set X) (x : X) :
    IsLowerSemicontinuousSetValuedWithinAt (fun _ : X ↦ S) D x :=
  fun _ _ hne ↦ Eventually.of_forall fun _ ↦ hne

/-- A continuous single-valued map induces a lower semicontinuous singleton map. -/
theorem isLowerSemicontinuousSetValuedWithinAt_singleton {f : X → Y} {D : Set X} {x : X}
    (hf : ContinuousWithinAt f D x) :
    IsLowerSemicontinuousSetValuedWithinAt (fun z ↦ {f z}) D x := by
  intro V hV ⟨y, hy, hyV⟩
  rw [Set.mem_singleton_iff] at hy; subst hy
  filter_upwards [hf.preimage_mem_nhdsWithin (hV.mem_nhds hyV)] with ζ hζ
  exact ⟨f ζ, rfl, hζ⟩
lemma isLowerSemicontinuousSetValuedOn_singleton {f : X → Y} {D : Set X} (hf : ContinuousOn f D) :
    IsLowerSemicontinuousSetValuedOn (fun z ↦ {f z}) D :=
  fun x hx ↦ isLowerSemicontinuousSetValuedWithinAt_singleton (hf x hx)

/-- Lower semicontinuity is preserved under Cartesian products `x ↦ F₁ x ×ˢ F₂ x`. -/
theorem IsLowerSemicontinuousSetValuedWithinAt.prod {F₁ : X → Set Y} {F₂ : X → Set Z}
    {D : Set X} {x : X} (h₁ : IsLowerSemicontinuousSetValuedWithinAt F₁ D x)
    (h₂ : IsLowerSemicontinuousSetValuedWithinAt F₂ D x) :
    IsLowerSemicontinuousSetValuedWithinAt (fun z ↦ F₁ z ×ˢ F₂ z) D x := by
  intro V hV ⟨⟨y₁, y₂⟩, ⟨hy₁, hy₂⟩, hVmem⟩
  obtain ⟨U₁, U₂, hU₁, hU₂, hy₁U, hy₂U, hsub⟩ := isOpen_prod_iff.mp hV y₁ y₂ hVmem
  filter_upwards [h₁ hU₁ ⟨y₁, hy₁, hy₁U⟩, h₂ hU₂ ⟨y₂, hy₂, hy₂U⟩] with ζ ⟨w₁, hw₁, hw₁U⟩
    ⟨w₂, hw₂, hw₂U⟩
  exact ⟨(w₁, w₂), ⟨hw₁, hw₂⟩, hsub ⟨hw₁U, hw₂U⟩⟩

/-- Pre-composition with a continuous map preserves lower semicontinuity. -/
theorem IsLowerSemicontinuousSetValuedWithinAt.comp_continuousWithinAt {M : Z → Set Y}
    {E : Set Z} {g : X → Z} {D : Set X} {x : X}
    (hM : IsLowerSemicontinuousSetValuedWithinAt M E (g x)) (hg : ContinuousWithinAt g D x)
    (hmap : Set.MapsTo g D E) :
    IsLowerSemicontinuousSetValuedWithinAt (fun z ↦ M (g z)) D x :=
  fun _ hV hne ↦ (hg.tendsto_nhdsWithin hmap).eventually (hM hV hne)

end LowerSemicontinuous

section LowerSemicontinuousMetric

/-- Metric `ε`-`δ` characterization of `IsLowerSemicontinuousSetValuedWithinAt`. -/
theorem isLowerSemicontinuousSetValuedWithinAt_iff_metric {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {M : X → Set Y} {D : Set X} {x : X} :
    IsLowerSemicontinuousSetValuedWithinAt M D x ↔
      ∀ y ∈ M x, ∀ ε > 0, ∃ δ > 0, ∀ ζ ∈ D, dist ζ x < δ → ∃ w ∈ M ζ, dist w y < ε := by
  constructor
  · intro h y hy ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (h isOpen_ball ⟨y, hy, mem_ball_self hε⟩))
    exact ⟨δ, hδ, fun ζ hζ hdist ↦ hball hdist hζ⟩
  · intro h V hV ⟨y, hy, hyV⟩
    obtain ⟨ε, hε, hballV⟩ := Metric.isOpen_iff.mp hV y hyV
    obtain ⟨δ, hδ, hM⟩ := h y hy ε hε
    refine eventually_nhdsWithin_iff.mpr
      (Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun ζ hdist hζ ↦ ?_⟩)
    obtain ⟨w, hw, hdw⟩ := hM ζ hζ hdist
    exact ⟨w, hw, hballV hdw⟩

end LowerSemicontinuousMetric

section ContinuousSetValued

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- A set-valued map `M : X → Set Y` is *continuous within `D` at `x`* if it is both upper and
lower semicontinuous within `D` at `x`. -/
def IsContinuousSetValuedWithinAt (M : X → Set Y) (D : Set X) (x : X) : Prop :=
  IsUpperSemicontinuousSetValuedWithinAt M D x ∧ IsLowerSemicontinuousSetValuedWithinAt M D x
lemma isContinuousSetValuedWithinAt_def (M : X → Set Y) (D : Set X) (x : X) :
    IsContinuousSetValuedWithinAt M D x =
      (IsUpperSemicontinuousSetValuedWithinAt M D x ∧
        IsLowerSemicontinuousSetValuedWithinAt M D x) := rfl
@[simp, grind =] lemma isContinuousSetValuedWithinAt_iff {M : X → Set Y} {D : Set X} {x : X} :
    IsContinuousSetValuedWithinAt M D x ↔
      IsUpperSemicontinuousSetValuedWithinAt M D x ∧ IsLowerSemicontinuousSetValuedWithinAt M D x :=
  Iff.rfl

/-- A set-valued map `M : X → Set Y` is *continuous at `x`* if it is both upper and lower
semicontinuous at `x`. -/
def IsContinuousSetValuedAt (M : X → Set Y) (x : X) : Prop :=
  IsUpperSemicontinuousSetValuedAt M x ∧ IsLowerSemicontinuousSetValuedAt M x
lemma isContinuousSetValuedAt_def (M : X → Set Y) (x : X) :
    IsContinuousSetValuedAt M x =
      (IsUpperSemicontinuousSetValuedAt M x ∧ IsLowerSemicontinuousSetValuedAt M x) := rfl
@[simp, grind =] lemma isContinuousSetValuedAt_iff {M : X → Set Y} {x : X} :
    IsContinuousSetValuedAt M x ↔
      IsUpperSemicontinuousSetValuedAt M x ∧ IsLowerSemicontinuousSetValuedAt M x := Iff.rfl

/-- A set-valued map `M : X → Set Y` is *continuous on `D`* if it is continuous within `D` at
every `x ∈ D`. -/
def IsContinuousSetValuedOn (M : X → Set Y) (D : Set X) : Prop :=
  ∀ x ∈ D, IsContinuousSetValuedWithinAt M D x
lemma isContinuousSetValuedOn_def (M : X → Set Y) (D : Set X) :
    IsContinuousSetValuedOn M D = (∀ x ∈ D, IsContinuousSetValuedWithinAt M D x) := rfl
@[simp, grind =] lemma isContinuousSetValuedOn_iff {M : X → Set Y} {D : Set X} :
    IsContinuousSetValuedOn M D ↔ ∀ x ∈ D, IsContinuousSetValuedWithinAt M D x := Iff.rfl
lemma isContinuousSetValuedWithinAt_univ_iff {M : X → Set Y} {x : X} :
    IsContinuousSetValuedWithinAt M Set.univ x ↔ IsContinuousSetValuedAt M x := by
  rw [isContinuousSetValuedWithinAt_iff, isContinuousSetValuedAt_iff,
    isUpperSemicontinuousSetValuedWithinAt_univ_iff,
    isLowerSemicontinuousSetValuedWithinAt_univ_iff]
lemma isContinuousSetValuedOn_iff_and {M : X → Set Y} {D : Set X} :
    IsContinuousSetValuedOn M D ↔
      IsUpperSemicontinuousSetValuedOn M D ∧ IsLowerSemicontinuousSetValuedOn M D :=
  ⟨fun h ↦ ⟨fun x hx ↦ (h x hx).1, fun x hx ↦ (h x hx).2⟩, fun ⟨h₁, h₂⟩ x hx ↦ ⟨h₁ x hx, h₂ x hx⟩⟩
lemma isContinuousSetValuedWithinAt_singleton {f : X → Y} {D : Set X} {x : X}
    (hf : ContinuousWithinAt f D x) : IsContinuousSetValuedWithinAt (fun z ↦ {f z}) D x :=
  ⟨isUpperSemicontinuousSetValuedWithinAt_singleton hf,
    isLowerSemicontinuousSetValuedWithinAt_singleton hf⟩
lemma isContinuousSetValuedOn_singleton {f : X → Y} {D : Set X} (hf : ContinuousOn f D) :
    IsContinuousSetValuedOn (fun z ↦ {f z}) D :=
  fun x hx ↦ isContinuousSetValuedWithinAt_singleton (hf x hx)
lemma IsContinuousSetValuedWithinAt.prod {F₁ : X → Set Y} {F₂ : X → Set Z} {D : Set X} {x : X}
    (h₁ : IsContinuousSetValuedWithinAt F₁ D x) (h₂ : IsContinuousSetValuedWithinAt F₂ D x) :
    IsContinuousSetValuedWithinAt (fun z ↦ F₁ z ×ˢ F₂ z) D x := ⟨h₁.1.prod h₂.1, h₁.2.prod h₂.2⟩
lemma IsContinuousSetValuedWithinAt.comp_continuousWithinAt {M : Z → Set Y} {E : Set Z}
    {g : X → Z} {D : Set X} {x : X} (hM : IsContinuousSetValuedWithinAt M E (g x))
    (hg : ContinuousWithinAt g D x) (hmap : Set.MapsTo g D E) :
    IsContinuousSetValuedWithinAt (fun z ↦ M (g z)) D x :=
  ⟨hM.1.comp_continuousWithinAt hg hmap, hM.2.comp_continuousWithinAt hg hmap⟩

end ContinuousSetValued

/-! ### Outer and upper semicontinuity equivalence and boundedness bridge -/

section OscUscBridge

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- If `M` is upper semicontinuous within `D` at `x` and `M x` is closed, then `M` is outer
semicontinuous within `D` at `x`. -/
theorem IsUpperSemicontinuousSetValuedWithinAt.isOuterSemicontinuousWithinAt
    {M : X → Set Y} {D : Set X} {x : X}
    (husc : IsUpperSemicontinuousSetValuedWithinAt M D x) (hcl : IsClosed (M x)) :
    IsOuterSemicontinuousWithinAt M D x := by
  intro xs ys y hxsD hxs hmem hys
  rw [← hcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hM⟩ := husc (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hxs δ hδ
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hys (ε / 2) (half_pos hε)
  set N : ℕ := max N₁ N₂
  obtain ⟨z, hz, hdz⟩ := Metric.mem_thickening_iff.mp
    (hM (xs N) (hxsD N) (hN₁ N (le_max_left N₁ N₂)) (hmem N))
  have hdy : dist y (ys N) < ε / 2 := by rw [dist_comm]; exact hN₂ N (le_max_right N₁ N₂)
  exact ⟨z, hz, by linarith [dist_triangle y (ys N) z]⟩

/-- If `M` is upper semicontinuous at `x` and `M x` is closed, then `M` is outer semicontinuous at
`x`. -/
theorem IsUpperSemicontinuousSetValuedAt.isOuterSemicontinuousAt {M : X → Set Y} {x : X}
    (husc : IsUpperSemicontinuousSetValuedAt M x) (hcl : IsClosed (M x)) :
    IsOuterSemicontinuousAt M x :=
  isOuterSemicontinuousWithinAt_univ_iff.mp
    ((isUpperSemicontinuousSetValuedWithinAt_univ_iff.mpr husc).isOuterSemicontinuousWithinAt hcl)

/-- Into a proper metric space `Y`, if `M` is outer semicontinuous within `D` at `x` and locally
bounded within `D` at `x`, then `M` is upper semicontinuous within `D` at `x`. -/
theorem IsOuterSemicontinuousWithinAt.isUpperSemicontinuousSetValuedWithinAt [ProperSpace Y]
    {M : X → Set Y} {D : Set X} {x : X} (hosc : IsOuterSemicontinuousWithinAt M D x)
    (hbdd : IsLocallyBoundedSetValuedWithinAt M D x) :
    IsUpperSemicontinuousSetValuedWithinAt M D x := by
  intro ν hν
  by_contra h
  push Not at h
  obtain ⟨U, hU, hB⟩ := hbdd
  obtain ⟨r, hr, hballU⟩ := Metric.mem_nhds_iff.mp hU
  have hseq : ∀ n : ℕ, ∃ ζ ∈ D, dist ζ x < min r (1 / ((n : ℝ) + 1)) ∧
      ∃ y ∈ M ζ, y ∉ Metric.thickening ν (M x) := fun n ↦ by
    obtain ⟨ζ, hζD, hdist, hnot⟩ := h (min r (1 / ((n : ℝ) + 1))) (lt_min hr (by positivity))
    obtain ⟨y, hyM, hynot⟩ := Set.not_subset.mp hnot
    exact ⟨ζ, hζD, hdist, y, hyM, hynot⟩
  choose xs hxsD hxs_dist ys hysM hys_not using hseq
  have hxs_lim : Tendsto xs atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    refine ⟨N, fun n hn ↦ (hxs_dist n).trans_le ((min_le_right _ _).trans ?_)⟩
    have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    exact (one_div_le_one_div_of_le (by positivity) hle).trans hN.le
  obtain ⟨R, hR⟩ := hB.subset_closedBall (ys 0)
  have hys_ball : ∀ n, ys n ∈ Metric.closedBall (ys 0) R := fun n ↦
    hR (Set.mem_biUnion ⟨hballU ((hxs_dist n).trans_le (min_le_left _ _)), hxsD n⟩ (hysM n))
  obtain ⟨y, _, φ, hφ_mono, hy_lim⟩ := (isCompact_closedBall (ys 0) R).tendsto_subseq hys_ball
  have hy_mem : y ∈ M x :=
    hosc (fun n ↦ hxsD (φ n)) (hxs_lim.comp hφ_mono.tendsto_atTop) (fun n ↦ hysM (φ n)) hy_lim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy_lim ν hν
  exact hys_not (φ N) (Metric.mem_thickening_iff.mpr ⟨y, hy_mem, hN N le_rfl⟩)

/-- Into a proper metric space `Y`, if `M` is outer semicontinuous at `x` and locally bounded at
`x`, then `M` is upper semicontinuous at `x`. -/
theorem IsOuterSemicontinuousAt.isUpperSemicontinuousSetValuedAt [ProperSpace Y]
    {M : X → Set Y} {x : X} (hosc : IsOuterSemicontinuousAt M x)
    (hbdd : IsLocallyBoundedSetValuedWithinAt M Set.univ x) :
    IsUpperSemicontinuousSetValuedAt M x :=
  isUpperSemicontinuousSetValuedWithinAt_univ_iff.mp
    ((isOuterSemicontinuousWithinAt_univ_iff.mpr hosc).isUpperSemicontinuousSetValuedWithinAt hbdd)

/-- Into a proper metric space `Y`, for a locally bounded set-valued map `M` with closed value
`M x`, outer semicontinuity within `D` at `x` is equivalent to upper semicontinuity within `D` at
`x`. -/
theorem isOuterSemicontinuousWithinAt_iff_isUpperSemicontinuous [ProperSpace Y]
    {M : X → Set Y} {D : Set X} {x : X} (hcl : IsClosed (M x))
    (hbdd : IsLocallyBoundedSetValuedWithinAt M D x) :
    IsOuterSemicontinuousWithinAt M D x ↔ IsUpperSemicontinuousSetValuedWithinAt M D x :=
  ⟨fun h ↦ h.isUpperSemicontinuousSetValuedWithinAt hbdd,
    fun h ↦ h.isOuterSemicontinuousWithinAt hcl⟩

/-- Into a proper metric space `Y`, for a locally bounded set-valued map `M` with closed value
`M x`, outer semicontinuity at `x` is equivalent to upper semicontinuity at `x`. -/
theorem isOuterSemicontinuousAt_iff_isUpperSemicontinuousAt [ProperSpace Y]
    {M : X → Set Y} {x : X} (hcl : IsClosed (M x))
    (hbdd : IsLocallyBoundedSetValuedWithinAt M Set.univ x) :
    IsOuterSemicontinuousAt M x ↔ IsUpperSemicontinuousSetValuedAt M x :=
  ⟨fun h ↦ h.isUpperSemicontinuousSetValuedAt hbdd, fun h ↦ h.isOuterSemicontinuousAt hcl⟩

/-- An upper semicontinuous set-valued map `M` within `D` at `x ∈ D` is locally bounded within `D`
at `x` if and only if its value `M x` is bounded. -/
theorem IsUpperSemicontinuousSetValuedWithinAt.isLocallyBounded_iff_isBounded
    {M : X → Set Y} {D : Set X} {x : X} (hx : x ∈ D)
    (husc : IsUpperSemicontinuousSetValuedWithinAt M D x) :
    IsLocallyBoundedSetValuedWithinAt M D x ↔ Bornology.IsBounded (M x) := by
  refine ⟨fun h ↦ h.isBounded_apply hx, fun hB ↦ ?_⟩
  obtain ⟨δ, hδ, hM⟩ := husc 1 zero_lt_one
  exact ⟨Metric.ball x δ, ball_mem_nhds x hδ, (hB.thickening (δ := 1)).subset
    (iUnion₂_subset fun ζ ⟨hball, hζD⟩ ↦ hM ζ hζD (Metric.mem_ball.mp hball))⟩

/-- Pointwise form: an upper semicontinuous set-valued map `M` at `x` is locally bounded at `x` if
and only if `M x` is bounded. -/
theorem IsUpperSemicontinuousSetValuedAt.isLocallyBounded_univ_iff_isBounded
    {M : X → Set Y} {x : X} (husc : IsUpperSemicontinuousSetValuedAt M x) :
    IsLocallyBoundedSetValuedWithinAt M Set.univ x ↔ Bornology.IsBounded (M x) :=
  (isUpperSemicontinuousSetValuedWithinAt_univ_iff.mpr husc).isLocallyBounded_iff_isBounded
    (Set.mem_univ x)

/-- Sharpness counterexample: the constant universal map `x ↦ Set.univ` on `ℝ` is upper and outer
semicontinuous with closed values at every point, yet fails to be locally bounded. -/
theorem isUpperSemicontinuousSetValuedAt_const_univ_and_not_isLocallyBounded :
    (∀ x : ℝ, IsUpperSemicontinuousSetValuedAt (fun _ : ℝ ↦ (Set.univ : Set ℝ)) x) ∧
      (∀ x : ℝ, IsOuterSemicontinuousAt (fun _ : ℝ ↦ (Set.univ : Set ℝ)) x) ∧
      ¬ IsLocallyBoundedSetValuedWithinAt (fun _ : ℝ ↦ (Set.univ : Set ℝ)) Set.univ 0 := by
  refine ⟨fun x ↦ isUpperSemicontinuousSetValuedWithinAt_univ_iff.mp
      (isUpperSemicontinuousSetValuedWithinAt_const Set.univ Set.univ x),
    fun x ↦ isOuterSemicontinuousWithinAt_univ_iff.mp
      (isOuterSemicontinuousWithinAt_const isClosed_univ Set.univ x), fun hbdd ↦ ?_⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hbdd.isBounded_apply (Set.mem_univ 0))
  have hlt := hC (max C 0 + 1) (Set.mem_univ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hlt
  linarith [le_max_left C 0]

/-- Sharpness counterexample without local boundedness: the map `M(0) = {0}`, `M(x) = {x⁻¹}`
(`x ≠ 0`) is outer semicontinuous at `0` with compact value `{0}`, yet fails to be upper
semicontinuous at `0` because it is not locally bounded at `0`. -/
theorem isOuterSemicontinuousAt_inv_and_not_isUpperSemicontinuous :
    let M : ℝ → Set ℝ := fun x ↦ if x = 0 then {0} else {x⁻¹}
    IsOuterSemicontinuousAt M 0 ∧ ¬ IsUpperSemicontinuousSetValuedAt M 0 := by
  intro M
  constructor
  · intro xs ys y hxs hmem hys
    have hev : ∀ᶠ n in atTop, xs n = 0 := by
      by_contra hnot
      rw [Filter.not_eventually] at hnot
      have hys_bdd : ∃ C : ℝ, ∀ n, |ys n| ≤ C := by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hys 1 zero_lt_one
        refine ⟨max (|y| + 1) (Finset.sup' (Finset.range (N + 1)) ⟨0, by simp⟩ fun k ↦ |ys k|),
          fun n ↦ ?_⟩
        by_cases hn : N ≤ n
        · have h1 := hN n hn
          rw [Real.dist_eq] at h1
          exact le_trans (by linarith [abs_sub_abs_le_abs_sub (ys n) y]) (le_max_left _ _)
        · push Not at hn
          exact le_trans (Finset.le_sup' (fun k ↦ |ys k|) (Finset.mem_range.mpr (by omega)))
            (le_max_right _ _)
      obtain ⟨C, hC⟩ := hys_bdd
      have hpos : 0 < (max C 0 + 1)⁻¹ := inv_pos.mpr (by positivity)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hxs (max C 0 + 1)⁻¹ hpos
      obtain ⟨n, hnN, hne⟩ := (Filter.frequently_atTop.mp hnot) N
      have hy_eq : ys n = (xs n)⁻¹ := by simpa [M, hne] using hmem n
      have hx_small : |xs n| < (max C 0 + 1)⁻¹ := by simpa [Real.dist_eq] using hN n hnN
      have hbig : max C 0 + 1 < |ys n| := by
        rw [hy_eq, abs_inv]
        exact (lt_inv_comm₀ (abs_pos.mpr hne) (by positivity)).mp hx_small
      linarith [hC n, le_max_left C 0]
    have hys0 : ∀ᶠ n in atTop, ys n = 0 := by
      filter_upwards [hev] with n hn; simpa [M, hn] using hmem n
    have hy0 : y = 0 :=
      tendsto_nhds_unique hys (tendsto_const_nhds.congr' (hys0.mono fun _ h ↦ h.symm))
    simp [M, hy0]
  · intro husc
    obtain ⟨δ, hδ, hM⟩ := husc 1 zero_lt_one
    set x : ℝ := min (δ / 2) (1 / 2)
    have hx_pos : 0 < x := lt_min (half_pos hδ) (by norm_num)
    have hx_dist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hth := hM x hx_dist (by simp [M, hx_pos.ne'] : x⁻¹ ∈ M x)
    simp only [M, ↓reduceIte, thickening_singleton, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_pos (inv_pos.mpr hx_pos)] at hth
    have hinv : (2 : ℝ) ≤ x⁻¹ :=
      (le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) hx_pos).mpr
        (by linarith [min_le_right (δ / 2) (1 / 2)])
    linarith

end OscUscBridge

/-! ### Hybrid basic conditions and $\rho$-enlargement on `HybridInclusion` -/

namespace HybridInclusion

section BasicConditions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Hybrid Basic Conditions**:
1. `H.flowSet` and `H.jumpSet` are closed subsets of `E`;
2. `H.flowMap` is outer semicontinuous and locally bounded relative to `H.flowSet`, with nonempty
   convex values on `H.flowSet`;
3. `H.jumpMap` is outer semicontinuous and locally bounded relative to `H.jumpSet`, with nonempty
   values on `H.jumpSet`. -/
def SatisfiesBasicConditions (H : HybridInclusion E) : Prop :=
  IsClosed H.flowSet ∧ IsClosed H.jumpSet ∧
    IsOuterSemicontinuousOn H.flowMap H.flowSet ∧
    IsLocallyBoundedSetValuedOn H.flowMap H.flowSet ∧
    (∀ x ∈ H.flowSet, (H.flowMap x).Nonempty) ∧
    (∀ x ∈ H.flowSet, Convex ℝ (H.flowMap x)) ∧
    IsOuterSemicontinuousOn H.jumpMap H.jumpSet ∧
    IsLocallyBoundedSetValuedOn H.jumpMap H.jumpSet ∧
    (∀ x ∈ H.jumpSet, (H.jumpMap x).Nonempty)

lemma satisfiesBasicConditions_def (H : HybridInclusion E) :
    H.SatisfiesBasicConditions =
      (IsClosed H.flowSet ∧ IsClosed H.jumpSet ∧
        IsOuterSemicontinuousOn H.flowMap H.flowSet ∧
        IsLocallyBoundedSetValuedOn H.flowMap H.flowSet ∧
        (∀ x ∈ H.flowSet, (H.flowMap x).Nonempty) ∧
        (∀ x ∈ H.flowSet, Convex ℝ (H.flowMap x)) ∧
        IsOuterSemicontinuousOn H.jumpMap H.jumpSet ∧
        IsLocallyBoundedSetValuedOn H.jumpMap H.jumpSet ∧
        (∀ x ∈ H.jumpSet, (H.jumpMap x).Nonempty)) := rfl

@[simp, grind =] lemma satisfiesBasicConditions_iff {H : HybridInclusion E} :
    H.SatisfiesBasicConditions ↔
      IsClosed H.flowSet ∧ IsClosed H.jumpSet ∧
        IsOuterSemicontinuousOn H.flowMap H.flowSet ∧
        IsLocallyBoundedSetValuedOn H.flowMap H.flowSet ∧
        (∀ x ∈ H.flowSet, (H.flowMap x).Nonempty) ∧
        (∀ x ∈ H.flowSet, Convex ℝ (H.flowMap x)) ∧
        IsOuterSemicontinuousOn H.jumpMap H.jumpSet ∧
        IsLocallyBoundedSetValuedOn H.jumpMap H.jumpSet ∧
        (∀ x ∈ H.jumpSet, (H.jumpMap x).Nonempty) := Iff.rfl
lemma SatisfiesBasicConditions.isClosed_flowSet {H : HybridInclusion E}
    (h : H.SatisfiesBasicConditions) : IsClosed H.flowSet := h.1
lemma SatisfiesBasicConditions.isClosed_jumpSet {H : HybridInclusion E}
    (h : H.SatisfiesBasicConditions) : IsClosed H.jumpSet := h.2.1
lemma SatisfiesBasicConditions.isOuterSemicontinuousOn_flowMap {H : HybridInclusion E}
    (h : H.SatisfiesBasicConditions) : IsOuterSemicontinuousOn H.flowMap H.flowSet := h.2.2.1
lemma SatisfiesBasicConditions.isLocallyBoundedSetValuedOn_flowMap {H : HybridInclusion E}
    (h : H.SatisfiesBasicConditions) : IsLocallyBoundedSetValuedOn H.flowMap H.flowSet := h.2.2.2.1
lemma SatisfiesBasicConditions.flowMap_nonempty {H : HybridInclusion E}
    (h : H.SatisfiesBasicConditions) {x : E} (hx : x ∈ H.flowSet) : (H.flowMap x).Nonempty :=
  h.2.2.2.2.1 x hx
lemma SatisfiesBasicConditions.flowMap_convex {H : HybridInclusion E}
    (h : H.SatisfiesBasicConditions) {x : E} (hx : x ∈ H.flowSet) : Convex ℝ (H.flowMap x) :=
  h.2.2.2.2.2.1 x hx
lemma SatisfiesBasicConditions.isOuterSemicontinuousOn_jumpMap {H : HybridInclusion E}
    (h : H.SatisfiesBasicConditions) : IsOuterSemicontinuousOn H.jumpMap H.jumpSet :=
  h.2.2.2.2.2.2.1
lemma SatisfiesBasicConditions.isLocallyBoundedSetValuedOn_jumpMap {H : HybridInclusion E}
    (h : H.SatisfiesBasicConditions) : IsLocallyBoundedSetValuedOn H.jumpMap H.jumpSet :=
  h.2.2.2.2.2.2.2.1
lemma SatisfiesBasicConditions.jumpMap_nonempty {H : HybridInclusion E}
    (h : H.SatisfiesBasicConditions) {x : E} (hx : x ∈ H.jumpSet) : (H.jumpMap x).Nonempty :=
  h.2.2.2.2.2.2.2.2 x hx

/-- Bridge from `ODE.IsMarchaudMap`: closed `C`, `D`, a Marchaud flow map `F`, and a closed-graph
locally bounded jump map `G` with nonempty values on `D` satisfy the Hybrid Basic Conditions. -/
theorem satisfiesBasicConditions_of_isMarchaudMap {C D : Set E} {F G : E → Set E}
    (hC : IsClosed C) (hD : IsClosed D) (hF : ODE.IsMarchaudMap F)
    (hG_osc : ODE.HasClosedGraphSetValued G) (hG_bdd : ODE.IsLocallyBoundedSetValued G)
    (hG_ne : ∀ x ∈ D, (G x).Nonempty) :
    (HybridInclusion.mk C F D G).SatisfiesBasicConditions :=
  ⟨hC, hD,
    (hasClosedGraphSetValued_iff_isOuterSemicontinuousOn_univ.mp hF.hasClosedGraph).mono
      (Set.subset_univ _),
    (isLocallyBoundedSetValued_iff_on_univ.mp hF.isLocallyBounded).mono (Set.subset_univ _),
    fun x _ ↦ hF.nonempty x, fun x _ ↦ hF.convex x,
    (hasClosedGraphSetValued_iff_isOuterSemicontinuousOn_univ.mp hG_osc).mono (Set.subset_univ _),
    (isLocallyBoundedSetValued_iff_on_univ.mp hG_bdd).mono (Set.subset_univ _), hG_ne⟩

/-- Deterministic hybrid systems with closed flow/jump sets and continuous flow/jump maps satisfy
the Hybrid Basic Conditions. -/
theorem satisfiesBasicConditions_ofDeterministic {C D : Set E} {f g : E → E}
    (hC : IsClosed C) (hD : IsClosed D) (hf : ContinuousOn f C) (hg : ContinuousOn g D) :
    (ofDeterministic C f D g).SatisfiesBasicConditions :=
  ⟨hC, hD, isOuterSemicontinuousOn_singleton hf, isLocallyBoundedSetValuedOn_singleton hf,
    fun x _ ↦ Set.singleton_nonempty (f x), fun x _ ↦ convex_singleton (f x),
    isOuterSemicontinuousOn_singleton hg, isLocallyBoundedSetValuedOn_singleton hg,
    fun x _ ↦ Set.singleton_nonempty (g x)⟩

omit [NormedSpace ℝ E] in
private lemma continuousOn_of_singleton_osc_bdd [ProperSpace E] {C : Set E} {f : E → E}
    (hosc : IsOuterSemicontinuousOn (fun x ↦ {f x}) C)
    (hbdd : IsLocallyBoundedSetValuedOn (fun x ↦ {f x}) C) : ContinuousOn f C := fun x hx ↦ by
  have husc := (hosc x hx).isUpperSemicontinuousSetValuedWithinAt (hbdd x hx)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hM⟩ := husc ε hε
  exact ⟨δ, hδ, fun ζ hζ hdist ↦ by
    simpa [thickening_singleton, Metric.mem_ball] using hM ζ hζ hdist (Set.mem_singleton (f ζ))⟩

/-- On a proper real normed space, a deterministic hybrid system satisfies the Hybrid Basic
Conditions if and only if `C` and `D` are closed and `f` (resp. `g`) is continuous on `C` (resp.
`D`). -/
theorem satisfiesBasicConditions_ofDeterministic_iff [ProperSpace E] {C D : Set E} {f g : E → E} :
    (ofDeterministic C f D g).SatisfiesBasicConditions ↔
      IsClosed C ∧ IsClosed D ∧ ContinuousOn f C ∧ ContinuousOn g D :=
  ⟨fun h ↦ ⟨h.isClosed_flowSet, h.isClosed_jumpSet,
      continuousOn_of_singleton_osc_bdd h.isOuterSemicontinuousOn_flowMap
        h.isLocallyBoundedSetValuedOn_flowMap,
      continuousOn_of_singleton_osc_bdd h.isOuterSemicontinuousOn_jumpMap
        h.isLocallyBoundedSetValuedOn_jumpMap⟩,
    fun ⟨hC, hD, hf, hg⟩ ↦ satisfiesBasicConditions_ofDeterministic hC hD hf hg⟩

end BasicConditions

section ProductAndEquiv

variable {E₁ E₂ : Type*}

/-- Cartesian product of two hybrid inclusions `H₁` on `E₁` and `H₂` on `E₂`. -/
def prod (H₁ : HybridInclusion E₁) (H₂ : HybridInclusion E₂) : HybridInclusion (E₁ × E₂) where
  flowSet := H₁.flowSet ×ˢ H₂.flowSet
  flowMap := fun p ↦ H₁.flowMap p.1 ×ˢ H₂.flowMap p.2
  jumpSet := H₁.jumpSet ×ˢ H₂.jumpSet
  jumpMap := fun p ↦ H₁.jumpMap p.1 ×ˢ H₂.jumpMap p.2
lemma prod_def (H₁ : HybridInclusion E₁) (H₂ : HybridInclusion E₂) :
    H₁.prod H₂ =
      HybridInclusion.mk (H₁.flowSet ×ˢ H₂.flowSet) (fun p ↦ H₁.flowMap p.1 ×ˢ H₂.flowMap p.2)
        (H₁.jumpSet ×ˢ H₂.jumpSet) (fun p ↦ H₁.jumpMap p.1 ×ˢ H₂.jumpMap p.2) := rfl
@[simp, grind =] lemma prod_flowSet (H₁ : HybridInclusion E₁) (H₂ : HybridInclusion E₂) :
    (H₁.prod H₂).flowSet = H₁.flowSet ×ˢ H₂.flowSet := rfl
@[simp, grind =] lemma prod_flowMap (H₁ : HybridInclusion E₁) (H₂ : HybridInclusion E₂)
    (p : E₁ × E₂) : (H₁.prod H₂).flowMap p = H₁.flowMap p.1 ×ˢ H₂.flowMap p.2 := rfl
@[simp, grind =] lemma prod_jumpSet (H₁ : HybridInclusion E₁) (H₂ : HybridInclusion E₂) :
    (H₁.prod H₂).jumpSet = H₁.jumpSet ×ˢ H₂.jumpSet := rfl
@[simp, grind =] lemma prod_jumpMap (H₁ : HybridInclusion E₁) (H₂ : HybridInclusion E₂)
    (p : E₁ × E₂) : (H₁.prod H₂).jumpMap p = H₁.jumpMap p.1 ×ˢ H₂.jumpMap p.2 := rfl

variable [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- The Cartesian product of two hybrid inclusions satisfying the Hybrid Basic Conditions satisfies
the Hybrid Basic Conditions. -/
theorem SatisfiesBasicConditions.prod {H₁ : HybridInclusion E₁} {H₂ : HybridInclusion E₂}
    (h₁ : H₁.SatisfiesBasicConditions) (h₂ : H₂.SatisfiesBasicConditions) :
    (H₁.prod H₂).SatisfiesBasicConditions := by
  have hm1C : Set.MapsTo (Prod.fst : E₁ × E₂ → E₁) (H₁.flowSet ×ˢ H₂.flowSet) H₁.flowSet :=
    fun _ hp ↦ hp.1
  have hm2C : Set.MapsTo (Prod.snd : E₁ × E₂ → E₂) (H₁.flowSet ×ˢ H₂.flowSet) H₂.flowSet :=
    fun _ hp ↦ hp.2
  have hm1D : Set.MapsTo (Prod.fst : E₁ × E₂ → E₁) (H₁.jumpSet ×ˢ H₂.jumpSet) H₁.jumpSet :=
    fun _ hp ↦ hp.1
  have hm2D : Set.MapsTo (Prod.snd : E₁ × E₂ → E₂) (H₁.jumpSet ×ˢ H₂.jumpSet) H₂.jumpSet :=
    fun _ hp ↦ hp.2
  refine ⟨h₁.isClosed_flowSet.prod h₂.isClosed_flowSet,
    h₁.isClosed_jumpSet.prod h₂.isClosed_jumpSet,
    (h₁.isOuterSemicontinuousOn_flowMap.comp_continuousOn continuous_fst.continuousOn hm1C).prod
      (h₂.isOuterSemicontinuousOn_flowMap.comp_continuousOn continuous_snd.continuousOn hm2C),
    (h₁.isLocallyBoundedSetValuedOn_flowMap.comp_continuousOn continuous_fst.continuousOn hm1C).prod
      (h₂.isLocallyBoundedSetValuedOn_flowMap.comp_continuousOn continuous_snd.continuousOn hm2C),
    fun _ hp ↦ (h₁.flowMap_nonempty hp.1).prod (h₂.flowMap_nonempty hp.2),
    fun _ hp ↦ (h₁.flowMap_convex hp.1).prod (h₂.flowMap_convex hp.2),
    (h₁.isOuterSemicontinuousOn_jumpMap.comp_continuousOn continuous_fst.continuousOn hm1D).prod
      (h₂.isOuterSemicontinuousOn_jumpMap.comp_continuousOn continuous_snd.continuousOn hm2D),
    (h₁.isLocallyBoundedSetValuedOn_jumpMap.comp_continuousOn continuous_fst.continuousOn hm1D).prod
      (h₂.isLocallyBoundedSetValuedOn_jumpMap.comp_continuousOn continuous_snd.continuousOn hm2D),
    fun _ hp ↦ (h₁.jumpMap_nonempty hp.1).prod (h₂.jumpMap_nonempty hp.2)⟩

/-- Transport a hybrid inclusion along a continuous linear equivalence `e : E₁ ≃L[ℝ] E₂`. -/
def mapEquiv (H : HybridInclusion E₁) (e : E₁ ≃L[ℝ] E₂) : HybridInclusion E₂ where
  flowSet := e.symm ⁻¹' H.flowSet
  flowMap := fun y ↦ e '' H.flowMap (e.symm y)
  jumpSet := e.symm ⁻¹' H.jumpSet
  jumpMap := fun y ↦ e '' H.jumpMap (e.symm y)
lemma mapEquiv_def (H : HybridInclusion E₁) (e : E₁ ≃L[ℝ] E₂) :
    H.mapEquiv e =
      HybridInclusion.mk (e.symm ⁻¹' H.flowSet) (fun y ↦ e '' H.flowMap (e.symm y))
        (e.symm ⁻¹' H.jumpSet) (fun y ↦ e '' H.jumpMap (e.symm y)) := rfl
@[simp, grind =] lemma mapEquiv_flowSet (H : HybridInclusion E₁) (e : E₁ ≃L[ℝ] E₂) :
    (H.mapEquiv e).flowSet = e.symm ⁻¹' H.flowSet := rfl
@[simp, grind =] lemma mapEquiv_flowMap (H : HybridInclusion E₁) (e : E₁ ≃L[ℝ] E₂) (y : E₂) :
    (H.mapEquiv e).flowMap y = e '' H.flowMap (e.symm y) := rfl
@[simp, grind =] lemma mapEquiv_jumpSet (H : HybridInclusion E₁) (e : E₁ ≃L[ℝ] E₂) :
    (H.mapEquiv e).jumpSet = e.symm ⁻¹' H.jumpSet := rfl
@[simp, grind =] lemma mapEquiv_jumpMap (H : HybridInclusion E₁) (e : E₁ ≃L[ℝ] E₂) (y : E₂) :
    (H.mapEquiv e).jumpMap y = e '' H.jumpMap (e.symm y) := rfl

/-- Transporting a hybrid inclusion along a continuous linear equivalence preserves the Hybrid
Basic Conditions. -/
theorem SatisfiesBasicConditions.mapEquiv {H : HybridInclusion E₁} (h : H.SatisfiesBasicConditions)
    (e : E₁ ≃L[ℝ] E₂) : (H.mapEquiv e).SatisfiesBasicConditions :=
  ⟨h.isClosed_flowSet.preimage e.symm.continuous, h.isClosed_jumpSet.preimage e.symm.continuous,
    (h.isOuterSemicontinuousOn_flowMap.comp_continuousOn e.symm.continuous.continuousOn
      fun _ hy ↦ hy).image_homeomorph e.toHomeomorph,
    (h.isLocallyBoundedSetValuedOn_flowMap.comp_continuousOn e.symm.continuous.continuousOn
      fun _ hy ↦ hy).image_lipschitzWith e.toContinuousLinearMap.lipschitzWith,
    fun _ hy ↦ (h.flowMap_nonempty hy).image e,
    fun _ hy ↦ (h.flowMap_convex hy).linear_image e.toLinearMap,
    (h.isOuterSemicontinuousOn_jumpMap.comp_continuousOn e.symm.continuous.continuousOn
      fun _ hy ↦ hy).image_homeomorph e.toHomeomorph,
    (h.isLocallyBoundedSetValuedOn_jumpMap.comp_continuousOn e.symm.continuous.continuousOn
      fun _ hy ↦ hy).image_lipschitzWith e.toContinuousLinearMap.lipschitzWith,
    fun _ hy ↦ (h.jumpMap_nonempty hy).image e⟩

end ProductAndEquiv

section Enlargement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Goebel–Sanfelice–Teel $\rho$-enlargement $\mathcal{H}_\rho = (C_\rho, F_\rho, D_\rho,
G_\rho)$ of a hybrid inclusion `H` by radius `ρ : ℝ`. -/
def enlarge (H : HybridInclusion E) (ρ : ℝ) : HybridInclusion E where
  flowSet := {x : E | ∃ y ∈ H.flowSet, dist x y ≤ ρ}
  flowMap := fun x ↦
    closure (convexHull ℝ (⋃ y ∈ H.flowSet ∩ Metric.closedBall x ρ, H.flowMap y)) +
      Metric.closedBall (0 : E) ρ
  jumpSet := {x : E | ∃ y ∈ H.jumpSet, dist x y ≤ ρ}
  jumpMap := fun x ↦
    {v : E | ∃ y ∈ H.jumpSet, dist y x ≤ ρ ∧ ∃ w ∈ H.jumpMap y, dist v w ≤ ρ}
lemma enlarge_def (H : HybridInclusion E) (ρ : ℝ) :
    H.enlarge ρ =
      HybridInclusion.mk {x : E | ∃ y ∈ H.flowSet, dist x y ≤ ρ}
        (fun x ↦ closure (convexHull ℝ (⋃ y ∈ H.flowSet ∩ Metric.closedBall x ρ, H.flowMap y)) +
          Metric.closedBall (0 : E) ρ)
        {x : E | ∃ y ∈ H.jumpSet, dist x y ≤ ρ}
        (fun x ↦ {v : E | ∃ y ∈ H.jumpSet, dist y x ≤ ρ ∧ ∃ w ∈ H.jumpMap y, dist v w ≤ ρ}) :=
  rfl
@[simp, grind =] lemma enlarge_flowSet (H : HybridInclusion E) (ρ : ℝ) :
    (H.enlarge ρ).flowSet = {x : E | ∃ y ∈ H.flowSet, dist x y ≤ ρ} := rfl
@[simp, grind =] lemma enlarge_flowMap (H : HybridInclusion E) (ρ : ℝ) (x : E) :
    (H.enlarge ρ).flowMap x =
      closure (convexHull ℝ (⋃ y ∈ H.flowSet ∩ Metric.closedBall x ρ, H.flowMap y)) +
        Metric.closedBall (0 : E) ρ := rfl
@[simp, grind =] lemma enlarge_jumpSet (H : HybridInclusion E) (ρ : ℝ) :
    (H.enlarge ρ).jumpSet = {x : E | ∃ y ∈ H.jumpSet, dist x y ≤ ρ} := rfl
@[simp, grind =] lemma enlarge_jumpMap (H : HybridInclusion E) (ρ : ℝ) (x : E) :
    (H.enlarge ρ).jumpMap x =
      {v : E | ∃ y ∈ H.jumpSet, dist y x ≤ ρ ∧ ∃ w ∈ H.jumpMap y, dist v w ≤ ρ} := rfl
lemma subset_enlarge_flowSet (H : HybridInclusion E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    H.flowSet ⊆ (H.enlarge ρ).flowSet := fun x hx ↦ ⟨x, hx, by simpa using hρ⟩
lemma subset_enlarge_jumpSet (H : HybridInclusion E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    H.jumpSet ⊆ (H.enlarge ρ).jumpSet := fun x hx ↦ ⟨x, hx, by simpa using hρ⟩
lemma subset_enlarge_flowMap (H : HybridInclusion E) {ρ : ℝ} (hρ : 0 ≤ ρ) {x : E}
    (hx : x ∈ H.flowSet) : H.flowMap x ⊆ (H.enlarge ρ).flowMap x := fun v hv ↦
  ⟨v, subset_closure (subset_convexHull ℝ _
    (Set.mem_biUnion ⟨hx, Metric.mem_closedBall_self hρ⟩ hv)),
    0, by simp [Metric.mem_closedBall, hρ], add_zero v⟩
lemma subset_enlarge_jumpMap (H : HybridInclusion E) {ρ : ℝ} (hρ : 0 ≤ ρ) {x : E}
    (hx : x ∈ H.jumpSet) : H.jumpMap x ⊆ (H.enlarge ρ).jumpMap x :=
  fun v hv ↦ ⟨x, hx, by simpa using hρ, v, hv, by simpa using hρ⟩
lemma enlarge_flowSet_mono (H : HybridInclusion E) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    (H.enlarge ρ₁).flowSet ⊆ (H.enlarge ρ₂).flowSet := fun _ ⟨y, hy, hd⟩ ↦ ⟨y, hy, hd.trans h⟩
lemma enlarge_jumpSet_mono (H : HybridInclusion E) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    (H.enlarge ρ₁).jumpSet ⊆ (H.enlarge ρ₂).jumpSet := fun _ ⟨y, hy, hd⟩ ↦ ⟨y, hy, hd.trans h⟩
lemma enlarge_flowMap_mono (H : HybridInclusion E) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) (x : E) :
    (H.enlarge ρ₁).flowMap x ⊆ (H.enlarge ρ₂).flowMap x :=
  Set.add_subset_add (closure_mono (convexHull_mono (biUnion_subset_biUnion_left
    (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall h)))))
    (Metric.closedBall_subset_closedBall h)
lemma enlarge_jumpMap_mono (H : HybridInclusion E) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) (x : E) :
    (H.enlarge ρ₁).jumpMap x ⊆ (H.enlarge ρ₂).jumpMap x :=
  fun _ ⟨y, hy, hdy, w, hw, hdw⟩ ↦ ⟨y, hy, hdy.trans h, w, hw, hdw.trans h⟩

/-- Every flow-map value `(H.enlarge ρ).flowMap x` of the $\rho$-enlargement is convex. -/
theorem convex_enlarge_flowMap (H : HybridInclusion E) (ρ : ℝ) (x : E) :
    Convex ℝ ((H.enlarge ρ).flowMap x) :=
  (convex_convexHull ℝ _).closure.add (convex_closedBall (0 : E) ρ)

lemma enlarge_flowSet_subset_cthickening (H : HybridInclusion E) (ρ : ℝ) :
    (H.enlarge ρ).flowSet ⊆ Metric.cthickening ρ H.flowSet :=
  fun x ⟨y, hy, hd⟩ ↦ Metric.mem_cthickening_of_dist_le x y ρ H.flowSet hy hd

lemma enlarge_jumpSet_subset_cthickening (H : HybridInclusion E) (ρ : ℝ) :
    (H.enlarge ρ).jumpSet ⊆ Metric.cthickening ρ H.jumpSet :=
  fun x ⟨y, hy, hd⟩ ↦ Metric.mem_cthickening_of_dist_le x y ρ H.jumpSet hy hd

/-- On a proper space, when `H.flowSet` is closed and `0 ≤ ρ`, `(H.enlarge ρ).flowSet` coincides
with `Metric.cthickening ρ H.flowSet`. -/
theorem enlarge_flowSet_eq_cthickening [ProperSpace E] {H : HybridInclusion E}
    (hC : IsClosed H.flowSet) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (H.enlarge ρ).flowSet = Metric.cthickening ρ H.flowSet := by
  refine Subset.antisymm (enlarge_flowSet_subset_cthickening H ρ) fun x hx ↦ ?_
  rcases H.flowSet.eq_empty_or_nonempty with hemp | hne
  · simp [hemp] at hx
  · obtain ⟨y, hy, hdist⟩ := hC.exists_infDist_eq_dist hne x
    refine ⟨y, hy, ?_⟩
    rw [← hdist]
    exact ENNReal.toReal_le_of_le_ofReal hρ (Metric.mem_cthickening_iff.mp hx)

lemma enlarge_jumpMap_subset_setValuedEnlargement (H : HybridInclusion E) (ρ : ℝ) (x : E) :
    (H.enlarge ρ).jumpMap x ⊆ ODE.setValuedEnlargement H.jumpMap ρ x :=
  fun _ ⟨y, _, hdy, w, hw, hdw⟩ ↦ ⟨y, hdy, w, hw, hdw⟩

lemma enlarge_jumpMap_eq_setValuedEnlargement {H : HybridInclusion E} (hD : H.jumpSet = Set.univ)
    (ρ : ℝ) (x : E) : (H.enlarge ρ).jumpMap x = ODE.setValuedEnlargement H.jumpMap ρ x := by
  ext v; simp [hD]

/-- Every hybrid solution of `H` is a hybrid solution of `H.enlarge ρ` for every `0 ≤ ρ`. -/
theorem IsSolution.enlarge {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E}
    (hsol : H.IsSolution E_dom φ) {ρ : ℝ} (hρ : 0 ≤ ρ) : (H.enlarge ρ).IsSolution E_dom φ := by
  refine ⟨hsol.isHybridArc, fun j _ t ht ↦ ?_, fun t j htj htj1 ↦ ?_⟩
  · have hxC := hsol.mem_flowSet ht
    obtain ⟨v, hv, hderiv⟩ := hsol.exists_hasDerivAt ht
    exact ⟨H.subset_enlarge_flowSet hρ hxC, v, H.subset_enlarge_flowMap hρ hxC hv, hderiv⟩
  · have hxD := hsol.mem_jumpSet htj htj1
    exact ⟨H.subset_enlarge_jumpSet hρ hxD,
      H.subset_enlarge_jumpMap hρ hxD (hsol.mem_jumpMap htj htj1)⟩

/-- Solutions of `H.enlarge ρ₁` remain solutions of `H.enlarge ρ₂` whenever `ρ₁ ≤ ρ₂`. -/
theorem IsSolution.enlarge_mono {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E}
    {ρ₁ ρ₂ : ℝ} (hsol : (H.enlarge ρ₁).IsSolution E_dom φ) (h : ρ₁ ≤ ρ₂) :
    (H.enlarge ρ₂).IsSolution E_dom φ := by
  refine ⟨hsol.isHybridArc, fun j _ t ht ↦ ?_, fun t j htj htj1 ↦ ?_⟩
  · obtain ⟨v, hv, hderiv⟩ := hsol.exists_hasDerivAt ht
    exact ⟨H.enlarge_flowSet_mono h (hsol.mem_flowSet ht),
      v, H.enlarge_flowMap_mono h _ hv, hderiv⟩
  · exact ⟨H.enlarge_jumpSet_mono h (hsol.mem_jumpSet htj htj1),
      H.enlarge_jumpMap_mono h _ (hsol.mem_jumpMap htj htj1)⟩

end Enlargement

end HybridInclusion

/-- Concrete physical example: the inelastic bouncing-ball hybrid inclusion
`bouncingBallInclusion γ e` on `ℝ × ℝ` satisfies the Hybrid Basic Conditions. -/
theorem satisfiesBasicConditions_bouncingBallInclusion (γ e : ℝ) :
    (bouncingBallInclusion γ e).SatisfiesBasicConditions := by
  rw [bouncingBallInclusion_def]
  exact HybridInclusion.satisfiesBasicConditions_ofDeterministic
    (isClosed_le continuous_const continuous_fst)
    ((isClosed_eq continuous_fst continuous_const).inter
      (isClosed_le continuous_snd continuous_const))
    (continuous_snd.prodMk continuous_const).continuousOn
    (continuous_const.prodMk (continuous_const.mul continuous_snd)).continuousOn

/-! ### `[Nontrivial]` positive and negative witnesses -/

section Witnesses

private lemma not_isOuterSemicontinuousAt_step :
    ¬ IsOuterSemicontinuousAt (fun x : ℝ ↦ if x = 0 then {(0 : ℝ)} else {(1 : ℝ)}) 0 := by
  intro hosc
  have hmem : ∀ n : ℕ,
      (1 : ℝ) ∈ (if (1 : ℝ) / ((n : ℝ) + 1) = 0 then {(0 : ℝ)} else {(1 : ℝ)}) := fun n ↦ by
    rw [ite_eq_right (one_div_ne_zero (by positivity))]; exact Set.mem_singleton _
  have h1 := hosc tendsto_one_div_add_atTop_nhds_zero_nat hmem tendsto_const_nhds
  norm_num at h1

private lemma not_isUpperSemicontinuousSetValuedAt_step :
    ¬ IsUpperSemicontinuousSetValuedAt (fun x : ℝ ↦ if x = 0 then {(0 : ℝ)} else {(1 : ℝ)}) 0 :=
  fun husc ↦ not_isOuterSemicontinuousAt_step (husc.isOuterSemicontinuousAt (by simp))

private lemma not_isLowerSemicontinuousSetValuedAt_spike :
    ¬ IsLowerSemicontinuousSetValuedAt
      (fun x : ℝ ↦ if x = 0 then {(0 : ℝ), (1 : ℝ)} else {(0 : ℝ)}) 0 := by
  intro hlsc
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hlsc isOpen_ball ⟨1, by simp, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩)
  have hne0 : δ / 2 ≠ 0 := (half_pos hδ).ne'
  obtain ⟨w, hwM, hwB⟩ := hball (y := δ / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
  simp only [hne0, ↓reduceIte, Set.mem_singleton_iff] at hwM
  rw [hwM, Metric.mem_ball, Real.dist_eq] at hwB
  norm_num at hwB
/-- Positive `[Nontrivial]` witness for `IsOuterSemicontinuousWithinAt`. -/
theorem exists_isOuterSemicontinuousWithinAt_nontrivial :
    ∃ (M : ℝ → Set ℝ) (D : Set ℝ) (x : ℝ), IsOuterSemicontinuousWithinAt M D x :=
  ⟨fun x ↦ {x}, Set.univ, 0,
    isOuterSemicontinuousWithinAt_singleton continuous_id.continuousWithinAt⟩
/-- Negative `[Nontrivial]` witness for `IsOuterSemicontinuousWithinAt`. -/
theorem exists_not_isOuterSemicontinuousWithinAt_nontrivial :
    ∃ (M : ℝ → Set ℝ) (D : Set ℝ) (x : ℝ), ¬ IsOuterSemicontinuousWithinAt M D x :=
  ⟨fun x ↦ if x = 0 then {0} else {1}, Set.univ, 0,
    fun h ↦ not_isOuterSemicontinuousAt_step (isOuterSemicontinuousWithinAt_univ_iff.mp h)⟩
/-- Positive `[Nontrivial]` witness for `IsOuterSemicontinuousAt`. -/
theorem exists_isOuterSemicontinuousAt_nontrivial :
    ∃ (M : ℝ → Set ℝ) (x : ℝ), IsOuterSemicontinuousAt M x :=
  ⟨fun x ↦ {x}, 0, isOuterSemicontinuousAt_singleton continuous_id 0⟩
/-- Negative `[Nontrivial]` witness for `IsOuterSemicontinuousAt`. -/
theorem exists_not_isOuterSemicontinuousAt_nontrivial :
    ∃ (M : ℝ → Set ℝ) (x : ℝ), ¬ IsOuterSemicontinuousAt M x :=
  ⟨_, 0, not_isOuterSemicontinuousAt_step⟩
/-- Positive `[Nontrivial]` witness for `IsOuterSemicontinuousOn`. -/
theorem exists_isOuterSemicontinuousOn_nontrivial :
    ∃ (M : ℝ → Set ℝ) (D : Set ℝ), IsOuterSemicontinuousOn M D :=
  ⟨fun x ↦ {x}, Set.univ, isOuterSemicontinuousOn_singleton continuous_id.continuousOn⟩
/-- Negative `[Nontrivial]` witness for `IsOuterSemicontinuousOn`. -/
theorem exists_not_isOuterSemicontinuousOn_nontrivial :
    ∃ (M : ℝ → Set ℝ) (D : Set ℝ), ¬ IsOuterSemicontinuousOn M D :=
  ⟨_, Set.univ, fun h ↦ not_isOuterSemicontinuousAt_step
    (isOuterSemicontinuousWithinAt_univ_iff.mp (h 0 (Set.mem_univ 0)))⟩
/-- Positive `[Nontrivial]` witness for `IsUpperSemicontinuousSetValuedWithinAt`. -/
theorem exists_isUpperSemicontinuousSetValuedWithinAt_nontrivial :
    ∃ (M : ℝ → Set ℝ) (D : Set ℝ) (x : ℝ), IsUpperSemicontinuousSetValuedWithinAt M D x :=
  ⟨fun x ↦ {x}, Set.univ, 0,
    isUpperSemicontinuousSetValuedWithinAt_singleton continuous_id.continuousWithinAt⟩
/-- Negative `[Nontrivial]` witness for `IsUpperSemicontinuousSetValuedWithinAt`. -/
theorem exists_not_isUpperSemicontinuousSetValuedWithinAt_nontrivial :
    ∃ (M : ℝ → Set ℝ) (D : Set ℝ) (x : ℝ), ¬ IsUpperSemicontinuousSetValuedWithinAt M D x :=
  ⟨fun x ↦ if x = 0 then {0} else {1}, Set.univ, 0, fun h ↦
    not_isUpperSemicontinuousSetValuedAt_step
      (isUpperSemicontinuousSetValuedWithinAt_univ_iff.mp h)⟩
/-- Positive `[Nontrivial]` witness for `IsUpperSemicontinuousSetValuedAt`. -/
theorem exists_isUpperSemicontinuousSetValuedAt_nontrivial :
    ∃ (M : ℝ → Set ℝ) (x : ℝ), IsUpperSemicontinuousSetValuedAt M x :=
  ⟨fun x ↦ {x}, 0, isUpperSemicontinuousSetValuedWithinAt_univ_iff.mp
    (isUpperSemicontinuousSetValuedWithinAt_singleton continuous_id.continuousWithinAt)⟩
/-- Negative `[Nontrivial]` witness for `IsUpperSemicontinuousSetValuedAt`. -/
theorem exists_not_isUpperSemicontinuousSetValuedAt_nontrivial :
    ∃ (M : ℝ → Set ℝ) (x : ℝ), ¬ IsUpperSemicontinuousSetValuedAt M x :=
  ⟨_, 0, not_isUpperSemicontinuousSetValuedAt_step⟩
/-- Positive `[Nontrivial]` witness for `IsUpperSemicontinuousSetValuedOn`. -/
theorem exists_isUpperSemicontinuousSetValuedOn_nontrivial :
    ∃ (M : ℝ → Set ℝ) (D : Set ℝ), IsUpperSemicontinuousSetValuedOn M D :=
  ⟨fun x ↦ {x}, Set.univ, isUpperSemicontinuousSetValuedOn_singleton continuous_id.continuousOn⟩
/-- Negative `[Nontrivial]` witness for `IsUpperSemicontinuousSetValuedOn`. -/
theorem exists_not_isUpperSemicontinuousSetValuedOn_nontrivial :
    ∃ (M : ℝ → Set ℝ) (D : Set ℝ), ¬ IsUpperSemicontinuousSetValuedOn M D :=
  ⟨_, Set.univ, fun h ↦ not_isUpperSemicontinuousSetValuedAt_step
    (isUpperSemicontinuousSetValuedWithinAt_univ_iff.mp (h 0 (Set.mem_univ 0)))⟩
/-- Positive `[Nontrivial]` witness for `IsLowerSemicontinuousSetValuedWithinAt`. -/
theorem exists_isLowerSemicontinuousSetValuedWithinAt_nontrivial :
    ∃ (M : ℝ → Set ℝ) (D : Set ℝ) (x : ℝ), IsLowerSemicontinuousSetValuedWithinAt M D x :=
  ⟨fun x ↦ {x}, Set.univ, 0,
    isLowerSemicontinuousSetValuedWithinAt_singleton continuous_id.continuousWithinAt⟩
/-- Negative `[Nontrivial]` witness for `IsLowerSemicontinuousSetValuedWithinAt`. -/
theorem exists_not_isLowerSemicontinuousSetValuedWithinAt_nontrivial :
    ∃ (M : ℝ → Set ℝ) (D : Set ℝ) (x : ℝ), ¬ IsLowerSemicontinuousSetValuedWithinAt M D x :=
  ⟨fun x ↦ if x = 0 then {0, 1} else {0}, Set.univ, 0, fun h ↦
    not_isLowerSemicontinuousSetValuedAt_spike
      (isLowerSemicontinuousSetValuedWithinAt_univ_iff.mp h)⟩
/-- Positive `[Nontrivial]` witness for `IsLowerSemicontinuousSetValuedAt`. -/
theorem exists_isLowerSemicontinuousSetValuedAt_nontrivial :
    ∃ (M : ℝ → Set ℝ) (x : ℝ), IsLowerSemicontinuousSetValuedAt M x :=
  ⟨fun x ↦ {x}, 0, isLowerSemicontinuousSetValuedWithinAt_univ_iff.mp
    (isLowerSemicontinuousSetValuedWithinAt_singleton continuous_id.continuousWithinAt)⟩
/-- Negative `[Nontrivial]` witness for `IsLowerSemicontinuousSetValuedAt`. -/
theorem exists_not_isLowerSemicontinuousSetValuedAt_nontrivial :
    ∃ (M : ℝ → Set ℝ) (x : ℝ), ¬ IsLowerSemicontinuousSetValuedAt M x :=
  ⟨_, 0, not_isLowerSemicontinuousSetValuedAt_spike⟩
/-- Positive `[Nontrivial]` witness for `IsLowerSemicontinuousSetValuedOn`. -/
theorem exists_isLowerSemicontinuousSetValuedOn_nontrivial :
    ∃ (M : ℝ → Set ℝ) (D : Set ℝ), IsLowerSemicontinuousSetValuedOn M D :=
  ⟨fun x ↦ {x}, Set.univ, isLowerSemicontinuousSetValuedOn_singleton continuous_id.continuousOn⟩
/-- Negative `[Nontrivial]` witness for `IsLowerSemicontinuousSetValuedOn`. -/
theorem exists_not_isLowerSemicontinuousSetValuedOn_nontrivial :
    ∃ (M : ℝ → Set ℝ) (D : Set ℝ), ¬ IsLowerSemicontinuousSetValuedOn M D :=
  ⟨_, Set.univ, fun h ↦ not_isLowerSemicontinuousSetValuedAt_spike
    (isLowerSemicontinuousSetValuedWithinAt_univ_iff.mp (h 0 (Set.mem_univ 0)))⟩
/-- Positive `[Nontrivial]` witness for `IsContinuousSetValuedWithinAt`. -/
theorem exists_isContinuousSetValuedWithinAt_nontrivial :
    ∃ (M : ℝ → Set ℝ) (D : Set ℝ) (x : ℝ), IsContinuousSetValuedWithinAt M D x :=
  ⟨fun x ↦ {x}, Set.univ, 0,
    isContinuousSetValuedWithinAt_singleton continuous_id.continuousWithinAt⟩
/-- Negative `[Nontrivial]` witness for `IsContinuousSetValuedWithinAt`. -/
theorem exists_not_isContinuousSetValuedWithinAt_nontrivial :
    ∃ (M : ℝ → Set ℝ) (D : Set ℝ) (x : ℝ), ¬ IsContinuousSetValuedWithinAt M D x :=
  ⟨_, Set.univ, 0, fun h ↦ not_isUpperSemicontinuousSetValuedAt_step
    (isUpperSemicontinuousSetValuedWithinAt_univ_iff.mp h.1)⟩
/-- Positive `[Nontrivial]` witness for `IsContinuousSetValuedAt`. -/
theorem exists_isContinuousSetValuedAt_nontrivial :
    ∃ (M : ℝ → Set ℝ) (x : ℝ), IsContinuousSetValuedAt M x :=
  ⟨fun x ↦ {x}, 0, isContinuousSetValuedWithinAt_univ_iff.mp
    (isContinuousSetValuedWithinAt_singleton continuous_id.continuousWithinAt)⟩
/-- Negative `[Nontrivial]` witness for `IsContinuousSetValuedAt`. -/
theorem exists_not_isContinuousSetValuedAt_nontrivial :
    ∃ (M : ℝ → Set ℝ) (x : ℝ), ¬ IsContinuousSetValuedAt M x :=
  ⟨_, 0, fun h ↦ not_isUpperSemicontinuousSetValuedAt_step h.1⟩
/-- Positive `[Nontrivial]` witness for `IsContinuousSetValuedOn`. -/
theorem exists_isContinuousSetValuedOn_nontrivial :
    ∃ (M : ℝ → Set ℝ) (D : Set ℝ), IsContinuousSetValuedOn M D :=
  ⟨fun x ↦ {x}, Set.univ, isContinuousSetValuedOn_singleton continuous_id.continuousOn⟩
/-- Negative `[Nontrivial]` witness for `IsContinuousSetValuedOn`. -/
theorem exists_not_isContinuousSetValuedOn_nontrivial :
    ∃ (M : ℝ → Set ℝ) (D : Set ℝ), ¬ IsContinuousSetValuedOn M D :=
  ⟨_, Set.univ, fun h ↦ not_isUpperSemicontinuousSetValuedAt_step
    (isUpperSemicontinuousSetValuedWithinAt_univ_iff.mp (h 0 (Set.mem_univ 0)).1)⟩
/-- Positive `[Nontrivial]` witness for `IsLocallyBoundedSetValuedWithinAt`. -/
theorem exists_isLocallyBoundedSetValuedWithinAt_nontrivial :
    ∃ (M : ℝ → Set ℝ) (D : Set ℝ) (x : ℝ), IsLocallyBoundedSetValuedWithinAt M D x :=
  ⟨fun x ↦ {x}, Set.univ, 0,
    isLocallyBoundedSetValuedWithinAt_singleton continuous_id.continuousWithinAt⟩
/-- Negative `[Nontrivial]` witness for `IsLocallyBoundedSetValuedWithinAt`. -/
theorem exists_not_isLocallyBoundedSetValuedWithinAt_nontrivial :
    ∃ (M : ℝ → Set ℝ) (D : Set ℝ) (x : ℝ), ¬ IsLocallyBoundedSetValuedWithinAt M D x :=
  ⟨fun _ ↦ Set.univ, Set.univ, 0,
    isUpperSemicontinuousSetValuedAt_const_univ_and_not_isLocallyBounded.2.2⟩
/-- Positive `[Nontrivial]` witness for `IsLocallyBoundedSetValuedOn`. -/
theorem exists_isLocallyBoundedSetValuedOn_nontrivial :
    ∃ (M : ℝ → Set ℝ) (D : Set ℝ), IsLocallyBoundedSetValuedOn M D :=
  ⟨fun x ↦ {x}, Set.univ, isLocallyBoundedSetValuedOn_singleton continuous_id.continuousOn⟩
/-- Negative `[Nontrivial]` witness for `IsLocallyBoundedSetValuedOn`. -/
theorem exists_not_isLocallyBoundedSetValuedOn_nontrivial :
    ∃ (M : ℝ → Set ℝ) (D : Set ℝ), ¬ IsLocallyBoundedSetValuedOn M D :=
  ⟨fun _ ↦ Set.univ, Set.univ, fun h ↦
    isUpperSemicontinuousSetValuedAt_const_univ_and_not_isLocallyBounded.2.2
      (h 0 (Set.mem_univ 0))⟩
/-- Positive `[Nontrivial]` witness for `HybridInclusion.SatisfiesBasicConditions`. -/
theorem exists_satisfiesBasicConditions_nontrivial :
    ∃ H : HybridInclusion (ℝ × ℝ), H.SatisfiesBasicConditions :=
  ⟨bouncingBallInclusion 9.8 0.5, satisfiesBasicConditions_bouncingBallInclusion 9.8 0.5⟩
/-- Negative `[Nontrivial]` witness for `HybridInclusion.SatisfiesBasicConditions`. -/
theorem exists_not_satisfiesBasicConditions_nontrivial :
    ∃ H : HybridInclusion ℝ, ¬ H.SatisfiesBasicConditions := by
  refine ⟨HybridInclusion.ofDeterministic (Set.Ioo 0 1) id Set.univ id, fun h ↦ ?_⟩
  have hmem : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact Set.left_mem_Icc.mpr zero_le_one
  have hcl := h.isClosed_flowSet
  rw [HybridInclusion.ofDeterministic_flowSet] at hcl
  rw [hcl.closure_eq] at hmem
  exact lt_irrefl 0 hmem.1

end Witnesses

end Dynamics

