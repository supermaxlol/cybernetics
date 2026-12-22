/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Dynamics/HybridSystem/HybridArc.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import OpenWorldRecursiveViability.Upstream.TimeDomain
import OpenWorldRecursiveViability.Upstream.TauFlowOfLipschitz

/-!
# Hybrid Inclusions, Hybrid Arcs, and Bouncing-Ball Zeno Dynamics

Trajectory and differential/difference-inclusion theory for hybrid dynamical systems in the
Goebel–Sanfelice–Teel framework:

1. **Hybrid arcs and structural operations**: `Dynamics.IsHybridArc` and
   `Dynamics.IsCompleteHybridArc` formalize slicewise continuous trajectories over hybrid time
   domains in arbitrary topological spaces, closed under compact sub-interval restriction,
   continuous post-composition, product pairing over shared time domains, constant trajectories, and
   canonical pure-flow (`Dynamics.pureFlowArc`) and pure-jump (`Dynamics.pureJumpArc`) embeddings,
   paired with the concrete intra-slice jump-discontinuity non-witness
   `Dynamics.stepDiscontinuousCandidate`.
2. **Hybrid inclusions, deterministic hybrid systems, solutions, and forward invariance**:
   `Dynamics.HybridInclusion` models set-valued hybrid dynamics `(C, F, D, G)`, specialized to
   single-valued vector fields and resets via `Dynamics.HybridInclusion.ofDeterministic`. Over real
   normed spaces, `Dynamics.HybridInclusion.IsSolution`,
   `Dynamics.HybridInclusion.IsCompleteSolution`, and
   `Dynamics.HybridInclusion.IsForwardInvariant` capture interior differential inclusions, guarded
   difference inclusions, completeness, and forward set invariance.
3. **Embeddings of autonomous flows, Lipschitz ODEs, discrete cascades, and step invariance**:
   autonomous continuous-time trajectories embed as complete pure-flow hybrid solutions, bridging
   directly to globally Lipschitz Banach-space flows `TauCeti.flowOfLipschitz`
   (`Dynamics.HybridInclusion.isCompleteSolution_pureFlowArc_flowOfLipschitz`,
   `Dynamics.HybridInclusion.isCompleteSolution_pureFlowArc_flowOfLipschitz_univ`), discrete
   iterates `g^[j] x₀` embed as complete pure-jump solutions, and hybrid-time induction yields the
   step-propagation forward-invariance criterion
   `Dynamics.HybridInclusion.isForwardInvariant_of_step` together with a scalar mean-value barrier
   criterion `Dynamics.HybridInclusion.isForwardInvariant_Ici_of_nonneg`.
4. **Complete analytical Zeno solution of the inelastic bouncing ball**:
   `Dynamics.bouncingBallInclusion`, `Dynamics.bouncingBallSchedule`, and `Dynamics.bouncingBallArc`
   construct the closed-form Zeno trajectory of an inelastic bouncing ball under gravity `γ > 0`
   and restitution `e ∈ (0, 1)`, proving Zeno accumulation at `2 * v₀ / (γ * (1 - e))`, complete
   hybrid solution validity from `(0, v₀)`, and post-impact convergence to `(0, 0)`.

## Main declarations

- `Dynamics.IsHybridArc`, `Dynamics.IsCompleteHybridArc`, `Dynamics.pureFlowArc`,
  `Dynamics.pureJumpArc`, `Dynamics.stepDiscontinuousCandidate`: hybrid arcs, completeness,
  canonical pure-flow and pure-jump arcs, and intra-slice discontinuity non-witness.
- `Dynamics.HybridInclusion`, `Dynamics.HybridInclusion.ofDeterministic`,
  `Dynamics.HybridInclusion.IsSolution`, `Dynamics.HybridInclusion.IsCompleteSolution`,
  `Dynamics.HybridInclusion.IsForwardInvariant`: set-valued and deterministic hybrid inclusions,
  hybrid solutions, complete solutions, and forward-invariant sets.
- `Dynamics.HybridInclusion.isCompleteSolution_pureFlowArc_ofDeterministic`,
  `Dynamics.HybridInclusion.isCompleteSolution_pureFlowArc_flowOfLipschitz`,
  `Dynamics.HybridInclusion.isCompleteSolution_pureFlowArc_flowOfLipschitz_univ`,
  `Dynamics.HybridInclusion.isCompleteSolution_pureJumpArc_iterate`,
  `Dynamics.HybridInclusion.isForwardInvariant_of_step`,
  `Dynamics.HybridInclusion.isForwardInvariant_Ici_of_nonneg`: embeddings of autonomous ODEs,
  `TauCeti.flowOfLipschitz` orbits, discrete iterations, and step/barrier forward invariance.
- `Dynamics.bouncingBallInclusion`, `Dynamics.bouncingBallSchedule`, `Dynamics.bouncingBallArc`,
  `Dynamics.zenoTime_bouncingBallSchedule`, `Dynamics.isCompleteSolution_bouncingBall`,
  `Dynamics.tendsto_bouncingBallArc_impact`, `Dynamics.bouncingBall_zeno_trajectory`,
  `Dynamics.HybridInclusion.not_isCompleteSolution_empty`,
  `Dynamics.isSolution_and_not_isCompleteSolution_bouncingBallInclusion_compact`,
  `Dynamics.not_isCompleteSolution_bouncingBallInclusion_compact`: inelastic bouncing-ball hybrid
  system, Zeno schedule, closed-form complete hybrid solution, asymptotic rest convergence, and
  negative completeness witnesses.
-/

section

open scoped NNReal

namespace Dynamics

open PaperLib.Dynamics

/-! ### Hybrid arcs and structural operations -/

section HybridArc

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A pair `(E, φ)` with `E : Set (ℝ × ℕ)` and `φ : ℝ × ℕ → X` is a *hybrid arc* in a topological
space `X` if `E` is a hybrid time domain and, for every jump epoch `j : ℕ`, the slice trajectory
`t ↦ φ (t, j)` is continuous on `hybridTimeSlice E j`. -/
def IsHybridArc (E : Set (ℝ × ℕ)) (φ : ℝ × ℕ → X) : Prop :=
  IsHybridTimeDomain E ∧ ∀ j : ℕ, ContinuousOn (fun t ↦ φ (t, j)) (hybridTimeSlice E j)

lemma isHybridArc_def (E : Set (ℝ × ℕ)) (φ : ℝ × ℕ → X) :
    IsHybridArc E φ =
      (IsHybridTimeDomain E ∧ ∀ j : ℕ, ContinuousOn (fun t ↦ φ (t, j)) (hybridTimeSlice E j)) := rfl

@[simp, grind =] lemma isHybridArc_iff {E : Set (ℝ × ℕ)} {φ : ℝ × ℕ → X} :
    IsHybridArc E φ ↔
      IsHybridTimeDomain E ∧ ∀ j : ℕ, ContinuousOn (fun t ↦ φ (t, j)) (hybridTimeSlice E j) :=
  Iff.rfl

/-- The underlying subset `E` of any hybrid arc `(E, φ)` is a hybrid time domain. -/
lemma IsHybridArc.isHybridTimeDomain {E : Set (ℝ × ℕ)} {φ : ℝ × ℕ → X} (h : IsHybridArc E φ) :
    IsHybridTimeDomain E := h.1

/-- For every jump epoch `j`, a hybrid arc `(E, φ)` is continuous on `hybridTimeSlice E j`. -/
lemma IsHybridArc.continuousOn_slice {E : Set (ℝ × ℕ)} {φ : ℝ × ℕ → X} (h : IsHybridArc E φ)
    (j : ℕ) : ContinuousOn (fun t ↦ φ (t, j)) (hybridTimeSlice E j) := h.2 j

/-- `IsHybridArc E φ` depends only on the values of `φ` on `E`. -/
lemma IsHybridArc.congr_on {E : Set (ℝ × ℕ)} {φ ψ : ℝ × ℕ → X} (h : IsHybridArc E φ)
    (heq : ∀ ⦃p : ℝ × ℕ⦄, p ∈ E → φ p = ψ p) : IsHybridArc E ψ :=
  ⟨h.isHybridTimeDomain, fun j ↦ (h.continuousOn_slice j).congr fun _ ht ↦
    (heq (mem_hybridTimeSlice_iff.mp ht)).symm⟩

/-- A hybrid arc `(E, φ)` in `X` is *complete* if its underlying hybrid time domain `E` is
complete. -/
def IsCompleteHybridArc (E : Set (ℝ × ℕ)) (φ : ℝ × ℕ → X) : Prop :=
  IsHybridArc E φ ∧ IsCompleteHybridTimeDomain E

lemma isCompleteHybridArc_def (E : Set (ℝ × ℕ)) (φ : ℝ × ℕ → X) :
    IsCompleteHybridArc E φ = (IsHybridArc E φ ∧ IsCompleteHybridTimeDomain E) := rfl

@[simp, grind =] lemma isCompleteHybridArc_iff {E : Set (ℝ × ℕ)} {φ : ℝ × ℕ → X} :
    IsCompleteHybridArc E φ ↔ IsHybridArc E φ ∧ IsCompleteHybridTimeDomain E := Iff.rfl

/-- Every complete hybrid arc is a hybrid arc. -/
lemma IsCompleteHybridArc.isHybridArc {E : Set (ℝ × ℕ)} {φ : ℝ × ℕ → X}
    (h : IsCompleteHybridArc E φ) : IsHybridArc E φ := h.1

/-- The time domain of a complete hybrid arc is a complete hybrid time domain. -/
lemma IsCompleteHybridArc.isCompleteHybridTimeDomain {E : Set (ℝ × ℕ)} {φ : ℝ × ℕ → X}
    (h : IsCompleteHybridArc E φ) : IsCompleteHybridTimeDomain E := h.2

/-- Every complete hybrid arc is defined at the initial hybrid instant `(0, 0)`. -/
lemma IsCompleteHybridArc.zero_mem {E : Set (ℝ × ℕ)} {φ : ℝ × ℕ → X}
    (h : IsCompleteHybridArc E φ) : (0, 0) ∈ E := h.isCompleteHybridTimeDomain.zero_mem

/-- Compact-interval continuity of a hybrid arc on any closed sub-interval `[a, b]` contained in
`hybridTimeSlice E j`. -/
lemma IsHybridArc.continuousOn_Icc {E : Set (ℝ × ℕ)} {φ : ℝ × ℕ → X} (h : IsHybridArc E φ)
    {j : ℕ} {a b : ℝ} (hsub : Set.Icc a b ⊆ hybridTimeSlice E j) :
    ContinuousOn (fun t ↦ φ (t, j)) (Set.Icc a b) := (h.continuousOn_slice j).mono hsub

/-- If `(a, j)` and `(b, j)` belong to the domain `E` of a hybrid arc `φ`, then `t ↦ φ (t, j)` is
continuous on `[a, b]`. -/
lemma IsHybridArc.continuousOn_Icc_of_mem {E : Set (ℝ × ℕ)} {φ : ℝ × ℕ → X} (h : IsHybridArc E φ)
    {j : ℕ} {a b : ℝ} (ha : (a, j) ∈ E) (hb : (b, j) ∈ E) :
    ContinuousOn (fun t ↦ φ (t, j)) (Set.Icc a b) :=
  h.continuousOn_Icc (h.isHybridTimeDomain.Icc_subset_hybridTimeSlice ha hb)

/-- Post-composing a hybrid arc `(E, φ)` with a continuous map `g : X → Y` yields a hybrid arc
`(E, g ∘ φ)` in `Y`. -/
lemma IsHybridArc.comp_continuous {E : Set (ℝ × ℕ)} {φ : ℝ × ℕ → X} (h : IsHybridArc E φ)
    {g : X → Y} (hg : Continuous g) : IsHybridArc E (g ∘ φ) :=
  ⟨h.isHybridTimeDomain, fun j ↦ hg.comp_continuousOn (h.continuousOn_slice j)⟩

/-- Post-composing a complete hybrid arc with a continuous map preserves completeness. -/
lemma IsCompleteHybridArc.comp_continuous {E : Set (ℝ × ℕ)} {φ : ℝ × ℕ → X}
    (h : IsCompleteHybridArc E φ) {g : X → Y} (hg : Continuous g) :
    IsCompleteHybridArc E (g ∘ φ) :=
  ⟨h.isHybridArc.comp_continuous hg, h.isCompleteHybridTimeDomain⟩

/-- Pairing two hybrid arcs `(E, φ₁)` and `(E, φ₂)` over a common hybrid time domain `E` yields a
hybrid arc in `X × Y`. -/
lemma IsHybridArc.prodMk {E : Set (ℝ × ℕ)} {φ₁ : ℝ × ℕ → X} {φ₂ : ℝ × ℕ → Y}
    (h₁ : IsHybridArc E φ₁) (h₂ : IsHybridArc E φ₂) : IsHybridArc E (fun p ↦ (φ₁ p, φ₂ p)) :=
  ⟨h₁.isHybridTimeDomain, fun j ↦ (h₁.continuousOn_slice j).prodMk (h₂.continuousOn_slice j)⟩

/-- Pairing a complete hybrid arc `(E, φ₁)` with a hybrid arc `(E, φ₂)` over the same time domain
`E` yields a complete hybrid arc in `X × Y`. -/
lemma IsCompleteHybridArc.prodMk {E : Set (ℝ × ℕ)} {φ₁ : ℝ × ℕ → X} {φ₂ : ℝ × ℕ → Y}
    (h₁ : IsCompleteHybridArc E φ₁) (h₂ : IsHybridArc E φ₂) :
    IsCompleteHybridArc E (fun p ↦ (φ₁ p, φ₂ p)) :=
  ⟨h₁.isHybridArc.prodMk h₂, h₁.isCompleteHybridTimeDomain⟩

/-- Any map over the empty hybrid time domain `∅` is vacuously a hybrid arc. -/
@[simp high] lemma isHybridArc_empty (φ : ℝ × ℕ → X) : IsHybridArc ∅ φ :=
  ⟨isHybridTimeDomain_empty, fun j ↦ by simp⟩

/-- No map over the empty hybrid time domain `∅` is a complete hybrid arc. -/
lemma not_isCompleteHybridArc_empty (φ : ℝ × ℕ → X) : ¬ IsCompleteHybridArc ∅ φ :=
  fun h ↦ not_isCompleteHybridTimeDomain_empty h.isCompleteHybridTimeDomain

/-- Any constant map `p ↦ x` over a hybrid time domain `E` is a hybrid arc. -/
lemma IsHybridTimeDomain.isHybridArc_const {E : Set (ℝ × ℕ)} (hE : IsHybridTimeDomain E) (x : X) :
    IsHybridArc E (fun _ ↦ x) := ⟨hE, fun _ ↦ continuousOn_const⟩

/-- Any constant map `p ↦ x` over a complete hybrid time domain `E` is a complete hybrid arc. -/
lemma IsCompleteHybridTimeDomain.isCompleteHybridArc_const {E : Set (ℝ × ℕ)}
    (hE : IsCompleteHybridTimeDomain E) (x : X) : IsCompleteHybridArc E (fun _ ↦ x) :=
  ⟨Dynamics.IsHybridTimeDomain.isHybridArc_const hE.isHybridTimeDomain x, hE⟩

end HybridArc

section PureArcs

/-- Embeds a continuous-time trajectory `ξ : ℝ → X` as a map `(t, j) ↦ ξ t` on `ℝ × ℕ`. -/
def pureFlowArc {X : Type*} (ξ : ℝ → X) (p : ℝ × ℕ) : X := ξ p.1

@[simp, grind =] lemma pureFlowArc_apply {X : Type*} (ξ : ℝ → X) (p : ℝ × ℕ) :
    pureFlowArc ξ p = ξ p.1 := rfl

/-- Embeds a discrete-time sequence `u : ℕ → X` as a map `(t, j) ↦ u j` on `ℝ × ℕ`. -/
def pureJumpArc {X : Type*} (u : ℕ → X) (p : ℝ × ℕ) : X := u p.2

@[simp, grind =] lemma pureJumpArc_apply {X : Type*} (u : ℕ → X) (p : ℝ × ℕ) :
    pureJumpArc u p = u p.2 := rfl

variable {X : Type*} [TopologicalSpace X]

/-- If `ξ : ℝ → X` is continuous on `[0, ∞)`, then `pureFlowArc ξ` is a hybrid arc over
`pureFlowTimeDomain`. -/
lemma isHybridArc_pureFlowArc {ξ : ℝ → X} (hξ : ContinuousOn ξ (Set.Ici 0)) :
    IsHybridArc pureFlowTimeDomain (pureFlowArc ξ) := by
  refine ⟨isHybridTimeDomain_pureFlowTimeDomain, fun j ↦ ?_⟩
  rw [hybridTimeSlice_pureFlowTimeDomain]
  split_ifs
  · exact hξ
  · exact continuousOn_empty _

/-- If `ξ : ℝ → X` is continuous on `[0, ∞)`, then `pureFlowArc ξ` is a complete hybrid arc over
`pureFlowTimeDomain`. -/
lemma isCompleteHybridArc_pureFlowArc {ξ : ℝ → X} (hξ : ContinuousOn ξ (Set.Ici 0)) :
    IsCompleteHybridArc pureFlowTimeDomain (pureFlowArc ξ) :=
  ⟨isHybridArc_pureFlowArc hξ, isCompleteHybridTimeDomain_pureFlowTimeDomain⟩

/-- For any sequence `u : ℕ → X`, `pureJumpArc u` is a hybrid arc over `pureJumpTimeDomain`. -/
lemma isHybridArc_pureJumpArc (u : ℕ → X) : IsHybridArc pureJumpTimeDomain (pureJumpArc u) :=
  ⟨isHybridTimeDomain_pureJumpTimeDomain, fun _ ↦ by
    simp only [pureJumpArc_apply]; exact continuousOn_const⟩

/-- For any sequence `u : ℕ → X`, `pureJumpArc u` is a complete hybrid arc over
`pureJumpTimeDomain`. -/
lemma isCompleteHybridArc_pureJumpArc (u : ℕ → X) :
    IsCompleteHybridArc pureJumpTimeDomain (pureJumpArc u) :=
  ⟨isHybridArc_pureJumpArc u, isCompleteHybridTimeDomain_pureJumpTimeDomain⟩

end PureArcs

section DiscontinuousCandidate

/-- Step candidate `(t, j) ↦ 0` for `t < 1` and `1` for `t ≥ 1`, exhibiting an unindexed
intra-slice jump discontinuity on `pureFlowTimeDomain`. -/
noncomputable def stepDiscontinuousCandidate (p : ℝ × ℕ) : ℝ := if p.1 < 1 then 0 else 1

lemma stepDiscontinuousCandidate_def (p : ℝ × ℕ) :
    stepDiscontinuousCandidate p = if p.1 < 1 then 0 else 1 := rfl

/-- Before `t = 1`, `stepDiscontinuousCandidate` evaluates to `0`. -/
lemma stepDiscontinuousCandidate_of_lt {p : ℝ × ℕ} (hp : p.1 < 1) :
    stepDiscontinuousCandidate p = 0 := by simp [stepDiscontinuousCandidate_def, hp]

/-- From `t = 1` onward, `stepDiscontinuousCandidate` evaluates to `1`. -/
lemma stepDiscontinuousCandidate_of_ge {p : ℝ × ℕ} (hp : 1 ≤ p.1) :
    stepDiscontinuousCandidate p = 1 := by simp [stepDiscontinuousCandidate_def, not_lt.mpr hp]

/-- Negative witness: `stepDiscontinuousCandidate` is not a hybrid arc over `pureFlowTimeDomain`
because its `0`-th slice jumps at `t = 1 ∈ [0, ∞)`. -/
theorem not_isHybridArc_stepDiscontinuousCandidate :
    ¬ IsHybridArc pureFlowTimeDomain stepDiscontinuousCandidate := by
  intro h
  have h0 : ContinuousOn (fun t ↦ stepDiscontinuousCandidate (t, 0)) (Set.Ici 0) := by
    simpa using h.continuousOn_slice 0
  have hc : ContinuousWithinAt (fun t ↦ stepDiscontinuousCandidate (t, 0)) (Set.Ici 0) 1 :=
    h0 1 (by norm_num)
  rw [Metric.continuousWithinAt_iff] at hc
  obtain ⟨δ, hδ, hball⟩ := hc (1 / 2) (by norm_num)
  set x : ℝ := max 0 (1 - δ / 2)
  have hx_mem : x ∈ Set.Ici (0 : ℝ) := le_max_left 0 (1 - δ / 2)
  have hx_lt : x < 1 := max_lt (by norm_num) (by linarith)
  have hx_dist : dist x 1 < δ := by
    rw [Real.dist_eq, abs_lt]
    have hlo : 1 - δ / 2 ≤ x := le_max_right 0 (1 - δ / 2)
    exact ⟨by linarith, by linarith⟩
  have hval := hball hx_mem hx_dist
  rw [stepDiscontinuousCandidate_of_lt hx_lt,
    stepDiscontinuousCandidate_of_ge (le_refl (1 : ℝ)), Real.dist_eq] at hval
  norm_num at hval

/-- There exists a real-valued trajectory over `pureFlowTimeDomain` that fails to be a hybrid arc.
-/
theorem exists_not_isHybridArc_pureFlowTimeDomain :
    ∃ φ : ℝ × ℕ → ℝ, ¬ IsHybridArc pureFlowTimeDomain φ :=
  ⟨stepDiscontinuousCandidate, not_isHybridArc_stepDiscontinuousCandidate⟩

end DiscontinuousCandidate

/-! ### Hybrid inclusions, deterministic hybrid systems, solutions, and forward invariance -/

section HybridInclusionDefs

/-- A *hybrid inclusion* `H = (C, F, D, G)` on a state space `E`, consisting of a flow set
`flowSet : Set E`, a set-valued flow map `flowMap : E → Set E`, a jump set `jumpSet : Set E`, and a
set-valued jump map `jumpMap : E → Set E`. -/
@[ext]
structure HybridInclusion (E : Type*) where
  /-- Region `C ⊆ E` in which continuous-time evolution is permitted. -/
  flowSet : Set E
  /-- Set-valued vector field `F : E → Set E` governing interior slice derivatives. -/
  flowMap : E → Set E
  /-- Guard / jump region `D ⊆ E` from which instantaneous discrete jumps are permitted. -/
  jumpSet : Set E
  /-- Set-valued reset map `G : E → Set E` governing state updates across discrete jumps. -/
  jumpMap : E → Set E

@[simp] lemma HybridInclusion.mk_flowSet {E : Type*} (C : Set E) (F : E → Set E) (D : Set E)
    (G : E → Set E) : (HybridInclusion.mk C F D G).flowSet = C := rfl

@[simp] lemma HybridInclusion.mk_flowMap {E : Type*} (C : Set E) (F : E → Set E) (D : Set E)
    (G : E → Set E) (x : E) : (HybridInclusion.mk C F D G).flowMap x = F x := rfl

@[simp] lemma HybridInclusion.mk_jumpSet {E : Type*} (C : Set E) (F : E → Set E) (D : Set E)
    (G : E → Set E) : (HybridInclusion.mk C F D G).jumpSet = D := rfl

@[simp] lemma HybridInclusion.mk_jumpMap {E : Type*} (C : Set E) (F : E → Set E) (D : Set E)
    (G : E → Set E) (x : E) : (HybridInclusion.mk C F D G).jumpMap x = G x := rfl

end HybridInclusionDefs

namespace HybridInclusion

section Deterministic

variable {E : Type*}

/-- Constructs the deterministic hybrid inclusion `(C, {f(·)}, D, {g(·)})` associated with flow set
`C`, single-valued vector field `f : E → E`, jump set `D`, and single-valued reset map
`g : E → E`. -/
def ofDeterministic (C : Set E) (f : E → E) (D : Set E) (g : E → E) : HybridInclusion E :=
  ⟨C, fun x ↦ {f x}, D, fun x ↦ {g x}⟩

lemma ofDeterministic_def (C : Set E) (f : E → E) (D : Set E) (g : E → E) :
    ofDeterministic C f D g = HybridInclusion.mk C (fun x ↦ {f x}) D (fun x ↦ {g x}) := rfl

@[simp, grind =] lemma ofDeterministic_flowSet (C : Set E) (f : E → E) (D : Set E) (g : E → E) :
    (ofDeterministic C f D g).flowSet = C := rfl

@[simp, grind =] lemma ofDeterministic_flowMap (C : Set E) (f : E → E) (D : Set E) (g : E → E)
    (x : E) : (ofDeterministic C f D g).flowMap x = {f x} := rfl

@[simp, grind =] lemma ofDeterministic_jumpSet (C : Set E) (f : E → E) (D : Set E) (g : E → E) :
    (ofDeterministic C f D g).jumpSet = D := rfl

@[simp, grind =] lemma ofDeterministic_jumpMap (C : Set E) (f : E → E) (D : Set E) (g : E → E)
    (x : E) : (ofDeterministic C f D g).jumpMap x = {g x} := rfl

end Deterministic

section Solutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma nontrivial_of_mem_interior_real {S : Set ℝ} {t : ℝ} (ht : t ∈ interior S) :
    S.Nontrivial := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht)
  refine ⟨t, interior_subset ht, t + ε / 2, hball ?_, by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
  linarith

/-- A pair `(E_dom, φ)` is a *hybrid solution* to a hybrid inclusion `H` on a real normed vector
space `E` if `(E_dom, φ)` is a hybrid arc in `E`, satisfies `φ (t, j) ∈ H.flowSet` and
`(s ↦ φ (s, j))'(t) ∈ H.flowMap (φ (t, j))` on the interior of every nontrivial slice of `E_dom`,
and satisfies `φ (t, j) ∈ H.jumpSet` and `φ (t, j + 1) ∈ H.jumpMap (φ (t, j))` across every
discrete jump `(t, j) → (t, j + 1)` in `E_dom`. -/
def IsSolution (H : HybridInclusion E) (E_dom : Set (ℝ × ℕ)) (φ : ℝ × ℕ → E) : Prop :=
  IsHybridArc E_dom φ ∧
    (∀ j : ℕ, (hybridTimeSlice E_dom j).Nontrivial →
      ∀ t ∈ interior (hybridTimeSlice E_dom j),
        φ (t, j) ∈ H.flowSet ∧
          ∃ v ∈ H.flowMap (φ (t, j)), HasDerivAt (fun s ↦ φ (s, j)) v t) ∧
    ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → (t, j + 1) ∈ E_dom →
      φ (t, j) ∈ H.jumpSet ∧ φ (t, j + 1) ∈ H.jumpMap (φ (t, j))

lemma isSolution_def (H : HybridInclusion E) (E_dom : Set (ℝ × ℕ)) (φ : ℝ × ℕ → E) :
    H.IsSolution E_dom φ =
      (IsHybridArc E_dom φ ∧
        (∀ j : ℕ, (hybridTimeSlice E_dom j).Nontrivial →
          ∀ t ∈ interior (hybridTimeSlice E_dom j),
            φ (t, j) ∈ H.flowSet ∧
              ∃ v ∈ H.flowMap (φ (t, j)), HasDerivAt (fun s ↦ φ (s, j)) v t) ∧
        ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → (t, j + 1) ∈ E_dom →
          φ (t, j) ∈ H.jumpSet ∧ φ (t, j + 1) ∈ H.jumpMap (φ (t, j))) := rfl

@[simp, grind =] lemma isSolution_iff {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} :
    H.IsSolution E_dom φ ↔
      IsHybridArc E_dom φ ∧
        (∀ j : ℕ, (hybridTimeSlice E_dom j).Nontrivial →
          ∀ t ∈ interior (hybridTimeSlice E_dom j),
            φ (t, j) ∈ H.flowSet ∧
              ∃ v ∈ H.flowMap (φ (t, j)), HasDerivAt (fun s ↦ φ (s, j)) v t) ∧
        ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → (t, j + 1) ∈ E_dom →
          φ (t, j) ∈ H.jumpSet ∧ φ (t, j + 1) ∈ H.jumpMap (φ (t, j)) := Iff.rfl

/-- Every hybrid solution is a hybrid arc. -/
lemma IsSolution.isHybridArc {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E}
    (h : H.IsSolution E_dom φ) : IsHybridArc E_dom φ := h.1

/-- The time domain of every hybrid solution is a hybrid time domain. -/
lemma IsSolution.isHybridTimeDomain {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E}
    (h : H.IsSolution E_dom φ) : IsHybridTimeDomain E_dom := h.1.isHybridTimeDomain

/-- At every interior point `t` of the `j`-th slice of `E_dom`, a hybrid solution `φ` lies in
`H.flowSet`. -/
lemma IsSolution.mem_flowSet {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E}
    (h : H.IsSolution E_dom φ) {j : ℕ} {t : ℝ} (ht : t ∈ interior (hybridTimeSlice E_dom j)) :
    φ (t, j) ∈ H.flowSet := (h.2.1 j (nontrivial_of_mem_interior_real ht) t ht).1

/-- At every interior point `t` of the `j`-th slice of `E_dom`, the slice trajectory `s ↦ φ (s, j)`
of a hybrid solution `φ` admits a derivative belonging to `H.flowMap (φ (t, j))`. -/
lemma IsSolution.exists_hasDerivAt {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E}
    (h : H.IsSolution E_dom φ) {j : ℕ} {t : ℝ} (ht : t ∈ interior (hybridTimeSlice E_dom j)) :
    ∃ v ∈ H.flowMap (φ (t, j)), HasDerivAt (fun s ↦ φ (s, j)) v t :=
  (h.2.1 j (nontrivial_of_mem_interior_real ht) t ht).2

/-- Whenever `(t, j)` and `(t, j + 1)` belong to `E_dom`, the pre-jump state `φ (t, j)` of a hybrid
solution belongs to `H.jumpSet`. -/
lemma IsSolution.mem_jumpSet {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E}
    (h : H.IsSolution E_dom φ) {t : ℝ} {j : ℕ} (htj : (t, j) ∈ E_dom)
    (htj1 : (t, j + 1) ∈ E_dom) : φ (t, j) ∈ H.jumpSet := (h.2.2 htj htj1).1

/-- Whenever `(t, j)` and `(t, j + 1)` belong to `E_dom`, the post-jump state `φ (t, j + 1)` of a
hybrid solution belongs to `H.jumpMap (φ (t, j))`. -/
lemma IsSolution.mem_jumpMap {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E}
    (h : H.IsSolution E_dom φ) {t : ℝ} {j : ℕ} (htj : (t, j) ∈ E_dom)
    (htj1 : (t, j + 1) ∈ E_dom) : φ (t, j + 1) ∈ H.jumpMap (φ (t, j)) := (h.2.2 htj htj1).2

/-- Any trajectory over the empty hybrid time domain `∅` is vacuously a hybrid solution. -/
@[simp high] lemma isSolution_empty (H : HybridInclusion E) (φ : ℝ × ℕ → E) : H.IsSolution ∅ φ :=
  ⟨isHybridArc_empty φ, fun _ _ _ ht ↦ by simp at ht, fun _ _ hp ↦ hp.elim⟩

/-- Characterization of `IsSolution` for a deterministic hybrid system `ofDeterministic C f D g`. -/
@[simp high] lemma isSolution_ofDeterministic_iff {C : Set E} {f : E → E} {D : Set E} {g : E → E}
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} :
    (ofDeterministic C f D g).IsSolution E_dom φ ↔
      IsHybridArc E_dom φ ∧
        (∀ j : ℕ, (hybridTimeSlice E_dom j).Nontrivial →
          ∀ t ∈ interior (hybridTimeSlice E_dom j),
            φ (t, j) ∈ C ∧ HasDerivAt (fun s ↦ φ (s, j)) (f (φ (t, j))) t) ∧
        ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → (t, j + 1) ∈ E_dom →
          φ (t, j) ∈ D ∧ φ (t, j + 1) = g (φ (t, j)) := by
  simp [isSolution_iff]

/-- A hybrid solution `(E_dom, φ)` to `H` is *complete* if its hybrid time domain `E_dom` is
complete. -/
def IsCompleteSolution (H : HybridInclusion E) (E_dom : Set (ℝ × ℕ)) (φ : ℝ × ℕ → E) : Prop :=
  H.IsSolution E_dom φ ∧ IsCompleteHybridTimeDomain E_dom

lemma isCompleteSolution_def (H : HybridInclusion E) (E_dom : Set (ℝ × ℕ)) (φ : ℝ × ℕ → E) :
    H.IsCompleteSolution E_dom φ = (H.IsSolution E_dom φ ∧ IsCompleteHybridTimeDomain E_dom) := rfl

@[simp, grind =] lemma isCompleteSolution_iff {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} :
    H.IsCompleteSolution E_dom φ ↔ H.IsSolution E_dom φ ∧ IsCompleteHybridTimeDomain E_dom :=
  Iff.rfl

/-- Every complete hybrid solution is a hybrid solution. -/
lemma IsCompleteSolution.isSolution {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E}
    (h : H.IsCompleteSolution E_dom φ) : H.IsSolution E_dom φ := h.1

/-- The time domain of every complete hybrid solution is complete. -/
lemma IsCompleteSolution.isCompleteHybridTimeDomain {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} (h : H.IsCompleteSolution E_dom φ) : IsCompleteHybridTimeDomain E_dom := h.2

/-- Every complete hybrid solution is a complete hybrid arc. -/
lemma IsCompleteSolution.isCompleteHybridArc {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} (h : H.IsCompleteSolution E_dom φ) : IsCompleteHybridArc E_dom φ :=
  ⟨h.isSolution.isHybridArc, h.isCompleteHybridTimeDomain⟩

/-- No trajectory over the empty hybrid time domain `∅` is a complete hybrid solution. -/
lemma not_isCompleteSolution_empty (H : HybridInclusion E) (φ : ℝ × ℕ → E) :
    ¬ H.IsCompleteSolution ∅ φ :=
  fun h ↦ not_isCompleteHybridTimeDomain_empty h.isCompleteHybridTimeDomain

/-- A subset `K ⊆ E` is *forward invariant* for `H` if every hybrid solution `(E_dom, φ)` of `H`
starting in `K` at `(0, 0) ∈ E_dom` remains in `K` at all hybrid instants `p ∈ E_dom`. -/
def IsForwardInvariant (H : HybridInclusion E) (K : Set E) : Prop :=
  ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
    (0, 0) ∈ E_dom → φ (0, 0) ∈ K → ∀ ⦃p : ℝ × ℕ⦄, p ∈ E_dom → φ p ∈ K

lemma isForwardInvariant_def (H : HybridInclusion E) (K : Set E) :
    H.IsForwardInvariant K =
      (∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
        (0, 0) ∈ E_dom → φ (0, 0) ∈ K → ∀ ⦃p : ℝ × ℕ⦄, p ∈ E_dom → φ p ∈ K) := rfl

@[simp, grind =] lemma isForwardInvariant_iff {H : HybridInclusion E} {K : Set E} :
    H.IsForwardInvariant K ↔
      ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
        (0, 0) ∈ E_dom → φ (0, 0) ∈ K → ∀ ⦃p : ℝ × ℕ⦄, p ∈ E_dom → φ p ∈ K := Iff.rfl

/-- Forward-invariant set membership along any hybrid solution starting in `K`. -/
lemma IsForwardInvariant.mem_of_isSolution {H : HybridInclusion E} {K : Set E}
    (hK : H.IsForwardInvariant K) {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E}
    (hsol : H.IsSolution E_dom φ) (h0 : (0, 0) ∈ E_dom) (hinit : φ (0, 0) ∈ K) {p : ℝ × ℕ}
    (hp : p ∈ E_dom) : φ p ∈ K := hK hsol h0 hinit hp

/-- The empty set `∅` is vacuously forward invariant for every hybrid inclusion `H`. -/
@[simp high] lemma isForwardInvariant_empty (H : HybridInclusion E) : H.IsForwardInvariant ∅ :=
  fun _ _ _ _ hinit _ _ ↦ hinit.elim

/-- The ambient space `Set.univ` is forward invariant for every hybrid inclusion `H`. -/
@[simp high] lemma isForwardInvariant_univ (H : HybridInclusion E) :
    H.IsForwardInvariant Set.univ :=
  fun _ _ _ _ _ _ _ ↦ Set.mem_univ _

/-- Binary intersections of forward-invariant sets are forward invariant. -/
lemma IsForwardInvariant.inter {H : HybridInclusion E} {K₁ K₂ : Set E}
    (h₁ : H.IsForwardInvariant K₁) (h₂ : H.IsForwardInvariant K₂) :
    H.IsForwardInvariant (K₁ ∩ K₂) :=
  fun _ _ hsol h0 hinit _ hp ↦ ⟨h₁ hsol h0 hinit.1 hp, h₂ hsol h0 hinit.2 hp⟩

/-- Arbitrary set-system intersections of forward-invariant sets are forward invariant. -/
lemma isForwardInvariant_sInter {H : HybridInclusion E} {S : Set (Set E)}
    (hS : ∀ K ∈ S, H.IsForwardInvariant K) : H.IsForwardInvariant (⋂₀ S) :=
  fun _ _ hsol h0 hinit _ hp K hKS ↦ hS K hKS hsol h0 (hinit K hKS) hp

/-- Arbitrary indexed intersections of forward-invariant sets are forward invariant. -/
lemma isForwardInvariant_iInter {ι : Type*} {H : HybridInclusion E} {K : ι → Set E}
    (hK : ∀ i, H.IsForwardInvariant (K i)) : H.IsForwardInvariant (⋂ i, K i) :=
  fun _ _ hsol h0 hinit _ hp ↦ Set.mem_iInter.mpr fun i ↦
    hK i hsol h0 (Set.mem_iInter.mp hinit i) hp

end Solutions

/-! ### Embeddings of autonomous flows, Lipschitz ODEs, discrete iterations, and invariance -/

section Embeddings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Embeds a continuous trajectory `ξ : ℝ → E` satisfying `ξ t ∈ H.flowSet` and
`ξ'(t) ∈ H.flowMap (ξ t)` for all `t > 0` as a hybrid solution of `H` over `pureFlowTimeDomain`. -/
theorem isSolution_pureFlowArc {H : HybridInclusion E} {ξ : ℝ → E}
    (hξ_cont : ContinuousOn ξ (Set.Ici 0))
    (hξ_flow : ∀ t > 0, ξ t ∈ H.flowSet ∧ ∃ v ∈ H.flowMap (ξ t), HasDerivAt ξ v t) :
    H.IsSolution pureFlowTimeDomain (pureFlowArc ξ) := by
  refine ⟨isHybridArc_pureFlowArc hξ_cont, fun j _ t ht ↦ ?_, fun _ j _ htj1 ↦ ?_⟩
  · rw [hybridTimeSlice_pureFlowTimeDomain] at ht
    split_ifs at ht
    · rw [interior_Ici] at ht; exact hξ_flow t ht
    · simp at ht
  · exact absurd (mem_pureFlowTimeDomain_iff.mp htj1).2 (Nat.succ_ne_zero j)

/-- Embeds a continuous trajectory `ξ : ℝ → E` satisfying `ξ t ∈ H.flowSet` and
`ξ'(t) ∈ H.flowMap (ξ t)` for all `t > 0` as a complete hybrid solution of `H` over
`pureFlowTimeDomain`. -/
theorem isCompleteSolution_pureFlowArc {H : HybridInclusion E} {ξ : ℝ → E}
    (hξ_cont : ContinuousOn ξ (Set.Ici 0))
    (hξ_flow : ∀ t > 0, ξ t ∈ H.flowSet ∧ ∃ v ∈ H.flowMap (ξ t), HasDerivAt ξ v t) :
    H.IsCompleteSolution pureFlowTimeDomain (pureFlowArc ξ) :=
  ⟨isSolution_pureFlowArc hξ_cont hξ_flow, isCompleteHybridTimeDomain_pureFlowTimeDomain⟩

/-- Pure-flow embedding of an autonomous differential equation solution `ξ' = f(ξ)` on `(0, ∞)` as
a hybrid solution of `ofDeterministic C f D g`. -/
theorem isSolution_pureFlowArc_ofDeterministic {C D : Set E} {f g : E → E} {ξ : ℝ → E}
    (hξ_cont : ContinuousOn ξ (Set.Ici 0))
    (hξ_flow : ∀ t > 0, ξ t ∈ C ∧ HasDerivAt ξ (f (ξ t)) t) :
    (ofDeterministic C f D g).IsSolution pureFlowTimeDomain (pureFlowArc ξ) :=
  isSolution_pureFlowArc hξ_cont fun t ht ↦ ⟨(hξ_flow t ht).1, f (ξ t), rfl, (hξ_flow t ht).2⟩

/-- Pure-flow embedding of an autonomous differential equation solution `ξ' = f(ξ)` on `(0, ∞)` as
a complete hybrid solution of `ofDeterministic C f D g`. -/
theorem isCompleteSolution_pureFlowArc_ofDeterministic {C D : Set E} {f g : E → E} {ξ : ℝ → E}
    (hξ_cont : ContinuousOn ξ (Set.Ici 0))
    (hξ_flow : ∀ t > 0, ξ t ∈ C ∧ HasDerivAt ξ (f (ξ t)) t) :
    (ofDeterministic C f D g).IsCompleteSolution pureFlowTimeDomain (pureFlowArc ξ) :=
  ⟨isSolution_pureFlowArc_ofDeterministic hξ_cont hξ_flow,
    isCompleteHybridTimeDomain_pureFlowTimeDomain⟩

/-- Embeds any sequence `u : ℕ → E` satisfying `u j ∈ H.jumpSet` and `u (j + 1) ∈ H.jumpMap (u j)`
as a hybrid solution of `H` over `pureJumpTimeDomain`. -/
theorem isSolution_pureJumpArc {H : HybridInclusion E} {u : ℕ → E}
    (hu : ∀ j : ℕ, u j ∈ H.jumpSet ∧ u (j + 1) ∈ H.jumpMap (u j)) :
    H.IsSolution pureJumpTimeDomain (pureJumpArc u) := by
  refine ⟨isHybridArc_pureJumpArc u, fun j hj ↦ ?_, fun _ j _ _ ↦ hu j⟩
  rw [hybridTimeSlice_pureJumpTimeDomain] at hj
  exact (Set.not_nontrivial_singleton hj).elim

/-- Embeds any sequence `u : ℕ → E` satisfying `u j ∈ H.jumpSet` and `u (j + 1) ∈ H.jumpMap (u j)`
as a complete hybrid solution of `H` over `pureJumpTimeDomain`. -/
theorem isCompleteSolution_pureJumpArc {H : HybridInclusion E} {u : ℕ → E}
    (hu : ∀ j : ℕ, u j ∈ H.jumpSet ∧ u (j + 1) ∈ H.jumpMap (u j)) :
    H.IsCompleteSolution pureJumpTimeDomain (pureJumpArc u) :=
  ⟨isSolution_pureJumpArc hu, isCompleteHybridTimeDomain_pureJumpTimeDomain⟩

/-- Pure-jump embedding of discrete dynamical iterations `j ↦ g^[j] x₀` staying inside `D` as a
complete hybrid solution of `ofDeterministic C f D g` over `pureJumpTimeDomain`. -/
theorem isCompleteSolution_pureJumpArc_iterate (C : Set E) (f : E → E) {D : Set E} {g : E → E}
    {x₀ : E} (hD : ∀ j : ℕ, g^[j] x₀ ∈ D) :
    (ofDeterministic C f D g).IsCompleteSolution pureJumpTimeDomain
      (pureJumpArc (fun j ↦ g^[j] x₀)) :=
  isCompleteSolution_pureJumpArc fun j ↦ ⟨hD j, by simp [Function.iterate_succ_apply']⟩

/-- When the jump set is `Set.univ`, every discrete orbit `j ↦ g^[j] x₀` embeds unconditionally as
a complete pure-jump hybrid solution of `ofDeterministic C f Set.univ g`. -/
theorem isCompleteSolution_pureJumpArc_iterate_univ (C : Set E) (f g : E → E) (x₀ : E) :
    (ofDeterministic C f Set.univ g).IsCompleteSolution pureJumpTimeDomain
      (pureJumpArc (fun j ↦ g^[j] x₀)) :=
  isCompleteSolution_pureJumpArc_iterate C f fun _ ↦ Set.mem_univ _

/-- Step-by-step forward-invariance criterion via hybrid-time induction: if `K` is preserved forward
across flow intervals within each slice of every hybrid solution of `H` and `H.jumpMap` maps
`K ∩ H.jumpSet` into `K`, then `K` is forward invariant for `H`. -/
theorem isForwardInvariant_of_step {H : HybridInclusion E} {K : Set E}
    (hflow : ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
      ∀ (j : ℕ) ⦃a b : ℝ⦄, a ≤ b → (a, j) ∈ E_dom → (b, j) ∈ E_dom →
        φ (a, j) ∈ K → φ (b, j) ∈ K)
    (hjump : ∀ ⦃x : E⦄, x ∈ K → x ∈ H.jumpSet → H.jumpMap x ⊆ K) :
    H.IsForwardInvariant K := by
  intro E_dom φ hsol _ hinit p hp
  exact hsol.isHybridTimeDomain.prop_of_mem (P := fun q ↦ φ q ∈ K)
    (fun _ ↦ hinit)
    (fun j a b hab ha hb hPa ↦ hflow hsol j hab ha hb hPa)
    (fun t j htj htj1 hPt ↦
      hjump hPt (hsol.mem_jumpSet htj htj1) (hsol.mem_jumpMap htj htj1))
    hp

end Embeddings

section LipschitzFlowEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Bridge from `TauCeti.flowOfLipschitz`: on a Banach space `E`, for any globally `K_lip`-Lipschitz
vector field `f : E → E` and initial state `x₀ : E` whose positive-time orbit stays in `C`, the
orbit `t ↦ TauCeti.flowOfLipschitz f hf t x₀` embeds via `pureFlowArc` as a complete hybrid solution
of `ofDeterministic C f D g` over `pureFlowTimeDomain`. -/
theorem isCompleteSolution_pureFlowArc_flowOfLipschitz {C : Set E} (D : Set E) {f : E → E}
    (g : E → E) {K_lip : ℝ≥0} (hf : LipschitzWith K_lip f) {x₀ : E}
    (hC : ∀ t > 0, TauCeti.flowOfLipschitz f hf t x₀ ∈ C) :
    (ofDeterministic C f D g).IsCompleteSolution pureFlowTimeDomain
      (pureFlowArc (fun t ↦ TauCeti.flowOfLipschitz f hf t x₀)) := by
  have hcont : Continuous (fun t ↦ TauCeti.flowOfLipschitz f hf t x₀) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (TauCeti.hasDerivAt_flowOfLipschitz hf x₀ t).continuousAt
  exact isCompleteSolution_pureFlowArc_ofDeterministic hcont.continuousOn fun t ht ↦
    ⟨hC t ht, TauCeti.hasDerivAt_flowOfLipschitz hf x₀ t⟩

/-- Unconditional Banach-space ODE embedding: when `C = Set.univ`, the global orbit of a
`K_lip`-Lipschitz vector field `f : E → E` from any `x₀ : E` is a complete pure-flow hybrid
solution of `ofDeterministic Set.univ f D g` starting at `x₀`. -/
theorem isCompleteSolution_pureFlowArc_flowOfLipschitz_univ (D : Set E) {f : E → E} (g : E → E)
    {K_lip : ℝ≥0} (hf : LipschitzWith K_lip f) (x₀ : E) :
    (ofDeterministic Set.univ f D g).IsCompleteSolution pureFlowTimeDomain
      (pureFlowArc (fun t ↦ TauCeti.flowOfLipschitz f hf t x₀)) ∧
      pureFlowArc (fun t ↦ TauCeti.flowOfLipschitz f hf t x₀) (0, 0) = x₀ :=
  ⟨isCompleteSolution_pureFlowArc_flowOfLipschitz D g hf fun _ _ ↦ Set.mem_univ _, by simp⟩

end LipschitzFlowEmbedding

section RealBarrier

/-- Along any hybrid solution `(E_dom, φ)` of a scalar hybrid inclusion `H : HybridInclusion ℝ`
whose flow velocities on `H.flowSet` are nonnegative, every slice trajectory `t ↦ φ (t, j)` is
monotone nondecreasing on `hybridTimeSlice E_dom j`. -/
lemma monotoneOn_slice_of_flowMap_nonneg {H : HybridInclusion ℝ}
    (hflow : ∀ ⦃x v : ℝ⦄, x ∈ H.flowSet → v ∈ H.flowMap x → 0 ≤ v)
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → ℝ} (hsol : H.IsSolution E_dom φ) (j : ℕ) :
    MonotoneOn (fun t ↦ φ (t, j)) (hybridTimeSlice E_dom j) := by
  refine monotoneOn_of_deriv_nonneg (hsol.isHybridTimeDomain.convex_hybridTimeSlice j)
    (hsol.isHybridArc.continuousOn_slice j) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · obtain ⟨v, _, hv⟩ := hsol.exists_hasDerivAt ht
    exact hv.differentiableAt.differentiableWithinAt
  · obtain ⟨v, hv_mem, hv⟩ := hsol.exists_hasDerivAt ht
    rw [hv.deriv]; exact hflow (hsol.mem_flowSet ht) hv_mem

/-- Scalar barrier criterion: for `H : HybridInclusion ℝ`, if every velocity `v ∈ H.flowMap x` on
`x ∈ H.flowSet` is nonnegative and `H.jumpMap` maps `Set.Ici c ∩ H.jumpSet` into `Set.Ici c`, then
the upper ray `[c, ∞)` is forward invariant for `H`. -/
theorem isForwardInvariant_Ici_of_nonneg {H : HybridInclusion ℝ} (c : ℝ)
    (hflow : ∀ ⦃x v : ℝ⦄, x ∈ H.flowSet → v ∈ H.flowMap x → 0 ≤ v)
    (hjump : ∀ ⦃x y : ℝ⦄, c ≤ x → x ∈ H.jumpSet → y ∈ H.jumpMap x → c ≤ y) :
    H.IsForwardInvariant (Set.Ici c) :=
  isForwardInvariant_of_step
    (fun _ _ hsol j _ _ hab ha hb hca ↦
      hca.trans (monotoneOn_slice_of_flowMap_nonneg hflow hsol j
        (mem_hybridTimeSlice_iff.mpr ha) (mem_hybridTimeSlice_iff.mpr hb) hab))
    (fun _ hx hxD _ hy ↦ hjump hx hxD hy)

/-- Non-tautology witness on `ℝ`: under constant positive drift `x' = 1` on `Set.univ`, the lower
ray `(-∞, 0]` is not forward invariant. -/
theorem not_isForwardInvariant_const_drift_Iic :
    ¬ (ofDeterministic Set.univ (fun _ : ℝ ↦ (1 : ℝ)) Set.univ (fun x : ℝ ↦ x)).IsForwardInvariant
        (Set.Iic (0 : ℝ)) := by
  intro hinv
  have hsol : (ofDeterministic Set.univ (fun _ : ℝ ↦ (1 : ℝ)) Set.univ (fun x : ℝ ↦ x)).IsSolution
      pureFlowTimeDomain (pureFlowArc id) :=
    isSolution_pureFlowArc_ofDeterministic continuous_id.continuousOn
      fun t _ ↦ ⟨Set.mem_univ _, hasDerivAt_id t⟩
  have hmem : pureFlowArc id ((1 : ℝ), 0) ∈ Set.Iic (0 : ℝ) :=
    hinv hsol (mem_pureFlowTimeDomain_iff.mpr ⟨le_rfl, rfl⟩) (by simp)
      (mem_pureFlowTimeDomain_iff.mpr ⟨by norm_num, rfl⟩)
  simp only [pureFlowArc_apply, id_eq, Set.mem_Iic] at hmem; linarith

end RealBarrier

end HybridInclusion

/-! ### Complete Zeno solution of the inelastic bouncing ball -/

section BouncingBall

/-- The deterministic hybrid inclusion `H_ball = (C, f, D, g)` on `ℝ × ℝ` modeling an inelastic
bouncing ball under gravitational acceleration `γ` and restitution coefficient `e`, with flow set
`C = {x | 0 ≤ x.1}`, flow vector field `f(x₁, x₂) = (x₂, -γ)`, impact guard
`D = {x | x.1 = 0 ∧ x.2 ≤ 0}`, and impact reset `g(x₁, x₂) = (0, -e * x.2)`. -/
def bouncingBallInclusion (γ e : ℝ) : HybridInclusion (ℝ × ℝ) :=
  HybridInclusion.ofDeterministic {x : ℝ × ℝ | 0 ≤ x.1} (fun x ↦ (x.2, -γ))
    {x : ℝ × ℝ | x.1 = 0 ∧ x.2 ≤ 0} (fun x ↦ (0, -e * x.2))

lemma bouncingBallInclusion_def (γ e : ℝ) :
    bouncingBallInclusion γ e =
      HybridInclusion.ofDeterministic {x : ℝ × ℝ | 0 ≤ x.1} (fun x ↦ (x.2, -γ))
        {x : ℝ × ℝ | x.1 = 0 ∧ x.2 ≤ 0} (fun x ↦ (0, -e * x.2)) := rfl

@[simp, grind =] lemma bouncingBallInclusion_flowSet (γ e : ℝ) :
    (bouncingBallInclusion γ e).flowSet = {x : ℝ × ℝ | 0 ≤ x.1} := rfl

@[simp, grind =] lemma bouncingBallInclusion_flowMap (γ e : ℝ) (x : ℝ × ℝ) :
    (bouncingBallInclusion γ e).flowMap x = {(x.2, -γ)} := rfl

@[simp, grind =] lemma bouncingBallInclusion_jumpSet (γ e : ℝ) :
    (bouncingBallInclusion γ e).jumpSet = {x : ℝ × ℝ | x.1 = 0 ∧ x.2 ≤ 0} := rfl

@[simp, grind =] lemma bouncingBallInclusion_jumpMap (γ e : ℝ) (x : ℝ × ℝ) :
    (bouncingBallInclusion γ e).jumpMap x = {(0, -e * x.2)} := rfl

/-- Impact event schedule `τ(j) = (2 * v₀ / γ) * ∑_{k < j} e^k` of an inelastic bouncing ball
launched upward from `(0, v₀)` under gravity `γ` and restitution `e`. -/
noncomputable def bouncingBallSchedule (v₀ γ e : ℝ) (j : ℕ) : ℝ :=
  (2 * v₀ / γ) * geomZenoSchedule e j

lemma bouncingBallSchedule_def (v₀ γ e : ℝ) (j : ℕ) :
    bouncingBallSchedule v₀ γ e j = (2 * v₀ / γ) * geomZenoSchedule e j := rfl

@[simp, grind =] lemma bouncingBallSchedule_zero (v₀ γ e : ℝ) :
    bouncingBallSchedule v₀ γ e 0 = 0 := by simp [bouncingBallSchedule_def]

/-- One-step flight-duration recurrence `τ(j + 1) = τ(j) + 2 * v₀ * e^j / γ` for
`bouncingBallSchedule`. -/
lemma bouncingBallSchedule_succ (v₀ γ e : ℝ) (j : ℕ) :
    bouncingBallSchedule v₀ γ e (j + 1) = bouncingBallSchedule v₀ γ e j + 2 * v₀ * e ^ j / γ := by
  rw [bouncingBallSchedule_def, bouncingBallSchedule_def, geomZenoSchedule_succ]; ring

/-- When `0 < v₀`, `0 < γ`, and `0 < e`, the impact times `bouncingBallSchedule v₀ γ e` are strictly
increasing. -/
lemma bouncingBallSchedule_lt_succ {v₀ γ e : ℝ} (hv₀ : 0 < v₀) (hγ : 0 < γ) (he₀ : 0 < e)
    (j : ℕ) : bouncingBallSchedule v₀ γ e j < bouncingBallSchedule v₀ γ e (j + 1) := by
  rw [bouncingBallSchedule_succ]
  have hpos : 0 < 2 * v₀ * e ^ j / γ := by positivity
  linarith

/-- For `0 ≤ v₀`, `0 < γ`, and `0 ≤ e`, `bouncingBallSchedule v₀ γ e` is an event schedule. -/
lemma isEventSchedule_bouncingBallSchedule {v₀ γ e : ℝ} (hv₀ : 0 ≤ v₀) (hγ : 0 < γ)
    (he₀ : 0 ≤ e) : IsEventSchedule (bouncingBallSchedule v₀ γ e) := by
  refine ⟨bouncingBallSchedule_zero v₀ γ e, monotone_nat_of_le_succ fun j ↦ ?_⟩
  rw [bouncingBallSchedule_succ]
  have hnn : 0 ≤ 2 * v₀ * e ^ j / γ :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two hv₀) (pow_nonneg he₀ j)) hγ.le
  linarith

/-- For `0 ≤ v₀`, `0 < γ`, `0 ≤ e`, and `e < 1`, `bouncingBallSchedule v₀ γ e` is a Zeno event
schedule. -/
theorem isZenoSchedule_bouncingBallSchedule {v₀ γ e : ℝ} (hv₀ : 0 ≤ v₀) (hγ : 0 < γ)
    (he₀ : 0 ≤ e) (he₁ : e < 1) : IsZenoSchedule (bouncingBallSchedule v₀ γ e) := by
  refine ⟨isEventSchedule_bouncingBallSchedule hv₀ hγ he₀,
    (2 * v₀ / γ) * zenoTime (geomZenoSchedule e), ?_⟩
  rintro _ ⟨j, rfl⟩
  exact mul_le_mul_of_nonneg_left ((isZenoSchedule_geomZenoSchedule he₀ he₁).le_zenoTime j)
    (div_nonneg (mul_nonneg zero_le_two hv₀) hγ.le)

/-- For `0 ≤ e < 1`, the impact times `bouncingBallSchedule v₀ γ e j` converge as `j → ∞` to
`2 * v₀ / (γ * (1 - e))`. -/
theorem tendsto_bouncingBallSchedule (v₀ γ : ℝ) {e : ℝ} (he₀ : 0 ≤ e) (he₁ : e < 1) :
    Filter.Tendsto (bouncingBallSchedule v₀ γ e) Filter.atTop (nhds (2 * v₀ / (γ * (1 - e)))) := by
  have hgeom : Filter.Tendsto (geomZenoSchedule e) Filter.atTop (nhds (1 - e)⁻¹) :=
    zenoTime_geomZenoSchedule he₀ he₁ ▸ (isZenoSchedule_geomZenoSchedule he₀ he₁).tendsto_zenoTime
  have hmul : Filter.Tendsto (bouncingBallSchedule v₀ γ e) Filter.atTop
      (nhds ((2 * v₀ / γ) * (1 - e)⁻¹)) := tendsto_const_nhds.mul hgeom
  have heq : (2 * v₀ / γ) * (1 - e)⁻¹ = 2 * v₀ / (γ * (1 - e)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
  rwa [heq] at hmul

/-- For `0 ≤ v₀`, `0 < γ`, `0 ≤ e`, and `e < 1`, the Zeno accumulation time of
`bouncingBallSchedule v₀ γ e` equals `2 * v₀ / (γ * (1 - e))`. -/
theorem zenoTime_bouncingBallSchedule {v₀ γ e : ℝ} (hv₀ : 0 ≤ v₀) (hγ : 0 < γ)
    (he₀ : 0 ≤ e) (he₁ : e < 1) :
    zenoTime (bouncingBallSchedule v₀ γ e) = 2 * v₀ / (γ * (1 - e)) :=
  tendsto_nhds_unique (isZenoSchedule_bouncingBallSchedule hv₀ hγ he₀ he₁).tendsto_zenoTime
    (tendsto_bouncingBallSchedule v₀ γ he₀ he₁)

/-- Closed-form hybrid trajectory `φ(t, j)` of an inelastic bouncing ball launched upward from
`(0, v₀)` under gravitational acceleration `γ` and restitution `e`. -/
noncomputable def bouncingBallArc (v₀ γ e : ℝ) (p : ℝ × ℕ) : ℝ × ℝ :=
  (v₀ * e ^ p.2 * (p.1 - bouncingBallSchedule v₀ γ e p.2) -
      (1 / 2) * γ * (p.1 - bouncingBallSchedule v₀ γ e p.2) ^ 2,
    v₀ * e ^ p.2 - γ * (p.1 - bouncingBallSchedule v₀ γ e p.2))

@[simp, grind =] lemma bouncingBallArc_apply (v₀ γ e : ℝ) (p : ℝ × ℕ) :
    bouncingBallArc v₀ γ e p =
      (v₀ * e ^ p.2 * (p.1 - bouncingBallSchedule v₀ γ e p.2) -
          (1 / 2) * γ * (p.1 - bouncingBallSchedule v₀ γ e p.2) ^ 2,
        v₀ * e ^ p.2 - γ * (p.1 - bouncingBallSchedule v₀ γ e p.2)) := rfl

/-- Post-impact launch state `(0, v₀ * e^j)` of `bouncingBallArc` at the start `(τ(j), j)` of the
`j`-th parabolic flight epoch. -/
lemma bouncingBallArc_schedule_self (v₀ γ e : ℝ) (j : ℕ) :
    bouncingBallArc v₀ γ e (bouncingBallSchedule v₀ γ e j, j) = (0, v₀ * e ^ j) := by
  simp [bouncingBallArc_apply]

/-- Initial hybrid state `φ(0, 0) = (0, v₀)` of `bouncingBallArc`. -/
lemma bouncingBallArc_zero (v₀ γ e : ℝ) : bouncingBallArc v₀ γ e (0, 0) = (0, v₀) := by simp

/-- Pre-impact landing state `(0, -v₀ * e^j)` of `bouncingBallArc` at the end `(τ(j + 1), j)` of the
`j`-th parabolic flight epoch when `γ ≠ 0`. -/
lemma bouncingBallArc_schedule_succ (v₀ : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (e : ℝ) (j : ℕ) :
    bouncingBallArc v₀ γ e (bouncingBallSchedule v₀ γ e (j + 1), j) = (0, -v₀ * e ^ j) := by
  have hsub : bouncingBallSchedule v₀ γ e (j + 1) - bouncingBallSchedule v₀ γ e j =
      2 * v₀ * e ^ j / γ := by rw [bouncingBallSchedule_succ]; ring
  rw [bouncingBallArc_apply, Prod.mk.injEq]; dsimp only; rw [hsub]
  constructor <;> field_simp [hγ] <;> ring

/-- Time derivative of `s ↦ bouncingBallArc v₀ γ e (s, j)` at any `t : ℝ`, matching the ballistic
vector field `(φ₂(t, j), -γ)`. -/
lemma hasDerivAt_bouncingBallArc (v₀ γ e : ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ bouncingBallArc v₀ γ e (s, j))
      ((bouncingBallArc v₀ γ e (t, j)).2, -γ) t := by
  have hu : HasDerivAt (fun s ↦ s - bouncingBallSchedule v₀ γ e j) 1 t :=
    (hasDerivAt_id t).sub_const (bouncingBallSchedule v₀ γ e j)
  have h1 : HasDerivAt
      (fun s ↦ v₀ * e ^ j * (s - bouncingBallSchedule v₀ γ e j) -
        (1 / 2) * γ * (s - bouncingBallSchedule v₀ γ e j) ^ 2)
      (v₀ * e ^ j - γ * (t - bouncingBallSchedule v₀ γ e j)) t := by
    convert (hu.const_mul (v₀ * e ^ j)).sub ((hu.pow 2).const_mul ((1 / 2) * γ)) using 1; ring
  have h2 : HasDerivAt
      (fun s ↦ v₀ * e ^ j - γ * (s - bouncingBallSchedule v₀ γ e j)) (-γ) t := by
    convert (hasDerivAt_const t (v₀ * e ^ j)).sub (hu.const_mul γ) using 1; ring
  exact h1.prodMk h2

/-- For `0 ≤ v₀`, `0 < γ`, and `0 ≤ e`, `(eventTimeDomain (bouncingBallSchedule v₀ γ e),
bouncingBallArc v₀ γ e)` is a hybrid solution of `bouncingBallInclusion γ e`. -/
theorem isSolution_bouncingBall {v₀ γ e : ℝ} (hv₀ : 0 ≤ v₀) (hγ : 0 < γ) (he₀ : 0 ≤ e) :
    (bouncingBallInclusion γ e).IsSolution
      (eventTimeDomain (bouncingBallSchedule v₀ γ e)) (bouncingBallArc v₀ γ e) := by
  have hsched := isEventSchedule_bouncingBallSchedule hv₀ hγ he₀
  rw [bouncingBallInclusion_def, HybridInclusion.isSolution_ofDeterministic_iff]
  refine ⟨⟨hsched.isHybridTimeDomain_eventTimeDomain, fun j ↦ ?_⟩,
    fun j _ t ht ↦ ?_, fun t j htj htj1 ↦ ?_⟩
  · refine Continuous.continuousOn ?_
    simp only [bouncingBallArc_apply]; fun_prop
  · refine ⟨?_, hasDerivAt_bouncingBallArc v₀ γ e j t⟩
    have ht_slice : t ∈ Set.Icc (bouncingBallSchedule v₀ γ e j)
        (bouncingBallSchedule v₀ γ e (j + 1)) := by
      rw [← hybridTimeSlice_eventTimeDomain]; exact interior_subset ht
    set s : ℝ := t - bouncingBallSchedule v₀ γ e j
    have hs_lo : 0 ≤ s := sub_nonneg.mpr ht_slice.1
    have hs_hi : 0 ≤ 2 * v₀ * e ^ j / γ - s := by
      have hsucc := bouncingBallSchedule_succ v₀ γ e j; linarith [ht_slice.2]
    have hfac : v₀ * e ^ j * s - (1 / 2) * γ * s ^ 2 =
        (1 / 2) * γ * s * (2 * v₀ * e ^ j / γ - s) := by field_simp [hγ.ne']
    simp only [Set.mem_ofPred_eq, bouncingBallArc_apply]; rw [hfac]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hγ.le) hs_lo) hs_hi
  · have ht1 := mem_eventTimeDomain_iff.mp htj
    have ht2 := mem_eventTimeDomain_iff.mp htj1
    have hteq : t = bouncingBallSchedule v₀ γ e (j + 1) := le_antisymm ht1.2 ht2.1
    rw [hteq, bouncingBallArc_schedule_succ v₀ hγ.ne' e j,
      bouncingBallArc_schedule_self v₀ γ e (j + 1)]
    refine ⟨⟨rfl, ?_⟩, ?_⟩
    · linarith [mul_nonneg hv₀ (pow_nonneg he₀ j)]
    · rw [Prod.mk.injEq]; exact ⟨rfl, by rw [pow_succ']; ring⟩

/-- For `0 ≤ v₀`, `0 < γ`, and `0 ≤ e`, `(eventTimeDomain (bouncingBallSchedule v₀ γ e),
bouncingBallArc v₀ γ e)` is a complete hybrid solution of `bouncingBallInclusion γ e`. -/
theorem isCompleteSolution_bouncingBall {v₀ γ e : ℝ} (hv₀ : 0 ≤ v₀) (hγ : 0 < γ) (he₀ : 0 ≤ e) :
    (bouncingBallInclusion γ e).IsCompleteSolution
      (eventTimeDomain (bouncingBallSchedule v₀ γ e)) (bouncingBallArc v₀ γ e) :=
  ⟨isSolution_bouncingBall hv₀ hγ he₀,
    (isEventSchedule_bouncingBallSchedule hv₀ hγ he₀).isCompleteHybridTimeDomain_eventTimeDomain⟩

/-- For `0 ≤ e < 1`, the post-impact states `bouncingBallArc v₀ γ e (τ(j), j) = (0, v₀ * e^j)`
converge to rest at `(0, 0)` as `j → ∞`. -/
theorem tendsto_bouncingBallArc_impact (v₀ γ : ℝ) {e : ℝ} (he₀ : 0 ≤ e) (he₁ : e < 1) :
    Filter.Tendsto (fun j ↦ bouncingBallArc v₀ γ e (bouncingBallSchedule v₀ γ e j, j))
      Filter.atTop (nhds (0, 0)) := by
  simp_rw [bouncingBallArc_schedule_self]
  refine tendsto_const_nhds.prodMk_nhds ?_
  simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one he₀ he₁)

/-- Complete analytical Zeno behavior of the inelastic bouncing ball for `0 < v₀`, `0 < γ`, and
`0 < e < 1`: `bouncingBallSchedule v₀ γ e` is a Zeno event schedule with accumulation time
`2 * v₀ / (γ * (1 - e))`, `(eventTimeDomain (bouncingBallSchedule v₀ γ e), bouncingBallArc v₀ γ e)`
is a complete hybrid solution of `bouncingBallInclusion γ e` starting at `(0, v₀)`, and its
post-impact states converge to `(0, 0)`. -/
theorem bouncingBall_zeno_trajectory {v₀ γ e : ℝ} (hv₀ : 0 < v₀) (hγ : 0 < γ) (he₀ : 0 < e)
    (he₁ : e < 1) :
    IsZenoSchedule (bouncingBallSchedule v₀ γ e) ∧
      zenoTime (bouncingBallSchedule v₀ γ e) = 2 * v₀ / (γ * (1 - e)) ∧
      (bouncingBallInclusion γ e).IsCompleteSolution
        (eventTimeDomain (bouncingBallSchedule v₀ γ e)) (bouncingBallArc v₀ γ e) ∧
      bouncingBallArc v₀ γ e (0, 0) = (0, v₀) ∧
      Filter.Tendsto (fun j ↦ bouncingBallArc v₀ γ e (bouncingBallSchedule v₀ γ e j, j))
        Filter.atTop (nhds (0, 0)) :=
  ⟨isZenoSchedule_bouncingBallSchedule hv₀.le hγ he₀.le he₁,
    zenoTime_bouncingBallSchedule hv₀.le hγ he₀.le he₁,
    isCompleteSolution_bouncingBall hv₀.le hγ he₀.le,
    bouncingBallArc_zero v₀ γ e,
    tendsto_bouncingBallArc_impact v₀ γ he₀.le he₁⟩

/-- Non-tautology witness: under positive gravity `0 < γ`, hovering at constant height `(1, 0)` on
`pureFlowTimeDomain` is not a hybrid solution of `bouncingBallInclusion γ e`. -/
theorem not_isSolution_bouncingBallInclusion_const {γ : ℝ} (hγ : 0 < γ) (e : ℝ) :
    ¬ (bouncingBallInclusion γ e).IsSolution pureFlowTimeDomain (fun _ ↦ (1, 0)) := by
  intro hsol
  have h1 : (1 : ℝ) ∈ interior (hybridTimeSlice pureFlowTimeDomain 0) := by
    simp
  obtain ⟨v, hv_mem, hv_deriv⟩ := hsol.exists_hasDerivAt h1
  rw [bouncingBallInclusion_flowMap, Set.mem_singleton_iff] at hv_mem
  subst hv_mem
  have hconst : HasDerivAt (fun _ : ℝ ↦ ((1 : ℝ), (0 : ℝ))) (0, 0) 1 := hasDerivAt_const 1 (1, 0)
  have heq : ((0 : ℝ), -γ) = (0, 0) := hv_deriv.unique hconst
  linarith [(Prod.mk.inj heq).2]

/-- Non-tautology witness: for `0 < v₀`, `0 < γ`, and `0 ≤ e`, the initial singleton
`{x | x = (0, v₀)}` is not forward invariant for `bouncingBallInclusion γ e`. -/
theorem not_isForwardInvariant_bouncingBallInclusion_singleton {v₀ γ e : ℝ} (hv₀ : 0 < v₀)
    (hγ : 0 < γ) (he₀ : 0 ≤ e) :
    ¬ (bouncingBallInclusion γ e).IsForwardInvariant {x : ℝ × ℝ | x = (0, v₀)} := by
  intro hinv
  have hsched := isEventSchedule_bouncingBallSchedule hv₀.le hγ he₀
  have hsol := isSolution_bouncingBall hv₀.le hγ he₀
  have hp : (bouncingBallSchedule v₀ γ e 1, 0) ∈ eventTimeDomain (bouncingBallSchedule v₀ γ e) :=
    mem_eventTimeDomain_iff.mpr ⟨hsched.monotone (Nat.zero_le 1), le_rfl⟩
  have hmem : bouncingBallArc v₀ γ e (bouncingBallSchedule v₀ γ e 1, 0) = (0, v₀) :=
    hinv hsol hsched.zero_mem_eventTimeDomain (bouncingBallArc_zero v₀ γ e) hp
  rw [bouncingBallArc_schedule_succ v₀ hγ.ne' e 0] at hmem
  have hvel : -v₀ * e ^ 0 = v₀ := (Prod.mk.inj hmem).2
  rw [pow_zero, mul_one] at hvel
  linarith

/-- Non-tautology witness: the finite-time singleton domain `compactHybridTimeDomain (fun _ ↦ 0)
0 0` carries a valid hybrid solution of `bouncingBallInclusion γ e` on the nontrivial state space
`ℝ × ℝ` that fails `IsCompleteSolution`. -/
theorem isSolution_and_not_isCompleteSolution_bouncingBallInclusion_compact (γ e : ℝ) :
    (bouncingBallInclusion γ e).IsSolution (compactHybridTimeDomain (fun _ ↦ 0) 0 0)
        (fun _ ↦ (0, 0)) ∧
      ¬ (bouncingBallInclusion γ e).IsCompleteSolution
        (compactHybridTimeDomain (fun _ ↦ 0) 0 0) (fun _ ↦ (0, 0)) := by
  have hsched : IsEventSchedule (fun _ : ℕ ↦ (0 : ℝ)) := ⟨rfl, monotone_const⟩
  refine ⟨?_, fun h ↦
    not_isCompleteHybridTimeDomain_compactHybridTimeDomain hsched (J := 0) (T := 0) le_rfl
      h.isCompleteHybridTimeDomain⟩
  rw [HybridInclusion.isSolution_iff]
  refine ⟨Dynamics.IsHybridTimeDomain.isHybridArc_const
      (hsched.isHybridTimeDomain_compactHybridTimeDomain (J := 0) (T := 0) le_rfl) _,
    fun j _ t ht ↦ ?_, fun t j _ htj1 ↦ ?_⟩
  · exfalso
    by_cases hj : j = 0
    · subst hj
      rw [hybridTimeSlice_compactHybridTimeDomain_self, Set.Icc_self, interior_singleton] at ht
      exact Set.notMem_empty t ht
    · rw [hybridTimeSlice_compactHybridTimeDomain_of_gt 0 (Nat.pos_of_ne_zero hj),
        interior_empty] at ht
      exact Set.notMem_empty t ht
  · exfalso
    have hle : j + 1 = 0 :=
      (mem_compactHybridTimeDomain_iff.mp htj1).elim
        (fun h ↦ absurd h.1 (Nat.not_lt_zero _)) (fun h ↦ h.1)
    exact Nat.succ_ne_zero j hle

/-- Non-tautology witness: on `ℝ × ℝ`, the finite-time singleton domain
`compactHybridTimeDomain (fun _ ↦ 0) 0 0` is not a complete hybrid solution of
`bouncingBallInclusion γ e`. -/
theorem not_isCompleteSolution_bouncingBallInclusion_compact (γ e : ℝ) :
    ¬ (bouncingBallInclusion γ e).IsCompleteSolution
      (compactHybridTimeDomain (fun _ ↦ 0) 0 0) (fun _ ↦ (0, 0)) :=
  (isSolution_and_not_isCompleteSolution_bouncingBallInclusion_compact γ e).2

end BouncingBall

end Dynamics
