/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Optimization/Control/ControlBarrier.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import OpenWorldRecursiveViability.Upstream.FeedbackLieDeriv
import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Control Barrier Functions, Nagumo Forward Invariance, and QP Safety Filters

Foundational theory of disturbance-robust control barrier functions (CBFs) and minimum-norm
quadratic-program (QP) safety filters on real normed and Hilbert spaces:

1. **Class-$\mathcal{K}$ comparison functions (`Dynamics.IsExtendedClassK`)**:
   strictly increasing functions $\alpha : \mathbb{R} \to \mathbb{R}$ vanishing at $0$, with
   sign-preservation lemmas (`IsExtendedClassK.pos_of_pos`, `IsExtendedClassK.nonneg_of_nonneg`,
   `IsExtendedClassK.neg_of_neg`, `IsExtendedClassK.nonpos_of_nonpos`) and closure under positive
   linear scaling, composition, and addition (`IsExtendedClassK.linear`, `IsExtendedClassK.comp`,
   `IsExtendedClassK.add`).
2. **Barrier safe sets and disturbance-robust CBF conditions (`Dynamics.safeSet`,
   `Dynamics.cbfCondition`, `Dynamics.IsCbfControl`, `Dynamics.IsBufferedCbfControl`)**:
   zero-superlevel sets $\mathcal{C}_h = \{x \mid h(x) \ge 0\}$, topological closedness, interior
   and frontier inclusions (`isClosed_safeSet`, `interior_safeSet_supset`,
   `frontier_safeSet_subset`), the Fréchet Lie-derivative CBF condition
   $\mathcal{L}_{f(\cdot, u)} h(x) - \lVert D h(x) \rVert \bar{d} + \alpha(h(x)) \ge 0$, and
   buffered CBF feedback laws.
3. **Nagumo comparison, forward invariance, and buffered growth
   (`Dynamics.nonneg_of_hasDerivAt_ge_neg_classK`, `Dynamics.hasDerivAt_comp_add_disturbance`,
   `Dynamics.mem_safeSet_of_cbfCondition`, `Dynamics.add_mul_le_of_bufferedCbfCondition`)**:
   mean-value comparison principle for $\dot{g} \ge -\alpha(g)$, trajectory chain rule under
   bounded disturbances $\lVert d(t) \rVert \le \bar{d}$, forward invariance of `safeSet h` on
   $[a, b]$, and linear lower-bound growth under buffered CBF conditions.
4. **Minimum-norm QP safety filter and closed-form halfspace projection
   (`Dynamics.IsSafetyFilterMinimizer`, `Dynamics.halfspaceProj`,
   `Dynamics.affineSafetyFilter`)**:
   orthogonal projection onto halfspaces $\{u \mid \langle a, u \rangle \ge \beta\}$ in real inner
   product spaces (`inner_halfspaceProj_ge`, `norm_halfspaceProj_sub_sq_le`,
   `eq_halfspaceProj_of_sq_le`) and Riesz-dual closed-form optimality and uniqueness for
   control-affine systems $\dot{x} = f_0(x) + G(x) u$ (`cbfCondition_affineSafetyFilter`,
   `isSafetyFilterMinimizer_affineSafetyFilter`,
   `eq_affineSafetyFilter_of_isSafetyFilterMinimizer`).
5. **Concrete `EuclideanSpace ℝ (Fin 2)` non-vacuity and sharpness witnesses**:
   planar unit-disk barrier $h(x) = 1 - \lVert x \rVert^2$ under unstable constant drift,
   verifying `IsExtendedClassK`, `IsCbfControl`, `IsSafetyFilterMinimizer` for `affineSafetyFilter`,
   forward invariance on $[0, 1]$, and exit from `safeSet h` when the CBF condition is omitted.

## Main declarations

* `Dynamics.IsExtendedClassK`, `Dynamics.isExtendedClassK_def`, `Dynamics.isExtendedClassK_iff`,
  `Dynamics.IsExtendedClassK.map_zero`, `Dynamics.IsExtendedClassK.strictMono`,
  `Dynamics.IsExtendedClassK.pos_of_pos`, `Dynamics.IsExtendedClassK.nonneg_of_nonneg`,
  `Dynamics.IsExtendedClassK.neg_of_neg`, `Dynamics.IsExtendedClassK.nonpos_of_nonpos`,
  `Dynamics.IsExtendedClassK.linear`, `Dynamics.IsExtendedClassK.comp`,
  `Dynamics.IsExtendedClassK.add`.
* `Dynamics.safeSet`, `Dynamics.safeSet_def`, `Dynamics.mem_safeSet_iff`,
  `Dynamics.isClosed_safeSet`, `Dynamics.interior_safeSet_supset`,
  `Dynamics.frontier_safeSet_subset`.
* `Dynamics.cbfCondition`, `Dynamics.cbfCondition_def`, `Dynamics.cbfCondition_apply`,
  `Dynamics.IsCbfControl`, `Dynamics.isCbfControl_def`, `Dynamics.isCbfControl_iff`,
  `Dynamics.IsBufferedCbfControl`, `Dynamics.isBufferedCbfControl_def`,
  `Dynamics.isBufferedCbfControl_iff`, `Dynamics.IsBufferedCbfControl.isCbfControl`.
* `Dynamics.nonneg_of_hasDerivAt_ge_neg_classK`, `Dynamics.hasDerivAt_comp_add_disturbance`,
  `Dynamics.mem_safeSet_of_cbfCondition`, `Dynamics.add_mul_le_of_bufferedCbfCondition`.
* `Dynamics.IsSafetyFilterMinimizer`, `Dynamics.isSafetyFilterMinimizer_def`,
  `Dynamics.isSafetyFilterMinimizer_iff`, `Dynamics.halfspaceProj`, `Dynamics.halfspaceProj_def`,
  `Dynamics.halfspaceProj_of_le`, `Dynamics.inner_halfspaceProj_ge`,
  `Dynamics.norm_halfspaceProj_sub_sq_le`, `Dynamics.eq_halfspaceProj_of_sq_le`,
  `Dynamics.affineSafetyFilter`, `Dynamics.affineSafetyFilter_def`,
  `Dynamics.cbfCondition_affineSafetyFilter`, `Dynamics.isSafetyFilterMinimizer_affineSafetyFilter`,
  `Dynamics.eq_affineSafetyFilter_of_isSafetyFilterMinimizer`.
* `Dynamics.witnessCbfBarrier`, `Dynamics.witnessCbfDrift`, `Dynamics.witnessCbfInput`,
  `Dynamics.witnessCbfFilter_isCbfControl`, `Dynamics.witnessCbfFilter_boundary_minimizer`,
  `Dynamics.witnessCbfTrajectory_in_safeSet`, `Dynamics.witnessCbfSharpness_exits_safeSet`.
-/


open Filter Metric Set Topology

namespace Dynamics

/-! ### Class-$\mathcal{K}$ Comparison Functions -/

section ClassK

/-- A function `α : ℝ → ℝ` is of class $\mathcal{K}$ if `α 0 = 0` and `α` is strictly
increasing on `ℝ`. -/
def IsExtendedClassK (α : ℝ → ℝ) : Prop :=
  α 0 = 0 ∧ StrictMono α

/-- Definitional unfolding of `Dynamics.IsExtendedClassK`. -/
theorem isExtendedClassK_def (α : ℝ → ℝ) : IsExtendedClassK α = (α 0 = 0 ∧ StrictMono α) := rfl

/-- Characterization of `Dynamics.IsExtendedClassK`. -/
@[simp, grind =]
theorem isExtendedClassK_iff {α : ℝ → ℝ} : IsExtendedClassK α ↔ α 0 = 0 ∧ StrictMono α := Iff.rfl

namespace IsExtendedClassK

/-- A class-$\mathcal{K}$ function vanishes at `0`. -/
theorem map_zero {α : ℝ → ℝ} (hα : IsExtendedClassK α) : α 0 = 0 := hα.1

/-- A class-$\mathcal{K}$ function is strictly increasing on `ℝ`. -/
theorem strictMono {α : ℝ → ℝ} (hα : IsExtendedClassK α) : StrictMono α := hα.2

/-- A class-$\mathcal{K}$ function is strictly positive on strictly positive inputs. -/
theorem pos_of_pos {α : ℝ → ℝ} (hα : IsExtendedClassK α) {r : ℝ} (hr : 0 < r) : 0 < α r :=
  hα.map_zero ▸ hα.strictMono hr

/-- A class-$\mathcal{K}$ function is nonnegative on nonnegative inputs. -/
theorem nonneg_of_nonneg {α : ℝ → ℝ} (hα : IsExtendedClassK α) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ α r :=
  hα.map_zero ▸ hα.strictMono.monotone hr

/-- A class-$\mathcal{K}$ function is strictly negative on strictly negative inputs. -/
theorem neg_of_neg {α : ℝ → ℝ} (hα : IsExtendedClassK α) {r : ℝ} (hr : r < 0) : α r < 0 :=
  hα.map_zero ▸ hα.strictMono hr

/-- A class-$\mathcal{K}$ function is nonpositive on nonpositive inputs. -/
theorem nonpos_of_nonpos {α : ℝ → ℝ} (hα : IsExtendedClassK α) {r : ℝ} (hr : r ≤ 0) : α r ≤ 0 :=
  hα.map_zero ▸ hα.strictMono.monotone hr

/-- Any positive linear function `r ↦ c * r` (`0 < c`) belongs to class $\mathcal{K}$. -/
theorem linear {c : ℝ} (hc : 0 < c) : IsExtendedClassK (fun r ↦ c * r) :=
  ⟨mul_zero c, fun _ _ hab ↦ mul_lt_mul_of_pos_left hab hc⟩

/-- Class $\mathcal{K}$ is closed under function composition. -/
theorem comp {α₁ α₂ : ℝ → ℝ} (h₁ : IsExtendedClassK α₁) (h₂ : IsExtendedClassK α₂) :
    IsExtendedClassK (α₁ ∘ α₂) :=
  ⟨by simp [Function.comp_apply, h₂.map_zero, h₁.map_zero], h₁.strictMono.comp h₂.strictMono⟩

/-- Class $\mathcal{K}$ is closed under pointwise addition. -/
theorem add {α₁ α₂ : ℝ → ℝ} (h₁ : IsExtendedClassK α₁) (h₂ : IsExtendedClassK α₂) :
    IsExtendedClassK (fun r ↦ α₁ r + α₂ r) :=
  ⟨by simp [h₁.map_zero, h₂.map_zero],
    fun _ _ hab ↦ add_lt_add (h₁.strictMono hab) (h₂.strictMono hab)⟩

end IsExtendedClassK

end ClassK

/-! ### Safe Sets and Disturbance-Robust CBF Conditions -/

section SafeSetAndCbf

/-- The safe set associated with a scalar barrier function `h : E → ℝ`, defined as the
zero-superlevel set `{x | 0 ≤ h x}`. -/
def safeSet {E : Type*} (h : E → ℝ) : Set E := {x | 0 ≤ h x}

/-- Definitional unfolding of `Dynamics.safeSet`. -/
theorem safeSet_def {E : Type*} (h : E → ℝ) : safeSet h = {x | 0 ≤ h x} := rfl

/-- Membership characterization for `Dynamics.safeSet`. -/
@[simp, grind =]
theorem mem_safeSet_iff {E : Type*} (h : E → ℝ) (x : E) : x ∈ safeSet h ↔ 0 ≤ h x := Iff.rfl

/-- The safe set of a continuous barrier function `h : E → ℝ` is closed. -/
theorem isClosed_safeSet {E : Type*} [TopologicalSpace E] {h : E → ℝ} (hh : Continuous h) :
    IsClosed (safeSet h) :=
  isClosed_Ici.preimage hh

/-- The strict superlevel set `{x | 0 < h x}` of a continuous barrier function `h : E → ℝ` is
contained in the interior of `safeSet h`. -/
theorem interior_safeSet_supset {E : Type*} [TopologicalSpace E] {h : E → ℝ}
    (hh : Continuous h) :
    {x | 0 < h x} ⊆ interior (safeSet h) :=
  interior_maximal (fun x (hx : 0 < h x) ↦ (mem_safeSet_iff h x).mpr (le_of_lt hx))
    (isOpen_Ioi.preimage hh)

/-- The topological frontier of `safeSet h` for a continuous barrier function `h : E → ℝ` is
contained in the zero-level set `{x | h x = 0}`. -/
theorem frontier_safeSet_subset {E : Type*} [TopologicalSpace E] {h : E → ℝ}
    (hh : Continuous h) :
    frontier (safeSet h) ⊆ {x | h x = 0} := by
  intro x hx
  change x ∈ closure (safeSet h) \ interior (safeSet h) at hx
  rw [(isClosed_safeSet hh).closure_eq] at hx
  exact le_antisymm (not_lt.mp fun hpos ↦ hx.2 (interior_safeSet_supset hh hpos)) hx.1

/-- Disturbance-robust control barrier function (CBF) condition value
`lieDeriv (fun y ↦ f y u) h x - ‖fderiv ℝ h x‖ * dBar + α (h x)` at state `x` and input `u`. -/
noncomputable def cbfCondition {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ) (x : E) (u : U) : ℝ :=
  lieDeriv (fun y ↦ f y u) h x - ‖fderiv ℝ h x‖ * dBar + α (h x)

/-- Definitional unfolding of `Dynamics.cbfCondition`. -/
theorem cbfCondition_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ) :
    cbfCondition f h dBar α =
      fun x u ↦ lieDeriv (fun y ↦ f y u) h x - ‖fderiv ℝ h x‖ * dBar + α (h x) := rfl

/-- Pointwise evaluation of `Dynamics.cbfCondition`. -/
@[simp, grind =]
theorem cbfCondition_apply {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ) (x : E) (u : U) :
    cbfCondition f h dBar α x u =
      lieDeriv (fun y ↦ f y u) h x - ‖fderiv ℝ h x‖ * dBar + α (h x) := rfl

/-- A feedback controller `k : E → U` is a CBF controller on `S : Set E` if
`0 ≤ cbfCondition f h dBar α x (k x)` holds for every `x ∈ S`. -/
def IsCbfControl {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ) (S : Set E) (k : E → U) : Prop :=
  ∀ x ∈ S, 0 ≤ cbfCondition f h dBar α x (k x)

/-- Definitional unfolding of `Dynamics.IsCbfControl`. -/
theorem isCbfControl_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ) (S : Set E) (k : E → U) :
    IsCbfControl f h dBar α S k = (∀ x ∈ S, 0 ≤ cbfCondition f h dBar α x (k x)) := rfl

/-- Characterization of `Dynamics.IsCbfControl`. -/
@[simp, grind =]
theorem isCbfControl_iff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ) (S : Set E) (k : E → U) :
    IsCbfControl f h dBar α S k ↔ ∀ x ∈ S, 0 ≤ cbfCondition f h dBar α x (k x) := Iff.rfl

/-- A feedback controller `k : E → U` is a `c`-buffered CBF controller on `S : Set E` if
`c ≤ cbfCondition f h dBar α x (k x)` holds for every `x ∈ S`. -/
def IsBufferedCbfControl {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ) (c : ℝ) (S : Set E) (k : E → U) :
    Prop :=
  ∀ x ∈ S, c ≤ cbfCondition f h dBar α x (k x)

/-- Definitional unfolding of `Dynamics.IsBufferedCbfControl`. -/
theorem isBufferedCbfControl_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ) (c : ℝ) (S : Set E) (k : E → U) :
    IsBufferedCbfControl f h dBar α c S k = (∀ x ∈ S, c ≤ cbfCondition f h dBar α x (k x)) :=
  rfl

/-- Characterization of `Dynamics.IsBufferedCbfControl`. -/
@[simp, grind =]
theorem isBufferedCbfControl_iff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ) (c : ℝ) (S : Set E) (k : E → U) :
    IsBufferedCbfControl f h dBar α c S k ↔ ∀ x ∈ S, c ≤ cbfCondition f h dBar α x (k x) :=
  Iff.rfl

/-- Any `c`-buffered CBF controller with `0 ≤ c` is a CBF controller. -/
theorem IsBufferedCbfControl.isCbfControl {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {h : E → ℝ} {dBar : ℝ} {α : ℝ → ℝ} {c : ℝ} {S : Set E} {k : E → U}
    (hk : IsBufferedCbfControl f h dBar α c S k) (hc : 0 ≤ c) :
    IsCbfControl f h dBar α S k :=
  fun x hx ↦ hc.trans (hk x hx)

end SafeSetAndCbf

/-! ### Nagumo Comparison, Forward Invariance, and Buffered Growth -/

section ForwardInvariance

/-- Nagumo-type scalar comparison principle: if `a ≤ b`, `α` is of class $\mathcal{K}$,
`g : ℝ → ℝ` is continuous on `[a, b]` with `0 ≤ g a`, and `g` has derivative `g' t ≥ -α (g t)` on
`(a, b)`, then `0 ≤ g t` for all `t ∈ [a, b]`. -/
theorem nonneg_of_hasDerivAt_ge_neg_classK {a b : ℝ} (hab : a ≤ b)
    {α : ℝ → ℝ} (hα : IsExtendedClassK α) {g g' : ℝ → ℝ}
    (hgCont : ContinuousOn g (Icc a b)) (hga : 0 ≤ g a)
    (hgDeriv : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hge : ∀ t ∈ Ioo a b, -α (g t) ≤ g' t) :
    ∀ t ∈ Icc a b, 0 ≤ g t := by
  rcases eq_or_lt_of_le hab with rfl | _hab_lt
  · intro t ht
    obtain rfl : t = a := le_antisymm ht.2 ht.1
    exact hga
  · intro t₁ ht₁
    by_contra hgt₁_not
    have hgt₁ : g t₁ < 0 := lt_of_not_ge hgt₁_not
    have hat₁ : a < t₁ := lt_of_le_of_ne ht₁.1 (fun h ↦ by subst h; linarith)
    set S : Set ℝ := {t ∈ Icc a t₁ | 0 ≤ g t}
    have hSne : S.Nonempty := ⟨a, ⟨le_rfl, hat₁.le⟩, hga⟩
    have hSbdd : BddAbove S := ⟨t₁, fun _ ht ↦ ht.1.2⟩
    set s : ℝ := sSup S
    have has : a ≤ s := le_csSup hSbdd ⟨⟨le_rfl, hat₁.le⟩, hga⟩
    have hst₁ : s ≤ t₁ := csSup_le hSne fun _ ht ↦ ht.1.2
    have hgs : 0 ≤ g s := by
      by_contra hgs_not
      have hgs_lt : g s < 0 := lt_of_not_ge hgs_not
      have has_lt : a < s := lt_of_le_of_ne has (fun h0 ↦ by rw [← h0] at hgs_lt; linarith)
      have hnhds : g ⁻¹' Iio (0 : ℝ) ∈ 𝓝[Icc a b] s :=
        (hgCont s ⟨has, hst₁.trans ht₁.2⟩).preimage_mem_nhdsWithin (Iio_mem_nhds hgs_lt)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
      have hupper : s ≤ max a (s - δ / 2) := by
        refine csSup_le hSne fun y hy ↦ ?_
        by_contra hmax_not
        have hy_gt : s - δ / 2 < y :=
          (le_max_right a (s - δ / 2)).trans_lt (lt_of_not_ge hmax_not)
        have hy_le : y ≤ s := le_csSup hSbdd hy
        have hdist : dist y s < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy_le)]
          linarith
        exact not_le_of_gt (hball ⟨hdist, ⟨hy.1.1, hy.1.2.trans ht₁.2⟩⟩) hy.2
      rcases le_max_iff.mp hupper with hsa | hsδ
      · exact not_lt_of_ge hsa has_lt
      · linarith
    have hst₁_lt : s < t₁ := lt_of_le_of_ne hst₁ (fun h ↦ by rw [h] at hgs; linarith)
    have hg_neg_on : ∀ c ∈ Ioo s t₁, g c < 0 := by
      intro c hc
      by_contra hgc_not
      have hcS : c ∈ S := ⟨⟨has.trans hc.1.le, hc.2.le⟩, le_of_not_gt hgc_not⟩
      exact not_lt_of_ge (le_csSup hSbdd hcS) hc.1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hst₁_lt
      (hgCont.mono (Icc_subset_Icc has ht₁.2))
      (fun c hc ↦ hgDeriv c ⟨has.trans_lt hc.1, hc.2.trans_le ht₁.2⟩)
    have hpos_deriv : 0 < g' c := by
      have hneg_α : α (g c) < 0 := hα.neg_of_neg (hg_neg_on c hc)
      linarith [hge c ⟨has.trans_lt hc.1, hc.2.trans_le ht₁.2⟩]
    have hneg_slope : (g t₁ - g s) / (t₁ - s) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr (lt_of_lt_of_le hgt₁ hgs)) (sub_pos.mpr hst₁_lt)
    linarith

/-- Trajectory chain rule and disturbance bound: if `x` has derivative `f (x t) (u t) + d t` at
`t`, `h` is Fréchet differentiable at `x t`, and `‖d t‖ ≤ dBar`, then `s ↦ h (x s)` has derivative
`fderiv ℝ h (x t) (f (x t) (u t) + d t)` at `t` bounded below by
`cbfCondition f h dBar α (x t) (u t) - α (h (x t))`. -/
theorem hasDerivAt_comp_add_disturbance
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {h : E → ℝ} {dBar : ℝ} (α : ℝ → ℝ)
    {x : ℝ → E} {u : ℝ → U} {d : ℝ → E} {t : ℝ}
    (hx : HasDerivAt x (f (x t) (u t) + d t) t)
    (hh : DifferentiableAt ℝ h (x t))
    (hd : ‖d t‖ ≤ dBar) :
    HasDerivAt (fun s ↦ h (x s)) (fderiv ℝ h (x t) (f (x t) (u t) + d t)) t ∧
      cbfCondition f h dBar α (x t) (u t) - α (h (x t)) ≤
        fderiv ℝ h (x t) (f (x t) (u t) + d t) := by
  refine ⟨by simpa only [Function.comp_def] using hh.hasFDerivAt.comp_hasDerivAt t hx, ?_⟩
  have hneg : -fderiv ℝ h (x t) (d t) ≤ ‖fderiv ℝ h (x t)‖ * dBar := by
    calc
      -fderiv ℝ h (x t) (d t) = fderiv ℝ h (x t) (-d t) := (map_neg _ _).symm
      _ ≤ ‖fderiv ℝ h (x t) (-d t)‖ := Real.le_norm_self _
      _ ≤ ‖fderiv ℝ h (x t)‖ * ‖-d t‖ := (fderiv ℝ h (x t)).le_opNorm (-d t)
      _ = ‖fderiv ℝ h (x t)‖ * ‖d t‖ := by rw [norm_neg]
      _ ≤ ‖fderiv ℝ h (x t)‖ * dBar := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
  rw [map_add, cbfCondition_apply, lieDeriv_def]
  linarith

/-- Disturbance-robust CBF forward invariance: if `x` is continuous on `[a, b]`, `h` is
continuous along `x ([a, b])` and Fréchet differentiable at `x t` for `t ∈ (a, b)`, `x a` lies
in `safeSet h`, and `x` solves `x'(t) = f (x t) (u t) + d t` on `(a, b)` with `‖d t‖ ≤ dBar` and
`0 ≤ cbfCondition f h dBar α (x t) (u t)` for a class-$\mathcal{K}$ function `α`, then `x t`
remains in `safeSet h` for all `t ∈ [a, b]`. -/
theorem mem_safeSet_of_cbfCondition
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {h : E → ℝ} {dBar : ℝ} {α : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hα : IsExtendedClassK α)
    {x : ℝ → E} {u : ℝ → U} {d : ℝ → E}
    (hxCont : ContinuousOn x (Icc a b))
    (hhCont : ContinuousOn h (x '' Icc a b))
    (hxa : x a ∈ safeSet h)
    (hxDeriv : ∀ t ∈ Ioo a b, HasDerivAt x (f (x t) (u t) + d t) t)
    (hhDiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ h (x t))
    (hd : ∀ t ∈ Ioo a b, ‖d t‖ ≤ dBar)
    (hcbf : ∀ t ∈ Ioo a b, 0 ≤ cbfCondition f h dBar α (x t) (u t)) :
    ∀ t ∈ Icc a b, x t ∈ safeSet h := by
  have hgCont : ContinuousOn (fun t ↦ h (x t)) (Icc a b) :=
    hhCont.comp hxCont (mapsTo_image x (Icc a b))
  have hchain : ∀ t ∈ Ioo a b,
      HasDerivAt (fun s ↦ h (x s)) (fderiv ℝ h (x t) (f (x t) (u t) + d t)) t ∧
        cbfCondition f h dBar α (x t) (u t) - α (h (x t)) ≤
          fderiv ℝ h (x t) (f (x t) (u t) + d t) :=
    fun t ht ↦ hasDerivAt_comp_add_disturbance α (hxDeriv t ht) (hhDiff t ht) (hd t ht)
  exact nonneg_of_hasDerivAt_ge_neg_classK hab hα hgCont hxa
    (fun t ht ↦ (hchain t ht).1)
    (fun t ht ↦ by linarith [hcbf t ht, (hchain t ht).2])

/-- Buffered CBF linear growth: if `x` is continuous on `[a, b]`, `h` is continuous along
`x ([a, b])` and Fréchet differentiable at `x t` for `t ∈ (a, b)`, and `x` solves
`x'(t) = f (x t) (u t) + d t` on `(a, b)` with `‖d t‖ ≤ dBar` and
`b₀ ≤ lieDeriv (fun y ↦ f y (u t)) h (x t) - ‖fderiv ℝ h (x t)‖ * dBar`, then
`h (x a) + b₀ * (t - a) ≤ h (x t)` for all `t ∈ [a, b]`. -/
theorem add_mul_le_of_bufferedCbfCondition
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {h : E → ℝ} {dBar b₀ : ℝ}
    {a b : ℝ} (hab : a ≤ b)
    {x : ℝ → E} {u : ℝ → U} {d : ℝ → E}
    (hxCont : ContinuousOn x (Icc a b))
    (hhCont : ContinuousOn h (x '' Icc a b))
    (hxDeriv : ∀ t ∈ Ioo a b, HasDerivAt x (f (x t) (u t) + d t) t)
    (hhDiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ h (x t))
    (hd : ∀ t ∈ Ioo a b, ‖d t‖ ≤ dBar)
    (hbuf : ∀ t ∈ Ioo a b,
      b₀ ≤ lieDeriv (fun y ↦ f y (u t)) h (x t) - ‖fderiv ℝ h (x t)‖ * dBar) :
    ∀ t ∈ Icc a b, h (x a) + b₀ * (t - a) ≤ h (x t) := by
  rcases eq_or_lt_of_le hab with rfl | _hab_lt
  · intro t ht
    obtain rfl : t = a := le_antisymm ht.2 ht.1
    simp
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hat
    · simp
    · have hgCont : ContinuousOn (fun s ↦ h (x s)) (Icc a b) :=
        hhCont.comp hxCont (mapsTo_image x (Icc a b))
      let φ : ℝ → ℝ := fun s ↦ h (x s) - b₀ * s
      let φ' : ℝ → ℝ := fun s ↦ fderiv ℝ h (x s) (f (x s) (u s) + d s) - b₀
      have hφCont : ContinuousOn φ (Icc a t) :=
        (hgCont.mono (Icc_subset_Icc le_rfl ht.2)).sub (continuousOn_const.mul continuousOn_id)
      have hφDeriv : ∀ s ∈ Ioo a t, HasDerivAt φ (φ' s) s := by
        intro s hs
        have hs_ab : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
        have hcomp := (hasDerivAt_comp_add_disturbance (fun _ ↦ 0)
          (hxDeriv s hs_ab) (hhDiff s hs_ab) (hd s hs_ab)).1
        have hlin : HasDerivAt (fun τ : ℝ ↦ b₀ * τ) b₀ s := by
          simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul b₀
        exact hcomp.sub hlin
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hat hφCont hφDeriv
      have hc_ab : c ∈ Ioo a b := ⟨hc.1, hc.2.trans_le ht.2⟩
      have hchain := (hasDerivAt_comp_add_disturbance (fun _ ↦ 0)
        (hxDeriv c hc_ab) (hhDiff c hc_ab) (hd c hc_ab)).2
      have hφ'_nonneg : 0 ≤ φ' c := by
        have hbuf_c := hbuf c hc_ab
        simp only [cbfCondition_apply, sub_zero] at hchain
        linarith
      have hdiv : 0 ≤ (φ t - φ a) / (t - a) := hslope ▸ hφ'_nonneg
      rw [div_nonneg_iff] at hdiv
      have hdiff_nonneg : 0 ≤ φ t - φ a := by
        rcases hdiv with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · linarith
      dsimp [φ] at hdiff_nonneg
      linarith

end ForwardInvariance

/-! ### Minimum-Norm QP Safety Filter and Control-Affine Closed Form -/

section SafetyFilter

/-- A control input `uStar : U` is a minimum-norm CBF safety-filter minimizer at state `x : E`
relative to nominal controller `kNom : E → U` if `0 ≤ cbfCondition f h dBar α x uStar` and
`‖uStar - kNom x‖ ^ 2 ≤ ‖u - kNom x‖ ^ 2` for every control `u` satisfying the CBF condition. -/
def IsSafetyFilterMinimizer {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup U] (f : E → U → E) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (kNom : E → U) (x : E) (uStar : U) : Prop :=
  0 ≤ cbfCondition f h dBar α x uStar ∧
    ∀ u, 0 ≤ cbfCondition f h dBar α x u → ‖uStar - kNom x‖ ^ 2 ≤ ‖u - kNom x‖ ^ 2

/-- Definitional unfolding of `Dynamics.IsSafetyFilterMinimizer`. -/
theorem isSafetyFilterMinimizer_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup U] (f : E → U → E) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (kNom : E → U) (x : E) (uStar : U) :
    IsSafetyFilterMinimizer f h dBar α kNom x uStar =
      (0 ≤ cbfCondition f h dBar α x uStar ∧
        ∀ u, 0 ≤ cbfCondition f h dBar α x u → ‖uStar - kNom x‖ ^ 2 ≤ ‖u - kNom x‖ ^ 2) :=
  rfl

/-- Characterization of `Dynamics.IsSafetyFilterMinimizer`. -/
@[simp, grind =]
theorem isSafetyFilterMinimizer_iff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup U] (f : E → U → E) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (kNom : E → U) (x : E) (uStar : U) :
    IsSafetyFilterMinimizer f h dBar α kNom x uStar ↔
      0 ≤ cbfCondition f h dBar α x uStar ∧
        ∀ u, 0 ≤ cbfCondition f h dBar α x u → ‖uStar - kNom x‖ ^ 2 ≤ ‖u - kNom x‖ ^ 2 :=
  Iff.rfl

/-- Orthogonal projection of `uNom : U` onto the closed halfspace
`{u : U | β ≤ inner ℝ a u}` in a real inner product space `U`. -/
noncomputable def halfspaceProj {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (a : U) (β : ℝ) (uNom : U) : U :=
  if β ≤ inner ℝ a uNom then uNom else uNom + ((β - inner ℝ a uNom) / ‖a‖ ^ 2) • a

/-- Definitional unfolding of `Dynamics.halfspaceProj`. -/
theorem halfspaceProj_def {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (a : U) (β : ℝ) (uNom : U) :
    halfspaceProj a β uNom =
      if β ≤ inner ℝ a uNom then uNom else uNom + ((β - inner ℝ a uNom) / ‖a‖ ^ 2) • a :=
  rfl

/-- When `β ≤ inner ℝ a uNom`, `halfspaceProj a β uNom` equals `uNom`. -/
@[simp]
theorem halfspaceProj_of_le {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {a : U} {β : ℝ} {uNom : U} (h : β ≤ inner ℝ a uNom) :
    halfspaceProj a β uNom = uNom := by
  rw [halfspaceProj_def]
  split_ifs
  rfl

private lemma inner_halfspaceProj_of_lt {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {a : U} {β : ℝ} {uNom : U} (hlt : ¬ (β ≤ inner ℝ a uNom)) (ha : a ≠ 0) :
    inner ℝ a (halfspaceProj a β uNom) = β := by
  have ha2 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  rw [halfspaceProj_def]
  split_ifs
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ ha2]
  ring

/-- The halfspace projection `halfspaceProj a β uNom` lies in `{u | β ≤ inner ℝ a u}` whenever
either `uNom` already lies in the halfspace or `a ≠ 0`. -/
theorem inner_halfspaceProj_ge {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (a : U) (β : ℝ) (uNom : U) (h : β ≤ inner ℝ a uNom ∨ a ≠ 0) :
    β ≤ inner ℝ a (halfspaceProj a β uNom) := by
  by_cases hle : β ≤ inner ℝ a uNom
  · rw [halfspaceProj_of_le hle]
    exact hle
  · rw [inner_halfspaceProj_of_lt hle (h.resolve_left hle)]

private lemma inner_sub_halfspaceProj_nonneg {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {a : U} {β : ℝ} {uNom u : U}
    (hlt : ¬ (β ≤ inner ℝ a uNom)) (hu : β ≤ inner ℝ a u) :
    0 ≤ inner ℝ (u - halfspaceProj a β uNom) (halfspaceProj a β uNom - uNom) := by
  have ha : a ≠ 0 := fun ha0 ↦ by rw [ha0, inner_zero_left] at hlt hu; exact hlt hu
  have hdiff : halfspaceProj a β uNom - uNom = ((β - inner ℝ a uNom) / ‖a‖ ^ 2) • a := by
    rw [halfspaceProj_def]
    split_ifs
    exact add_sub_cancel_left _ _
  have hinner_a : inner ℝ (u - halfspaceProj a β uNom) a = inner ℝ a u - β := by
    rw [real_inner_comm, inner_sub_right, inner_halfspaceProj_of_lt hlt ha]
  rw [hdiff, inner_smul_right, hinner_a]
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr (le_of_not_ge hlt)) (sq_nonneg _))
    (sub_nonneg.mpr hu)

/-- Optimality of `Dynamics.halfspaceProj`: for every `u` with `β ≤ inner ℝ a u`,
`‖halfspaceProj a β uNom - uNom‖ ^ 2 ≤ ‖u - uNom‖ ^ 2`. -/
theorem norm_halfspaceProj_sub_sq_le {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (a : U) (β : ℝ) (uNom u : U) (hu : β ≤ inner ℝ a u) :
    ‖halfspaceProj a β uNom - uNom‖ ^ 2 ≤ ‖u - uNom‖ ^ 2 := by
  by_cases hle : β ≤ inner ℝ a uNom
  · rw [halfspaceProj_def]
    split_ifs
    rw [sub_self, norm_zero, sq, mul_zero]
    exact sq_nonneg _
  · have hinner := inner_sub_halfspaceProj_nonneg hle hu
    have hdecomp : u - uNom = (u - halfspaceProj a β uNom) + (halfspaceProj a β uNom - uNom) := by
      abel
    rw [hdecomp, norm_add_sq_real]
    nlinarith [sq_nonneg ‖u - halfspaceProj a β uNom‖]

/-- Uniqueness of the halfspace projection minimizer: if `β ≤ inner ℝ a u` and
`‖u - uNom‖ ^ 2 ≤ ‖halfspaceProj a β uNom - uNom‖ ^ 2`, then `u = halfspaceProj a β uNom`. -/
theorem eq_halfspaceProj_of_sq_le {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (a : U) (β : ℝ) (uNom u : U) (hu : β ≤ inner ℝ a u)
    (hle : ‖u - uNom‖ ^ 2 ≤ ‖halfspaceProj a β uNom - uNom‖ ^ 2) :
    u = halfspaceProj a β uNom := by
  by_cases hnom : β ≤ inner ℝ a uNom
  · rw [halfspaceProj_def] at hle ⊢
    split_ifs at hle ⊢
    rw [sub_self, norm_zero] at hle
    have hsq0 : ‖u - uNom‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  · have hinner := inner_sub_halfspaceProj_nonneg hnom hu
    have hdecomp : u - uNom = (u - halfspaceProj a β uNom) + (halfspaceProj a β uNom - uNom) := by
      abel
    rw [hdecomp, norm_add_sq_real] at hle
    have hsq0 : ‖u - halfspaceProj a β uNom‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- Closed-form minimum-norm QP safety filter for a control-affine system
`f(x, u) = f₀ x + g x u` with Hilbert input space `U`: projects `kNom x` onto the halfspace
`{u | 0 ≤ cbfCondition (fun y v ↦ f₀ y + g y v) h dBar α x u}` via the Riesz isomorphism. -/
noncomputable def affineSafetyFilter
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (f₀ : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (kNom : E → U) (x : E) : U :=
  halfspaceProj ((InnerProductSpace.toDual ℝ U).symm ((fderiv ℝ h x).comp (g x)))
    (-lieDeriv f₀ h x + ‖fderiv ℝ h x‖ * dBar - α (h x)) (kNom x)

/-- Definitional unfolding of `Dynamics.affineSafetyFilter`. -/
theorem affineSafetyFilter_def
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (f₀ : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (kNom : E → U) (x : E) :
    affineSafetyFilter f₀ g h dBar α kNom x =
      halfspaceProj ((InnerProductSpace.toDual ℝ U).symm ((fderiv ℝ h x).comp (g x)))
        (-lieDeriv f₀ h x + ‖fderiv ℝ h x‖ * dBar - α (h x)) (kNom x) :=
  rfl

private lemma cbfCondition_affine_eq_inner_sub
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (f₀ : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (x : E) (u : U) :
    cbfCondition (fun y v ↦ f₀ y + g y v) h dBar α x u =
      inner ℝ ((InnerProductSpace.toDual ℝ U).symm ((fderiv ℝ h x).comp (g x))) u -
        (-lieDeriv f₀ h x + ‖fderiv ℝ h x‖ * dBar - α (h x)) := by
  rw [cbfCondition_apply, lieDeriv_def, map_add, lieDeriv_def, InnerProductSpace.toDual_symm_apply,
    ContinuousLinearMap.comp_apply]
  ring

/-- Feasibility of `Dynamics.affineSafetyFilter`: whenever either the nominal control `kNom x`
already satisfies the CBF condition or `(fderiv ℝ h x).comp (g x) ≠ 0`, `affineSafetyFilter`
satisfies `0 ≤ cbfCondition (fun y v ↦ f₀ y + g y v) h dBar α x u*`. -/
theorem cbfCondition_affineSafetyFilter
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (f₀ : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (kNom : E → U) (x : E)
    (hfeas : 0 ≤ cbfCondition (fun y v ↦ f₀ y + g y v) h dBar α x (kNom x) ∨
      (fderiv ℝ h x).comp (g x) ≠ 0) :
    0 ≤ cbfCondition (fun y v ↦ f₀ y + g y v) h dBar α x
      (affineSafetyFilter f₀ g h dBar α kNom x) := by
  rw [cbfCondition_affine_eq_inner_sub, sub_nonneg, affineSafetyFilter_def]
  refine inner_halfspaceProj_ge _ _ _ ?_
  rcases hfeas with hnom | hne
  · left
    rw [cbfCondition_affine_eq_inner_sub, sub_nonneg] at hnom
    exact hnom
  · right
    intro ha0
    exact hne (by simpa using congrArg (InnerProductSpace.toDual ℝ U) ha0)

/-- Optimality of `Dynamics.affineSafetyFilter`: whenever either `kNom x` satisfies the CBF
condition or `(fderiv ℝ h x).comp (g x) ≠ 0`, `affineSafetyFilter f₀ g h dBar α kNom x` is a
`Dynamics.IsSafetyFilterMinimizer`. -/
theorem isSafetyFilterMinimizer_affineSafetyFilter
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (f₀ : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (kNom : E → U) (x : E)
    (hfeas : 0 ≤ cbfCondition (fun y v ↦ f₀ y + g y v) h dBar α x (kNom x) ∨
      (fderiv ℝ h x).comp (g x) ≠ 0) :
    IsSafetyFilterMinimizer (fun y v ↦ f₀ y + g y v) h dBar α kNom x
      (affineSafetyFilter f₀ g h dBar α kNom x) := by
  refine ⟨cbfCondition_affineSafetyFilter f₀ g h dBar α kNom x hfeas, fun u hu ↦ ?_⟩
  rw [cbfCondition_affine_eq_inner_sub, sub_nonneg] at hu
  rw [affineSafetyFilter_def]
  exact norm_halfspaceProj_sub_sq_le _ _ _ u hu

/-- Uniqueness of the control-affine QP safety-filter minimizer: any `u : U` satisfying
`IsSafetyFilterMinimizer (fun y v ↦ f₀ y + g y v) h dBar α kNom x u` coincides with
`affineSafetyFilter f₀ g h dBar α kNom x`. -/
theorem eq_affineSafetyFilter_of_isSafetyFilterMinimizer
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {f₀ : E → E} {g : E → U →L[ℝ] E} {h : E → ℝ} {dBar : ℝ} {α : ℝ → ℝ}
    {kNom : E → U} {x : E} {u : U}
    (hu : IsSafetyFilterMinimizer (fun y v ↦ f₀ y + g y v) h dBar α kNom x u) :
    u = affineSafetyFilter f₀ g h dBar α kNom x := by
  have hu_inner : -lieDeriv f₀ h x + ‖fderiv ℝ h x‖ * dBar - α (h x) ≤
      inner ℝ ((InnerProductSpace.toDual ℝ U).symm ((fderiv ℝ h x).comp (g x))) u := by
    have h1 := hu.1
    rw [cbfCondition_affine_eq_inner_sub, sub_nonneg] at h1
    exact h1
  have hfeas : 0 ≤ cbfCondition (fun y v ↦ f₀ y + g y v) h dBar α x (kNom x) ∨
      (fderiv ℝ h x).comp (g x) ≠ 0 := by
    by_cases hnom : 0 ≤ cbfCondition (fun y v ↦ f₀ y + g y v) h dBar α x (kNom x)
    · exact Or.inl hnom
    · right
      intro hcomp0
      rw [cbfCondition_affine_eq_inner_sub, sub_nonneg] at hnom
      have ha0 : (InnerProductSpace.toDual ℝ U).symm ((fderiv ℝ h x).comp (g x)) = 0 := by
        simp [hcomp0]
      rw [ha0, inner_zero_left] at hnom hu_inner
      exact hnom hu_inner
  have hnorm_le : ‖u - kNom x‖ ^ 2 ≤ ‖affineSafetyFilter f₀ g h dBar α kNom x - kNom x‖ ^ 2 :=
    hu.2 _ (cbfCondition_affineSafetyFilter f₀ g h dBar α kNom x hfeas)
  rw [affineSafetyFilter_def] at hnorm_le ⊢
  exact eq_halfspaceProj_of_sq_le _ _ _ u hu_inner hnorm_le

end SafetyFilter

/-! ### Concrete `EuclideanSpace ℝ (Fin 2)` Non-Vacuity and Sharpness Witnesses -/

section PlanarWitnesses

/-- Quadratic unit-disk barrier `h(x) = 1 - ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessCbfBarrier (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - ‖x‖ ^ 2

/-- Constant unstable outward drift `f₀(x) = (1, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessCbfDrift :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![1, 0]

/-- Identity control-input operator `g(x) = id` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessCbfInput :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

private lemma witnessCbfBarrier_differentiableAt (x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ witnessCbfBarrier x :=
  (differentiableAt_const (1 : ℝ)).sub (differentiableAt_id.norm_sq ℝ)

private lemma witnessCbfBarrier_continuous : Continuous witnessCbfBarrier :=
  continuous_const.sub (continuous_norm.pow 2)

private lemma witnessCbfBarrier_fderiv (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ witnessCbfBarrier x = -(2 • innerSL ℝ x) := by
  have hsub : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) - ‖y‖ ^ 2) x =
      fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) x -
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x :=
    fderiv_sub (differentiableAt_const (1 : ℝ)) (differentiableAt_id.norm_sq ℝ)
  change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) - ‖y‖ ^ 2) x = _
  rw [hsub, fderiv_const_apply, fderiv_norm_sq_apply, zero_sub]

private lemma witnessCbfBarrier_fderiv_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ witnessCbfBarrier x v = -2 * inner ℝ x v := by
  rw [witnessCbfBarrier_fderiv, neg_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul]
  ring

private lemma witnessCbf_boundary_norm_sq :
    ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  norm_num

private lemma witnessCbf_boundary_mem_safeSet :
    (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ safeSet witnessCbfBarrier := by
  rw [mem_safeSet_iff, witnessCbfBarrier, witnessCbf_boundary_norm_sq, sub_self]

/-- Positive CBF and safety-filter witness on `EuclideanSpace ℝ (Fin 2)`: with barrier
`witnessCbfBarrier x = 1 - ‖x‖ ^ 2`, unstable drift `witnessCbfDrift x = (1, 0)`, identity input
`witnessCbfInput`, linear class-$\mathcal{K}$ gain `id`, and nominal zero control `0`, the
closed-form `affineSafetyFilter` is a global CBF controller on `Set.univ`. -/
theorem witnessCbfFilter_isCbfControl :
    IsExtendedClassK (fun r : ℝ ↦ 1 * r) ∧
      IsCbfControl (fun y v ↦ witnessCbfDrift y + witnessCbfInput y v)
        witnessCbfBarrier 0 (fun r : ℝ ↦ 1 * r) Set.univ
        (affineSafetyFilter witnessCbfDrift witnessCbfInput witnessCbfBarrier 0
          (fun r : ℝ ↦ 1 * r) (fun _ ↦ 0)) := by
  refine ⟨IsExtendedClassK.linear zero_lt_one, fun x _ ↦ ?_⟩
  refine cbfCondition_affineSafetyFilter witnessCbfDrift witnessCbfInput witnessCbfBarrier 0
    (fun r : ℝ ↦ 1 * r) (fun _ ↦ 0) x ?_
  by_cases hx0 : x = 0
  · left
    subst hx0
    simp [cbfCondition_apply, lieDeriv_def, witnessCbfBarrier_fderiv, witnessCbfBarrier]
  · right
    intro hcomp0
    have hval := DFunLike.congr_fun hcomp0 x
    rw [ContinuousLinearMap.comp_apply, witnessCbfInput, ContinuousLinearMap.id_apply,
      witnessCbfBarrier_fderiv_apply, real_inner_self_eq_norm_sq, zero_apply] at hval
    exact hx0 (norm_eq_zero.mp (by nlinarith [norm_nonneg x]))

/-- At the safe-set boundary point `e₀ = (1, 0)`, nominal control `0` violates the CBF condition
(`cbfCondition = -2 < 0`), whereas `affineSafetyFilter` evaluates to `-e₀ = (-1, 0)` and is the
unique `IsSafetyFilterMinimizer`. -/
theorem witnessCbfFilter_boundary_minimizer :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let kNom : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    cbfCondition (fun y v ↦ witnessCbfDrift y + witnessCbfInput y v)
        witnessCbfBarrier 0 (fun r : ℝ ↦ 1 * r) e₀ (kNom e₀) = -2 ∧
      IsSafetyFilterMinimizer (fun y v ↦ witnessCbfDrift y + witnessCbfInput y v)
        witnessCbfBarrier 0 (fun r : ℝ ↦ 1 * r) kNom e₀ (-e₀) ∧
      affineSafetyFilter witnessCbfDrift witnessCbfInput witnessCbfBarrier 0
        (fun r : ℝ ↦ 1 * r) kNom e₀ = -e₀ := by
  intro e₀ kNom
  have hhe₀ : witnessCbfBarrier e₀ = 0 := by
    rw [witnessCbfBarrier, witnessCbf_boundary_norm_sq, sub_self]
  have hlie_drift : lieDeriv witnessCbfDrift witnessCbfBarrier e₀ = -2 := by
    rw [lieDeriv_def, witnessCbfBarrier_fderiv_apply]
    change -2 * inner ℝ e₀ e₀ = -2
    rw [real_inner_self_eq_norm_sq, witnessCbf_boundary_norm_sq]
    ring
  have hnom_cbf : cbfCondition (fun y v ↦ witnessCbfDrift y + witnessCbfInput y v)
      witnessCbfBarrier 0 (fun r : ℝ ↦ 1 * r) e₀ (kNom e₀) = -2 := by
    rw [cbfCondition_apply, mul_zero, sub_zero]
    have hzero : (fun y ↦ witnessCbfDrift y + witnessCbfInput y (kNom e₀)) = witnessCbfDrift := by
      ext y i
      simp [kNom, witnessCbfInput]
    rw [hzero, hlie_drift, hhe₀, mul_zero, add_zero]
  have hneg_cbf : 0 ≤ cbfCondition (fun y v ↦ witnessCbfDrift y + witnessCbfInput y v)
      witnessCbfBarrier 0 (fun r : ℝ ↦ 1 * r) e₀ (-e₀) := by
    rw [cbfCondition_apply, mul_zero, sub_zero]
    have hzero_field : (fun y ↦ witnessCbfDrift y + witnessCbfInput y (-e₀)) = fun _ ↦ 0 := by
      ext y i
      simp [witnessCbfDrift, witnessCbfInput, e₀]
    rw [hzero_field, lieDeriv_fun_zero_field, hhe₀, mul_zero, add_zero]
  have heq_proj : affineSafetyFilter witnessCbfDrift witnessCbfInput witnessCbfBarrier 0
      (fun r : ℝ ↦ 1 * r) kNom e₀ = -e₀ := by
    rw [affineSafetyFilter_def]
    have ha_eq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
        ((fderiv ℝ witnessCbfBarrier e₀).comp (witnessCbfInput e₀)) = (-2 : ℝ) • e₀ := by
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, witnessCbfInput,
        ContinuousLinearMap.id_apply, witnessCbfBarrier_fderiv_apply, inner_smul_left]
      simp
    rw [ha_eq, hlie_drift, hhe₀, halfspaceProj_def]
    split_ifs with hnot
    · exfalso
      simp [kNom] at hnot
      norm_num at hnot
    · have he₀_norm : ‖e₀‖ ^ 2 = 1 := witnessCbf_boundary_norm_sq
      simp only [kNom, inner_zero_right, sub_zero, zero_add, norm_smul, norm_neg,
        Real.norm_eq_abs, mul_pow, he₀_norm, mul_one, smul_smul]
      norm_num
  have hcomp_ne : (fderiv ℝ witnessCbfBarrier e₀).comp (witnessCbfInput e₀) ≠ 0 := by
    intro h0
    have hv := DFunLike.congr_fun h0 e₀
    rw [ContinuousLinearMap.comp_apply, witnessCbfInput, ContinuousLinearMap.id_apply,
      witnessCbfBarrier_fderiv_apply, real_inner_self_eq_norm_sq, witnessCbf_boundary_norm_sq,
      zero_apply] at hv
    norm_num at hv
  have hmin_filter := isSafetyFilterMinimizer_affineSafetyFilter witnessCbfDrift witnessCbfInput
    witnessCbfBarrier 0 (fun r : ℝ ↦ 1 * r) kNom e₀ (Or.inr hcomp_ne)
  rw [heq_proj] at hmin_filter
  exact ⟨hnom_cbf, hmin_filter, heq_proj⟩

/-- Forward-invariance trajectory witness on `[0, 1]`: starting from the boundary point
`e₀ = (1, 0) ∈ safeSet witnessCbfBarrier`, the closed-loop trajectory
`x(t) = (1 - t / 2) • e₀` driven by `u(t) = (-3 / 2) • e₀` satisfies the CBF condition on
`(0, 1)` and remains in `safeSet witnessCbfBarrier` for all `t ∈ [0, 1]` by
`Dynamics.mem_safeSet_of_cbfCondition`. -/
theorem witnessCbfTrajectory_in_safeSet :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 - t / 2) • e₀
    let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ (-3 / 2 : ℝ) • e₀
    x 0 ∈ safeSet witnessCbfBarrier ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt x (witnessCbfDrift (x t) + witnessCbfInput (x t) (u t) + 0) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        0 ≤ cbfCondition (fun y v ↦ witnessCbfDrift y + witnessCbfInput y v)
          witnessCbfBarrier 0 (fun r : ℝ ↦ 1 * r) (x t) (u t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ safeSet witnessCbfBarrier) := by
  intro e₀ x u
  have hx0 : x 0 ∈ safeSet witnessCbfBarrier := by
    simpa [x] using witnessCbf_boundary_mem_safeSet
  have hxDeriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt x (witnessCbfDrift (x t) + witnessCbfInput (x t) (u t) + 0) t := by
    intro t _
    have hs : HasDerivAt (fun s : ℝ ↦ 1 - s / 2) (-1 / 2) t := by
      simpa only [id_eq, zero_sub, neg_div] using
        (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).div_const 2)
    refine (hs.smul_const e₀).congr_deriv ?_
    ext i
    simp only [witnessCbfDrift, witnessCbfInput, ContinuousLinearMap.id_apply, u, e₀,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_zero]
    fin_cases i <;> norm_num
  have hcbf : ∀ t ∈ Ioo (0 : ℝ) 1,
      0 ≤ cbfCondition (fun y v ↦ witnessCbfDrift y + witnessCbfInput y v)
        witnessCbfBarrier 0 (fun r : ℝ ↦ 1 * r) (x t) (u t) := by
    intro t ht
    rw [cbfCondition_apply, mul_zero, sub_zero, lieDeriv_def, witnessCbfBarrier_fderiv_apply]
    have hvel : witnessCbfDrift (x t) + witnessCbfInput (x t) (u t) = (-1 / 2 : ℝ) • e₀ := by
      ext i
      simp only [witnessCbfDrift, witnessCbfInput, ContinuousLinearMap.id_apply, u, e₀,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases i <;> norm_num
    rw [hvel, one_mul, witnessCbfBarrier]
    dsimp only [x]
    have he₀_norm : ‖e₀‖ ^ 2 = 1 := witnessCbf_boundary_norm_sq
    simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, sq_abs, mul_pow, he₀_norm]
    nlinarith [ht.1, ht.2]
  have hcont : ContinuousOn x (Icc 0 1) :=
    ((continuous_const.sub (continuous_id.div_const 2)).smul continuous_const).continuousOn
  exact ⟨hx0, hxDeriv, hcbf, mem_safeSet_of_cbfCondition (zero_le_one' ℝ)
    (IsExtendedClassK.linear zero_lt_one) hcont witnessCbfBarrier_continuous.continuousOn hx0
    hxDeriv (fun t _ ↦ witnessCbfBarrier_differentiableAt (x t)) (fun _ _ ↦ by simp) hcbf⟩

/-- Negative sharpness witness on `EuclideanSpace ℝ (Fin 2)`: omitting the CBF condition under the
unguarded nominal control `u = 0` allows the trajectory `x(t) = (1 + t) • (1, 0)` starting at
`(1, 0) ∈ safeSet witnessCbfBarrier` to exit `safeSet witnessCbfBarrier` (`x 1 ∉ safeSet`). -/
theorem witnessCbfSharpness_exits_safeSet :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 + t) • e₀
    x 0 ∈ safeSet witnessCbfBarrier ∧
      (∀ t : ℝ, HasDerivAt x (witnessCbfDrift (x t) + witnessCbfInput (x t) 0 + 0) t) ∧
      x 1 ∉ safeSet witnessCbfBarrier := by
  intro e₀ x
  refine ⟨by simpa [x] using witnessCbf_boundary_mem_safeSet, fun t ↦ ?_, ?_⟩
  · have hs : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
    refine (hs.smul_const e₀).congr_deriv ?_
    ext i
    simp [witnessCbfDrift, witnessCbfInput, e₀]
  · rw [mem_safeSet_iff, witnessCbfBarrier]
    have hnorm : ‖x 1‖ ^ 2 = 4 := by
      change ‖(1 + (1 : ℝ)) • e₀‖ ^ 2 = 4
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, witnessCbf_boundary_norm_sq]
      norm_num
    linarith

end PlanarWitnesses

end Dynamics
