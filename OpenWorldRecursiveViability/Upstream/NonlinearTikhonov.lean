/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Analysis/ODE/Tikhonov.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import OpenWorldRecursiveViability.Upstream.Compartmental

import OpenWorldRecursiveViability.Upstream.TauSingularBrouwerFixedPoint

/-!
# Tikhonov's Theorem on Singular Perturbations and Periodic-Orbit Trapping

This module formalizes **Tikhonov's theorem on singular perturbations** in finite-dimensional
real normed spaces on closed forward-invariant subsets `K : Set E` (covering both `K = Set.univ`
and compact convex domains such as `ODE.massSimplex`), together with piecewise-continuous slow-time
dependence and Brouwer fixed-point periodic-orbit trapping.

## Main declarations

- `ODE.IsAutonomousSolIn`, `ODE.IsAsymptoticallyStableIn`, `ODE.basinOfAttractionIn`
- `ODE.norm_autonomousSol_sub_le_of_lipschitzOn`, `ODE.norm_perturbed_sol_lt_of_gronwallBound_lt`,
  `ODE.exists_lipschitzOnWith_of_isCompact_of_locallyLipschitz`
- `ODE.exists_uniform_time_and_bound_of_compact_subset_basin`,
  `ODE.exists_nhd_subset_basinOfAttractionIn`
- `ODE.exists_uniform_lyapunov_contraction_on_Icc`
- `ODE.tikhonov_on_Icc`, `ODE.PiecewiseTikhonovHyp`, `ODE.tikhonov_piecewise`,
  `ODE.tikhonov_periodic_orbit`, `ODE.tikhonov_periodic_orbit_unique`
- `ODE.tikhonov_piecewise_jump_witness`, `ODE.not_isAsymptoticallyStableIn_id_witness`,
  `ODE.tikhonov_unstable_divergence_witness`
-/

section

open Filter Function Metric Real Set
open scoped NNReal Topology

namespace ODE

/-! ## 1. Autonomous Flows in `K`, Asymptotic Stability, and Basins of Attraction -/

section AutonomousDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `y : ℝ → E` is an **autonomous forward solution in `K`** of `y' = g(y)` starting at
`y₀` if `y` is continuous on `[0, ∞)`, `y 0 = y₀`, `y s ∈ K` for all `s ≥ 0`, and
`HasDerivWithinAt y (g (y s)) (Set.Ici 0) s` for all `s ≥ 0`. -/
def IsAutonomousSolIn (g : E → E) (K : Set E) (y₀ : E) (y : ℝ → E) : Prop :=
  ContinuousOn y (Ici 0) ∧ y 0 = y₀ ∧ (∀ s ≥ 0, y s ∈ K) ∧
    ∀ s ≥ 0, HasDerivWithinAt y (g (y s)) (Ici 0) s

/-- Defining equality for `ODE.IsAutonomousSolIn`. -/
theorem isAutonomousSolIn_def (g : E → E) (K : Set E) (y₀ : E) (y : ℝ → E) :
    IsAutonomousSolIn g K y₀ y = (ContinuousOn y (Ici 0) ∧ y 0 = y₀ ∧ (∀ s ≥ 0, y s ∈ K) ∧
      ∀ s ≥ 0, HasDerivWithinAt y (g (y s)) (Ici 0) s) := rfl

@[simp, grind =]
theorem isAutonomousSolIn_iff {g : E → E} {K : Set E} {y₀ : E} {y : ℝ → E} :
    IsAutonomousSolIn g K y₀ y ↔ ContinuousOn y (Ici 0) ∧ y 0 = y₀ ∧ (∀ s ≥ 0, y s ∈ K) ∧
      ∀ s ≥ 0, HasDerivWithinAt y (g (y s)) (Ici 0) s := Iff.rfl

theorem IsAutonomousSolIn.continuousOn {g : E → E} {K : Set E} {y₀ : E} {y : ℝ → E}
    (hy : IsAutonomousSolIn g K y₀ y) : ContinuousOn y (Ici 0) := hy.1

theorem IsAutonomousSolIn.apply_zero {g : E → E} {K : Set E} {y₀ : E} {y : ℝ → E}
    (hy : IsAutonomousSolIn g K y₀ y) : y 0 = y₀ := hy.2.1

theorem IsAutonomousSolIn.mem {g : E → E} {K : Set E} {y₀ : E} {y : ℝ → E}
    (hy : IsAutonomousSolIn g K y₀ y) {s : ℝ} (hs : 0 ≤ s) : y s ∈ K := hy.2.2.1 s hs

theorem IsAutonomousSolIn.hasDerivWithinAt {g : E → E} {K : Set E} {y₀ : E} {y : ℝ → E}
    (hy : IsAutonomousSolIn g K y₀ y) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt y (g (y s)) (Ici 0) s := hy.2.2.2 s hs

theorem IsAutonomousSolIn.hasDerivAt {g : E → E} {K : Set E} {y₀ : E} {y : ℝ → E}
    (hy : IsAutonomousSolIn g K y₀ y) {s : ℝ} (hs : 0 < s) : HasDerivAt y (g (y s)) s :=
  (hy.hasDerivWithinAt hs.le).hasDerivAt (Ici_mem_nhds hs)

theorem IsAutonomousSolIn.congr_on {g₁ g₂ : E → E} {K : Set E} {y₀ : E} {y : ℝ → E}
    (hy : IsAutonomousSolIn g₁ K y₀ y) (h : ∀ x ∈ K, g₁ x = g₂ x) :
    IsAutonomousSolIn g₂ K y₀ y :=
  ⟨hy.continuousOn, hy.apply_zero, fun _ hs ↦ hy.mem hs,
    fun s hs ↦ h (y s) (hy.mem hs) ▸ hy.hasDerivWithinAt hs⟩

/-- Forward time-shift invariance of `ODE.IsAutonomousSolIn`. -/
theorem IsAutonomousSolIn.shift {g : E → E} {K : Set E} {y₀ : E} {y : ℝ → E}
    (hy : IsAutonomousSolIn g K y₀ y) {T : ℝ} (hT : 0 ≤ T) :
    IsAutonomousSolIn g K (y T) (fun s ↦ y (s + T)) := by
  have hm : MapsTo (fun s : ℝ ↦ s + T) (Ici 0) (Ici 0) := fun _ hs ↦ add_nonneg hs hT
  refine ⟨hy.continuousOn.comp (continuous_id.add continuous_const).continuousOn hm,
    by simp, fun s hs ↦ hy.mem (add_nonneg hs hT), fun s hs ↦ ?_⟩
  simpa only [one_smul, Function.comp_def] using (hy.hasDerivWithinAt (add_nonneg hs hT)).scomp s
    ((hasDerivAt_id' s).add_const T).hasDerivWithinAt hm

/-- The constant curve at an equilibrium in `K` is an autonomous forward solution in `K`. -/
theorem isAutonomousSolIn_const {g : E → E} {K : Set E} {x₀ : E}
    (hx₀ : x₀ ∈ K) (hg : g x₀ = 0) : IsAutonomousSolIn g K x₀ (fun _ ↦ x₀) :=
  ⟨continuousOn_const, rfl, fun _ _ ↦ hx₀, fun s _ ↦ hg ▸ (hasDerivWithinAt_const s (Ici 0) x₀)⟩

/-- An equilibrium `x₀ ∈ K` is **asymptotically stable in `K`** for `y' = g(y)` if `g x₀ = 0`,
`x₀` is Lyapunov stable for autonomous solutions in `K`, and every autonomous solution in `K`
starting sufficiently close to `x₀` converges to `x₀` as `s → ∞`. -/
def IsAsymptoticallyStableIn (g : E → E) (K : Set E) (x₀ : E) : Prop :=
  x₀ ∈ K ∧ g x₀ = 0 ∧
  (∀ r > 0, ∃ ρ > 0, ∀ y₀ ∈ K, ‖y₀ - x₀‖ ≤ ρ →
    ∀ y, IsAutonomousSolIn g K y₀ y → ∀ s ≥ 0, ‖y s - x₀‖ < r) ∧
  (∃ δ₀ > 0, ∀ y₀ ∈ K, ‖y₀ - x₀‖ ≤ δ₀ →
    ∀ y, IsAutonomousSolIn g K y₀ y → Tendsto y atTop (𝓝 x₀))

/-- Defining equality for `ODE.IsAsymptoticallyStableIn`. -/
theorem isAsymptoticallyStableIn_def (g : E → E) (K : Set E) (x₀ : E) :
    IsAsymptoticallyStableIn g K x₀ = (x₀ ∈ K ∧ g x₀ = 0 ∧
      (∀ r > 0, ∃ ρ > 0, ∀ y₀ ∈ K, ‖y₀ - x₀‖ ≤ ρ →
        ∀ y, IsAutonomousSolIn g K y₀ y → ∀ s ≥ 0, ‖y s - x₀‖ < r) ∧
      (∃ δ₀ > 0, ∀ y₀ ∈ K, ‖y₀ - x₀‖ ≤ δ₀ →
        ∀ y, IsAutonomousSolIn g K y₀ y → Tendsto y atTop (𝓝 x₀))) := rfl

@[simp, grind =]
theorem isAsymptoticallyStableIn_iff {g : E → E} {K : Set E} {x₀ : E} :
    IsAsymptoticallyStableIn g K x₀ ↔ x₀ ∈ K ∧ g x₀ = 0 ∧
      (∀ r > 0, ∃ ρ > 0, ∀ y₀ ∈ K, ‖y₀ - x₀‖ ≤ ρ →
        ∀ y, IsAutonomousSolIn g K y₀ y → ∀ s ≥ 0, ‖y s - x₀‖ < r) ∧
      (∃ δ₀ > 0, ∀ y₀ ∈ K, ‖y₀ - x₀‖ ≤ δ₀ →
        ∀ y, IsAutonomousSolIn g K y₀ y → Tendsto y atTop (𝓝 x₀)) := Iff.rfl

theorem IsAsymptoticallyStableIn.mem {g : E → E} {K : Set E} {x₀ : E}
    (h : IsAsymptoticallyStableIn g K x₀) : x₀ ∈ K := h.1

theorem IsAsymptoticallyStableIn.eq_zero {g : E → E} {K : Set E} {x₀ : E}
    (h : IsAsymptoticallyStableIn g K x₀) : g x₀ = 0 := h.2.1

theorem IsAsymptoticallyStableIn.lyapunov_stable {g : E → E} {K : Set E} {x₀ : E}
    (h : IsAsymptoticallyStableIn g K x₀) {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ∀ y₀ ∈ K, ‖y₀ - x₀‖ ≤ ρ →
      ∀ y, IsAutonomousSolIn g K y₀ y → ∀ s ≥ 0, ‖y s - x₀‖ < r := h.2.2.1 r hr

theorem IsAsymptoticallyStableIn.attracting {g : E → E} {K : Set E} {x₀ : E}
    (h : IsAsymptoticallyStableIn g K x₀) :
    ∃ δ₀ > 0, ∀ y₀ ∈ K, ‖y₀ - x₀‖ ≤ δ₀ →
      ∀ y, IsAutonomousSolIn g K y₀ y → Tendsto y atTop (𝓝 x₀) := h.2.2.2

/-- The **basin of attraction in `K`** of an equilibrium `x₀` for `y' = g(y)`, consisting of all
`y₀ ∈ K` admitting an autonomous forward solution in `K` tending to `x₀` as `s → ∞`. -/
def basinOfAttractionIn (g : E → E) (K : Set E) (x₀ : E) : Set E :=
  {y₀ ∈ K | ∃ y, IsAutonomousSolIn g K y₀ y ∧ Tendsto y atTop (𝓝 x₀)}

/-- Defining equality for `ODE.basinOfAttractionIn`. -/
theorem basinOfAttractionIn_def (g : E → E) (K : Set E) (x₀ : E) :
    basinOfAttractionIn g K x₀ =
      {y₀ ∈ K | ∃ y, IsAutonomousSolIn g K y₀ y ∧ Tendsto y atTop (𝓝 x₀)} := rfl

@[simp, grind =]
theorem mem_basinOfAttractionIn_iff {g : E → E} {K : Set E} {x₀ y₀ : E} :
    y₀ ∈ basinOfAttractionIn g K x₀ ↔
      y₀ ∈ K ∧ ∃ y, IsAutonomousSolIn g K y₀ y ∧ Tendsto y atTop (𝓝 x₀) := Iff.rfl

theorem IsAsymptoticallyStableIn.mem_basinOfAttractionIn {g : E → E} {K : Set E} {x₀ : E}
    (h : IsAsymptoticallyStableIn g K x₀) : x₀ ∈ basinOfAttractionIn g K x₀ :=
  ⟨h.mem, fun _ ↦ x₀, isAutonomousSolIn_const h.mem h.eq_zero, tendsto_const_nhds⟩
end AutonomousDefs

/-! ## 2. Local Grönwall Continuous Dependence and Compact Basin Contraction -/

section LocalGronwallAndBasin

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma tendsto_gronwallBound_zero (K S : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ gronwallBound p.1 K p.2 S) (𝓝 (0, 0)) (𝓝 0) := by
  have hc : Continuous (fun p : ℝ × ℝ ↦ gronwallBound p.1 K p.2 S) := by
    unfold gronwallBound
    split_ifs <;> fun_prop
  simpa only [gronwallBound_ε0_δ0] using (hc.continuousAt (x := (0, 0))).tendsto

/-- **Local Grönwall continuous dependence** for autonomous solutions staying in a set `M` on
`[0, T]` (`0 ≤ T`) where `g₁` is `L`-Lipschitz and `‖g₁ z - g₂ z‖ ≤ δ`. -/
theorem norm_autonomousSol_sub_le_of_lipschitzOn {g₁ g₂ : E → E} {K M : Set E}
    {y₀₁ y₀₂ : E} {y₁ y₂ : ℝ → E} {L : ℝ≥0} {δ T : ℝ}
    (hy₁ : IsAutonomousSolIn g₁ K y₀₁ y₁) (hy₂ : IsAutonomousSolIn g₂ K y₀₂ y₂)
    (hy₁M : ∀ s ∈ Icc 0 T, y₁ s ∈ M) (hy₂M : ∀ s ∈ Icc 0 T, y₂ s ∈ M)
    (hg₁_lip : LipschitzOnWith L g₁ M) (hpert : ∀ z ∈ M, ‖g₁ z - g₂ z‖ ≤ δ) :
    ∀ s ∈ Icc 0 T, ‖y₁ s - y₂ s‖ ≤ gronwallBound ‖y₀₁ - y₀₂‖ L δ s := fun s hs ↦ by
  simpa only [hy₁.apply_zero, hy₂.apply_zero, sub_zero] using norm_sol_sub_le_of_perturbed
    (v₁ := fun _ ↦ g₁) (v₂ := fun _ ↦ g₂) (s := fun _ ↦ M) (L := L) (δ := δ)
    (hy₁.continuousOn.mono Icc_subset_Ici_self) (fun r hr ↦ hy₁.hasDerivAt hr.1)
    (fun r hr ↦ hy₁M r (Ioo_subset_Icc_self hr)) (hy₂.continuousOn.mono Icc_subset_Ici_self)
    (fun r hr ↦ hy₂.hasDerivAt hr.1) (fun r hr ↦ hy₂M r (Ioo_subset_Icc_self hr))
    (fun _ _ u hu w hw ↦ by simpa only [dist_eq_norm] using hg₁_lip.dist_le_mul u hu w hw)
    (fun r hr ↦ hpert (y₂ r) (hy₂M r (Ioo_subset_Icc_self hr))) s hs

/-- **First-exit trapping Grönwall comparison**: if `x` solves `x' = v₁ s (x s)` and `y` solves
`y' = v₂ s (y s)` in `K` on `[0, S]` with `‖y s‖ ≤ R` on `[0, S]`, `v₁ s` is `L`-Lipschitz and
`‖v₁ s z - v₂ s z‖ ≤ δ` on `K ∩ closedBall 0 (R + r₀)`, and
`gronwallBound ‖x 0 - y 0‖ L δ S < r₀`, then `x` stays in the `r₀`-tube around `y` on `[0, S]`
and obeys the Grönwall bound throughout `[0, S]`. -/
theorem norm_perturbed_sol_lt_of_gronwallBound_lt
    {v₁ v₂ : ℝ → E → E} {K : Set E} {x y : ℝ → E} {S R r₀ δ : ℝ} {L : ℝ≥0}
    (hS : 0 ≤ S) (hr₀ : 0 < r₀) (hδ : 0 ≤ δ) (hx_cont : ContinuousOn x (Icc 0 S))
    (hx_deriv : ∀ s ∈ Ioo 0 S, HasDerivAt x (v₁ s (x s)) s) (hxK : ∀ s ∈ Icc 0 S, x s ∈ K)
    (hy_cont : ContinuousOn y (Icc 0 S)) (hy_deriv : ∀ s ∈ Ioo 0 S, HasDerivAt y (v₂ s (y s)) s)
    (hyK : ∀ s ∈ Icc 0 S, y s ∈ K) (hy_bd : ∀ s ∈ Icc 0 S, ‖y s‖ ≤ R)
    (hv₁_lip : ∀ s ∈ Ioo 0 S, LipschitzOnWith L (v₁ s) (K ∩ closedBall 0 (R + r₀)))
    (hpert : ∀ s ∈ Ioo 0 S, ∀ z ∈ K ∩ closedBall 0 (R + r₀), ‖v₁ s z - v₂ s z‖ ≤ δ)
    (hgr_lt : gronwallBound ‖x 0 - y 0‖ L δ S < r₀) :
    (∀ s ∈ Icc 0 S, ‖x s - y s‖ < r₀) ∧
      (∀ s ∈ Icc 0 S, ‖x s - y s‖ ≤ gronwallBound ‖x 0 - y 0‖ L δ s) := by
  let M₁ : Set E := K ∩ closedBall 0 (R + r₀)
  have hx_lt : ∀ s ∈ Icc 0 S, ‖x s - y s‖ < r₀ := by
    by_contra hnot; push Not at hnot
    let A : Set ℝ := {s ∈ Icc 0 S | r₀ ≤ ‖x s - y s‖}
    have hA_closed : IsClosed A :=
      (by ext s; simp [A] : Icc 0 S ∩ (fun s ↦ ‖x s - y s‖) ⁻¹' Ici r₀ = A) ▸
        ((hx_cont.sub hy_cont).norm).preimage_isClosed_of_isClosed
          isClosed_Icc (isClosed_Ici (a := r₀))
    have hA_bdd : BddBelow A := ⟨0, fun _ h ↦ h.1.1⟩
    let tStar : ℝ := sInf A
    have htStar_mem : tStar ∈ A := hA_closed.csInf_mem hnot hA_bdd
    have h0_lt : ‖x 0 - y 0‖ < r₀ := by
      have hm := gronwallBound_mono (norm_nonneg (x 0 - y 0)) hδ L.2 hS
      rw [gronwallBound_x0] at hm; exact hm.trans_lt hgr_lt
    have htStar_pos : 0 < tStar := lt_of_le_of_ne htStar_mem.1.1 fun h0 ↦ by
      have hle := htStar_mem.2; rw [← h0] at hle; linarith
    have hx_lt_Ioo : ∀ s ∈ Ioo 0 tStar, ‖x s - y s‖ < r₀ := fun s hs ↦ by
      by_contra hge; push Not at hge
      exact absurd (csInf_le hA_bdd ⟨⟨hs.1.le, hs.2.le.trans htStar_mem.1.2⟩, hge⟩)
        (not_le.mpr hs.2)
    have hxM : ∀ s ∈ Ioo 0 tStar, x s ∈ M₁ := fun s hs ↦
      ⟨hxK s ⟨hs.1.le, hs.2.le.trans htStar_mem.1.2⟩, mem_closedBall_zero_iff.mpr <|
        (norm_le_norm_add_norm_sub' _ _).trans
          (add_le_add (hy_bd s ⟨hs.1.le, hs.2.le.trans htStar_mem.1.2⟩) (hx_lt_Ioo s hs).le)⟩
    have hyM : ∀ s ∈ Ioo 0 tStar, y s ∈ M₁ := fun s hs ↦
      ⟨hyK s ⟨hs.1.le, hs.2.le.trans htStar_mem.1.2⟩, mem_closedBall_zero_iff.mpr <|
        (hy_bd s ⟨hs.1.le, hs.2.le.trans htStar_mem.1.2⟩).trans (le_add_of_nonneg_right hr₀.le)⟩
    have hsubo : Ioo 0 tStar ⊆ Ioo 0 S := fun _ hs ↦ ⟨hs.1, hs.2.trans_le htStar_mem.1.2⟩
    have hgr := norm_sol_sub_le_of_perturbed (v₁ := v₁) (v₂ := v₂) (s := fun _ ↦ M₁)
      (L := L) (δ := δ) (hx_cont.mono (Icc_subset_Icc_right htStar_mem.1.2))
      (fun s hs ↦ hx_deriv s (hsubo hs)) hxM
      (hy_cont.mono (Icc_subset_Icc_right htStar_mem.1.2))
      (fun s hs ↦ hy_deriv s (hsubo hs)) hyM
      (fun s hs u hu w hw ↦ by
        simpa only [dist_eq_norm] using (hv₁_lip s (hsubo hs)).dist_le_mul u hu w hw)
      (fun s hs ↦ hpert s (hsubo hs) (y s) (hyM s hs)) tStar ⟨htStar_pos.le, le_rfl⟩
    rw [sub_zero] at hgr
    exact absurd (htStar_mem.2.trans_lt
      ((hgr.trans (gronwallBound_mono (norm_nonneg _) hδ L.2 htStar_mem.1.2)).trans_lt hgr_lt))
      (lt_irrefl r₀)
  refine ⟨hx_lt, fun s hs ↦ ?_⟩
  have hxM : ∀ r ∈ Ioo 0 S, x r ∈ M₁ := fun r hr ↦
    ⟨hxK r (Ioo_subset_Icc_self hr), mem_closedBall_zero_iff.mpr <|
      (norm_le_norm_add_norm_sub' _ _).trans
        (add_le_add (hy_bd r (Ioo_subset_Icc_self hr)) (hx_lt r (Ioo_subset_Icc_self hr)).le)⟩
  have hyM : ∀ r ∈ Ioo 0 S, y r ∈ M₁ := fun r hr ↦
    ⟨hyK r (Ioo_subset_Icc_self hr), mem_closedBall_zero_iff.mpr <|
      (hy_bd r (Ioo_subset_Icc_self hr)).trans (le_add_of_nonneg_right hr₀.le)⟩
  simpa only [sub_zero] using norm_sol_sub_le_of_perturbed (v₁ := v₁) (v₂ := v₂)
    (s := fun _ ↦ M₁) (L := L) (δ := δ) hx_cont hx_deriv hxM hy_cont hy_deriv hyM
    (fun r hr u hu w hw ↦ by simpa only [dist_eq_norm] using (hv₁_lip r hr).dist_le_mul u hu w hw)
    (fun r hr ↦ hpert r hr (y r) (hyM r hr)) s hs

end Normed

section MetricCompact

variable {E : Type*} [NormedAddCommGroup E]

/-- Any map `g : E → E` that is locally Lipschitz on a compact subset `M ⊆ K` is globally
Lipschitz on `M`. -/
theorem exists_lipschitzOnWith_of_isCompact_of_locallyLipschitz
    {g : E → E} {K M : Set E} (hM : IsCompact M) (hMK : M ⊆ K)
    (hg_lip : ∀ x ∈ K, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (K ∩ ball x r)) :
    ∃ L : ℝ≥0, LipschitzOnWith L g M := by
  classical
  rcases M.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp [LipschitzOnWith]⟩
  have hg_cont : ContinuousOn g M := fun x hx ↦ by
    obtain ⟨r, hr, _, hlip⟩ := hg_lip x (hMK hx)
    have hcont : ContinuousWithinAt g (K ∩ ball x r) x :=
      hlip.continuousOn.continuousWithinAt ⟨hMK hx, mem_ball_self hr⟩
    rw [ContinuousWithinAt, nhdsWithin_inter_of_mem'
      (nhdsWithin_le_nhds (ball_mem_nhds x hr))] at hcont
    exact ContinuousWithinAt.mono hcont hMK
  obtain ⟨B, hB⟩ := hM.exists_bound_of_continuousOn hg_cont
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ hne.some_mem)
  choose rx hrx Lx hLipx using fun x (hx : x ∈ M) ↦ hg_lip x (hMK hx)
  obtain ⟨t, ht⟩ := hM.elim_finite_subcover (fun x : M ↦ ball x.1 (rx x.1 x.2 / 2))
    (fun _ ↦ isOpen_ball) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hrx x hx))⟩
  have ht_ne : t.Nonempty :=
    let ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht hne.some_mem); ⟨i, hi⟩
  let δ : ℝ := t.inf' ht_ne (fun i ↦ rx i.1 i.2 / 2)
  have hδ : 0 < δ := (Finset.lt_inf'_iff ht_ne).mpr fun i _ ↦ half_pos (hrx i.1 i.2)
  let Ltot : ℝ≥0 := max (t.sup' ht_ne (fun i ↦ Lx i.1 i.2))
    ⟨2 * B / δ, div_nonneg (mul_nonneg zero_le_two hB0) hδ.le⟩
  refine ⟨Ltot, LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
  rcases lt_or_ge (dist u v) δ with huv | huv
  · obtain ⟨i, hit, hui⟩ := mem_iUnion₂.mp (ht hu)
    have hvi : v ∈ ball i.1 (rx i.1 i.2) := by
      have hδi : δ ≤ rx i.1 i.2 / 2 := Finset.inf'_le _ hit
      have htri : dist v i.1 ≤ dist v u + dist u i.1 := dist_triangle v u i.1
      rw [mem_ball]; linarith [mem_ball.mp hui, dist_comm u v]
    have hli : dist (g u) (g v) ≤ (Lx i.1 i.2 : ℝ) * dist u v :=
      (hLipx i.1 i.2).dist_le_mul u ⟨hMK hu, ball_subset_ball (half_le_self (hrx i.1 i.2).le) hui⟩
        v ⟨hMK hv, hvi⟩
    have hle : (Lx i.1 i.2 : ℝ) ≤ Ltot := by
      exact_mod_cast (Finset.le_sup' (fun j : M ↦ Lx j.1 j.2) hit).trans (le_max_left _ _)
    exact hli.trans (mul_le_mul_of_nonneg_right hle dist_nonneg)
  · have hdist : dist (g u) (g v) ≤ 2 * B :=
      dist_eq_norm (g u) (g v) ▸ (norm_sub_le _ _).trans (by linarith [hB u hu, hB v hv])
    have hratio : 2 * B / δ ≤ (Ltot : ℝ) := by
      exact_mod_cast le_max_right (t.sup' ht_ne (fun i ↦ Lx i.1 i.2))
        ⟨2 * B / δ, div_nonneg (mul_nonneg zero_le_two hB0) hδ.le⟩
    exact hdist.trans <| (by field_simp [hδ.ne'] : 2 * B = (2 * B / δ) * δ).symm ▸
      mul_le_mul hratio huv hδ.le Ltot.2

end MetricCompact

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
private theorem autonomousSol_tube_of_ball {g : E → E} {K : Set E} {c : E} {yc : ℝ → E}
    (hK : IsClosed K) (hg_lip : ∀ x ∈ K, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (K ∩ ball x r))
    (hyc : IsAutonomousSolIn g K c yc) {T r₀ : ℝ} (hT : 0 ≤ T) (hr₀ : 0 < r₀) (hr₀_le : r₀ ≤ 1) :
    ∃ R ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y₀ ∈ K ∩ ball c δ, ∀ y, IsAutonomousSolIn g K y₀ y →
      (∀ s ∈ Icc 0 T, ‖y s - yc s‖ < r₀) ∧ (∀ s ∈ Icc 0 T, ‖y s‖ ≤ R + 1) := by
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    (hyc.continuousOn.mono Icc_subset_Ici_self)
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_isCompact_of_locallyLipschitz
    ((isCompact_closedBall 0 (R + 1)).of_isClosed_subset (hK.inter isClosed_closedBall)
      inter_subset_right) inter_subset_left hg_lip
  let δ : ℝ := r₀ / (2 * Real.exp ((L : ℝ) * T))
  refine ⟨R, (norm_nonneg _).trans (hR 0 ⟨le_rfl, hT⟩), δ, by positivity, fun y₀ hy₀ y hy ↦ ?_⟩
  have hgr_lt : gronwallBound ‖y 0 - yc 0‖ L 0 T < r₀ := by
    rw [gronwallBound_ε0, hy.apply_zero, hyc.apply_zero]
    have hy0_lt : ‖y₀ - c‖ < δ := by simpa only [mem_ball, dist_eq_norm] using hy₀.2
    exact (mul_le_mul_of_nonneg_right hy0_lt.le (Real.exp_pos _).le).trans_lt
      (by dsimp [δ]; field_simp; linarith)
  have htrap := norm_perturbed_sol_lt_of_gronwallBound_lt (v₁ := fun _ ↦ g) (v₂ := fun _ ↦ g)
    (K := K) (x := y) (y := yc) hT hr₀ le_rfl
    (hy.continuousOn.mono Icc_subset_Ici_self) (fun t ht ↦ hy.hasDerivAt ht.1)
    (fun t ht ↦ hy.mem ht.1) (hyc.continuousOn.mono Icc_subset_Ici_self)
    (fun t ht ↦ hyc.hasDerivAt ht.1) (fun t ht ↦ hyc.mem ht.1) hR
    (fun _ _ ↦ hL.mono (inter_subset_inter_right _ (closedBall_subset_closedBall (by linarith))))
    (fun _ _ _ _ ↦ by simp) hgr_lt
  exact ⟨htrap.1, fun s hs ↦ (norm_le_norm_add_norm_sub' _ _).trans
    (add_le_add (hR s hs) ((htrap.1 s hs).le.trans hr₀_le))⟩

/-- **Uniform finite-time contraction and trajectory bound on compact subsets of the basin**: if `K`
is closed, `g` is locally Lipschitz on `K`, `x₀` is asymptotically stable in `K`, and
`C ⊆ basinOfAttractionIn g K x₀` is compact, then for every `r > 0` there exist `S > 0` and `R ≥ 0`
such that every autonomous solution `y` in `K` starting in `C` satisfies `‖y s - x₀‖ < r` for all
`s ≥ S` and `‖y s‖ ≤ R` for all `s ≥ 0`. -/
theorem exists_uniform_time_and_bound_of_compact_subset_basin
    {g : E → E} {K C : Set E} {x₀ : E} (hK : IsClosed K)
    (hg_lip : ∀ x ∈ K, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (K ∩ ball x r))
    (hx₀ : IsAsymptoticallyStableIn g K x₀)
    (hC : IsCompact C) (hC_sub : C ⊆ basinOfAttractionIn g K x₀) {r : ℝ} (hr : 0 < r) :
    ∃ S > 0, ∃ R ≥ (0 : ℝ), ∀ y₀ ∈ C, ∀ y, IsAutonomousSolIn g K y₀ y →
      (∀ s ≥ S, ‖y s - x₀‖ < r) ∧ (∀ s ≥ 0, ‖y s‖ ≤ R) := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hC_ne
  · exact ⟨1, zero_lt_one, 0, le_rfl, fun _ h ↦ False.elim h⟩
  obtain ⟨ρ, hρ, hstab⟩ := hx₀.lyapunov_stable hr
  have hpt : ∀ c ∈ C, ∃ Sc > (0 : ℝ), ∃ Rc ≥ (0 : ℝ), ∃ δc > (0 : ℝ),
      ∀ y₀ ∈ K ∩ ball c δc, ∀ y, IsAutonomousSolIn g K y₀ y →
        (∀ s ≥ Sc, ‖y s - x₀‖ < r) ∧ (∀ s ≥ 0, ‖y s‖ ≤ Rc) := fun c hc ↦ by
    obtain ⟨_, yc, hyc, hyc_lim⟩ := hC_sub hc
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hyc_lim.eventually (Metric.ball_mem_nhds x₀ (half_pos hρ)))
    let Sc : ℝ := max N 1
    have hSc_pos : 0 < Sc := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hSc : ‖yc Sc - x₀‖ < ρ / 2 := by
      simpa only [mem_ball, dist_eq_norm] using hN Sc (le_max_left _ _)
    obtain ⟨R₀, hR₀, δc, hδc, htube⟩ := autonomousSol_tube_of_ball hK hg_lip hyc hSc_pos.le
      (lt_min zero_lt_one (half_pos hρ)) (min_le_left _ _)
    refine ⟨Sc, hSc_pos, max (R₀ + 1) (‖x₀‖ + r), le_max_of_le_left (by linarith), δc, hδc,
      fun y₀ hy₀ y hy ↦ ?_⟩
    have h1 : ‖y Sc - yc Sc‖ < ρ / 2 :=
      ((htube y₀ hy₀ y hy).1 Sc ⟨hSc_pos.le, le_rfl⟩).trans_le (min_le_right _ _)
    have hSc_close : ‖y Sc - x₀‖ ≤ ρ :=
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith)
    have hafter : ∀ s ≥ Sc, ‖y s - x₀‖ < r := fun s hs ↦ by
      simpa only [sub_add_cancel] using hstab (y Sc) (hy.mem hSc_pos.le) hSc_close _
        (hy.shift hSc_pos.le) (s - Sc) (sub_nonneg.mpr hs)
    refine ⟨hafter, fun s hs ↦ ?_⟩
    rcases le_or_gt s Sc with hle | hgt
    · exact ((htube y₀ hy₀ y hy).2 s ⟨hs, hle⟩).trans (le_max_left _ _)
    · exact ((norm_le_norm_add_norm_sub' (y s) x₀).trans
        (add_le_add_right (hafter s hgt.le).le ‖x₀‖)).trans (le_max_right _ _)
  choose Sc hSc_pos Rc hRc0 δc hδc hbound using fun c (hc : c ∈ C) ↦ hpt c hc
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun c : C ↦ ball c.1 (δc c.1 c.2))
    (fun _ ↦ isOpen_ball) (fun c hc ↦ mem_iUnion.mpr ⟨⟨c, hc⟩, mem_ball_self (hδc c hc)⟩)
  have ht_ne : t.Nonempty := let ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht hC_ne.some_mem); ⟨i, hi⟩
  refine ⟨t.sup' ht_ne (fun i ↦ Sc i.1 i.2),
    let ⟨i, hi⟩ := ht_ne; (hSc_pos i.1 i.2).trans_le (Finset.le_sup' (fun j : C ↦ Sc j.1 j.2) hi),
    t.sup' ht_ne (fun i ↦ Rc i.1 i.2),
    let ⟨i, hi⟩ := ht_ne; (hRc0 i.1 i.2).trans (Finset.le_sup' (fun j : C ↦ Rc j.1 j.2) hi),
    fun y₀ hy₀ y hy ↦ ?_⟩
  obtain ⟨i, hit, hyi⟩ := mem_iUnion₂.mp (ht hy₀)
  obtain ⟨h1, h2⟩ := hbound i.1 i.2 y₀ ⟨(hC_sub hy₀).1, hyi⟩ y hy
  exact ⟨fun s hs ↦ h1 s ((Finset.le_sup' (fun j : C ↦ Sc j.1 j.2) hit).trans hs),
    fun s hs ↦ (h2 s hs).trans (Finset.le_sup' (fun j : C ↦ Rc j.1 j.2) hit)⟩

/-- **Relative openness of the basin of attraction in `K`** around a point `y₀` admitting nearby
forward solutions in `K`. -/
theorem exists_nhd_subset_basinOfAttractionIn
    {g : E → E} {K : Set E} {x₀ y₀ : E} (hK : IsClosed K)
    (hg_lip : ∀ x ∈ K, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (K ∩ ball x r))
    (hx₀ : IsAsymptoticallyStableIn g K x₀) (hy₀ : y₀ ∈ basinOfAttractionIn g K x₀)
    (hexist : ∃ δ > 0, ∀ z ∈ K ∩ closedBall y₀ δ, ∃ w, IsAutonomousSolIn g K z w) :
    ∃ ρ > 0, K ∩ closedBall y₀ ρ ⊆ basinOfAttractionIn g K x₀ := by
  obtain ⟨-, y, hy, hy_lim⟩ := hy₀
  obtain ⟨δ₀, hδ₀, hattr⟩ := hx₀.attracting
  obtain ⟨δe, hδe, hsol⟩ := hexist
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hy_lim.eventually (Metric.ball_mem_nhds x₀ (half_pos hδ₀)))
  let T : ℝ := max N 0
  have hT0 : 0 ≤ T := le_max_right _ _
  have hT : ‖y T - x₀‖ < δ₀ / 2 := by
    simpa only [mem_ball, dist_eq_norm] using hN T (le_max_left _ _)
  obtain ⟨_, _, δt, hδt, htube⟩ := autonomousSol_tube_of_ball hK hg_lip hy hT0
    (lt_min zero_lt_one (half_pos hδ₀)) (min_le_left _ _)
  refine ⟨min δe (δt / 2), lt_min hδe (half_pos hδt), fun z hz ↦ ?_⟩
  have hz_le : dist z y₀ ≤ min δe (δt / 2) := mem_closedBall.mp hz.2
  obtain ⟨w, hw⟩ := hsol z ⟨hz.1, mem_closedBall.mpr (hz_le.trans (min_le_left _ _))⟩
  have h1 : ‖w T - y T‖ < δ₀ / 2 :=
    ((htube z ⟨hz.1, mem_ball.mpr (hz_le.trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hδt)))⟩ w hw).1 T ⟨hT0, le_rfl⟩).trans_le
      (min_le_right _ _)
  have hwT : ‖w T - x₀‖ ≤ δ₀ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith)
  have hsubT : Tendsto (fun s : ℝ ↦ s - T) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + T, fun s hs ↦ by linarith⟩
  exact ⟨hz.1, w, hw, by simpa only [Function.comp_def, sub_add_cancel] using
    (hattr (w T) (hw.mem hT0) hwT _ (hw.shift hT0)).comp hsubT⟩

end FiniteDim

end LocalGronwallAndBasin

/-! ## 3. Uniform Lyapunov Stability and Contraction Along a Slow Curve -/

section AnnulusCrossing
private lemma exists_annulus_crossing_of_continuousOn {φ : ℝ → ℝ} {S α β : ℝ}
    (hS : 0 ≤ S) (hφ : ContinuousOn φ (Icc 0 S))
    (h0 : φ 0 < α) (hαβ : α < β) (hS_gt : β < φ S) :
    ∃ t1 ≥ (0 : ℝ), ∃ t2 ≥ t1, t2 ≤ S ∧
      φ t1 = α ∧ (∀ s ∈ Icc t1 t2, α ≤ φ s ∧ φ s ≤ β) ∧ φ t2 = β := by
  let B₂ : Set ℝ := {s ∈ Icc 0 S | β ≤ φ s}
  have hB₂_closed : IsClosed B₂ := by
    have hpre := hφ.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := β))
    exact (by ext s; simp [B₂] : Icc 0 S ∩ φ ⁻¹' Ici β = B₂) ▸ hpre
  have hB₂_bdd : BddBelow B₂ := ⟨0, fun _ h ↦ h.1.1⟩
  let t2 : ℝ := sInf B₂
  have ht2_mem : t2 ∈ B₂ := hB₂_closed.csInf_mem ⟨S, ⟨hS, le_rfl⟩, hS_gt.le⟩ hB₂_bdd
  have hlt_t2 : ∀ s ∈ Ico 0 t2, φ s < β := fun s hs ↦ by
    by_contra hge; push Not at hge
    exact absurd (csInf_le hB₂_bdd ⟨⟨hs.1, hs.2.le.trans ht2_mem.1.2⟩, hge⟩) (not_le.mpr hs.2)
  have ht2_eq : φ t2 = β := by
    refine le_antisymm ?_ ht2_mem.2
    by_contra hgt; push Not at hgt
    obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc ht2_mem.1.1
      (hφ.mono (Icc_subset_Icc_right ht2_mem.1.2)) ⟨(h0.trans hαβ).le, hgt.le⟩
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · linarith
    · linarith [hlt_t2 u ⟨hu.1, hlt⟩]
  let B₁ : Set ℝ := {s ∈ Icc 0 t2 | φ s ≤ α}
  have hB₁_closed : IsClosed B₁ := by
    have hpre := (hφ.mono (Icc_subset_Icc_right ht2_mem.1.2)).preimage_isClosed_of_isClosed
      isClosed_Icc (isClosed_Iic (a := α))
    exact (by ext s; simp [B₁] : Icc 0 t2 ∩ φ ⁻¹' Iic α = B₁) ▸ hpre
  have hB₁_bdd : BddAbove B₁ := ⟨t2, fun _ h ↦ h.1.2⟩
  let t1 : ℝ := sSup B₁
  have ht1_mem : t1 ∈ B₁ := hB₁_closed.csSup_mem ⟨0, ⟨le_rfl, ht2_mem.1.1⟩, h0.le⟩ hB₁_bdd
  have hgt_t1 : ∀ s ∈ Ioc t1 t2, α < φ s := fun s hs ↦ by
    by_contra hle; push Not at hle
    exact absurd (le_csSup hB₁_bdd ⟨⟨ht1_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩) (not_le.mpr hs.1)
  have ht1_lt : t1 < t2 := lt_of_le_of_ne ht1_mem.1.2 fun hEq ↦ by
    have hle := ht1_mem.2; rw [hEq, ht2_eq] at hle; linarith
  have ht1_eq : φ t1 = α := by
    refine le_antisymm ht1_mem.2 ?_
    by_contra hlt; push Not at hlt
    obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc ht1_lt.le
      (hφ.mono (Icc_subset_Icc ht1_mem.1.1 ht2_mem.1.2)) ⟨hlt.le, (ht2_eq.symm ▸ hαβ).le⟩
    rcases eq_or_lt_of_le hu.1 with hEq | hgt
    · rw [← hEq] at hu_eq; linarith
    · linarith [hgt_t1 u ⟨hgt, hu.2⟩]
  refine ⟨t1, ht1_mem.1.1, t2, ht1_lt.le, ht2_mem.1.2, ht1_eq, fun s hs ↦ ⟨?_, ?_⟩, ht2_eq⟩
  · rcases eq_or_lt_of_le hs.1 with hEq | hgt
    · rw [← hEq, ht1_eq]
    · exact (hgt_t1 s ⟨hgt, hs.2⟩).le
  · rcases eq_or_lt_of_le hs.2 with hEq | hlt
    · rw [hEq, ht2_eq]
    · exact (hlt_t2 s ⟨ht1_mem.1.1.trans hs.1, hlt⟩).le

end AnnulusCrossing

section UniformLyapunovNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private theorem norm_frozen_sol_sub_lt
    {g : ℝ → E → E} {K : Set E} (x y : ℝ → E) {a b τ₁ τ₂ T R₀ R₁ margin δ₀ δg : ℝ} {L : ℝ≥0}
    (hτ₁ : τ₁ ∈ Icc a b) (hτ₂ : τ₂ ∈ Icc a b) (hT : 0 ≤ T)
    (hmargin : 0 < margin) (hδ₀ : 0 < δ₀) (hR_le : R₀ + margin ≤ R₁)
    (hx : IsAutonomousSolIn (g τ₁) K (x 0) x) (hy : IsAutonomousSolIn (g τ₂) K (y 0) y)
    (hy_bd : ∀ s ∈ Icc 0 T, ‖y s‖ ≤ R₀)
    (hx₀y₀ : ‖x 0 - y 0‖ < δ₀ / 2) (hτ_dist : dist τ₁ τ₂ < δg)
    (hL : LipschitzOnWith L (g τ₁) (K ∩ closedBall 0 R₁))
    (huc : ∀ p ∈ Icc a b ×ˢ (K ∩ closedBall 0 R₁),
      ∀ q ∈ Icc a b ×ˢ (K ∩ closedBall 0 R₁),
        dist p q < δg → dist (g p.1 p.2) (g q.1 q.2) < δ₀ / 2)
    (hgr : ∀ p ∈ ball (0, 0) δ₀, gronwallBound p.1 L p.2 T < margin) :
    ∀ s ∈ Icc 0 T, ‖x s - y s‖ < margin := by
  have hpair_lt : dist (‖x 0 - y 0‖, δ₀ / 2) (0, 0) < δ₀ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_nonneg (norm_nonneg _), abs_of_pos (half_pos hδ₀)]
    exact max_lt (hx₀y₀.trans (half_lt_self hδ₀)) (half_lt_self hδ₀)
  exact (norm_perturbed_sol_lt_of_gronwallBound_lt (v₁ := fun _ ↦ g τ₁) (v₂ := fun _ ↦ g τ₂)
    (K := K) (x := x) (y := y) hT hmargin (half_pos hδ₀).le
    (hx.continuousOn.mono Icc_subset_Ici_self) (fun s hs ↦ hx.hasDerivAt hs.1)
    (fun s hs ↦ hx.mem hs.1)
    (hy.continuousOn.mono Icc_subset_Ici_self) (fun s hs ↦ hy.hasDerivAt hs.1)
    (fun s hs ↦ hy.mem hs.1) hy_bd
    (fun _ _ ↦ hL.mono (inter_subset_inter_right _ (closedBall_subset_closedBall hR_le)))
    (fun _ _ z hz ↦ by
      have hzM : z ∈ K ∩ closedBall 0 R₁ := ⟨hz.1, closedBall_subset_closedBall hR_le hz.2⟩
      have hp_dist : dist (τ₁, z) (τ₂, z) < δg := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hτ_dist
      simpa only [dist_eq_norm] using (huc (τ₁, z) ⟨hτ₁, hzM⟩ (τ₂, z) ⟨hτ₂, hzM⟩ hp_dist).le)
    (hgr (‖x 0 - y 0‖, δ₀ / 2) (mem_ball.mpr hpair_lt))).1

end UniformLyapunovNormed

section UniformLyapunovCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
private theorem exists_uniform_lyapunov_on_Icc
    {g : ℝ → E → E} {K : Set E} {ξ : ℝ → E} {a b : ℝ}
    (hK : IsClosed K)
    (hg_cont : ContinuousOn (uncurry g) (Icc a b ×ˢ K))
    (hg_lip : ∀ R ≥ (0 : ℝ), ∃ L : ℝ≥0, ∀ τ ∈ Icc a b,
      LipschitzOnWith L (g τ) (K ∩ closedBall 0 R))
    (hξ_cont : ContinuousOn ξ (Icc a b))
    (hstab : ∀ τ ∈ Icc a b, IsAsymptoticallyStableIn (g τ) K (ξ τ))
    (hbasin_unif : ∃ δ_b > 0, ∀ τ ∈ Icc a b,
      K ∩ closedBall (ξ τ) δ_b ⊆ basinOfAttractionIn (g τ) K (ξ τ))
    {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ρ ≤ r / 2 ∧ ∀ τ ∈ Icc a b, ∀ y₀ ∈ K ∩ closedBall (ξ τ) ρ,
      ∀ y, IsAutonomousSolIn (g τ) K y₀ y → ∀ s ≥ 0, ‖y s - ξ τ‖ < r := by
  classical
  obtain ⟨δ_b, hδ_b, hsub_b⟩ := hbasin_unif
  obtain ⟨Mξ, hMξ⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hξ_cont
  by_contra hnot; push Not at hnot
  have hseq : ∀ n : ℕ, ∃ τ ∈ Icc a b, ∃ y₀ ∈ K ∩ closedBall (ξ τ) (min (r / 2) (1 / (n + 1 : ℝ))),
      ∃ y, IsAutonomousSolIn (g τ) K y₀ y ∧ ∃ s ≥ 0, r ≤ ‖y s - ξ τ‖ := fun n ↦
    hnot (min (r / 2) (1 / (n + 1 : ℝ))) (lt_min (half_pos hr) (by positivity)) (min_le_left _ _)
  choose τn hτn y₀n hy₀n yn hyn sn hsn_nn hsn_ge using hseq
  obtain ⟨τStar, hτStar, φ, hφ, hτ_lim⟩ := (isCompact_Icc (a := a) (b := b)).tendsto_subseq hτn
  have hξ_lim : Tendsto (fun k ↦ ξ (τn (φ k))) atTop (𝓝 (ξ τStar)) :=
    (hξ_cont.continuousWithinAt hτStar).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ_lim
        (Eventually.of_forall fun k ↦ hτn (φ k)))
  obtain ⟨ρ₁, hρ₁, hlyapStar⟩ := (hstab τStar hτStar).lyapunov_stable (r := r / 2) (half_pos hr)
  obtain ⟨δStar, hδStar, _⟩ := (hstab τStar hτStar).attracting
  let ρStar : ℝ := min (min ρ₁ δStar) (min (r / 4) δ_b)
  have hρStar : 0 < ρStar := lt_min (lt_min hρ₁ hδStar) (lt_min (by positivity) hδ_b)
  have hρStar_le_r4 : ρStar ≤ r / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hy₀_lim : Tendsto (fun k ↦ y₀n (φ k)) atTop (𝓝 (ξ τStar)) := by
    rw [Metric.tendsto_nhds] at hξ_lim ⊢
    intro ε hε
    have h2 : ∀ᶠ k in atTop, 1 / (φ k + 1 : ℝ) < ε / 2 :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).eventually
        (Iio_mem_nhds (half_pos hε))
    filter_upwards [hξ_lim (ε / 2) (half_pos hε), h2] with k hk1 hk2
    have hyn_le : dist (y₀n (φ k)) (ξ (τn (φ k))) ≤ 1 / (φ k + 1 : ℝ) :=
      (mem_closedBall.mp (hy₀n (φ k)).2).trans (min_le_right _ _)
    exact (dist_triangle _ (ξ (τn (φ k))) _).trans_lt (by linarith)
  have h_exit : ∀ᶠ k in atTop, ∃ t1 ≥ (0 : ℝ), ∃ t2 ≥ t1,
      ‖yn (φ k) t1 - ξ τStar‖ = ρStar / 2 ∧
      (∀ s ∈ Icc t1 t2, ‖yn (φ k) s - ξ τStar‖ ≤ r / 2 ∧
        ρStar / 2 ≤ ‖yn (φ k) s - ξ τStar‖) ∧
      ‖yn (φ k) t2 - ξ τStar‖ = r / 2 := by
    filter_upwards [(Metric.tendsto_nhds.mp hy₀_lim) (ρStar / 2) (half_pos hρStar),
      (Metric.tendsto_nhds.mp hξ_lim) (r / 4) (by positivity)] with k hk1 hk2
    have hsn_gt : r / 2 < ‖yn (φ k) (sn (φ k)) - ξ τStar‖ := by
      have h1 := hsn_ge (φ k)
      have h2 : ‖ξ (τn (φ k)) - ξ τStar‖ < r / 4 := by simpa only [dist_eq_norm] using hk2
      have htri : ‖yn (φ k) (sn (φ k)) - ξ (τn (φ k))‖ ≤
          ‖yn (φ k) (sn (φ k)) - ξ τStar‖ + ‖ξ (τn (φ k)) - ξ τStar‖ := by
        rw [norm_sub_rev (ξ (τn (φ k))) (ξ τStar)]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith
    have hcont_norm : ContinuousOn (fun s ↦ ‖yn (φ k) s - ξ τStar‖) (Icc 0 (sn (φ k))) :=
      (((hyn (φ k)).continuousOn.mono Icc_subset_Ici_self).sub continuousOn_const).norm
    obtain ⟨t1, ht1, t2, ht2, -, ht1_eq, hband, ht2_eq⟩ := exists_annulus_crossing_of_continuousOn
      (α := ρStar / 2) (β := r / 2) (hsn_nn (φ k)) hcont_norm
      (by rw [(hyn (φ k)).apply_zero]; simpa only [dist_eq_norm] using hk1)
      (by linarith) hsn_gt
    exact ⟨t1, ht1, t2, ht2, ht1_eq, fun s hs ↦ ⟨(hband s hs).2, (hband s hs).1⟩, ht2_eq⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h_exit
  choose t1k ht1k_nn t2k ht2k_ge ht1k_eq hband ht2k_eq using
    fun m : ℕ ↦ hN₀ (m + N₀) (Nat.le_add_left _ _)
  let zk : ℕ → E := fun m ↦ yn (φ (m + N₀)) (t1k m)
  obtain ⟨zStar, hzStar, ψ, hψ, hz_lim⟩ :=
    ((isCompact_closedBall (ξ τStar) (ρStar / 2)).of_isClosed_subset
      (hK.inter isClosed_closedBall) inter_subset_right).tendsto_subseq
      (x := zk) fun m ↦ ⟨(hyn (φ (m + N₀))).mem (ht1k_nn m),
        by rw [mem_closedBall, dist_eq_norm, ht1k_eq m]⟩
  have hzStar_norm : ‖zStar - ξ τStar‖ = ρStar / 2 :=
    tendsto_nhds_unique ((hz_lim.sub tendsto_const_nhds).norm)
      (by simpa only [Function.comp_def, zk, ht1k_eq] using tendsto_const_nhds (x := ρStar / 2))
  obtain ⟨-, w, hw, hw_lim⟩ := hsub_b τStar hτStar ⟨hzStar.1, by
    rw [mem_closedBall, dist_eq_norm, hzStar_norm]
    exact (half_le_self hρStar.le).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hw_lt_r2 : ∀ s ≥ 0, ‖w s - ξ τStar‖ < r / 2 :=
    hlyapStar zStar hzStar.1 (by
      rw [hzStar_norm]; exact (half_le_self hρStar.le).trans
        ((min_le_left _ _).trans (min_le_left _ _))) w hw
  obtain ⟨N_T, hN_T⟩ := eventually_atTop.mp
    (hw_lim.eventually (Metric.ball_mem_nhds (ξ τStar) (by positivity : 0 < ρStar / 4)))
  let T : ℝ := max N_T 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hT_lt : ‖w T - ξ τStar‖ < ρStar / 4 := by
    simpa only [mem_ball, dist_eq_norm] using hN_T T (le_max_left _ _)
  obtain ⟨sMax, hsMax, hsMax_ge⟩ := (isCompact_Icc (a := 0) (b := T)).exists_isMaxOn
    ⟨0, left_mem_Icc.mpr hT_pos.le⟩
    (((hw.continuousOn.mono Icc_subset_Ici_self).sub continuousOn_const).norm)
  let margin : ℝ := min (ρStar / 4) (r / 2 - ‖w sMax - ξ τStar‖)
  have hmargin : 0 < margin := lt_min (by positivity) (sub_pos.mpr (hw_lt_r2 sMax hsMax.1))
  let R₁ : ℝ := Mξ + r + 1
  obtain ⟨L, hL⟩ := hg_lip R₁ (by linarith [(norm_nonneg (ξ τStar)).trans (hMξ τStar hτStar)])
  have hg_uc := ((isCompact_Icc (a := a) (b := b)).prod
    ((isCompact_closedBall 0 R₁).of_isClosed_subset (hK.inter isClosed_closedBall)
      inter_subset_right)).uniformContinuousOn_of_continuous
    (hg_cont.mono (prod_mono Subset.rfl inter_subset_left))
  obtain ⟨δ₀, hδ₀, hδ₀_gr⟩ := Metric.mem_nhds_iff.mp
    ((tendsto_gronwallBound_zero (L : ℝ) T).eventually (Iio_mem_nhds hmargin))
  obtain ⟨δ_τ, hδ_τ, huc_τ⟩ := Metric.uniformContinuousOn_iff.mp hg_uc (δ₀ / 2) (half_pos hδ₀)
  have hτ_sub : Tendsto (fun j ↦ τn (φ (ψ j + N₀))) atTop (𝓝 τStar) :=
    hτ_lim.comp ((tendsto_add_atTop_nat N₀).comp hψ.tendsto_atTop)
  obtain ⟨j, hj_τ, hj_z⟩ := ((Metric.tendsto_nhds.mp hτ_sub δ_τ hδ_τ).and
    (Metric.tendsto_nhds.mp hz_lim (δ₀ / 2) (half_pos hδ₀))).exists
  set m := ψ j; set k := m + N₀
  let x : ℝ → E := fun s ↦ yn (φ k) (t1k m + s)
  have hx_sol : IsAutonomousSolIn (g (τn (φ k))) K (zk m) x := by
    simpa only [x, zk, k, add_comm (t1k m)] using (hyn (φ k)).shift (ht1k_nn m)
  have htrap := norm_frozen_sol_sub_lt x w (hτn (φ k)) hτStar hT_pos.le hmargin hδ₀
    (by have hm1 : margin ≤ ρStar / 4 := min_le_left _ _; dsimp [R₁]; linarith)
    (by simpa only [hx_sol.apply_zero] using hx_sol) (by simpa only [hw.apply_zero] using hw)
    (fun s hs ↦ (norm_le_norm_add_norm_sub' _ _).trans
      (add_le_add (hMξ τStar hτStar) (hw_lt_r2 s hs.1).le))
    (by rw [hx_sol.apply_zero, hw.apply_zero]
        simpa only [Function.comp_def, dist_eq_norm, m] using hj_z)
    hj_τ (hL (τn (φ k)) (hτn (φ k)))
    (fun p hp q hq hd ↦ by
      have h := huc_τ p hp q hq hd; rwa [uncurry_apply_pair, uncurry_apply_pair] at h) hδ₀_gr
  rcases le_or_gt (t2k m - t1k m) T with hshort | hlong
  · have hs_mem : t2k m - t1k m ∈ Icc 0 T := ⟨sub_nonneg.mpr (ht2k_ge m), hshort⟩
    have hwx : ‖w (t2k m - t1k m) - ξ τStar‖ ≤ ‖w sMax - ξ τStar‖ := hsMax_ge hs_mem
    have hxt2 : ‖x (t2k m - t1k m) - ξ τStar‖ = r / 2 := by
      dsimp [x]; rw [add_sub_cancel]; exact ht2k_eq m
    have htri := norm_sub_le_norm_sub_add_norm_sub (x (t2k m - t1k m)) (w (t2k m - t1k m)) (ξ τStar)
    linarith [htrap _ hs_mem, min_le_right (ρStar / 4) (r / 2 - ‖w sMax - ξ τStar‖)]
  · have hge : ρStar / 2 ≤ ‖x T - ξ τStar‖ := (hband m (t1k m + T) ⟨by linarith, by linarith⟩).2
    have htri := norm_sub_le_norm_sub_add_norm_sub (x T) (w T) (ξ τStar)
    linarith [htrap T ⟨hT_pos.le, le_rfl⟩, min_le_left (ρStar / 4) (r / 2 - ‖w sMax - ξ τStar‖)]

/-- **Uniform Lyapunov stability and finite-time contraction along a continuous curve of
asymptotically stable equilibria on `[a, b]`**: under `(SP2.1)`–`(SP2.2)` on closed `K`, for every
`r > 0` there exist `ρ > 0` (`ρ ≤ min (r / 2) δ_b`) and `S > 0` such that every frozen solution `y`
starting in `K ∩ closedBall (ξ τ) ρ` satisfies `‖y s - ξ τ‖ < r / 2` on `[0, S]` and
`‖y S - ξ τ‖ ≤ ρ / 4`. -/
theorem exists_uniform_lyapunov_contraction_on_Icc
    {g : ℝ → E → E} {K : Set E} {ξ : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hK : IsClosed K)
    (hg_cont : ContinuousOn (uncurry g) (Icc a b ×ˢ K))
    (hg_lip : ∀ R ≥ (0 : ℝ), ∃ L : ℝ≥0, ∀ τ ∈ Icc a b, LipschitzOnWith L (g τ) (K ∩ closedBall 0 R))
    (hξ_cont : ContinuousOn ξ (Icc a b))
    (hstab : ∀ τ ∈ Icc a b, IsAsymptoticallyStableIn (g τ) K (ξ τ))
    (hbasin_unif : ∃ δ_b > 0, ∀ τ ∈ Icc a b,
      K ∩ closedBall (ξ τ) δ_b ⊆ basinOfAttractionIn (g τ) K (ξ τ))
    {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ρ ≤ min (r / 2) hbasin_unif.choose ∧ ∃ S > 0,
      ∀ τ ∈ Icc a b, ∀ y₀ ∈ K ∩ closedBall (ξ τ) ρ, ∀ y, IsAutonomousSolIn (g τ) K y₀ y →
        (∀ s ∈ Icc 0 S, ‖y s - ξ τ‖ < r / 2) ∧ ‖y S - ξ τ‖ ≤ ρ / 4 := by
  classical
  have hsub_b := hbasin_unif.choose_spec.2
  have hδ_b : 0 < hbasin_unif.choose := hbasin_unif.choose_spec.1
  obtain ⟨Mξ, hMξ⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hξ_cont
  obtain ⟨ρ₀, hρ₀, -, hlyap_r2⟩ := exists_uniform_lyapunov_on_Icc hK hg_cont hg_lip hξ_cont hstab
    hbasin_unif (r := r / 2) (half_pos hr)
  let ρ : ℝ := min ρ₀ (min (r / 2) hbasin_unif.choose)
  have hρ : 0 < ρ := lt_min hρ₀ (lt_min (half_pos hr) hδ_b)
  have hρ_le : ρ ≤ min (r / 2) hbasin_unif.choose := min_le_right _ _
  have hρ_le_ρ₀ : ρ ≤ ρ₀ := min_le_left _ _
  have hρ_le_δb : ρ ≤ hbasin_unif.choose := hρ_le.trans (min_le_right _ _)
  obtain ⟨ρ₁, hρ₁, -, hlyap_ρ4⟩ := exists_uniform_lyapunov_on_Icc hK hg_cont hg_lip hξ_cont hstab
    hbasin_unif (r := ρ / 4) (by positivity)
  let Q : Set (ℝ × E) := {p ∈ Icc a b ×ˢ K | ‖p.2 - ξ p.1‖ ≤ ρ}
  have hQ_comp : IsCompact Q := by
    have hc : ContinuousOn (fun p : ℝ × E ↦ ‖p.2 - ξ p.1‖) (Icc a b ×ˢ K) :=
      (continuousOn_snd.sub
        (hξ_cont.comp continuousOn_fst (fun p (hp : p ∈ Icc a b ×ˢ K) ↦ hp.1))).norm
    have hQ_closed : IsClosed Q :=
      (by ext p; simp [Q] : (Icc a b ×ˢ K) ∩ (fun p : ℝ × E ↦ ‖p.2 - ξ p.1‖) ⁻¹' Iic ρ = Q) ▸
        hc.preimage_isClosed_of_isClosed (isClosed_Icc.prod hK) (isClosed_Iic (a := ρ))
    exact (isCompact_Icc.prod (isCompact_closedBall 0 (Mξ + ρ))).of_isClosed_subset hQ_closed
      fun p hp ↦ ⟨hp.1.1, mem_closedBall_zero_iff.mpr <|
        (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hMξ p.1 hp.1.1) hp.2)⟩
  let R₁ : ℝ := Mξ + r + 1
  obtain ⟨L, hL⟩ := hg_lip R₁
    (by linarith [(norm_nonneg (ξ a)).trans (hMξ a (left_mem_Icc.mpr hab))])
  have hg_uc := ((isCompact_Icc (a := a) (b := b)).prod
    ((isCompact_closedBall 0 R₁).of_isClosed_subset (hK.inter isClosed_closedBall)
      inter_subset_right)).uniformContinuousOn_of_continuous
    (hg_cont.mono (prod_mono Subset.rfl inter_subset_left))
  have hξ_uc := (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous hξ_cont
  have hpt : ∀ p ∈ Q, ∃ Sp > (0 : ℝ), ∃ δp > (0 : ℝ),
      ∀ q ∈ Q ∩ ball p δp, ∀ y, IsAutonomousSolIn (g q.1) K q.2 y →
        ∀ s ≥ Sp, ‖y s - ξ q.1‖ ≤ ρ / 4 := fun p hp ↦ by
    obtain ⟨-, yp, hyp, hyp_lim⟩ := hsub_b p.1 hp.1.1 ⟨hp.1.2, mem_closedBall.mpr
      (by simpa only [dist_eq_norm] using hp.2.trans hρ_le_δb)⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hyp_lim.eventually (Metric.ball_mem_nhds (ξ p.1) (by positivity : 0 < ρ₁ / 3)))
    let Sp : ℝ := max N 1
    have hSp_pos : 0 < Sp := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hSp_lt : ‖yp Sp - ξ p.1‖ < ρ₁ / 3 := by
      simpa only [mem_ball, dist_eq_norm] using hN Sp (le_max_left _ _)
    let margin : ℝ := min 1 (ρ₁ / 3)
    have hmargin : 0 < margin := lt_min zero_lt_one (by positivity)
    obtain ⟨δ₀, hδ₀, hδ₀_gr⟩ := Metric.mem_nhds_iff.mp
      ((tendsto_gronwallBound_zero (L : ℝ) Sp).eventually (Iio_mem_nhds hmargin))
    obtain ⟨δg, hδg, huc_g⟩ := Metric.uniformContinuousOn_iff.mp hg_uc (δ₀ / 2) (half_pos hδ₀)
    obtain ⟨δξ, hδξ, huc_ξ⟩ := Metric.uniformContinuousOn_iff.mp hξ_uc (ρ₁ / 3) (by positivity)
    let δp : ℝ := min (min δg δξ) (δ₀ / 2)
    refine ⟨Sp, hSp_pos, δp, lt_min (lt_min hδg hδξ) (half_pos hδ₀), fun q hq y hy s hs ↦ ?_⟩
    have hq_dist : dist q p < δp := mem_ball.mp hq.2
    have hq1_dist : dist q.1 p.1 < δp :=
      (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq] using hq_dist)
    have hq2_dist : dist q.2 p.2 < δp :=
      (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq] using hq_dist)
    have htrap := norm_frozen_sol_sub_lt y yp hq.1.1.1 hp.1.1 hSp_pos.le hmargin hδ₀
      (by have hm1 : margin ≤ 1 := min_le_left _ _; dsimp [R₁]; linarith)
      (by simpa only [hy.apply_zero] using hy) (by simpa only [hyp.apply_zero] using hyp)
      (fun u hu ↦ (norm_le_norm_add_norm_sub' _ _).trans <| add_le_add (hMξ p.1 hp.1.1)
        (hlyap_r2 p.1 hp.1.1 p.2 ⟨hp.1.2, mem_closedBall.mpr
          (by simpa only [dist_eq_norm] using hp.2.trans hρ_le_ρ₀)⟩ yp hyp u hu.1).le)
      (by rw [hy.apply_zero, hyp.apply_zero, ← dist_eq_norm]
          exact hq2_dist.trans_le (min_le_right _ _))
      (hq1_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _))) (hL q.1 hq.1.1.1)
      (fun u hu v hv hd ↦ by
        have h := huc_g u hu v hv hd; rwa [uncurry_apply_pair, uncurry_apply_pair] at h) hδ₀_gr
    have hξ_close : ‖ξ q.1 - ξ p.1‖ < ρ₁ / 3 := by
      simpa only [dist_eq_norm] using huc_ξ q.1 hq.1.1.1 p.1 hp.1.1
        (hq1_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hySp_close : ‖y Sp - ξ q.1‖ ≤ ρ₁ := by
      have h1 := (htrap Sp ⟨hSp_pos.le, le_rfl⟩).trans_le (min_le_right _ _)
      have htri1 := norm_sub_le_norm_sub_add_norm_sub (y Sp) (yp Sp) (ξ p.1)
      have htri2 := norm_sub_le_norm_sub_add_norm_sub (y Sp) (ξ p.1) (ξ q.1)
      rw [norm_sub_rev (ξ p.1) (ξ q.1)] at htri2; linarith
    have hsh := hlyap_ρ4 q.1 hq.1.1.1 (y Sp) ⟨hy.mem hSp_pos.le,
      mem_closedBall.mpr (by simpa only [dist_eq_norm] using hySp_close)⟩
      _ (hy.shift hSp_pos.le) (s - Sp) (sub_nonneg.mpr hs)
    exact (by simpa only [sub_add_cancel] using hsh : ‖y s - ξ q.1‖ < ρ / 4).le
  choose Sp hSp_pos δp hδp hbound using fun p (hp : p ∈ Q) ↦ hpt p hp
  obtain ⟨t, ht⟩ := hQ_comp.elim_finite_subcover (fun p : Q ↦ ball p.1 (δp p.1 p.2))
    (fun _ ↦ isOpen_ball) (fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (hδp p hp)⟩)
  have hQ_ne : Q.Nonempty := ⟨(a, ξ a),
    ⟨left_mem_Icc.mpr hab, (hstab a (left_mem_Icc.mpr hab)).mem⟩,
    by simpa only [sub_self, norm_zero] using hρ.le⟩
  have ht_ne : t.Nonempty := let ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht hQ_ne.some_mem); ⟨i, hi⟩
  refine ⟨ρ, hρ, hρ_le, t.sup' ht_ne (fun i ↦ Sp i.1 i.2),
    let ⟨i, hi⟩ := ht_ne; (hSp_pos i.1 i.2).trans_le (Finset.le_sup' (fun j : Q ↦ Sp j.1 j.2) hi),
    fun τ hτ y₀ hy₀ y hy ↦ ⟨fun s hs ↦ ?_, ?_⟩⟩
  · exact hlyap_r2 τ hτ y₀ ⟨hy₀.1, mem_closedBall.mpr ((mem_closedBall.mp hy₀.2).trans hρ_le_ρ₀)⟩
      y hy s hs.1
  · have hq : (τ, y₀) ∈ Q := ⟨⟨hτ, hy₀.1⟩, by simpa only [mem_closedBall, dist_eq_norm] using hy₀.2⟩
    obtain ⟨i, hit, hqi⟩ := mem_iUnion₂.mp (ht hq)
    exact hbound i.1 i.2 (τ, y₀) ⟨hq, hqi⟩ y hy _ (Finset.le_sup' (fun j : Q ↦ Sp j.1 j.2) hit)

end UniformLyapunovCurve

/-! ## 4. Single-Interval Tikhonov Theorem -/

section SingleIntervalNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rescaled fast-time comparison: if `η` solves `η'(τ) = ε⁻¹ • f τ (η τ) ε` in `K` on
`[t₀, t₀ + ε S]` (`0 < ε`, `0 ≤ S`) and `y` is an autonomous solution of `y' = f t₀ y 0` in `K`
starting at `η t₀` with `‖y s‖ ≤ R` on `[0, S]`, `f τ · ε` is `L`-Lipschitz and
`‖f τ z ε - f t₀ z 0‖ ≤ δ` on `K ∩ closedBall 0 (R + r₀)`, and
`gronwallBound 0 L δ S < r₀`, then `‖η (t₀ + ε s) - y s‖ < r₀` for all `s ∈ [0, S]`. -/
private theorem norm_fast_rescaled_sub_lt {f : ℝ → E → ℝ → E} {K : Set E}
    {η y : ℝ → E} {a b t₀ S R r₀ δ ε : ℝ} {L : ℝ≥0}
    (hS : 0 ≤ S) (hr₀ : 0 < r₀) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (ht₀_a : a ≤ t₀) (ht₀_b : t₀ + ε * S ≤ b)
    (hη_cont : ContinuousOn η (Icc a b))
    (hη_deriv : ∀ τ ∈ Ioo a b, HasDerivAt η (ε⁻¹ • f τ (η τ) ε) τ)
    (hηK : ∀ τ ∈ Icc a b, η τ ∈ K)
    (hy : IsAutonomousSolIn (fun z ↦ f t₀ z 0) K (η t₀) y)
    (hy_bd : ∀ s ∈ Icc 0 S, ‖y s‖ ≤ R)
    (hf_lip : ∀ τ ∈ Icc t₀ (t₀ + ε * S),
      LipschitzOnWith L (fun z ↦ f τ z ε) (K ∩ closedBall 0 (R + r₀)))
    (hf_pert : ∀ τ ∈ Icc t₀ (t₀ + ε * S), ∀ z ∈ K ∩ closedBall 0 (R + r₀),
      ‖f τ z ε - f t₀ z 0‖ ≤ δ)
    (hgr_lt : gronwallBound 0 L δ S < r₀) :
    ∀ s ∈ Icc 0 S, ‖η (t₀ + ε * s) - y s‖ < r₀ := by
  let x : ℝ → E := fun s ↦ η (t₀ + ε * s)
  have hmaps : MapsTo (fun s : ℝ ↦ t₀ + ε * s) (Icc 0 S) (Icc a b) := fun s hs ↦
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hmaps_Ioo : MapsTo (fun s : ℝ ↦ t₀ + ε * s) (Ioo 0 S) (Ioo a b) := fun s hs ↦
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hx_cont : ContinuousOn x (Icc 0 S) :=
    hη_cont.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hmaps
  have hx_deriv : ∀ s ∈ Ioo 0 S, HasDerivAt x (f (t₀ + ε * s) (x s) ε) s := fun s hs ↦ by
    have haff : HasDerivAt (fun u : ℝ ↦ t₀ + ε * u) ε s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).const_mul ε).const_add t₀
    have hc := (hη_deriv (t₀ + ε * s) (hmaps_Ioo hs)).scomp s haff
    simpa only [Function.comp_def, smul_smul, mul_inv_cancel₀ hε.ne', one_smul] using hc
  have hx0 : x 0 - y 0 = 0 := by simp [x, hy.apply_zero]
  have htrap := norm_perturbed_sol_lt_of_gronwallBound_lt
    (v₁ := fun s z ↦ f (t₀ + ε * s) z ε) (v₂ := fun _ z ↦ f t₀ z 0)
    (K := K) (x := x) (y := y) hS hr₀ hδ hx_cont hx_deriv
    (fun s hs ↦ hηK (t₀ + ε * s) (hmaps hs))
    (hy.continuousOn.mono Icc_subset_Ici_self) (fun s hs ↦ hy.hasDerivAt hs.1)
    (fun s hs ↦ hy.mem hs.1) hy_bd
    (fun s hs ↦ hf_lip (t₀ + ε * s) ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)
    (fun s hs z hz ↦ hf_pert (t₀ + ε * s) ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩ z hz)
    (by simpa only [hx0, norm_zero] using hgr_lt)
  exact htrap.1

end SingleIntervalNormed

section SingleIntervalTikhonov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Single-interval Tikhonov Theorem**: on `[a, b]` (`a < b`) with closed `K : Set E`, under
joint continuity, bounded-set Lipschitz regularity, `(SP2.1)`–`(SP2.2)`, and compact
`C ⊆ basinOfAttractionIn (fun y ↦ f a y 0) K (ξ a)`, for every `ν > 0` (`a + ν ≤ b`) and `r > 0`
there is `ε₀ > 0` such that every trajectory `η` in `K` starting in `C` satisfies
`‖η τ - ξ τ‖ < r` on `[a + ν, b]` for all `ε ∈ (0, ε₀)`. -/
theorem tikhonov_on_Icc
    {f : ℝ → E → ℝ → E} {K C : Set E} {ξ : ℝ → E} {a b ε_max : ℝ}
    (hab : a < b) (hε_max : 0 < ε_max) (hK : IsClosed K)
    (hf_cont : ContinuousOn (fun p : (ℝ × E) × ℝ ↦ f p.1.1 p.1.2 p.2)
      ((Icc a b ×ˢ K) ×ˢ Icc 0 ε_max))
    (hf_lip : ∀ R ≥ (0 : ℝ), ∃ L : ℝ≥0, ∀ τ ∈ Icc a b, ∀ ε ∈ Icc 0 ε_max,
      LipschitzOnWith L (fun y ↦ f τ y ε) (K ∩ closedBall 0 R))
    (hξ_cont : ContinuousOn ξ (Icc a b))
    (hstab : ∀ τ ∈ Icc a b, IsAsymptoticallyStableIn (fun y ↦ f τ y 0) K (ξ τ))
    (hbasin_unif : ∃ δ_b > 0, ∀ τ ∈ Icc a b,
      K ∩ closedBall (ξ τ) δ_b ⊆ basinOfAttractionIn (fun y ↦ f τ y 0) K (ξ τ))
    (hC : IsCompact C) (hC_sub : C ⊆ basinOfAttractionIn (fun y ↦ f a y 0) K (ξ a))
    {ν r : ℝ} (hν : 0 < ν) (hνb : a + ν ≤ b) (hr : 0 < r) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ η : ℝ → E,
      ContinuousOn η (Icc a b) → (∀ τ ∈ Icc a b, η τ ∈ K) → η a ∈ C →
      (∀ τ ∈ Ioo a b, HasDerivAt η (ε⁻¹ • f τ (η τ) ε) τ) →
      ∀ τ ∈ Icc (a + ν) b, ‖η τ - ξ τ‖ < r := by
  classical
  have hg_cont : ContinuousOn (uncurry fun τ y ↦ f τ y 0) (Icc a b ×ˢ K) :=
    hf_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hp ↦ ⟨hp, left_mem_Icc.mpr hε_max.le⟩
  have hg_lip : ∀ R ≥ (0 : ℝ), ∃ L : ℝ≥0, ∀ τ ∈ Icc a b,
      LipschitzOnWith L (fun y ↦ f τ y 0) (K ∩ closedBall 0 R) := fun R hR ↦
    let ⟨L, hL⟩ := hf_lip R hR; ⟨L, fun τ hτ ↦ hL τ hτ 0 (left_mem_Icc.mpr hε_max.le)⟩
  obtain ⟨ρ, hρ, hρ_le, S, hS_pos, hstep⟩ :=
    exists_uniform_lyapunov_contraction_on_Icc hab.le hK hg_cont hg_lip hξ_cont hstab hbasin_unif hr
  have hρ_le_r2 : ρ ≤ r / 2 := hρ_le.trans (min_le_left _ _)
  have hρ_le_δb : ρ ≤ hbasin_unif.choose := hρ_le.trans (min_le_right _ _)
  have hfa_loc : ∀ x ∈ K, ∃ r₁ > 0, ∃ L : ℝ≥0,
      LipschitzOnWith L (fun y ↦ f a y 0) (K ∩ ball x r₁) := fun x _ ↦ by
    obtain ⟨L, hL⟩ := hg_lip (‖x‖ + 1) (by positivity)
    refine ⟨1, zero_lt_one, L, (hL a (left_mem_Icc.mpr hab.le)).mono fun y hy ↦
      ⟨hy.1, mem_closedBall_zero_iff.mpr ?_⟩⟩
    have hyx : ‖y - x‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hy.2
    exact (norm_le_norm_add_norm_sub' y x).trans (add_le_add_right hyx.le ‖x‖)
  obtain ⟨S_bl, hS_bl, R_bl, hR_bl0, hbl_both⟩ :=
    exists_uniform_time_and_bound_of_compact_subset_basin hK hfa_loc
      (hstab a (left_mem_Icc.mpr hab.le)) hC hC_sub (half_pos hρ)
  have hbl_time : ∀ y₀ ∈ C, ∀ y, IsAutonomousSolIn (fun z ↦ f a z 0) K y₀ y →
      ∀ s ≥ S_bl, ‖y s - ξ a‖ < ρ / 2 := fun y₀ hy₀ y hy ↦ (hbl_both y₀ hy₀ y hy).1
  have hR_bl : ∀ y₀ ∈ C, ∀ y, IsAutonomousSolIn (fun z ↦ f a z 0) K y₀ y →
      ∀ s ∈ Icc 0 S_bl, ‖y s‖ ≤ R_bl := fun y₀ hy₀ y hy s hs ↦ (hbl_both y₀ hy₀ y hy).2 s hs.1
  obtain ⟨Mξ, hMξ⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hξ_cont
  let R_tot : ℝ := max R_bl (Mξ + r / 2) + ρ / 4 + 1
  obtain ⟨L, hL⟩ := hf_lip R_tot (by
    have : 0 ≤ max R_bl (Mξ + r / 2) := le_max_of_le_left hR_bl0
    have : 0 ≤ ρ / 4 := by positivity
    dsimp [R_tot]; linarith)
  have hf_uc := (((isCompact_Icc (a := a) (b := b)).prod
    ((isCompact_closedBall 0 R_tot).of_isClosed_subset (hK.inter isClosed_closedBall)
      inter_subset_right)).prod
    (isCompact_Icc (a := 0) (b := ε_max))).uniformContinuousOn_of_continuous
      (hf_cont.mono (prod_mono (prod_mono Subset.rfl inter_subset_left) Subset.rfl))
  have hξ_uc := (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous hξ_cont
  let S_max : ℝ := max S_bl S
  let m_gr : ℝ := min (ρ / 4) (r / 4)
  have hm_gr : 0 < m_gr := lt_min (by positivity) (by positivity)
  obtain ⟨δ_gr, hδ_gr, hδ_gr_lt⟩ := Metric.mem_nhds_iff.mp
    ((tendsto_gronwallBound_zero (L : ℝ) S_max).eventually (Iio_mem_nhds hm_gr))
  obtain ⟨δ_f, hδ_f, huc_f⟩ := Metric.uniformContinuousOn_iff.mp hf_uc (δ_gr / 2) (half_pos hδ_gr)
  obtain ⟨δ_ξ, hδ_ξ, huc_ξ⟩ := Metric.uniformContinuousOn_iff.mp hξ_uc (ρ / 4) (by positivity)
  have hS_max : 0 < S_max := lt_max_of_lt_left hS_bl
  let ε₀ : ℝ := min (min ε_max (ν / S_bl))
    (min (min (δ_f / (S_max + 1)) (δ_ξ / (S_max + 1))) δ_f)
  refine ⟨ε₀, lt_min (lt_min hε_max (div_pos hν hS_bl))
    (lt_min (lt_min (div_pos hδ_f (by positivity)) (div_pos hδ_ξ (by positivity))) hδ_f),
    fun ε hε η hη_cont hηK hηa hη_deriv ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_le_max : ε ≤ ε_max := hε.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_Sbl : ε * S_bl < ν :=
    (lt_div_iff₀ hS_bl).mp (hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hε_Smax_f : ε * S_max < δ_f := by
    have h2 : ε * (S_max + 1) < δ_f := (lt_div_iff₀ (by positivity)).mp
      (hε.2.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
    nlinarith
  have hε_Smax_ξ : ε * S_max < δ_ξ := by
    have h2 : ε * (S_max + 1) < δ_ξ := (lt_div_iff₀ (by positivity)).mp
      (hε.2.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    nlinarith
  have hε_S_ξ : ε * S < δ_ξ :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hε_pos.le).trans_lt hε_Smax_ξ
  have hε_f : ε < δ_f := hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hgr_small : ∀ S' ∈ Icc 0 S_max, gronwallBound 0 L (δ_gr / 2) S' < m_gr := fun S' hS' ↦ by
    have hm := gronwallBound_mono (δ := 0) (K := (L : ℝ)) (ε := δ_gr / 2) le_rfl
      (half_pos hδ_gr).le L.2 hS'.2
    have hpair : dist ((0 : ℝ), δ_gr / 2) (0, 0) < δ_gr := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_gr),
        max_eq_right (half_pos hδ_gr).le]
      exact half_lt_self hδ_gr
    exact hm.trans_lt (hδ_gr_lt (mem_ball.mpr hpair))
  have hpert_small : ∀ t₀ ∈ Icc a b, ∀ τ ∈ Icc a b, |τ - t₀| ≤ ε * S_max →
      ∀ z ∈ K ∩ closedBall 0 R_tot, ‖f τ z ε - f t₀ z 0‖ ≤ δ_gr / 2 :=
    fun t₀ ht₀ τ hτ hdist z hz ↦ by
      have hp_dist : dist ((τ, z), ε) ((t₀, z), 0) < δ_f := by
        rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
          Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        exact max_lt (hdist.trans_lt hε_Smax_f) hε_f
      simpa only [dist_eq_norm] using
        (huc_f ((τ, z), ε) ⟨⟨hτ, hz⟩, ⟨hε_pos.le, hε_le_max⟩⟩
          ((t₀, z), 0) ⟨⟨ht₀, hz⟩, left_mem_Icc.mpr hε_max.le⟩ hp_dist).le
  obtain ⟨-, y_bl, hy_bl, -⟩ := hC_sub hηa
  have hR_bl_le : R_bl + m_gr ≤ R_tot := by
    dsimp [R_tot]; linarith [le_max_left R_bl (Mξ + r / 2), min_le_left (ρ / 4) (r / 4)]
  have hbl_close : ‖η (a + ε * S_bl) - y_bl S_bl‖ < m_gr :=
    norm_fast_rescaled_sub_lt (f := f) (K := K) (η := η) (y := y_bl)
      hS_bl.le hm_gr (half_pos hδ_gr).le hε_pos le_rfl (by linarith) hη_cont hη_deriv hηK
      hy_bl (hR_bl (η a) hηa y_bl hy_bl)
      (fun τ hτ ↦ (hL τ ⟨hτ.1, hτ.2.trans (by linarith)⟩ ε ⟨hε_pos.le, hε_le_max⟩).mono
        (inter_subset_inter_right _ (closedBall_subset_closedBall hR_bl_le)))
      (fun τ hτ z hz ↦ hpert_small a (left_mem_Icc.mpr hab.le) τ
        ⟨hτ.1, hτ.2.trans (by linarith)⟩
        (by rw [abs_of_nonneg (sub_nonneg.mpr hτ.1)]; nlinarith [le_max_left S_bl S, hτ.2])
        z ⟨hz.1, closedBall_subset_closedBall hR_bl_le hz.2⟩)
      (hgr_small S_bl ⟨hS_bl.le, le_max_left _ _⟩) S_bl ⟨hS_bl.le, le_rfl⟩
  have h_enter : ‖η (a + ε * S_bl) - ξ (a + ε * S_bl)‖ ≤ ρ := by
    have h2 : ‖ξ (a + ε * S_bl) - ξ a‖ < ρ / 4 := by
      have hd : dist (a + ε * S_bl) a < δ_ξ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (mul_pos hε_pos hS_bl)]
        exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hε_pos.le).trans_lt hε_Smax_ξ
      simpa only [dist_eq_norm] using huc_ξ (a + ε * S_bl) ⟨by nlinarith, by linarith⟩
        a (left_mem_Icc.mpr hab.le) hd
    have htri1 := norm_sub_le_norm_sub_add_norm_sub (η (a + ε * S_bl)) (y_bl S_bl) (ξ a)
    have htri2 := norm_sub_le_norm_sub_add_norm_sub (η (a + ε * S_bl)) (ξ a) (ξ (a + ε * S_bl))
    rw [norm_sub_rev (ξ a) (ξ (a + ε * S_bl))] at htri2
    linarith [hbl_time (η a) hηa y_bl hy_bl S_bl le_rfl, hbl_close.trans_le (min_le_left _ _)]
  let t0 : ℝ := a + ε * S_bl
  have ht0_mem : t0 ∈ Icc a b := ⟨by nlinarith, by linarith⟩
  have hR_step_le : Mξ + r / 2 + m_gr ≤ R_tot := by
    dsimp [R_tot]; linarith [le_max_right R_bl (Mξ + r / 2), min_le_left (ρ / 4) (r / 4)]
  have h_advance : ∀ t₀ ∈ Icc a b, ‖η t₀ - ξ t₀‖ ≤ ρ →
      ∀ S' ∈ Icc 0 S, t₀ + ε * S' ≤ b →
        ‖η (t₀ + ε * S') - ξ (t₀ + ε * S')‖ < r ∧
        (S' = S → ‖η (t₀ + ε * S') - ξ (t₀ + ε * S')‖ ≤ ρ) := by
    intro t₀ ht₀ ht₀_ρ S' hS' h_end
    obtain ⟨-, y, hy, -⟩ := hbasin_unif.choose_spec.2 t₀ ht₀
      ⟨hηK t₀ ht₀, mem_closedBall.mpr (by simpa only [dist_eq_norm] using ht₀_ρ.trans hρ_le_δb)⟩
    have hy_contr := hstep t₀ ht₀ (η t₀)
      ⟨hηK t₀ ht₀, mem_closedBall.mpr (by simpa only [dist_eq_norm] using ht₀_ρ)⟩ y hy
    have hy_bd : ∀ s ∈ Icc 0 S', ‖y s‖ ≤ Mξ + r / 2 := fun s hs ↦
      (norm_le_norm_add_norm_sub' _ _).trans <| add_le_add (hMξ t₀ ht₀)
        (hy_contr.1 s ⟨hs.1, hs.2.trans hS'.2⟩).le
    have hclose : ‖η (t₀ + ε * S') - y S'‖ < m_gr :=
      norm_fast_rescaled_sub_lt (f := f) (K := K) (η := η) (y := y)
        hS'.1 hm_gr (half_pos hδ_gr).le hε_pos ht₀.1 h_end hη_cont hη_deriv hηK
        hy hy_bd
        (fun u hu ↦ (hL u ⟨ht₀.1.trans hu.1, hu.2.trans h_end⟩ ε ⟨hε_pos.le, hε_le_max⟩).mono
          (inter_subset_inter_right _ (closedBall_subset_closedBall hR_step_le)))
        (fun u hu z hz ↦ hpert_small t₀ ht₀ u ⟨ht₀.1.trans hu.1, hu.2.trans h_end⟩
          (by rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
              nlinarith [le_max_right S_bl S, hu.2, hS'.2])
          z ⟨hz.1, closedBall_subset_closedBall hR_step_le hz.2⟩)
        (hgr_small S' ⟨hS'.1, hS'.2.trans (le_max_right _ _)⟩) S' ⟨hS'.1, le_rfl⟩
    have hξ_move : ‖ξ (t₀ + ε * S') - ξ t₀‖ < ρ / 4 := by
      have hd : dist (t₀ + ε * S') t₀ < δ_ξ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (mul_nonneg hε_pos.le hS'.1)]
        exact (mul_le_mul_of_nonneg_left hS'.2 hε_pos.le).trans_lt hε_S_ξ
      simpa only [dist_eq_norm] using huc_ξ (t₀ + ε * S')
        ⟨ht₀.1.trans (le_add_of_nonneg_right (mul_nonneg hε_pos.le hS'.1)), h_end⟩ t₀ ht₀ hd
    have htri1 := norm_sub_le_norm_sub_add_norm_sub (η (t₀ + ε * S')) (y S') (ξ t₀)
    have htri2 := norm_sub_le_norm_sub_add_norm_sub (η (t₀ + ε * S')) (ξ t₀) (ξ (t₀ + ε * S'))
    rw [norm_sub_rev (ξ t₀) (ξ (t₀ + ε * S'))] at htri2
    have hm1 : m_gr ≤ ρ / 4 := min_le_left _ _
    have hm2 : m_gr ≤ r / 4 := min_le_right _ _
    refine ⟨by linarith [hy_contr.1 S' hS'], fun hEq ↦ ?_⟩
    linarith [hEq ▸ hy_contr.2]
  have hstep_ind : ∀ n : ℕ, t0 + (n : ℝ) * (ε * S) ≤ b →
      ‖η (t0 + (n : ℝ) * (ε * S)) - ξ (t0 + (n : ℝ) * (ε * S))‖ ≤ ρ := fun n ↦ by
    induction n with
    | zero => intro _; simpa [t0] using h_enter
    | succ n ih =>
      intro hle
      set tn : ℝ := t0 + (n : ℝ) * (ε * S)
      have htn_a : a ≤ tn := ht0_mem.1.trans (le_add_of_nonneg_right (by positivity))
      have htn_next : tn + ε * S = t0 + ((n + 1 : ℕ) : ℝ) * (ε * S) := by push_cast; ring
      have htn_le : tn ≤ b :=
        (le_add_of_nonneg_right (mul_nonneg hε_pos.le hS_pos.le)).trans (htn_next.symm ▸ hle)
      exact htn_next ▸ (h_advance tn ⟨htn_a, htn_le⟩ (ih htn_le) S ⟨hS_pos.le, le_rfl⟩
        (htn_next ▸ hle)).2 rfl
  intro τ hτ
  have hτ_ge_t0 : t0 ≤ τ := by linarith [hτ.1]
  let n : ℕ := Nat.floor ((τ - t0) / (ε * S))
  have hstep_pos : 0 < ε * S := mul_pos hε_pos hS_pos
  set tn : ℝ := t0 + (n : ℝ) * (ε * S)
  have htn_le_τ : tn ≤ τ := by
    have := (le_div_iff₀ hstep_pos).mp
      (Nat.floor_le (div_nonneg (sub_nonneg.mpr hτ_ge_t0) hstep_pos.le)); linarith
  have hτ_lt_next : τ < tn + ε * S := by
    have := (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one ((τ - t0) / (ε * S))); linarith
  have htn_a : a ≤ tn := ht0_mem.1.trans (le_add_of_nonneg_right (by positivity))
  let S' : ℝ := (τ - tn) / ε
  have hτ_eq : tn + ε * S' = τ := by dsimp [S']; field_simp [hε_pos.ne']; ring
  exact hτ_eq ▸ (h_advance tn ⟨htn_a, htn_le_τ.trans hτ.2⟩ (hstep_ind n (htn_le_τ.trans hτ.2)) S'
    ⟨div_nonneg (sub_nonneg.mpr htn_le_τ) hε_pos.le, (div_le_iff₀ hε_pos).mpr (by linarith)⟩
    (hτ_eq ▸ hτ.2)).1

end SingleIntervalTikhonov

/-! ## 5. Piecewise-Continuous Tikhonov Theorem and Periodic-Orbit Trapping -/

section PiecewiseTikhonovDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bundled piecewise-continuous Tikhonov hypotheses on `[0, 1]` relative to a closed set `K` and
partition `0 = τ_0 < τ_1 < ... < τ_{N+1} = 1`, encoding `(SP1)` and `(SP2.1)`–`(SP2.3)`. -/
def PiecewiseTikhonovHyp {N : ℕ} (τ : Fin (N + 2) → ℝ) (K : Set E)
    (f : ℝ → E → ℝ → E) (f_ext : Fin (N + 1) → ℝ → E → ℝ → E)
    (ξ : ℝ → E) (ξ_ext : Fin (N + 1) → ℝ → E) (ε_max : ℝ) : Prop :=
  τ 0 = 0 ∧ τ (Fin.last (N + 1)) = 1 ∧ StrictMono τ ∧ 0 < ε_max ∧
  (∀ (k : Fin (N + 1)), ∀ s ∈ Ico (τ k.castSucc) (τ k.succ),
    ∀ y ∈ K, ∀ ε ∈ Icc 0 ε_max, f_ext k s y ε = f s y ε) ∧
  (∀ (k : Fin (N + 1)), ∀ s ∈ Ico (τ k.castSucc) (τ k.succ), ξ_ext k s = ξ s) ∧
  (∀ k : Fin (N + 1), ContinuousOn (fun p : (ℝ × E) × ℝ ↦ f_ext k p.1.1 p.1.2 p.2)
    ((Icc (τ k.castSucc) (τ k.succ) ×ˢ K) ×ˢ Icc 0 ε_max)) ∧
  (∀ (k : Fin (N + 1)) (R : ℝ), 0 ≤ R → ∃ L : ℝ≥0,
    ∀ s ∈ Icc (τ k.castSucc) (τ k.succ), ∀ ε ∈ Icc 0 ε_max,
      LipschitzOnWith L (fun y ↦ f_ext k s y ε) (K ∩ closedBall 0 R)) ∧
  (∀ k : Fin (N + 1), ContinuousOn (ξ_ext k) (Icc (τ k.castSucc) (τ k.succ))) ∧
  (∀ k : Fin (N + 1), ∀ s ∈ Icc (τ k.castSucc) (τ k.succ),
    IsAsymptoticallyStableIn (fun y ↦ f_ext k s y 0) K (ξ_ext k s)) ∧
  (∀ k : Fin (N + 1), ∃ δ_b > 0, ∀ s ∈ Icc (τ k.castSucc) (τ k.succ),
    K ∩ closedBall (ξ_ext k s) δ_b ⊆
      basinOfAttractionIn (fun y ↦ f_ext k s y 0) K (ξ_ext k s)) ∧
  (∀ (k : Fin (N + 1)) (hk : k.val < N),
    let kNext : Fin (N + 1) := ⟨k.val + 1, Nat.succ_lt_succ hk⟩
    ξ_ext k (τ k.succ) ∈
      basinOfAttractionIn (fun y ↦ f_ext kNext (τ k.succ) y 0) K (ξ_ext kNext (τ k.succ)) ∧
    ∃ δ_j > 0, ∀ z ∈ K ∩ closedBall (ξ_ext k (τ k.succ)) δ_j,
      ∃ w, IsAutonomousSolIn (fun y ↦ f_ext kNext (τ k.succ) y 0) K z w)

end PiecewiseTikhonovDef

section PiecewiseTikhonov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Piecewise-Continuous Tikhonov Theorem**: under `ODE.PiecewiseTikhonovHyp` on closed `K` and
compact `C ⊆ basinOfAttractionIn (fun y ↦ f 0 y 0) K (ξ 0)`, for every `ν > 0` and `r > 0` there
exists `ε₀ > 0` such that every continuous curve `η` on `[0, 1]` in `K` with `η 0 ∈ C` solving
`HasDerivAt η (ε⁻¹ • f s (η s) ε) s` on every `(τ k.castSucc, τ k.succ)` (`ε ∈ (0, ε₀)`) satisfies
`‖η s - ξ s‖ < r` on `[τ k.castSucc + ν, τ k.succ)` for all `k` and
`‖η 1 - ξ_ext (Fin.last N) 1‖ < r`. -/
theorem tikhonov_piecewise {N : ℕ}
    {τ : Fin (N + 2) → ℝ} {K : Set E} (hK : IsClosed K)
    {f : ℝ → E → ℝ → E} {f_ext : Fin (N + 1) → ℝ → E → ℝ → E}
    {ξ : ℝ → E} {ξ_ext : Fin (N + 1) → ℝ → E} {ε_max : ℝ}
    (hpw : PiecewiseTikhonovHyp τ K f f_ext ξ ξ_ext ε_max)
    {C : Set E} (hC : IsCompact C)
    (hC_sub : C ⊆ basinOfAttractionIn (fun y ↦ f 0 y 0) K (ξ 0))
    {ν r : ℝ} (hν : 0 < ν) (hr : 0 < r) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ η : ℝ → E,
      ContinuousOn η (Icc 0 1) → (∀ s ∈ Icc 0 1, η s ∈ K) → η 0 ∈ C →
      (∀ (k : Fin (N + 1)), ∀ s ∈ Ioo (τ k.castSucc) (τ k.succ),
        HasDerivAt η (ε⁻¹ • f s (η s) ε) s) →
      (∀ (k : Fin (N + 1)), ∀ s ∈ Icc (τ k.castSucc + ν) (τ k.succ),
        s < τ k.succ → ‖η s - ξ s‖ < r) ∧
      ‖η 1 - ξ_ext (Fin.last N) 1‖ < r := by
  classical
  obtain ⟨hτ₀, hτ₁, hτ_mono, hε_max, hf_eq, hξ_eq, hf_cont, hf_lip,
    hξ_cont, hstab, hbasin_unif, hjump⟩ := hpw
  have h0_lt : τ (0 : Fin (N + 1)).castSucc < τ (0 : Fin (N + 1)).succ :=
    hτ_mono Fin.castSucc_lt_succ
  have hτ0_eq : τ (0 : Fin (N + 1)).castSucc = 0 := hτ₀
  have hf0_eq : ∀ y ∈ K, f 0 y 0 = f_ext 0 0 y 0 := fun y hy ↦
    (hf_eq 0 0 ⟨hτ0_eq.le, hτ0_eq ▸ h0_lt⟩ y hy 0 (left_mem_Icc.mpr hε_max.le)).symm
  have hξ0_eq : ξ_ext 0 0 = ξ 0 := hξ_eq 0 0 ⟨hτ0_eq.le, hτ0_eq ▸ h0_lt⟩
  have hC_sub0 : C ⊆ basinOfAttractionIn (fun y ↦ f_ext 0 (τ (0 : Fin (N + 1)).castSucc) y 0) K
      (ξ_ext 0 (τ (0 : Fin (N + 1)).castSucc)) := fun y₀ hy₀ ↦ by
    obtain ⟨hy₀K, y, hy, hlim⟩ := hC_sub hy₀
    rw [hτ0_eq, hξ0_eq]; exact ⟨hy₀K, y, hy.congr_on hf0_eq, hlim⟩
  have hsub_01_all : ∀ j : Fin (N + 1), Icc (τ j.castSucc) (τ j.succ) ⊆ Icc 0 1 := fun j s hs ↦
    ⟨(hτ₀ ▸ hτ_mono.monotone (Fin.zero_le j.castSucc)).trans hs.1,
      hs.2.trans (hτ₁ ▸ hτ_mono.monotone (Fin.le_last j.succ))⟩
  have hind : ∀ (m : ℕ) (hm : m ≤ N) {r_m : ℝ}, 0 < r_m →
      ∃ ε_m > 0, ∀ ε ∈ Ioo 0 ε_m, ∀ η : ℝ → E,
        ContinuousOn η (Icc 0 1) → (∀ s ∈ Icc 0 1, η s ∈ K) → η 0 ∈ C →
        (∀ (k : Fin (N + 1)), ∀ s ∈ Ioo (τ k.castSucc) (τ k.succ),
          HasDerivAt η (ε⁻¹ • f s (η s) ε) s) →
        ∀ (j : Fin (N + 1)), j.val ≤ m →
          (∀ s ∈ Icc (τ j.castSucc + min ν ((τ j.succ - τ j.castSucc) / 2)) (τ j.succ),
            ‖η s - ξ_ext j s‖ < r_m) := by
    intro m; induction m with
    | zero =>
      intro _ r_m hr_m
      let k0 : Fin (N + 1) := 0
      have hk0_lt : τ k0.castSucc < τ k0.succ := hτ_mono Fin.castSucc_lt_succ
      obtain ⟨ε₀, hε₀, htik₀⟩ := tikhonov_on_Icc hk0_lt hε_max hK (hf_cont k0) (hf_lip k0)
        (hξ_cont k0) (hstab k0) (hbasin_unif k0) hC hC_sub0
        (ν := min ν ((τ k0.succ - τ k0.castSucc) / 2)) (lt_min hν (by linarith))
        (by have := min_le_right ν ((τ k0.succ - τ k0.castSucc) / 2); linarith) hr_m
      refine ⟨min ε₀ ε_max, lt_min hε₀ hε_max, fun ε hε η hη_cont hηK hη0 hη_deriv j hj ↦ ?_⟩
      have hj0 : j = k0 := Fin.ext (Nat.le_zero.mp hj); subst hj0
      exact htik₀ ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ η (hη_cont.mono (hsub_01_all k0))
        (fun s hs ↦ hηK s (hsub_01_all k0 hs)) (by rw [show τ k0.castSucc = 0 from hτ₀]; exact hη0)
        (fun s hs ↦ (hf_eq k0 s ⟨hs.1.le, hs.2⟩ (η s)
          (hηK s (hsub_01_all k0 (Ioo_subset_Icc_self hs)))
          ε ⟨hε.1.le, hε.2.le.trans (min_le_right _ _)⟩).symm ▸ hη_deriv k0 s hs)
    | succ m ih =>
      intro hm r_m hr_m
      have hm_lt : m < N := Nat.lt_of_succ_le hm
      let km : Fin (N + 1) := ⟨m, Nat.lt_succ_of_lt hm_lt⟩
      let kNext : Fin (N + 1) := ⟨m + 1, Nat.succ_lt_succ hm_lt⟩
      have h_next_lt : τ kNext.castSucc < τ kNext.succ := hτ_mono Fin.castSucc_lt_succ
      have hτ_match : τ kNext.castSucc = τ km.succ := by congr 1
      have hgNext_loc : ∀ x ∈ K, ∃ r₁ > 0, ∃ L : ℝ≥0,
          LipschitzOnWith L (fun y ↦ f_ext kNext (τ kNext.castSucc) y 0) (K ∩ ball x r₁) :=
        fun x _ ↦ by
          obtain ⟨L, hL⟩ := hf_lip kNext (‖x‖ + 1) (by positivity)
          refine ⟨1, zero_lt_one, L,
            (hL (τ kNext.castSucc) (left_mem_Icc.mpr h_next_lt.le) 0
              (left_mem_Icc.mpr hε_max.le)).mono fun y hy ↦ ⟨hy.1, mem_closedBall_zero_iff.mpr ?_⟩⟩
          have hyx : ‖y - x‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hy.2
          exact (norm_le_norm_add_norm_sub' y x).trans (add_le_add_right hyx.le ‖x‖)
      obtain ⟨hjump_mem, hjump_ex⟩ := hjump km hm_lt
      rw [← hτ_match] at hjump_mem hjump_ex
      obtain ⟨ρ_j, hρ_j, hC_next_sub⟩ := exists_nhd_subset_basinOfAttractionIn hK hgNext_loc
        (hstab kNext (τ kNext.castSucc) (left_mem_Icc.mpr h_next_lt.le)) hjump_mem hjump_ex
      let C_next : Set E := K ∩ closedBall (ξ_ext km (τ km.succ)) ρ_j
      have hC_next_comp : IsCompact C_next :=
        (isCompact_closedBall _ ρ_j).of_isClosed_subset (hK.inter isClosed_closedBall)
          inter_subset_right
      obtain ⟨ε_next, hε_next, htik_next⟩ := tikhonov_on_Icc h_next_lt hε_max hK (hf_cont kNext)
        (hf_lip kNext) (hξ_cont kNext) (hstab kNext) (hbasin_unif kNext)
        hC_next_comp hC_next_sub (ν := min ν ((τ kNext.succ - τ kNext.castSucc) / 2))
        (lt_min hν (by linarith))
        (by have := min_le_right ν ((τ kNext.succ - τ kNext.castSucc) / 2); linarith) hr_m
      obtain ⟨ε_prev, hε_prev, hprev⟩ := ih hm_lt.le (lt_min hr_m hρ_j)
      refine ⟨min (min ε_prev ε_next) ε_max, lt_min (lt_min hε_prev hε_next) hε_max,
        fun ε hε η hη_cont hηK hη0 hη_deriv j hj ↦ ?_⟩
      have hε_p : ε ∈ Ioo 0 ε_prev :=
        ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
      have hε_n : ε ∈ Ioo 0 ε_next :=
        ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
      rcases Nat.of_le_succ hj with hle_m | hEq_succ
      · exact fun s hs ↦ (hprev ε hε_p η hη_cont hηK hη0 hη_deriv j hle_m s hs).trans_le
          (min_le_left _ _)
      · have hj_eq : j = kNext := Fin.ext hEq_succ; subst hj_eq
        have hkm_lt : τ km.castSucc < τ km.succ := hτ_mono Fin.castSucc_lt_succ
        have h_end_mem : τ km.succ ∈
            Icc (τ km.castSucc + min ν ((τ km.succ - τ km.castSucc) / 2)) (τ km.succ) :=
          ⟨by have := min_le_right ν ((τ km.succ - τ km.castSucc) / 2); linarith, le_rfl⟩
        have hη_jump : η (τ kNext.castSucc) ∈ C_next :=
          ⟨hηK _ (hsub_01_all kNext (left_mem_Icc.mpr h_next_lt.le)), mem_closedBall.mpr <| by
            rw [dist_eq_norm, hτ_match]
            exact ((hprev ε hε_p η hη_cont hηK hη0 hη_deriv km le_rfl _ h_end_mem).trans_le
              (min_le_right _ _)).le⟩
        exact htik_next ε hε_n η (hη_cont.mono (hsub_01_all kNext))
          (fun s hs ↦ hηK s (hsub_01_all kNext hs)) hη_jump (fun s hs ↦
            (hf_eq kNext s ⟨hs.1.le, hs.2⟩ (η s)
              (hηK s (hsub_01_all kNext (Ioo_subset_Icc_self hs))) ε
              ⟨hε.1.le, hε.2.le.trans (min_le_right _ _)⟩).symm ▸ hη_deriv kNext s hs)
  obtain ⟨ε₀, hε₀, hall⟩ := hind N le_rfl hr
  refine ⟨ε₀, hε₀, fun ε hε η hη_cont hηK hη0 hη_deriv ↦ ⟨fun k s hs hslt ↦ ?_, ?_⟩⟩
  · have hs' : s ∈ Icc (τ k.castSucc + min ν ((τ k.succ - τ k.castSucc) / 2)) (τ k.succ) :=
      ⟨(add_le_add_right (min_le_left _ _) _).trans hs.1, hs.2⟩
    rw [← hξ_eq k s ⟨(lt_add_of_pos_right _ hν).le.trans hs.1, hslt⟩]
    exact hall ε hε η hη_cont hηK hη0 hη_deriv k (Nat.lt_succ_iff.mp k.2) s hs'
  · have hlast_succ : (Fin.last N).succ = Fin.last (N + 1) := by ext; simp
    have hlast_lt : τ (Fin.last N).castSucc < τ (Fin.last N).succ := hτ_mono Fin.castSucc_lt_succ
    have h1_mem : τ (Fin.last N).succ ∈
        Icc (τ (Fin.last N).castSucc +
          min ν ((τ (Fin.last N).succ - τ (Fin.last N).castSucc) / 2))
          (τ (Fin.last N).succ) :=
      ⟨by have := min_le_right ν ((τ (Fin.last N).succ - τ (Fin.last N).castSucc) / 2); linarith,
        le_rfl⟩
    simpa only [hlast_succ, hτ₁] using
      hall ε hε η hη_cont hηK hη0 hη_deriv (Fin.last N) (by simp) _ h1_mem

/-- **Periodic-Orbit Trapping Corollary (`ODE.tikhonov_periodic_orbit`)**: on a compact convex set
`K : Set E`, under `ODE.PiecewiseTikhonovHyp` and wrap-around basin membership of
`ξ_ext (Fin.last N) 1` for `y' = f 0 y 0`, there is a compact convex trapping neighborhood
`K ∩ closedBall (ξ_ext (Fin.last N) 1) δ_trap` containing a Brouwer fixed point of `P ε` for all
small `ε > 0`, and every fixed point in it converges to `ξ_ext (Fin.last N) 1` with `1`-periodic
trajectory converging uniformly to `ξ` away from jumps. -/
theorem tikhonov_periodic_orbit {N : ℕ}
    {τ : Fin (N + 2) → ℝ} {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {f : ℝ → E → ℝ → E} {f_ext : Fin (N + 1) → ℝ → E → ℝ → E}
    {ξ : ℝ → E} {ξ_ext : Fin (N + 1) → ℝ → E} {ε_max : ℝ}
    (hpw : PiecewiseTikhonovHyp τ K f f_ext ξ ξ_ext ε_max)
    (hwrap : ξ_ext (Fin.last N) 1 ∈ basinOfAttractionIn (fun y ↦ f 0 y 0) K (ξ 0) ∧
      ∃ δ_w > 0, ∀ z ∈ K ∩ closedBall (ξ_ext (Fin.last N) 1) δ_w,
        ∃ w, IsAutonomousSolIn (fun y ↦ f 0 y 0) K z w)
    {ε_p : ℝ} (hε_p : 0 < ε_p) {P : ℝ → E → E} {η : ℝ → E → ℝ → E}
    (hP_cont : ∀ ε ∈ Ioo 0 ε_p, ContinuousOn (P ε) K)
    (hP_sol : ∀ ε ∈ Ioo 0 ε_p, ∀ x ∈ K,
      ContinuousOn (η ε x) (Icc 0 1) ∧ (∀ s ∈ Icc 0 1, η ε x s ∈ K) ∧
      η ε x 0 = x ∧ η ε x 1 = P ε x ∧
      (∀ (k : Fin (N + 1)), ∀ s ∈ Ioo (τ k.castSucc) (τ k.succ),
        HasDerivAt (η ε x) (ε⁻¹ • f s (η ε x s) ε) s)) :
    ∃ δ_trap > 0, ∀ ν > 0, ∀ r > 0, ∃ ε₁ ∈ Ioc 0 ε_p, ∀ ε ∈ Ioo 0 ε₁,
      (∃ x ∈ K ∩ closedBall (ξ_ext (Fin.last N) 1) δ_trap, IsFixedPt (P ε) x) ∧
      ∀ x ∈ K ∩ closedBall (ξ_ext (Fin.last N) 1) δ_trap, IsFixedPt (P ε) x →
        ‖x - ξ_ext (Fin.last N) 1‖ < r ∧
        ∀ (k : Fin (N + 1)), ∀ s ∈ Icc (τ k.castSucc + ν) (τ k.succ),
          s < τ k.succ → ‖η ε x s - ξ s‖ < r := by
  classical
  obtain ⟨hτ₀, hτ₁, hτ_mono, hε_max, hf_eq, hξ_eq, hf_cont, hf_lip,
    hξ_cont, hstab, hbasin_unif, hjump⟩ := hpw
  have h0_lt : τ (0 : Fin (N + 1)).castSucc < τ (0 : Fin (N + 1)).succ :=
    hτ_mono Fin.castSucc_lt_succ
  have hf0 : ∀ y ∈ K, f 0 y 0 = f_ext 0 0 y 0 := fun y hy ↦
    (hf_eq 0 0 ⟨hτ₀.le, hτ₀ ▸ h0_lt⟩ y hy 0 (left_mem_Icc.mpr hε_max.le)).symm
  have hf0_loc : ∀ x ∈ K, ∃ r₁ > 0, ∃ L : ℝ≥0,
      LipschitzOnWith L (fun y ↦ f 0 y 0) (K ∩ ball x r₁) := fun x _ ↦ by
    obtain ⟨L, hL⟩ := hf_lip 0 (‖x‖ + 1) (by positivity)
    refine ⟨1, zero_lt_one, L, LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
    have hbd : ∀ z : E, z ∈ ball x 1 → ‖z‖ ≤ ‖x‖ + 1 := fun z hz ↦ by
      have hzx : ‖z - x‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hz
      exact (norm_le_norm_add_norm_sub' z x).trans (add_le_add_right hzx.le ‖x‖)
    rw [hf0 u hu.1, hf0 v hv.1]
    exact (hL 0 ⟨hτ₀.le, (hτ₀ ▸ h0_lt).le⟩ 0 (left_mem_Icc.mpr hε_max.le)).dist_le_mul
      u ⟨hu.1, mem_closedBall_zero_iff.mpr (hbd u hu.2)⟩
      v ⟨hv.1, mem_closedBall_zero_iff.mpr (hbd v hv.2)⟩
  have hstab0 : IsAsymptoticallyStableIn (fun y ↦ f 0 y 0) K (ξ 0) := by
    have hs0 := hstab 0 0 ⟨hτ₀.le, (hτ₀ ▸ h0_lt).le⟩
    rw [hξ_eq 0 0 ⟨hτ₀.le, hτ₀ ▸ h0_lt⟩] at hs0
    refine ⟨hs0.mem, (hf0 (ξ 0) hs0.mem).trans hs0.eq_zero, fun r₀ hr₀ ↦ ?_, ?_⟩
    · obtain ⟨ρ₀, hρ₀, hly⟩ := hs0.lyapunov_stable hr₀
      exact ⟨ρ₀, hρ₀, fun y₀ hy₀ hle y hy ↦ hly y₀ hy₀ hle y (hy.congr_on hf0)⟩
    · obtain ⟨δ₀, hδ₀, hat⟩ := hs0.attracting
      exact ⟨δ₀, hδ₀, fun y₀ hy₀ hle y hy ↦ hat y₀ hy₀ hle y (hy.congr_on hf0)⟩
  obtain ⟨δ_trap, hδ_trap, hB_sub⟩ := exists_nhd_subset_basinOfAttractionIn hK_comp.isClosed
    hf0_loc hstab0 hwrap.1 hwrap.2
  let B : Set E := K ∩ closedBall (ξ_ext (Fin.last N) 1) δ_trap
  have hB_comp : IsCompact B := (isCompact_closedBall _ δ_trap).of_isClosed_subset
    (hK_comp.isClosed.inter isClosed_closedBall) inter_subset_right
  refine ⟨δ_trap, hδ_trap, fun ν hν r hr ↦ ?_⟩
  obtain ⟨ε₀, hε₀, htik⟩ := tikhonov_piecewise hK_comp.isClosed
    ⟨hτ₀, hτ₁, hτ_mono, hε_max, hf_eq, hξ_eq, hf_cont, hf_lip, hξ_cont, hstab, hbasin_unif, hjump⟩
    hB_comp hB_sub hν (lt_min hr hδ_trap)
  refine ⟨min ε_p ε₀, ⟨lt_min hε_p hε₀, min_le_left _ _⟩, fun ε hε ↦ ?_⟩
  have hε_p' : ε ∈ Ioo 0 ε_p := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hε_0' : ε ∈ Ioo 0 ε₀ := ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  have hP_maps : MapsTo (P ε) B B := fun x hx ↦ by
    obtain ⟨hcont_x, hK_x, hx0, hx1, hderiv_x⟩ := hP_sol ε hε_p' x hx.1
    have h_end := hx1 ▸ (htik ε hε_0' (η ε x) hcont_x hK_x (hx0.symm ▸ hx) hderiv_x).2
    exact ⟨hx1 ▸ hK_x 1 ⟨zero_le_one, le_rfl⟩,
      mem_closedBall.mpr (by rw [dist_eq_norm]; exact h_end.le.trans (min_le_right _ _))⟩
  obtain ⟨xFix, hxFix_mem, hxFix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    hB_comp (hK_conv.inter (convex_closedBall _ _))
    ⟨ξ_ext (Fin.last N) 1, hwrap.1.1, mem_closedBall_self hδ_trap.le⟩
    ((hP_cont ε hε_p').mono inter_subset_left) hP_maps
  refine ⟨⟨xFix, hxFix_mem, hxFix⟩, fun x hx hfix ↦ ?_⟩
  obtain ⟨hcont_x, hK_x, hx0, hx1, hderiv_x⟩ := hP_sol ε hε_p' x hx.1
  obtain ⟨hpieces, hend⟩ := htik ε hε_0' (η ε x) hcont_x hK_x (hx0.symm ▸ hx) hderiv_x
  rw [hx1, hfix.eq] at hend
  exact ⟨hend.trans_le (min_le_left _ _), fun k s hs hslt ↦
    (hpieces k s hs hslt).trans_le (min_le_left _ _)⟩

/-- **Unique Periodic-Orbit Limit Corollary (`ODE.tikhonov_periodic_orbit_unique`)**: when `K` is
compact and convex, `K ⊆ basinOfAttractionIn (fun y ↦ f 0 y 0) K (ξ 0)`, and `P ε` has at most one
fixed point in `K` with witness `η₀ ε ∈ K`, `Tendsto η₀ (𝓝[>] 0) (𝓝 (ξ_ext (Fin.last N) 1))` and
`η ε (η₀ ε)` converges uniformly to `ξ` away from jumps as `ε → 0+`. -/
theorem tikhonov_periodic_orbit_unique {N : ℕ}
    {τ : Fin (N + 2) → ℝ} {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {f : ℝ → E → ℝ → E} {f_ext : Fin (N + 1) → ℝ → E → ℝ → E}
    {ξ : ℝ → E} {ξ_ext : Fin (N + 1) → ℝ → E} {ε_max : ℝ}
    (hpw : PiecewiseTikhonovHyp τ K f f_ext ξ ξ_ext ε_max)
    (hgas0 : K ⊆ basinOfAttractionIn (fun y ↦ f 0 y 0) K (ξ 0))
    {ε_p : ℝ} (hε_p : 0 < ε_p) {P : ℝ → E → E} {η : ℝ → E → ℝ → E} {η₀ : ℝ → E}
    (hP_cont : ∀ ε ∈ Ioo 0 ε_p, ContinuousOn (P ε) K)
    (hP_uniq : ∀ ε ∈ Ioo 0 ε_p, ∀ x ∈ K, ∀ y ∈ K, IsFixedPt (P ε) x → IsFixedPt (P ε) y → x = y)
    (hη₀_fix : ∀ ε ∈ Ioo 0 ε_p, η₀ ε ∈ K ∧ IsFixedPt (P ε) (η₀ ε))
    (hP_sol : ∀ ε ∈ Ioo 0 ε_p, ∀ x ∈ K,
      ContinuousOn (η ε x) (Icc 0 1) ∧ (∀ s ∈ Icc 0 1, η ε x s ∈ K) ∧
      η ε x 0 = x ∧ η ε x 1 = P ε x ∧
      (∀ (k : Fin (N + 1)), ∀ s ∈ Ioo (τ k.castSucc) (τ k.succ),
        HasDerivAt (η ε x) (ε⁻¹ • f s (η ε x s) ε) s)) :
    (∀ ε ∈ Ioo 0 ε_p, ∃ x ∈ K, IsFixedPt (P ε) x) ∧
    Tendsto η₀ (𝓝[>] 0) (𝓝 (ξ_ext (Fin.last N) 1)) ∧
    ∀ ν > 0, ∀ r > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ (k : Fin (N + 1)), ∀ s ∈ Icc (τ k.castSucc + ν) (τ k.succ),
        s < τ k.succ → ‖η ε (η₀ ε) s - ξ s‖ < r := by
  have hlast_lt : τ (Fin.last N).castSucc < τ (Fin.last N).succ :=
    hpw.2.2.1 Fin.castSucc_lt_succ
  have hlast_succ : (Fin.last N).succ = Fin.last (N + 1) := by ext; simp
  have hξ1_mem : ξ_ext (Fin.last N) 1 ∈ K := by
    have h1 := (hpw.2.2.2.2.2.2.2.2.2.1 (Fin.last N) (τ (Fin.last N).succ)
      (right_mem_Icc.mpr hlast_lt.le)).mem
    rwa [hlast_succ, hpw.2.1] at h1
  obtain ⟨_, _, htrap_orb⟩ := tikhonov_periodic_orbit hK_comp hK_conv hpw
    ⟨hgas0 hξ1_mem, 1, zero_lt_one, fun z hz ↦ let ⟨_, w, hw, _⟩ := hgas0 hz.1; ⟨w, hw⟩⟩
    hε_p hP_cont hP_sol
  refine ⟨fun ε hε ↦ TauCeti.brouwerFixedPoint_compactConvex_continuousOn hK_comp hK_conv
    ⟨_, hξ1_mem⟩ (hP_cont ε hε) (fun x hx ↦
      let ⟨_, hKx, _, hx1, _⟩ := hP_sol ε hε x hx; hx1 ▸ hKx 1 ⟨zero_le_one, le_rfl⟩),
    Metric.tendsto_nhds.mpr fun r hr ↦ ?_, fun ν hν r hr ↦ ?_⟩
  · obtain ⟨ε₁, hε₁, horb⟩ := htrap_orb (1 / 2) (by norm_num) r hr
    filter_upwards [Ioo_mem_nhdsGT hε₁.1] with ε hε
    obtain ⟨⟨xFix, hxFix_mem, hxFix⟩, hclose⟩ := horb ε hε
    have hε_p' : ε ∈ Ioo 0 ε_p := ⟨hε.1, hε.2.trans_le hε₁.2⟩
    rw [hP_uniq ε hε_p' (η₀ ε) (hη₀_fix ε hε_p').1 xFix hxFix_mem.1 (hη₀_fix ε hε_p').2 hxFix,
        dist_eq_norm]
    exact (hclose xFix hxFix_mem hxFix).1
  · obtain ⟨ε₁, hε₁, horb⟩ := htrap_orb ν hν r hr
    filter_upwards [Ioo_mem_nhdsGT hε₁.1] with ε hε
    obtain ⟨⟨xFix, hxFix_mem, hxFix⟩, hclose⟩ := horb ε hε
    have hε_p' : ε ∈ Ioo 0 ε_p := ⟨hε.1, hε.2.trans_le hε₁.2⟩
    rw [hP_uniq ε hε_p' (η₀ ε) (hη₀_fix ε hε_p').1 xFix hxFix_mem.1 (hη₀_fix ε hε_p').2 hxFix]
    exact (hclose xFix hxFix_mem hxFix).2

end PiecewiseTikhonov

/-! ## 6. Concrete `[Nontrivial]` Positive and Sharpness Witnesses -/

section Witnesses
private theorem isAsymptoticallyStableIn_neg_sub_real {K : Set ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ K) :
    IsAsymptoticallyStableIn (fun y : ℝ ↦ -(y - x₀)) K x₀ := by
  have hdecay : ∀ y₀ : ℝ, ∀ y : ℝ → ℝ, IsAutonomousSolIn (fun z ↦ -(z - x₀)) K y₀ y →
      ∀ s ≥ 0, y s - x₀ = (y₀ - x₀) * Real.exp (-s) := fun y₀ y hy s hs ↦ by
    let φ : ℝ → ℝ := fun t ↦ (y t - x₀) * Real.exp t
    have hφ_cont : ContinuousOn φ (Icc 0 s) :=
      ((hy.continuousOn.mono Icc_subset_Ici_self).sub continuousOn_const).mul
        Real.continuous_exp.continuousOn
    have hφ_deriv : ∀ t ∈ interior (Icc 0 s), HasDerivWithinAt φ 0 (interior (Icc 0 s)) t := by
      intro t ht; rw [interior_Icc] at ht
      exact (by convert ((hy.hasDerivAt ht.1).sub_const x₀).mul (Real.hasDerivAt_exp t) using 1
                ring : HasDerivAt φ 0 t).hasDerivWithinAt
    have heq : φ s = φ 0 := le_antisymm
      (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 s) hφ_cont hφ_deriv
        (fun _ _ ↦ le_rfl) ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs)
      (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s) hφ_cont hφ_deriv
        (fun _ _ ↦ le_rfl) ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs)
    dsimp [φ] at heq; rw [hy.apply_zero, Real.exp_zero, mul_one] at heq
    calc y s - x₀ = (y s - x₀) * Real.exp s * Real.exp (-s) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = (y₀ - x₀) * Real.exp (-s) := by rw [heq]
  refine ⟨hx₀, by ring, fun r hr ↦ ⟨r / 2, half_pos hr, fun y₀ _ hy₀ y hy s hs ↦ ?_⟩,
    ⟨1, zero_lt_one, fun y₀ _ _ y hy ↦ ?_⟩⟩
  · rw [hdecay y₀ y hy s hs, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    linarith [mul_le_mul hy₀ (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
      (Real.exp_pos _).le (half_pos hr).le]
  · have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    exact (by simpa using (hexp.const_mul (y₀ - x₀)).const_add x₀ :
      Tendsto (fun s : ℝ ↦ x₀ + (y₀ - x₀) * Real.exp (-s)) atTop (𝓝 x₀)).congr'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs; linarith [hdecay y₀ y hy s hs])

private theorem mem_basinOfAttractionIn_neg_sub_real {K : Set ℝ} {x₀ y₀ : ℝ}
    (hconv : Convex ℝ K) (hx₀ : x₀ ∈ K) (hy₀ : y₀ ∈ K) :
    y₀ ∈ basinOfAttractionIn (fun y : ℝ ↦ -(y - x₀)) K x₀ := by
  let y : ℝ → ℝ := fun s ↦ x₀ + (y₀ - x₀) * Real.exp (-s)
  have hy_deriv : ∀ s : ℝ, HasDerivAt y (-(y s - x₀)) s := fun s ↦ by
    convert (((hasDerivAt_id' s).neg.exp.const_mul (y₀ - x₀)).const_add x₀) using 1; dsimp [y]; ring
  have hy_sol : IsAutonomousSolIn (fun z ↦ -(z - x₀)) K y₀ y := by
    refine ⟨(HasDerivAt.continuousOn fun s _ ↦ hy_deriv s), by simp [y], fun s hs ↦ ?_,
      fun s _ ↦ (hy_deriv s).hasDerivWithinAt⟩
    have ha : 0 ≤ 1 - Real.exp (-s) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
    have hcomb := hconv hx₀ hy₀ ha (Real.exp_pos _).le (by ring)
    simpa only [smul_eq_mul, y, show (1 - Real.exp (-s)) * x₀ + Real.exp (-s) * y₀ =
      x₀ + (y₀ - x₀) * Real.exp (-s) by ring] using hcomb
  have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  exact ⟨hy₀, y, hy_sol, by simpa [y] using (hexp.const_mul (y₀ - x₀)).const_add x₀⟩

/-- **Positive witness on `ℝ` (`K = Set.univ`)**: piecewise-constant equilibrium jump
`ξ τ = if τ < 1 / 2 then 0 else 1` for `ε η'(τ) = -(η - ξ τ)` satisfies all hypotheses of
`ODE.tikhonov_piecewise`, yielding uniform convergence away from `{0, 1/2}`. -/
theorem tikhonov_piecewise_jump_witness {ν r : ℝ} (hν : 0 < ν) (hr : 0 < r) :
    let ξ : ℝ → ℝ := fun s ↦ if s < 1 / 2 then 0 else 1
    let f : ℝ → ℝ → ℝ → ℝ := fun s y _ ↦ -(y - ξ s)
    let τ : Fin 3 → ℝ := ![0, 1 / 2, 1]
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ η : ℝ → ℝ,
      ContinuousOn η (Icc 0 1) → η 0 ∈ Icc (-2 : ℝ) 2 →
      (∀ (k : Fin 2), ∀ s ∈ Ioo (τ k.castSucc) (τ k.succ),
        HasDerivAt η (ε⁻¹ • f s (η s) ε) s) →
      (∀ (k : Fin 2), ∀ s ∈ Icc (τ k.castSucc + ν) (τ k.succ),
        s < τ k.succ → ‖η s - ξ s‖ < r) ∧ ‖η 1 - 1‖ < r := by
  intro ξ f τ
  let ξ_ext : Fin 2 → ℝ → ℝ := fun k _ ↦ if k.val = 0 then 0 else 1
  let f_ext : Fin 2 → ℝ → ℝ → ℝ → ℝ := fun k s y _ ↦ -(y - ξ_ext k s)
  have hτ_mono : StrictMono τ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [τ] at hij ⊢; norm_num
  have hξ_eq : ∀ (k : Fin 2), ∀ s ∈ Ico (τ k.castSucc) (τ k.succ), ξ_ext k s = ξ s := by
    intro k s hs; fin_cases k
    · have hs_lt : s < 1 / 2 := by simpa [τ] using hs.2
      simp [ξ_ext, ξ]; linarith
    · have hs_ge : 1 / 2 ≤ s := by simpa [τ] using hs.1
      simp [ξ_ext, ξ]; linarith
  have hf_eq : ∀ (k : Fin 2), ∀ s ∈ Ico (τ k.castSucc) (τ k.succ),
      ∀ y ∈ (univ : Set ℝ), ∀ ε ∈ Icc (0 : ℝ) 1, f_ext k s y ε = f s y ε :=
    fun k s hs y _ _ _ ↦ by dsimp [f_ext, f]; rw [hξ_eq k s hs]
  have hpw : PiecewiseTikhonovHyp τ univ f f_ext ξ ξ_ext 1 :=
    ⟨rfl, rfl, hτ_mono, zero_lt_one, hf_eq, hξ_eq,
      fun k ↦ by fin_cases k <;> exact Continuous.continuousOn (by dsimp [f_ext, ξ_ext]; fun_prop),
      fun k _ _ ↦ ⟨1, fun s _ _ _ ↦ LipschitzOnWith.mk_one fun u _ v _ ↦ by
        simp only [f_ext, Real.dist_eq, neg_sub]
        rw [show (ξ_ext k s - u) - (ξ_ext k s - v) = -(u - v) by ring, abs_neg]⟩,
      fun k ↦ by fin_cases k <;> exact continuousOn_const,
      fun _ _ _ ↦ isAsymptoticallyStableIn_neg_sub_real (mem_univ _),
      fun _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ ↦
        mem_basinOfAttractionIn_neg_sub_real convex_univ (mem_univ _) (mem_univ _)⟩,
      fun k hk ↦ by
        have hk0 : k = 0 := Fin.ext (Nat.lt_one_iff.mp hk); subst hk0
        refine ⟨mem_basinOfAttractionIn_neg_sub_real convex_univ (mem_univ _) (mem_univ _),
          1, zero_lt_one, fun z _ ↦ ?_⟩
        obtain ⟨_, w, hw, _⟩ := mem_basinOfAttractionIn_neg_sub_real (K := univ)
          (x₀ := ξ_ext 1 (τ 1)) (y₀ := z) convex_univ (mem_univ _) (mem_univ _)
        exact ⟨w, hw⟩⟩
  obtain ⟨ε₀, hε₀, htik⟩ := tikhonov_piecewise isClosed_univ hpw
    (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
    (fun y₀ _ ↦ by
      have h0 : ξ 0 = 0 := by dsimp [ξ]; norm_num
      simpa only [f, h0] using mem_basinOfAttractionIn_neg_sub_real convex_univ (mem_univ _)
        (mem_univ y₀)) hν hr
  refine ⟨ε₀, hε₀, fun ε hε η hη_cont hη0 hη_deriv ↦ ?_⟩
  have hres := htik ε hε η hη_cont (fun _ _ ↦ mem_univ _) hη0 hη_deriv
  exact ⟨hres.1, by simpa [ξ_ext] using hres.2⟩

/-- **Sharpness witness 1**: the origin is NOT asymptotically stable on `ℝ` for `y' = y`. -/
theorem not_isAsymptoticallyStableIn_id_witness :
    ¬ IsAsymptoticallyStableIn (fun y : ℝ ↦ y) univ 0 := by
  intro hstab
  obtain ⟨ρ, hρ, hlyap⟩ := hstab.lyapunov_stable (r := 1) zero_lt_one
  let y₀ : ℝ := min ρ (1 / 2)
  have hy₀_pos : 0 < y₀ := lt_min hρ (by norm_num)
  let y : ℝ → ℝ := fun s ↦ y₀ * Real.exp s
  have hy_sol : IsAutonomousSolIn (fun z : ℝ ↦ z) univ y₀ y :=
    ⟨(Real.continuous_exp.const_mul y₀).continuousOn, by simp [y], fun _ _ ↦ mem_univ _,
      fun s _ ↦ by
        have hd : HasDerivAt y (y s) s := by
          simpa only [y, mul_comm y₀] using (Real.hasDerivAt_exp s).const_mul y₀
        exact hd.hasDerivWithinAt⟩
  let s : ℝ := Real.log (2 / y₀)
  have hs_pos : 0 ≤ s :=
    Real.log_nonneg (by rw [le_div_iff₀ hy₀_pos]; linarith [min_le_right ρ (1 / 2)])
  have hy₀_le : ‖y₀ - 0‖ ≤ ρ := by
    rw [sub_zero, Real.norm_of_nonneg hy₀_pos.le]; exact min_le_left _ _
  have hlt := hlyap y₀ (mem_univ _) hy₀_le y hy_sol s hs_pos
  have hval : y s = 2 := by
    dsimp [y, s]; rw [Real.exp_log (div_pos zero_lt_two hy₀_pos), mul_div_cancel₀ _ hy₀_pos.ne']
  rw [hval, sub_zero, Real.norm_of_nonneg zero_le_two] at hlt; linarith

/-- **Sharpness witness 2**: for `ε η'(τ) = η(τ)` on `[0, 1]` and `η₀ ≠ 0`, `η(τ) = η₀ exp(τ / ε)`
satisfies `‖η(1)‖ = |η₀| exp(1 / ε) → +∞` as `ε → 0+`. -/
theorem tikhonov_unstable_divergence_witness {η₀ : ℝ} (hη₀ : η₀ ≠ 0) :
    (∀ ε > 0, ∀ τ : ℝ, HasDerivAt (fun s : ℝ ↦ η₀ * Real.exp (s / ε))
      (ε⁻¹ • (η₀ * Real.exp (τ / ε))) τ) ∧
    Tendsto (fun ε : ℝ ↦ ‖η₀ * Real.exp (1 / ε)‖) (𝓝[>] 0) atTop := by
  refine ⟨fun ε _ τ ↦ ?_, ?_⟩
  · have hlin : HasDerivAt (fun s : ℝ ↦ s / ε) ε⁻¹ τ := by
      simpa only [one_div] using (hasDerivAt_id' τ).div_const ε
    convert (hlin.exp.const_mul η₀) using 1; simp only [smul_eq_mul]; ring
  · have hinv : Tendsto (fun ε : ℝ ↦ 1 / ε) (𝓝[>] 0) atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero
    have hexp : Tendsto (fun ε : ℝ ↦ Real.exp (1 / ε)) (𝓝[>] 0) atTop :=
      Real.tendsto_exp_atTop.comp hinv
    refine (Filter.Tendsto.const_mul_atTop (abs_pos.mpr hη₀) hexp).congr fun ε ↦ ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]

end Witnesses

end ODE
