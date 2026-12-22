/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Optimization/Control/TimeVaryingBarrier/Viability.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import OpenWorldRecursiveViability.Upstream.NagumoViability

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Locally Lipschitz Nagumo Viability and Space-Time Control Barriers

Reusable control-theoretic viability infrastructure for nonautonomous and time-varying control
barrier functions (CBFs) on proper real normed spaces, extending `ODE.nagumo_viability`
(`PaperLib.Analysis.ODE.NagumoViability`):

1. **Locally Lipschitz Nagumo viability (`PaperLib.ODE.nagumo_viability_of_locallyLipschitzOn`)**:
   trajectory invariance on compact intervals `[a, b]` for closed sets `S : Set E` and vector fields
   `f : E → E` locally Lipschitz on an open set `U : Set E` in a proper real normed space, localized
   via first-exit infima, metric projections onto `S`, and `ODE.le_of_lower_dini_nonpos`, together
   with neighborhood-trapped (`S ⊆ U`) and global `LocallyLipschitz` specializations on `[a, b]` and
   `[T, ∞)`.
2. **Differentiable superlevel tangent cones and space-time zeroing barrier invariance**:
   perturbation-closure criteria placing `v` in `tangentConeAt ℝ≥0 {y | 0 ≤ h y} x` and `(v, 1)` in
   `tangentConeAt ℝ≥0 {p : E × ℝ | p.2 ∈ Icc a b ∧ 0 ≤ Ψ p} (x, t)`, the general nonautonomous
   space-time barrier invariance theorem (`PaperLib.ODE.spaceTime_superlevel_invariance`), and the
   autonomous infinite-horizon specialization on `[T, ∞)`
   (`PaperLib.ODE.autonomous_superlevel_invariance_Ici`).
3. **Active `EuclideanSpace ℝ (Fin 2)` witness and critical-gradient sharpness counterexample**:
   shrinking-ball invariance for `Ψ(x, t) = (2 - t) - ‖x‖ ^ 2` under `F(x, t) = -x` on `[0, 1]` with
   strict terminal interior entry, and immediate exit on `ℝ` for `Ψ(x, t) = -x ^ 2`, `F(x, t) = 1`
   when spatial boundary regularity is omitted.

## Main declarations

* `PaperLib.ODE.nagumo_viability_of_locallyLipschitzOn`,
  `PaperLib.ODE.nagumo_viability_of_locallyLipschitzOn_of_subset`,
  `PaperLib.ODE.nagumo_viability_of_locallyLipschitz`,
  `PaperLib.ODE.nagumo_viability_Ici_of_locallyLipschitz`
* `PaperLib.ODE.mem_tangentConeAt_superlevel_of_hasFDerivAt_pos`,
  `PaperLib.ODE.mem_tangentConeAt_superlevel_of_fderiv_pos`,
  `PaperLib.ODE.mem_tangentConeAt_superlevel_of_fderiv_ne_zero`,
  `PaperLib.ODE.mem_tangentConeAt_spaceTime_superlevel`,
  `PaperLib.ODE.spaceTime_superlevel_invariance`,
  `PaperLib.ODE.spaceTime_superlevel_invariance_of_locallyLipschitz`,
  `PaperLib.ODE.autonomous_superlevel_invariance_Ici`
* `PaperLib.ODE.exists_shrinkingBall_spaceTime_invariant_fin_two`,
  `PaperLib.ODE.spaceTime_superlevel_spatial_regularity_sharp`
-/


open Filter Function Metric Set ODE
open scoped InnerProductSpace NNReal Topology

namespace PaperLib.ODE

/-! ## 1. Locally Lipschitz Nagumo Viability on Proper Normed Spaces -/

section LocalNagumo

private lemma exists_first_exit_inf_Icc {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsClosed S) {a b : ℝ} {γ : ℝ → X}
    (hγ_cont : ContinuousOn γ (Icc a b)) (hγa : γ a ∈ S)
    (hex : ∃ t ∈ Icc a b, γ t ∉ S) :
    ∃ t₀ ∈ Ico a b, (∀ t ∈ Ico a t₀, γ t ∈ S) ∧ γ t₀ ∈ S ∧
      ∀ t₁, t₀ < t₁ → ∃ s ∈ Icc t₀ t₁ ∩ Icc a b, s < t₁ ∧ γ s ∉ S := by
  rcases hex with ⟨t_bad, ht_bad_Icc, ht_bad_notS⟩
  let A : Set ℝ := {t ∈ Icc a b | γ t ∉ S}
  have hA_ne : A.Nonempty := ⟨t_bad, ht_bad_Icc, ht_bad_notS⟩
  have hA_bdd : BddBelow A := ⟨a, fun _ ht ↦ ht.1.1⟩
  let t₀ : ℝ := sInf A
  have ht₀_Icc : t₀ ∈ Icc a b :=
    ⟨le_csInf hA_ne fun _ ht ↦ ht.1.1,
      (csInf_le hA_bdd ⟨ht_bad_Icc, ht_bad_notS⟩).trans ht_bad_Icc.2⟩
  have hbefore : ∀ t ∈ Ico a t₀, γ t ∈ S := fun t ht ↦ by_contra fun hnotS ↦
    not_le_of_gt ht.2 (csInf_le hA_bdd ⟨⟨ht.1, ht.2.le.trans ht₀_Icc.2⟩, hnotS⟩)
  have hγt₀ : γ t₀ ∈ S := by
    by_contra hnotS
    have ha_lt : a < t₀ := lt_of_le_of_ne ht₀_Icc.1 fun heq ↦ hnotS (heq ▸ hγa)
    have hmem_nhds : γ ⁻¹' Sᶜ ∈ 𝓝[Icc a b] t₀ :=
      (hγ_cont t₀ ht₀_Icc) (hS.isOpen_compl.mem_nhds hnotS)
    rcases Metric.mem_nhdsWithin_iff.mp hmem_nhds with ⟨δ, hδ_pos, hball⟩
    let s₁ : ℝ := max a (t₀ - δ / 2)
    have hs₁_lt : s₁ < t₀ := max_lt ha_lt (by linarith)
    have hs₁_Icc : s₁ ∈ Icc a b := ⟨le_max_left _ _, hs₁_lt.le.trans ht₀_Icc.2⟩
    have hs₁_dist : dist s₁ t₀ < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hs₁_lt)]
      linarith [le_max_right a (t₀ - δ / 2)]
    exact hball ⟨hs₁_dist, hs₁_Icc⟩ (hbefore s₁ ⟨hs₁_Icc.1, hs₁_lt⟩)
  have ht₀_lt_b : t₀ < b := lt_of_le_of_ne ht₀_Icc.2 fun heq ↦ by
    have hbad_ge : t₀ ≤ t_bad := csInf_le hA_bdd ⟨ht_bad_Icc, ht_bad_notS⟩
    have hbad_eq : t_bad = t₀ := le_antisymm (heq ▸ ht_bad_Icc.2) hbad_ge
    exact ht_bad_notS (hbad_eq ▸ hγt₀)
  refine ⟨t₀, ⟨ht₀_Icc.1, ht₀_lt_b⟩, hbefore, hγt₀, fun t₁ ht₁ ↦ ?_⟩
  rcases (csInf_lt_iff hA_bdd hA_ne).mp ht₁ with ⟨s, hsA, hs_lt⟩
  exact ⟨s, ⟨⟨csInf_le hA_bdd hsA, hs_lt.le⟩, hsA.1⟩, hs_lt, hsA.2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma tendsto_right_slope_of_hasDerivWithinAt_Icc {a b t : ℝ} {γ : ℝ → E} {v : E}
    (hta : a ≤ t) (htb : t < b) (hd : HasDerivWithinAt γ v (Icc a b) t) :
    Tendsto (fun h : ℝ ↦ h⁻¹ • (γ (t + h) - γ t)) (𝓝[>] 0) (𝓝 v) := by
  have hmaps : MapsTo (fun u : ℝ ↦ t + u) (Icc 0 (b - t)) (Icc a b) :=
    fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hd_t0 : HasDerivWithinAt γ v (Icc a b) (t + (0 : ℝ)) := by simpa only [add_zero] using hd
  have hd0 : HasDerivWithinAt (fun u : ℝ ↦ γ (t + u)) v (Icc 0 (b - t)) 0 := by
    simpa only [one_smul, Function.comp_def] using
      hd_t0.scomp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add t).hasDerivWithinAt hmaps
  have hnhds : Icc 0 (b - t) ∈ 𝓝[≥] (0 : ℝ) := Icc_mem_nhdsGE (sub_pos.mpr htb)
  have hd_ici : HasDerivWithinAt (fun u : ℝ ↦ γ (t + u)) v (Ici 0) 0 :=
    (hd0.mono_of_mem_nhdsWithin hnhds)
  have hsl := hasDerivWithinAt_iff_tendsto_slope.mp hd_ici
  have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext u; simp [lt_iff_le_and_ne, ne_comm]
  rw [hset] at hsl
  refine hsl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  simp only [slope_def_module, sub_zero, add_zero]

/-- **Locally Lipschitz Nagumo viability theorem (open-domain trajectories)**: in a proper real
normed space `E`, if `S` is closed, `U` is open, `f : E → E` is locally Lipschitz on `U`, and
`f x ∈ tangentConeAt ℝ≥0 S x` for every `x ∈ S ∩ U`, then every curve `γ : ℝ → E` on `[a, b]`
starting at `γ a ∈ S`, remaining in `U` on `[a, b]`, and satisfying
`HasDerivWithinAt γ (f (γ t)) (Icc a b) t` on `[a, b]` remains in `S` for all `t ∈ Icc a b`. -/
theorem nagumo_viability_of_locallyLipschitzOn [ProperSpace E]
    {S U : Set E} (hS : IsClosed S) (hU : IsOpen U)
    {f : E → E} (hf : LocallyLipschitzOn U f)
    (htan : ∀ x ∈ S ∩ U, f x ∈ tangentConeAt ℝ≥0 S x)
    {a b : ℝ} {γ : ℝ → E} (hγa : γ a ∈ S) (hγU : ∀ t ∈ Icc a b, γ t ∈ U)
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (f (γ t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, γ t ∈ S := by
  by_contra hnot; push Not at hnot
  have hγ_cont : ContinuousOn γ (Icc a b) := fun t ht ↦ (hγ t ht).continuousWithinAt
  obtain ⟨t₀, ht₀, _, hγt₀, hexit⟩ := exists_first_exit_inf_Icc hS hγ_cont hγa hnot
  have ht₀_Icc : t₀ ∈ Icc a b := ⟨ht₀.1, ht₀.2.le⟩
  have ht₀_U : γ t₀ ∈ U := hγU t₀ ht₀_Icc
  obtain ⟨L, V, hV_nhds, hlipV⟩ := hf ht₀_U
  rw [hU.nhdsWithin_eq ht₀_U] at hV_nhds
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hV_nhds (hU.mem_nhds ht₀_U))
  have hlip : LipschitzOnWith L f (closedBall (γ t₀) r) :=
    hlipV.mono (hr_sub.trans inter_subset_left)
  have hball_U : closedBall (γ t₀) r ⊆ U := hr_sub.trans inter_subset_right
  have hcont_r : γ ⁻¹' ball (γ t₀) (r / 3) ∈ 𝓝[Icc a b] t₀ :=
    (hγ_cont t₀ ht₀_Icc) (ball_mem_nhds (γ t₀) (by positivity))
  rcases Metric.mem_nhdsWithin_iff.mp hcont_r with ⟨η, hη_pos, hη_ball⟩
  let t₁ : ℝ := min b (t₀ + η / 2)
  have ht₁_gt : t₀ < t₁ := lt_min ht₀.2 (by linarith)
  have ht₁_le_b : t₁ ≤ b := min_le_left _ _
  have hnear : ∀ t ∈ Icc t₀ t₁, dist (γ t) (γ t₀) < r / 3 := fun t ht ↦ by
    have ht_Icc : t ∈ Icc a b := ⟨ht₀.1.trans ht.1, ht.2.trans ht₁_le_b⟩
    have ht_dist : dist t t₀ < η := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2, min_le_right b (t₀ + η / 2)]
    exact hη_ball ⟨ht_dist, ht_Icc⟩
  obtain ⟨t_exit, ⟨ht_exit_sub, _⟩, _, ht_exit_notS⟩ := hexit t₁ ht₁_gt
  have hSne : S.Nonempty := ⟨γ a, hγa⟩
  let τ : ℝ := t₁ - t₀
  let φ : ℝ → ℝ := fun s ↦ infDist (γ (t₀ + s)) S
  let g : ℝ → ℝ := fun s ↦ Real.exp (-(L : ℝ) * s) * φ s
  have hmaps_shift : MapsTo (fun s : ℝ ↦ t₀ + s) (Icc 0 τ) (Icc a b) :=
    fun s hs ↦ ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩
  have hg_cont : ContinuousOn g (Icc 0 τ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((Metric.continuous_infDist_pt S).comp_continuousOn
        (hγ_cont.comp (continuous_const.add continuous_id).continuousOn hmaps_shift))
  have hdini : ∀ s ∈ Ico 0 τ, ∀ ε > 0, ∀ δ > 0,
      ∃ h ∈ Ioo 0 δ, g (s + h) ≤ g s + ε * h := by
    intro s hs ε hε δ hδ
    let t : ℝ := t₀ + s
    have ht_sub : t ∈ Ico t₀ t₁ := ⟨by linarith [hs.1], by dsimp [t, τ] at hs ⊢; linarith [hs.2]⟩
    have ht_Icc : t ∈ Icc a b := ⟨ht₀.1.trans ht_sub.1, ht_sub.2.le.trans ht₁_le_b⟩
    have ht_lt_b : t < b := ht_sub.2.trans_le ht₁_le_b
    rcases hS.exists_infDist_eq_dist hSne (γ t) with ⟨p, hpS, hp_dist⟩
    have hγt_near : dist (γ t) (γ t₀) < r / 3 := hnear t ⟨ht_sub.1, ht_sub.2.le⟩
    have hp_near : dist (γ t) p ≤ dist (γ t) (γ t₀) := hp_dist ▸ infDist_le_dist_of_mem hγt₀
    have hp_ball : p ∈ closedBall (γ t₀) r := mem_closedBall.mpr <| by
      calc dist p (γ t₀) ≤ dist p (γ t) + dist (γ t) (γ t₀) := dist_triangle _ _ _
        _ = dist (γ t) p + dist (γ t) (γ t₀) := by rw [dist_comm p (γ t)]
        _ ≤ r := by linarith
    have hγt_ball : γ t ∈ closedBall (γ t₀) r := mem_closedBall.mpr (by linarith)
    rcases mem_tangentConeAt_nnreal_iff_seq.mp (htan p ⟨hpS, hball_U hp_ball⟩) with
      ⟨h, q, hh_pos, hh0, hqS, hq_lim⟩
    have hγ_slope : Tendsto (fun k ↦ (h k)⁻¹ • (γ (t + h k) - γ t)) atTop (𝓝 (f (γ t))) :=
      (tendsto_right_slope_of_hasDerivWithinAt_Icc ht_Icc.1 ht_lt_b (hγ t ht_Icc)).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh0 (.of_forall hh_pos))
    let rem : ℕ → ℝ := fun k ↦
      ‖(h k)⁻¹ • (γ (t + h k) - γ t) - f (γ t)‖ + ‖(h k)⁻¹ • (q k - p) - f p‖
    have hrem0 : Tendsto rem atTop (𝓝 0) := by
      simpa only [add_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hγ_slope).add
        (tendsto_iff_norm_sub_tendsto_zero.mp hq_lim)
    rcases ((hh0.eventually (gt_mem_nhds hδ)).and (hrem0.eventually (gt_mem_nhds hε))).exists with
      ⟨k, hhk_lt, hrem_lt⟩
    refine ⟨h k, ⟨hh_pos k, hhk_lt⟩, ?_⟩
    have hhk_pos : 0 < h k := hh_pos k
    have hsplit : γ (t + h k) - q k =
        (γ t - p) + h k • (f (γ t) - f p) +
          h k • (((h k)⁻¹ • (γ (t + h k) - γ t) - f (γ t)) -
            ((h k)⁻¹ • (q k - p) - f p)) := by
      simp only [smul_sub, smul_smul, mul_inv_cancel₀ hhk_pos.ne', one_smul]; abel
    have hφ_le : φ (s + h k) ≤ (1 + (L : ℝ) * h k) * φ s + h k * rem k := by
      have h1 : φ (s + h k) ≤ ‖γ (t + h k) - q k‖ := by
        simpa only [φ, t, add_assoc, dist_eq_norm] using infDist_le_dist_of_mem (hqS k)
      have htri2 : ‖h k • (((h k)⁻¹ • (γ (t + h k) - γ t) - f (γ t)) -
          ((h k)⁻¹ • (q k - p) - f p))‖ ≤ h k * rem k := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hhk_pos]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hhk_pos.le
      have htri1 := (norm_add_le _ _).trans
        (add_le_add (norm_add_le (γ t - p) (h k • (f (γ t) - f p))) htri2)
      rw [← hsplit, norm_smul, Real.norm_eq_abs, abs_of_pos hhk_pos] at htri1
      have hnorm_p : ‖γ t - p‖ = φ s := by rw [← dist_eq_norm, ← hp_dist]
      have hlip_pt : ‖f (γ t) - f p‖ ≤ (L : ℝ) * φ s := by
        simpa only [dist_eq_norm, φ, t, hp_dist] using hlip.dist_le_mul (γ t) hγt_ball p hp_ball
      have hmul_lip := mul_le_mul_of_nonneg_left hlip_pt hhk_pos.le
      linarith
    have hexp_fac : Real.exp (-(L : ℝ) * h k) * (1 + (L : ℝ) * h k) ≤ 1 := by
      calc Real.exp (-(L : ℝ) * h k) * (1 + (L : ℝ) * h k)
          ≤ Real.exp (-(L : ℝ) * h k) * Real.exp ((L : ℝ) * h k) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((L : ℝ) * h k)])
              (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hterm1 : Real.exp (-(L : ℝ) * (s + h k)) * ((1 + (L : ℝ) * h k) * φ s) ≤ g s := by
      have hsplit_exp : Real.exp (-(L : ℝ) * (s + h k)) =
          Real.exp (-(L : ℝ) * s) * Real.exp (-(L : ℝ) * h k) := by rw [← Real.exp_add]; ring_nf
      calc Real.exp (-(L : ℝ) * (s + h k)) * ((1 + (L : ℝ) * h k) * φ s)
          = (Real.exp (-(L : ℝ) * h k) * (1 + (L : ℝ) * h k)) * g s := by
            rw [hsplit_exp]; dsimp only [g]; ring
        _ ≤ 1 * g s := mul_le_mul_of_nonneg_right hexp_fac
            (mul_nonneg (Real.exp_pos _).le infDist_nonneg)
        _ = g s := one_mul _
    have hterm2 : Real.exp (-(L : ℝ) * (s + h k)) * (h k * rem k) ≤ ε * h k := by
      have hexp1 : Real.exp (-(L : ℝ) * (s + h k)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [L.coe_nonneg, hs.1, hhk_pos])
      calc Real.exp (-(L : ℝ) * (s + h k)) * (h k * rem k)
          ≤ 1 * (h k * rem k) := mul_le_mul_of_nonneg_right hexp1
            (mul_nonneg hhk_pos.le (add_nonneg (norm_nonneg _) (norm_nonneg _)))
        _ ≤ h k * ε := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hrem_lt.le hhk_pos.le
        _ = ε * h k := mul_comm _ _
    have hmul_φ := mul_le_mul_of_nonneg_left hφ_le (Real.exp_pos (-(L : ℝ) * (s + h k))).le
    dsimp only [g] at hterm1 ⊢
    linarith [mul_add (Real.exp (-(L : ℝ) * (s + h k))) ((1 + (L : ℝ) * h k) * φ s) (h k * rem k)]
  have hg0 : g 0 = 0 := by
    simp only [g, φ, mul_zero, Real.exp_zero, add_zero, infDist_zero_of_mem hγt₀]
  have hu_mem : t_exit - t₀ ∈ Icc 0 τ :=
    ⟨sub_nonneg.mpr ht_exit_sub.1, sub_le_sub_right ht_exit_sub.2 t₀⟩
  have hg_exit : g (t_exit - t₀) ≤ 0 := hg0 ▸ le_of_lower_dini_nonpos hg_cont hdini _ hu_mem
  have hφ_zero : infDist (γ t_exit) S = 0 := by
    have hle := nonpos_of_mul_nonpos_right hg_exit (Real.exp_pos _)
    dsimp only [φ] at hle
    rw [show t₀ + (t_exit - t₀) = t_exit by ring] at hle
    exact le_antisymm hle infDist_nonneg
  exact ht_exit_notS ((hS.mem_iff_infDist_zero hSne).mpr hφ_zero)

/-- **Locally Lipschitz Nagumo viability theorem (neighborhood-trapped form)**: when `S ⊆ U` with
`S` closed and `U` open, a trajectory starting at `γ a ∈ S` cannot leave `U` before leaving `S`, so
the trajectory-domain hypothesis `γ t ∈ U` on `[a, b]` is automatic. -/
theorem nagumo_viability_of_locallyLipschitzOn_of_subset [ProperSpace E]
    {S U : Set E} (hS : IsClosed S) (hU : IsOpen U) (hSU : S ⊆ U)
    {f : E → E} (hf : LocallyLipschitzOn U f)
    (htan : ∀ x ∈ S, f x ∈ tangentConeAt ℝ≥0 S x)
    {a b : ℝ} {γ : ℝ → E} (hγa : γ a ∈ S)
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (f (γ t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, γ t ∈ S := by
  by_contra hnot; push Not at hnot
  have hγ_cont : ContinuousOn γ (Icc a b) := fun t ht ↦ (hγ t ht).continuousWithinAt
  obtain ⟨t₀, ht₀, hbefore, hγt₀, hexit⟩ := exists_first_exit_inf_Icc hS hγ_cont hγa hnot
  have ht₀_Icc : t₀ ∈ Icc a b := ⟨ht₀.1, ht₀.2.le⟩
  have hmem_U : γ ⁻¹' U ∈ 𝓝[Icc a b] t₀ := (hγ_cont t₀ ht₀_Icc) (hU.mem_nhds (hSU hγt₀))
  rcases Metric.mem_nhdsWithin_iff.mp hmem_U with ⟨η, hη_pos, hη_U⟩
  let t₁ : ℝ := min b (t₀ + η / 2)
  have ht₁_gt : t₀ < t₁ := lt_min ht₀.2 (by linarith)
  have ht₁_le_b : t₁ ≤ b := min_le_left _ _
  have hγU_sub : ∀ t ∈ Icc a t₁, γ t ∈ U := fun t ht ↦ by
    rcases lt_or_ge t t₀ with hlt | hge
    · exact hSU (hbefore t ⟨ht.1, hlt⟩)
    · have ht_Icc : t ∈ Icc a b := ⟨ht.1, ht.2.trans ht₁_le_b⟩
      have ht_dist : dist t t₀ < η := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
        linarith [ht.2, min_le_right b (t₀ + η / 2)]
      exact hη_U ⟨ht_dist, ht_Icc⟩
  have hstay := nagumo_viability_of_locallyLipschitzOn hS hU hf (fun x hx ↦ htan x hx.1) hγa
    hγU_sub (fun t ht ↦ (hγ t ⟨ht.1, ht.2.trans ht₁_le_b⟩).mono (Icc_subset_Icc_right ht₁_le_b))
  obtain ⟨s, ⟨hs_sub, hs_Icc⟩, _, hs_notS⟩ := hexit t₁ ht₁_gt
  exact hs_notS (hstay s ⟨hs_Icc.1, hs_sub.2⟩)

/-- **Global locally Lipschitz Nagumo viability on `[a, b]`**: specialization of
`PaperLib.ODE.nagumo_viability_of_locallyLipschitzOn` to `U = Set.univ`. -/
theorem nagumo_viability_of_locallyLipschitz [ProperSpace E]
    {S : Set E} (hS : IsClosed S) {f : E → E} (hf : LocallyLipschitz f)
    (htan : ∀ x ∈ S, f x ∈ tangentConeAt ℝ≥0 S x)
    {a b : ℝ} {γ : ℝ → E} (hγa : γ a ∈ S)
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (f (γ t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, γ t ∈ S :=
  nagumo_viability_of_locallyLipschitzOn hS isOpen_univ (locallyLipschitzOn_univ.mpr hf)
    (fun x hx ↦ htan x hx.1) hγa (fun _ _ ↦ mem_univ _) hγ

/-- **Global locally Lipschitz Nagumo viability on `[T, ∞)`**: every trajectory on `Set.Ici T`
starting in `S` remains in `S` for all `t ≥ T`. -/
theorem nagumo_viability_Ici_of_locallyLipschitz [ProperSpace E]
    {S : Set E} (hS : IsClosed S) {f : E → E} (hf : LocallyLipschitz f)
    (htan : ∀ x ∈ S, f x ∈ tangentConeAt ℝ≥0 S x)
    {T : ℝ} {γ : ℝ → E} (hγT : γ T ∈ S)
    (hγ : ∀ t ∈ Ici T, HasDerivWithinAt γ (f (γ t)) (Ici T) t) :
    ∀ t ∈ Ici T, γ t ∈ S := fun t ht ↦
  nagumo_viability_of_locallyLipschitz hS hf htan hγT
    (fun s hs ↦ (hγ s hs.1).mono Icc_subset_Ici_self) t ⟨ht, le_rfl⟩

end LocalNagumo

/-! ## 3. Differentiable Superlevel Tangent Cones and Space-Time Barrier Invariance -/

section SpaceTimeBarrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma mem_tangentConeAt_of_ray_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : Set X} {p u : X} {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hray : ∀ τ ∈ Ico 0 τ₀, p + τ • u ∈ M) :
    u ∈ tangentConeAt ℝ≥0 M p := by
  have hd : HasDerivWithinAt (fun τ : ℝ ↦ p + τ • u) u (Ici 0) 0 := by
    simpa only [one_smul, zero_add] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add p).hasDerivWithinAt
  exact hasDerivWithinAt_mem_tangentConeAt (by simp) hd
    (mem_of_superset (Ico_mem_nhdsGE hτ₀) hray)

/-- **Superlevel Bouligand tangent-cone regularity (`HasFDerivAt` form)**: at a zero boundary point
`h x = 0` where `HasFDerivAt h D x` holds and some direction `w` satisfies `0 < D w`, every vector
`v` with `0 ≤ D v` belongs to `tangentConeAt ℝ≥0 {y | 0 ≤ h y} x`. -/
theorem mem_tangentConeAt_superlevel_of_hasFDerivAt_pos
    {h : E → ℝ} {D : E →L[ℝ] ℝ} {x v : E}
    (hx0 : h x = 0) (hd : HasFDerivAt h D x) (hv : 0 ≤ D v) (hw : ∃ w : E, 0 < D w) :
    v ∈ tangentConeAt ℝ≥0 {y : E | 0 ≤ h y} x := by
  have hstrict : ∀ u : E, 0 < D u → u ∈ tangentConeAt ℝ≥0 {y : E | 0 ≤ h y} x := fun u hu ↦ by
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • u) u 0 := by
      simpa only [one_smul, zero_add] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x
    have hd0 : HasFDerivAt h D (x + (0 : ℝ) • u) := by simpa only [zero_smul, add_zero] using hd
    have hcomp : HasDerivAt (fun τ : ℝ ↦ h (x + τ • u)) (D u) 0 :=
      hd0.comp_hasDerivAt (0 : ℝ) hline
    have hev := hcomp.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hu)
    rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨τ₀, hτ₀, hball⟩
    refine mem_tangentConeAt_of_ray_mem hτ₀ fun τ hτ ↦ ?_
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
    · simp [hx0]
    · have hdist : dist τ 0 < τ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hτ_pos]; exact hτ.2
      have hpos : 0 < τ⁻¹ • (h (x + (0 + τ) • u) - h (x + (0 : ℝ) • u)) := hball ⟨hdist, hτ_pos⟩
      simp only [zero_add, zero_smul, add_zero, hx0, sub_zero, smul_eq_mul] at hpos
      exact (pos_of_mul_pos_right hpos (inv_nonneg.mpr hτ_pos.le)).le
  rcases hw with ⟨w, hw_pos⟩
  let useq : ℕ → E := fun k ↦ v + ((1 : ℝ) / (k + 1 : ℝ)) • w
  have hmem : ∀ k, useq k ∈ tangentConeAt ℝ≥0 {y : E | 0 ≤ h y} x := fun k ↦ by
    refine hstrict (useq k) ?_
    have hk_pos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    simp only [useq, map_add, map_smul, smul_eq_mul]
    nlinarith
  have hlim : Tendsto useq atTop (𝓝 v) := by
    have h0_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 := (tendsto_const_nhds (x := v)).add (h0_lim.smul_const w)
    rwa [zero_smul ℝ, add_zero] at h1
  exact (isClosed_tangentConeAt {y : E | 0 ≤ h y} x).mem_of_tendsto hlim (.of_forall hmem)

/-- **Superlevel Bouligand tangent-cone regularity (`fderiv` positive-direction form)**:
specialization of `PaperLib.ODE.mem_tangentConeAt_superlevel_of_hasFDerivAt_pos` to
`fderiv ℝ h x`. -/
theorem mem_tangentConeAt_superlevel_of_fderiv_pos
    {h : E → ℝ} {x v : E} (hx0 : h x = 0) (hd : DifferentiableAt ℝ h x)
    (hv : 0 ≤ fderiv ℝ h x v) (hw : ∃ w : E, 0 < fderiv ℝ h x w) :
    v ∈ tangentConeAt ℝ≥0 {y : E | 0 ≤ h y} x :=
  mem_tangentConeAt_superlevel_of_hasFDerivAt_pos hx0 hd.hasFDerivAt hv hw

/-- **Superlevel Bouligand tangent-cone regularity (`fderiv ≠ 0` form)**: at a zero boundary point
`h x = 0` with `DifferentiableAt ℝ h x` and `fderiv ℝ h x ≠ 0`, every `v` with
`0 ≤ fderiv ℝ h x v` belongs to `tangentConeAt ℝ≥0 {y | 0 ≤ h y} x`. -/
theorem mem_tangentConeAt_superlevel_of_fderiv_ne_zero
    {h : E → ℝ} {x v : E} (hx0 : h x = 0) (hd : DifferentiableAt ℝ h x)
    (hv : 0 ≤ fderiv ℝ h x v) (hne : fderiv ℝ h x ≠ 0) :
    v ∈ tangentConeAt ℝ≥0 {y : E | 0 ≤ h y} x := by
  refine mem_tangentConeAt_superlevel_of_fderiv_pos hx0 hd hv ?_
  have hex : ∃ z : E, fderiv ℝ h x z ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (ContinuousLinearMap.ext hall)
  rcases hex with ⟨z, hz⟩
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · exact ⟨-z, by simp [hneg]⟩
  · exact ⟨z, hpos⟩

private lemma prod_add_smul_one_snd_mem_Icc {a b t τ : ℝ} (x u : E)
    (hta : a ≤ t) (hτ0 : 0 ≤ τ) (hτb : τ ≤ b - t) :
    ((x, t) + τ • (u, (1 : ℝ))).2 ∈ Icc a b := by
  refine ⟨?_, ?_⟩ <;> (simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]; linarith)

/-- **Space-time superlevel Bouligand tangent-cone regularity**: for continuous `Ψ : E × ℝ → ℝ` and
`𝓢 = {p : E × ℝ | p.2 ∈ Icc a b ∧ 0 ≤ Ψ p}`, at any `(x, t) ∈ 𝓢` with `t < b`, `(v, 1)` belongs to
`tangentConeAt ℝ≥0 𝓢 (x, t)` whenever `0 < Ψ (x, t)`, or `Ψ (x, t) = 0` with local spatial-forward
nonnegativity, or `Ψ (x, t) = 0` with `HasFDerivAt Ψ D (x, t)`, `0 ≤ D (v, 1)`, and
`∃ w, 0 < D (w, 0)`. -/
theorem mem_tangentConeAt_spaceTime_superlevel
    {a b : ℝ} {Ψ : E × ℝ → ℝ} (hΨ : Continuous Ψ) {x v : E} {t : ℝ}
    (hta : a ≤ t) (htb : t < b) (hΨ_nonneg : 0 ≤ Ψ (x, t))
    (hreg : 0 < Ψ (x, t) ∨
      (Ψ (x, t) = 0 ∧ ∃ δ > (0 : ℝ), ∀ y : E, dist y x < δ →
        ∀ s ∈ Icc t (min b (t + δ)), 0 ≤ Ψ (y, s)) ∨
      (Ψ (x, t) = 0 ∧ ∃ D : (E × ℝ) →L[ℝ] ℝ,
        HasFDerivAt Ψ D (x, t) ∧ 0 ≤ D (v, 1) ∧ ∃ w : E, 0 < D (w, 0))) :
    (v, (1 : ℝ)) ∈ tangentConeAt ℝ≥0 {p : E × ℝ | p.2 ∈ Icc a b ∧ 0 ≤ Ψ p} (x, t) := by
  let S : Set (E × ℝ) := {p : E × ℝ | p.2 ∈ Icc a b ∧ 0 ≤ Ψ p}
  rcases hreg with hpos | ⟨_, δ, hδ, hloc⟩ | ⟨h0, D, hd, hv, w, hw_pos⟩
  · have hcont_ray : Continuous (fun τ : ℝ ↦ Ψ (x + τ • v, t + τ)) :=
      hΨ.comp ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
        (continuous_const.add continuous_id))
    have hev : (fun τ : ℝ ↦ Ψ (x + τ • v, t + τ)) ⁻¹' Ioi 0 ∈ 𝓝 (0 : ℝ) :=
      hcont_ray.continuousAt (Ioi_mem_nhds (by simpa using hpos))
    rcases Metric.mem_nhds_iff.mp hev with ⟨τ₁, hτ₁, hball⟩
    refine mem_tangentConeAt_of_ray_mem (lt_min hτ₁ (sub_pos.mpr htb)) fun τ hτ ↦ ?_
    have hτ_lt₁ : τ < τ₁ := hτ.2.trans_le (min_le_left _ _)
    have hτ_lt_bt : τ < b - t := hτ.2.trans_le (min_le_right _ _)
    have hdist : dist τ 0 < τ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]; exact hτ_lt₁
    have hΨ_pos : 0 < Ψ (x + τ • v, t + τ) := hball hdist
    exact ⟨prod_add_smul_one_snd_mem_Icc x v hta hτ.1 hτ_lt_bt.le, by simpa using hΨ_pos.le⟩
  · let τ₀ : ℝ := min (min δ (b - t)) (δ / (‖v‖ + 1))
    have hτ₀_pos : 0 < τ₀ := lt_min (lt_min hδ (sub_pos.mpr htb)) (div_pos hδ (by positivity))
    refine mem_tangentConeAt_of_ray_mem hτ₀_pos fun τ hτ ↦ ?_
    have hτ_lt_δ : τ < δ := hτ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hτ_lt_bt : τ < b - t := hτ.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hτ_lt_v : τ < δ / (‖v‖ + 1) := hτ.2.trans_le (min_le_right _ _)
    have hdist_y : dist (x + τ • v) x < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
      have hmul : τ * (‖v‖ + 1) < δ := (lt_div_iff₀ (by positivity)).mp hτ_lt_v
      nlinarith [norm_nonneg v, hτ.1]
    have hs_mem : t + τ ∈ Icc t (min b (t + δ)) :=
      ⟨by linarith [hτ.1], le_min (by linarith) (by linarith)⟩
    exact ⟨prod_add_smul_one_snd_mem_Icc x v hta hτ.1 hτ_lt_bt.le,
      by simpa using hloc (x + τ • v) hdist_y (t + τ) hs_mem⟩
  · have hstrict : ∀ u : E, 0 < D (u, 1) → (u, (1 : ℝ)) ∈ tangentConeAt ℝ≥0 S (x, t) :=
      fun u hu ↦ by
        have hline : HasDerivAt (fun τ : ℝ ↦ (x, t) + τ • (u, (1 : ℝ))) (u, 1) 0 := by
          simpa only [one_smul, zero_add] using
            ((hasDerivAt_id' (0 : ℝ)).smul_const (u, (1 : ℝ))).const_add (x, t)
        have hd0 : HasFDerivAt Ψ D ((x, t) + (0 : ℝ) • (u, (1 : ℝ))) := by
          simpa only [zero_smul, add_zero] using hd
        have hcomp : HasDerivAt (fun τ : ℝ ↦ Ψ ((x, t) + τ • (u, (1 : ℝ)))) (D (u, 1)) 0 :=
          hd0.comp_hasDerivAt (0 : ℝ) hline
        have hev := hcomp.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hu)
        rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨τ₁, hτ₁, hball⟩
        refine mem_tangentConeAt_of_ray_mem (lt_min hτ₁ (sub_pos.mpr htb)) fun τ hτ ↦ ?_
        have hτ_lt₁ : τ < τ₁ := hτ.2.trans_le (min_le_left _ _)
        have hτ_lt_bt : τ < b - t := hτ.2.trans_le (min_le_right _ _)
        rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
        · exact ⟨prod_add_smul_one_snd_mem_Icc x u hta le_rfl (sub_nonneg.mpr htb.le),
            by simpa using hΨ_nonneg⟩
        · have hdist : dist τ 0 < τ₁ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hτ_pos]; exact hτ_lt₁
          have hpos : 0 < τ⁻¹ • (Ψ ((x, t) + (0 + τ) • (u, (1 : ℝ))) -
              Ψ ((x, t) + (0 : ℝ) • (u, (1 : ℝ)))) := hball ⟨hdist, hτ_pos⟩
          simp only [zero_add, zero_smul, add_zero, h0, sub_zero, smul_eq_mul] at hpos
          exact ⟨prod_add_smul_one_snd_mem_Icc x u hta hτ_pos.le hτ_lt_bt.le,
            (pos_of_mul_pos_right hpos (inv_nonneg.mpr hτ_pos.le)).le⟩
    let useq : ℕ → E × ℝ := fun k ↦ (v + ((1 : ℝ) / (k + 1 : ℝ)) • w, 1)
    have hmem : ∀ k, useq k ∈ tangentConeAt ℝ≥0 S (x, t) := fun k ↦ by
      refine hstrict (v + ((1 : ℝ) / (k + 1 : ℝ)) • w) ?_
      have heq : (v + ((1 : ℝ) / (k + 1 : ℝ)) • w, (1 : ℝ)) =
          (v, (1 : ℝ)) + ((1 : ℝ) / (k + 1 : ℝ)) • (w, (0 : ℝ)) := by ext <;> simp
      have hk_pos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      rw [heq, map_add, map_smul, smul_eq_mul]
      nlinarith
    have hlim : Tendsto useq atTop (𝓝 (v, (1 : ℝ))) := by
      refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
      have h0_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 := (tendsto_const_nhds (x := v)).add (h0_lim.smul_const w)
      rwa [zero_smul ℝ, add_zero] at h1
    exact (isClosed_tangentConeAt S (x, t)).mem_of_tendsto hlim (.of_forall hmem)

/-- **Space-time zeroing barrier invariance on `[a, b]` (open-domain locally Lipschitz form)**:
for a proper real normed space `E`, an open subset `U ⊆ E × ℝ`, a vector field `F : E × ℝ → E`
locally Lipschitz on `U`, a continuous barrier `Ψ : E × ℝ → ℝ`, and a comparison map `γ : ℝ → ℝ`
with `γ 0 = 0`, if every zero-level state `(x, t) ∈ U` with `t ∈ [a, b)` satisfies either local
spatial-forward nonnegativity or Fréchet differentiability with
`-γ (Ψ (x, t)) ≤ fderiv ℝ Ψ (x, t) (F (x, t), 1)` and `∃ w, 0 < fderiv ℝ Ψ (x, t) (w, 0)`, then
every trajectory `x` on `[a, b]` with `0 ≤ Ψ (x a, a)` and `(x t, t) ∈ U` satisfies
`0 ≤ Ψ (x t, t)` for all `t ∈ Icc a b`. -/
theorem spaceTime_superlevel_invariance [ProperSpace E]
    {U : Set (E × ℝ)} (hU : IsOpen U) {F : E × ℝ → E} (hF : LocallyLipschitzOn U F)
    {Ψ : E × ℝ → ℝ} (hΨ : Continuous Ψ) {γ : ℝ → ℝ} (hγ0 : γ 0 = 0)
    {a b : ℝ}
    (hreg : ∀ x : E, ∀ t ∈ Ico a b, (x, t) ∈ U → Ψ (x, t) = 0 →
      (∃ δ > (0 : ℝ), ∀ y : E, dist y x < δ →
        ∀ s ∈ Icc t (min b (t + δ)), 0 ≤ Ψ (y, s)) ∨
      (DifferentiableAt ℝ Ψ (x, t) ∧
        -γ (Ψ (x, t)) ≤ fderiv ℝ Ψ (x, t) (F (x, t), 1) ∧
        ∃ w : E, 0 < fderiv ℝ Ψ (x, t) (w, 0)))
    {x : ℝ → E} (hxa : 0 ≤ Ψ (x a, a)) (hxU : ∀ t ∈ Icc a b, (x t, t) ∈ U)
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (F (x t, t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, 0 ≤ Ψ (x t, t) := by
  let S : Set (E × ℝ) := {p : E × ℝ | p.2 ∈ Icc a b ∧ 0 ≤ Ψ p}
  have hS_closed : IsClosed S :=
    (isClosed_Icc.preimage continuous_snd).inter (isClosed_Ici.preimage hΨ)
  let G : E × ℝ → E × ℝ := fun p ↦ (F p, 1)
  have hG_lip : LocallyLipschitzOn U G := fun p hp ↦ by
    obtain ⟨K, t, ht, hKt⟩ := hF hp
    exact ⟨max K 0, t, ht, hKt.prodMk ((LipschitzWith.const (1 : ℝ)).lipschitzOnWith)⟩
  let Γ : ℝ → E × ℝ := fun s ↦ (x s, s)
  have hΓ_deriv : ∀ s ∈ Icc a b, HasDerivWithinAt Γ (G (Γ s)) (Icc a b) s := fun s hs ↦
    (hx s hs).prodMk (hasDerivAt_id s).hasDerivWithinAt
  have hIco : ∀ t ∈ Ico a b, 0 ≤ Ψ (x t, t) := fun t ht ↦ by
    have hab : a ≤ b := ht.1.trans ht.2.le
    let U' : Set (E × ℝ) := U ∩ (univ ×ˢ Iio b)
    have hU'_open : IsOpen U' := hU.inter (isOpen_univ.prod isOpen_Iio)
    have htan : ∀ p ∈ S ∩ U', G p ∈ tangentConeAt ℝ≥0 S p := by
      rintro ⟨y, s⟩ ⟨⟨hs_Icc, hΨ_nn⟩, hpU, -, hs_lt_b⟩
      refine mem_tangentConeAt_spaceTime_superlevel hΨ hs_Icc.1 hs_lt_b hΨ_nn ?_
      rcases lt_or_eq_of_le hΨ_nn with hpos | hzero
      · exact Or.inl hpos
      · rcases hreg y s ⟨hs_Icc.1, hs_lt_b⟩ hpU hzero.symm with hloc | ⟨hd, hcbf, hw⟩
        · exact Or.inr (Or.inl ⟨hzero.symm, hloc⟩)
        · refine Or.inr (Or.inr ⟨hzero.symm, fderiv ℝ Ψ (y, s), hd.hasFDerivAt, ?_, hw⟩)
          have h0 : -γ (Ψ (y, s)) = 0 := by rw [← hzero, hγ0, neg_zero]
          linarith
    have hstay := nagumo_viability_of_locallyLipschitzOn hS_closed hU'_open
      (hG_lip.mono inter_subset_left) htan (a := a) (b := t) (γ := Γ)
      ⟨⟨le_rfl, hab⟩, hxa⟩
      (fun s hs ↦ ⟨hxU s ⟨hs.1, hs.2.trans ht.2.le⟩, trivial, hs.2.trans_lt ht.2⟩)
      (fun s hs ↦ (hΓ_deriv s ⟨hs.1, hs.2.trans ht.2.le⟩).mono
        (Icc_subset_Icc_right ht.2.le))
    exact (hstay t ⟨ht.1, le_rfl⟩).2
  intro t ht
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · exact hIco t ⟨ht.1, hlt⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | hab_lt
    · exact hxa
    · have hx_c : ContinuousOn x (Icc a t) := fun s hs ↦ (hx s hs).continuousWithinAt
      have hx_cont : ContinuousOn (fun s ↦ Ψ (x s, s)) (Icc a t) :=
        hΨ.comp_continuousOn (hx_c.prodMk continuousOn_id)
      have hne : (𝓝[Ico a t] t).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hab_lt]; infer_instance
      exact ge_of_tendsto
        ((hx_cont t ⟨ht.1, le_rfl⟩).mono Ico_subset_Icc_self).tendsto
        (eventually_nhdsWithin_of_forall hIco)

/-- **Space-time zeroing barrier invariance on `[a, b]` (global `LocallyLipschitz` form)**:
specialization of `PaperLib.ODE.spaceTime_superlevel_invariance` to `U = Set.univ`. -/
theorem spaceTime_superlevel_invariance_of_locallyLipschitz [ProperSpace E]
    {F : E × ℝ → E} (hF : LocallyLipschitz F) {Ψ : E × ℝ → ℝ} (hΨ : Continuous Ψ)
    {γ : ℝ → ℝ} (hγ0 : γ 0 = 0) {a b : ℝ}
    (hreg : ∀ x : E, ∀ t ∈ Ico a b, Ψ (x, t) = 0 →
      (∃ δ > (0 : ℝ), ∀ y : E, dist y x < δ →
        ∀ s ∈ Icc t (min b (t + δ)), 0 ≤ Ψ (y, s)) ∨
      (DifferentiableAt ℝ Ψ (x, t) ∧
        -γ (Ψ (x, t)) ≤ fderiv ℝ Ψ (x, t) (F (x, t), 1) ∧
        ∃ w : E, 0 < fderiv ℝ Ψ (x, t) (w, 0)))
    {x : ℝ → E} (hxa : 0 ≤ Ψ (x a, a))
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (F (x t, t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, 0 ≤ Ψ (x t, t) :=
  spaceTime_superlevel_invariance isOpen_univ (locallyLipschitzOn_univ.mpr hF) hΨ hγ0
    (fun y t ht _ h0 ↦ hreg y t ht h0) hxa (fun _ _ ↦ mem_univ _) hx

/-- **Autonomous infinite-horizon superlevel invariance on `[T, ∞)`**: for continuous `h : E → ℝ`
differentiable on `C = {y | 0 ≤ h y}` with `fderiv ℝ h y ≠ 0` on `frontier C`, locally Lipschitz
`v : E → E`, and `γ 0 = 0` such that `-γ (h y) ≤ fderiv ℝ h y (v y)` on `C`, any trajectory on
`Set.Ici T` starting in `C` remains in `C` for all `t ≥ T`. -/
theorem autonomous_superlevel_invariance_Ici [ProperSpace E]
    {h : E → ℝ} (hh_cont : Continuous h)
    (hh_diff : ∀ y : E, 0 ≤ h y → DifferentiableAt ℝ h y)
    (hh_reg : ∀ y ∈ frontier {z : E | 0 ≤ h z}, fderiv ℝ h y ≠ 0)
    {v : E → E} (hv : LocallyLipschitz v) {γ : ℝ → ℝ} (hγ0 : γ 0 = 0)
    (hcbf : ∀ y : E, 0 ≤ h y → -γ (h y) ≤ fderiv ℝ h y (v y))
    {T : ℝ} {x : ℝ → E} (hxT : 0 ≤ h (x T))
    (hx : ∀ t ∈ Ici T, HasDerivWithinAt x (v (x t)) (Ici T) t) :
    ∀ t ∈ Ici T, 0 ≤ h (x t) := by
  let C : Set E := {z : E | 0 ≤ h z}
  intro t ht
  refine spaceTime_superlevel_invariance_of_locallyLipschitz
    (F := fun p : E × ℝ ↦ v p.1) (Ψ := fun p : E × ℝ ↦ h p.1)
    (hv.comp LipschitzWith.prod_fst.locallyLipschitz)
    (hh_cont.comp continuous_fst) hγ0 (a := T) (b := t) ?_ hxT
    (fun s hs ↦ (hx s hs.1).mono Icc_subset_Ici_self) t ⟨ht, le_rfl⟩
  intro y s _ hy0
  have hyC : y ∈ C := by simp [C, hy0]
  by_cases hy_int : y ∈ interior C
  · rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_int) with ⟨δ, hδ, hball⟩
    exact Or.inl ⟨δ, hδ, fun z hz _ _ ↦ hball hz⟩
  · right
    have hy_fr : y ∈ frontier C := ⟨subset_closure hyC, hy_int⟩
    have hd_y : DifferentiableAt ℝ h y := hh_diff y hyC
    have hd_prod : HasFDerivAt (fun p : E × ℝ ↦ h p.1)
        ((fderiv ℝ h y).comp (ContinuousLinearMap.fst ℝ E ℝ)) (y, s) :=
      hd_y.hasFDerivAt.comp (y, s) (hasFDerivAt_fst (p := (y, s)))
    have hex : ∃ z : E, fderiv ℝ h y z ≠ 0 := by
      by_contra hall; push Not at hall; exact hh_reg y hy_fr (ContinuousLinearMap.ext hall)
    rcases hex with ⟨z, hz⟩
    refine ⟨hd_prod.differentiableAt, ?_, ?_⟩
    · rw [hd_prod.fderiv]; simpa using hcbf y hyC
    · rcases lt_or_gt_of_ne hz with hneg | hpos
      · exact ⟨-z, by rw [hd_prod.fderiv]; simp [hneg]⟩
      · exact ⟨z, by rw [hd_prod.fderiv]; simpa using hpos⟩

end SpaceTimeBarrier

/-! ## 4. Shrinking-Ball Viability Witness on `ℝ²` and Critical-Gradient Sharpness -/

section ViabilityWitnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- **Active shrinking-ball viability witness on `EuclideanSpace ℝ (Fin 2)`**: on `[0, 1]`, the
time-varying barrier `Ψ(x, t) = (2 - t) - ‖x‖ ^ 2`, inward feedback `F(x, t) = -x`, and continuous
zero-preserving strictly increasing gain `γ(r) = 2 * r` satisfy all hypotheses of
`PaperLib.ODE.spaceTime_superlevel_invariance_of_locallyLipschitz` (including spatial gradient
positivity on `Ψ = 0`), and the explicit boundary-starting trajectory `x(t) = exp(-t) • (1, 1)`
remains safe on `[0, 1]` and strictly enters the terminal unit disk at `t = 1`. -/
theorem exists_shrinkingBall_spaceTime_invariant_fin_two :
    let Ψ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ (2 - p.2) - ‖p.1‖ ^ 2
    let F : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ -p.1
    let γ : ℝ → ℝ := fun r ↦ 2 * r
    LocallyLipschitz F ∧ Continuous Ψ ∧ (Continuous γ ∧ γ 0 = 0 ∧ StrictMono γ) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ∀ t ∈ Icc (0 : ℝ) 1,
        DifferentiableAt ℝ Ψ (x, t) ∧
          -γ (Ψ (x, t)) ≤ fderiv ℝ Ψ (x, t) (F (x, t), 1) ∧
          (Ψ (x, t) = 0 → ∃ w : EuclideanSpace ℝ (Fin 2), 0 < fderiv ℝ Ψ (x, t) (w, 0))) ∧
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 2), x 0 ≠ 0 ∧ Ψ (x 0, 0) = 0 ∧
        (∀ t, HasDerivAt x (F (x t, t)) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Ψ (x t, t)) ∧
        0 < Ψ (x 1, 1) := by
  intro Ψ F γ
  have hF_lip : LocallyLipschitz F :=
    ((-ContinuousLinearMap.fst ℝ E2 ℝ).lipschitzWith).locallyLipschitz
  have hΨ_cont : Continuous Ψ :=
    (continuous_const.sub continuous_snd).sub (continuous_fst.norm.pow 2)
  have hγ : Continuous γ ∧ γ 0 = 0 ∧ StrictMono γ :=
    ⟨continuous_const.mul continuous_id, by simp [γ], strictMono_id.const_mul two_pos⟩
  have hΨ_fderiv : ∀ x : E2, ∀ t : ℝ, HasFDerivAt Ψ
      (-(ContinuousLinearMap.snd ℝ E2 ℝ) -
        (2 • innerSL ℝ x).comp (ContinuousLinearMap.fst ℝ E2 ℝ)) (x, t) := fun x t ↦ by
    have h1 : HasFDerivAt (fun p : E2 × ℝ ↦ 2 - p.2)
        (-(ContinuousLinearMap.snd ℝ E2 ℝ)) (x, t) := by
      simpa only [zero_sub] using (hasFDerivAt_const (2 : ℝ) (x, t)).fun_sub hasFDerivAt_snd
    have h2 : HasFDerivAt (fun p : E2 × ℝ ↦ ‖p.1‖ ^ 2)
        ((2 • innerSL ℝ x).comp (ContinuousLinearMap.fst ℝ E2 ℝ)) (x, t) :=
      (hasFDerivAt_fst (p := (x, t))).norm_sq
    exact h1.fun_sub h2
  have hdf_eval : ∀ (x u : E2) (t τ : ℝ),
      fderiv ℝ Ψ (x, t) (u, τ) = -τ - 2 * ⟪x, u⟫_ℝ := fun x u t τ ↦ by
    rw [(hΨ_fderiv x t).fderiv]
    simp
  have hreg_all : ∀ x : E2, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ Ψ (x, t) ∧
        -γ (Ψ (x, t)) ≤ fderiv ℝ Ψ (x, t) (F (x, t), 1) ∧
        (Ψ (x, t) = 0 → ∃ w : E2, 0 < fderiv ℝ Ψ (x, t) (w, 0)) := by
    intro x t ht
    refine ⟨(hΨ_fderiv x t).differentiableAt, ?_, fun h0 ↦ ⟨-x, ?_⟩⟩
    · rw [hdf_eval]
      simp only [F, γ, Ψ, inner_neg_right, real_inner_self_eq_norm_sq]
      linarith [ht.2]
    · have hnorm_sq : ‖x‖ ^ 2 = 2 - t := by dsimp [Ψ] at h0; linarith
      rw [hdf_eval]
      simp only [inner_neg_right, real_inner_self_eq_norm_sq]
      linarith [ht.2, hnorm_sq]
  let x₀ : E2 := WithLp.toLp 2 ![1, 1]
  have hx₀_norm_sq : ‖x₀‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x₀, Fin.sum_univ_two]
    norm_num
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hx₀_norm_sq
  let x : ℝ → E2 := fun t ↦ Real.exp (-t) • x₀
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (F (x t, t)) t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [mul_neg, mul_one] using ((hasDerivAt_id' t).fun_neg).exp
    simpa only [x, F, neg_smul] using hexp.smul_const x₀
  have hx0_Ψ : Ψ (x 0, 0) = 0 := by simp [Ψ, x, hx₀_norm_sq]
  have hstay : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Ψ (x t, t) :=
    spaceTime_superlevel_invariance_of_locallyLipschitz hF_lip hΨ_cont hγ.2.1
      (fun y t ht h0 ↦ Or.inr ⟨(hreg_all y t ⟨ht.1, ht.2.le⟩).1,
        (hreg_all y t ⟨ht.1, ht.2.le⟩).2.1, (hreg_all y t ⟨ht.1, ht.2.le⟩).2.2 h0⟩)
      hx0_Ψ.ge (fun t _ ↦ (hx_deriv t).hasDerivWithinAt)
  refine ⟨hF_lip, hΨ_cont, hγ, hreg_all, x, ?_, hx0_Ψ, hx_deriv, hstay, ?_⟩
  · simpa [x] using hx₀_ne
  · have hnorm1 : ‖x 1‖ ^ 2 = 2 * Real.exp (-1) ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hx₀_norm_sq]; ring
    have hexp_gt : (2 : ℝ) < Real.exp 1 ^ 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    have hexp_inv : Real.exp (-1) ^ 2 < 1 / 2 := by
      rw [Real.exp_neg, inv_pow, one_div]
      exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr hexp_gt
    dsimp [Ψ]
    linarith

/-- **Sharpness of spatial boundary regularity in space-time barrier invariance**: for
`Ψ(x, t) = -x ^ 2` on `ℝ × ℝ`, constant drift `F(x, t) = 1`, comparison gain `γ = id`, and
trajectory `x(t) = t`, all hypotheses of
`PaperLib.ODE.spaceTime_superlevel_invariance_of_locallyLipschitz` hold except spatial gradient
positivity (`fderiv ℝ Ψ (0, t) (w, 0) = 0` for all `w`), yet `Ψ(x t, t) = -t ^ 2 < 0` for every
`t > 0`. -/
theorem spaceTime_superlevel_spatial_regularity_sharp :
    let Ψ : ℝ × ℝ → ℝ := fun p ↦ -p.1 ^ 2
    let F : ℝ × ℝ → ℝ := fun _ ↦ 1
    let γ : ℝ → ℝ := id
    let x : ℝ → ℝ := id
    LocallyLipschitz F ∧ Continuous Ψ ∧ (Continuous γ ∧ γ 0 = 0 ∧ StrictMono γ) ∧
      0 ≤ Ψ (x 0, 0) ∧ (∀ t : ℝ, HasDerivAt x (F (x t, t)) t) ∧
      (∀ y t : ℝ, DifferentiableAt ℝ Ψ (y, t)) ∧
      (∀ y t : ℝ, 0 ≤ Ψ (y, t) → -γ (Ψ (y, t)) ≤ fderiv ℝ Ψ (y, t) (F (y, t), 1)) ∧
      (∀ t w : ℝ, fderiv ℝ Ψ (0, t) (w, 0) = 0) ∧
      ∀ t : ℝ, 0 < t → Ψ (x t, t) < 0 := by
  intro Ψ F γ x
  have hΨ_fderiv : ∀ y t : ℝ,
      HasFDerivAt Ψ (-(2 • innerSL ℝ y).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (y, t) :=
    fun y t ↦ by
      have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ ‖p.1‖ ^ 2)
          ((2 • innerSL ℝ y).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (y, t) :=
        (hasFDerivAt_fst (p := (y, t))).norm_sq
      have h2 := h1.neg
      exact h2.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by simp [Ψ, sq_abs])
  refine ⟨LocallyLipschitz.const 1, (continuous_fst.pow 2).neg,
    ⟨continuous_id, rfl, strictMono_id⟩,
    by simp [Ψ, x], fun t ↦ hasDerivAt_id' t, fun y t ↦ (hΨ_fderiv y t).differentiableAt,
    fun y t hy ↦ ?_, fun t w ↦ ?_, fun t ht ↦ ?_⟩
  · have hy0 : y = 0 := by
      have hle : y ^ 2 ≤ 0 := by dsimp [Ψ] at hy; linarith
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg y))
    subst hy0
    rw [(hΨ_fderiv 0 t).fderiv]
    simp [Ψ, γ]
  · rw [(hΨ_fderiv 0 t).fderiv]
    simp
  · dsimp [Ψ, x]
    nlinarith

end ViabilityWitnesses

end PaperLib.ODE
