/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Analysis/ODE/PerturbedInclusion.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import OpenWorldRecursiveViability.Upstream.DifferentialInclusion
import OpenWorldRecursiveViability.Upstream.Pseudotrajectory

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Perturbed Discrete Differential Inclusions and Lyapunov Tracking

This module develops the continuous-time differential-inclusion method for perturbed discrete
iterative schemes $z_{k+1} = z_k - \eta_k d_k$ with $d_k \in H_\delta(z_k)$ on finite-dimensional
real normed spaces (following Benaïm–Hofbauer–Sorin 2005, Davis–Drusvyatskiy–Kakade–Lee 2020, and
Xiao et al. 2023):

1. **Piecewise-linear cell averaging** (`ODE.lipschitzOnWith_interpolatedPath_Icc`,
   `ODE.lipschitzOnWith_interpolatedPath_Ici`, `ODE.neg_smul_sub_interpolatedPath_mem_of_convex`):
   exact convex-combination representation of increments of `ProbabilityTheory.interpolatedPath`
   across algorithmic clock cells, giving Lipschitz bounds and convex slope inclusions without
   weak-$L^2$ compactness.
2. **Arzelà–Ascoli compactness and limit-curve extraction**
   (`ODE.exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith`,
   `ODE.isDiffInclusionSolOn_of_tendstoUniformlyOn`,
   `ODE.exists_subseq_tendstoUniformlyOn_isDiffInclusionSol_of_perturbed`): diagonal subsequence
   extraction on $[0, \infty)$ for uniformly Lipschitz families in compact subsets of proper spaces,
   closure of differential inclusion solutions under uniform convergence on compacts, and
   extraction of exact Marchaud differential inclusion limit curves from vanishing-step,
   vanishing-perturbation discrete trajectories.
3. **Uniform Lyapunov descent and short-horizon tracking**
   (`ODE.exists_pos_lyapunov_drop_on_compact`, `ODE.exists_stepsize_approx_diffInclusionSolOn`):
   uniform unit-time Lyapunov drop outside any $\varepsilon$-neighborhood of the stable set `A`,
   and uniform finite-horizon approximation of discrete trajectories by exact differential
   inclusion solutions.
4. **Asymptotic and small-stepsize tracking theorems**
   (`ODE.exists_stepsize_bound_eventually_infDist_le_of_compact`,
   `ODE.tendsto_infDist_zero_of_perturbed_inclusion`,
   `ODE.exists_stepsize_bound_trapping_and_infDist_le_of_coercive`): finite-level band descent
   establishing eventual $\varepsilon$-neighborhood attraction for small step sizes and
   perturbations on compact sets, exact convergence $\mathrm{dist}(z_k, A) \to 0$ for diminishing
   step sizes and vanishing perturbations, and automatic sublevel trapping plus attraction for
   coercive Lyapunov functions on closed domains `X`.

## Main declarations

- `ODE.lipschitzOnWith_interpolatedPath_Icc`, `ODE.lipschitzOnWith_interpolatedPath_Ici`,
  `ODE.neg_smul_sub_interpolatedPath_mem_of_convex`: Lipschitz regularity and convex slope
  averaging for piecewise-linear discrete trajectories.
- `ODE.exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith`,
  `ODE.isDiffInclusionSolOn_of_tendstoUniformlyOn`,
  `ODE.exists_subseq_tendstoUniformlyOn_isDiffInclusionSol_of_perturbed`: diagonal Arzelà–Ascoli
  subsequence extraction, closure of solutions, and limit-curve theorem for perturbed discrete
  inclusions.
- `ODE.exists_pos_lyapunov_drop_on_compact`, `ODE.exists_stepsize_approx_diffInclusionSolOn`:
  uniform unit-time Lyapunov descent and uniform finite-horizon differential-inclusion
  approximation.
- `ODE.exists_stepsize_bound_eventually_infDist_le_of_compact`: small-stepsize eventual
  $\varepsilon$-neighborhood tracking on compact sets.
- `ODE.tendsto_infDist_zero_of_perturbed_inclusion`: convergence to `A` under diminishing step
  sizes and vanishing graphical perturbations.
- `ODE.exists_stepsize_bound_trapping_and_infDist_le_of_coercive`: sublevel trapping and eventual
  $\varepsilon$-neighborhood tracking under coercive Lyapunov functions on closed domains.
-/

section

open Filter Finset Function MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal Topology

namespace ODE

/-! ## Private Metric and Analytic Helpers -/

section Helpers

private lemma not_summable_shift {η : ℕ → ℝ} (hdiv : ¬ Summable η) (k₀ : ℕ) :
    ¬ Summable (fun j ↦ η (k₀ + j)) := by
  simpa [Nat.add_comm] using (summable_nat_add_iff k₀).not.mpr hdiv

private lemma mem_cthickening_of_exists_dist_le {E : Type*} [PseudoMetricSpace E]
    {S : Set E} {x y : E} {r : ℝ} (hy : y ∈ S) (hxy : dist x y ≤ r) :
    x ∈ Metric.cthickening r S :=
  Metric.mem_cthickening_iff.mpr <| (Metric.infEDist_le_edist_of_mem hy).trans <| by
    rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxy

private lemma infDist_le_of_mem_closure_thickening {E : Type*} [PseudoMetricSpace E]
    {S : Set E} {z : E} {ε : ℝ} (hε : 0 ≤ ε) (hz : z ∈ closure (Metric.thickening ε S)) :
    Metric.infDist z S ≤ ε := by
  have hsub : closure (Metric.thickening ε S) ⊆ Metric.cthickening ε S :=
    closure_minimal (Metric.thickening_subset_cthickening ε S) Metric.isClosed_cthickening
  rw [Metric.infDist]
  exact ENNReal.toReal_le_of_le_ofReal hε (Metric.mem_cthickening_iff.mp (hsub hz))

private lemma tendsto_of_dist_tendsto_zero {E : Type*} [PseudoMetricSpace E] {a b : ℕ → E} {L : E}
    (hb : Tendsto b atTop (𝓝 L)) (hdiff : Tendsto (fun n ↦ dist (a n) (b n)) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hb hdiff ⊢; intro ε hε
  obtain ⟨N₁, hN₁⟩ := hb (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hdiff (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h2 := hN₂ n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h2
  linarith [dist_triangle (a n) (b n) L, hN₁ n ((le_max_left _ _).trans hn)]

private lemma continuousOn_tendsto_comp {E : Type*} [TopologicalSpace E]
    {X : Set E} {Ψ : E → ℝ} {u : ℕ → E} {x : E}
    (hΨ : ContinuousOn Ψ X) (hx : x ∈ X) (huX : ∀ n, u n ∈ X) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n ↦ Ψ (u n)) atTop (𝓝 (Ψ x)) :=
  (hΨ x hx).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu (Eventually.of_forall huX))

private lemma norm_le_of_mem_setValuedEnlargement {E : Type*} [NormedAddCommGroup E]
    {H : E → Set E} {K : Set E} {ρ₀ M₀ δ : ℝ} {x d : E}
    (hM_nhds : ∀ x ∈ K, ∀ y : E, dist y x ≤ ρ₀ → ∀ v ∈ H y, ‖v‖ ≤ M₀)
    (hx : x ∈ K) (hδ : δ ≤ ρ₀) (hd : d ∈ setValuedEnlargement H δ x) : ‖d‖ ≤ M₀ + ρ₀ := by
  obtain ⟨y, hy, w, hw, hdw⟩ := hd
  have hwM : ‖w‖ ≤ M₀ := hM_nhds x hx y (hy.trans hδ) w hw
  have hd_sub : ‖d - w‖ ≤ ρ₀ := by rw [← dist_eq_norm]; exact hdw.trans hδ
  linarith [norm_sub_norm_le d w]

private lemma mul_lt_of_lt_div_add_one {M d c : ℝ} (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hlt : d < c / (M + 1)) : M * d < c := by
  have hpos : 0 < M + 1 := by linarith
  calc M * d ≤ (M + 1) * d := mul_le_mul_of_nonneg_right (by linarith) hd
    _ < (M + 1) * (c / (M + 1)) := mul_lt_mul_of_pos_left hlt hpos
    _ = c := by field_simp [hpos.ne']

private lemma ae_ne_right_Icc (T : ℝ) : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), t ≠ T := by
  rw [ae_restrict_iff' measurableSet_Icc]
  exact (show ∀ᵐ t : ℝ, t ≠ T by simp [ae_iff, measure_singleton]).mono fun _ ht _ ↦ ht

private lemma lipschitzOnWith_of_isDiffInclusionSolOn_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → Set E} {K : Set E} {M : ℝ≥0} {T : ℝ} {γ : ℝ → E}
    (hM : ∀ x ∈ K, ∀ v ∈ H x, ‖v‖ ≤ M) (hsol : IsDiffInclusionSolOn H T γ)
    (hmem : ∀ t ∈ Set.Icc 0 T, γ t ∈ K) : LipschitzOnWith M γ (Set.Icc 0 T) := by
  obtain ⟨v, hv, hrep, hae⟩ := hsol
  refine IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv hrep ?_
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
  rw [← norm_neg]; exact hM (γ t) (hmem t htmem) (-v t) ht

end Helpers

/-! ## Piecewise-Linear Cell Averaging and Shift Invariance -/

section CellAveraging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma stepClock_add (η : ℕ → ℝ) (k₀ k : ℕ) :
    stepClock (fun j ↦ η (k₀ + j)) k = stepClock η (k₀ + k) - stepClock η k₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [stepClock_succ, ih, show k₀ + (k + 1) = (k₀ + k) + 1 by omega, stepClock_succ]; ring

private lemma interpolatedPath_shift_index {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (hdiv : ¬ Summable η)
    (z : ℕ → E) (k₀ : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    interpolatedPath (fun j ↦ η (k₀ + j)) (fun j ↦ z (k₀ + j)) t =
      interpolatedPath η z (stepClock η k₀ + t) := by
  have hη' : ∀ j, 0 < η (k₀ + j) := fun j ↦ hη (k₀ + j)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [interpolatedPath_stepClock hη]
  · obtain ⟨hle, hlt⟩ := stepClockIndex_spec hη' (not_summable_shift hdiv k₀) ht_pos
    set j := stepClockIndex (fun i ↦ η (k₀ + i)) t
    have hmem : stepClock η k₀ + t ∈ Set.Icc (stepClock η (k₀ + j)) (stepClock η (k₀ + j + 1)) := by
      have h1 := stepClock_add η k₀ j
      have h2 := stepClock_add η k₀ (j + 1)
      rw [show k₀ + (j + 1) = k₀ + j + 1 by omega] at h2
      exact ⟨by linarith, by linarith⟩
    rw [interpolatedPath_eq_on_Icc hη' _ ⟨hle, hlt.le⟩, interpolatedPath_eq_on_Icc hη _ hmem,
      stepClock_add η k₀ j, show k₀ + (j + 1) = k₀ + j + 1 by omega]
    congr 2; ring

private lemma mem_Icc_stepClock_stepClockIndex {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    (hdiv : ¬ Summable η) {t : ℝ} (ht : 0 ≤ t) :
    t ∈ Set.Icc (stepClock η (stepClockIndex η t)) (stepClock η (stepClockIndex η t + 1)) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [stepClock_succ, (hη 0).le]
  · exact ⟨(stepClockIndex_spec hη hdiv hpos).1, (stepClockIndex_spec hη hdiv hpos).2.le⟩

private lemma stepClockIndex_mono {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (hdiv : ¬ Summable η)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : stepClockIndex η a ≤ stepClockIndex η b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · have hlt := (stepClockIndex_spec hη hdiv ha_pos).1.trans_lt
      (hab.trans_lt (stepClockIndex_spec hη hdiv (ha_pos.trans_le hab)).2)
    exact Nat.lt_succ_iff.mp ((stepClock_strictMono hη).lt_iff_lt.mp hlt)

private lemma dist_interpolatedPath_cell_le {η : ℕ → ℝ} {z d : ℕ → E} {k : ℕ} {t : ℝ}
    (hη : ∀ j, 0 < η j) (hstep : z (k + 1) = z k - η k • d k)
    (hcell : t ∈ Set.Icc (stepClock η k) (stepClock η (k + 1))) :
    dist (interpolatedPath η z t) (z k) ≤ η k * ‖d k‖ := by
  rw [dist_eq_norm]
  calc ‖interpolatedPath η z t - z k‖
      ≤ ‖z (k + 1) - z k‖ := norm_interpolatedPath_sub_le hη z hcell
    _ = η k * ‖d k‖ := by
        rw [hstep, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (hη k).le]

private lemma interpolatedPath_sub_eq_sum_and_weights {η : ℕ → ℝ} {z d : ℕ → E}
    (hη : ∀ k, 0 < η k) (hstep : ∀ k, z (k + 1) = z k - η k • d k)
    {n m : ℕ} (hnm : n ≤ m) {a b : ℝ} (hab : a ≤ b)
    (ha : a ∈ Set.Icc (stepClock η n) (stepClock η (n + 1)))
    (hb : b ∈ Set.Icc (stepClock η m) (stepClock η (m + 1))) :
    (interpolatedPath η z b - interpolatedPath η z a =
      ∑ k ∈ Finset.Icc n m, (min b (stepClock η (k + 1)) - max a (stepClock η k)) • (-d k)) ∧
    (∑ k ∈ Finset.Icc n m, (min b (stepClock η (k + 1)) - max a (stepClock η k)) = b - a) ∧
    (∀ k ∈ Finset.Icc n m, 0 ≤ min b (stepClock η (k + 1)) - max a (stepClock η k)) := by
  have hmono := (stepClock_strictMono hη).monotone
  have hcell : ∀ k u v, u ∈ Set.Icc (stepClock η k) (stepClock η (k + 1)) →
      v ∈ Set.Icc (stepClock η k) (stepClock η (k + 1)) →
      interpolatedPath η z v - interpolatedPath η z u = (v - u) • (-d k) := fun k u v hu hv ↦ by
    rw [interpolatedPath_eq_on_Icc hη z hv, interpolatedPath_eq_on_Icc hη z hu,
      add_sub_add_left_eq_sub, ← sub_smul, hstep k, sub_sub_cancel_left, smul_neg, smul_smul]
    have hdiv : ((v - stepClock η k) / η k - (u - stepClock η k) / η k) * η k = v - u := by
      field_simp [(hη k).ne']; ring
    rw [hdiv, ← smul_neg]
  induction m, hnm using Nat.le_induction generalizing b with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton, min_eq_left hb.2,
      max_eq_left ha.1]
    exact ⟨hcell n a b ha hb, rfl, fun k hk ↦ by
      rw [Finset.mem_singleton.mp hk, min_eq_left hb.2, max_eq_left ha.1]; exact sub_nonneg.mpr hab⟩
  | succ m hnm ih =>
    have ha_le_m1 : a ≤ stepClock η (m + 1) := ha.2.trans (hmono (Nat.succ_le_succ hnm))
    obtain ⟨ih_vec, ih_sum, ih_nn⟩ := ih ha_le_m1 ⟨hmono (Nat.le_succ m), le_rfl⟩
    have hIcc : Finset.Icc n (m + 1) = insert (m + 1) (Finset.Icc n m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hcongr : ∀ k ∈ Finset.Icc n m,
        min b (stepClock η (k + 1)) = min (stepClock η (m + 1)) (stepClock η (k + 1)) :=
      fun k hk ↦ by
      have hk1 : stepClock η (k + 1) ≤ stepClock η (m + 1) :=
        hmono (Nat.succ_le_succ (Finset.mem_Icc.mp hk).2)
      rw [min_eq_right (hk1.trans hb.1), min_eq_right hk1]
    have hm1_mem' : stepClock η (m + 1) ∈ Set.Icc (stepClock η (m + 1)) (stepClock η (m + 2)) :=
      ⟨le_rfl, hmono (Nat.le_succ (m + 1))⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hIcc, Finset.sum_insert (by simp), min_eq_left hb.2, max_eq_right ha_le_m1,
        Finset.sum_congr rfl fun k hk ↦ by rw [hcongr k hk], ← ih_vec,
        ← hcell (m + 1) (stepClock η (m + 1)) b hm1_mem' hb]; abel
    · rw [hIcc, Finset.sum_insert (by simp), min_eq_left hb.2, max_eq_right ha_le_m1,
        Finset.sum_congr rfl fun k hk ↦ by rw [hcongr k hk], ih_sum]; ring
    · intro k hk; rw [hIcc, Finset.mem_insert] at hk
      rcases hk with rfl | hk'
      · rw [min_eq_left hb.2, max_eq_right ha_le_m1]; exact sub_nonneg.mpr hb.1
      · rw [hcongr k hk']; exact ih_nn k hk'

/-- If the step directions satisfy `‖d k‖ ≤ M` for all `k` with `stepClock η k ≤ T`, then
`interpolatedPath η z` is `M`-Lipschitz on `Set.Icc 0 T`. -/
theorem lipschitzOnWith_interpolatedPath_Icc {η : ℕ → ℝ} {z d : ℕ → E} {M : ℝ≥0} {T : ℝ}
    (hη : ∀ k, 0 < η k) (hdiv : ¬ Summable η) (hstep : ∀ k, z (k + 1) = z k - η k • d k)
    (hd : ∀ k, stepClock η k ≤ T → ‖d k‖ ≤ M) :
    LipschitzOnWith M (interpolatedPath η z) (Set.Icc 0 T) := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro a ha b hb
  wlog hab : a ≤ b generalizing a b
  · rw [dist_comm, dist_comm a b]; exact this b hb a ha (le_of_not_ge hab)
  have hnm := stepClockIndex_mono hη hdiv ha.1 hab
  obtain ⟨hsum, hw_sum, hw_nn⟩ := interpolatedPath_sub_eq_sum_and_weights hη hstep hnm hab
    (mem_Icc_stepClock_stepClockIndex hη hdiv ha.1)
    (mem_Icc_stepClock_stepClockIndex hη hdiv hb.1)
  rw [dist_comm, dist_eq_norm, hsum, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
  calc ‖∑ k ∈ Finset.Icc (stepClockIndex η a) (stepClockIndex η b),
          (min b (stepClock η (k + 1)) - max a (stepClock η k)) • (-d k)‖
      ≤ ∑ k ∈ Finset.Icc (stepClockIndex η a) (stepClockIndex η b),
          ‖(min b (stepClock η (k + 1)) - max a (stepClock η k)) • (-d k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Icc (stepClockIndex η a) (stepClockIndex η b),
          (min b (stepClock η (k + 1)) - max a (stepClock η k)) * (M : ℝ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [norm_smul, norm_neg, Real.norm_of_nonneg (hw_nn k hk)]
        exact mul_le_mul_of_nonneg_left (hd k (((stepClock_strictMono hη).monotone
          (Finset.mem_Icc.mp hk).2).trans ((mem_Icc_stepClock_stepClockIndex hη hdiv hb.1).1.trans
          hb.2))) (hw_nn k hk)
    _ = (M : ℝ) * (b - a) := by rw [← Finset.sum_mul, hw_sum, mul_comm]

/-- If `‖d k‖ ≤ M` for all `k`, then `interpolatedPath η z` is `M`-Lipschitz on `Set.Ici 0`. -/
theorem lipschitzOnWith_interpolatedPath_Ici {η : ℕ → ℝ} {z d : ℕ → E} {M : ℝ≥0}
    (hη : ∀ k, 0 < η k) (hdiv : ¬ Summable η) (hstep : ∀ k, z (k + 1) = z k - η k • d k)
    (hd : ∀ k, ‖d k‖ ≤ M) : LipschitzOnWith M (interpolatedPath η z) (Set.Ici 0) := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro a ha b hb
  exact (lipschitzOnWith_iff_dist_le_mul.mp (lipschitzOnWith_interpolatedPath_Icc
    (T := max a b) hη hdiv hstep fun k _ ↦ hd k)) a ⟨ha, le_max_left _ _⟩ b ⟨hb, le_max_right _ _⟩

/-- **Convex slope averaging**: if `C : Set E` is convex and `d k ∈ C` for every cell `k` with
positive overlap with `[a, b]` (`0 ≤ a < b`), then the negative average velocity
`-((b - a)⁻¹ • (interpolatedPath η z b - interpolatedPath η z a))` belongs to `C`. -/
theorem neg_smul_sub_interpolatedPath_mem_of_convex {η : ℕ → ℝ} {z d : ℕ → E} {C : Set E}
    (hη : ∀ k, 0 < η k) (hdiv : ¬ Summable η) (hstep : ∀ k, z (k + 1) = z k - η k • d k)
    (hC : Convex ℝ C) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hd : ∀ k ∈ Finset.Icc (stepClockIndex η a) (stepClockIndex η b),
      max a (stepClock η k) < min b (stepClock η (k + 1)) → d k ∈ C) :
    -((b - a)⁻¹ • (interpolatedPath η z b - interpolatedPath η z a)) ∈ C := by
  have hnm := stepClockIndex_mono hη hdiv ha hab.le
  obtain ⟨hsum, hw_sum, hw_nn⟩ := interpolatedPath_sub_eq_sum_and_weights hη hstep hnm hab.le
    (mem_Icc_stepClock_stepClockIndex hη hdiv ha)
    (mem_Icc_stepClock_stepClockIndex hη hdiv (ha.trans hab.le))
  let w : ℕ → ℝ := fun k ↦ min b (stepClock η (k + 1)) - max a (stepClock η k)
  let S := (Finset.Icc (stepClockIndex η a) (stepClockIndex η b)).filter (fun k ↦ 0 < w k)
  have hS_sum : ∑ k ∈ S, w k = b - a := by
    rw [← hw_sum]; refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkS ↦ ?_
    exact le_antisymm (not_lt.mp fun hpos ↦ hkS (Finset.mem_filter.mpr ⟨hk, hpos⟩)) (hw_nn k hk)
  have hS_vec : ∑ k ∈ S, w k • d k = -(interpolatedPath η z b - interpolatedPath η z a) := by
    rw [hsum, ← Finset.sum_neg_distrib]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkS ↦ ?_).trans
      (Finset.sum_congr rfl fun k _ ↦ by rw [smul_neg, neg_neg])
    simp [le_antisymm (not_lt.mp fun hp ↦ hkS (Finset.mem_filter.mpr ⟨hk, hp⟩)) (hw_nn k hk)]
  have hcm := hC.centerMass_mem (fun k hk ↦ (Finset.mem_filter.mp hk).2.le)
    (by rw [hS_sum]; exact sub_pos.mpr hab)
    (fun k hk ↦ hd k (Finset.mem_filter.mp hk).1 (sub_pos.mp (Finset.mem_filter.mp hk).2))
  have hcm_eq : S.centerMass w d =
      -((b - a)⁻¹ • (interpolatedPath η z b - interpolatedPath η z a)) := by
    rw [Finset.centerMass, hS_sum, hS_vec, smul_neg]
  rwa [← hcm_eq]

end CellAveraging

/-! ## Diagonal Arzelà–Ascoli Compactness on `[0, ∞)` -/

section AscoliDiagonal

/-- **Diagonal Arzelà–Ascoli theorem on `[0, ∞)`**: any sequence of uniformly `M`-Lipschitz curves
on `Set.Ici 0` taking values in a compact set `K` has a strictly increasing subsequence converging
uniformly on every compact interval `[0, T]` to an `M`-Lipschitz curve in `K`. -/
theorem exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith
    {E : Type*} [PseudoMetricSpace E]
    {γ : ℕ → ℝ → E} {K : Set E} {M : ℝ≥0} (hK : IsCompact K)
    (hmem : ∀ n : ℕ, ∀ t ≥ (0 : ℝ), γ n t ∈ K)
    (hlip : ∀ n : ℕ, LipschitzOnWith M (γ n) (Set.Ici 0)) :
    ∃ (φ : ℕ → ℕ) (γ_lim : ℝ → E), StrictMono φ ∧ (∀ t ≥ (0 : ℝ), γ_lim t ∈ K) ∧
      LipschitzOnWith M γ_lim (Set.Ici 0) ∧
      ∀ T ≥ (0 : ℝ), TendstoUniformlyOn (fun k ↦ γ (φ k)) γ_lim atTop (Set.Icc 0 T) := by
  classical
  have hQ_ne : Nonempty {q : ℚ // (0 : ℚ) ≤ q} := ⟨⟨0, le_rfl⟩⟩
  obtain ⟨e, he_surj⟩ := exists_surjective_nat {q : ℚ // (0 : ℚ) ≤ q}
  let q : ℕ → ℝ := fun m ↦ ((e m : ℚ) : ℝ)
  have hq_nn : ∀ m : ℕ, 0 ≤ q m := fun m ↦ Rat.cast_nonneg.mpr (e m).2
  have hstep_sub : ∀ (ψ : ℕ → ℕ) (m : ℕ),
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ y ∈ K, Tendsto (fun k ↦ γ (ψ (σ k)) (q m)) atTop (𝓝 y) := by
    intro ψ m
    obtain ⟨y, hy, σ, hσ, hlim⟩ := hK.tendsto_subseq (fun k ↦ hmem (ψ k) (q m) (hq_nn m))
    exact ⟨σ, hσ, y, hy, hlim⟩
  let seq : ℕ → (ℕ → ℕ) := Nat.rec id fun m ψ ↦ ψ ∘ (hstep_sub ψ m).choose
  have hseq_mono : ∀ m, StrictMono (seq m) := fun m ↦ by
    induction m with
    | zero => exact strictMono_id
    | succ m ih => exact ih.comp (hstep_sub (seq m) m).choose_spec.1
  have hseq_le : ∀ m₁ m₂, m₁ ≤ m₂ → ∃ τ : ℕ → ℕ, StrictMono τ ∧ seq m₂ = seq m₁ ∘ τ := by
    intro m₁ m₂ h
    induction m₂, h using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ m₂ _ ih =>
      obtain ⟨τ₁, hτ₁, heq₁⟩ := ih
      refine ⟨τ₁ ∘ (hstep_sub (seq m₂) m₂).choose,
        hτ₁.comp (hstep_sub (seq m₂) m₂).choose_spec.1, ?_⟩
      change seq m₂ ∘ (hstep_sub (seq m₂) m₂).choose = _; rw [heq₁, Function.comp_assoc]
  let φ : ℕ → ℕ := fun k ↦ seq k k
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    have hlt := lt_of_lt_of_le (Nat.lt_succ_self k)
      ((hstep_sub (seq k) k).choose_spec.1.id_le (k + 1))
    exact hseq_mono k hlt
  have hconv_q : ∀ m : ℕ, ∃ y ∈ K, Tendsto (fun k ↦ γ (φ k) (q m)) atTop (𝓝 y) := fun m ↦ by
    obtain ⟨y, hy, hlim⟩ := (hstep_sub (seq m) m).choose_spec.2
    refine ⟨y, hy, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    refine ⟨max (m + 1) N, fun k hk ↦ ?_⟩
    obtain ⟨τ, hτ, heq⟩ := hseq_le (m + 1) k ((le_max_left _ _).trans hk)
    have hφk : φ k = seq (m + 1) (τ k) := by dsimp only [φ]; rw [heq]; rfl
    rw [hφk]; exact hN (τ k) (((le_max_right _ _).trans hk).trans (hτ.id_le k))
  have hcauchy_all : ∀ t ≥ (0 : ℝ), CauchySeq (fun k ↦ γ (φ k) t) := fun t ht ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨r, hr1, hr2⟩ :=
      exists_rat_btwn (lt_add_of_pos_right t (show 0 < (ε / 3) / ((M : ℝ) + 1) by positivity))
    obtain ⟨m, hm⟩ := he_surj ⟨r, by exact_mod_cast (ht.trans hr1.le)⟩
    obtain ⟨_, _, hlim⟩ := hconv_q m
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have hdist_qt : dist t (q m) < (ε / 3) / ((M : ℝ) + 1) := by
      rw [show q m = (r : ℝ) by simp [q, hm], Real.dist_eq, abs_of_neg (sub_neg.mpr hr1), neg_sub]
      linarith
    have hlip_pt : ∀ k, dist (γ (φ k) t) (γ (φ k) (q m)) < ε / 3 := fun k ↦
      ((lipschitzOnWith_iff_dist_le_mul.mp (hlip (φ k))) t ht (q m) (hq_nn m)).trans_lt
        (mul_lt_of_lt_div_add_one M.coe_nonneg dist_nonneg hdist_qt)
    have htri := dist_triangle (γ (φ i) t) (γ (φ i) (q m)) (γ (φ j) t)
    have htri2 := dist_triangle (γ (φ i) (q m)) (γ (φ j) (q m)) (γ (φ j) t)
    rw [dist_comm (γ (φ j) (q m))] at htri2
    linarith [hlip_pt i, hlip_pt j, hN i hi j hj]
  have hex_lim : ∀ t ≥ (0 : ℝ), ∃ y ∈ K, Tendsto (fun k ↦ γ (φ k) t) atTop (𝓝 y) := fun t ht ↦ by
    obtain ⟨y, hy, σ, hσ, hsub_lim⟩ := hK.tendsto_subseq (fun k ↦ hmem (φ k) t ht)
    exact ⟨y, hy, tendsto_nhds_of_cauchySeq_of_subseq (hcauchy_all t ht) hσ.tendsto_atTop hsub_lim⟩
  let γ_lim : ℝ → E := fun t ↦ if ht : 0 ≤ t then (hex_lim t ht).choose else γ 0 0
  have hγ_mem : ∀ t ≥ (0 : ℝ), γ_lim t ∈ K := fun t ht ↦ by
    simp only [γ_lim, dite_eq_left ht]; exact (hex_lim t ht).choose_spec.1
  have hγ_pt : ∀ t ≥ (0 : ℝ), Tendsto (fun k ↦ γ (φ k) t) atTop (𝓝 (γ_lim t)) := fun t ht ↦ by
    simp only [γ_lim, dite_eq_left ht]; exact (hex_lim t ht).choose_spec.2
  have hγ_lip : LipschitzOnWith M γ_lim (Set.Ici 0) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro s hs t ht
    refine le_of_tendsto ((hγ_pt s hs).dist (hγ_pt t ht))
      (Eventually.of_forall fun k ↦ (lipschitzOnWith_iff_dist_le_mul.mp (hlip (φ k))) s hs t ht)
  refine ⟨φ, γ_lim, hφ_mono, hγ_mem, hγ_lip, fun T hT ↦ ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  set δ : ℝ := (ε / 3) / (2 * ((M : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨F, hF⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).elim_finite_subcover
    (fun s : ℝ ↦ ball s δ) (fun _ ↦ isOpen_ball)
    (fun s _ ↦ mem_iUnion.mpr ⟨s, mem_ball_self hδ⟩)
  have hcover_pts : ∀ s : ℝ, ∃ y : ℝ, y ∈ Set.Icc (0 : ℝ) T ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, t ∈ ball s δ → dist t y < 2 * δ) := fun s ↦ by
    by_cases hne : (Set.Icc (0 : ℝ) T ∩ ball s δ).Nonempty
    · obtain ⟨y, hyI, hyB⟩ := hne
      refine ⟨y, hyI, fun t _ htB ↦ ?_⟩
      rw [mem_ball] at hyB htB; linarith [dist_triangle t s y, dist_comm s y]
    · exact ⟨0, ⟨le_rfl, hT⟩, fun t htI htB ↦ False.elim (hne ⟨t, htI, htB⟩)⟩
  choose y hyI hy_close using hcover_pts
  have hN_F : ∀ s ∈ F, ∃ N : ℕ, ∀ k ≥ N, dist (γ_lim (y s)) (γ (φ k) (y s)) < ε / 3 := fun s _ ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hγ_pt (y s) (hyI s).1) (ε / 3) (by positivity)
    exact ⟨N, fun k hk ↦ by rw [dist_comm]; exact hN k hk⟩
  choose NF hNF using hN_F
  refine eventually_atTop.mpr ⟨F.sup fun s ↦ if hs : s ∈ F then NF s hs else 0, fun k hk t ht ↦ ?_⟩
  obtain ⟨s, hsF, hts⟩ := mem_iUnion₂.mp (hF ht)
  have hle_sup : NF s hsF ≤ F.sup fun u ↦ if hu : u ∈ F then NF u hu else 0 := by
    simpa [hsF] using Finset.le_sup (f := fun u ↦ if hu : u ∈ F then NF u hu else 0) hsF
  have hdist_ty : dist t (y s) < (ε / 3) / ((M : ℝ) + 1) := by
    have h1 := hy_close s t ht hts
    have h2 : 2 * δ = (ε / 3) / ((M : ℝ) + 1) := by
      dsimp only [δ]; field_simp [show ((M : ℝ) + 1) ≠ 0 by positivity]
    linarith
  have hM_ty : (M : ℝ) * dist t (y s) < ε / 3 :=
    mul_lt_of_lt_div_add_one M.coe_nonneg dist_nonneg hdist_ty
  have h1 := ((lipschitzOnWith_iff_dist_le_mul.mp hγ_lip) t ht.1 (y s) (hyI s).1).trans_lt hM_ty
  have h2 := hNF s hsF k (hle_sup.trans hk)
  have h3 : dist (γ (φ k) (y s)) (γ (φ k) t) < ε / 3 := by
    rw [dist_comm]
    exact ((lipschitzOnWith_iff_dist_le_mul.mp (hlip (φ k))) t ht.1 (y s) (hyI s).1).trans_lt hM_ty
  linarith [dist_triangle (γ_lim t) (γ_lim (y s)) (γ (φ k) t),
    dist_triangle (γ_lim (y s)) (γ (φ k) (y s)) (γ (φ k) t)]

private lemma exists_subseq_tendstoUniformlyOn_Icc_fixed
    {E : Type*} [PseudoMetricSpace E]
    {γ : ℕ → ℝ → E} {K : Set E} {M : ℝ≥0} {T : ℝ} (hT : 0 ≤ T) (hK : IsCompact K)
    (hmem : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, γ n t ∈ K)
    (hlip : ∀ n : ℕ, LipschitzOnWith M (γ n) (Set.Icc 0 T)) :
    ∃ (φ : ℕ → ℕ) (γ_lim : ℝ → E), StrictMono φ ∧ (∀ t ∈ Set.Icc 0 T, γ_lim t ∈ K) ∧
      LipschitzOnWith M γ_lim (Set.Icc 0 T) ∧
      TendstoUniformlyOn (fun k ↦ γ (φ k)) γ_lim atTop (Set.Icc 0 T) := by
  let γext : ℕ → ℝ → E := fun n t ↦ γ n (min t T)
  have hmem_ext : ∀ n, ∀ t ≥ (0 : ℝ), γext n t ∈ K := fun n t ht ↦
    hmem n (min t T) ⟨le_min ht hT, min_le_right _ _⟩
  have hlip_ext : ∀ n, LipschitzOnWith M (γext n) (Set.Ici 0) := fun n ↦ by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro a ha b hb
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp (hlip n))
      (min a T) ⟨le_min ha hT, min_le_right _ _⟩ (min b T) ⟨le_min hb hT, min_le_right _ _⟩
    have h2 : dist (min a T) (min b T) ≤ dist a b := by
      rw [Real.dist_eq, Real.dist_eq, abs_le]
      rcases le_total a T with haT | hTa <;> rcases le_total b T with hbT | hTb
      · rw [min_eq_left haT, min_eq_left hbT]; exact ⟨neg_abs_le (a - b), le_abs_self (a - b)⟩
      · rw [min_eq_left haT, min_eq_right hTb]
        have h1 : |a - b| = b - a :=
          (abs_of_nonpos (sub_nonpos.mpr (haT.trans hTb))).trans (neg_sub a b)
        exact ⟨by linarith, by linarith⟩
      · rw [min_eq_right hTa, min_eq_left hbT]
        have h1 : |a - b| = a - b := abs_of_nonneg (sub_nonneg.mpr (hbT.trans hTa))
        exact ⟨by linarith, by linarith⟩
      · rw [min_eq_right hTa, min_eq_right hTb, sub_self]
        exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
    exact h1.trans (mul_le_mul_of_nonneg_left h2 M.coe_nonneg)
  obtain ⟨φ, γ_lim, hφ, hlim_mem, hlim_lip, hlim_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith hK hmem_ext hlip_ext
  refine ⟨φ, γ_lim, hφ, fun t ht ↦ hlim_mem t ht.1, hlim_lip.mono fun _ ht ↦ ht.1, ?_⟩
  exact (hlim_unif T hT).congr (Eventually.of_forall fun k t ht ↦ by simp [γext, min_eq_left ht.2])

end AscoliDiagonal

/-! ## Limit-Curve Theorems for Differential Inclusions and Perturbed Schemes -/

section LimitCurve

private lemma choose_right_increment_for_slope {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ → E} {t T c ε : ℝ} {v : E}
    (htT : t < T) (hc : 0 < c) (hε : 0 < ε) (hdt : HasDerivAt γ v t) :
    ∃ h : ℝ, 0 < h ∧ h < T - t ∧ h < c ∧ dist (h⁻¹ • (γ (t + h) - γ t)) v < ε := by
  have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < T - t := Ioo_mem_nhdsGT (sub_pos.mpr htT)
  have h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < c := Ioo_mem_nhdsGT hc
  have h3 : ∀ᶠ h in 𝓝[>] (0 : ℝ), dist (h⁻¹ • (γ (t + h) - γ t)) v < ε :=
    HasDerivAt.tendsto_slope_zero_right hdt |>.eventually (Metric.ball_mem_nhds v hε)
      |>.mono fun _ hh ↦ Metric.mem_ball.mp hh
  obtain ⟨h, hh1, hh2, hh3⟩ := (h1.and (h2.and h3)).exists
  exact ⟨h, hh1.1, hh1.2, hh2.2, hh3⟩

private lemma neg_deriv_mem_of_closure_thickening_slopes
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → Set E} (hH : IsMarchaudMap H) {T : ℝ} {γ_lim : ℝ → E} {v : ℝ → E}
    (ht : ∀ ε > (0 : ℝ), ∀ t ∈ Set.Icc 0 T, t ≠ T → HasDerivAt γ_lim (v t) t →
      ∃ h : ℝ, 0 < h ∧ t + h ∈ Set.Icc 0 T ∧ dist (h⁻¹ • (γ_lim (t + h) - γ_lim t)) (v t) < ε / 2 ∧
        -(h⁻¹ • (γ_lim (t + h) - γ_lim t)) ∈ closure (Metric.thickening (ε / 2) (H (γ_lim t)))) :
    ∀ t ∈ Set.Icc 0 T, t ≠ T → HasDerivAt γ_lim (v t) t → -v t ∈ H (γ_lim t) := by
  intro t htmem htT hdt
  rw [(hH.isClosed_apply (γ_lim t)).mem_iff_infDist_zero (hH.nonempty (γ_lim t))]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
  rw [zero_add]
  obtain ⟨h, _, _, hh_slope, havg_mem⟩ := ht ε hε t htmem htT hdt
  have hinf1 := infDist_le_of_mem_closure_thickening (half_pos hε).le havg_mem
  have hinf2 : Metric.infDist (-v t) (H (γ_lim t)) ≤
      Metric.infDist (-(h⁻¹ • (γ_lim (t + h) - γ_lim t))) (H (γ_lim t)) +
        dist (-v t) (-(h⁻¹ • (γ_lim (t + h) - γ_lim t))) := Metric.infDist_le_infDist_add_dist
  rw [dist_neg_neg, dist_comm] at hinf2
  linarith

private lemma perturbed_slope_mem_closure_thickening
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → Set E} (hH : IsMarchaudMap H)
    {T : ℝ} {z d : ℕ → ℕ → E} {η : ℕ → ℕ → ℝ} {ε_step δ : ℕ → ℝ} {γ_lim : ℝ → E}
    {M : ℝ≥0} (hη_pos : ∀ n k, 0 < η n k) (hη_div : ∀ n, ¬ Summable (η n))
    (hη_le : ∀ n k, η n k ≤ ε_step n) (hε_lim : Tendsto ε_step atTop (𝓝 0))
    (hδ_lim : Tendsto δ atTop (𝓝 0)) (hstep : ∀ n k, z n (k + 1) = z n k - η n k • d n k)
    (hpert : ∀ n k, stepClock (η n) k ≤ T → d n k ∈ setValuedEnlargement H (δ n) (z n k))
    (hd_bdd : ∀ᶠ n in atTop, ∀ k, stepClock (η n) k ≤ T → ‖d n k‖ ≤ M)
    (hlim_lip : LipschitzOnWith M γ_lim (Set.Icc 0 T))
    (hunif : TendstoUniformlyOn (fun n ↦ interpolatedPath (η n) (z n)) γ_lim atTop (Set.Icc 0 T))
    {t h ε ρ : ℝ} (htmem : t ∈ Set.Icc 0 T) (hh_pos : 0 < h) (hth_mem : t + h ∈ Set.Icc 0 T)
    (hhρ : h < (ρ / 4) / ((M : ℝ) + 1)) (hρ : 0 < ρ)
    (hsub_enl : setValuedEnlargement H ρ (γ_lim t) ⊆ Metric.thickening (ε / 2) (H (γ_lim t))) :
    -(h⁻¹ • (γ_lim (t + h) - γ_lim t)) ∈ closure (Metric.thickening (ε / 2) (H (γ_lim t))) := by
  have hMeps_lim : Tendsto (fun n ↦ (M : ℝ) * ε_step n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hε_lim.const_mul (M : ℝ)
  have hlim_q := (((hunif.tendsto_at hth_mem).sub (hunif.tendsto_at htmem)).const_smul h⁻¹).neg
  refine isClosed_closure.mem_of_tendsto hlim_q ?_
  have hev_unif : ∀ᶠ n in atTop, ∀ s ∈ Set.Icc 0 T,
      dist (γ_lim s) (interpolatedPath (η n) (z n) s) < ρ / 4 :=
    Metric.tendstoUniformlyOn_iff.mp hunif (ρ / 4) (by positivity)
  have hev_δ : ∀ᶠ n in atTop, δ n < ρ / 4 :=
    hδ_lim.eventually (gt_mem_nhds (show 0 < ρ / 4 by positivity))
  have hev_M : ∀ᶠ n in atTop, (M : ℝ) * ε_step n < ρ / 4 :=
    hMeps_lim.eventually (gt_mem_nhds (show 0 < ρ / 4 by positivity))
  have hC : Convex ℝ (Metric.thickening (ε / 2) (H (γ_lim t))) :=
    (hH.convex (γ_lim t)).thickening (ε / 2)
  filter_upwards [hev_unif, hev_δ, hev_M, hd_bdd] with n hn_unif hn_δ hn_Meps hn_bdd
  have hq : -(((t + h) - t)⁻¹ •
      (interpolatedPath (η n) (z n) (t + h) - interpolatedPath (η n) (z n) t)) ∈
      Metric.thickening (ε / 2) (H (γ_lim t)) := by
    refine neg_smul_sub_interpolatedPath_mem_of_convex (hη_pos n) (hη_div n) (hstep n)
      hC htmem.1 (lt_add_of_pos_right t hh_pos) ?_
    intro k _ hpos_w
    set s : ℝ := max t (stepClock (η n) k)
    have hs_mem_Icc : s ∈ Set.Icc 0 T :=
      ⟨htmem.1.trans (le_max_left _ _), hpos_w.le.trans ((min_le_left _ _).trans hth_mem.2)⟩
    have hs_cell : s ∈ Set.Icc (stepClock (η n) k) (stepClock (η n) (k + 1)) :=
      ⟨le_max_right _ _, hpos_w.le.trans (min_le_right _ _)⟩
    have hclk_k : stepClock (η n) k ≤ T := (le_max_right _ _).trans hs_mem_Icc.2
    have hdist_zk_s : dist (z n k) (interpolatedPath (η n) (z n) s) < ρ / 4 := by
      rw [dist_comm]
      have h1 := dist_interpolatedPath_cell_le (hη_pos n) (hstep n k) hs_cell
      have h2 : η n k * ‖d n k‖ ≤ ε_step n * (M : ℝ) :=
        mul_le_mul (hη_le n k) (hn_bdd k hclk_k) (norm_nonneg _)
          ((hη_pos n k).le.trans (hη_le n k))
      linarith [mul_comm (ε_step n) (M : ℝ)]
    have hdist_s_lim : dist (interpolatedPath (η n) (z n) s) (γ_lim s) < ρ / 4 := by
      rw [dist_comm]; exact hn_unif s hs_mem_Icc
    have hst : dist s t ≤ h := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
      linarith [hpos_w.le.trans (min_le_left _ _)]
    have hdist_lim_t : dist (γ_lim s) (γ_lim t) < ρ / 4 :=
      ((lipschitzOnWith_iff_dist_le_mul.mp hlim_lip) s hs_mem_Icc t htmem).trans_lt
        (mul_lt_of_lt_div_add_one M.coe_nonneg dist_nonneg (hst.trans_lt hhρ))
    obtain ⟨y, hy, w, hw, hdw⟩ := hpert n k hclk_k
    have hy_gt : dist y (γ_lim t) ≤ ρ := by
      linarith [dist_triangle y (z n k) (γ_lim t),
        dist_triangle (z n k) (interpolatedPath (η n) (z n) s) (γ_lim t),
        dist_triangle (interpolatedPath (η n) (z n) s) (γ_lim s) (γ_lim t)]
    exact hsub_enl ⟨y, hy_gt, w, hw, hdw.trans (by linarith)⟩
  rw [add_sub_cancel_left] at hq
  exact subset_closure hq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Closedness of differential inclusion solutions under uniform convergence**: if `H` is a
Marchaud map and `γs n` are solutions on `[0, T]` staying in a compact set `K` and converging
uniformly on `[0, T]` to `γ_lim`, then `γ_lim` is a solution on `[0, T]` in `K`. -/
theorem isDiffInclusionSolOn_of_tendstoUniformlyOn {H : E → Set E} (hH : IsMarchaudMap H)
    {K : Set E} (hK : IsCompact K) {T : ℝ} (hT : 0 < T) {γs : ℕ → ℝ → E} {γ_lim : ℝ → E}
    (hsol : ∀ n : ℕ, IsDiffInclusionSolOn H T (γs n))
    (hmem : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, γs n t ∈ K)
    (hunif : TendstoUniformlyOn γs γ_lim atTop (Set.Icc 0 T)) :
    IsDiffInclusionSolOn H T γ_lim ∧ ∀ t ∈ Set.Icc 0 T, γ_lim t ∈ K := by
  obtain ⟨M, hM0, hM⟩ := hH.isLocallyBounded.exists_bound_on_isCompact hK
  let Mnn : ℝ≥0 := ⟨M, hM0⟩
  have hlip_n : ∀ n, LipschitzOnWith Mnn (γs n) (Set.Icc 0 T) := fun n ↦
    lipschitzOnWith_of_isDiffInclusionSolOn_compact hM (hsol n) (hmem n)
  have hlim_mem : ∀ t ∈ Set.Icc 0 T, γ_lim t ∈ K := fun t ht ↦
    hK.isClosed.mem_of_tendsto (hunif.tendsto_at ht) (Eventually.of_forall fun n ↦ hmem n t ht)
  have hlim_lip : LipschitzOnWith Mnn γ_lim (Set.Icc 0 T) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro a ha b hb
    refine le_of_tendsto ((hunif.tendsto_at ha).dist (hunif.tendsto_at hb))
      (Eventually.of_forall fun n ↦ (lipschitzOnWith_iff_dist_le_mul.mp (hlip_n n)) a ha b hb)
  obtain ⟨v, hv_int, hrep, hae_v⟩ := lipschitzOnWith_isAbsolutelyContinuousOn hT.le hlim_lip
  refine ⟨⟨v, hv_int, hrep, ?_⟩, hlim_mem⟩
  filter_upwards [hae_v, ae_restrict_mem measurableSet_Icc, ae_ne_right_Icc T] with
    t ⟨hdt, _⟩ htmem htT
  refine neg_deriv_mem_of_closure_thickening_slopes hH (fun ε hε t htmem htT hdt ↦ ?_)
    t htmem htT hdt
  obtain ⟨δ, hδ, hsub⟩ := hH.exists_delta_subset_thickening (γ_lim t) (half_pos hε)
  obtain ⟨h, hh_pos, hhT, hhδ, hh_slope⟩ := choose_right_increment_for_slope
    (htmem.2.lt_of_ne htT) (show 0 < (δ / 2) / (M + 1) by positivity) (half_pos hε) hdt
  have hth_mem : t + h ∈ Set.Icc 0 T := ⟨by linarith [htmem.1], by linarith⟩
  refine ⟨h, hh_pos, hth_mem, hh_slope, ?_⟩
  have hlim_q := (((hunif.tendsto_at hth_mem).sub (hunif.tendsto_at htmem)).const_smul h⁻¹).neg
  refine isClosed_closure.mem_of_tendsto hlim_q ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (δ / 2) (half_pos hδ)] with n hn
  obtain ⟨vn, hvn_int, hvn_rep, hvn_ae⟩ := hsol n
  have hsub_int : Set.Ioc t (t + h) ⊆ Set.Icc 0 T := fun s hs ↦
    ⟨htmem.1.trans hs.1.le, hs.2.trans hth_mem.2⟩
  have hvn_Ioc : IntegrableOn (fun s ↦ -vn s) (Set.Ioc t (t + h)) volume :=
    (hvn_int.mono_set (by
      rw [uIcc_of_le (by linarith : t ≤ t + h), uIcc_of_le hT.le]
      exact Set.Icc_subset_Icc htmem.1 hth_mem.2)).1.neg
  have hvn_thick : ∀ᵐ s ∂(volume.restrict (Set.Ioc t (t + h))),
      -vn s ∈ Metric.thickening (ε / 2) (H (γ_lim t)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_int hvn_ae,
      ae_restrict_mem measurableSet_Ioc] with s hs hsmem
    have hsI : s ∈ Set.Icc 0 T := hsub_int hsmem
    have hst : dist s t ≤ h := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsmem.1.le)]; linarith [hsmem.2]
    have hdist_lim : dist (γ_lim s) (γ_lim t) < δ / 2 :=
      ((lipschitzOnWith_iff_dist_le_mul.mp hlim_lip) s hsI t htmem).trans_lt
        (mul_lt_of_lt_div_add_one hM0 dist_nonneg (hst.trans_lt hhδ))
    have hdist_n : dist (γs n s) (γ_lim t) < δ := by
      have := hn s hsI; rw [dist_comm] at this
      linarith [dist_triangle (γs n s) (γ_lim s) (γ_lim t)]
    exact hsub (γs n s) hdist_n hs
  have hvol_ne0 : volume (Set.Ioc t (t + h)) ≠ 0 := by
    rw [Real.volume_Ioc, add_sub_cancel_left]; exact (ENNReal.ofReal_pos.mpr hh_pos).ne'
  have hvol_top : volume (Set.Ioc t (t + h)) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have havg := ((hH.convex (γ_lim t)).thickening (ε / 2)).set_average_mem_closure
    hvol_ne0 hvol_top hvn_thick hvn_Ioc
  have havg_eq : ⨍ s in Set.Ioc t (t + h), (-vn s) ∂volume = -(h⁻¹ • (γs n (t + h) - γs n t)) := by
    rw [setAverage_eq, Real.volume_real_Ioc_of_le (by linarith : t ≤ t + h), add_sub_cancel_left,
      MeasureTheory.integral_neg, smul_neg]
    congr 2
    rw [hvn_rep (t + h) hth_mem, hvn_rep t htmem, add_sub_add_left_eq_sub]
    have h1 : IntervalIntegrable vn volume 0 t := hvn_int.mono_set (by
      rw [uIcc_of_le htmem.1, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right htmem.2)
    have h2 : IntervalIntegrable vn volume t (t + h) := hvn_int.mono_set (by
      rw [uIcc_of_le (by linarith : t ≤ t + h), uIcc_of_le hT.le]
      exact Set.Icc_subset_Icc htmem.1 hth_mem.2)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left,
      intervalIntegral.integral_of_le (by linarith : t ≤ t + h)]
  rwa [← havg_eq]

/-- Core finite-horizon limit-curve verification for perturbed discrete trajectories. -/
private lemma isDiffInclusionSolOn_of_perturbed_tendstoUniformlyOn {H : E → Set E}
    (hH : IsMarchaudMap H) {K : Set E} (hK : IsCompact K) {T : ℝ} (hT : 0 < T)
    {z d : ℕ → ℕ → E} {η : ℕ → ℕ → ℝ} {ε_step δ : ℕ → ℝ} {γ_lim : ℝ → E}
    (hη_pos : ∀ n k, 0 < η n k) (hη_div : ∀ n, ¬ Summable (η n))
    (hη_le : ∀ n k, η n k ≤ ε_step n) (hε_lim : Tendsto ε_step atTop (𝓝 0))
    (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hstep : ∀ n k, z n (k + 1) = z n k - η n k • d n k)
    (hmem : ∀ n k, stepClock (η n) k ≤ T → z n k ∈ K)
    (hpert : ∀ n k, stepClock (η n) k ≤ T → d n k ∈ setValuedEnlargement H (δ n) (z n k))
    (hunif : TendstoUniformlyOn (fun n ↦ interpolatedPath (η n) (z n)) γ_lim atTop (Set.Icc 0 T)) :
    IsDiffInclusionSolOn H T γ_lim ∧ ∀ t ∈ Set.Icc 0 T, γ_lim t ∈ K := by
  obtain ⟨ρ₀, hρ₀, M₀, hM₀, hM_nhds⟩ := hH.isLocallyBounded.exists_nhds_bound_on_isCompact hK
  let M : ℝ≥0 := ⟨M₀ + ρ₀, by positivity⟩
  have hd_bdd : ∀ᶠ n in atTop, ∀ k, stepClock (η n) k ≤ T → ‖d n k‖ ≤ M := by
    filter_upwards [hδ_lim.eventually (Metric.ball_mem_nhds 0 hρ₀)] with n hn k hk
    have hδ_le : δ n ≤ ρ₀ := by
      have hlt := Metric.mem_ball.mp hn; rw [Real.dist_eq, sub_zero] at hlt
      exact (le_abs_self _).trans hlt.le
    exact norm_le_of_mem_setValuedEnlargement hM_nhds (hmem n k hk) hδ_le (hpert n k hk)
  have hlip_ev : ∀ᶠ n in atTop, LipschitzOnWith M (interpolatedPath (η n) (z n)) (Set.Icc 0 T) :=
    hd_bdd.mono fun n hn ↦ lipschitzOnWith_interpolatedPath_Icc (hη_pos n) (hη_div n) (hstep n) hn
  have hlim_lip : LipschitzOnWith M γ_lim (Set.Icc 0 T) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro a ha b hb
    refine le_of_tendsto ((hunif.tendsto_at ha).dist (hunif.tendsto_at hb))
      (hlip_ev.mono fun n hn ↦ (lipschitzOnWith_iff_dist_le_mul.mp hn) a ha b hb)
  have hMeps_lim : Tendsto (fun n ↦ (M : ℝ) * ε_step n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hε_lim.const_mul (M : ℝ)
  have hcell_close : ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T,
      dist (z n (stepClockIndex (η n) t)) (interpolatedPath (η n) (z n) t) ≤
        (M : ℝ) * ε_step n := by
    filter_upwards [hd_bdd] with n hn t ht
    set k := stepClockIndex (η n) t
    have hcell := mem_Icc_stepClock_stepClockIndex (hη_pos n) (hη_div n) ht.1
    rw [dist_comm]
    calc dist (interpolatedPath (η n) (z n) t) (z n k)
        ≤ η n k * ‖d n k‖ := dist_interpolatedPath_cell_le (hη_pos n) (hstep n k) hcell
      _ ≤ ε_step n * (M : ℝ) := mul_le_mul (hη_le n k) (hn k (hcell.1.trans ht.2))
          (norm_nonneg _) ((hη_pos n k).le.trans (hη_le n k))
      _ = (M : ℝ) * ε_step n := mul_comm _ _
  have hlim_mem : ∀ t ∈ Set.Icc 0 T, γ_lim t ∈ K := fun t ht ↦ by
    have hdiff : Tendsto (fun n ↦ dist (z n (stepClockIndex (η n) t))
        (interpolatedPath (η n) (z n) t)) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
        (hcell_close.mono fun n hn ↦ hn t ht) hMeps_lim
    exact hK.isClosed.mem_of_tendsto (tendsto_of_dist_tendsto_zero (hunif.tendsto_at ht) hdiff)
      (Eventually.of_forall fun n ↦
        hmem n _ ((mem_Icc_stepClock_stepClockIndex (hη_pos n) (hη_div n) ht.1).1.trans ht.2))
  obtain ⟨v, hv_int, hrep, hae_v⟩ := lipschitzOnWith_isAbsolutelyContinuousOn hT.le hlim_lip
  refine ⟨⟨v, hv_int, hrep, ?_⟩, hlim_mem⟩
  filter_upwards [hae_v, ae_restrict_mem measurableSet_Icc, ae_ne_right_Icc T] with
    t ⟨hdt, _⟩ htmem htT
  refine neg_deriv_mem_of_closure_thickening_slopes hH (fun ε hε t htmem htT hdt ↦ ?_)
    t htmem htT hdt
  obtain ⟨ρ, hρ, hsub_enl⟩ := hH.exists_enlargement_subset_thickening (γ_lim t) (half_pos hε)
  obtain ⟨h, hh_pos, hhT, hhρ, hh_slope⟩ := choose_right_increment_for_slope
    (htmem.2.lt_of_ne htT) (show 0 < (ρ / 4) / ((M : ℝ) + 1) by positivity) (half_pos hε) hdt
  have hth_mem : t + h ∈ Set.Icc 0 T := ⟨by linarith [htmem.1], by linarith⟩
  exact ⟨h, hh_pos, hth_mem, hh_slope,
    perturbed_slope_mem_closure_thickening hH hη_pos hη_div hη_le hε_lim hδ_lim
      hstep hpert hd_bdd hlim_lip hunif htmem hh_pos hth_mem hhρ hρ hsub_enl⟩

/-- **Perturbed discrete inclusion limit-curve theorem**: given perturbed discrete trajectories
`z n (k + 1) = z n k - η n k • d n k` staying in a compact set `K` with `d n k ∈ H_{δ n}(z n k)`,
step sizes bounded by `ε_step n → 0`, and `δ n → 0`, there is a subsequence whose piecewise-linear
interpolants converge uniformly on every `[0, T]` to a global differential inclusion solution
`γ_lim` in `K`. -/
theorem exists_subseq_tendstoUniformlyOn_isDiffInclusionSol_of_perturbed
    {H : E → Set E} (hH : IsMarchaudMap H) {K : Set E} (hK : IsCompact K)
    {z d : ℕ → ℕ → E} {η : ℕ → ℕ → ℝ} {ε_step δ : ℕ → ℝ}
    (hη_pos : ∀ n k, 0 < η n k) (hη_div : ∀ n, ¬ Summable (η n))
    (hη_le : ∀ n k, η n k ≤ ε_step n) (hε_lim : Tendsto ε_step atTop (𝓝 0))
    (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hstep : ∀ n k, z n (k + 1) = z n k - η n k • d n k) (hmem : ∀ n k, z n k ∈ K)
    (hpert : ∀ n k, d n k ∈ setValuedEnlargement H (δ n) (z n k)) :
    ∃ (φ : ℕ → ℕ) (γ_lim : ℝ → E), StrictMono φ ∧ IsDiffInclusionSol H γ_lim ∧
      (∀ t ≥ (0 : ℝ), γ_lim t ∈ K) ∧
      ∀ T ≥ (0 : ℝ),
        TendstoUniformlyOn (fun m ↦ interpolatedPath (η (φ m)) (z (φ m))) γ_lim
          atTop (Set.Icc 0 T) := by
  obtain ⟨ρ₀, hρ₀, M₀, hM₀, hM_nhds⟩ := hH.isLocallyBounded.exists_nhds_bound_on_isCompact hK
  let M : ℝ≥0 := ⟨M₀ + ρ₀, by positivity⟩
  have hMeps_lim : Tendsto (fun n ↦ (M : ℝ) * ε_step n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hε_lim.const_mul (M : ℝ)
  have hev : ∀ᶠ n in atTop, δ n ≤ ρ₀ ∧ (M : ℝ) * ε_step n ≤ 1 :=
    ((hδ_lim.eventually (Metric.ball_mem_nhds 0 hρ₀)).mono fun n hn ↦ by
      have hlt := Metric.mem_ball.mp hn; rw [Real.dist_eq, sub_zero] at hlt
      exact (le_abs_self _).trans hlt.le).and
      ((hMeps_lim.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let shift : ℕ → ℕ := fun n ↦ n + N₀
  have hd_bdd : ∀ n k, ‖d (shift n) k‖ ≤ M := fun n k ↦
    norm_le_of_mem_setValuedEnlargement hM_nhds (hmem (shift n) k)
      (hN₀ (shift n) (Nat.le_add_left N₀ n)).1 (hpert (shift n) k)
  have hlip : ∀ n, LipschitzOnWith M (interpolatedPath (η (shift n)) (z (shift n))) (Set.Ici 0) :=
    fun n ↦ lipschitzOnWith_interpolatedPath_Ici (hη_pos _) (hη_div _) (hstep _) (hd_bdd n)
  have hmem_K1 : ∀ n, ∀ t ≥ (0 : ℝ),
      interpolatedPath (η (shift n)) (z (shift n)) t ∈ Metric.cthickening 1 K := fun n t ht ↦ by
    set k := stepClockIndex (η (shift n)) t
    have hcell := mem_Icc_stepClock_stepClockIndex (hη_pos (shift n)) (hη_div (shift n)) ht
    have hdist : dist (interpolatedPath (η (shift n)) (z (shift n)) t) (z (shift n) k) ≤ 1 := by
      have h1 := dist_interpolatedPath_cell_le (hη_pos (shift n)) (hstep (shift n) k) hcell
      have h2 := mul_le_mul (hη_le (shift n) k) (hd_bdd n k) (norm_nonneg _)
        ((hη_pos (shift n) k).le.trans (hη_le (shift n) k))
      linarith [mul_comm (ε_step (shift n)) (M : ℝ), (hN₀ (shift n) (Nat.le_add_left N₀ n)).2]
    exact mem_cthickening_of_exists_dist_le (hmem (shift n) k) hdist
  obtain ⟨ψ, γ_lim, hψ_mono, _, hγ_lip, hγ_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith hK.cthickening hmem_K1 hlip
  let φ : ℕ → ℕ := shift ∘ ψ
  have hφ_mono : StrictMono φ := StrictMono.comp (fun _ _ h ↦ Nat.add_lt_add_right h N₀) hψ_mono
  have hsol_T : ∀ T > (0 : ℝ),
      IsDiffInclusionSolOn H T γ_lim ∧ ∀ t ∈ Set.Icc 0 T, γ_lim t ∈ K := fun T hT ↦
    isDiffInclusionSolOn_of_perturbed_tendstoUniformlyOn hH hK hT
      (fun m k ↦ hη_pos (φ m) k) (fun m ↦ hη_div (φ m))
      (fun m k ↦ hη_le (φ m) k) (hε_lim.comp hφ_mono.tendsto_atTop)
      (hδ_lim.comp hφ_mono.tendsto_atTop) (fun m k ↦ hstep (φ m) k)
      (fun m k _ ↦ hmem (φ m) k) (fun m k _ ↦ hpert (φ m) k) (hγ_unif T hT.le)
  exact ⟨φ, γ_lim, hφ_mono, ⟨hγ_lip.continuousOn, fun T hT ↦ (hsol_T T hT).1⟩,
    fun t ht ↦ (hsol_T (t + 1) (by linarith)).2 t ⟨ht, by linarith⟩, hγ_unif⟩

end LimitCurve

/-! ## Uniform Lyapunov Descent and Short-Horizon Approximation -/

section UniformApproximation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Uniform unit-time Lyapunov drop**: for a Marchaud map `H` and a Lyapunov function `Ψ` on `X`
relative to a closed nonempty set `A`, every solution on `[0, 1]` staying in a compact subset
`K ⊆ X` and starting at distance `≥ ε > 0` from `A` decreases `Ψ` by a uniform constant `σ > 0`. -/
theorem exists_pos_lyapunov_drop_on_compact {H : E → Set E} (hH : IsMarchaudMap H)
    {X A K : Set E} {Ψ : E → ℝ} (hK : IsCompact K) (hKX : K ⊆ X)
    (hΨ : IsDiffInclusionLyapunovOn H X A Ψ) (hAne : A.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ > (0 : ℝ), ∀ γ : ℝ → E, IsDiffInclusionSolOn H 1 γ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ K) → ε ≤ Metric.infDist (γ 0) A →
      Ψ (γ 1) ≤ Ψ (γ 0) - σ := by
  by_contra h; push Not at h
  choose γs hsol hmem hdist hdrop using fun n : ℕ ↦ h (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨M, hM0, hM⟩ := hH.isLocallyBounded.exists_bound_on_isCompact hK
  obtain ⟨φ, γ_lim, hφ_mono, _, _, hunif⟩ := exists_subseq_tendstoUniformlyOn_Icc_fixed zero_le_one
    hK hmem fun n ↦
      lipschitzOnWith_of_isDiffInclusionSolOn_compact (M := ⟨M, hM0⟩) hM (hsol n) (hmem n)
  obtain ⟨hlim_sol, hlim_mem⟩ := isDiffInclusionSolOn_of_tendstoUniformlyOn hH hK zero_lt_one
    (fun n ↦ hsol (φ n)) (fun n ↦ hmem (φ n)) hunif
  have h0_lim := hunif.tendsto_at ⟨le_rfl, zero_le_one⟩
  have h1_lim := hunif.tendsto_at ⟨zero_le_one, le_rfl⟩
  have hinf_ge : ε ≤ Metric.infDist (γ_lim 0) A :=
    ge_of_tendsto ((Metric.continuous_infDist_pt A).continuousAt.tendsto.comp h0_lim)
      (Eventually.of_forall fun n ↦ hdist (φ n))
  have hnotA : γ_lim 0 ∉ A := fun hmemA ↦ by
    have h0 := (hΨ.1.mem_iff_infDist_zero hAne).mp hmemA; linarith
  have hΨ_lim0 := continuousOn_tendsto_comp hΨ.2.1 (hKX (hlim_mem 0 ⟨le_rfl, zero_le_one⟩))
    (fun n ↦ hKX (hmem (φ n) 0 ⟨le_rfl, zero_le_one⟩)) h0_lim
  have hΨ_lim1 := continuousOn_tendsto_comp hΨ.2.1 (hKX (hlim_mem 1 ⟨zero_le_one, le_rfl⟩))
    (fun n ↦ hKX (hmem (φ n) 1 ⟨zero_le_one, le_rfl⟩)) h1_lim
  have hinv_lim : Tendsto (fun n : ℕ ↦ 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hle : Ψ (γ_lim 0) ≤ Ψ (γ_lim 1) := by
    have hsub := hΨ_lim0.sub hinv_lim; rw [sub_zero] at hsub
    exact le_of_tendsto_of_tendsto hsub hΨ_lim1 (Eventually.of_forall fun n ↦ (hdrop (φ n)).le)
  linarith [hΨ.2.2.1 1 zero_lt_one γ_lim hlim_sol (fun t ht ↦ hKX (hlim_mem t ht)) hnotA]

/-- **Uniform finite-horizon approximation**: for any Marchaud map `H`, compact `K`, horizon
`T > 0`, and tolerance `η > 0`, sufficiently small step sizes `ε_ub` and perturbations `δ`
guarantee that every perturbed discrete trajectory in `K` stays within `η` of some exact
differential inclusion solution in `K` on `[0, T]`. -/
theorem exists_stepsize_approx_diffInclusionSolOn {H : E → Set E} (hH : IsMarchaudMap H)
    {K : Set E} (hK : IsCompact K) {T η : ℝ} (hT : 0 < T) (hη : 0 < η) :
    ∃ ε_ub > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (z d : ℕ → E) (step : ℕ → ℝ),
      (∀ k, 0 < step k) → ¬ Summable step → (∀ k, step k ≤ ε_ub) →
      (∀ k, z (k + 1) = z k - step k • d k) → (∀ k, z k ∈ K) →
      (∀ k, d k ∈ setValuedEnlargement H δ (z k)) →
      ∃ γ : ℝ → E, IsDiffInclusionSolOn H T γ ∧ (∀ t ∈ Set.Icc 0 T, γ t ∈ K) ∧
        ∀ t ∈ Set.Icc 0 T, dist (interpolatedPath step z t) (γ t) < η := by
  by_contra h; push Not at h
  choose zs ds steps hpos hdiv hle hstep hmem hpert hbad using
    fun n : ℕ ↦ h (1 / ((n : ℝ) + 1)) (by positivity) (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨φ, γ_lim, _, hlim_sol, hlim_mem, hlim_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_isDiffInclusionSol_of_perturbed hH hK hpos hdiv hle
      tendsto_one_div_add_atTop_nhds_zero_nat tendsto_one_div_add_atTop_nhds_zero_nat
      hstep hmem hpert
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (hlim_unif T hT.le) η hη)
  obtain ⟨t, ht, hge⟩ := hbad (φ N) γ_lim (hlim_sol.2 T hT) (fun s hs ↦ hlim_mem s hs.1)
  have hlt := hN N le_rfl t ht; rw [dist_comm] at hlt
  linarith

end UniformApproximation

/-! ## Finite-Level Band Descent and Main Tracking Theorems -/

section Tracking

/-- Purely combinatorial finite-level band descent: if a real sequence `u` bounded below can only
increase by `2 * ρ` per step, drops by `σ_δ / 2` whenever `¬ P_good n`, drops by `σ / 2` whenever
`P_bad n`, and lies within `r / 4` of a finite level set `L` whenever `P_good n`, then `P_bad n`
occurs only finitely often. -/
private lemma eventually_not_of_finite_band_descent {L : Finset ℝ} {u : ℕ → ℝ}
    {P_bad P_good : ℕ → Prop} {c_min σ σ_δ r ρ : ℝ}
    (hbdd : ∀ n, c_min ≤ u n) (hσδ : 0 < σ_δ) (hr : 0 < r)
    (h8r : 8 * r ≤ σ) (hgap : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → 4 * r ≤ |a - b|)
    (h2ρ_r : 2 * ρ < r / 4) (hup : ∀ n, u (n + 1) ≤ u n + 2 * ρ)
    (hbad : ∀ n, P_bad n → u (n + 1) ≤ u n - σ / 2)
    (hnot_good : ∀ n, ¬ P_good n → u (n + 1) ≤ u n - σ_δ / 2)
    (hgood : ∀ n, P_good n → ∃ v ∈ L, |u n - v| < r / 4) :
    ∃ N : ℕ, ∀ n ≥ N, ¬ P_bad n := by
  classical
  have hinv_low : ∀ v ∈ L, ∀ n, u n ≤ v - 2 * r → u (n + 1) ≤ v - 2 * r := fun v hv n hun ↦ by
    by_cases hg : P_good n
    · obtain ⟨w, hwL, hwu⟩ := hgood n hg
      have hw_lt : w < v := by linarith [(abs_lt.mp hwu).1]
      have h4r := hgap v hv w hwL (ne_of_gt hw_lt)
      rw [abs_of_pos (sub_pos.mpr hw_lt)] at h4r
      linarith [(abs_lt.mp hwu).2, hup n]
    · linarith [hnot_good n hg]
  have hinv_high : ∀ v ∈ L, ∀ n, u n ≤ v + r → u (n + 1) ≤ v + r := fun v hv n hun ↦ by
    by_cases hg : P_good n
    · obtain ⟨w, hwL, hwu⟩ := hgood n hg
      have hw_le : w ≤ v := by
        by_contra hgt; push Not at hgt
        have h4r := hgap w hwL v hv (ne_of_gt hgt)
        rw [abs_of_pos (sub_pos.mpr hgt)] at h4r
        linarith [(abs_lt.mp hwu).1]
      linarith [(abs_lt.mp hwu).2, hup n]
    · linarith [hnot_good n hg]
  let S : ℕ → Finset ℝ := fun n ↦ L.filter (fun v ↦ v - 2 * r < u n)
  have hS_anti : ∀ n, S (n + 1) ⊆ S n := fun n v hv ↦ by
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨hv.1, not_le.mp fun hle ↦ not_lt_of_ge (hinv_low v hv.1 n hle) hv.2⟩
  obtain ⟨_, hN₀⟩ := WellFounded.has_min wellFounded_lt (Set.range fun n ↦ (S n).card)
    ⟨(S 0).card, 0, rfl⟩
  obtain ⟨N₀, hN₀_eq⟩ := hN₀.1
  have hN₀_stab : ∀ n ≥ N₀, S n = S N₀ := fun n hn ↦ by
    have hsub : S n ⊆ S N₀ := by
      induction n, hn using Nat.le_induction with
      | base => exact Finset.Subset.rfl
      | succ k _ ih => exact (hS_anti k).trans ih
    exact Finset.eq_of_subset_of_card_le hsub (not_lt.mp fun hlt ↦
      hN₀.2 (S n).card ⟨n, rfl⟩ (hN₀_eq ▸ hlt)).ge
  have hdrop_contrad : (∀ k : ℕ, ¬ P_good (N₀ + k)) → False := fun hng_all ↦ by
    have hdrop_all : ∀ k : ℕ, u (N₀ + k) ≤ u N₀ - (k : ℝ) * (σ_δ / 2) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have := hnot_good (N₀ + k) (hng_all k)
        rw [show N₀ + (k + 1) = (N₀ + k) + 1 by omega, Nat.cast_add, Nat.cast_one]; linarith
    obtain ⟨k, hk⟩ := exists_nat_gt ((u N₀ - c_min) / (σ_δ / 2))
    have hmul := (div_lt_iff₀ (half_pos hσδ)).mp hk
    linarith [hdrop_all k, hbdd (N₀ + k)]
  by_cases hS0 : (S N₀).Nonempty
  · set vstar := (S N₀).max' hS0
    have hvstar_S0 : vstar ∈ S N₀ := Finset.max'_mem (S N₀) hS0
    have hvstar_L : vstar ∈ L := (Finset.mem_filter.mp hvstar_S0).1
    have hreach : ∃ N₁ ≥ N₀, u N₁ ≤ vstar + r := by
      by_contra hno; push Not at hno
      refine hdrop_contrad fun k hg ↦ ?_
      obtain ⟨w, hwL, hwu⟩ := hgood (N₀ + k) hg
      have hw_gt : vstar < w := by
        linarith [(abs_lt.mp hwu).2, hno (N₀ + k) (Nat.le_add_right N₀ k)]
      have hw_notS : w ∉ S (N₀ + k) := fun hm ↦
        not_le_of_gt hw_gt (Finset.le_max' (S N₀) w (hN₀_stab _ (Nat.le_add_right N₀ k) ▸ hm))
      have hw_le : u (N₀ + k) ≤ w - 2 * r :=
        not_lt.mp fun hlt ↦ hw_notS (Finset.mem_filter.mpr ⟨hwL, hlt⟩)
      linarith [(abs_lt.mp hwu).1]
    obtain ⟨N₁, hN₁_ge, hN₁_le⟩ := hreach
    have hstay : ∀ n ≥ N₁, u n ≤ vstar + r := fun n hn ↦ by
      induction n, hn using Nat.le_induction with
      | base => exact hN₁_le
      | succ k _ ih => exact hinv_high vstar hvstar_L k ih
    refine ⟨N₁, fun n hn hbn ↦ ?_⟩
    have hun1 : u (n + 1) ≤ vstar - 2 * r := by linarith [hstay n hn, hbad n hbn]
    have hmem1 : vstar ∈ S (n + 1) :=
      (hN₀_stab (n + 1) (hN₁_ge.trans (hn.trans (Nat.le_succ n)))).symm ▸ hvstar_S0
    exact not_lt_of_ge hun1 (Finset.mem_filter.mp hmem1).2
  · rw [Finset.not_nonempty_iff_eq_empty] at hS0
    exact False.elim <| hdrop_contrad fun k hg ↦ by
      obtain ⟨w, hwL, hwu⟩ := hgood (N₀ + k) hg
      have hw_notS : w ∉ S (N₀ + k) := by
        rw [hN₀_stab (N₀ + k) (Nat.le_add_right N₀ k), hS0]; simp
      have hw_le : u (N₀ + k) ≤ w - 2 * r :=
        not_lt.mp fun hlt ↦ hw_notS (Finset.mem_filter.mpr ⟨hwL, hlt⟩)
      linarith [(abs_lt.mp hwu).1]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Small-stepsize eventual $\varepsilon$-neighborhood tracking on compact sets**
(Benaïm–Hofbauer–Sorin / Xiao et al. Theorem 3.5): given a Marchaud map `H`, a Lyapunov function
`Ψ` on `X` relative to a closed nonempty set `A`, a compact set `K ⊆ X` such that `Ψ '' (A ∩ K)`
is finite, and any `ε > 0`, there exist `ε_ub > 0` and `δ > 0` such that every perturbed discrete
trajectory eventually lying in `K` with `0 < η k`, `¬ Summable η`, eventually `η k ≤ ε_ub`, and
eventually `d k ∈ setValuedEnlargement H δ (z k)` eventually satisfies
`Metric.infDist (z k) A ≤ ε`. -/
theorem exists_stepsize_bound_eventually_infDist_le_of_compact
    {H : E → Set E} (hH : IsMarchaudMap H) {X A K : Set E} {Ψ : E → ℝ}
    (hK : IsCompact K) (hKX : K ⊆ X) (hΨ : IsDiffInclusionLyapunovOn H X A Ψ)
    (hAne : A.Nonempty) (hfin : (Ψ '' (A ∩ K)).Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε_ub > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (z d : ℕ → E) (η : ℕ → ℝ),
      (∀ k, 0 < η k) → ¬ Summable η → (∀ᶠ k in atTop, η k ≤ ε_ub) →
      (∀ k, z (k + 1) = z k - η k • d k) → (∀ᶠ k in atTop, z k ∈ K) →
      (∀ᶠ k in atTop, d k ∈ setValuedEnlargement H δ (z k)) →
      ∀ᶠ k in atTop, Metric.infDist (z k) A ≤ ε := by
  classical
  obtain ⟨σ, hσ, hdrop_eps⟩ :=
    exists_pos_lyapunov_drop_on_compact hH hK hKX hΨ hAne (half_pos hε)
  let L : Finset ℝ := hfin.toFinset
  have hmem_L : ∀ v, v ∈ L ↔ v ∈ Ψ '' (A ∩ K) := fun _ ↦ hfin.mem_toFinset
  let gaps : Finset ℝ := ((L ×ˢ L).filter (fun p ↦ p.1 ≠ p.2)).image (fun p ↦ |p.1 - p.2|)
  let gap : ℝ := if hg : gaps.Nonempty then gaps.min' hg else 1
  have hgap_pos : 0 < gap := by
    dsimp only [gap]; split_ifs with hg
    · rw [Finset.lt_min'_iff]; intro d hd
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
    · exact zero_lt_one
  have hgap_le : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → gap ≤ |a - b| := fun a ha b hb hab ↦ by
    have hmem : |a - b| ∈ gaps := Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
    simpa only [gap, dite_eq_left (show gaps.Nonempty from ⟨|a - b|, hmem⟩)] using
      Finset.min'_le gaps _ hmem
  let r : ℝ := min (σ / 8) (gap / 4)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have h8r : 8 * r ≤ σ := by linarith [min_le_left (σ / 8) (gap / 4)]
  have h4r_gap : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → 4 * r ≤ |a - b| := fun a ha b hb hab ↦ by
    linarith [min_le_right (σ / 8) (gap / 4), hgap_le a ha b hb hab]
  have hΨ_unif : UniformContinuousOn Ψ K :=
    hK.uniformContinuousOn_of_continuous (hΨ.2.1.mono hKX)
  have hδA_ex : ∃ δ_A > (0 : ℝ), δ_A ≤ ε / 2 ∧
      ∀ x ∈ K, Metric.infDist x A < δ_A → ∃ v ∈ L, |Ψ x - v| < r / 4 := by
    by_contra hno; push Not at hno
    choose xs hxs_K hxs_dist hxs_far using fun n : ℕ ↦
      hno (min (ε / 2) (1 / ((n : ℝ) + 1))) (lt_min (half_pos hε) (by positivity))
        (min_le_left _ _)
    obtain ⟨x, hxK, φ, hφ_mono, hx_lim⟩ := hK.tendsto_subseq hxs_K
    have hinf_zero : Metric.infDist x A = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto
        ((Metric.continuous_infDist_pt A).continuousAt.tendsto.comp hx_lim)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
        (Eventually.of_forall fun n ↦ (hxs_dist (φ n)).le.trans (min_le_right _ _)))
        Metric.infDist_nonneg
    have hΨx_L : Ψ x ∈ L :=
      (hmem_L _).mpr ⟨x, ⟨(hΨ.1.mem_iff_infDist_zero hAne).mpr hinf_zero, hxK⟩, rfl⟩
    have hΨ_lim := continuousOn_tendsto_comp hΨ.2.1 (hKX hxK) (fun n ↦ hKX (hxs_K (φ n))) hx_lim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hΨ_lim (r / 4) (by positivity)
    have hlt := hN N le_rfl; rw [Real.dist_eq] at hlt
    linarith [hxs_far (φ N) (Ψ x) hΨx_L]
  obtain ⟨δ_A, hδA_pos, _, hδA_val⟩ := hδA_ex
  obtain ⟨σ_δ, hσδ, hdrop_delta⟩ :=
    exists_pos_lyapunov_drop_on_compact hH hK hKX hΨ hAne (half_pos hδA_pos)
  let ρ : ℝ := min (r / 16) (min (σ / 8) (σ_δ / 8))
  have hρ_pos : 0 < ρ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have h2ρ_r : 2 * ρ < r / 4 := by linarith [min_le_left (r / 16) (min (σ / 8) (σ_δ / 8))]
  have h2ρ_σ : 2 * ρ ≤ σ / 4 := by
    linarith [(min_le_right (r / 16) _).trans (min_le_left (σ / 8) (σ_δ / 8))]
  have h2ρ_σδ : 2 * ρ ≤ σ_δ / 4 := by
    linarith [(min_le_right (r / 16) _).trans (min_le_right (σ / 8) (σ_δ / 8))]
  obtain ⟨η_Ψ, hηΨ_pos, hηΨ⟩ := Metric.uniformContinuousOn_iff.mp hΨ_unif ρ hρ_pos
  obtain ⟨ρ₀, hρ₀, M₀, hM₀, hM_nhds⟩ := hH.isLocallyBounded.exists_nhds_bound_on_isCompact hK
  let M : ℝ := M₀ + ρ₀ + 1
  have hM_pos : 0 < M := by positivity
  let η_track : ℝ := min (η_Ψ / 2) (min (ε / 4) (δ_A / 4))
  have hη_track : 0 < η_track := lt_min (half_pos hηΨ_pos) (lt_min (by positivity) (by positivity))
  obtain ⟨ε₁, hε₁, δ₁, hδ₁, happrox⟩ :=
    exists_stepsize_approx_diffInclusionSolOn hH hK (T := 3) (by norm_num) (half_pos hη_track)
  let ε_ub : ℝ := min ε₁ (min (1 / 2) (η_track / (4 * M)))
  let δ : ℝ := min δ₁ ρ₀
  have hε_ub : 0 < ε_ub := lt_min hε₁ (lt_min (by norm_num) (by positivity))
  have hδ : 0 < δ := lt_min hδ₁ hρ₀
  refine ⟨ε_ub, hε_ub, δ, hδ, fun z d η hη_pos hη_div hη_ev hstep hz_ev hd_ev ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hη_ev.and (hz_ev.and hd_ev))
  let z' : ℕ → E := fun k ↦ z (N₀ + k)
  let d' : ℕ → E := fun k ↦ d (N₀ + k)
  let η' : ℕ → ℝ := fun k ↦ η (N₀ + k)
  have hη'_pos : ∀ k, 0 < η' k := fun k ↦ hη_pos (N₀ + k)
  have hη'_div : ¬ Summable η' := not_summable_shift hη_div N₀
  have hη'_le : ∀ k, η' k ≤ ε_ub := fun k ↦ (hN₀ (N₀ + k) (Nat.le_add_right N₀ k)).1
  have hz'_K : ∀ k, z' k ∈ K := fun k ↦ (hN₀ (N₀ + k) (Nat.le_add_right N₀ k)).2.1
  have hd'_pert : ∀ k, d' k ∈ setValuedEnlargement H δ (z' k) := fun k ↦
    (hN₀ (N₀ + k) (Nat.le_add_right N₀ k)).2.2
  have hstep' : ∀ k, z' (k + 1) = z' k - η' k • d' k := fun k ↦ by
    dsimp only [z', d', η']; rw [show N₀ + (k + 1) = (N₀ + k) + 1 by omega]; exact hstep _
  have hd'_norm : ∀ k, ‖d' k‖ ≤ M := fun k ↦ by
    have := norm_le_of_mem_setValuedEnlargement hM_nhds (hz'_K k) (min_le_right _ _) (hd'_pert k)
    dsimp only [M]; linarith
  have hnode_close : ∀ t ≥ (0 : ℝ),
      dist (interpolatedPath η' z' t) (z' (stepClockIndex η' t)) < η_track / 2 := fun t ht ↦ by
    set k := stepClockIndex η' t
    have hcell := mem_Icc_stepClock_stepClockIndex hη'_pos hη'_div ht
    have h1 := dist_interpolatedPath_cell_le hη'_pos (hstep' k) hcell
    have h2 : η' k * ‖d' k‖ ≤ (η_track / (4 * M)) * M :=
      mul_le_mul ((hη'_le k).trans ((min_le_right _ _).trans (min_le_right _ _)))
        (hd'_norm k) (norm_nonneg _) (by positivity)
    rw [show (η_track / (4 * M)) * M = η_track / 4 by field_simp [hM_pos.ne']] at h2; linarith
  have hc_min_ex : ∃ c_min : ℝ, ∀ x ∈ K, c_min ≤ Ψ x := by
    by_cases hKne : K.Nonempty
    · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMinOn hKne (hΨ.2.1.mono hKX)
      exact ⟨Ψ x₀, fun x hx ↦ hx₀ hx⟩
    · exact ⟨0, fun x hx ↦ False.elim (hKne ⟨x, hx⟩)⟩
  obtain ⟨c_min, hc_min⟩ := hc_min_ex
  let idx : ℝ → ℕ := stepClockIndex η'
  have hwindow : ∀ t ≥ (0 : ℝ),
      (Ψ (z' (idx (t + 2))) ≤ Ψ (z' (idx t)) + 2 * ρ) ∧
      ((∃ s ∈ Set.Icc t (t + 1), ε < Metric.infDist (z' (idx s)) A) →
        Ψ (z' (idx (t + 2))) ≤ Ψ (z' (idx t)) - σ / 2) ∧
      (¬ Metric.infDist (z' (idx t)) A < δ_A →
        Ψ (z' (idx (t + 2))) ≤ Ψ (z' (idx t)) - σ_δ / 2) := fun t ht ↦ by
    set k₀ := idx t
    set τ := t - stepClock η' k₀
    have hcell_t := mem_Icc_stepClock_stepClockIndex hη'_pos hη'_div ht
    have hτ_nn : 0 ≤ τ := sub_nonneg.mpr hcell_t.1
    have hτ_le : τ ≤ 1 / 2 := by
      have h1 : t - stepClock η' k₀ ≤ η' k₀ := by
        have := hcell_t.2; rw [stepClock_succ] at this; linarith
      exact h1.trans ((hη'_le k₀).trans ((min_le_right _ _).trans (min_le_left _ _)))
    obtain ⟨γ, hγ_sol, hγ_K, hγ_close⟩ := happrox (fun j ↦ z' (k₀ + j)) (fun j ↦ d' (k₀ + j))
      (fun j ↦ η' (k₀ + j)) (fun j ↦ hη'_pos (k₀ + j))
      (not_summable_shift hη'_div k₀) (fun j ↦ (hη'_le (k₀ + j)).trans (min_le_left _ _))
      (fun j ↦ by rw [show k₀ + (j + 1) = (k₀ + j) + 1 by omega]; exact hstep' (k₀ + j))
      (fun j ↦ hz'_K (k₀ + j))
      (fun j ↦ setValuedEnlargement_mono (min_le_left _ _) _ (hd'_pert (k₀ + j)))
    have hclose_u : ∀ u ∈ Set.Icc (0 : ℝ) 2,
        dist (z' (idx (t + u))) (γ (τ + u)) < η_track := fun u hu ↦ by
      have hτu : τ + u ∈ Set.Icc (0 : ℝ) 3 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hshift_eq : interpolatedPath (fun j ↦ η' (k₀ + j)) (fun j ↦ z' (k₀ + j)) (τ + u) =
          interpolatedPath η' z' (t + u) := by
        rw [interpolatedPath_shift_index hη'_pos hη'_div z' k₀ hτu.1]; congr 1; dsimp only [τ]; ring
      have h1 := hγ_close (τ + u) hτu; rw [hshift_eq] at h1
      have h2 := hnode_close (t + u) (by linarith [hu.1]); rw [dist_comm] at h2
      linarith [dist_triangle (z' (idx (t + u))) (interpolatedPath η' z' (t + u)) (γ (τ + u))]
    have hΨ_close : ∀ u ∈ Set.Icc (0 : ℝ) 2,
        |Ψ (z' (idx (t + u))) - Ψ (γ (τ + u))| < ρ := fun u hu ↦ by
      have hlt : dist (z' (idx (t + u))) (γ (τ + u)) < η_Ψ :=
        (hclose_u u hu).trans_le ((min_le_left _ _).trans (half_lt_self hηΨ_pos).le)
      have hτu : τ + u ∈ Set.Icc (0 : ℝ) 3 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      simpa only [Real.dist_eq] using hηΨ _ (hz'_K _) _ (hγ_K _ hτu) hlt
    have hΨ_0 := hΨ_close 0 ⟨le_rfl, by norm_num⟩
    have hΨ_2 := hΨ_close 2 ⟨by norm_num, le_rfl⟩
    rw [add_zero, add_zero] at hΨ_0
    have hanti : ∀ (s₁ s₂ : ℝ), 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 3 → Ψ (γ s₂) ≤ Ψ (γ s₁) :=
      fun s₁ s₂ hs₁ h12 hs₂ ↦ hΨ.antitone hγ_sol (fun u hu ↦ hKX (hγ_K u hu)) hs₁ h12 hs₂
    refine ⟨?_, ?_, ?_⟩
    · have hγ_dec := hanti τ (τ + 2) hτ_nn (by linarith) (by linarith)
      linarith [(abs_lt.mp hΨ_0).1, (abs_lt.mp hΨ_2).2]
    · rintro ⟨s, hs, hinf_s⟩
      let u := s - t
      have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
      have hinf_γ : ε / 2 ≤ Metric.infDist (γ (τ + u)) A := by
        have htri := Metric.infDist_le_infDist_add_dist (x := z' (idx s)) (y := γ (τ + u)) (s := A)
        have hcl := hclose_u u ⟨hu.1, hu.2.trans (by norm_num)⟩; rw [add_sub_cancel] at hcl
        have hηε : η_track ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      have hshift_sol : IsDiffInclusionSolOn H 1 (fun w ↦ γ (w + (τ + u))) :=
        (hγ_sol.mono (by linarith [hu.1]) (by linarith [hu.2])).shift
          (by linarith [hu.1]) zero_le_one
      have hdrop := hdrop_eps (fun w ↦ γ (w + (τ + u))) hshift_sol
        (fun w hw ↦ hγ_K _ ⟨by linarith [hw.1, hu.1], by linarith [hw.2, hu.2]⟩)
        (by simpa using hinf_γ)
      simp only [zero_add] at hdrop
      have hdec1 := hanti τ (τ + u) hτ_nn (by linarith [hu.1]) (by linarith [hu.2])
      have hdec2 :=
        hanti (1 + (τ + u)) (τ + 2) (by linarith [hu.1]) (by linarith [hu.2]) (by linarith)
      linarith [(abs_lt.mp hΨ_0).1, (abs_lt.mp hΨ_2).2, h2ρ_σ]
    · intro hnotδ; push Not at hnotδ
      have hinf_γ : δ_A / 2 ≤ Metric.infDist (γ τ) A := by
        have htri := Metric.infDist_le_infDist_add_dist (x := z' (idx t)) (y := γ τ) (s := A)
        have hcl := hclose_u 0 ⟨le_rfl, by norm_num⟩; rw [add_zero, add_zero] at hcl
        have hηδ : η_track ≤ δ_A / 4 := (min_le_right _ _).trans (min_le_right _ _)
        linarith
      have hshift_sol : IsDiffInclusionSolOn H 1 (fun w ↦ γ (w + τ)) :=
        (hγ_sol.mono (by linarith) (by linarith)).shift hτ_nn zero_le_one
      have hdrop := hdrop_delta (fun w ↦ γ (w + τ)) hshift_sol
        (fun w hw ↦ hγ_K _ ⟨by linarith [hw.1], by linarith [hw.2]⟩) (by simpa using hinf_γ)
      simp only [zero_add] at hdrop
      have hdec2 := hanti (1 + τ) (τ + 2) (by linarith) (by linarith) (by linarith)
      linarith [(abs_lt.mp hΨ_0).1, (abs_lt.mp hΨ_2).2, h2ρ_σδ]
  have hparity : ∀ (off : ℝ), 0 ≤ off →
      ∃ N : ℕ, ∀ n ≥ N, ∀ s ∈ Set.Icc (2 * (n : ℝ) + off) (2 * (n : ℝ) + off + 1),
        Metric.infDist (z' (idx s)) A ≤ ε := fun off hoff ↦ by
    have hstep_eq : ∀ n : ℕ, 2 * ((n + 1 : ℕ) : ℝ) + off = (2 * (n : ℝ) + off) + 2 := fun n ↦ by
      push_cast; ring
    obtain ⟨N, hN⟩ := eventually_not_of_finite_band_descent (L := L)
      (u := fun n ↦ Ψ (z' (idx (2 * (n : ℝ) + off))))
      (P_bad := fun n ↦ ∃ s ∈ Set.Icc (2 * (n : ℝ) + off) (2 * (n : ℝ) + off + 1),
        ε < Metric.infDist (z' (idx s)) A)
      (P_good := fun n ↦ Metric.infDist (z' (idx (2 * (n : ℝ) + off))) A < δ_A)
      (c_min := c_min) (σ := σ) (σ_δ := σ_δ) (r := r) (ρ := ρ)
      (fun n ↦ hc_min _ (hz'_K _)) hσδ hr h8r h4r_gap h2ρ_r
      (fun n ↦ by rw [hstep_eq n]; exact (hwindow _ (by positivity)).1)
      (fun n hbn ↦ by rw [hstep_eq n]; exact (hwindow _ (by positivity)).2.1 hbn)
      (fun n hng ↦ by rw [hstep_eq n]; exact (hwindow _ (by positivity)).2.2 hng)
      (fun n hg ↦ hδA_val _ (hz'_K _) hg)
    exact ⟨N, fun n hn s hs ↦ not_lt.mp fun hgt ↦ hN n hn ⟨s, hs, hgt⟩⟩
  obtain ⟨N_even, hN_even⟩ := hparity 0 le_rfl
  obtain ⟨N_odd, hN_odd⟩ := hparity 1 zero_le_one
  let T_cut : ℝ := 2 * (max N_even N_odd : ℝ) + 1
  have hT_cut_nn : 0 ≤ T_cut := by positivity
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (((tendsto_stepClock_atTop_iff_not_summable fun k ↦ (hη'_pos k).le).mpr
      hη'_div).eventually_ge_atTop T_cut)
  refine eventually_atTop.mpr ⟨N₀ + K₀, fun k hk ↦ ?_⟩
  let j := k - N₀
  have hkj : N₀ + j = k := Nat.add_sub_of_le ((Nat.le_add_right N₀ K₀).trans hk)
  have ht_ge : T_cut ≤ stepClock η' j := hK₀ j (by omega)
  have hidx_eq : idx (stepClock η' j) = j :=
    stepClockIndex_eq_of_mem_Ico hη'_pos ⟨le_rfl, stepClock_strictMono hη'_pos (Nat.lt_succ_self j)⟩
  have hzj : z' (idx (stepClock η' j)) = z k := by rw [hidx_eq]; dsimp only [z']; rw [hkj]
  rw [← hzj]
  let m : ℕ := Nat.floor (stepClock η' j)
  have hm_le : (m : ℝ) ≤ stepClock η' j := Nat.floor_le (hT_cut_nn.trans ht_ge)
  have hm_lt : stepClock η' j < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_ge : 2 * max N_even N_odd + 1 ≤ m := Nat.le_floor (by push_cast; exact ht_ge)
  rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq_ge : N_even ≤ q := by omega
    have hm_eq : (m : ℝ) = 2 * (q : ℝ) + 0 := by rw [hq]; push_cast; ring
    exact hN_even q hq_ge (stepClock η' j) ⟨by linarith, by linarith⟩
  · have hq_ge : N_odd ≤ q := by omega
    have hm_eq : (m : ℝ) = 2 * (q : ℝ) + 1 := by rw [hq]; push_cast; ring
    exact hN_odd q hq_ge (stepClock η' j) ⟨by linarith, by linarith⟩

/-- **Diminishing-stepsize perturbed inclusion convergence**: if `z (k + 1) = z k - η k • d k`
eventually lies in a compact set `K ⊆ X` with `0 < η k`, `η k → 0`, `¬ Summable η`, and vanishing
graphical perturbations `∀ δ > 0, ∀ᶠ k, d k ∈ H_δ(z k)` for a Marchaud map `H` admitting a Lyapunov
function `Ψ` on `X` relative to closed nonempty `A` with `(Ψ '' (A ∩ K)).Finite`, then
`Metric.infDist (z k) A → 0`. -/
theorem tendsto_infDist_zero_of_perturbed_inclusion
    {H : E → Set E} (hH : IsMarchaudMap H) {X A K : Set E} {Ψ : E → ℝ}
    (hK : IsCompact K) (hKX : K ⊆ X) (hΨ : IsDiffInclusionLyapunovOn H X A Ψ)
    (hAne : A.Nonempty) (hfin : (Ψ '' (A ∩ K)).Finite)
    {z d : ℕ → E} {η : ℕ → ℝ} (hη_pos : ∀ k, 0 < η k) (hη_div : ¬ Summable η)
    (hη_zero : Tendsto η atTop (𝓝 0)) (hstep : ∀ k, z (k + 1) = z k - η k • d k)
    (hz_ev : ∀ᶠ k in atTop, z k ∈ K)
    (hd_vanish : ∀ δ > (0 : ℝ), ∀ᶠ k in atTop, d k ∈ setValuedEnlargement H δ (z k)) :
    Tendsto (fun k ↦ Metric.infDist (z k) A) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨ε_ub, hε_ub, δ, hδ, htrack⟩ :=
    exists_stepsize_bound_eventually_infDist_le_of_compact hH hK hKX hΨ hAne hfin (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htrack z d η hη_pos hη_div
    ((hη_zero.eventually (gt_mem_nhds hε_ub)).mono fun _ h ↦ h.le) hstep hz_ev (hd_vanish δ hδ))
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact (hN k hk).trans_lt (half_lt_self hε)

private lemma exists_stepsize_bound_sublevel_trapping_of_coercive
    {H : E → Set E} (hH : IsMarchaudMap H) {X A K₀ : Set E} {Ψ : E → ℝ}
    (hX : IsClosed X) (hΨ : IsDiffInclusionLyapunovOn H X A Ψ)
    (hsub : ∀ c : ℝ, IsCompact {x ∈ X | Ψ x ≤ c})
    (hfin : ∀ c : ℝ, (Ψ '' (A ∩ {x ∈ X | Ψ x ≤ c})).Finite)
    (hK₀ : IsCompact K₀) (hK₀X : K₀ ⊆ X) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ X ∧
      (Ψ '' (A ∩ K)).Finite ∧ ∃ ε_trap > (0 : ℝ), ∃ δ_trap > (0 : ℝ),
      ∀ (z d : ℕ → E) (η : ℕ → ℝ),
        z 0 ∈ K₀ → (∀ k, z k ∈ X) → (∀ k, 0 < η k) → ¬ Summable η →
        (∀ k, η k ≤ ε_trap) → (∀ k, z (k + 1) = z k - η k • d k) →
        (∀ k, d k ∈ setValuedEnlargement H δ_trap (z k)) → ∀ k, z k ∈ K := by
  classical
  have hc₀_ex : ∃ c₀ : ℝ, ∀ x ∈ K₀, Ψ x ≤ c₀ := by
    by_cases hne : K₀.Nonempty
    · obtain ⟨x₀, _, hx₀⟩ := hK₀.exists_isMaxOn hne (hΨ.2.1.mono hK₀X)
      exact ⟨Ψ x₀, fun x hx ↦ hx₀ hx⟩
    · exact ⟨0, fun x hx ↦ False.elim (hne ⟨x, hx⟩)⟩
  obtain ⟨c₀, hc₀⟩ := hc₀_ex
  let S_crit : Finset ℝ := (hfin (c₀ + 2)).toFinset.filter (fun v ↦ v ∈ Set.Ioo c₀ (c₀ + 1))
  let a_low : ℝ := if hs : S_crit.Nonempty then S_crit.max' hs else c₀
  have ha_ge : c₀ ≤ a_low := by
    dsimp only [a_low]; split_ifs with hs
    · exact (Set.mem_Ioo.mp (Finset.mem_filter.mp (Finset.max'_mem S_crit hs)).2).1.le
    · exact le_rfl
  have ha_lt : a_low < c₀ + 1 := by
    dsimp only [a_low]; split_ifs with hs
    · exact (Set.mem_Ioo.mp (Finset.mem_filter.mp (Finset.max'_mem S_crit hs)).2).2
    · linarith
  let c₁ : ℝ := a_low + (c₀ + 1 - a_low) / 3
  let c₂ : ℝ := a_low + 2 * (c₀ + 1 - a_low) / 3
  have hc01 : c₀ < c₁ := by dsimp only [c₁]; linarith
  have hc12 : c₁ < c₂ := by dsimp only [c₁, c₂]; linarith
  have hc2_lt : c₂ < c₀ + 1 := by dsimp only [c₂]; linarith
  have hdisj : ∀ x ∈ A, x ∈ X → Ψ x ∉ Set.Icc c₁ c₂ := fun x hxA hxX hmem ↦ by
    have hmem_S : Ψ x ∈ S_crit := Finset.mem_filter.mpr
      ⟨(hfin (c₀ + 2)).mem_toFinset.mpr ⟨x, ⟨hxA, hxX, by linarith [hmem.2]⟩, rfl⟩,
        ⟨by linarith [hmem.1], by linarith [hmem.2]⟩⟩
    have hle : Ψ x ≤ a_low := by
      simpa only [a_low, dite_eq_left (show S_crit.Nonempty from ⟨Ψ x, hmem_S⟩)] using
        Finset.le_max' S_crit (Ψ x) hmem_S
    dsimp only [c₁] at hmem; linarith [hmem.1]
  let K : Set E := {x ∈ X | Ψ x ≤ c₂}
  let K_big : Set E := {x ∈ X | Ψ x ≤ c₀ + 2}
  have hK : IsCompact K := hsub c₂
  have hK_big : IsCompact K_big := hsub (c₀ + 2)
  have hKX : K ⊆ X := fun _ h ↦ h.1
  have hK_sub_big : K ⊆ K_big := fun _ h ↦ ⟨h.1, by linarith [h.2]⟩
  refine ⟨K, hK, hKX, hfin c₂, ?_⟩
  have hr_step_ex : ∃ r_step > (0 : ℝ), ∀ x ∈ K, ∀ y ∈ X, dist y x ≤ r_step → y ∈ K_big := by
    have hK_nbd : IsCompact (Metric.cthickening 1 K ∩ X) := hK.cthickening.inter_right hX
    obtain ⟨r₁, hr₁, hr_bound⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_nbd.uniformContinuousOn_of_continuous (hΨ.2.1.mono fun _ h ↦ h.2)) 1 zero_lt_one
    refine ⟨min (1 / 2) (r₁ / 2), lt_min (by norm_num) (half_pos hr₁), fun x hxK y hyX hyx ↦ ?_⟩
    have hlt := hr_bound y ⟨mem_cthickening_of_exists_dist_le hxK
        (hyx.trans ((min_le_left _ _).trans (by norm_num))), hyX⟩
      x ⟨mem_cthickening_of_exists_dist_le hxK (by simp), hxK.1⟩
      (hyx.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₁)))
    rw [Real.dist_eq] at hlt; exact ⟨hyX, by linarith [(abs_lt.mp hlt).2, hxK.2]⟩
  obtain ⟨r_step, hr_step, hsafe_step⟩ := hr_step_ex
  obtain ⟨ρ₀, hρ₀, M₀, hM₀, hM_nhds⟩ := hH.isLocallyBounded.exists_nhds_bound_on_isCompact hK_big
  let M : ℝ≥0 := ⟨M₀ + ρ₀ + 1, by positivity⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by change 0 < M₀ + ρ₀ + 1; positivity
  obtain ⟨d_gap, hd_gap, hd_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_big.uniformContinuousOn_of_continuous (hΨ.2.1.mono fun _ h ↦ h.1))
    ((c₂ - c₁) / 2) (half_pos (sub_pos.mpr hc12))
  let T₀ : ℝ := min 1 (d_gap / (2 * (M : ℝ)))
  have hT₀ : 0 < T₀ := lt_min zero_lt_one (by positivity)
  by_contra hno; push Not at hno
  let r_n : ℕ → ℝ := fun n ↦ min (min ρ₀ (r_step / (2 * (M : ℝ)))) (1 / ((n : ℝ) + 1))
  have hr_n_pos : ∀ n, 0 < r_n n := fun n ↦ lt_min (lt_min hρ₀ (by positivity)) (by positivity)
  have hr_n_zero : Tendsto r_n atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hr_n_pos n).le) (fun n ↦ min_le_right _ _)
      tendsto_one_div_add_atTop_nhds_zero_nat
  choose zs ds ηs hz0 hzX hηp hηd hηle hst hpt hesc using
    fun n : ℕ ↦ hno (r_n n) (hr_n_pos n) (r_n n) (hr_n_pos n)
  have hd_norm_big : ∀ n j, zs n j ∈ K_big → ‖ds n j‖ ≤ M := fun n j hj ↦ by
    have := norm_le_of_mem_setValuedEnlargement hM_nhds hj
      ((min_le_left _ _).trans (min_le_left _ _)) (hpt n j)
    change ‖ds n j‖ ≤ M₀ + ρ₀ + 1; linarith
  have hrn_M_le : ∀ n, r_n n * (M : ℝ) ≤ r_step / 2 := fun n ↦ by
    have h1 : r_n n ≤ r_step / (2 * (M : ℝ)) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : r_n n * (M : ℝ) ≤ (r_step / (2 * (M : ℝ))) * (M : ℝ) :=
      mul_le_mul_of_nonneg_right h1 M.coe_nonneg
    rwa [show (r_step / (2 * (M : ℝ))) * (M : ℝ) = r_step / 2 by field_simp [hM_pos.ne']] at h2
  have hwin : ∀ n : ℕ, ∃ k_win k_end : ℕ, k_win < k_end ∧
      (∀ j ≤ k_end, zs n j ∈ K_big) ∧ (∀ j, k_win ≤ j → j < k_end → zs n j ∈ K) ∧
      (∀ j, k_win < j → j ≤ k_end → c₁ < Ψ (zs n j)) ∧ c₂ < Ψ (zs n k_end) ∧
      T₀ ≤ stepClock (ηs n) k_end - stepClock (ηs n) k_win ∧
      stepClock (ηs n) k_end - stepClock (ηs n) k_win ≤ T₀ + r_n n := fun n ↦ by
    set k_end := Nat.find (hesc n)
    have hke_notK : zs n k_end ∉ K := Nat.find_spec (hesc n)
    have hke_gt : c₂ < Ψ (zs n k_end) := not_le.mp fun hle ↦ hke_notK ⟨hzX n k_end, hle⟩
    have hlt_K : ∀ j < k_end, zs n j ∈ K := fun j hj ↦
      not_not.mp fun hnot ↦ Nat.find_min (hesc n) hj hnot
    have h0_K : zs n 0 ∈ K := ⟨hK₀X (hz0 n), (hc₀ _ (hz0 n)).trans (by linarith)⟩
    have hke_pos : 0 < k_end := Nat.pos_of_ne_zero fun h0 ↦ hke_notK (h0 ▸ h0_K)
    have hke_big : zs n k_end ∈ K_big := by
      have hprev_K : zs n (k_end - 1) ∈ K := hlt_K (k_end - 1) (Nat.sub_lt hke_pos zero_lt_one)
      have hdist_step : dist (zs n k_end) (zs n (k_end - 1)) ≤ r_step := by
        have heq : zs n k_end = zs n (k_end - 1) - ηs n (k_end - 1) • ds n (k_end - 1) := by
          rw [← hst n (k_end - 1), Nat.sub_add_cancel hke_pos]
        rw [dist_eq_norm, heq, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (hηp n _).le]
        have h1 := mul_le_mul (hηle n (k_end - 1))
          (hd_norm_big n (k_end - 1) (hK_sub_big hprev_K)) (norm_nonneg _) (hr_n_pos n).le
        linarith [hrn_M_le n]
      exact hsafe_step _ hprev_K _ (hzX n k_end) hdist_step
    have hle_big : ∀ j ≤ k_end, zs n j ∈ K_big := fun j hj ↦
      (eq_or_lt_of_le hj).elim (fun h ↦ h ▸ hke_big) (fun h ↦ hK_sub_big (hlt_K j h))
    let S_lo := (Finset.range k_end).filter (fun j ↦ Ψ (zs n j) ≤ c₁)
    have hS_lo_ne : S_lo.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hke_pos, (hc₀ _ (hz0 n)).trans hc01.le⟩⟩
    set k_start := S_lo.max' hS_lo_ne
    have hks_mem := Finset.mem_filter.mp (Finset.max'_mem S_lo hS_lo_ne)
    have hks_lt : k_start < k_end := Finset.mem_range.mp hks_mem.1
    have hks_gt : ∀ j, k_start < j → j ≤ k_end → c₁ < Ψ (zs n j) := fun j h1 h2 ↦
      (eq_or_lt_of_le h2).elim (fun h ↦ h ▸ by linarith) fun hlt ↦
        not_le.mp fun hle ↦ not_le_of_gt h1
          (Finset.le_max' S_lo j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hle⟩))
    have hdist_gap : d_gap ≤ dist (zs n k_start) (zs n k_end) := by
      by_contra hlt; push Not at hlt
      have hΨ_close := hd_unif _ (hle_big k_start hks_lt.le) _ hke_big hlt
      rw [Real.dist_eq] at hΨ_close; linarith [(abs_lt.mp hΨ_close).1, hks_mem.2]
    have hdist_clock : ∀ m, k_start ≤ m → m ≤ k_end →
        dist (zs n k_start) (zs n m) ≤
          (M : ℝ) * (stepClock (ηs n) m - stepClock (ηs n) k_start) := fun m h1 h2 ↦ by
      induction m, h1 using Nat.le_induction with
      | base => simp
      | succ m _ ih =>
        have hstep_d : dist (zs n m) (zs n (m + 1)) ≤ (M : ℝ) * ηs n m := by
          rw [dist_comm, dist_eq_norm, hst n m, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg (hηp n m).le, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (hd_norm_big n m (hle_big m (Nat.le_of_succ_le h2))) (hηp n m).le
        rw [stepClock_succ]
        linarith [dist_triangle (zs n k_start) (zs n m) (zs n (m + 1)), ih (Nat.le_of_succ_le h2)]
    have hdt_big : T₀ ≤ stepClock (ηs n) k_end - stepClock (ηs n) k_start := by
      have h1 : d_gap / (M : ℝ) ≤ stepClock (ηs n) k_end - stepClock (ηs n) k_start :=
        (div_le_iff₀' hM_pos).mpr (by linarith [hdist_clock k_end hks_lt.le le_rfl])
      have h2 : T₀ ≤ d_gap / (2 * (M : ℝ)) := min_le_right _ _
      have h3 : d_gap / (2 * (M : ℝ)) ≤ d_gap / (M : ℝ) :=
        div_le_div_of_nonneg_left hd_gap.le hM_pos (by linarith)
      linarith
    let S_w := (Finset.range (k_end + 1)).filter
      (fun j ↦ T₀ ≤ stepClock (ηs n) k_end - stepClock (ηs n) j)
    have hS_w_ne : S_w.Nonempty :=
      ⟨k_start, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt hks_lt), hdt_big⟩⟩
    set k_win := S_w.max' hS_w_ne
    have hkw_mem := Finset.mem_filter.mp (Finset.max'_mem S_w hS_w_ne)
    have hkw_ge : k_start ≤ k_win := Finset.le_max' S_w k_start
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt hks_lt), hdt_big⟩)
    have hkw_lt : k_win < k_end :=
      lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hkw_mem.1)) fun heq ↦ by
        have h1 : T₀ ≤ stepClock (ηs n) k_end - stepClock (ηs n) k_win := hkw_mem.2
        change T₀ ≤ stepClock (ηs n) k_end - stepClock (ηs n) k_win at h1
        rw [heq, sub_self] at h1; linarith
    have hkw_ub : stepClock (ηs n) k_end - stepClock (ηs n) k_win ≤ T₀ + r_n n := by
      have hnot : k_win + 1 ∉ S_w := fun hmem ↦
        not_le_of_gt (Nat.lt_succ_self k_win) (Finset.le_max' S_w (k_win + 1) hmem)
      have hlt : stepClock (ηs n) k_end - stepClock (ηs n) (k_win + 1) < T₀ := not_le.mp fun hge ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_lt_succ hkw_lt), hge⟩)
      rw [stepClock_succ] at hlt; linarith [hηle n k_win]
    exact ⟨k_win, k_end, hkw_lt, hle_big, fun j _ hj ↦ hlt_K j hj,
      fun j h1 h2 ↦ hks_gt j (lt_of_le_of_lt hkw_ge h1) h2, hke_gt, hkw_mem.2, hkw_ub⟩
  choose k_win k_end hkw_lt hle_big hwin_K hwin_c1 hke_c2 hdt_ge hdt_le using hwin
  let z' : ℕ → ℕ → E := fun n j ↦ zs n (k_win n + j)
  let d' : ℕ → ℕ → E := fun n j ↦ ds n (k_win n + j)
  let η' : ℕ → ℕ → ℝ := fun n j ↦ ηs n (k_win n + j)
  have hη'p : ∀ n j, 0 < η' n j := fun n j ↦ hηp n (k_win n + j)
  have hη'd : ∀ n, ¬ Summable (η' n) := fun n ↦ not_summable_shift (hηd n) (k_win n)
  have hη'le : ∀ n j, η' n j ≤ r_n n := fun n j ↦ hηle n (k_win n + j)
  have hst' : ∀ n j, z' n (j + 1) = z' n j - η' n j • d' n j := fun n j ↦ by
    dsimp only [z', d', η']; rw [show k_win n + (j + 1) = (k_win n + j) + 1 by omega]; exact hst n _
  have hclk_le_end : ∀ n j,
      stepClock (η' n) j ≤ stepClock (ηs n) (k_end n) - stepClock (ηs n) (k_win n) →
      k_win n + j ≤ k_end n := fun n j hj ↦ by
    have h1 : stepClock (ηs n) (k_win n + j) ≤ stepClock (ηs n) (k_end n) := by
      have := stepClock_add (ηs n) (k_win n) j; linarith
    exact not_lt.mp fun hgt ↦ not_lt_of_ge h1 (stepClock_strictMono (hηp n) hgt)
  have hz'_big : ∀ n j, stepClock (η' n) j ≤ T₀ → z' n j ∈ K_big := fun n j hj ↦
    hle_big n _ (hclk_le_end n j (hj.trans (hdt_ge n)))
  have hd'_pert : ∀ n j, stepClock (η' n) j ≤ T₀ →
      d' n j ∈ setValuedEnlargement H (r_n n) (z' n j) := fun n j _ ↦ hpt n (k_win n + j)
  have hd'_bdd : ∀ n j, stepClock (η' n) j ≤ T₀ → ‖d' n j‖ ≤ M := fun n j hj ↦
    hd_norm_big n (k_win n + j) (hz'_big n j hj)
  have hlip_n : ∀ n, LipschitzOnWith M (interpolatedPath (η' n) (z' n)) (Set.Icc 0 T₀) :=
    fun n ↦ lipschitzOnWith_interpolatedPath_Icc (hη'p n) (hη'd n) (hst' n) (hd'_bdd n)
  have hmem_thick : ∀ n, ∀ t ∈ Set.Icc 0 T₀,
      interpolatedPath (η' n) (z' n) t ∈ Metric.cthickening r_step K_big := fun n t ht ↦ by
    set j := stepClockIndex (η' n) t
    have hcell := mem_Icc_stepClock_stepClockIndex (hη'p n) (hη'd n) ht.1
    have hclk : stepClock (η' n) j ≤ T₀ := hcell.1.trans ht.2
    have hdist : dist (interpolatedPath (η' n) (z' n) t) (z' n j) ≤ r_step := by
      have h1 := (dist_interpolatedPath_cell_le (hη'p n) (hst' n j) hcell).trans
        (mul_le_mul (hη'le n j) (hd'_bdd n j hclk) (norm_nonneg _) (hr_n_pos n).le)
      linarith [hrn_M_le n]
    exact mem_cthickening_of_exists_dist_le (hz'_big n j hclk) hdist
  obtain ⟨φ, γ_lim, hφ_mono, _, _, hunif⟩ :=
    exists_subseq_tendstoUniformlyOn_Icc_fixed hT₀.le hK_big.cthickening hmem_thick hlip_n
  obtain ⟨hlim_sol, hlim_big⟩ := isDiffInclusionSolOn_of_perturbed_tendstoUniformlyOn hH hK_big hT₀
    (fun m j ↦ hη'p (φ m) j) (fun m ↦ hη'd (φ m))
    (fun m j ↦ hη'le (φ m) j) (hr_n_zero.comp hφ_mono.tendsto_atTop)
    (hr_n_zero.comp hφ_mono.tendsto_atTop) (fun m j ↦ hst' (φ m) j)
    (fun m j hj ↦ hz'_big (φ m) j hj) (fun m j hj ↦ hd'_pert (φ m) j hj) hunif
  have hMr_zero : Tendsto (fun m ↦ (M : ℝ) * r_n (φ m)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (hr_n_zero.comp hφ_mono.tendsto_atTop).const_mul (M : ℝ)
  have h0_lim : Tendsto (fun m ↦ z' (φ m) 0) atTop (𝓝 (γ_lim 0)) := by
    simpa only [interpolatedPath_zero] using hunif.tendsto_at ⟨le_rfl, hT₀.le⟩
  have h0_K : γ_lim 0 ∈ K := hK.isClosed.mem_of_tendsto h0_lim
    (Eventually.of_forall fun m ↦ hwin_K (φ m) (k_win (φ m)) le_rfl (hkw_lt (φ m)))
  have h1_lim : Tendsto (fun m ↦ z' (φ m) 1) atTop (𝓝 (γ_lim 0)) := by
    refine tendsto_of_dist_tendsto_zero h0_lim
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_) hMr_zero)
    rw [dist_eq_norm, hst' (φ m) 0, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (hη'p (φ m) 0).le, mul_comm]
    exact mul_le_mul (hd'_bdd (φ m) 0 (by simp [hT₀.le])) (hη'le (φ m) 0)
      (hη'p (φ m) 0).le M.coe_nonneg
  have hΨ0_ge : c₁ ≤ Ψ (γ_lim 0) :=
    ge_of_tendsto (continuousOn_tendsto_comp hΨ.2.1 h0_K.1 (fun m ↦ hzX (φ m) _) h1_lim)
      (Eventually.of_forall fun m ↦
        (hwin_c1 (φ m) (k_win (φ m) + 1) (Nat.lt_succ_self _) (hkw_lt (φ m))).le)
  have hnotA : γ_lim 0 ∉ A := fun hmemA ↦ hdisj (γ_lim 0) hmemA h0_K.1 ⟨hΨ0_ge, h0_K.2⟩
  have hT₀_lim : Tendsto (fun m ↦ zs (φ m) (k_end (φ m))) atTop (𝓝 (γ_lim T₀)) := by
    refine tendsto_of_dist_tendsto_zero (hunif.tendsto_at ⟨hT₀.le, le_rfl⟩)
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_) hMr_zero)
    set n := φ m
    set T_n := stepClock (ηs n) (k_end n) - stepClock (ηs n) (k_win n)
    have hTn_eq : stepClock (η' n) (k_end n - k_win n) = T_n := by
      dsimp only [η', T_n]; rw [stepClock_add, Nat.add_sub_of_le (hkw_lt n).le]
    have hlip_Tn : LipschitzOnWith M (interpolatedPath (η' n) (z' n)) (Set.Icc 0 T_n) :=
      lipschitzOnWith_interpolatedPath_Icc (hη'p n) (hη'd n) (hst' n) fun j hj ↦
        hd_norm_big n (k_win n + j) (hle_big n _ (hclk_le_end n j hj))
    have hzend_eq : interpolatedPath (η' n) (z' n) T_n = zs n (k_end n) := by
      rw [← hTn_eq, interpolatedPath_stepClock (hη'p n)]
      dsimp only [z']; rw [Nat.add_sub_of_le (hkw_lt n).le]
    rw [← hzend_eq]
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hlip_Tn)
      T_n ⟨hT₀.le.trans (hdt_ge n), le_rfl⟩ T₀ ⟨hT₀.le, hdt_ge n⟩
    have h2 : dist T_n T₀ ≤ r_n n := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hdt_ge n))]; linarith [hdt_le n]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 M.coe_nonneg)
  have hΨT₀_ge : c₂ ≤ Ψ (γ_lim T₀) :=
    ge_of_tendsto (continuousOn_tendsto_comp hΨ.2.1 (hlim_big T₀ ⟨hT₀.le, le_rfl⟩).1
      (fun m ↦ hzX (φ m) _) hT₀_lim) (Eventually.of_forall fun m ↦ (hke_c2 (φ m)).le)
  linarith [hΨ.2.2.1 T₀ hT₀ γ_lim hlim_sol (fun t ht ↦ (hlim_big t ht).1) hnotA, h0_K.2]

/-- **Coercive sublevel trapping and $\varepsilon$-neighborhood tracking**: if `Ψ` is a Lyapunov
function on a closed domain `X` with compact sublevels `{x ∈ X | Ψ x ≤ c}` and finite critical
values on every sublevel, then for any compact initial set `K₀ ⊆ X` and `ε > 0`, there exist a
compact trapping sublevel `K ⊆ X` and tolerances `ε_ub > 0`, `δ > 0` such that every perturbed
discrete trajectory starting in `K₀` and staying in `X` remains inside `K` for all `k` and
eventually enters the `ε`-neighborhood of `A`. -/
theorem exists_stepsize_bound_trapping_and_infDist_le_of_coercive
    {H : E → Set E} (hH : IsMarchaudMap H) {X A K₀ : Set E} {Ψ : E → ℝ}
    (hX : IsClosed X) (hΨ : IsDiffInclusionLyapunovOn H X A Ψ) (hAne : A.Nonempty)
    (hsub : ∀ c : ℝ, IsCompact {x ∈ X | Ψ x ≤ c})
    (hfin : ∀ c : ℝ, (Ψ '' (A ∩ {x ∈ X | Ψ x ≤ c})).Finite)
    (hK₀ : IsCompact K₀) (hK₀X : K₀ ⊆ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ X ∧ ∃ ε_ub > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ (z d : ℕ → E) (η : ℕ → ℝ),
        z 0 ∈ K₀ → (∀ k, z k ∈ X) → (∀ k, 0 < η k) → ¬ Summable η →
        (∀ k, η k ≤ ε_ub) → (∀ k, z (k + 1) = z k - η k • d k) →
        (∀ k, d k ∈ setValuedEnlargement H δ (z k)) →
        (∀ k, z k ∈ K) ∧ ∀ᶠ k in atTop, Metric.infDist (z k) A ≤ ε := by
  obtain ⟨K, hK, hKX, hfinK, ε_trap, hε_trap, δ_trap, hδ_trap, htrap_run⟩ :=
    exists_stepsize_bound_sublevel_trapping_of_coercive hH hX hΨ hsub hfin hK₀ hK₀X
  obtain ⟨ε_track, hε_track, δ_track, hδ_track, htrack_run⟩ :=
    exists_stepsize_bound_eventually_infDist_le_of_compact hH hK hKX hΨ hAne hfinK hε
  refine ⟨K, hK, hKX, min ε_trap ε_track, lt_min hε_trap hε_track, min δ_trap δ_track,
    lt_min hδ_trap hδ_track, fun z d η hz0 hzX hηp hηd hηle hstep hpert ↦ ?_⟩
  have hstay : ∀ k, z k ∈ K :=
    htrap_run z d η hz0 hzX hηp hηd (fun k ↦ (hηle k).trans (min_le_left _ _)) hstep
      (fun k ↦ setValuedEnlargement_mono (min_le_left _ _) _ (hpert k))
  exact ⟨hstay, htrack_run z d η hηp hηd
    (Eventually.of_forall fun k ↦ (hηle k).trans (min_le_right _ _)) hstep
    (Eventually.of_forall hstay)
    (Eventually.of_forall fun k ↦ setValuedEnlargement_mono (min_le_right _ _) _ (hpert k))⟩

end Tracking

end ODE
