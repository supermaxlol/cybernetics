/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Linear stability: the Jacobian test for a fixed point (N1)

The local behaviour of `x ↦ F x` near a fixed point is read from the derivative `DF(x*)` (the
Jacobian). This module proves the parts of that test that hold exactly.

**Linear maps `x' = A x`** on a normed space:
* `pow_apply_norm_le`: `‖Aⁿ x‖ ≤ ‖A‖ⁿ ‖x‖`.
* `orbit_tendsto_zero`: if `‖A‖ < 1` every orbit decays to `0`.
* `pow_eigen`, `eigen_norm`: along an eigenvector `A v = μ v`, `‖Aⁿ v‖ = ‖μ‖ⁿ ‖v‖`.
* `eigen_unbounded`: an eigenvalue with `‖μ‖ > 1` gives an orbit whose norm goes to infinity.
* `decay_eigen_lt_one`: if the orbit of an eigenvector decays then `‖μ‖ < 1`. So a neutral
  (`‖μ‖ = 1`) or expanding mode never decays.

**Nonlinear maps** (real normed space):
* `iterate_contract`: if `F x* = x*` and `‖DF‖ ≤ c < 1` on a ball around `x*`, the ball is invariant
  and `‖Fⁿ x − x*‖ ≤ cⁿ ‖x − x*‖`.
* `local_attractor`: if `F` is `C¹`, `F x* = x*` and `‖DF(x*)‖ < 1`, then every orbit starting near
  `x*` converges to `x*`. The fixed point is a local attractor, decided by its Jacobian alone.

Statements about the maps; no claim about any real system.
-/

namespace OWRV.LinearStability

open Filter Topology Metric

section Linear

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

theorem pow_apply_norm_le (A : E →L[𝕜] E) (x : E) (n : ℕ) : ‖(A ^ n) x‖ ≤ ‖A‖ ^ n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    calc ‖A ((A ^ n) x)‖ ≤ ‖A‖ * ‖(A ^ n) x‖ := A.le_opNorm _
      _ ≤ ‖A‖ * (‖A‖ ^ n * ‖x‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = ‖A‖ ^ (n + 1) * ‖x‖ := by ring

/-- **A contraction makes every orbit decay.** -/
theorem orbit_tendsto_zero (A : E →L[𝕜] E) (hA : ‖A‖ < 1) (x : E) :
    Tendsto (fun n => (A ^ n) x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun n : ℕ => ‖A‖ ^ n * ‖x‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg A) hA).mul_const ‖x‖
  exact squeeze_zero (fun n => norm_nonneg _) (pow_apply_norm_le A x) h

theorem pow_eigen {A : E →L[𝕜] E} {v : E} {μ : 𝕜} (h : A v = μ • v) (n : ℕ) :
    (A ^ n) v = μ ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, h, smul_smul, pow_succ]

theorem eigen_norm {A : E →L[𝕜] E} {v : E} {μ : 𝕜} (h : A v = μ • v) (n : ℕ) :
    ‖(A ^ n) v‖ = ‖μ‖ ^ n * ‖v‖ := by
  rw [pow_eigen h, norm_smul, norm_pow]

/-- **An expanding mode gives an unbounded orbit.** -/
theorem eigen_unbounded {A : E →L[𝕜] E} {v : E} {μ : 𝕜} (h : A v = μ • v) (hv : v ≠ 0)
    (hμ : 1 < ‖μ‖) : Tendsto (fun n => ‖(A ^ n) v‖) atTop atTop := by
  simp_rw [eigen_norm h]
  exact Tendsto.atTop_mul_const (norm_pos_iff.2 hv) (tendsto_pow_atTop_atTop_of_one_lt hμ)

/-- **Only a contracting mode decays.** -/
theorem decay_eigen_lt_one {A : E →L[𝕜] E} {v : E} {μ : 𝕜} (h : A v = μ • v) (hv : v ≠ 0)
    (ht : Tendsto (fun n => (A ^ n) v) atTop (𝓝 0)) : ‖μ‖ < 1 := by
  by_contra hμ
  push_neg at hμ
  have h1 := tendsto_zero_iff_norm_tendsto_zero.1 ht
  simp_rw [eigen_norm h] at h1
  have hle : ∀ n : ℕ, ‖v‖ ≤ ‖μ‖ ^ n * ‖v‖ := fun n =>
    le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hμ)
  exact hv (norm_le_zero_iff.1 (ge_of_tendsto' h1 hle))

end Linear

section Nonlinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem iterate_contract {F : E → E} {x₀ : E} {r c : ℝ} (hfix : F x₀ = x₀)
    (hd : ∀ x ∈ ball x₀ r, DifferentiableAt ℝ F x) (hb : ∀ x ∈ ball x₀ r, ‖fderiv ℝ F x‖ ≤ c)
    (hc0 : 0 ≤ c) (hc1 : c < 1) {x : E} (hx : x ∈ ball x₀ r) (n : ℕ) :
    F^[n] x ∈ ball x₀ r ∧ ‖F^[n] x - x₀‖ ≤ c ^ n * ‖x - x₀‖ := by
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    obtain ⟨hin, hle⟩ := ih
    have key : ‖F (F^[n] x) - x₀‖ ≤ c * ‖F^[n] x - x₀‖ := by
      have := (convex_ball x₀ r).norm_image_sub_le_of_norm_fderiv_le hd hb
        (mem_ball_self (pos_of_mem_ball hx)) hin
      rwa [hfix] at this
    rw [Function.iterate_succ_apply']
    refine ⟨?_, ?_⟩
    · have hr := mem_ball.1 hin
      rw [dist_eq_norm] at hr
      rw [mem_ball, dist_eq_norm]
      calc ‖F (F^[n] x) - x₀‖ ≤ c * ‖F^[n] x - x₀‖ := key
        _ ≤ 1 * ‖F^[n] x - x₀‖ := mul_le_mul_of_nonneg_right hc1.le (norm_nonneg _)
        _ < r := by rw [one_mul]; exact hr
    · calc ‖F (F^[n] x) - x₀‖ ≤ c * ‖F^[n] x - x₀‖ := key
        _ ≤ c * (c ^ n * ‖x - x₀‖) := mul_le_mul_of_nonneg_left hle hc0
        _ = c ^ (n + 1) * ‖x - x₀‖ := by ring

theorem attractor_of_bound {F : E → E} {x₀ : E} {r c : ℝ} (hfix : F x₀ = x₀)
    (hd : ∀ x ∈ ball x₀ r, DifferentiableAt ℝ F x) (hb : ∀ x ∈ ball x₀ r, ‖fderiv ℝ F x‖ ≤ c)
    (hc0 : 0 ≤ c) (hc1 : c < 1) {x : E} (hx : x ∈ ball x₀ r) :
    Tendsto (fun n => F^[n] x) atTop (𝓝 x₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun n : ℕ => c ^ n * ‖x - x₀‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const ‖x - x₀‖
  exact squeeze_zero (fun n => norm_nonneg _)
    (fun n => (iterate_contract hfix hd hb hc0 hc1 hx n).2) h

/-- **The Jacobian decides: `‖DF(x*)‖ < 1` makes the fixed point a local attractor.** -/
theorem local_attractor {F : E → E} {x₀ : E} (hF : ContDiff ℝ 1 F) (hfix : F x₀ = x₀)
    (hJ : ‖fderiv ℝ F x₀‖ < 1) :
    ∃ r > 0, ∀ x ∈ ball x₀ r, Tendsto (fun n => F^[n] x) atTop (𝓝 x₀) := by
  obtain ⟨c, hc, hc1⟩ := exists_between hJ
  have hev : ∀ᶠ x in 𝓝 x₀, ‖fderiv ℝ F x‖ < c :=
    (hF.continuous_fderiv (by norm_num)).norm.continuousAt.tendsto.eventually (gt_mem_nhds hc)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨r, hr, fun x hx => ?_⟩
  exact attractor_of_bound hfix (fun y _ => hF.differentiable (by simp) y)
    (fun y hy => (hball y hy).le) ((norm_nonneg _).trans hc.le) hc1 hx

end Nonlinear

end OWRV.LinearStability
