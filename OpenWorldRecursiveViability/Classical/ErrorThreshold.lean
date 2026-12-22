/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# ErrorThreshold: when a system can keep its identity (two-class quasispecies)

A master type (fitness `σ > 1`) and a pooled mutant class (fitness 1). A master copies itself exactly with
probability `q`; mutants never revert. The master frequency evolves by the replicator step with mutation:
`x' = σ q x / (1 + (σ - 1) x)`.

* `step_le`: `x' ≤ σ q x`. So if `σ q < 1` the master frequency decays geometrically to 0
  (`extinct`): identity is lost however fit the master is.
* `fixed`: `x* = (σ q - 1)/(σ - 1)` is a fixed point (when `σ q ≠ 0`), and it lies in `(0, 1]` exactly when `σ q > 1`.
* `persist`: if `σ q > 1`, the master frequency never falls below `min x₀ x*` (`persist`).
* `threshold_len`: with `q = (1 - p)^L` (per-site error `p`, `L` sites), `σ q > 1` iff
  `L · (-log (1 - p)) < log σ`: Eigen's error threshold, `L ≲ log σ / p`.

Statements about the model (infinite population, no back mutation, fixed fitness).
-/

namespace OWRV.ErrorThreshold
open Filter Topology Real

noncomputable def step (σ q x : ℝ) : ℝ := σ * q * x / (1 + (σ - 1) * x)

variable {σ q : ℝ}

lemma den_ge (hσ : 1 ≤ σ) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ 1 + (σ - 1) * x := by nlinarith

theorem step_nonneg (hσ : 1 ≤ σ) (hq : 0 ≤ q) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ step σ q x :=
  div_nonneg (by positivity) (by linarith [den_ge hσ hx])

theorem step_le (hσ : 1 ≤ σ) (hq : 0 ≤ q) {x : ℝ} (hx : 0 ≤ x) : step σ q x ≤ σ * q * x := by
  unfold step
  rw [div_le_iff₀ (by linarith [den_ge hσ hx])]
  have : 0 ≤ σ * q * x := by positivity
  nlinarith [den_ge hσ hx]

theorem extinct (hσ : 1 ≤ σ) (hq : 0 ≤ q) (hlt : σ * q < 1) {x0 : ℝ} (hx0 : 0 ≤ x0) :
    Tendsto (fun t => (step σ q)^[t] x0) atTop (𝓝 0) := by
  have hnn : ∀ t, 0 ≤ (step σ q)^[t] x0 := fun t => by
    induction t with
    | zero => exact hx0
    | succ t ih => rw [Function.iterate_succ_apply']; exact step_nonneg hσ hq ih
  have hb : ∀ t, (step σ q)^[t] x0 ≤ (σ * q) ^ t * x0 := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      calc step σ q ((step σ q)^[t] x0) ≤ σ * q * (step σ q)^[t] x0 := step_le hσ hq (hnn t)
        _ ≤ σ * q * ((σ * q) ^ t * x0) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = _ := by ring
  have hg : Tendsto (fun t : ℕ => (σ * q) ^ t * x0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt).mul_const x0
  exact squeeze_zero hnn hb hg

noncomputable def xstar (σ q : ℝ) : ℝ := (σ * q - 1) / (σ - 1)

theorem fixed (hσ : 1 < σ) (hq : σ * q ≠ 0) : step σ q (xstar σ q) = xstar σ q := by
  unfold step xstar
  have h1 : (σ - 1) ≠ 0 := by linarith
  have h2 : (σ - 1) * ((σ * q - 1) / (σ - 1)) = σ * q - 1 := by
    field_simp
  have : 1 + (σ - 1) * ((σ * q - 1) / (σ - 1)) = σ * q := by linarith
  rw [this]
  exact mul_div_cancel_left₀ _ hq

theorem xstar_pos_iff (hσ : 1 < σ) : 0 < xstar σ q ↔ 1 < σ * q := by
  unfold xstar; rw [div_pos_iff_of_pos_right (by linarith)]; constructor <;> intro h <;> linarith

theorem xstar_le_one (hσ : 1 < σ) (hq : q ≤ 1) : xstar σ q ≤ 1 := by
  unfold xstar; rw [div_le_one (by linarith)]; nlinarith

/-- The step is monotone on `[0, ∞)`. -/
theorem step_mono (hσ : 1 ≤ σ) (hq : 0 ≤ q) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    step σ q x ≤ step σ q y := by
  unfold step
  have hy : 0 ≤ y := hx.trans hxy
  rw [div_le_div_iff₀ (by linarith [den_ge hσ hx]) (by linarith [den_ge hσ hy])]
  have : 0 ≤ σ * q := by positivity
  nlinarith [mul_nonneg this (sub_nonneg.2 hxy)]

/-- Below the fixed point the master grows. -/
theorem grows_below (hσ : 1 < σ) (hq : 0 ≤ q) {x : ℝ} (hx : 0 ≤ x) (hxs : x ≤ xstar σ q) :
    x ≤ step σ q x := by
  unfold step
  rw [le_div_iff₀ (by linarith [den_ge hσ.le hx])]
  unfold xstar at hxs
  rw [le_div_iff₀ (by linarith)] at hxs
  nlinarith

/-- **Persistence above the threshold:** the master never drops below `min x₀ x*`. -/
theorem persist (hσ : 1 < σ) (hq : 0 ≤ q) (hgt : 1 < σ * q) {x0 : ℝ} (hx0 : 0 ≤ x0) (t : ℕ) :
    min x0 (xstar σ q) ≤ (step σ q)^[t] x0 := by
  have hs0 : 0 ≤ xstar σ q := ((xstar_pos_iff hσ).2 hgt).le
  induction t with
  | zero => exact min_le_left _ _
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    set x := (step σ q)^[t] x0
    have hm0 : 0 ≤ min x0 (xstar σ q) := le_min hx0 hs0
    have hx : 0 ≤ x := hm0.trans ih
    rcases le_total x (xstar σ q) with h | h
    · exact ih.trans (grows_below hσ hq hx h)
    · calc min x0 (xstar σ q) ≤ xstar σ q := min_le_right _ _
        _ = step σ q (xstar σ q) := (fixed hσ (by linarith : (0:ℝ) < σ * q).ne').symm
        _ ≤ step σ q x := step_mono hσ.le hq hs0 h

/-- **Eigen's error threshold.** -/
theorem threshold_len {σ p : ℝ} (hσ : 0 < σ) (hp0 : 0 < p) (hp1 : p < 1) (L : ℕ) :
    1 < σ * (1 - p) ^ L ↔ (L : ℝ) * (-log (1 - p)) < log σ := by
  have h1p : 0 < 1 - p := by linarith
  have hpos : 0 < σ * (1 - p) ^ L := by positivity
  rw [← Real.log_lt_log_iff one_pos hpos, Real.log_one, Real.log_mul hσ.ne' (by positivity),
    Real.log_pow]
  constructor <;> intro h <;> linarith

end OWRV.ErrorThreshold
