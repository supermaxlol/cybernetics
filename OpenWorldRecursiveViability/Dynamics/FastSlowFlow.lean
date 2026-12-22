/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Continuous-time fast–slow tracking (Tikhonov, linear fast variable)

A fast variable `x` relaxes toward a slowly moving target `y` with time constant `ε`:

  `ε · x'(t) = y(t) − x(t)`,   `|y'(t)| ≤ L`.

* `track_bound`: for `t ≥ 0`, `|x t − y t| ≤ exp(−t/ε) |x 0 − y 0| + ε L`. After a transient of
  a few `ε`, the fast variable sits within `ε L` of the slow manifold `x = y`.
* `track_const`: if the target does not move, `|x t − y| = exp(−t/ε) |x 0 − y|` decays to `0`.

Continuous time, scalar, linear fast dynamics, exact derivatives. This is the simplest
Tikhonov-type statement, not the general Tikhonov–Fenichel theorem (nonlinear fast field,
normally hyperbolic slow manifold); that is not proved. `SlowTracking` is the discrete-time
version. Statements about the model.
-/

namespace OWRV.FastSlowFlow

open Real

lemma exp_div_deriv {ε : ℝ} (t : ℝ) :
    HasDerivAt (fun t => exp (t / ε)) (exp (t / ε) / ε) t := by
  have := ((hasDerivAt_id t).div_const ε).exp
  exact this.congr_deriv (by simp only [id]; ring)

/-- **The fast variable tracks the slow one within `ε L`.** -/
theorem track_bound {x y x' y' : ℝ → ℝ} {ε L : ℝ} (hε : 0 < ε)
    (hx : ∀ t, HasDerivAt x (x' t) t) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hfast : ∀ t, ε * x' t = y t - x t) (hL : ∀ t, |y' t| ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    |x t - y t| ≤ exp (-t / ε) * |x 0 - y 0| + ε * L := by
  set E : ℝ → ℝ := fun t => exp (t / ε) with hE
  have hx' : ∀ t, x' t = (y t - x t) / ε := fun t => by
    rw [eq_div_iff hε.ne']; linarith [hfast t]
  -- derivative of `g = E · (x − y)` is `−E · y'`
  have hg : ∀ t, HasDerivAt (fun t => E t * (x t - y t)) (-(E t * y' t)) t := fun t => by
    have := (exp_div_deriv (ε := ε) t).mul ((hx t).sub (hy t))
    convert this using 1
    simp only [Pi.sub_apply, hE]
    rw [hx' t]; field_simp; ring
  have hL0 : ∀ t, -L ≤ y' t ∧ y' t ≤ L := fun t => abs_le.1 (hL t)
  -- upper envelope: `g − ε L E` is antitone
  have hup : Antitone (fun t => E t * (x t - y t) - ε * L * E t) := by
    have hd : ∀ t, HasDerivAt (fun t => E t * (x t - y t) - ε * L * E t)
        (-(E t * y' t) - ε * L * (E t / ε)) t := fun t =>
      (hg t).sub ((exp_div_deriv t).const_mul (ε * L))
    refine antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt) fun t => ?_
    rw [(hd t).deriv]
    have hEp : 0 < E t := exp_pos _
    have : -(E t * y' t) - ε * L * (E t / ε) = -(E t * (y' t + L)) := by field_simp; ring
    rw [this]
    have := (hL0 t).1
    nlinarith
  -- lower envelope: `g + ε L E` is monotone
  have hlo : Monotone (fun t => E t * (x t - y t) + ε * L * E t) := by
    have hd : ∀ t, HasDerivAt (fun t => E t * (x t - y t) + ε * L * E t)
        (-(E t * y' t) + ε * L * (E t / ε)) t := fun t =>
      (hg t).add ((exp_div_deriv t).const_mul (ε * L))
    refine monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => ?_
    rw [(hd t).deriv]
    have hEp : 0 < E t := exp_pos _
    have : -(E t * y' t) + ε * L * (E t / ε) = E t * (L - y' t) := by field_simp; ring
    rw [this]
    have := (hL0 t).2
    nlinarith
  have h1 := hup ht
  have h2 := hlo ht
  simp only [hE, zero_div, exp_zero, one_mul] at h1 h2
  have hEt : 0 < exp (t / ε) := exp_pos _
  have hinv : exp (-t / ε) * exp (t / ε) = 1 := by
    rw [← exp_add, neg_div, neg_add_cancel, exp_zero]
  have hm0 : 0 ≤ exp (-t / ε) := (exp_pos _).le
  have hεL : 0 ≤ ε * L := mul_nonneg hε.le (le_trans (abs_nonneg _) (hL 0))
  have ha0 := abs_le.1 (le_refl |x 0 - y 0|)
  rw [abs_le]
  constructor
  · -- `x t − y t ≥ −(exp(−t/ε)|w₀| + εL)`
    have key : exp (t / ε) * (-(exp (-t / ε) * |x 0 - y 0| + ε * L))
        ≤ exp (t / ε) * (x t - y t) := by
      have : exp (t / ε) * (-(exp (-t / ε) * |x 0 - y 0| + ε * L))
          = -|x 0 - y 0| - ε * L * exp (t / ε) := by
        rw [mul_neg, mul_add, ← mul_assoc, mul_comm (exp (t / ε)) (exp (-t / ε)), hinv]; ring
      rw [this]
      have := neg_abs_le (x 0 - y 0)
      nlinarith
    exact le_of_mul_le_mul_left key hEt
  · have key : exp (t / ε) * (x t - y t)
        ≤ exp (t / ε) * (exp (-t / ε) * |x 0 - y 0| + ε * L) := by
      have : exp (t / ε) * (exp (-t / ε) * |x 0 - y 0| + ε * L)
          = |x 0 - y 0| + ε * L * exp (t / ε) := by
        rw [mul_add, ← mul_assoc, mul_comm (exp (t / ε)) (exp (-t / ε)), hinv]; ring
      rw [this]
      have := le_abs_self (x 0 - y 0)
      nlinarith
    exact le_of_mul_le_mul_left key hEt

/-- **Fixed target: exponential relaxation.** -/
theorem track_const {x x' : ℝ → ℝ} {ε y : ℝ} (hε : 0 < ε)
    (hx : ∀ t, HasDerivAt x (x' t) t) (hfast : ∀ t, ε * x' t = y - x t) {t : ℝ} (ht : 0 ≤ t) :
    |x t - y| ≤ exp (-t / ε) * |x 0 - y| := by
  have := track_bound (y := fun _ => y) (y' := fun _ => 0) (L := 0) hε hx
    (fun t => hasDerivAt_const t y) hfast (fun t => by simp) ht
  simpa using this

end OWRV.FastSlowFlow
