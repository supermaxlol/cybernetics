/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Separation of time scales: the fast variable slaves to the slow one (N7)

Discrete time, linear. While the slow variable is held at `y`, the fast variable updates by
`x ↦ a x + b y` with `|a| < 1`.

* `fast_closed`: `xₙ − x* = aⁿ (x₀ − x*)` with the quasi-steady state `x* = b y / (1 − a)`.
* `fast_tendsto`: `xₙ → x*`, at geometric rate `|a|`. The fast variable forgets its start and
  becomes a function of the slow one.

The continuous-time case with a scalar linear fast variable is in `FastSlowFlow`; the general
singular-perturbation theorem (Tikhonov, Fenichel) is not proved.
Statements about the model.
-/

namespace OWRV.SlowFast

open Filter Topology

/-- Fast variable after `n` steps with the slow variable frozen (`c = b y`). -/
def fast (a c x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => a * fast a c x₀ n + c

theorem fast_closed {a : ℝ} (ha : a ≠ 1) (c x₀ : ℝ) (n : ℕ) :
    fast a c x₀ n - c / (1 - a) = a ^ n * (x₀ - c / (1 - a)) := by
  have h : (1 - a) ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  induction n with
  | zero => simp [fast]
  | succ n ih =>
    have e : fast a c x₀ (n + 1) - c / (1 - a) = a * (fast a c x₀ n - c / (1 - a)) := by
      simp only [fast]; field_simp; ring
    rw [e, ih]; ring

/-- **The fast variable settles on the quasi-steady state.** -/
theorem fast_tendsto {a : ℝ} (ha : |a| < 1) (c x₀ : ℝ) :
    Tendsto (fast a c x₀) atTop (𝓝 (c / (1 - a))) := by
  have ha1 : a ≠ 1 := fun h => by rw [h, abs_one] at ha; exact lt_irrefl _ ha
  have h0 : Tendsto (fun n => a ^ n * (x₀ - c / (1 - a))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one ha).mul_const (x₀ - c / (1 - a))
  have h1 := h0.add_const (c / (1 - a))
  rw [zero_add] at h1
  refine h1.congr fun n => ?_
  have := fast_closed ha1 c x₀ n
  linarith

end OWRV.SlowFast
