/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Homeostasis: staying itself under a constant disturbance (integral feedback, internal model)

Plant: output `y = u + d`, with control `u` and an unknown constant disturbance `d`; reference `r`.

* Proportional control `u = K (r - y)`: the closed loop settles at `y = (K r + d)/(1 + K)`, so the error
  `r - y = (r - d)/(1 + K)` is non-zero whenever `d ≠ r` (`prop_offset`). Strong feedback shrinks but never removes it.
* Integral control `u' = u + k (r - y)`: every fixed point has `y = r` for **every** `d` (`integral_fixed`),
  the error obeys `e_t = (1 - k)^t e_0` (`integral_error`), and it goes to 0 when `|1 - k| < 1`
  (`integral_converges`). Too large a gain (`|1 - k| ≥ 1`, i.e. `k ≥ 2`) never converges unless `e_0 = 0`
  (`overgain_no_converge`): the Brake window again.

This is the discrete internal-model principle in its smallest case: to reject a constant disturbance the controller
must contain a model of constants (an integrator, i.e. memory). Statements about the model.
-/

namespace OWRV.Homeostasis
open Filter Topology

/-- Steady state of proportional control solves `y = K (r - y) + d`. -/
theorem prop_offset {K r d y : ℝ} (hK : 0 ≤ K) (hy : y = K * (r - y) + d) : r - y = (r - d) / (1 + K) := by
  field_simp; linarith

theorem prop_offset_ne {K r d y : ℝ} (hK : 0 ≤ K) (hy : y = K * (r - y) + d) (hd : d ≠ r) : y ≠ r := by
  intro h; rw [h] at hy; apply hd; linarith

/-- One integral step: `u ↦ u + k (r - (u + d))`. -/
def istep (k r d : ℝ) (u : ℝ) : ℝ := u + k * (r - (u + d))

theorem integral_fixed {k r d u : ℝ} (hk : k ≠ 0) (h : istep k r d u = u) : u + d = r := by
  unfold istep at h
  have : k * (r - (u + d)) = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 hk
  · linarith

theorem integral_error (k r d u0 : ℝ) (t : ℕ) :
    r - ((istep k r d)^[t] u0 + d) = (1 - k) ^ t * (r - (u0 + d)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hs : ∀ u, istep k r d u = u + k * (r - (u + d)) := fun u => rfl
    rw [Function.iterate_succ_apply', pow_succ, hs]
    linear_combination (1 - k) * ih

theorem integral_converges {k : ℝ} (hk : |1 - k| < 1) (r d u0 : ℝ) :
    Tendsto (fun t => r - ((istep k r d)^[t] u0 + d)) atTop (𝓝 0) := by
  simp_rw [integral_error]
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hk).mul_const (r - (u0 + d))

theorem overgain_no_converge {k : ℝ} (hk : 1 ≤ |1 - k|) (r d u0 : ℝ) (he : r - (u0 + d) ≠ 0) :
    ¬ Tendsto (fun t => r - ((istep k r d)^[t] u0 + d)) atTop (𝓝 0) := by
  intro h
  have hb : ∀ t : ℕ, |r - (u0 + d)| ≤ |r - ((istep k r d)^[t] u0 + d)| := fun t => by
    rw [integral_error, abs_mul, abs_pow]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hk)
  have h2 := h.abs
  simp only [abs_zero] at h2
  have := ge_of_tendsto h2 (Eventually.of_forall hb)
  exact he (abs_nonpos_iff.1 this)

end OWRV.Homeostasis
