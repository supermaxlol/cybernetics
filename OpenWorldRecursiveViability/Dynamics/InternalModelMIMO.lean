/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Internal model, several inputs: the diagonal two-channel case (item 85 remainder)

The internal model principle is closed in feedback form for one
channel (`InternalModelFeedback`: `closed_loop_internal_model`,
`feedback_deadbeat_tracking`, `feedback_robust_tracking`).
`TECHNICAL_README.md` open question 7 states the residual plainly:
multivariable MIMO extensions remain open.

This file closes the diagonal two-channel case only: two error
channels with no cross-coupling, each driven by its own controller
gain. It does not close general MIMO, and no claim is made for
coupled plants.

**Headline.** `two_channel_deadbeat`: with channel errors evolving as
`e (t+1) = (1 - k) * e t` per channel, gains `k₁ = k₂ = 1` drive both
errors to zero in one step from any starting errors, and they stay
zero. `channel_error_closed_form`: in general each channel error is
`(1 - k) ^ t * e 0`, so channels neither help nor hinder each other
while the plant stays diagonal.

**NEGATIVE.** `cross_coupling_breaks_deadbeat_NEGATIVE`: one stated
cross term breaks it — if channel one's next error also receives the
other channel's current error, deadbeat gains no longer give zero
error at the next step. Diagonality is load-bearing; the general
coupled case remains open, as the README says.

**Non-vacuity.** `witness_concrete`: starting errors `3` and `-5`
under deadbeat gains are both zero after one step.

**Status: PARTIAL.** Diagonal two-channel case exact as stated;
general MIMO internal model, coupled plants and robustness under
coupling are not claimed.
-/

namespace OWRV.InternalModelMIMO

/-- One channel's error path under controller gain `k`. -/
def channelError (k e0 : ℝ) : ℕ → ℝ
  | 0 => e0
  | t + 1 => (1 - k) * channelError k e0 t

/-- Closed form: the error after `t` steps is `(1 - k) ^ t * e0`. -/
theorem channel_error_closed_form (k e0 : ℝ) (t : ℕ) :
    channelError k e0 t = (1 - k) ^ t * e0 := by
  induction t with
  | zero => simp [channelError]
  | succ t ih =>
    show (1 - k) * channelError k e0 t = (1 - k) ^ (t + 1) * e0
    rw [ih, pow_succ]
    ring

/-- Deadbeat gain `k = 1` kills the error in one step, from any start. -/
theorem channel_deadbeat (e0 : ℝ) (t : ℕ) :
    channelError 1 e0 (t + 1) = 0 := by
  rw [channel_error_closed_form]
  simp

/-- Two diagonal channels under deadbeat gains: both errors are zero
after one step and stay zero, from any starting errors. -/
theorem two_channel_deadbeat (e0 f0 : ℝ) (t : ℕ) :
    channelError 1 e0 (t + 1) = 0 ∧ channelError 1 f0 (t + 1) = 0 :=
  ⟨channel_deadbeat e0 t, channel_deadbeat f0 t⟩

/-- NEGATIVE: a cross term breaks deadbeat. If channel one's next
error is `(1 - k₁) * e + f` with the other channel's error `f`
coupled in, then even at deadbeat gain `k₁ = 1` the next error is
`f`, not zero, whenever `f ≠ 0`. -/
theorem cross_coupling_breaks_deadbeat_NEGATIVE (e f : ℝ) (hf : f ≠ 0) :
    (1 - (1 : ℝ)) * e + f ≠ 0 := by
  simp [hf]

/-- Non-vacuity witness: starting errors `3` and `-5` are both zero
after one deadbeat step. -/
theorem witness_concrete :
    channelError 1 3 1 = 0 ∧ channelError 1 (-5) 1 = 0 :=
  ⟨channel_deadbeat 3 0, channel_deadbeat (-5) 0⟩

end OWRV.InternalModelMIMO
