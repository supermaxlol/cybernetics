/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# The fast variable tracks a moving slow variable, with lag set by the drift (N7, extension)

Discrete time. The fast variable updates by `xₙ₊₁ = a xₙ + b yₙ` with `|a| < 1`, while the slow
variable drifts by at most `η` per step: `|yₙ₊₁ − yₙ| ≤ η`. The quasi-steady state is
`x*ₙ = b yₙ / (1 − a)`.

* `gronwall_step`: if `eₙ₊₁ ≤ k eₙ + δ` with `0 ≤ k < 1` and `δ ≥ 0`, then
  `eₙ ≤ kⁿ e₀ + δ / (1 − k)`.
* `tracking`: `|xₙ − x*ₙ| ≤ |a|ⁿ |x₀ − x*₀| + (|b| η / (1 − a)) / (1 − |a|)`.

So after the transient the fast variable sits within `O(η)` of the curve fixed by the slow one:
the slow variable "enslaves" the fast one, and the lag is proportional to how fast the slow
variable moves. Linear, discrete-time model; the continuous Tikhonov–Fenichel theorem is not
proved here.
-/

namespace OWRV.SlowTracking

theorem gronwall_step {k δ : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hδ : 0 ≤ δ) {e : ℕ → ℝ}
    (h : ∀ n, e (n + 1) ≤ k * e n + δ) (n : ℕ) : e n ≤ k ^ n * e 0 + δ / (1 - k) := by
  have h1 : 0 < 1 - k := by linarith
  induction n with
  | zero => simp only [pow_zero, one_mul]; have := div_nonneg hδ h1.le; linarith
  | succ n ih =>
    calc e (n + 1) ≤ k * e n + δ := h n
      _ ≤ k * (k ^ n * e 0 + δ / (1 - k)) + δ := by nlinarith
      _ = k ^ (n + 1) * e 0 + δ / (1 - k) := by field_simp; ring

/-- Fast variable driven by the slow sequence `y`. -/
def fast (a b : ℝ) (y : ℕ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => a * fast a b y x₀ n + b * y n

/-- Quasi-steady state for the current slow value. -/
noncomputable def star (a b : ℝ) (y : ℕ → ℝ) (n : ℕ) : ℝ := b * y n / (1 - a)

theorem step_error {a : ℝ} (ha : a ≠ 1) (b : ℝ) (y : ℕ → ℝ) (x₀ : ℝ) (n : ℕ) :
    fast a b y x₀ (n + 1) - star a b y (n + 1) =
      a * (fast a b y x₀ n - star a b y n) + (star a b y n - star a b y (n + 1)) := by
  have h : (1 - a) ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  simp only [fast, star]
  field_simp
  ring

/-- **Adiabatic tracking: the lag is proportional to the slow drift.** -/
theorem tracking {a b η : ℝ} (ha : |a| < 1) {y : ℕ → ℝ} (hy : ∀ n, |y (n + 1) - y n| ≤ η)
    (x₀ : ℝ) (n : ℕ) :
    |fast a b y x₀ n - star a b y n| ≤
      |a| ^ n * |x₀ - star a b y 0| + (|b| * η / (1 - a)) / (1 - |a|) := by
  have ha1 : a < 1 := (abs_lt.1 ha).2
  have h1a : 0 < 1 - a := by linarith
  have hη : 0 ≤ η := (abs_nonneg _).trans (hy 0)
  have hδ : 0 ≤ |b| * η / (1 - a) := div_nonneg (mul_nonneg (abs_nonneg b) hη) h1a.le
  have hdrift : ∀ n, |star a b y n - star a b y (n + 1)| ≤ |b| * η / (1 - a) := by
    intro n
    have e : star a b y n - star a b y (n + 1) = b * (y n - y (n + 1)) / (1 - a) := by
      simp only [star]; ring
    rw [e, abs_div, abs_mul, abs_of_pos h1a, abs_sub_comm (y n)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hy n) (abs_nonneg b)) h1a.le
  have := gronwall_step (abs_nonneg a) ha hδ (e := fun n => |fast a b y x₀ n - star a b y n|)
    (fun n => by
      show |fast a b y x₀ (n + 1) - star a b y (n + 1)| ≤ _
      rw [step_error ha1.ne]
      calc _ ≤ |a * (fast a b y x₀ n - star a b y n)| + |star a b y n - star a b y (n + 1)| :=
            abs_add_le _ _
        _ ≤ _ := by rw [abs_mul]; linarith [hdrift n]) n
  simpa [fast] using this

end OWRV.SlowTracking
