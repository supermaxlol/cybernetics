/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Two coupled oscillators: phase locking iff the frequency gap is at most `2K` (N6)

Kuramoto pair: `θ₁' = ω₁ + K sin (θ₂ − θ₁)`, `θ₂' = ω₂ + K sin (θ₁ − θ₂)`, coupling `K > 0`.
The phase difference `φ = θ₂ − θ₁` obeys `φ' = Δω − 2K sin φ` with `Δω = ω₂ − ω₁`.

* `phase_diff`: the reduction above (exact).
* `locked_iff`: a phase-locked state (`φ' = 0`) exists **iff** `|Δω| ≤ 2K`.
* `locked_stable`: if `|Δω| < 2K`, the locked state `φ* = arcsin (Δω / 2K)` has slope
  `−2K cos φ* < 0`: nearby phase differences return to it.
* `drift`: if `|Δω| > 2K`, the phase difference never stops: `|φ'| ≥ |Δω| − 2K > 0`.

The `N`-oscillator mean-field threshold `K_c = 2/(π g(0))` is not proved here.
Statements about the model.
-/

namespace OWRV.KuramotoTwo

open Real

/-- Right-hand side of the phase-difference equation. -/
noncomputable def rhs (dω K φ : ℝ) : ℝ := dω - 2 * K * sin φ

theorem phase_diff (ω₁ ω₂ K θ₁ θ₂ : ℝ) :
    (ω₂ + K * sin (θ₁ - θ₂)) - (ω₁ + K * sin (θ₂ - θ₁)) = rhs (ω₂ - ω₁) K (θ₂ - θ₁) := by
  rw [rhs, show θ₁ - θ₂ = -(θ₂ - θ₁) by ring, sin_neg]; ring

/-- **Locking is possible iff `|Δω| ≤ 2K`.** -/
theorem locked_iff {dω K : ℝ} (hK : 0 < K) : (∃ φ, rhs dω K φ = 0) ↔ |dω| ≤ 2 * K := by
  constructor
  · rintro ⟨φ, h⟩
    unfold rhs at h
    have e : dω = 2 * K * sin φ := by linarith
    rw [e, abs_mul, abs_of_pos (by linarith : (0:ℝ) < 2 * K)]
    exact mul_le_of_le_one_right (by linarith) (abs_sin_le_one φ)
  · intro h
    have hK2 : (0:ℝ) < 2 * K := by linarith
    have h1 : -1 ≤ dω / (2 * K) := by
      rw [le_div_iff₀ hK2]; linarith [neg_abs_le dω]
    have h2 : dω / (2 * K) ≤ 1 := by
      rw [div_le_iff₀ hK2]; linarith [le_abs_self dω]
    refine ⟨arcsin (dω / (2 * K)), ?_⟩
    rw [rhs, sin_arcsin h1 h2]
    field_simp
    ring

/-- **The locked state attracts when `|Δω| < 2K`.** -/
theorem locked_stable {dω K : ℝ} (hK : 0 < K) (h : |dω| < 2 * K) :
    -2 * K * cos (arcsin (dω / (2 * K))) < 0 := by
  have hK2 : (0:ℝ) < 2 * K := by linarith
  have hx : |dω / (2 * K)| < 1 := by
    rw [abs_div, abs_of_pos hK2, div_lt_one hK2]; exact h
  have hc : 0 < cos (arcsin (dω / (2 * K))) := by
    rw [cos_arcsin]
    apply sqrt_pos.2
    have := sq_lt_one_iff_abs_lt_one (dω / (2 * K)) |>.2 hx
    linarith
  nlinarith

/-- **Above the gap the phases slip forever.** -/
theorem drift {dω K : ℝ} (hK : 0 < K) (φ : ℝ) : |dω| - 2 * K ≤ |rhs dω K φ| := by
  unfold rhs
  have hs : |2 * K * sin φ| ≤ 2 * K := by
    rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < 2 * K)]
    exact mul_le_of_le_one_right (by linarith) (abs_sin_le_one φ)
  have := abs_sub_abs_le_abs_sub dω (2 * K * sin φ)
  linarith

theorem drift_pos {dω K : ℝ} (hK : 0 < K) (h : 2 * K < |dω|) (φ : ℝ) : rhs dω K φ ≠ 0 := by
  intro h0
  have := drift hK φ (dω := dω)
  rw [h0, abs_zero] at this
  linarith

end OWRV.KuramotoTwo
