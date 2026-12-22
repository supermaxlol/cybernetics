/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# `N` coupled oscillators: a necessary condition for phase locking (N6, extension)

Kuramoto model, `N ≥ 1` oscillators: `θᵢ' = ωᵢ + (K/N) ∑ⱼ sin (θⱼ − θᵢ)`, `K ≥ 0`.

* `coupling_sum_zero`: the coupling terms cancel in total, so `∑ᵢ θᵢ' = ∑ᵢ ωᵢ`.
* `locked_freq`: in a phase-locked state (all `θᵢ' = Ω`) the common frequency is the mean
  natural frequency.
* `locked_needs`: in a phase-locked state every oscillator has `|ωᵢ − Ω| ≤ K`, so any two have
  `|ωᵢ − ωⱼ| ≤ 2K`. If the natural frequencies spread more than `2K`, there is no locking.

This is the `N`-oscillator form of the two-oscillator result in `KuramotoTwo`. The mean-field
critical coupling `K_c = 2/(π g(0))` for `N → ∞` is not proved here. Statements about the model.
-/

namespace OWRV.KuramotoN

open Finset Real

variable {N : ℕ}

/-- Velocity of oscillator `i`. -/
noncomputable def vel (K : ℝ) (ω θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  ω i + K / N * ∑ j, sin (θ j - θ i)

theorem coupling_sum_zero (θ : Fin N → ℝ) : ∑ i, ∑ j, sin (θ j - θ i) = 0 := by
  have h : ∑ i, ∑ j, sin (θ j - θ i) = -∑ i, ∑ j, sin (θ j - θ i) := by
    conv_rhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sin_neg, neg_sub]
  linarith

theorem sum_vel (K : ℝ) (ω θ : Fin N → ℝ) : ∑ i, vel K ω θ i = ∑ i, ω i := by
  simp only [vel, sum_add_distrib, ← mul_sum, coupling_sum_zero, mul_zero, add_zero]

/-- **A locked state runs at the mean natural frequency.** -/
theorem locked_freq (hN : 0 < N) {K Ω : ℝ} {ω θ : Fin N → ℝ} (h : ∀ i, vel K ω θ i = Ω) :
    Ω = (∑ i, ω i) / N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← sum_vel K ω θ, sum_congr rfl fun i _ => h i, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- **Locking needs coupling at least the frequency offset.** -/
theorem locked_needs (hN : 0 < N) {K Ω : ℝ} (hK : 0 ≤ K) {ω θ : Fin N → ℝ}
    (h : ∀ i, vel K ω θ i = Ω) (i : Fin N) : |ω i - Ω| ≤ K := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e : ω i - Ω = -(K / N * ∑ j, sin (θ j - θ i)) := by rw [← h i, vel]; ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg (div_nonneg hK hN'.le)]
  have hs : |∑ j, sin (θ j - θ i)| ≤ N := by
    calc |∑ j, sin (θ j - θ i)| ≤ ∑ j : Fin N, |sin (θ j - θ i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin N, (1 : ℝ) := sum_le_sum fun j _ => abs_sin_le_one _
      _ = N := by simp
  calc K / N * |∑ j, sin (θ j - θ i)| ≤ K / N * N :=
        mul_le_mul_of_nonneg_left hs (div_nonneg hK hN'.le)
    _ = K := by field_simp

/-- **Too wide a frequency spread forbids locking.** -/
theorem spread_forbids (hN : 0 < N) {K : ℝ} (hK : 0 ≤ K) {ω : Fin N → ℝ} {i j : Fin N}
    (hspread : 2 * K < |ω i - ω j|) (θ : Fin N → ℝ) (Ω : ℝ) : ¬ ∀ k, vel K ω θ k = Ω := by
  intro h
  have h1 := locked_needs hN hK h i
  have h2 := locked_needs hN hK h j
  have := abs_sub_le (ω i) Ω (ω j)
  rw [abs_sub_comm Ω] at this
  linarith

end OWRV.KuramotoN
