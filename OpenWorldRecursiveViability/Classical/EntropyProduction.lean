/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Entropy production is non-negative, and zero exactly at detailed balance (N10)

A reaction network with forward and backward rates `v⁺ r, v⁻ r > 0` for each reaction `r`.
Its entropy production rate (in units of `k_B`) is

  `σ = ∑ᵣ (v⁺ r − v⁻ r) · log (v⁺ r / v⁻ r)`.

* `term_nonneg`: each reaction contributes `≥ 0` (flux and affinity have the same sign).
* `term_eq_zero`: a reaction contributes `0` iff `v⁺ = v⁻`.
* `sigma_nonneg`, `sigma_eq_zero`: `σ ≥ 0`, and `σ = 0` iff every reaction is balanced
  (detailed balance, i.e. equilibrium). So a network held away from equilibrium in even one
  reaction produces entropy at a strictly positive rate (`sigma_pos`).

This is the exact content of "σ > 0 separates driven chemistry from equilibrium". It says nothing
about which networks are alive. Statements about the formula.
-/

namespace OWRV.EntropyProduction

open Finset Real

/-- One reaction's contribution: flux times affinity. -/
noncomputable def term (a b : ℝ) : ℝ := (a - b) * log (a / b)

theorem term_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 ≤ term a b := by
  unfold term
  rcases le_total a b with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
      (log_nonpos (div_pos ha hb).le ((div_le_one hb).2 h))
  · exact mul_nonneg (by linarith) (log_nonneg ((one_le_div hb).2 h))

theorem term_eq_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : term a b = 0 ↔ a = b := by
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact (div_eq_one_iff_eq hb.ne').1 (eq_one_of_pos_of_log_eq_zero (div_pos ha hb) h)
  · rintro rfl
    simp [term]

variable {R : Type*} [Fintype R]

/-- Entropy production rate of the network (units of `k_B`). -/
noncomputable def sigma (vp vm : R → ℝ) : ℝ := ∑ r, term (vp r) (vm r)

theorem sigma_nonneg {vp vm : R → ℝ} (hp : ∀ r, 0 < vp r) (hm : ∀ r, 0 < vm r) :
    0 ≤ sigma vp vm :=
  sum_nonneg fun r _ => term_nonneg (hp r) (hm r)

/-- **`σ = 0` iff every reaction is in detailed balance.** -/
theorem sigma_eq_zero {vp vm : R → ℝ} (hp : ∀ r, 0 < vp r) (hm : ∀ r, 0 < vm r) :
    sigma vp vm = 0 ↔ ∀ r, vp r = vm r := by
  rw [sigma, sum_eq_zero_iff_of_nonneg fun r _ => term_nonneg (hp r) (hm r)]
  exact ⟨fun h r => (term_eq_zero (hp r) (hm r)).1 (h r (mem_univ r)),
    fun h r _ => (term_eq_zero (hp r) (hm r)).2 (h r)⟩

/-- **One unbalanced reaction makes the production rate strictly positive.** -/
theorem sigma_pos {vp vm : R → ℝ} (hp : ∀ r, 0 < vp r) (hm : ∀ r, 0 < vm r)
    {r₀ : R} (h : vp r₀ ≠ vm r₀) : 0 < sigma vp vm := by
  rcases (sigma_nonneg hp hm).lt_or_eq with h' | h'
  · exact h'
  · exact absurd ((sigma_eq_zero hp hm).1 h'.symm r₀) h

end OWRV.EntropyProduction
