/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Variational free energy bounds surprise (N15)

Finite hidden states `X`, an observation `y` already fixed. `p x > 0` is the joint probability
of `(x, y)`; the evidence is `Z = ∑ₓ p x` and the posterior is `p x / Z`. A belief `q` is a
positive distribution on `X`. The variational free energy is

  `F q = ∑ₓ q x · log (q x / p x)`.

* `KL_nonneg`, `KL_eq_zero`: Gibbs' inequality, with equality iff the distributions agree.
* `F_eq`: `F q = KL (q ‖ posterior) − log Z`.
* `F_ge`: `F q ≥ −log Z`. Free energy is an upper bound on surprise `−log p(y)`.
* `F_eq_iff`: the bound is tight iff `q` is the exact posterior.

So "minimising free energy" both lowers a bound on surprise and moves the belief to the
posterior. This is the exact content of the free-energy identity; it is not a claim that brains
or cells minimise it. Statements about the formula.
-/

namespace OWRV.FreeEnergy

open Finset Real

variable {X : Type*} [Fintype X]

noncomputable def KL (q r : X → ℝ) : ℝ := ∑ x, q x * log (q x / r x)

theorem term_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : a * log (b / a) ≤ b - a := by
  calc a * log (b / a) ≤ a * (b / a - 1) :=
        mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb ha)) ha.le
    _ = b - a := by field_simp

theorem term_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≠ b) : a * log (b / a) < b - a := by
  have h1 : b / a ≠ 1 := fun e => h ((div_eq_one_iff_eq ha.ne').1 e).symm
  calc a * log (b / a) < a * (b / a - 1) :=
        mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos hb ha) h1) ha
    _ = b - a := by field_simp

theorem flip {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : a * log (a / b) = -(a * log (b / a)) := by
  rw [log_div ha.ne' hb.ne', log_div hb.ne' ha.ne']; ring

theorem KL_eq_neg {q r : X → ℝ} (hq : ∀ x, 0 < q x) (hπ : ∀ x, 0 < r x) :
    KL q r = -∑ x, q x * log (r x / q x) := by
  rw [KL, ← sum_neg_distrib]
  exact sum_congr rfl fun x _ => flip (hq x) (hπ x)

/-- **Gibbs' inequality.** -/
theorem KL_nonneg {q r : X → ℝ} (hq : ∀ x, 0 < q x) (hπ : ∀ x, 0 < r x)
    (h1 : ∑ x, q x = 1) (h2 : ∑ x, r x = 1) : 0 ≤ KL q r := by
  rw [KL_eq_neg hq hπ, neg_nonneg]
  calc ∑ x, q x * log (r x / q x) ≤ ∑ x, (r x - q x) :=
        sum_le_sum fun x _ => term_le (hq x) (hπ x)
    _ = 0 := by rw [sum_sub_distrib, h1, h2, sub_self]

/-- **Equality in Gibbs' inequality only when the distributions agree.** -/
theorem KL_eq_zero {q r : X → ℝ} (hq : ∀ x, 0 < q x) (hπ : ∀ x, 0 < r x)
    (h1 : ∑ x, q x = 1) (h2 : ∑ x, r x = 1) : KL q r = 0 ↔ q = r := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hne
    have hlt : ∑ x, q x * log (r x / q x) < ∑ x, (r x - q x) :=
      sum_lt_sum (fun x _ => term_le (hq x) (hπ x)) ⟨x₀, mem_univ _, term_lt (hq x₀) (hπ x₀) hx₀⟩
    rw [sum_sub_distrib, h1, h2, sub_self] at hlt
    rw [KL_eq_neg hq hπ] at h
    linarith
  · rintro rfl
    simp [KL, div_self (hq _).ne']

/-- Variational free energy of a belief `q` against the joint `p(·, y)`. -/
noncomputable def F (q p : X → ℝ) : ℝ := ∑ x, q x * log (q x / p x)

/-- Evidence `Z = p(y)`. -/
noncomputable def Z (p : X → ℝ) : ℝ := ∑ x, p x

theorem Z_pos [Nonempty X] {p : X → ℝ} (hp : ∀ x, 0 < p x) : 0 < Z p :=
  sum_pos (fun x _ => hp x) univ_nonempty

/-- Posterior `p(x | y)`. -/
noncomputable def post (p : X → ℝ) (x : X) : ℝ := p x / Z p

theorem post_pos [Nonempty X] {p : X → ℝ} (hp : ∀ x, 0 < p x) (x : X) : 0 < post p x :=
  div_pos (hp x) (Z_pos hp)

theorem post_sum [Nonempty X] {p : X → ℝ} (hp : ∀ x, 0 < p x) : ∑ x, post p x = 1 := by
  simp only [post, ← sum_div]
  exact div_self (Z_pos hp).ne'

/-- **Free energy = KL to the posterior minus log evidence.** -/
theorem F_eq [Nonempty X] {q p : X → ℝ} (hq : ∀ x, 0 < q x) (hp : ∀ x, 0 < p x)
    (h1 : ∑ x, q x = 1) : F q p = KL q (post p) - log (Z p) := by
  have hZ := Z_pos hp
  have e : ∀ x, q x * log (q x / post p x) = q x * log (q x / p x) + q x * log (Z p) := by
    intro x
    rw [post, log_div (hq x).ne' (div_pos (hp x) hZ).ne', log_div (hp x).ne' hZ.ne',
      log_div (hq x).ne' (hp x).ne']
    ring
  rw [KL, sum_congr rfl fun x _ => e x, sum_add_distrib, ← sum_mul, h1, F]
  ring

/-- **Free energy bounds surprise.** -/
theorem F_ge [Nonempty X] {q p : X → ℝ} (hq : ∀ x, 0 < q x) (hp : ∀ x, 0 < p x)
    (h1 : ∑ x, q x = 1) : -log (Z p) ≤ F q p := by
  rw [F_eq hq hp h1]
  have := KL_nonneg hq (post_pos hp) h1 (post_sum hp)
  linarith

/-- **The bound is tight exactly at the posterior.** -/
theorem F_eq_iff [Nonempty X] {q p : X → ℝ} (hq : ∀ x, 0 < q x) (hp : ∀ x, 0 < p x)
    (h1 : ∑ x, q x = 1) : F q p = -log (Z p) ↔ q = post p := by
  rw [F_eq hq hp h1, ← KL_eq_zero hq (post_pos hp) h1 (post_sum hp)]
  constructor <;> intro h <;> linarith

end OWRV.FreeEnergy
