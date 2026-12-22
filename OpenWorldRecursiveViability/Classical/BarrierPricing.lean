/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Sum over paths with a viability barrier: discrete Feynman–Kac (OWRV-1e)

An `N`-step binomial tree on a log-price: each step adds `u` (probability `q`) or `d`
(probability `1 − q`). A path is a word `w : Fin N → Bool`.

* `back_eq_paths`: backward induction (the discrete pricing equation) equals the sum over all
  `2^N` paths of path probability × payoff. This is the discrete Feynman–Kac identity: "solve the
  equation backwards" and "sum over histories" are the same number.
* `knock_eq_paths`: with a knock-out barrier the same holds when each path's payoff is multiplied by
  the indicator that the path stays in the safe set `K` at every node. This is the viability
  filter of `RecursiveViability.Kern` written as a path weight.
* `knock_zero_of_no_path`: the knock-out value is `0` at any start from which no path stays in `K`.
* `knock_le_back`: for a nonnegative payoff the barrier can only lower the value.

Discounting (`e^{−rΔt}` per step) multiplies both sides by the same constant and is left out.
The continuous version (Brownian motion, Itô, the Black–Scholes equation) is not proved here.
This is a statement about the tree model, not about any market.
-/

namespace OWRV.BarrierPricing

open Finset
open scoped Classical

variable (u d q : ℝ)

/-- One step of the log-price. -/
def step (b : Bool) : ℝ := if b then u else d

/-- Probability of one step. -/
def prob (b : Bool) : ℝ := if b then q else 1 - q

/-- Endpoint of a path started at `x`. -/
def endpt : (n : ℕ) → ℝ → (Fin n → Bool) → ℝ
  | 0, x, _ => x
  | n + 1, x, w => endpt n (x + step u d (w 0)) (Fin.tail w)

/-- Probability of a path. -/
def weight : (n : ℕ) → (Fin n → Bool) → ℝ
  | 0, _ => 1
  | n + 1, w => prob q (w 0) * weight n (Fin.tail w)

/-- The path stays in `K` at every node, the start included. -/
def stays (K : Set ℝ) : (n : ℕ) → ℝ → (Fin n → Bool) → Prop
  | 0, x, _ => x ∈ K
  | n + 1, x, w => x ∈ K ∧ stays K n (x + step u d (w 0)) (Fin.tail w)

/-- Backward induction without a barrier. -/
def back (Φ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => Φ x
  | n + 1, x => q * back Φ n (x + u) + (1 - q) * back Φ n (x + d)

/-- Backward induction with a knock-out barrier: the value is `0` off `K`. -/
noncomputable def knock (K : Set ℝ) (Φ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => if x ∈ K then Φ x else 0
  | n + 1, x => if x ∈ K then q * knock K Φ n (x + u) + (1 - q) * knock K Φ n (x + d) else 0

/-- Split a sum over words of length `n + 1` by the first letter. -/
lemma sum_cons {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ w, f w = ∑ t : Fin n → Bool, f (Fin.cons true t)
      + ∑ t : Fin n → Bool, f (Fin.cons false t) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

/-- **Discrete Feynman–Kac: backward induction = sum over all paths.** -/
theorem back_eq_paths (Φ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    back u d q Φ n x = ∑ w : Fin n → Bool, weight q n w * Φ (endpt u d n x w) := by
  induction n generalizing x with
  | zero => simp [back, weight, endpt]
  | succ n ih =>
    rw [sum_cons]
    simp only [weight, endpt, Fin.cons_zero, Fin.tail_cons, prob, step, ite_true,
      Bool.false_eq_true, ite_false, mul_assoc, ← mul_sum, back, ih]

/-- **With a knock-out barrier: the same sum, each path filtered by "stays in `K`".** -/
theorem knock_eq_paths (K : Set ℝ) (Φ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    knock u d q K Φ n x = ∑ w : Fin n → Bool,
      weight q n w * (if stays u d K n x w then Φ (endpt u d n x w) else 0) := by
  induction n generalizing x with
  | zero =>
    simp only [knock, weight, endpt, stays, Finset.univ_unique, sum_singleton, one_mul]
    by_cases hx : x ∈ K <;> simp [hx]
  | succ n ih =>
    rw [sum_cons]
    by_cases hx : x ∈ K
    · simp only [knock, hx, ite_true, weight, endpt, stays, true_and, Fin.cons_zero,
        Fin.tail_cons, prob, step, Bool.false_eq_true, ite_false, mul_assoc, ← mul_sum, ih]
    · simp [knock, hx, stays]

/-- **No surviving path, no value.** -/
theorem knock_zero_of_no_path (K : Set ℝ) (Φ : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (h : ∀ w : Fin n → Bool, ¬ stays u d K n x w) : knock u d q K Φ n x = 0 := by
  rw [knock_eq_paths]
  refine sum_eq_zero fun w _ => ?_
  simp [h w]

lemma weight_nonneg (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) (w : Fin n → Bool) :
    0 ≤ weight q n w := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    simp only [weight, prob]
    exact mul_nonneg (by split_ifs <;> linarith) (ih _)

/-- **The barrier only removes value** (nonnegative payoff, `0 ≤ q ≤ 1`). -/
theorem knock_le_back (K : Set ℝ) (Φ : ℝ → ℝ) (hΦ : ∀ y, 0 ≤ Φ y) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (x : ℝ) : knock u d q K Φ n x ≤ back u d q Φ n x := by
  rw [knock_eq_paths, back_eq_paths]
  refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg q hq0 hq1 n w)
  split_ifs
  · exact le_rfl
  · exact hΦ _

end OWRV.BarrierPricing
