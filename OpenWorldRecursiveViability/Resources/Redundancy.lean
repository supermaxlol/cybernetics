/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Redundant routes: single losses are invisible, pairs reveal the capacity

A capacity is served by several routes. Each route alone can cover the demand `d`. The capacity is
viable when the total cover of the active routes is at least `d`.

* `viable_of_nonempty`: any nonempty set of covering routes is viable.
* `survives_losses`: losing fewer routes than there are keeps the capacity viable.
* `single_loss_invisible`: with two or more routes, losing one changes nothing.
* `all_lost_fails`, `pair_reveals`: losing every route fails, so a two-route capacity shows its
  need only when both routes go together.
* `defect_*`: two capacities with two routes each. Single losses and cross-capacity pairs cost
  nothing; a within-capacity pair costs one failed capacity, more than the sum of its singles
  (synergy).
* `closed_loop`, `masked_effect`, `gain_of_heart`: under feedback with loop gain `G`, a
  disturbance shows only `1/(1+G)` of its open-loop size. Noble's figures (a channel carrying 80%
  of the current, a 10% change in rate) give sensitivity `0.125`, i.e. `G = 7`.

This is a model statement. It says nothing about whether any real cell has covering routes.
-/

namespace OWRV.Redundancy

open Finset

variable {ι : Type*}

/-- Total cover of the active routes `A`. -/
def capOf (c : ι → ℝ) (A : Finset ι) : ℝ := ∑ i ∈ A, c i

/-- The capacity is viable with active routes `A` when they cover demand `d`. -/
def viable (c : ι → ℝ) (d : ℝ) (A : Finset ι) : Prop := d ≤ capOf c A

theorem viable_of_nonempty (c : ι → ℝ) (d : ℝ) (A : Finset ι)
    (hc : ∀ i, d ≤ c i) (h0 : ∀ i, 0 ≤ c i) (hA : A.Nonempty) : viable c d A := by
  obtain ⟨j, hj⟩ := hA
  unfold viable capOf
  exact (hc j).trans (Finset.single_le_sum (fun i _ => h0 i) hj)

theorem survives_losses [DecidableEq ι] (c : ι → ℝ) (d : ℝ) (A L : Finset ι)
    (hc : ∀ i, d ≤ c i) (h0 : ∀ i, 0 ≤ c i) (hL : L.card < A.card) :
    viable c d (A \ L) := by
  apply viable_of_nonempty c d _ hc h0
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have hsub : A ⊆ L := Finset.sdiff_eq_empty_iff_subset.mp h
  have := Finset.card_le_card hsub
  omega

theorem single_loss_invisible [DecidableEq ι] (c : ι → ℝ) (d : ℝ) (A : Finset ι) (g : ι)
    (hc : ∀ i, d ≤ c i) (h0 : ∀ i, 0 ≤ c i) (h2 : 2 ≤ A.card) :
    viable c d (A \ {g}) := by
  apply survives_losses c d A {g} hc h0
  simp only [Finset.card_singleton]
  omega

theorem all_lost_fails (c : ι → ℝ) (d : ℝ) (hd : 0 < d) : ¬ viable c d (∅ : Finset ι) := by
  intro h
  unfold viable capOf at h
  simp at h
  linarith

/-- A two-route capacity: each single loss is viable, the pair is not. -/
theorem pair_reveals [DecidableEq ι] (c : ι → ℝ) (d : ℝ) (a b : ι) (hab : a ≠ b)
    (hc : ∀ i, d ≤ c i) (h0 : ∀ i, 0 ≤ c i) (hd : 0 < d) :
    viable c d ({a, b} \ {a}) ∧ viable c d ({a, b} \ {b}) ∧ ¬ viable c d ({a, b} \ {a, b}) := by
  have h2 : 2 ≤ ({a, b} : Finset ι).card := by rw [Finset.card_pair hab]
  refine ⟨single_loss_invisible c d _ a hc h0 h2, single_loss_invisible c d _ b hc h0 h2, ?_⟩
  rw [Finset.sdiff_self]
  exact all_lost_fails c d hd

/-! ## Two capacities, two routes each: the predicted interaction pattern -/

/-- Number of failed capacities after deleting the genes `D`; gene `(k, r)` is route `r` of
capacity `k`. A capacity fails when both its routes are deleted. -/
def defect (D : Finset (Fin 2 × Fin 2)) : ℕ :=
  (Finset.univ.filter (fun k : Fin 2 => (k, 0) ∈ D ∧ (k, 1) ∈ D)).card

theorem defect_single : ∀ g, defect {g} = 0 := by decide

theorem defect_within : ∀ k : Fin 2, defect {(k, 0), (k, 1)} = 1 := by decide

theorem defect_across : ∀ r s : Fin 2, defect {((0 : Fin 2), r), ((1 : Fin 2), s)} = 0 := by
  decide

/-- Within a capacity the pair costs more than the sum of its singles; across capacities it costs
exactly the sum. -/
theorem synergy_within_additive_across (k r s : Fin 2) :
    defect {(k, 0)} + defect {(k, 1)} < defect {(k, 0), (k, 1)} ∧
    defect {((0 : Fin 2), r), ((1 : Fin 2), s)} = defect {((0 : Fin 2), r)} + defect {((1 : Fin 2), s)} := by
  revert k r s
  decide

/-! ## Feedback masks a loss -/

/-- Output `y` with disturbance `d` and feedback `-G y`: `y = d / (1 + G)`. -/
theorem closed_loop (G d y : ℝ) (hG : 0 < 1 + G) (h : y = d - G * y) : y = d / (1 + G) := by
  rw [eq_div_iff (ne_of_gt hG)]
  linarith

/-- The observed effect of a loss is its open-loop effect divided by `1 + G`; with `G > 0` it is
strictly smaller. -/
theorem masked_effect (G d : ℝ) (hG : 0 < G) (hd : 0 < d) : d / (1 + G) < d := by
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- Noble's heart figures: an 80% current loss gives a 10% rate change, sensitivity 1/8, so the
loop gain is 7. -/
theorem gain_of_heart (G : ℝ) (hG : 0 < 1 + G) (h : 1 / (1 + G) = (1 / 10 : ℝ) / (8 / 10)) :
    G = 7 := by
  have h8 : (1 / 10 : ℝ) / (8 / 10) = 1 / 8 := by norm_num
  rw [h8, div_eq_div_iff (ne_of_gt hG) (by norm_num)] at h
  linarith

/-! ### Feedback corrects toward the reading, not toward the truth

The true deviation is `y` (target 0). The loop acts on the sensor reading `y + b`, where `b` is
the sensor bias. With gain `G` the loop settles at `y = (d - G b)/(1+G)`. As `G` grows, the true
deviation tends to `-b`: the loop makes the *reading* zero, so the real state is off by the bias.
More gain removes the disturbance but cannot remove sensor error. A model statement only. -/

/-- Closed loop with a biased sensor: `y = d - G (y + b)` gives `y (1+G) = d - G b`. -/
theorem biased_closed_loop {y d G b : ℝ} (hG : 0 ≤ G) (h : y = d - G * (y + b)) :
    y = (d - G * b) / (1 + G) := by
  rw [eq_div_iff (by linarith)]
  linarith

/-- The error left after feedback, measured against the truth: `y + b = (d + b)/(1+G)` is what the
loop drives down, so the true state `y` misses by exactly `b` minus that shrinking term. -/
theorem residual_is_bias {y d G b : ℝ} (hG : 0 ≤ G) (h : y = d - G * (y + b)) :
    y + b = (d + b) / (1 + G) := by
  rw [eq_div_iff (by linarith)]
  linarith

/-- With an unbiased sensor, the residual shrinks with gain. With bias `b ≠ 0`, no gain makes the
true deviation zero unless the disturbance happens to equal `G b`. -/
theorem no_gain_fixes_bias {y d G b : ℝ} (h : y = d - G * (y + b))
    (hy : y = 0) : d = G * b := by
  subst hy
  linarith

end OWRV.Redundancy
