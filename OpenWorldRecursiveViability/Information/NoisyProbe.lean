/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Probes that flip with probability one half (OWRV-5f)

A strategy asks `T` yes/no probes. The true answer to probe `t` in world `ω` is
`ans t ω y : Bool`; it may depend on the outcome word `y` (adaptive probing reads only earlier
outcomes, but the bound below holds for any dependence). Each reported outcome is flipped with
probability `ε`, independently. The likelihood of the outcome word `y` in world `ω` is
`∏ t, (if y t = ans t ω y then 1 − ε else ε)`. A decision rule `g` maps outcome words to a guess.

* `lik_half`: at `ε = 1/2` every outcome word has likelihood `(1/2)^T` in every world.
* `noisy_half_no_gain`: so at `ε = 1/2` the success probability of any strategy and any decision
  rule is at most `max_ω p ω`, the success of guessing without probing.
* `guess_attains`: guessing a fixed world `ω₀` succeeds with probability `p ω₀`, so the bound is
  attained by not probing.

The general noisy case (`0 < ε < 1/2`) has a counting bound in `NoisyProbeBound`; the channel-capacity
bound is not proved. A statement
about the probe model only.
-/

namespace OWRV.NoisyProbe

open Finset

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {T : ℕ}

/-- Likelihood of the outcome word `y` in world `ω`. -/
noncomputable def lik (ε : ℝ) (ans : Fin T → Ω → (Fin T → Bool) → Bool) (ω : Ω)
    (y : Fin T → Bool) : ℝ :=
  ∏ t, (if y t = ans t ω y then 1 - ε else ε)

/-- Probability that the decision rule `g` names the true world. -/
noncomputable def success (p : Ω → ℝ) (ε : ℝ) (ans : Fin T → Ω → (Fin T → Bool) → Bool)
    (g : (Fin T → Bool) → Ω) : ℝ :=
  ∑ y, ∑ ω, p ω * lik ε ans ω y * (if g y = ω then 1 else 0)

lemma lik_half (ans : Fin T → Ω → (Fin T → Bool) → Bool) (ω : Ω) (y : Fin T → Bool) :
    lik (1 / 2) ans ω y = (1 / 2) ^ T := by
  rw [lik]
  calc (∏ t, if y t = ans t ω y then 1 - 1 / 2 else (1 / 2 : ℝ)) = ∏ _t : Fin T, (1 / 2 : ℝ) :=
        prod_congr rfl fun t _ => by split_ifs <;> norm_num
    _ = (1 / 2) ^ T := by rw [prod_const, card_univ, Fintype.card_fin]

/-- **At `ε = 1/2`, probing gains nothing.** -/
theorem noisy_half_no_gain {p : Ω → ℝ} {m : ℝ} (hm : ∀ ω, p ω ≤ m)
    (ans : Fin T → Ω → (Fin T → Bool) → Bool) (g : (Fin T → Bool) → Ω) :
    success p (1 / 2) ans g ≤ m := by
  have hrow : ∀ y : Fin T → Bool,
      ∑ ω, p ω * lik (1 / 2) ans ω y * (if g y = ω then 1 else 0) = (1 / 2) ^ T * p (g y) := by
    intro y
    simp only [lik_half, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq]
    simp [mul_comm]
  rw [success]
  simp only [hrow]
  calc ∑ y : Fin T → Bool, (1 / 2 : ℝ) ^ T * p (g y)
      ≤ ∑ _y : Fin T → Bool, (1 / 2 : ℝ) ^ T * m :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hm _) (by positivity)
    _ = m := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, ← mul_pow]
        norm_num

/-- **Not probing attains the bound.** -/
theorem guess_attains (p : Ω → ℝ) (ans : Fin T → Ω → (Fin T → Bool) → Bool) (ω₀ : Ω) :
    success p (1 / 2) ans (fun _ => ω₀) = p ω₀ := by
  simp only [success, lik_half, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  rw [mul_comm (p ω₀), ← mul_assoc, ← mul_pow]
  norm_num

end OWRV.NoisyProbe
