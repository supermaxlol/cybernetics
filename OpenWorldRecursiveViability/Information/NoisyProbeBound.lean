/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Information.NoisyProbe

/-!
# Probes that flip with probability `ε ≤ 1/2`: a counting bound (OWRV-5f, general `ε`)

Same model as `NoisyProbe`: `T` yes/no probes (any adaptive or non-adaptive rule), each outcome
flipped independently with probability `ε`, then a decision rule `g`.

* `lik_le`: for `0 ≤ ε ≤ 1/2` every outcome word has likelihood at most `(1 − ε)^T` in every world.
* `noisy_bound`: so the success probability of any strategy is at most `(2 (1 − ε))^T · max_ω p ω`.
  At `ε = 1/2` this is `noisy_half_no_gain`. At `ε = 0` it is the noiseless count: `T` bits name
  at most `2^T` worlds.
* `probes_needed`: with a uniform prior on `n` worlds, success probability `s` needs
  `n · s ≤ (2 (1 − ε))^T`. Each probe is worth at most a factor `2 (1 − ε)`, i.e.
  `1 + log₂ (1 − ε)` bits.

This counting bound is weaker than the channel-capacity bound `1 − H₂(ε)` bits per probe
(Shannon), which is not proved here. A statement about the probe model only.
-/

namespace OWRV.NoisyProbeBound

open Finset OWRV.NoisyProbe

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {T : ℕ}

lemma lik_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (ans : Fin T → Ω → (Fin T → Bool) → Bool)
    (ω : Ω) (y : Fin T → Bool) : 0 ≤ lik ε ans ω y :=
  prod_nonneg fun t _ => by split_ifs <;> linarith

/-- **Each outcome word is at most `(1 − ε)^T` likely.** -/
lemma lik_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) (ans : Fin T → Ω → (Fin T → Bool) → Bool)
    (ω : Ω) (y : Fin T → Bool) : lik ε ans ω y ≤ (1 - ε) ^ T := by
  rw [lik]
  calc (∏ t, if y t = ans t ω y then 1 - ε else ε) ≤ ∏ _t : Fin T, (1 - ε) :=
        prod_le_prod₀ (fun t _ => by split_ifs <;> linarith)
          (fun t _ => by split_ifs <;> linarith)
    _ = (1 - ε) ^ T := by rw [prod_const, card_univ, Fintype.card_fin]

/-- **Counting bound for noisy probing.** -/
theorem noisy_bound {p : Ω → ℝ} {m ε : ℝ} (hp : ∀ ω, 0 ≤ p ω) (hm : ∀ ω, p ω ≤ m)
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) (ans : Fin T → Ω → (Fin T → Bool) → Bool)
    (g : (Fin T → Bool) → Ω) : success p ε ans g ≤ (2 * (1 - ε)) ^ T * m := by
  have hrow : ∀ y : Fin T → Bool,
      ∑ ω, p ω * lik ε ans ω y * (if g y = ω then 1 else 0) = p (g y) * lik ε ans (g y) y := by
    intro y
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq]
    simp
  rw [success]
  simp only [hrow]
  have hm0 : 0 ≤ m := (hp (g fun _ => true)).trans (hm _)
  calc ∑ y : Fin T → Bool, p (g y) * lik ε ans (g y) y
      ≤ ∑ _y : Fin T → Bool, m * (1 - ε) ^ T :=
        sum_le_sum fun y _ => mul_le_mul (hm _) (lik_le h0 h1 ans _ y)
          (lik_nonneg h0 (by linarith) ans _ y) hm0
    _ = (2 * (1 - ε)) ^ T * m := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, mul_pow]
        push_cast; ring

/-- **Probes needed under a uniform prior.** -/
theorem probes_needed [Nonempty Ω] {ε s : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2)
    (ans : Fin T → Ω → (Fin T → Bool) → Bool) (g : (Fin T → Bool) → Ω)
    (hs : s ≤ success (fun _ => 1 / (Fintype.card Ω : ℝ)) ε ans g) :
    (Fintype.card Ω : ℝ) * s ≤ (2 * (1 - ε)) ^ T := by
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hb := noisy_bound (p := fun _ => 1 / (Fintype.card Ω : ℝ)) (m := 1 / (Fintype.card Ω : ℝ))
    (fun _ => by positivity) (fun _ => le_rfl) h0 h1 ans g
  have := hs.trans hb
  calc (Fintype.card Ω : ℝ) * s ≤ (Fintype.card Ω : ℝ) * ((2 * (1 - ε)) ^ T * (1 / Fintype.card Ω)) :=
        mul_le_mul_of_nonneg_left this hn.le
    _ = (2 * (1 - ε)) ^ T := by field_simp

end OWRV.NoisyProbeBound
