/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Information.NoisyProbeBound
import OpenWorldRecursiveViability.Information.FiniteEntropy

/-!
# Noisy probes carry at most `log 2 − H₂(ε)` per probe: the Shannon (weak converse) form (C5)

Same model as `NoisyProbe`/`NoisyProbeBound`: `T` yes/no probes, each answer flipped independently
with probability `ε`, any adaptive rule, then a guess `g`. Adaptivity must be causal: the probe at
step `t` may use only the outcomes before `t` (`Causal`).

* `flips_bijective`: in each world, the outcome word and the flip pattern determine each other.
* `lik_eq`, `lik_sum`, `lik_entropy`: the likelihood of an outcome word is the i.i.d. Bernoulli(ε)
  weight of its flip pattern, so it sums to `1` and has entropy exactly `T · H₂(ε)` in every world,
  however the probes adapt.
* `weak_converse`: with a uniform prior on `n` worlds, any strategy's success probability `s`
  satisfies

    `s · log n ≤ T · (log 2 − H₂(ε)) + log 2`.

  Proof: Fano bounds `H(world | outcomes) ≤ log 2 + (1 − s) log n`; the chain rule and the two
  facts above give `H(world | outcomes) ≥ log n + T H₂(ε) − T log 2`.

In bits: naming one of `n` worlds reliably needs about `log₂ n / (1 − H₂(ε))` probes. This is
Shannon's rate, sharper than the counting bound `(2(1−ε))^T` of `NoisyProbeBound`. A statement
about the probe model only.
-/

namespace OWRV.NoisyCapacity

open Finset Real OWRV.NoisyProbe OWRV.FiniteEntropy

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {T : ℕ}

/-- The probe at step `t` uses only the outcomes before `t`. -/
def Causal (ans : Fin T → Ω → (Fin T → Bool) → Bool) : Prop :=
  ∀ t ω y y', (∀ s : Fin T, s < t → y s = y' s) → ans t ω y = ans t ω y'

/-- Which outcomes disagreed with the true answer. -/
def flips (ans : Fin T → Ω → (Fin T → Bool) → Bool) (ω : Ω) (y : Fin T → Bool) : Fin T → Bool :=
  fun t => xor (y t) (ans t ω y)

theorem flips_injective {ans : Fin T → Ω → (Fin T → Bool) → Bool} (hc : Causal ans) (ω : Ω) :
    Function.Injective (flips ans ω) := by
  intro y y' h
  have key : ∀ n : ℕ, ∀ t : Fin T, (t : ℕ) = n → y t = y' t := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t ht
      have hprev : ∀ s : Fin T, s < t → y s = y' s := fun s hs =>
        ih s (by have := Fin.lt_def.1 hs; omega) s rfl
      have ha := hc t ω y y' hprev
      have h1 := congrFun h t
      simp only [flips, ha] at h1
      revert h1
      cases y t <;> cases y' t <;> cases ans t ω y' <;> simp
  funext t
  exact key t t rfl

theorem flips_bijective {ans : Fin T → Ω → (Fin T → Bool) → Bool} (hc : Causal ans) (ω : Ω) :
    Function.Bijective (flips ans ω) :=
  Finite.injective_iff_bijective.1 (flips_injective hc ω)

/-- One flip: probability `ε`. -/
noncomputable def bsc (ε : ℝ) (b : Bool) : ℝ := if b then ε else 1 - ε

theorem bsc_sum (ε : ℝ) : ∑ b, bsc ε b = 1 := by
  rw [Fintype.sum_bool]; simp [bsc]

theorem H_bsc (ε : ℝ) : H (bsc ε) = binEntropy ε := by
  rw [H, Fintype.sum_bool, binEntropy_eq_negMulLog_add_negMulLog_one_sub]; simp [bsc]

theorem lik_eq (ε : ℝ) (ans : Fin T → Ω → (Fin T → Bool) → Bool) (ω : Ω) (y : Fin T → Bool) :
    lik ε ans ω y = ∏ t, bsc ε (flips ans ω y t) := by
  unfold lik
  refine prod_congr rfl fun t _ => ?_
  simp only [bsc, flips]
  rcases Bool.eq_false_or_eq_true (y t) with ha | ha <;>
    rcases Bool.eq_false_or_eq_true (ans t ω y) with hb | hb <;> simp [ha, hb]

theorem lik_sum {ans : Fin T → Ω → (Fin T → Bool) → Bool} (hc : Causal ans) (ε : ℝ) (ω : Ω) :
    ∑ y, lik ε ans ω y = 1 := by
  simp_rw [lik_eq]
  exact ((flips_bijective hc ω).sum_comp (fun z => ∏ t, bsc ε (z t))).trans
    (prod_mass (bsc_sum ε) T)

/-- **In every world the outcome word has entropy `T · H₂(ε)`, however the probes adapt.** -/
theorem lik_entropy {ans : Fin T → Ω → (Fin T → Bool) → Bool} (hc : Causal ans) (ε : ℝ) (ω : Ω) :
    H (lik ε ans ω) = T * binEntropy ε := by
  have e : H (lik ε ans ω) = H (fun y => (fun z : Fin T → Bool => ∏ t, bsc ε (z t)) (flips ans ω y)) := by
    unfold H; simp_rw [lik_eq]
  rw [e]
  refine (H_bij (flips_bijective hc ω) (fun z : Fin T → Bool => ∏ t, bsc ε (z t))).trans ?_
  rw [H_iid (bsc_sum ε), H_bsc]

/-- **Weak converse: Shannon's rate for noisy probing.** -/
theorem weak_converse [Nonempty Ω] {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    {ans : Fin T → Ω → (Fin T → Bool) → Bool} (hc : Causal ans) (g : (Fin T → Bool) → Ω) :
    success (fun _ => 1 / (Fintype.card Ω : ℝ)) ε ans g * log (Fintype.card Ω) ≤
      T * (log 2 - binEntropy ε) + log 2 := by
  set n : ℝ := ((Fintype.card Ω : ℕ) : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set P : (Fin T → Bool) → Ω → ℝ := fun y ω => 1 / n * lik ε ans ω y with hP
  have hl0 : ∀ ω y, 0 ≤ lik ε ans ω y := fun ω y => NoisyProbeBound.lik_nonneg h0 h1 ans ω y
  have hP0 : ∀ y ω, 0 ≤ P y ω := fun y ω => mul_nonneg (by positivity) (hl0 ω y)
  have hP1 : ∑ y, ∑ ω, P y ω = 1 := by
    rw [sum_comm]
    simp_rw [hP, ← mul_sum, lik_sum hc, sum_const, card_univ, nsmul_eq_mul]
    rw [← hn]; field_simp
  -- success = ∑_y P y (g y)
  set s := success (fun _ => 1 / n) ε ans g with hs
  have hsucc : s = ∑ y, P y (g y) := by
    rw [hs, success]
    refine sum_congr rfl fun y _ => ?_
    simp only [mul_ite, mul_one, mul_zero, hP]
    rw [sum_ite_eq]; simp
  have hPe : ∑ y, ∑ ω ∈ univ.erase (g y), P y ω = 1 - s := by
    rw [hsucc, ← hP1, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← add_sum_erase _ _ (mem_univ (g y))]; ring
  have hF := fano P hP0 hP1 g
  rw [hPe] at hF
  -- upper bound pieces
  have hb := binEntropy_le_log_two (p := 1 - s)
  have hs1 : s ≤ 1 := by
    have : 0 ≤ ∑ y, ∑ ω ∈ univ.erase (g y), P y ω :=
      sum_nonneg fun y _ => sum_nonneg fun ω _ => hP0 y ω
    linarith
  have hlogn : 0 ≤ log n := log_nonneg (by rw [hn]; exact_mod_cast Fintype.card_pos)
  have hlog1 : log ((Fintype.card Ω - 1 : ℕ) : ℝ) ≤ log n := by
    rcases Nat.eq_zero_or_pos (Fintype.card Ω - 1) with h | h
    · rw [h, Nat.cast_zero, log_zero]; exact hlogn
    · apply log_le_log (by exact_mod_cast h)
      rw [hn]; exact_mod_cast Nat.sub_le _ _
  have hup : condH P ≤ log 2 + (1 - s) * log n := by
    have := mul_le_mul_of_nonneg_left hlog1 (by linarith : (0 : ℝ) ≤ 1 - s)
    linarith
  -- lower bound: condH P = (log n + T H₂) − H(outcomes) ≥ log n + T H₂ − T log 2
  have hjoint : ∑ y, ∑ ω, negMulLog (P y ω) = log n + T * binEntropy ε := by
    rw [sum_comm]
    simp_rw [hP, negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum, lik_sum hc]
    have hl : ∀ ω, ∑ y, negMulLog (lik ε ans ω y) = T * binEntropy ε := fun ω => lik_entropy hc ε ω
    simp_rw [hl, sum_const, card_univ, nsmul_eq_mul, ← hn]
    rw [negMulLog, one_div, log_inv]
    field_simp
  have hout : ∑ y, negMulLog (marg P y) ≤ T * log 2 := by
    have := H_le_log_card (p := marg P) (fun y => sum_nonneg fun ω _ => hP0 y ω) (by simpa [marg] using hP1)
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, log_pow] at this
    simpa [H] using this
  have hlow : log n + T * binEntropy ε - T * log 2 ≤ condH P := by
    rw [condH, sum_sub_distrib, hjoint]; linarith
  nlinarith [hup, hlow]

end OWRV.NoisyCapacity
