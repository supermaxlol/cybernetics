/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Witnesses: what makes a claim checkable (OWRV-6)

Three small classical facts about testing claims. They are stated next to `Predict` because each one
is a price paid for not fixing the hypothesis in advance.

* **A narrator that fits everything compresses nothing.** `narrator_mix`, `narrator_regret`: take as
  world class every binary sequence of length `n`, each world predicting its own sequence with
  certainty. Under the uniform prior the mixture gives the observed sequence probability `(1/2)^n`
  whatever it is, so its log loss is `n log 2`. That is exactly the loss of a fair coin
  (`narrator_eq_coin`) and exactly the `log |Ω|` bound of `Predict.uniform_regret` (`narrator_card`):
  the bound is attained, and the class has learned nothing.
* **Choosing a test after looking.** `holdout_union`: if each of `K` tests has false-positive
  probability `≤ α`, rejecting when any of them rejects has false-positive probability `≤ K α`.
  `holdout_tight`: with disjoint rejection regions this is an equality, so the factor `K` cannot be
  improved in general. A single test fixed in advance keeps `α`.
* **Sham controls.** `sham_cancel`: if every unit's outcome carries an additive placebo term, the
  treated-minus-sham difference recovers the effect exactly. `no_sham_bias`: the
  treated-minus-untreated difference is off by the mean placebo term.

All of these are about models. None is a claim about a real study.
-/

namespace OWRV.Witness

noncomputable section

open Finset Real MeasureTheory

/-! ## The narrator -/

/-- Uniform mixture over all `2^n` deterministic narrators, evaluated on the observed sequence `x`. -/
def narratorMix (n : ℕ) (x : Fin n → Bool) : ℝ :=
  ∑ ω : Fin n → Bool, (1 / (2 : ℝ) ^ n) * (if ω = x then 1 else 0)

theorem narrator_mix (n : ℕ) (x : Fin n → Bool) : narratorMix n x = (1 / 2 : ℝ) ^ n := by
  simp [narratorMix, div_pow]

/-- **The narrator's loss is `n log 2`, whatever was observed.** -/
theorem narrator_regret (n : ℕ) (x : Fin n → Bool) :
    -Real.log (narratorMix n x) = n * Real.log 2 := by
  rw [narrator_mix, Real.log_pow, one_div, Real.log_inv]
  ring

/-- A fair coin gives every sequence the same probability as the narrator mixture. -/
theorem narrator_eq_coin (n : ℕ) (x : Fin n → Bool) :
    narratorMix n x = ∏ _i : Fin n, (1 / 2 : ℝ) := by
  rw [narrator_mix, prod_const, card_univ, Fintype.card_fin]

/-- The loss equals `log |Ω|` for this class: the `uniform_regret` bound is attained. -/
theorem narrator_card (n : ℕ) (x : Fin n → Bool) :
    -Real.log (narratorMix n x) = Real.log (Fintype.card (Fin n → Bool)) := by
  rw [narrator_regret, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Real.log_pow]
  norm_num

/-! ## Choosing among `K` tests after looking -/

variable {X : Type*} [MeasurableSpace X]

/-- **Union bound.** Rejecting when any of `K` tests rejects. -/
theorem holdout_union (μ : Measure X) {K : ℕ} (E : Fin K → Set X) {α : ENNReal}
    (h : ∀ k, μ (E k) ≤ α) : μ (⋃ k, E k) ≤ K * α := by
  calc μ (⋃ k, E k) ≤ ∑ k, μ (E k) := measure_iUnion_fintype_le μ E
    _ ≤ ∑ _k : Fin K, α := sum_le_sum fun k _ => h k
    _ = K * α := by simp

/-- **The factor `K` is attained** when the rejection regions are disjoint. -/
theorem holdout_tight (μ : Measure X) {K : ℕ} (E : Fin K → Set X) {α : ENNReal}
    (hm : ∀ k, MeasurableSet (E k)) (hd : Pairwise (Function.onFun Disjoint E))
    (h : ∀ k, μ (E k) = α) : μ (⋃ k, E k) = K * α := by
  rw [measure_iUnion hd hm, tsum_fintype]
  simp [h]

/-! ## Sham controls -/

/-- Mean over `N` units. -/
def avg {N : ℕ} (y : Fin N → ℝ) : ℝ := (∑ i, y i) / N

/-- **Treated minus sham recovers the effect `τ`.** Each unit has a baseline `b i` and a placebo
term `q i` that both arms share. -/
theorem sham_cancel {N : ℕ} (hN : 0 < N) (b q : Fin N → ℝ) (τ : ℝ) :
    avg (fun i => b i + q i + τ) - avg (fun i => b i + q i) = τ := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold avg
  rw [← sub_div]
  simp only [← sum_sub_distrib, add_sub_cancel_left, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- **Without a sham the estimate is biased by the mean placebo term.** -/
theorem no_sham_bias {N : ℕ} (hN : 0 < N) (b q : Fin N → ℝ) (τ : ℝ) :
    avg (fun i => b i + q i + τ) - avg b = τ + avg q := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold avg
  rw [← sub_div, sum_add_distrib, sum_add_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end

end OWRV.Witness
