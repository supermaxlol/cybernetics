/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.World.Predict
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The price of not knowing (OWRV-6b)

`log |Ω|` turns up in three separate places in the library. This module proves the first and then
puts all three in one statement.

* `entropy_le_log_card`: a prior on `Ω` has Shannon entropy at most `log |Ω|` (Gibbs, from
  `log x ≤ x − 1`), and `entropy_uniform`: the uniform prior attains it.
* `price_of_not_knowing`: for a finite nonempty world class,
  1. no prior has more than `log |Ω|` nats of uncertainty, and the uniform one has exactly that;
  2. the uniform mixture predicts any sequence with at most `log |Ω|` more log loss than the true
     world (`Predict.uniform_regret`);
  3. noiseless binary identification needs at least `⌈log₂ |Ω|⌉` probes (`Predict.identify_steps`),
     and that many suffice.

These are three readings of one quantity: the size of the world class, in logarithmic units. The
statement is about models, not about real systems.
-/

namespace OWRV.MaxEntropy

noncomputable section

open Finset Real

variable {Ω : Type*} [Fintype Ω]

/-- Shannon entropy of a prior, in nats. -/
def entropy (p : Ω → ℝ) : ℝ := ∑ ω, negMulLog (p ω)

lemma negMulLog_le_aux {n x : ℝ} (hn : 0 < n) (hx : 0 ≤ x) :
    negMulLog x ≤ x * Real.log n + (1 / n - x) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp; positivity
  · have hy : 0 < 1 / (n * x) := by positivity
    have h := Real.log_le_sub_one_of_pos hy
    rw [one_div, Real.log_inv, Real.log_mul hn.ne' hx.ne'] at h
    have e : x * (n * x)⁻¹ = 1 / n := by field_simp
    have h2 := mul_le_mul_of_nonneg_left h hx.le
    rw [mul_sub, e, mul_one, mul_neg, mul_add] at h2
    rw [negMulLog]
    linarith

/-- **Gibbs: entropy is at most `log |Ω|`.** -/
theorem entropy_le_log_card [Nonempty Ω] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1) :
    entropy p ≤ Real.log (Fintype.card Ω) := by
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  calc entropy p ≤ ∑ ω, (p ω * Real.log (Fintype.card Ω) + (1 / (Fintype.card Ω : ℝ) - p ω)) :=
        sum_le_sum fun ω _ => negMulLog_le_aux hn (hp ω)
    _ = Real.log (Fintype.card Ω) := by
        rw [sum_add_distrib, ← sum_mul, h1, sum_sub_distrib, h1, sum_const, card_univ,
          nsmul_eq_mul]
        field_simp
        ring

/-- **The uniform prior attains it.** -/
theorem entropy_uniform [Nonempty Ω] :
    entropy (fun _ : Ω => 1 / (Fintype.card Ω : ℝ)) = Real.log (Fintype.card Ω) := by
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  unfold entropy
  rw [sum_const, card_univ, nsmul_eq_mul, negMulLog, one_div, Real.log_inv]
  field_simp

/-- **The price of not knowing.** Three readings of `log |Ω|`. -/
theorem price_of_not_knowing [Nonempty Ω] :
    (IsGreatest {H | ∃ p : Ω → ℝ, (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1 ∧ H = entropy p}
        (Real.log (Fintype.card Ω))) ∧
    (∀ (q : Ω → ℕ → ℝ), (∀ ω i, 0 < q ω i) → ∀ w n,
        -Real.log (OWRV.Predict.mixProb (fun _ => 1 / (Fintype.card Ω : ℝ)) q n)
          ≤ OWRV.Predict.logLoss q w n + Real.log (Fintype.card Ω)) ∧
    (∀ T (f : Ω → Fin T → Bool), Function.Injective f → Nat.clog 2 (Fintype.card Ω) ≤ T) ∧
    (∃ f : Ω → Fin (Nat.clog 2 (Fintype.card Ω)) → Bool, Function.Injective f) := by
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  refine ⟨⟨⟨_, fun _ => by positivity, ?_, entropy_uniform.symm⟩, ?_⟩,
    fun q hq w n => OWRV.Predict.uniform_regret hq w n,
    fun T f hf => OWRV.Predict.identify_steps f hf, ?_⟩
  · rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
  · rintro H ⟨p, hp, h1, rfl⟩
    exact entropy_le_log_card hp h1
  · have hc : Fintype.card Ω ≤ Fintype.card (Fin (Nat.clog 2 (Fintype.card Ω)) → Bool) := by
      simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
        Nat.le_pow_clog (by norm_num : 1 < 2) (Fintype.card Ω)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    exact ⟨e, e.injective⟩

end

end OWRV.MaxEntropy
