/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Prediction, identification and emergence (OWRV-5, private draft)

Three small results suggested by popular accounts of physics and AI, stated in the OWRV setting
(finite world class `Ω`, prior `pr`). All are classical; what is new is only their place next to the
survival results.

* **Prediction can hedge.** `mix_regret`: the Bayes mixture's cumulative log loss exceeds that of the
  true world by at most `log (1 / pr w)`, at every horizon. `uniform_regret`, `avg_regret`,
  `perplexity_ratio`: with a uniform prior the excess is `log |Ω|`, so per-symbol perplexity of the
  mixture is within a factor `|Ω| ^ (1/n)` of the true world's. `commit_regret_linear`: a predictor
  committed to the wrong world loses linearly (`n log 3` in the example). The same algebra
  (`mix_ge`) read with `p = 1 − hazard` says a *randomised* commitment loses at most a constant
  factor `pr w` of survival, never the horizon.
* **Identification has a floor.** `identify_card`, `identify_steps`: noiseless binary probes that
  identify the world need at least `⌈log₂ |Ω|⌉` steps, adaptive or not. `identify_cost`: if each
  probing step has hazard `≥ c₀`, survival through identification is at most
  `(1 − c₀) ^ ⌈log₂ |Ω|⌉`.
* **Sharp thresholds from smooth error.** A task of `k` steps, each failing with probability `e`,
  succeeds with `(1 − e) ^ k`. `chain_lower`, `chain_upper`: `1 − k e ≤ (1 − e) ^ k ≤ exp (−k e)`.
  `window_high`, `window_low`: success is `≥ 9/10` when `k e ≤ 1/10` and `≤ 1/20` when `k e ≥ 4`,
  for every `k`. A 40-fold change in per-step error turns failure into success however long the task.
-/

namespace OWRV.Predict

noncomputable section

open Finset Real

variable {Ω : Type*} [Fintype Ω]
set_option linter.unusedSectionVars false

/-- Probability world `ω` gives the first `n` observations (`p ω i` = probability of the `i`-th). -/
def seqProb (p : Ω → ℕ → ℝ) (ω : Ω) (n : ℕ) : ℝ := ∏ i ∈ range n, p ω i

/-- Probability the prior mixture gives the first `n` observations. -/
def mixProb (pr : Ω → ℝ) (p : Ω → ℕ → ℝ) (n : ℕ) : ℝ := ∑ ω, pr ω * seqProb p ω n

/-- Cumulative log loss of world `ω`'s predictions. -/
def logLoss (p : Ω → ℕ → ℝ) (ω : Ω) (n : ℕ) : ℝ := ∑ i ∈ range n, -Real.log (p ω i)

variable {pr : Ω → ℝ} {p : Ω → ℕ → ℝ}

lemma seqProb_pos (hp : ∀ ω i, 0 < p ω i) (ω : Ω) (n : ℕ) : 0 < seqProb p ω n :=
  prod_pos fun i _ => hp ω i

lemma logLoss_eq (hp : ∀ ω i, 0 < p ω i) (ω : Ω) (n : ℕ) :
    logLoss p ω n = -Real.log (seqProb p ω n) := by
  unfold logLoss seqProb
  rw [Real.log_prod (fun i _ => (hp ω i).ne'), sum_neg_distrib]

/-- The mixture gives every world at least its prior share. -/
lemma mix_ge (hpr : ∀ ω, 0 ≤ pr ω) (hp : ∀ ω i, 0 < p ω i) (w : Ω) (n : ℕ) :
    pr w * seqProb p w n ≤ mixProb pr p n :=
  single_le_sum (f := fun ω => pr ω * seqProb p ω n)
    (fun ω _ => mul_nonneg (hpr ω) (seqProb_pos hp ω n).le) (mem_univ w)

/-- **Horizon-free regret.** -/
theorem mix_regret (hpr : ∀ ω, 0 ≤ pr ω) (hp : ∀ ω i, 0 < p ω i) (w : Ω) (hw : 0 < pr w)
    (n : ℕ) : -Real.log (mixProb pr p n) ≤ logLoss p w n + Real.log (1 / pr w) := by
  have hs := seqProb_pos hp w n
  have h := Real.log_le_log (mul_pos hw hs) (mix_ge hpr hp w n)
  rw [Real.log_mul hw.ne' hs.ne'] at h
  rw [logLoss_eq hp, one_div, Real.log_inv]
  linarith

theorem uniform_regret [Nonempty Ω] (hp : ∀ ω i, 0 < p ω i) (w : Ω) (n : ℕ) :
    -Real.log (mixProb (fun _ => 1 / (Fintype.card Ω : ℝ)) p n)
      ≤ logLoss p w n + Real.log (Fintype.card Ω) := by
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h := mix_regret (pr := fun _ => 1 / (Fintype.card Ω : ℝ)) (fun _ => by positivity) hp w
    (by positivity) n
  rwa [one_div_one_div] at h

theorem avg_regret [Nonempty Ω] (hp : ∀ ω i, 0 < p ω i) (w : Ω) {n : ℕ} (hn : 0 < n) :
    -Real.log (mixProb (fun _ => 1 / (Fintype.card Ω : ℝ)) p n) / n
      ≤ logLoss p w n / n + Real.log (Fintype.card Ω) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← add_div]
  exact div_le_div_of_nonneg_right (uniform_regret hp w n) hn'.le

/-- Perplexity (`exp` of average log loss) of the mixture is within `|Ω| ^ (1/n)` of the truth. -/
theorem perplexity_ratio [Nonempty Ω] (hp : ∀ ω i, 0 < p ω i) (w : Ω) {n : ℕ} (hn : 0 < n) :
    Real.exp (-Real.log (mixProb (fun _ => 1 / (Fintype.card Ω : ℝ)) p n) / n)
      ≤ Real.exp (logLoss p w n / n) * Real.exp (Real.log (Fintype.card Ω) / n) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (avg_regret hp w hn)

/-- Committing to the wrong world costs regret linear in the horizon: world `true` gives each
observed symbol probability `3/4`, world `false` gives it `1/4`. -/
theorem commit_regret_linear (n : ℕ) :
    logLoss (fun b (_ : ℕ) => if b then (3 / 4 : ℝ) else 1 / 4) false n
      - logLoss (fun b (_ : ℕ) => if b then (3 / 4 : ℝ) else 1 / 4) true n = n * Real.log 3 := by
  have h34 : Real.log (3 / 4) = Real.log 3 - Real.log 4 := Real.log_div (by norm_num) (by norm_num)
  have h14 : Real.log (1 / 4) = -Real.log 4 := by rw [one_div, Real.log_inv]
  simp only [logLoss, Bool.false_eq_true, ↓reduceIte, sum_const, card_range, nsmul_eq_mul, h34, h14]
  ring

/-! ## Identification has a floor -/

/-- Any rule that identifies the world from `T` binary outcomes (adaptive or not: the outcome
sequence is a function of the world) needs `|Ω| ≤ 2 ^ T`. -/
theorem identify_card {T : ℕ} (f : Ω → Fin T → Bool) (hf : Function.Injective f) :
    Fintype.card Ω ≤ 2 ^ T := by
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

theorem identify_steps {T : ℕ} (f : Ω → Fin T → Bool) (hf : Function.Injective f) :
    Nat.clog 2 (Fintype.card Ω) ≤ T :=
  Nat.clog_le_of_le_pow (identify_card f hf)

theorem probe_survival {T : ℕ} {ℓ : ℕ → ℝ} {c₀ : ℝ} (h0 : ∀ i, c₀ ≤ ℓ i) (h1 : ∀ i, ℓ i ≤ 1) :
    ∏ i ∈ range T, (1 - ℓ i) ≤ (1 - c₀) ^ T := by
  calc ∏ i ∈ range T, (1 - ℓ i) ≤ ∏ _i ∈ range T, (1 - c₀) :=
        Finset.prod_le_prod₀ (fun i _ => sub_nonneg.mpr (h1 i)) (fun i _ => by linarith [h0 i])
    _ = (1 - c₀) ^ T := by simp

/-- **The price of identification.** -/
theorem identify_cost {T : ℕ} (f : Ω → Fin T → Bool) (hf : Function.Injective f) {ℓ : ℕ → ℝ}
    {c₀ : ℝ} (hc0 : 0 ≤ c₀) (h0 : ∀ i, c₀ ≤ ℓ i) (h1 : ∀ i, ℓ i ≤ 1) :
    ∏ i ∈ range T, (1 - ℓ i) ≤ (1 - c₀) ^ Nat.clog 2 (Fintype.card Ω) :=
  (probe_survival h0 h1).trans
    (pow_le_pow_of_le_one (by linarith [h0 0, h1 0]) (by linarith) (identify_steps f hf))

/-! ## Sharp thresholds from smooth error -/

theorem chain_lower {e : ℝ} (h1 : e ≤ 1) (k : ℕ) : 1 - k * e ≤ (1 - e) ^ k := by
  have h := one_add_mul_le_pow (a := -e) (by linarith) k
  simpa [sub_eq_add_neg, mul_neg] using h

theorem chain_upper {e : ℝ} (h1 : e ≤ 1) (k : ℕ) : (1 - e) ^ k ≤ Real.exp (-(k * e)) := by
  have hb : 1 - e ≤ Real.exp (-e) := by linarith [Real.add_one_le_exp (-e)]
  calc (1 - e) ^ k ≤ Real.exp (-e) ^ k := pow_le_pow_left₀ (by linarith) hb k
    _ = Real.exp (-(k * e)) := by rw [← Real.exp_nat_mul, mul_neg]

theorem window_high {e : ℝ} (h1 : e ≤ 1) {k : ℕ} (hk : (k : ℝ) * e ≤ 1 / 10) :
    9 / 10 ≤ (1 - e) ^ k := by
  linarith [chain_lower h1 k]

theorem window_low {e : ℝ} (h1 : e ≤ 1) {k : ℕ} (hk : 4 ≤ (k : ℝ) * e) :
    (1 - e) ^ k ≤ 1 / 20 := by
  have h4 : Real.exp (-(k * e)) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
  have he : (20 : ℝ) ≤ Real.exp 4 := by
    have hx : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [hx]
    calc (20 : ℝ) ≤ 2.7 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h27 4
  have hinv : Real.exp (-4) ≤ 1 / 20 := by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) he
  linarith [chain_upper h1 k]

end

end OWRV.Predict
