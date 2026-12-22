/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Architectures.FiveOrgan.WatcherSequential
import OpenWorldRecursiveViability.Resources.NoveltyTransition

/-!
# From detection to survival: one theorem for a demand change

`NoveltyTransition` takes the detection delay `w` as a parameter; `WatcherSequential` bounds the
expected delay of a sequential likelihood-ratio test and its false-alarm probability. This file
joins them. Two worlds: in the unchanged world the outcomes are i.i.d. `ν` and the demand is
the old one; in the changed world the outcomes are i.i.d. `μ` and the demand is the new one
(`upkeepSys η v X κ g p c`). The agent runs the test from running sum `0`, keeps its capacity and
answers with all of it until the first alarm (`NoveltyTransition.blind`), then plays in the new
world's kernel.

* `miss_le_steps`: **Markov.** `W · P_μ(no alarm within W) ≤ E_μ[min(τ, W)]`. An expected-delay
  bound alone does not give a high-probability bound; this step supplies one.
* `detect_within`: `P_μ(alarm within W) ≥ 1 − (L + M)/(KL(μ‖ν) · W)`.
* `detect_imp`: on every outcome sequence with an alarm within `W`, acting at the *first* alarm
  survives, if a delay of `W` is survivable (`Survives W s₀`, characterised in
  `NoveltyTransition`; earlier detection never hurts, `survives_mono`).
* `detect_survive`: **changed world.** `P_μ(first alarm at some n ≤ W and Survives n s₀)
  ≥ 1 − (L + M)/(KL · W)`.
* `quiet_bound`: **unchanged world.** `P_ν(no alarm within H) ≥ 1 − e^{−L}` (Ville).
* `two_world_survive`: with `L = log(1/α)`, prior weight `q₁` on the change, and the old state in
  the old world's kernel, the probability of surviving is at least
  `1 − α − (log(1/α) + M)/(KL · W)`.

Scope, stated plainly. (1) Two worlds, one change, and the test starts when the change happens
(a hypothesis test, not a change-point detector started earlier; a test run through a long
unchanged stretch can drift far below the threshold, which this bound does not cover).
(2) A false alarm is counted as a failure, conservatively. (3) The tail bound is Markov's and so
decays only like `1/W`; an exponential (Chernoff-type) tail is not proved. (4) Outcomes are i.i.d.
from a finite alphabet with `μ, ν > 0`; `M` bounds one step's evidence. (5) The blind policy is
the one fixed in `NoveltyTransition`, not shown optimal. Statements about the model.
-/

namespace OWRV.DetectSurvive

open Finset Real OWRV.WatcherKL OWRV.WatcherSequential OWRV.NoveltyTransition
  OWRV.UpkeepConvex OWRV.RecursiveViability

attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [Fintype Ω]

/-- Probability under i.i.d. `r` of an event on `k` outcomes. -/
noncomputable def prob (r : Ω → ℝ) {k : ℕ} (E : (Fin k → Ω) → Prop) : ℝ :=
  ∑ x : Fin k → Ω, (∏ i, r (x i)) * (if E x then 1 else 0)

omit [Fintype Ω] in
theorem weight_nonneg {r : Ω → ℝ} (hr : ∀ ω, 0 ≤ r ω) {k : ℕ} (x : Fin k → Ω) :
    0 ≤ ∏ i, r (x i) :=
  prod_nonneg fun i _ => hr (x i)

theorem prob_compl {r : Ω → ℝ} (hs : ∑ ω, r ω = 1) {k : ℕ} (E : (Fin k → Ω) → Prop) :
    prob r (fun x => ¬ E x) = 1 - prob r E := by
  unfold prob
  rw [eq_sub_iff_add_eq, ← sum_add_distrib]
  calc _ = ∑ x : Fin k → Ω, ∏ i, r (x i) :=
        sum_congr rfl fun x _ => by by_cases h : E x <;> simp [h]
    _ = 1 := mass_one hs k

theorem prob_mono {r : Ω → ℝ} (hr : ∀ ω, 0 ≤ r ω) {k : ℕ} {E F : (Fin k → Ω) → Prop}
    (h : ∀ x, E x → F x) : prob r E ≤ prob r F := by
  refine sum_le_sum fun x _ => ?_
  have hw := weight_nonneg hr x
  by_cases hE : E x
  · simp [hE, h x hE]
  · by_cases hF : F x <;> simp [hE, hF, hw]

omit [Fintype Ω] in
theorem count_nonneg (μ ν : Ω → ℝ) (L s : ℝ) {k : ℕ} (x : Fin k → Ω) :
    0 ≤ count μ ν L s x :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

omit [Fintype Ω] in
/-- Without an alarm the test runs the whole horizon. -/
theorem count_of_not_crossed {μ ν : Ω → ℝ} {L s : ℝ} {k : ℕ} (x : Fin k → Ω)
    (h : ¬ crossed μ ν L s x) : count μ ν L s x = k := by
  unfold crossed at h
  push Not at h
  unfold count
  have hall : ∀ n : Fin k, ∀ m ≤ (n : ℕ), psum μ ν s x m < L :=
    fun n m hm => h m (by have := n.2; omega)
  rw [sum_congr rfl fun n _ => ite_eq_left_of_eq_true _ _ (eq_true (hall n))]
  simp

/-- **Markov:** horizon × miss probability ≤ expected delay. -/
theorem miss_le_steps {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hsμ : ∑ ω, μ ω = 1) (L s : ℝ)
    (k : ℕ) : (k : ℝ) * prob μ (fun x : Fin k → Ω => ¬ crossed μ ν L s x) ≤ steps μ ν L k s := by
  rw [steps_eq hsμ, prob, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hw := weight_nonneg hμ x
  by_cases h : crossed μ ν L s x
  · simp only [h, not_true_eq_false, ite_false, mul_zero]
    exact mul_nonneg hw (count_nonneg _ _ _ _ _)
  · simp only [h, not_false_eq_true, ite_true, mul_one, count_of_not_crossed x h]
    exact le_of_eq (mul_comm _ _)

/-- **Detection within the horizon, with high probability.** -/
theorem detect_within {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hsμ : ∑ ω, μ ω = 1) {L M : ℝ}
    (hL : 0 < L) (hM : ∀ ω, ell μ ν ω ≤ M) (hM0 : 0 ≤ M) (hkl : 0 < kl μ ν) {W : ℕ}
    (hW : 0 < W) :
    1 - (L + M) / (kl μ ν * W) ≤ prob μ (fun x : Fin W → Ω => crossed μ ν L 0 x) := by
  have h1 := miss_le_steps (ν := ν) hμ hsμ L 0 W
  have h2 := delay_bound hμ hsμ hL hM hM0 W
  rw [prob_compl hsμ] at h1
  set P := prob μ (fun x : Fin W → Ω => crossed μ ν L 0 x)
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have h3 : (W : ℝ) * (1 - P) * kl μ ν ≤ L + M :=
    (mul_le_mul_of_nonneg_right h1 hkl.le).trans h2
  have h4 : 1 - P ≤ (L + M) / (kl μ ν * W) := by
    rw [le_div_iff₀ (mul_pos hkl hWr)]; linarith
  linarith

/-- The agent acts at the first alarm, which comes at some `n ≤ W`, and survives the
transition with delay `n`. -/
def DetectAndSurvive (μ ν : Ω → ℝ) (L η v X κ g p : ℝ) (c : ℝ → ℝ) (s₀ : ℝ × ℝ × ℝ) {W : ℕ}
    (x : Fin W → Ω) : Prop :=
  ∃ n ≤ W, L ≤ psum μ ν 0 x n ∧ (∀ m < n, psum μ ν 0 x m < L) ∧
    Survives η v X κ g p c n s₀

omit [Fintype Ω] in
/-- On every sequence with an alarm within `W`, acting at the first alarm survives. -/
theorem detect_imp {μ ν : Ω → ℝ} {L η v X κ g p : ℝ} {c : ℝ → ℝ} {s₀ : ℝ × ℝ × ℝ} {W : ℕ}
    (hS : Survives η v X κ g p c W s₀) {x : Fin W → Ω} (hx : crossed μ ν L 0 x) :
    DetectAndSurvive μ ν L η v X κ g p c s₀ x := by
  have hex : ∃ n, n ≤ W ∧ L ≤ psum μ ν 0 x n := by
    obtain ⟨n, hn, h⟩ := hx; exact ⟨n, hn, h⟩
  have hspec := Nat.find_spec hex
  refine ⟨Nat.find hex, hspec.1, hspec.2, fun m hm => ?_, survives_mono hspec.1 hS⟩
  have := Nat.find_min hex hm
  push Not at this
  exact this (by omega)

/-- **Changed world: detect and survive with high probability.** -/
theorem detect_survive {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hsμ : ∑ ω, μ ω = 1) {L M : ℝ}
    (hL : 0 < L) (hM : ∀ ω, ell μ ν ω ≤ M) (hM0 : 0 ≤ M) (hkl : 0 < kl μ ν)
    {η v X κ g p : ℝ} {c : ℝ → ℝ} {s₀ : ℝ × ℝ × ℝ} {W : ℕ} (hW : 0 < W)
    (hS : Survives η v X κ g p c W s₀) :
    1 - (L + M) / (kl μ ν * W) ≤
      prob μ (fun x : Fin W → Ω => DetectAndSurvive μ ν L η v X κ g p c s₀ x) :=
  (detect_within hμ hsμ hL hM hM0 hkl hW).trans (prob_mono hμ fun _ hx => detect_imp hS hx)

/-- **Unchanged world: no false alarm with high probability** (Ville). -/
theorem quiet_bound {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω)
    (hsμ : ∑ ω, μ ω = 1) (hsν : ∑ ω, ν ω = 1) (L : ℝ) (H : ℕ) :
    1 - exp (-L) ≤ prob ν (fun x : Fin H → Ω => ¬ crossed μ ν L 0 x) := by
  rw [prob_compl hsν]
  have h := false_alarm_seq hμ hν hsμ L H 0
  rw [alarmP_eq hsν, zero_sub] at h
  unfold prob
  linarith

/-- **Two worlds, one theorem.** Prior weight `q₁` on the change. In the changed world the agent
survives if it detects within `W` (and a delay of `W` is survivable); in the unchanged world it
survives if there is no false alarm within `H` and its state is in the old world's kernel. -/
theorem two_world_survive {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω)
    (hsμ : ∑ ω, μ ω = 1) (hsν : ∑ ω, ν ω = 1) {α M : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hM : ∀ ω, ell μ ν ω ≤ M) (hM0 : 0 ≤ M) (hkl : 0 < kl μ ν)
    {η v₀ v X κ g p : ℝ} {c : ℝ → ℝ} {s₀ : ℝ × ℝ × ℝ}
    (hold : s₀ ∈ Kern (upkeepSys η v₀ X κ g p c)) {W H : ℕ} (hW : 0 < W)
    (hS : Survives η v X κ g p c W s₀) {q₁ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) :
    1 - α - (log (1 / α) + M) / (kl μ ν * W) ≤
      q₁ * prob μ (fun x : Fin W → Ω => DetectAndSurvive μ ν (log (1 / α)) η v X κ g p c s₀ x) +
        (1 - q₁) * prob ν (fun x : Fin H → Ω =>
          ¬ crossed μ ν (log (1 / α)) 0 x ∧ s₀ ∈ Kern (upkeepSys η v₀ X κ g p c)) := by
  have hL : 0 < log (1 / α) :=
    log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hα0, hα1⟩)
  have hA := detect_survive (fun ω => (hμ ω).le) hsμ hL hM hM0 hkl hW hS
  have hB := quiet_bound hμ hν hsμ hsν (log (1 / α)) H
  have he : exp (-log (1 / α)) = α := by rw [one_div, log_inv, neg_neg, exp_log hα0]
  rw [he] at hB
  have hB' : 1 - α ≤ prob ν (fun x : Fin H → Ω =>
      ¬ crossed μ ν (log (1 / α)) 0 x ∧ s₀ ∈ Kern (upkeepSys η v₀ X κ g p c)) := by
    simpa only [hold, and_true] using hB
  set ε := (log (1 / α) + M) / (kl μ ν * W)
  have hε : 0 ≤ ε := div_nonneg (by linarith) (by positivity)
  set a := prob μ (fun x : Fin W → Ω => DetectAndSurvive μ ν (log (1 / α)) η v X κ g p c s₀ x)
  set b := prob ν (fun x : Fin H → Ω =>
      ¬ crossed μ ν (log (1 / α)) 0 x ∧ s₀ ∈ Kern (upkeepSys η v₀ X κ g p c))
  nlinarith [mul_le_mul_of_nonneg_left hA hq₁0,
    mul_le_mul_of_nonneg_left hB' (by linarith : (0 : ℝ) ≤ 1 - q₁),
    mul_nonneg hq₁0 hε, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - q₁) hα0.le]

end OWRV.DetectSurvive
