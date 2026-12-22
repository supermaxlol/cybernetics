/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.DetectSurvive

/-!
# An exponential tail for the detection delay

`DetectSurvive.detect_within` bounds the miss probability by Markov's inequality, which decays
only like `1/W`. Here a Chernoff bound at exponent `1/2` gives an exponential tail. With
`BC(μ, ν) = ∑ μ · e^{−ℓ/2} = ∑ √(μ ν)` (the Bhattacharyya coefficient):

* `exp_tail`: `P_μ(no alarm within W) ≤ e^{L/2} · BC^W`. (No alarm within `W` forces the
  running sum at `W` below `L`; then `1 ≤ e^{(L − S_W)/2}` and the expectation factorises.)
* `bc_le_one`, `bc_lt_one`: `BC ≤ 1`, and `BC < 1` as soon as `μ ≠ ν` (AM–GM per outcome).
* `tail_rate`: `BC^W ≤ e^{−W (1 − BC)}`, an explicit exponential rate.
* `detect_survive_exp`, `two_world_exp`: the `DetectSurvive` theorems with
  `ε = e^{L/2} BC^W`; with `L = log(1/α)`, survival `≥ 1 − α − α^{−1/2} BC^W`.

Same scope as `DetectSurvive` (two worlds, test started at the change, false alarm counted as
failure, i.i.d. finite alphabet). Statements about the model.
-/

namespace OWRV.ExpTail

open Finset Real OWRV.WatcherKL OWRV.WatcherSequential OWRV.NoveltyTransition
  OWRV.DetectSurvive OWRV.UpkeepConvex OWRV.RecursiveViability

attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [Fintype Ω]

/-- The Chernoff constant at exponent `1/2`: `∑ μ e^{−ℓ/2} = ∑ √(μ ν)`. -/
noncomputable def bc (μ ν : Ω → ℝ) : ℝ := ∑ ω, μ ω * exp (-(ell μ ν ω) / 2)

theorem bc_nonneg {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) : 0 ≤ bc μ ν :=
  sum_nonneg fun ω _ => mul_nonneg (hμ ω) (exp_pos _).le

/-- Products over `k` i.i.d. outcomes factorise. -/
theorem pow_sum {f : Ω → ℝ} : ∀ k : ℕ, ∑ y : Fin k → Ω, ∏ i, f (y i) = (∑ ω, f ω) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [split_sum]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [← mul_sum, ih]
    rw [← sum_mul, pow_succ, mul_comm]

omit [Fintype Ω] in
theorem psum_full (μ ν : Ω → ℝ) {k : ℕ} (x : Fin k → Ω) :
    psum μ ν 0 x k = ∑ i, ell μ ν (x i) := by
  simp [psum]

omit [Fintype Ω] in
/-- Without an alarm, the Chernoff weight is at least one. -/
theorem tail_point {μ ν : Ω → ℝ} {L : ℝ} {k : ℕ} {x : Fin k → Ω} (h : ¬ crossed μ ν L 0 x) :
    1 ≤ exp (L / 2) * ∏ i, exp (-(ell μ ν (x i)) / 2) := by
  have hlt : psum μ ν 0 x k < L := by
    by_contra h'
    push Not at h'
    exact h ⟨k, le_rfl, h'⟩
  rw [psum_full] at hlt
  rw [← exp_sum, ← exp_add]
  apply one_le_exp
  have : ∑ i, -(ell μ ν (x i)) / 2 = -(∑ i, ell μ ν (x i)) / 2 := by
    rw [← sum_neg_distrib, sum_div]
  rw [this]
  linarith

/-- **Exponential tail:** `P_μ(no alarm within W) ≤ e^{L/2} BC^W`. -/
theorem exp_tail {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (L : ℝ) (W : ℕ) :
    prob μ (fun x : Fin W → Ω => ¬ crossed μ ν L 0 x) ≤ exp (L / 2) * bc μ ν ^ W := by
  unfold prob bc
  rw [← pow_sum (f := fun ω => μ ω * exp (-(ell μ ν ω) / 2)) W, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hw := weight_nonneg hμ x
  have hE : 0 ≤ ∏ i, exp (-(ell μ ν (x i)) / 2) := prod_nonneg fun i _ => (exp_pos _).le
  rw [prod_mul_distrib]
  split_ifs with h
  · have h' : ¬ crossed μ ν L 0 x := h
    have := mul_le_mul_of_nonneg_left (tail_point h') hw
    have e : (∏ i, μ (x i)) * (exp (L / 2) * ∏ i, exp (-(ell μ ν (x i)) / 2)) =
        exp (L / 2) * ((∏ i, μ (x i)) * ∏ i, exp (-(ell μ ν (x i)) / 2)) := by ring
    linarith
  · rw [mul_zero]
    exact mul_nonneg (exp_pos _).le (mul_nonneg hw hE)

/-- One outcome: `a e^{−log(a/b)/2} = √(ab) ≤ (a+b)/2`, strictly if `a ≠ b`. -/
theorem bc_term {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * exp (-(log (a / b)) / 2) ≤ (a + b) / 2 ∧
      (a ≠ b → a * exp (-(log (a / b)) / 2) < (a + b) / 2) := by
  set t := exp (-(log (a / b)) / 2) with ht_def
  have htt : t * t = b / a := by
    rw [ht_def, ← exp_add, show -(log (a / b)) / 2 + -(log (a / b)) / 2 = log (b / a) by
      rw [show b / a = (a / b)⁻¹ from (inv_div a b).symm, log_inv]; ring, exp_log (div_pos hb ha)]
  have key : a * t * t = b := by rw [mul_assoc, htt]; field_simp
  refine ⟨by nlinarith [mul_nonneg ha.le (sq_nonneg (t - 1))], fun hab => ?_⟩
  have h1 : t - 1 ≠ 0 := by
    intro h
    apply hab
    have : t = 1 := by linarith
    rw [this] at key
    linarith
  have h2 : 0 < (t - 1) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h1))
  nlinarith [mul_pos ha h2]

theorem bc_le_one {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω)
    (hsμ : ∑ ω, μ ω = 1) (hsν : ∑ ω, ν ω = 1) : bc μ ν ≤ 1 := by
  unfold bc
  have : ∑ ω, μ ω * exp (-(ell μ ν ω) / 2) ≤ ∑ ω, (μ ω + ν ω) / 2 :=
    sum_le_sum fun ω _ => (bc_term (hμ ω) (hν ω)).1
  rw [← sum_div, sum_add_distrib, hsμ, hsν] at this
  linarith

/-- **Distinct laws give `BC < 1`**, hence an exponential tail. -/
theorem bc_lt_one {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω)
    (hsμ : ∑ ω, μ ω = 1) (hsν : ∑ ω, ν ω = 1) (hne : ∃ ω, μ ω ≠ ν ω) : bc μ ν < 1 := by
  obtain ⟨ω₀, h0⟩ := hne
  unfold bc
  have : ∑ ω, μ ω * exp (-(ell μ ν ω) / 2) < ∑ ω, (μ ω + ν ω) / 2 :=
    sum_lt_sum (fun ω _ => (bc_term (hμ ω) (hν ω)).1)
      ⟨ω₀, mem_univ _, (bc_term (hμ ω₀) (hν ω₀)).2 h0⟩
  rw [← sum_div, sum_add_distrib, hsμ, hsν] at this
  linarith

/-- **Explicit rate:** `b^W ≤ e^{−W(1−b)}`. -/
theorem tail_rate {b : ℝ} (hb : 0 ≤ b) (W : ℕ) : b ^ W ≤ exp (-(W * (1 - b))) := by
  have h1 : b ≤ exp (b - 1) := by linarith [add_one_le_exp (b - 1)]
  calc b ^ W ≤ exp (b - 1) ^ W := pow_le_pow_left₀ hb h1 W
    _ = exp (-(W * (1 - b))) := by rw [← exp_nat_mul]; congr 1; ring

theorem detect_exp {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hsμ : ∑ ω, μ ω = 1) (L : ℝ) (W : ℕ) :
    1 - exp (L / 2) * bc μ ν ^ W ≤ prob μ (fun x : Fin W → Ω => crossed μ ν L 0 x) := by
  have h := exp_tail (ν := ν) hμ L W
  rw [prob_compl hsμ] at h
  linarith

/-- **Changed world, exponential tail.** -/
theorem detect_survive_exp {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hsμ : ∑ ω, μ ω = 1) (L : ℝ)
    {η v X κ g p : ℝ} {c : ℝ → ℝ} {s₀ : ℝ × ℝ × ℝ} {W : ℕ}
    (hS : Survives η v X κ g p c W s₀) :
    1 - exp (L / 2) * bc μ ν ^ W ≤
      prob μ (fun x : Fin W → Ω => DetectAndSurvive μ ν L η v X κ g p c s₀ x) :=
  (detect_exp hμ hsμ L W).trans (prob_mono hμ fun _ hx => detect_imp hS hx)

/-- **Two worlds, exponential tail:** survival `≥ 1 − α − e^{log(1/α)/2} BC^W`. -/
theorem two_world_exp {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω)
    (hsμ : ∑ ω, μ ω = 1) (hsν : ∑ ω, ν ω = 1) {α : ℝ} (hα0 : 0 < α)
    {η v₀ v X κ g p : ℝ} {c : ℝ → ℝ} {s₀ : ℝ × ℝ × ℝ}
    (hold : s₀ ∈ Kern (upkeepSys η v₀ X κ g p c)) {W H : ℕ}
    (hS : Survives η v X κ g p c W s₀) {q₁ : ℝ} (hq0 : 0 ≤ q₁) (hq1 : q₁ ≤ 1) :
    1 - α - exp (log (1 / α) / 2) * bc μ ν ^ W ≤
      q₁ * prob μ (fun x : Fin W → Ω => DetectAndSurvive μ ν (log (1 / α)) η v X κ g p c s₀ x) +
        (1 - q₁) * prob ν (fun x : Fin H → Ω =>
          ¬ crossed μ ν (log (1 / α)) 0 x ∧ s₀ ∈ Kern (upkeepSys η v₀ X κ g p c)) := by
  have hA := detect_survive_exp (ν := ν) (fun ω => (hμ ω).le) hsμ (log (1 / α)) hS
  have hB := quiet_bound hμ hν hsμ hsν (log (1 / α)) H
  have he : exp (-log (1 / α)) = α := by rw [one_div, log_inv, neg_neg, exp_log hα0]
  rw [he] at hB
  have hB' : 1 - α ≤ prob ν (fun x : Fin H → Ω =>
      ¬ crossed μ ν (log (1 / α)) 0 x ∧ s₀ ∈ Kern (upkeepSys η v₀ X κ g p c)) := by
    simpa only [hold, and_true] using hB
  set ε := exp (log (1 / α) / 2) * bc μ ν ^ W
  have hε : 0 ≤ ε := mul_nonneg (exp_pos _).le (pow_nonneg (bc_nonneg fun ω => (hμ ω).le) _)
  set a := prob μ (fun x : Fin W → Ω => DetectAndSurvive μ ν (log (1 / α)) η v X κ g p c s₀ x)
  set b := prob ν (fun x : Fin H → Ω =>
      ¬ crossed μ ν (log (1 / α)) 0 x ∧ s₀ ∈ Kern (upkeepSys η v₀ X κ g p c))
  nlinarith [mul_le_mul_of_nonneg_left hA hq0,
    mul_le_mul_of_nonneg_left hB' (by linarith : (0 : ℝ) ≤ 1 - q₁),
    mul_nonneg hq0 hε, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - q₁) hα0.le]

end OWRV.ExpTail
