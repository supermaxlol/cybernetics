/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.AdaptiveSense

/-!
# Observation-adaptive sensing: randomized lower bound and strict separation from fixed periods

`AdaptiveSense` kept the sensing period `q + 1` fixed and proved its policy lower bound only for
deterministic switching rules with no sensing choice. Here we remove both restrictions and prove
that observation-adaptive sensing strictly beats every fixed sensing period.

## 1. Randomized adaptive sensing-and-switching lower bound

A `RandPolicy Ω` sees the full history `h : List (Option Ω)` of past observations (`some ω`) and
non-sensing steps (`none`). At each step it chooses both a switching probability `switch h ∈ [0, 1]`
and, while its sensing budget `k` is positive, a sensing probability `sense h ∈ [0, 1]`.

* `rand_lower_w`, `rand_sense_lower`: under any history-dependent laws `μ, ν` with per-step
  Bhattacharyya coefficient at least `ρ ∈ [0, 1]`, every randomized adaptive policy allowed at most
  `k` observations satisfies `P_μ(switch) + P_ν(no switch) ≥ ρ^(2k) / 2`, for every horizon `H`.
* `two_world_rand_lower`, `two_world_rand_max`: even after an arbitrary quiet period of `T_q` steps
  with unlimited sensing, if the policy has at most `k` post-change observations before a deadline,
  its total failure across World 0 (no change) and World 1 (change at `T_q`) is at least `ρ^(2k)/2`,
  so its worst-case failure is at least `ρ^(2k)/4`.

So adaptive sensing cannot evade the information-theoretic floor for a fixed number `k` of
post-change observations. It wins by **reallocating sensing from quiet periods to post-change
periods**, achieving a larger `k` on the same quiet-period budget.

## 2. Observation-adaptive two-stage sensing (patrol + burst verification)

The agent patrols slowly (sensing once every `q + 1` steps, gaining net reserve `g > 0` per patrol
block). Whenever a patrol observation falls in an alert set `E`, it switches to fast burst sensing
(every step, costing `L > 0` net reserve per step) for up to `m` verification steps, immediately
aborting back to patrol on any observation outside `E`, and firing the capacity-switch alarm if all
`m` burst steps fall in `E`.

* `burst_bound`, `patrol_bound`: using a two-mode exponential supermartingale
  `V(patrol, r) = α^((r - B)/u)`, `V(burst, r) = c · α^((r - B)/u)`, under any history-dependent
  `μ` with `μ h E ≤ p`:
  - **anytime solvency** (`solvency_anytime`): `P_μ(reserve ever drops below B in T cycles) ≤ α^((r₀ - B)/u)`
    for **every** horizon `T`, independent of `T`;
  - **joint two-stage bound** (`two_stage_world1`): total probability of bankruptcy, false alarm in
    `T` quiet cycles, or missing confirmation after the change is at most
    `α^((r₀ - B)/u) + T · p^(m+1) + (m + 1) · q_miss`.
* `two_stage_physical`: links the reserve barrier and total blind steps `q + 1 + m` directly to the
  real physical state `(e, r)` of `AdaptiveSense.stepS` at every quiet, blind and post-switch step.

## 3. Strict separation over all fixed sensing periods

On one concrete model (`sepP`, `sepMu`, `sepNu`, starting from `(0, 9)`):
* fixed preparation `k = 1` goes bankrupt (`sep_fixed_high_fails`);
* never switching `k = 0` overflows `X = 29` (`sep_never_switch_fails`);
* every fixed sensing period `q` with `q + 1 < 10` goes bankrupt deterministically
  (`sep_dense_period_fails`);
* every fixed sensing period `q` with `10 ≤ q + 1` overflows `X = 29` by the 3rd blind block, so
  every randomized history-dependent switching rule has worst-case failure at least `1/64`
  (`sep_sparse_period_fails`);
* the two-stage adaptive sensing policy (`q = 18`, `m = 10`, `T = 1000` quiet patrol cycles) keeps
  every intermediate physical state safe and achieves failure at most `1/256` in both World 0 and
  World 1 (`sep_adaptive_succeeds`, `adaptive_beats_all_fixed`).

Not covered: the two-stage policy's false-alarm term `T · p^(m+1)` grows linearly with `T` for fixed
`m` (it is anytime in solvency, not in false alarms); the change is aligned to the start of a patrol
cycle; the separation is for one change between two worlds. Statements about the model.
-/

namespace OWRV.TwoStageSense

open Finset Real OWRV.AdaptiveSense OWRV.Integrated

/-! ### 1. Randomized adaptive sensing-and-switching lower bound -/

section RandLower

variable {Ω : Type*} [Fintype Ω]

/-- A randomized adaptive policy choosing both switching probability and sensing probability
from the full history of observations (`some ω`) and non-sensing steps (`none`). -/
structure RandPolicy (Ω : Type*) where
  switch : List (Option Ω) → ℝ
  sense : List (Option Ω) → ℝ

/-- A policy is valid if its switching and sensing probabilities lie in `[0, 1]`. -/
def ValidPolicy (pol : RandPolicy Ω) : Prop :=
  (∀ h, 0 ≤ pol.switch h ∧ pol.switch h ≤ 1) ∧ (∀ h, 0 ≤ pol.sense h ∧ pol.sense h ≤ 1)

/-- Extract the actual observation history seen by the environment laws. -/
def obsOf (h : List (Option Ω)) : List Ω := h.filterMap id

/-- Probability under `μ` that randomized adaptive policy `pol` switches within `H` steps,
using at most `k` observations. -/
noncomputable def rFireP (μ : List Ω → Ω → ℝ) (pol : RandPolicy Ω) :
    ℕ → ℕ → List (Option Ω) → ℝ
  | 0, _, h => pol.switch h
  | H + 1, k, h =>
    pol.switch h + (1 - pol.switch h) * match k with
      | 0 => rFireP μ pol H 0 (none :: h)
      | k' + 1 =>
        pol.sense h * (∑ ω, μ (obsOf h) ω * rFireP μ pol H k' (some ω :: h)) +
          (1 - pol.sense h) * rFireP μ pol H (k' + 1) (none :: h)

/-- Probability under `ν` that randomized adaptive policy `pol` does not switch within `H` steps,
using at most `k` observations. -/
noncomputable def rQuietP (ν : List Ω → Ω → ℝ) (pol : RandPolicy Ω) :
    ℕ → ℕ → List (Option Ω) → ℝ
  | 0, _, h => 1 - pol.switch h
  | H + 1, k, h =>
    (1 - pol.switch h) * match k with
      | 0 => rQuietP ν pol H 0 (none :: h)
      | k' + 1 =>
        pol.sense h * (∑ ω, ν (obsOf h) ω * rQuietP ν pol H k' (some ω :: h)) +
          (1 - pol.sense h) * rQuietP ν pol H (k' + 1) (none :: h)

/-- **Randomized adaptive lower bound (weighted):** any randomized policy choosing adaptively
when to sense (up to `k` senses) and when to switch satisfies
`p · P_μ(switch) + q · P_ν(no switch) ≥ ρ^(2k) · pq/(p+q)`, for every horizon `H`. -/
theorem rand_lower_w {μ ν : List Ω → Ω → ℝ} (hμ : ∀ h ω, 0 < μ h ω) (hν : ∀ h ω, 0 < ν h ω)
    (hμ1 : ∀ h, ∑ ω, μ h ω = 1) (hν1 : ∀ h, ∑ ω, ν h ω = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρ : ∀ h, ρ ≤ ∑ ω, sqrt (μ h ω * ν h ω)) {pol : RandPolicy Ω} (hpol : ValidPolicy pol) (H : ℕ) :
    ∀ (k : ℕ) (h : List (Option Ω)) (p q : ℝ), 0 < p → 0 < q →
      ρ ^ (2 * k) * (p * q / (p + q)) ≤ p * rFireP μ pol H k h + q * rQuietP ν pol H k h := by
  have hpow : ∀ n : ℕ, ρ ^ n ≤ 1 := fun n => pow_le_one₀ hρ0 hρ1
  have hpow0 : ∀ n : ℕ, 0 ≤ ρ ^ n := fun n => pow_nonneg hρ0 n
  induction H with
  | zero =>
    intro k h p q hp hq
    obtain ⟨hu0, hu1⟩ := hpol.1 h
    simp only [rFireP, rQuietP]
    have h1 := hm_le_left hp hq
    have h2 := hm_le_right hp hq
    have h3 : p * q / (p + q) ≤ p * pol.switch h + q * (1 - pol.switch h) := by nlinarith
    have hpq : 0 ≤ p * q / (p + q) := by positivity
    nlinarith [hpow (2 * k)]
  | succ H ih =>
    intro k h p q hp hq
    obtain ⟨hu0, hu1⟩ := hpol.1 h
    obtain ⟨hs0, hs1⟩ := hpol.2 h
    have h1 := hm_le_left hp hq
    have hpq : 0 ≤ p * q / (p + q) := by positivity
    have hbase : ρ ^ (2 * k) * (p * q / (p + q)) ≤ p :=
      (mul_le_of_le_one_left hpq (hpow (2 * k))).trans h1
    cases k with
    | zero =>
      simp only [rFireP, rQuietP, mul_zero, pow_zero, one_mul] at *
      have hsub := ih 0 (none :: h) p q hp hq
      simp only [mul_zero, pow_zero, one_mul] at hsub
      nlinarith
    | succ k' =>
      simp only [rFireP, rQuietP]
      have hnosense := ih (k' + 1) (none :: h) p q hp hq
      have hstep : ∀ ω, ρ ^ (2 * k') * (p * μ (obsOf h) ω * (q * ν (obsOf h) ω) /
          (p * μ (obsOf h) ω + q * ν (obsOf h) ω)) ≤
          p * μ (obsOf h) ω * rFireP μ pol H k' (some ω :: h) +
            q * ν (obsOf h) ω * rQuietP ν pol H k' (some ω :: h) :=
        fun ω => ih k' (some ω :: h) _ _ (mul_pos hp (hμ _ ω)) (mul_pos hq (hν _ ω))
      have hsum := sum_le_sum fun ω (_ : ω ∈ univ) => hstep ω
      rw [← mul_sum] at hsum
      have hg : ∀ ω ∈ (univ : Finset Ω), 0 < p * μ (obsOf h) ω + q * ν (obsOf h) ω :=
        fun ω _ => by have := hμ (obsOf h) ω; have := hν (obsOf h) ω; positivity
      have hsed := sq_sum_div_le_sum_sq_div univ
        (fun ω => sqrt (p * q) * sqrt (μ (obsOf h) ω * ν (obsOf h) ω)) hg
      have hf2 : ∀ ω, (sqrt (p * q) * sqrt (μ (obsOf h) ω * ν (obsOf h) ω)) ^ 2 /
          (p * μ (obsOf h) ω + q * ν (obsOf h) ω) =
          p * μ (obsOf h) ω * (q * ν (obsOf h) ω) / (p * μ (obsOf h) ω + q * ν (obsOf h) ω) := by
        intro ω
        rw [mul_pow, sq_sqrt (by positivity),
          sq_sqrt (by have := hμ (obsOf h) ω; have := hν (obsOf h) ω; positivity)]
        ring_nf
      simp only [hf2] at hsed
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, hμ1, hν1, mul_one, mul_one, mul_pow,
        sq_sqrt (by positivity)] at hsed
      have hbc : ρ ^ 2 ≤ (∑ ω, sqrt (μ (obsOf h) ω * ν (obsOf h) ω)) ^ 2 :=
        pow_le_pow_left₀ hρ0 (hρ (obsOf h)) 2
      have hkey : ρ ^ 2 * (p * q / (p + q)) ≤
          ∑ ω, p * μ (obsOf h) ω * (q * ν (obsOf h) ω) /
            (p * μ (obsOf h) ω + q * ν (obsOf h) ω) := by
        refine le_trans ?_ hsed
        rw [mul_div_assoc', div_le_div_iff_of_pos_right (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left hbc (by positivity : (0 : ℝ) ≤ p * q)]
      have hsense : ρ ^ (2 * (k' + 1)) * (p * q / (p + q)) ≤
          p * (∑ ω, μ (obsOf h) ω * rFireP μ pol H k' (some ω :: h)) +
            q * (∑ ω, ν (obsOf h) ω * rQuietP ν pol H k' (some ω :: h)) := by
        calc ρ ^ (2 * (k' + 1)) * (p * q / (p + q))
            = ρ ^ (2 * k') * (ρ ^ 2 * (p * q / (p + q))) := by ring
          _ ≤ ρ ^ (2 * k') * ∑ ω, p * μ (obsOf h) ω * (q * ν (obsOf h) ω) /
                (p * μ (obsOf h) ω + q * ν (obsOf h) ω) :=
              mul_le_mul_of_nonneg_left hkey (hpow0 _)
          _ ≤ _ := hsum
          _ = p * ∑ ω, μ (obsOf h) ω * rFireP μ pol H k' (some ω :: h) +
                q * ∑ ω, ν (obsOf h) ω * rQuietP ν pol H k' (some ω :: h) := by
              rw [sum_add_distrib, mul_sum, mul_sum]
              congr 1 <;> refine sum_congr rfl fun ω _ => ?_ <;> ring
      set SF := ∑ ω, μ (obsOf h) ω * rFireP μ pol H k' (some ω :: h)
      set SQ := ∑ ω, ν (obsOf h) ω * rQuietP ν pol H k' (some ω :: h)
      set NF := rFireP μ pol H (k' + 1) (none :: h)
      set NQ := rQuietP ν pol H (k' + 1) (none :: h)
      have hcomb : ρ ^ (2 * (k' + 1)) * (p * q / (p + q)) ≤
          p * (pol.sense h * SF + (1 - pol.sense h) * NF) +
            q * (pol.sense h * SQ + (1 - pol.sense h) * NQ) := by
        have : p * (pol.sense h * SF + (1 - pol.sense h) * NF) +
            q * (pol.sense h * SQ + (1 - pol.sense h) * NQ) =
            pol.sense h * (p * SF + q * SQ) + (1 - pol.sense h) * (p * NF + q * NQ) := by ring
        rw [this]
        nlinarith
      have hsplit : p * (pol.switch h + (1 - pol.switch h) * (pol.sense h * SF + (1 - pol.sense h) * NF)) +
          q * ((1 - pol.switch h) * (pol.sense h * SQ + (1 - pol.sense h) * NQ)) =
          pol.switch h * p + (1 - pol.switch h) *
            (p * (pol.sense h * SF + (1 - pol.sense h) * NF) +
              q * (pol.sense h * SQ + (1 - pol.sense h) * NQ)) := by ring
      rw [hsplit]
      nlinarith

/-- **Randomized adaptive sensing-and-switching lower bound:**
`P_μ(switch) + P_ν(no switch) ≥ ρ^(2k) / 2` for every randomized policy with at most `k` senses. -/
theorem rand_sense_lower {μ ν : List Ω → Ω → ℝ} (hμ : ∀ h ω, 0 < μ h ω) (hν : ∀ h ω, 0 < ν h ω)
    (hμ1 : ∀ h, ∑ ω, μ h ω = 1) (hν1 : ∀ h, ∑ ω, ν h ω = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρ : ∀ h, ρ ≤ ∑ ω, sqrt (μ h ω * ν h ω)) {pol : RandPolicy Ω} (hpol : ValidPolicy pol)
    (H k : ℕ) (h : List (Option Ω)) :
    ρ ^ (2 * k) / 2 ≤ rFireP μ pol H k h + rQuietP ν pol H k h := by
  have := rand_lower_w hμ hν hμ1 hν1 hρ0 hρ1 hρ hpol H k h 1 1 one_pos one_pos
  norm_num at this ⊢; linarith

/-- World 0 (no change): `T_q` quiet steps with unrestricted sensing under `μ`, then `H` more
steps under `μ` with at most `k` senses; any switch is a failure. -/
noncomputable def rWorld0 (μ : List Ω → Ω → ℝ) (pol : RandPolicy Ω) (H k : ℕ) :
    ℕ → List (Option Ω) → ℝ
  | 0, h => rFireP μ pol H k h
  | T + 1, h =>
    pol.switch h + (1 - pol.switch h) *
      (pol.sense h * (∑ ω, μ (obsOf h) ω * rWorld0 μ pol H k T (some ω :: h)) +
        (1 - pol.sense h) * rWorld0 μ pol H k T (none :: h))

/-- World 1 (change after `T_q` quiet steps): `T_q` quiet steps under `μ` (any early switch is a
failure), then `H` post-change steps under `ν` with at most `k` senses (not switching is a
failure). -/
noncomputable def rWorld1 (μ ν : List Ω → Ω → ℝ) (pol : RandPolicy Ω) (H k : ℕ) :
    ℕ → List (Option Ω) → ℝ
  | 0, h => rQuietP ν pol H k h
  | T + 1, h =>
    pol.switch h + (1 - pol.switch h) *
      (pol.sense h * (∑ ω, μ (obsOf h) ω * rWorld1 μ ν pol H k T (some ω :: h)) +
        (1 - pol.sense h) * rWorld1 μ ν pol H k T (none :: h))

/-- **Two-world lower bound after an arbitrary quiet period `T_q`:** even with unlimited sensing
before the change, any randomized adaptive policy allowed at most `k` post-change observations
satisfies `P_{World 0}(fail) + P_{World 1}(fail) ≥ ρ^(2k) / 2`. -/
theorem two_world_rand_lower {μ ν : List Ω → Ω → ℝ} (hμ : ∀ h ω, 0 < μ h ω) (hν : ∀ h ω, 0 < ν h ω)
    (hμ1 : ∀ h, ∑ ω, μ h ω = 1) (hν1 : ∀ h, ∑ ω, ν h ω = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρ : ∀ h, ρ ≤ ∑ ω, sqrt (μ h ω * ν h ω)) {pol : RandPolicy Ω} (hpol : ValidPolicy pol)
    (H k T_q : ℕ) :
    ∀ h : List (Option Ω), ρ ^ (2 * k) / 2 ≤ rWorld0 μ pol H k T_q h + rWorld1 μ ν pol H k T_q h := by
  have hle1 : ρ ^ (2 * k) / 2 ≤ 2 := by
    have : ρ ^ (2 * k) ≤ 1 := pow_le_one₀ hρ0 hρ1
    linarith
  induction T_q with
  | zero => exact fun h => rand_sense_lower hμ hν hμ1 hν1 hρ0 hρ1 hρ hpol H k h
  | succ T ih =>
    intro h
    obtain ⟨hu0, hu1⟩ := hpol.1 h
    obtain ⟨hs0, hs1⟩ := hpol.2 h
    have hsense : ρ ^ (2 * k) / 2 ≤
        (∑ ω, μ (obsOf h) ω * rWorld0 μ pol H k T (some ω :: h)) +
          (∑ ω, μ (obsOf h) ω * rWorld1 μ ν pol H k T (some ω :: h)) := by
      calc ρ ^ (2 * k) / 2 = ∑ ω, μ (obsOf h) ω * (ρ ^ (2 * k) / 2) := by
              rw [← sum_mul, hμ1, one_mul]
        _ ≤ ∑ ω, μ (obsOf h) ω * (rWorld0 μ pol H k T (some ω :: h) +
              rWorld1 μ ν pol H k T (some ω :: h)) :=
              sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ih _) (hμ _ ω).le
        _ = _ := by simp only [mul_add, sum_add_distrib]
    have hnosense := ih (none :: h)
    simp only [rWorld0, rWorld1]
    set S0 := ∑ ω, μ (obsOf h) ω * rWorld0 μ pol H k T (some ω :: h)
    set S1 := ∑ ω, μ (obsOf h) ω * rWorld1 μ ν pol H k T (some ω :: h)
    set N0 := rWorld0 μ pol H k T (none :: h)
    set N1 := rWorld1 μ ν pol H k T (none :: h)
    have hcomb : ρ ^ (2 * k) / 2 ≤
        (pol.sense h * S0 + (1 - pol.sense h) * N0) + (pol.sense h * S1 + (1 - pol.sense h) * N1) := by
      have : (pol.sense h * S0 + (1 - pol.sense h) * N0) + (pol.sense h * S1 + (1 - pol.sense h) * N1) =
          pol.sense h * (S0 + S1) + (1 - pol.sense h) * (N0 + N1) := by ring
      rw [this]; nlinarith
    have hsplit : (pol.switch h + (1 - pol.switch h) * (pol.sense h * S0 + (1 - pol.sense h) * N0)) +
        (pol.switch h + (1 - pol.switch h) * (pol.sense h * S1 + (1 - pol.sense h) * N1)) =
        pol.switch h * 2 + (1 - pol.switch h) *
          ((pol.sense h * S0 + (1 - pol.sense h) * N0) +
            (pol.sense h * S1 + (1 - pol.sense h) * N1)) := by ring
    rw [hsplit]
    nlinarith

/-- **Worst-case two-world lower bound:** every randomized adaptive policy with at most `k`
post-change senses has `max(P_{World 0}(fail), P_{World 1}(fail)) ≥ ρ^(2k) / 4`. -/
theorem two_world_rand_max {μ ν : List Ω → Ω → ℝ} (hμ : ∀ h ω, 0 < μ h ω) (hν : ∀ h ω, 0 < ν h ω)
    (hμ1 : ∀ h, ∑ ω, μ h ω = 1) (hν1 : ∀ h, ∑ ω, ν h ω = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρ : ∀ h, ρ ≤ ∑ ω, sqrt (μ h ω * ν h ω)) {pol : RandPolicy Ω} (hpol : ValidPolicy pol)
    (H k T_q : ℕ) (h : List (Option Ω)) :
    ρ ^ (2 * k) / 4 ≤ max (rWorld0 μ pol H k T_q h) (rWorld1 μ ν pol H k T_q h) := by
  have hsum := two_world_rand_lower hμ hν hμ1 hν1 hρ0 hρ1 hρ hpol H k T_q h
  have h1 := le_max_left (rWorld0 μ pol H k T_q h) (rWorld1 μ ν pol H k T_q h)
  have h2 := le_max_right (rWorld0 μ pol H k T_q h) (rWorld1 μ ν pol H k T_q h)
  linarith

end RandLower

/-! ### 2. Observation-adaptive two-stage sensing: anytime solvency & survival -/

section TwoStage

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Failure probability inside a fast verification burst with `k` fast steps remaining before
confirming an alarm. Each fast step lowers reserve by `L`; dipping below `Bbar` is bankruptcy
(loss `1`), reaching `k = 0` is a false alarm (loss `1`), and observing `ω ∉ E` immediately aborts
back to patrol continuation `cont`. -/
noncomputable def burstFail (μ : List Ω → Ω → ℝ) (E : Finset Ω) (L Bbar : ℝ)
    (cont : List Ω → ℝ → ℝ) : ℕ → List Ω → ℝ → ℝ
  | 0, _, _ => 1
  | k + 1, h, r =>
    if r - L < Bbar then 1
    else ∑ ω, μ h ω * (if ω ∈ E then burstFail μ E L Bbar cont k (ω :: h) (r - L)
      else cont (ω :: h) (r - L))

/-- Failure probability over `T` quiet patrol cycles under `μ`, followed by continuation `endFail`.
Each patrol block gains `g` net reserve; observing `ω ∈ E` triggers a fast verification burst of
length `m`, while `ω ∉ E` stays in patrol. -/
noncomputable def patrolFail (μ : List Ω → Ω → ℝ) (E : Finset Ω) (g L Bbar : ℝ) (m : ℕ)
    (endFail : List Ω → ℝ → ℝ) : ℕ → List Ω → ℝ → ℝ
  | 0, h, r => endFail h r
  | T + 1, h, r =>
    if r < Bbar then 1
    else ∑ ω, μ h ω *
      (if ω ∈ E then burstFail μ E L Bbar (patrolFail μ E g L Bbar m endFail T) m (ω :: h) (r + g)
       else patrolFail μ E g L Bbar m endFail T (ω :: h) (r + g))

/-- Pure bankruptcy probability (ignoring false alarms) inside a burst of up to `k` fast steps. -/
noncomputable def burstBankrupt (μ : List Ω → Ω → ℝ) (E : Finset Ω) (L Bbar : ℝ)
    (cont : List Ω → ℝ → ℝ) : ℕ → List Ω → ℝ → ℝ
  | 0, h, r => cont h r
  | k + 1, h, r =>
    if r - L < Bbar then 1
    else ∑ ω, μ h ω * (if ω ∈ E then burstBankrupt μ E L Bbar cont k (ω :: h) (r - L)
      else cont (ω :: h) (r - L))

/-- Pure bankruptcy probability over `T` quiet patrol cycles under `μ`. -/
noncomputable def patrolBankrupt (μ : List Ω → Ω → ℝ) (E : Finset Ω) (g L Bbar : ℝ) (m : ℕ) :
    ℕ → List Ω → ℝ → ℝ
  | 0, _, r => if r < Bbar then 1 else 0
  | T + 1, h, r =>
    if r < Bbar then 1
    else ∑ ω, μ h ω *
      (if ω ∈ E then burstBankrupt μ E L Bbar (patrolBankrupt μ E g L Bbar m T) m (ω :: h) (r + g)
       else patrolBankrupt μ E g L Bbar m T (ω :: h) (r + g))

/-- Post-change miss probability: probability under `ν` that not all `k` observations fall in `E`. -/
noncomputable def postFail (ν : List Ω → Ω → ℝ) (E : Finset Ω) : ℕ → List Ω → ℝ
  | 0, _ => 0
  | k + 1, h => ∑ ω, ν h ω * (if ω ∈ E then postFail ν E k (ω :: h) else 1)

/-- Helper: splitting a weighted sum over `ω ∈ E` and `ω ∉ E`. -/
theorem sum_ite_mem_le {μ : Ω → ℝ} {E : Finset Ω} {a b p : ℝ}
    (hμ1 : ∑ ω, μ ω = 1) (hp : ∑ ω ∈ E, μ ω ≤ p) (hab : b ≤ a) :
    ∑ ω, μ ω * (if ω ∈ E then a else b) ≤ p * a + (1 - p) * b := by
  have hsplit : ∑ ω, μ ω * (if ω ∈ E then a else b) =
      (∑ ω ∈ E, μ ω) * a + (1 - ∑ ω ∈ E, μ ω) * b := by
    have h1 : ∑ ω, μ ω * (if ω ∈ E then a else b) =
        ∑ ω, (if ω ∈ E then μ ω * a else μ ω * b) := by
      refine sum_congr rfl fun ω _ => ?_; split_ifs <;> rfl
    rw [h1, sum_ite, ← sum_mul, ← sum_mul]
    have hcompl : ∑ ω ∈ univ.filter (· ∉ E), μ ω = 1 - ∑ ω ∈ E, μ ω := by
      have htot := sum_filter_add_sum_filter_not (univ : Finset Ω) (· ∈ E) μ
      have hf : univ.filter (· ∈ E) = E := by ext ω; simp
      rw [hf, hμ1] at htot
      linarith
    have hf : univ.filter (· ∈ E) = E := by ext ω; simp
    rw [hf, hcompl]
  rw [hsplit]
  nlinarith

/-- **Burst supermartingale bound:** inside a fast verification burst, the failure probability is
bounded by the burst potential `c · α^((r - Bbar)/u)` plus `p^k + K`. -/
theorem burst_bound {μ : List Ω → Ω → ℝ} {E : Finset Ω} {L Bbar α c u p K : ℝ}
    {cont : List Ω → ℝ → ℝ}
    (hμ0 : ∀ h ω, 0 ≤ μ h ω) (hμ1 : ∀ h, ∑ ω, μ h ω = 1)
    (hp0 : 0 ≤ p) (hp : ∀ h, ∑ ω ∈ E, μ h ω ≤ p)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hu : 0 < u) (hc1 : 1 ≤ c) (hK : 0 ≤ K)
    (hburst : (p * c + (1 - p)) * α ^ (-L / u) ≤ c)
    (hcont : ∀ h r, cont h r ≤ α ^ ((r - Bbar) / u) + K) (k : ℕ) :
    ∀ h r, burstFail μ E L Bbar cont k h r ≤ c * α ^ ((r - Bbar) / u) + p ^ k + K := by
  have h1c : 1 ≤ c * α ^ (L / u) := by
    have hpos : 0 < α ^ (L / u) := rpow_pos_of_pos hα0 _
    have hpc : 1 ≤ p * c + (1 - p) := by nlinarith
    have hinv : α ^ (-L / u) * α ^ (L / u) = 1 := by
      rw [← rpow_add hα0]; simp [neg_div]
    have hstep : α ^ (-L / u) ≤ c := le_trans (by nlinarith [rpow_pos_of_pos hα0 (-L / u)]) hburst
    nlinarith [mul_le_mul_of_nonneg_right hstep hpos.le]
  induction k with
  | zero =>
    intro h r
    simp only [burstFail, pow_zero]
    have : 0 ≤ c * α ^ ((r - Bbar) / u) := mul_nonneg (by linarith) (rpow_pos_of_pos hα0 _).le
    linarith
  | succ k ih =>
    intro h r
    simp only [burstFail]
    split_ifs with hlt
    · have hle : (r - Bbar) / u ≤ L / u := div_le_div_of_nonneg_right (by linarith) hu.le
      have hrp : α ^ (L / u) ≤ α ^ ((r - Bbar) / u) := rpow_le_rpow_of_exponent_ge hα0 hα1 hle
      have hpow0 : 0 ≤ p ^ (k + 1) := pow_nonneg hp0 _
      nlinarith
    · have hpt : ∀ ω, μ h ω * (if ω ∈ E then burstFail μ E L Bbar cont k (ω :: h) (r - L)
            else cont (ω :: h) (r - L)) ≤
          μ h ω * (if ω ∈ E then c * α ^ ((r - L - Bbar) / u) + p ^ k + K
            else α ^ ((r - L - Bbar) / u) + K) := by
        intro ω
        refine mul_le_mul_of_nonneg_left ?_ (hμ0 h ω)
        split_ifs
        · exact ih (ω :: h) (r - L)
        · exact hcont (ω :: h) (r - L)
      have hsum := sum_le_sum fun ω (_ : ω ∈ univ) => hpt ω
      have hrp0 : 0 ≤ α ^ ((r - L - Bbar) / u) := (rpow_pos_of_pos hα0 _).le
      have hab : α ^ ((r - L - Bbar) / u) + K ≤ c * α ^ ((r - L - Bbar) / u) + p ^ k + K := by
        have : 0 ≤ p ^ k := pow_nonneg hp0 k
        nlinarith
      have hite := sum_ite_mem_le (hμ1 h) (hp h) hab
      have hfac : α ^ ((r - L - Bbar) / u) = α ^ (-L / u) * α ^ ((r - Bbar) / u) := by
        rw [← rpow_add hα0]; congr 1; ring
      have hpow_le : p * (c * α ^ ((r - L - Bbar) / u) + p ^ k + K) +
          (1 - p) * (α ^ ((r - L - Bbar) / u) + K) =
          (p * c + (1 - p)) * α ^ (-L / u) * α ^ ((r - Bbar) / u) + p ^ (k + 1) + K := by
        rw [hfac, pow_succ']; ring
      have hbase0 : 0 ≤ α ^ ((r - Bbar) / u) := (rpow_pos_of_pos hα0 _).le
      have hmain : (p * c + (1 - p)) * α ^ (-L / u) * α ^ ((r - Bbar) / u) ≤
          c * α ^ ((r - Bbar) / u) := mul_le_mul_of_nonneg_right hburst hbase0
      linarith

/-- **Two-stage patrol supermartingale bound:** over `T` quiet patrol cycles under `μ`,
`patrolFail ≤ α^((r - Bbar)/u) + T · p^(m+1) + C`. -/
theorem patrol_bound {μ : List Ω → Ω → ℝ} {E : Finset Ω} {g L Bbar α c u p C : ℝ}
    {endFail : List Ω → ℝ → ℝ}
    (hμ0 : ∀ h ω, 0 ≤ μ h ω) (hμ1 : ∀ h, ∑ ω, μ h ω = 1)
    (hp0 : 0 ≤ p) (hp : ∀ h, ∑ ω ∈ E, μ h ω ≤ p)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hu : 0 < u) (hc1 : 1 ≤ c) (hC0 : 0 ≤ C)
    (hpat : (p * c + (1 - p)) * α ^ (g / u) ≤ 1)
    (hburst : (p * c + (1 - p)) * α ^ (-L / u) ≤ c)
    (hend1 : ∀ h r, endFail h r ≤ 1)
    (hendC : ∀ h r, Bbar ≤ r → endFail h r ≤ C) (m T : ℕ) :
    ∀ h r, patrolFail μ E g L Bbar m endFail T h r ≤
      α ^ ((r - Bbar) / u) + (T : ℝ) * p ^ (m + 1) + C := by
  induction T with
  | zero =>
    intro h r
    simp only [patrolFail, Nat.cast_zero, zero_mul, add_zero]
    rcases le_or_gt Bbar r with hge | hlt
    · have : 0 ≤ α ^ ((r - Bbar) / u) := (rpow_pos_of_pos hα0 _).le
      linarith [hendC h r hge]
    · have hle : (r - Bbar) / u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hu.le
      have h1 : 1 ≤ α ^ ((r - Bbar) / u) :=
        one_le_rpow_of_pos_of_le_one_of_nonpos hα0 hα1 hle
      linarith [hend1 h r]
  | succ T ih =>
    intro h r
    simp only [patrolFail]
    split_ifs with hlt
    · have hle : (r - Bbar) / u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hu.le
      have h1 : 1 ≤ α ^ ((r - Bbar) / u) :=
        one_le_rpow_of_pos_of_le_one_of_nonpos hα0 hα1 hle
      have h2 : 0 ≤ ((T + 1 : ℕ) : ℝ) * p ^ (m + 1) := by positivity
      linarith
    · set K := (T : ℝ) * p ^ (m + 1) + C
      have hK : 0 ≤ K := by positivity
      have hb := burst_bound (cont := patrolFail μ E g L Bbar m endFail T)
        hμ0 hμ1 hp0 hp hα0 hα1 hu hc1 hK hburst (fun h' r' => by linarith [ih h' r']) m
      have hpt : ∀ ω, μ h ω *
            (if ω ∈ E then burstFail μ E L Bbar (patrolFail μ E g L Bbar m endFail T) m
                (ω :: h) (r + g)
             else patrolFail μ E g L Bbar m endFail T (ω :: h) (r + g)) ≤
          μ h ω * (if ω ∈ E then c * α ^ ((r + g - Bbar) / u) + p ^ m + K
            else α ^ ((r + g - Bbar) / u) + K) := by
        intro ω
        refine mul_le_mul_of_nonneg_left ?_ (hμ0 h ω)
        split_ifs
        · exact hb (ω :: h) (r + g)
        · linarith [ih (ω :: h) (r + g)]
      have hsum := sum_le_sum fun ω (_ : ω ∈ univ) => hpt ω
      have hrp0 : 0 ≤ α ^ ((r + g - Bbar) / u) := (rpow_pos_of_pos hα0 _).le
      have hab : α ^ ((r + g - Bbar) / u) + K ≤ c * α ^ ((r + g - Bbar) / u) + p ^ m + K := by
        have : 0 ≤ p ^ m := pow_nonneg hp0 m
        nlinarith
      have hite := sum_ite_mem_le (hμ1 h) (hp h) hab
      have hfac : α ^ ((r + g - Bbar) / u) = α ^ (g / u) * α ^ ((r - Bbar) / u) := by
        rw [← rpow_add hα0]; congr 1; ring
      have hrew : p * (c * α ^ ((r + g - Bbar) / u) + p ^ m + K) +
          (1 - p) * (α ^ ((r + g - Bbar) / u) + K) =
          (p * c + (1 - p)) * α ^ (g / u) * α ^ ((r - Bbar) / u) +
            ((T + 1 : ℕ) : ℝ) * p ^ (m + 1) + C := by
        rw [hfac, pow_succ']; push_cast; ring
      have hbase0 : 0 ≤ α ^ ((r - Bbar) / u) := (rpow_pos_of_pos hα0 _).le
      have hmain : (p * c + (1 - p)) * α ^ (g / u) * α ^ ((r - Bbar) / u) ≤
          1 * α ^ ((r - Bbar) / u) := mul_le_mul_of_nonneg_right hpat hbase0
      linarith

/-- **Anytime reserve solvency for two-stage adaptive sensing:** for every horizon `T` (independent
of `T`), the probability that reserve ever drops below `Bbar` during `T` patrol cycles (including
all triggered fast bursts) is at most `α^((r - Bbar)/u)`. -/
theorem solvency_anytime {μ : List Ω → Ω → ℝ} {E : Finset Ω} {g L Bbar α c u p : ℝ}
    (hμ0 : ∀ h ω, 0 ≤ μ h ω) (hμ1 : ∀ h, ∑ ω, μ h ω = 1)
    (hp0 : 0 ≤ p) (hp : ∀ h, ∑ ω ∈ E, μ h ω ≤ p)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hu : 0 < u) (hc1 : 1 ≤ c)
    (hpat : (p * c + (1 - p)) * α ^ (g / u) ≤ 1)
    (hburst : (p * c + (1 - p)) * α ^ (-L / u) ≤ c) (m T : ℕ) :
    ∀ h r, patrolBankrupt μ E g L Bbar m T h r ≤ α ^ ((r - Bbar) / u) := by
  have h1c : 1 ≤ c * α ^ (L / u) := by
    have hpos : 0 < α ^ (L / u) := rpow_pos_of_pos hα0 _
    have hpc : 1 ≤ p * c + (1 - p) := by nlinarith
    have hinv : α ^ (-L / u) * α ^ (L / u) = 1 := by
      rw [← rpow_add hα0]; simp [neg_div]
    have hstep : α ^ (-L / u) ≤ c := le_trans (by nlinarith [rpow_pos_of_pos hα0 (-L / u)]) hburst
    nlinarith [mul_le_mul_of_nonneg_right hstep hpos.le]
  have hbb : ∀ (cont : List Ω → ℝ → ℝ),
      (∀ h r, cont h r ≤ α ^ ((r - Bbar) / u)) →
      ∀ k h r, burstBankrupt μ E L Bbar cont k h r ≤ c * α ^ ((r - Bbar) / u) := by
    intro cont hcont k
    induction k with
    | zero =>
      intro h r
      exact (hcont h r).trans (le_mul_of_one_le_left (rpow_pos_of_pos hα0 _).le hc1)
    | succ k ih =>
      intro h r
      simp only [burstBankrupt]
      split_ifs with hlt
      · have hle : (r - Bbar) / u ≤ L / u := div_le_div_of_nonneg_right (by linarith) hu.le
        have hrp : α ^ (L / u) ≤ α ^ ((r - Bbar) / u) := rpow_le_rpow_of_exponent_ge hα0 hα1 hle
        nlinarith
      · have hpt : ∀ ω, μ h ω * (if ω ∈ E then burstBankrupt μ E L Bbar cont k (ω :: h) (r - L)
              else cont (ω :: h) (r - L)) ≤
            μ h ω * (if ω ∈ E then c * α ^ ((r - L - Bbar) / u) else α ^ ((r - L - Bbar) / u)) := by
          intro ω
          refine mul_le_mul_of_nonneg_left ?_ (hμ0 h ω)
          split_ifs
          · exact ih (ω :: h) (r - L)
          · exact hcont (ω :: h) (r - L)
        have hsum := sum_le_sum fun ω (_ : ω ∈ univ) => hpt ω
        have hrp0 : 0 ≤ α ^ ((r - L - Bbar) / u) := (rpow_pos_of_pos hα0 _).le
        have hite := sum_ite_mem_le (hμ1 h) (hp h) (le_mul_of_one_le_left hrp0 hc1)
        have hfac : α ^ ((r - L - Bbar) / u) = α ^ (-L / u) * α ^ ((r - Bbar) / u) := by
          rw [← rpow_add hα0]; congr 1; ring
        have hbase0 : 0 ≤ α ^ ((r - Bbar) / u) := (rpow_pos_of_pos hα0 _).le
        have hmain : (p * c + (1 - p)) * α ^ (-L / u) * α ^ ((r - Bbar) / u) ≤
            c * α ^ ((r - Bbar) / u) := mul_le_mul_of_nonneg_right hburst hbase0
        have hrew : p * (c * α ^ ((r - L - Bbar) / u)) + (1 - p) * α ^ ((r - L - Bbar) / u) =
            (p * c + (1 - p)) * α ^ (-L / u) * α ^ ((r - Bbar) / u) := by rw [hfac]; ring
        linarith
  induction T with
  | zero =>
    intro h r
    simp only [patrolBankrupt]
    split_ifs with hlt
    · exact one_le_rpow_of_pos_of_le_one_of_nonpos hα0 hα1
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hu.le)
    · exact (rpow_pos_of_pos hα0 _).le
  | succ T ih =>
    intro h r
    simp only [patrolBankrupt]
    split_ifs with hlt
    · exact one_le_rpow_of_pos_of_le_one_of_nonpos hα0 hα1
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hu.le)
    · have hb := hbb _ ih m
      have hpt : ∀ ω, μ h ω *
            (if ω ∈ E then burstBankrupt μ E L Bbar (patrolBankrupt μ E g L Bbar m T) m
                (ω :: h) (r + g)
             else patrolBankrupt μ E g L Bbar m T (ω :: h) (r + g)) ≤
          μ h ω * (if ω ∈ E then c * α ^ ((r + g - Bbar) / u) else α ^ ((r + g - Bbar) / u)) := by
        intro ω
        refine mul_le_mul_of_nonneg_left ?_ (hμ0 h ω)
        split_ifs
        · exact hb (ω :: h) (r + g)
        · exact ih (ω :: h) (r + g)
      have hsum := sum_le_sum fun ω (_ : ω ∈ univ) => hpt ω
      have hrp0 : 0 ≤ α ^ ((r + g - Bbar) / u) := (rpow_pos_of_pos hα0 _).le
      have hite := sum_ite_mem_le (hμ1 h) (hp h) (le_mul_of_one_le_left hrp0 hc1)
      have hfac : α ^ ((r + g - Bbar) / u) = α ^ (g / u) * α ^ ((r - Bbar) / u) := by
        rw [← rpow_add hα0]; congr 1; ring
      have hbase0 : 0 ≤ α ^ ((r - Bbar) / u) := (rpow_pos_of_pos hα0 _).le
      have hmain : (p * c + (1 - p)) * α ^ (g / u) * α ^ ((r - Bbar) / u) ≤
          1 * α ^ ((r - Bbar) / u) := mul_le_mul_of_nonneg_right hpat hbase0
      have hrew : p * (c * α ^ ((r + g - Bbar) / u)) + (1 - p) * α ^ ((r + g - Bbar) / u) =
          (p * c + (1 - p)) * α ^ (g / u) * α ^ ((r - Bbar) / u) := by rw [hfac]; ring
      linarith

theorem post_le_one {ν : List Ω → Ω → ℝ} {E : Finset Ω}
    (hν0 : ∀ h ω, 0 ≤ ν h ω) (hν1 : ∀ h, ∑ ω, ν h ω = 1) (k : ℕ) :
    ∀ h, postFail ν E k h ≤ 1 := by
  induction k with
  | zero => intro _; simp [postFail]
  | succ k ih =>
    intro h
    simp only [postFail]
    calc ∑ ω, ν h ω * (if ω ∈ E then postFail ν E k (ω :: h) else 1)
        ≤ ∑ ω, ν h ω * 1 := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
            (by split_ifs <;> [exact ih _; exact le_rfl]) (hν0 h ω)
      _ = 1 := by simp [hν1]

/-- **Post-change miss bound:** if under `ν` the probability of falling outside `E` is at most `qm`,
missing an `(m + 1)`-step confirmation (1 patrol + `m` burst) has probability at most `(m + 1) qm`. -/
theorem post_bound {ν : List Ω → Ω → ℝ} {E : Finset Ω} {qm : ℝ}
    (hν0 : ∀ h ω, 0 ≤ ν h ω) (hν1 : ∀ h, ∑ ω, ν h ω = 1)
    (hqm : ∀ h, ∑ ω ∈ Eᶜ, ν h ω ≤ qm) (k : ℕ) :
    ∀ h, postFail ν E k h ≤ (k : ℝ) * qm := by
  induction k with
  | zero => intro _; simp [postFail]
  | succ k ih =>
    intro h
    have hpt : ∀ ω, ν h ω * (if ω ∈ E then postFail ν E k (ω :: h) else 1) ≤
        ν h ω * (if ω ∈ E then (k : ℝ) * qm else 1) := by
      intro ω
      refine mul_le_mul_of_nonneg_left ?_ (hν0 h ω)
      split_ifs
      · exact ih _
      · exact le_rfl
    have hsum := sum_le_sum fun ω (_ : ω ∈ univ) => hpt ω
    have hsplit : ∑ ω, ν h ω * (if ω ∈ E then (k : ℝ) * qm else 1) =
        (∑ ω ∈ E, ν h ω) * ((k : ℝ) * qm) + (∑ ω ∈ Eᶜ, ν h ω) * 1 := by
      have h1 : ∑ ω, ν h ω * (if ω ∈ E then (k : ℝ) * qm else 1) =
          ∑ ω, (if ω ∈ E then ν h ω * ((k : ℝ) * qm) else ν h ω * 1) := by
        refine sum_congr rfl fun ω _ => ?_; split_ifs <;> rfl
      rw [h1, sum_ite, ← sum_mul, ← sum_mul]
      have hf1 : univ.filter (· ∈ E) = E := by ext ω; simp
      have hf2 : univ.filter (· ∉ E) = Eᶜ := by ext ω; simp
      rw [hf1, hf2]
    have hE_le1 : ∑ ω ∈ E, ν h ω ≤ 1 := by
      rw [← hν1 h]
      exact sum_le_univ_sum_of_nonneg (hν0 h)
    have hqm0 : 0 ≤ qm := le_trans (sum_nonneg fun ω _ => hν0 h ω) (hqm h)
    have hkqm : 0 ≤ (k : ℝ) * qm := by positivity
    simp only [postFail]
    push_cast
    nlinarith [hqm h]

/-- **Two-stage survival in World 1 (change after `T` patrol cycles):** total failure (bankruptcy,
false alarm during `T` quiet cycles, or miss in 1 patrol + `m` burst steps after the change) is at
most `α^((r₀ - Bbar)/u) + T · p^(m+1) + (m + 1) · qm`. -/
theorem two_stage_world1 {μ ν : List Ω → Ω → ℝ} {E : Finset Ω} {g L Bbar α c u p qm : ℝ}
    (hμ0 : ∀ h ω, 0 ≤ μ h ω) (hμ1 : ∀ h, ∑ ω, μ h ω = 1)
    (hν0 : ∀ h ω, 0 ≤ ν h ω) (hν1 : ∀ h, ∑ ω, ν h ω = 1)
    (hp0 : 0 ≤ p) (hp : ∀ h, ∑ ω ∈ E, μ h ω ≤ p)
    (hqm : ∀ h, ∑ ω ∈ Eᶜ, ν h ω ≤ qm)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hu : 0 < u) (hc1 : 1 ≤ c)
    (hpat : (p * c + (1 - p)) * α ^ (g / u) ≤ 1)
    (hburst : (p * c + (1 - p)) * α ^ (-L / u) ≤ c)
    (m T : ℕ) (h : List Ω) (r₀ : ℝ) :
    patrolFail μ E g L Bbar m (fun h' _ => postFail ν E (m + 1) h') T h r₀ ≤
      α ^ ((r₀ - Bbar) / u) + (T : ℝ) * p ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * qm := by
  have hqm0 : 0 ≤ qm := le_trans (sum_nonneg fun ω _ => hν0 h ω) (hqm h)
  exact patrol_bound hμ0 hμ1 hp0 hp hα0 hα1 hu hc1 (by positivity) hpat hburst
    (fun h' _ => post_le_one hν0 hν1 (m + 1) h')
    (fun h' _ _ => post_bound hν0 hν1 hqm (m + 1) h') m T h r₀

/-- **Physical safety link:** when a patrol block (`q + 1` steps) followed by `m` burst steps runs
after demand jumps from `v₀` to `v₁ > v₀`, every intermediate physical state stays in `Kset P`
provided the total blind duration `(q + 1 + m)(v₁ - v₀) ≤ X` and reserve stays non-negative. -/
theorem two_stage_physical (P : Params) {q m nc : ℕ} {v₀ v₁ r : ℝ}
    (hX : 0 ≤ P.X) (hv : v₀ < v₁) (hr : 0 ≤ r)
    (hB : 0 ≤ P.G v₁ - P.κ * v₀ - P.c * nc)
    (hpat_r : 0 ≤ r + ((q : ℝ) + 1) * (P.G v₁ - P.κ * v₀ - P.c * nc) - P.σ)
    (hburst_r : 0 ≤ r + ((q : ℝ) + 1) * (P.G v₁ - P.κ * v₀ - P.c * nc) - P.σ +
      (m : ℝ) * (P.G v₁ - P.κ * v₀ - P.c * nc - P.σ))
    (hdead : ((q : ℝ) + 1 + m) * (v₁ - v₀) ≤ P.X) :
    (∀ j ≤ q, (stepS P v₀ v₁ nc false)^[j] ((0 : ℝ), r) ∈ Kset P) ∧
    (∀ j ≤ m, (stepS P v₀ v₁ nc true)^[j] (blk P q v₀ v₁ nc ((0 : ℝ), r)) ∈ Kset P) := by
  have hdv : 0 < v₁ - v₀ := by linarith
  have hblk_eq : blk P q v₀ v₁ nc ((0 : ℝ), r) =
      (((q : ℝ) + 1) * (v₁ - v₀),
        r + ((q : ℝ) + 1) * (P.G v₁ - P.κ * v₀ - P.c * nc) - P.σ) := by
    simp only [blk, Function.comp, stepS, not_le.mpr hv, ↓reduceIte, iterS_e hv, iterS_r]
    ext <;> simp <;> ring
  have hstep_true : ∀ (s : ℝ × ℝ) (j : ℕ),
      (stepS P v₀ v₁ nc true)^[j] s =
        (s.1 + j * (v₁ - v₀), s.2 + j * (P.G v₁ - P.κ * v₀ - P.c * nc - P.σ)) := by
    intro s j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [stepS, not_le.mpr hv, ↓reduceIte]
      ext <;> simp <;> ring
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have hj' : (j : ℝ) ≤ q := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    refine ⟨?_, ?_⟩
    · rw [iterS_e hv, zero_add, abs_of_nonneg (by positivity)]
      have : (j : ℝ) ≤ (q : ℝ) + 1 + m := by linarith [Nat.cast_nonneg (α := ℝ) m]
      nlinarith
    · rw [iterS_r]; nlinarith
  · rw [hblk_eq, hstep_true]
    have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    refine ⟨?_, ?_⟩
    · simp only
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    · simp only
      rcases le_or_gt 0 (P.G v₁ - P.κ * v₀ - P.c * nc - P.σ) with h | h
      · nlinarith
      · nlinarith

end TwoStage

/-! ### 3. Strict separation: adaptive sensing beats EVERY fixed sensing period -/

section Separation

/-- Separation model parameters: `v₀ = 0`, `v₁ = 1`, `G v = 1/10 + v/2`, `κ = 1/2`, `c = 0`,
`σ = 1`, `X = 29`. Quiet matched surplus before sensing is `B₀ = 1/10`; post-change matched surplus
is `B₁ = 1/10`; blind surplus is `6/10`. -/
noncomputable def sepP : Params where
  v i := if i = 0 then 0 else 1
  n _ := 0
  G w := 1 / 10 + w / 2
  κ := 1 / 2
  c := 0
  σ := 1
  X := 29

/-- Quiet observation law on `Bool`: `P_μ(true) = 1/4`, `P_μ(false) = 3/4`. -/
noncomputable def sepMu : List Bool → Bool → ℝ :=
  fun _ b => if b then 1 / 4 else 3 / 4

/-- Changed observation law on `Bool`: `P_ν(true) = 9999/10000`, `P_ν(false) = 1/10000`. -/
noncomputable def sepNu : List Bool → Bool → ℝ :=
  fun _ b => if b then 9999 / 10000 else 1 / 10000

/-- Alert set: observing `true`. -/
def sepE : Finset Bool := {true}

theorem sepMu_pos (h : List Bool) (b : Bool) : 0 < sepMu h b := by
  cases b <;> norm_num [sepMu]

theorem sepNu_pos (h : List Bool) (b : Bool) : 0 < sepNu h b := by
  cases b <;> norm_num [sepNu]

theorem sepMu_sum (h : List Bool) : ∑ b : Bool, sepMu h b = 1 := by
  simp [sepMu]; norm_num

theorem sepNu_sum (h : List Bool) : ∑ b : Bool, sepNu h b = 1 := by
  simp [sepNu]; norm_num

theorem sep_bc_ge (h : List Bool) :
    (1 / 2 : ℝ) ≤ ∑ b : Bool, sqrt (sepMu h b * sepNu h b) := by
  simp only [Fintype.sum_bool, sepMu, sepNu, ↓reduceIte, Bool.false_eq_true]
  have h1 : (99 / 200 : ℝ) ≤ sqrt (1 / 4 * (9999 / 10000)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 99 / 200)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h2 : (1 / 200 : ℝ) ≤ sqrt (3 / 4 * (1 / 10000)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 200)]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

/-- **Fixed preparation `k = 1` fails:** holding high capacity in the quiet world drains the
reserve `r₀ = 9` within 23 steps. -/
theorem sep_fixed_high_fails :
    (stepS sepP 1 0 0 false)^[23] ((0 : ℝ), 9) ∉ Kset sepP := by
  intro h
  have h2 := h.2
  rw [iterS_r] at h2
  simp [sepP] at h2
  linarith

/-- **Never switching `k = 0` fails:** after demand rises to `1`, unmet demand exceeds `X = 29`
at step 30. -/
theorem sep_never_switch_fails (r : ℝ) :
    (stepS sepP 0 1 0 false)^[30] ((0 : ℝ), r) ∉ Kset sepP := by
  intro h
  have h1 := (abs_le.mp h.1).2
  rw [iterS_e (by norm_num : (0 : ℝ) < 1)] at h1
  simp [sepP] at h1
  linarith

/-- **Every dense fixed sensing period (`q + 1 < 10`) fails deterministically:** quiet-period
income does not cover sensing cost `σ = 1`, so starting from `(0, 9)` the reserve runs out. -/
theorem sep_dense_period_fails {q : ℕ} (hq : q + 1 < 10) :
    ∃ j, (blk sepP q 0 0 0)^[j] ((0 : ℝ), 9) ∉ Kset sepP := by
  have hstep : ∀ s : ℝ × ℝ, ((blk sepP q 0 0 0 s).2) = s.2 + (((q : ℝ) + 1) / 10 - 1) := by
    intro s; simp [blk, Function.comp, stepS, sepP, iterS_r]; ring
  have hiter : ∀ j : ℕ, ((blk sepP q 0 0 0)^[j] ((0 : ℝ), 9)).2 =
      9 + (j : ℝ) * ((((q : ℝ) + 1) / 10) - 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', hstep, ih]; push_cast; ring
  refine ⟨91, fun h => ?_⟩
  have h2 := h.2
  rw [hiter] at h2
  have hq' : (q : ℝ) + 1 ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ (by omega : q + 1 < 10)
  nlinarith

/-- **Every sparse fixed sensing period (`10 ≤ q + 1`) overflows by the 3rd blind block** and
therefore forces every randomized history-dependent policy (with at most 2 post-change observations)
to suffer total failure at least `1/32` and worst-case failure at least `1/64`. -/
theorem sep_sparse_period_fails {q : ℕ} (hq : 10 ≤ q + 1) (r : ℝ)
    {pol : RandPolicy Bool} (hpol : ValidPolicy pol) (H T_q : ℕ) :
    (blk sepP q 0 1 0)^[3] ((0 : ℝ), r) ∉ Kset sepP ∧
      (1 / 32 : ℝ) ≤ rWorld0 sepMu pol H 2 T_q [] + rWorld1 sepMu sepNu pol H 2 T_q [] ∧
      (1 / 64 : ℝ) ≤ max (rWorld0 sepMu pol H 2 T_q []) (rWorld1 sepMu sepNu pol H 2 T_q []) := by
  have hblk_e : ∀ s : ℝ × ℝ, (blk sepP q 0 1 0 s).1 = s.1 + ((q : ℝ) + 1) := by
    intro s
    simp only [blk, Function.comp, stepS, sepP, iterS_e (by norm_num : (0 : ℝ) < 1)]
    norm_num; ring
  have h3 : ((blk sepP q 0 1 0)^[3] ((0 : ℝ), r)).1 = 3 * ((q : ℝ) + 1) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, hblk_e]; ring
  have hlow := two_world_rand_lower sepMu_pos sepNu_pos sepMu_sum sepNu_sum
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) sep_bc_ge hpol H 2 T_q []
  have hmax := two_world_rand_max sepMu_pos sepNu_pos sepMu_sum sepNu_sum
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) sep_bc_ge hpol H 2 T_q []
  norm_num at hlow hmax
  refine ⟨fun h => ?_, hlow, le_max_iff.mpr hmax⟩
  have h1 := (abs_le.mp h.1).2
  rw [h3] at h1
  have hq' : (10 : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast hq
  simp [sepP] at h1
  linarith

/-- **Two-stage adaptive sensing succeeds on the exact same instance** (`q = 18`, `m = 10`,
`T = 1000` quiet patrol cycles, starting from `(0, 9)`): every physical step is safe, and both
World 0 and World 1 failure probabilities are at most `1/256`. -/
theorem sep_adaptive_succeeds :
    (∀ r : ℝ, 0 ≤ r →
      (∀ j ≤ 18, (stepS sepP 0 1 0 false)^[j] ((0 : ℝ), r) ∈ Kset sepP) ∧
      (∀ j ≤ 10, (stepS sepP 0 1 0 true)^[j] (blk sepP 18 0 1 0 ((0 : ℝ), r)) ∈ Kset sepP)) ∧
    patrolFail sepMu sepE (9 / 10) (9 / 10) 0 10 (fun _ _ => 0) 1002 [] 9 ≤ 1 / 256 ∧
    patrolFail sepMu sepE (9 / 10) (9 / 10) 0 10 (fun h' _ => postFail sepNu sepE 11 h') 1000 [] 9 ≤
      1 / 256 := by
  have hp : ∀ h, ∑ b ∈ sepE, sepMu h b ≤ 1 / 4 := fun _ => by simp [sepE, sepMu]
  have hqm : ∀ h, ∑ b ∈ sepEᶜ, sepNu h b ≤ 1 / 10000 := fun _ => by
    have hcomp : sepEᶜ = ({false} : Finset Bool) := by decide
    rw [hcomp]; simp [sepNu]
  have hpat : ((1 / 4 : ℝ) * 3 + (1 - 1 / 4)) * (1 / 2 : ℝ) ^ ((9 / 10 : ℝ) / (9 / 10)) ≤ 1 := by
    norm_num
  have hburst : ((1 / 4 : ℝ) * 3 + (1 - 1 / 4)) * (1 / 2 : ℝ) ^ (-(9 / 10 : ℝ) / (9 / 10)) ≤ 3 := by
    have h1 : -(9 / 10 : ℝ) / (9 / 10) = -1 := by norm_num
    rw [h1, Real.rpow_neg_one]; norm_num
  have hr9 : (1 / 2 : ℝ) ^ (((9 : ℝ) - 0) / (9 / 10)) = 1 / 1024 := by
    have h10 : ((9 : ℝ) - 0) / (9 / 10) = (10 : ℕ) := by norm_num
    rw [h10, Real.rpow_natCast]; norm_num
  have hw0 := patrol_bound (Bbar := 0) (fun h b => (sepMu_pos h b).le) sepMu_sum (by norm_num) hp
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 9 / 10)
    (by norm_num : (1 : ℝ) ≤ 3) le_rfl hpat hburst
    (fun _ _ => by norm_num) (fun _ _ _ => le_rfl) 10 1002 [] 9
  have hw1 := two_stage_world1 (Bbar := 0) (fun h b => (sepMu_pos h b).le) sepMu_sum
    (fun h b => (sepNu_pos h b).le) sepNu_sum (by norm_num) hp hqm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 9 / 10)
    (by norm_num : (1 : ℝ) ≤ 3) hpat hburst 10 1000 [] 9
  rw [hr9] at hw0 hw1
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · exact two_stage_physical sepP (by simp [sepP]) (by norm_num) hr
      (by simp [sepP]; norm_num) (by simp [sepP]; linarith) (by simp [sepP]; linarith)
      (by simp [sepP]; norm_num)
  · norm_num at hw0; linarith
  · norm_num at hw1; linarith

/-- **Headline strict separation:** on `(sepP, sepMu, sepNu)` from `(0, 9)`:
* every fixed sensing period `q : ℕ` either goes bankrupt deterministically in the quiet world
  (`q + 1 < 10`), or overflows `X = 29` by the 3rd blind block and forces every randomized
  history-dependent policy to have worst-case failure `≥ 1/64` (`10 ≤ q + 1`);
* the observation-adaptive two-stage policy achieves worst-case failure `≤ 1/256 < 1/64`
  (strictly better than every fixed sensing period). -/
theorem adaptive_beats_all_fixed :
    (∀ q : ℕ, (∃ j, (blk sepP q 0 0 0)^[j] ((0 : ℝ), 9) ∉ Kset sepP) ∨
      ((∀ r, (blk sepP q 0 1 0)^[3] ((0 : ℝ), r) ∉ Kset sepP) ∧
        ∀ (pol : RandPolicy Bool), ValidPolicy pol → ∀ H T_q,
          (1 / 64 : ℝ) ≤ max (rWorld0 sepMu pol H 2 T_q []) (rWorld1 sepMu sepNu pol H 2 T_q []))) ∧
    max (patrolFail sepMu sepE (9 / 10) (9 / 10) 0 10 (fun _ _ => 0) 1002 [] 9)
        (patrolFail sepMu sepE (9 / 10) (9 / 10) 0 10
          (fun h' _ => postFail sepNu sepE 11 h') 1000 [] 9) < 1 / 64 := by
  refine ⟨fun q => ?_, ?_⟩
  · rcases lt_or_ge (q + 1) 10 with hq | hq
    · left; exact sep_dense_period_fails hq
    · right
      exact ⟨fun r => (sep_sparse_period_fails hq r (pol := ⟨fun _ => 0, fun _ => 0⟩)
          ⟨fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => ⟨le_rfl, zero_le_one⟩⟩ 0 0).1,
        fun pol hpol H T_q => (sep_sparse_period_fails hq 0 hpol H T_q).2.2⟩
  · obtain ⟨-, h0, h1⟩ := sep_adaptive_succeeds
    have : max (patrolFail sepMu sepE (9 / 10) (9 / 10) 0 10 (fun _ _ => 0) 1002 [] 9)
        (patrolFail sepMu sepE (9 / 10) (9 / 10) 0 10
          (fun h' _ => postFail sepNu sepE 11 h') 1000 [] 9) ≤ 1 / 256 := max_le h0 h1
    linarith

end Separation

end OWRV.TwoStageSense
