/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Core.ViabilityStochastic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Unknown world plus noise inside each world (OWRV-4b)

`ProbSandwich` drew the world once from a finite class with prior `p`, with deterministic dynamics
inside each world. Here each world also has noise: in world `ω` the agent's (fixed) strategy leaves
`K` at step `i` with hazard `h ω i ∈ [0, 1]`, given it was still inside. Survival to horizon `n` is
the prior mixture of the per-world survival curves:

  `mix p h n = ∑ ω, p ω · surv (h ω) n`.

* `mix_lower` — if the total hazard in world `ω` never exceeds `B ω`, survival is at least
  `∑ ω, p ω · (1 − B ω)` at every horizon (`mix_budget`: a common budget `ε` gives `1 − ε`).
* `mix_le_lose` — if in world `ω₀` the hazard never falls below `c`, survival to `n` is at most
  `1 − p ω₀ + p ω₀ · (1 − c)ⁿ`.
* `lose_world` — so for every `δ > 0` some horizon has survival below `1 − p ω₀ + δ`: a world in
  which the strategy's hazard stays bounded away from zero costs, in the long run, that world's whole
  prior weight, however small the hazard.

Reading for the framework: long-run survival is bought world by world. A strategy keeps a world only
if its hazard there is summable (an error-correcting process that drives failure down), and loses
that world entirely otherwise.
-/

namespace OWRV.HazardMixture

open Finset OWRV.ViabilityStochastic

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Survival to horizon `n` under prior `p` and per-world hazards `h`. -/
noncomputable def mix (p : Ω → ℝ) (h : Ω → ℕ → ℝ) (n : ℕ) : ℝ := ∑ ω, p ω * surv (h ω) n

theorem mix_mem {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1) {h : Ω → ℕ → ℝ}
    (hh : ∀ ω i, 0 ≤ h ω i ∧ h ω i ≤ 1) (n : ℕ) : 0 ≤ mix p h n ∧ mix p h n ≤ 1 := by
  constructor
  · exact sum_nonneg fun ω _ => mul_nonneg (hp ω) (surv_mem _ (hh ω) n).1
  · rw [← h1]
    exact sum_le_sum fun ω _ => by nlinarith [(surv_mem _ (hh ω) n).2, hp ω]

/-- **Lower bound from per-world hazard budgets.** -/
theorem mix_lower {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {h : Ω → ℕ → ℝ}
    (hh : ∀ ω i, 0 ≤ h ω i ∧ h ω i ≤ 1) {B : Ω → ℝ} (hb : ∀ ω n, ∑ i ∈ range n, h ω i ≤ B ω)
    (n : ℕ) : ∑ ω, p ω * (1 - B ω) ≤ mix p h n :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (budget_viable _ (hh ω) (hb ω) n) (hp ω)

theorem mix_budget {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1) {h : Ω → ℕ → ℝ}
    (hh : ∀ ω i, 0 ≤ h ω i ∧ h ω i ≤ 1) {ε : ℝ} (hb : ∀ ω n, ∑ i ∈ range n, h ω i ≤ ε)
    (n : ℕ) : 1 - ε ≤ mix p h n := by
  have := mix_lower hp hh (B := fun _ => ε) hb n
  rwa [← sum_mul, h1, one_mul] at this

/-- A hazard never below `c` gives survival at most `(1 − c)ⁿ`. -/
theorem surv_le_pow {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) {c : ℝ} (hc : ∀ i, c ≤ g i)
    (n : ℕ) : surv g n ≤ (1 - c) ^ n := by
  induction n with
  | zero => simp [surv]
  | succ n ih =>
    rw [surv_succ, pow_succ]
    have h0 := (surv_mem g hg n).1
    have : 0 ≤ 1 - c := by linarith [hc 0, (hg 0).2]
    exact mul_le_mul ih (by linarith [hc n]) (by linarith [(hg n).2]) (pow_nonneg this n)

/-- **Upper bound when one world keeps a positive hazard.** -/
theorem mix_le_lose {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1) {h : Ω → ℕ → ℝ}
    (hh : ∀ ω i, 0 ≤ h ω i ∧ h ω i ≤ 1) (ω₀ : Ω) {c : ℝ} (hc : ∀ i, c ≤ h ω₀ i) (n : ℕ) :
    mix p h n ≤ 1 - p ω₀ + p ω₀ * (1 - c) ^ n := by
  unfold mix
  rw [← add_sum_erase _ _ (mem_univ ω₀)]
  have hrest : ∑ ω ∈ univ.erase ω₀, p ω * surv (h ω) n ≤ ∑ ω ∈ univ.erase ω₀, p ω :=
    sum_le_sum fun ω _ => by nlinarith [(surv_mem _ (hh ω) n).2, hp ω]
  have hsum : ∑ ω ∈ univ.erase ω₀, p ω = 1 - p ω₀ := by
    rw [← h1, ← add_sum_erase _ _ (mem_univ ω₀)]; ring
  have h0 : p ω₀ * surv (h ω₀) n ≤ p ω₀ * (1 - c) ^ n :=
    mul_le_mul_of_nonneg_left (surv_le_pow (hh ω₀) hc n) (hp ω₀)
  linarith

/-- **A world with non-vanishing hazard is lost in the long run.** -/
theorem lose_world {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1) {h : Ω → ℕ → ℝ}
    (hh : ∀ ω i, 0 ≤ h ω i ∧ h ω i ≤ 1) (ω₀ : Ω) {c : ℝ} (hc0 : 0 < c) (hc : ∀ i, c ≤ h ω₀ i)
    {δ : ℝ} (hδ : 0 < δ) : ∃ n, mix p h n < 1 - p ω₀ + δ := by
  have hc1 : c ≤ 1 := le_trans (hc 0) (hh ω₀ 0).2
  have ht : Filter.Tendsto (fun n : ℕ => (1 - c) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  refine ⟨n, lt_of_le_of_lt (mix_le_lose hp h1 hh ω₀ hc n) ?_⟩
  have hq1 : p ω₀ ≤ 1 := by
    rw [← h1]; exact single_le_sum (fun ω _ => hp ω) (mem_univ ω₀)
  have hpow : 0 ≤ (1 - c) ^ n := pow_nonneg (by linarith) n
  have : p ω₀ * (1 - c) ^ n ≤ (1 - c) ^ n := by nlinarith [hp ω₀]
  linarith

end OWRV.HazardMixture
