/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Core.RecursiveViability
import OpenWorldRecursiveViability.Upstream.MarkovGameBasic
import OpenWorldRecursiveViability.Upstream.MarkovCesaro
import OpenWorldRecursiveViability.Upstream.BlackwellOptimal

/-!
# Zero-Sum Markov Games, Multichain Cesàro Limits, and Blackwell Optimality Bridged to OWRV

This module connects finite-state zero-sum Markov games (`MarkovGameBasic`), multichain Cesàro
ergodic limits (`MarkovCesaro`), and Blackwell optimal stationary policies (`BlackwellOptimal`)
directly to the deterministic viability kernel `OWRV.RecursiveViability.Kern`:

1. **Viability systems as zero-sum Markov safety games (`MarkovGameBasic` + `MarkovCesaro`):**
   * `viabilityKernel`, `violationCost`, `purePolicyMatrix`: embeds any finite-state OWRV system
     `S : Sys X A W` (with `adm _ = Set.univ`) into a zero-sum Markov game where player 1 (the
     agent) minimizes safety violation cost (`0` inside `S.K`, `1` outside) against player 2 (the
     world).
   * `kern_purePolicy_zero_discounted_cost`: there exists a single pure stationary feedback policy
     `π : X → A` such that from every state `x ∈ Kern S`, against EVERY randomized stationary
     adversary `y` and every discount factor `γ ∈ [0, 1)`, the discounted Markov-game failure cost
     `mgRegPolicyValue ... (purePolicyMatrix π) y x` equals `0`.
   * `kern_purePolicy_zero_cesaro_cost`: the same pure policy achieves zero multichain Cesàro
     limiting failure rate `(cesaroLimitMatrix Q *ᵥ c) x = 0` against every stationary adversary.
   * `kern_unregularized_worstCase_zero`: for every `x ∈ Kern S`, the worst-case discounted
     violation cost over all randomized stationary adversaries is `0`, matching the lower bound `0`.
2. **State-dependent MDPs and Blackwell safety optimality (`BlackwellOptimal`):**
   * `exists_blackwell_optimal_safety_policy`: every finite-state, finite-action controlled MDP
     admits a pure stationary policy `d*` that simultaneously maximizes discounted safety for all
     sufficiently large `γ < 1`, maximizes multichain Cesàro limiting safety rate, and satisfies
     the multichain Howard gain–bias Bellman inequalities.
   * `kern_implies_blackwell_cesaro_safety_one`: for a deterministic controlled system `(F, K)`
     viewed as a single-controller MDP with safety reward `1_K`, every state in `Kern` achieves
     exact long-run Cesàro safety rate `1` under any Blackwell-optimal policy; conversely, if the
     Blackwell-optimal Cesàro safety rate at `x` is strictly below `1`, then `x ∉ Kern`.
3. **Shapley strong duality and zero Nash duality gap (`MarkovGameBasic`):**
   * `shapley_saddle_zero_duality_gap`: combines `exists_stationary_saddle_of_stage_saddle` with
     `mgDualityGap_eq_zero_iff` to obtain stationary saddle policies achieving exact value
     `mgOptimalValue P c γ Φ`, minimax–maximin equality, and zero global Nash duality gap.

Statements about mathematical models only.
-/

namespace OWRV.MarkovGameViabilityBridge

open Finset Filter Matrix ProbabilityTheory Set Topology
open OWRV.RecursiveViability

/-! ### 1. Embedding OWRV viability systems into zero-sum Markov safety games -/

section ViabilityMarkovGame

variable {X A W : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [Fintype W]

/-- Deterministic Markov game transition kernel induced by an OWRV system `S : Sys X A W`. -/
def viabilityKernel (S : Sys X A W) : X → A → W → X → ℝ :=
  fun x a w x' ↦ if x' = S.F x a w then 1 else 0

/-- Safety violation cost: `0` when `x ∈ S.K`, `1` when `x ∉ S.K`. -/
noncomputable def violationCost (S : Sys X A W) : X → A → W → ℝ :=
  fun x _ _ ↦ by classical exact if x ∈ S.K then 0 else 1

/-- Pure stationary feedback policy `π : X → A` as a row-stochastic policy matrix. -/
def purePolicyMatrix (π : X → A) : Matrix X A ℝ :=
  Matrix.of fun x a ↦ if a = π x then 1 else 0

theorem isMarkovGameKernel_viabilityKernel (S : Sys X A W) :
    IsMarkovGameKernel (viabilityKernel S) := by
  rw [isMarkovGameKernel_iff]
  intro a w
  refine ⟨fun x x' ↦ by simp only [viabilityKernel]; split_ifs <;> norm_num, fun x ↦ ?_⟩
  simp [viabilityKernel]

theorem isStochasticMatrix_purePolicyMatrix (π : X → A) :
    IsStochasticMatrix (purePolicyMatrix π) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun x a ↦ by simp only [purePolicyMatrix, Matrix.of_apply]; split_ifs <;> norm_num,
    fun x ↦ ?_⟩
  simp [purePolicyMatrix]

theorem violationCost_nonneg (S : Sys X A W) (x : X) (a : A) (w : W) :
    0 ≤ violationCost S x a w := by
  classical
  simp only [violationCost]
  split_ifs <;> norm_num

private lemma mgPolicyCost_violation_eq_zero_of_mem {S : Sys X A W}
    {xMat : Matrix X A ℝ} {yMat : Matrix X W ℝ} {z : X} (hz : z ∈ S.K) :
    mgPolicyCost (violationCost S) xMat yMat z = 0 := by
  classical
  simp [mgPolicyCost_apply, violationCost, hz]

private lemma mgPolicyTransitionMatrix_pure_eq_zero_outside {S : Sys X A W} {π : X → A}
    {C : Set X} (hC : ∀ z ∈ C, ∀ w : W, S.F z (π z) w ∈ C)
    (y : Matrix X W ℝ) {z z' : X} (hz : z ∈ C) (hz' : z' ∉ C) :
    mgPolicyTransitionMatrix (viabilityKernel S) (purePolicyMatrix π) y z z' = 0 := by
  rw [mgPolicyTransitionMatrix_apply]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
  by_cases ha : a = π z
  · subst ha
    have hne : z' ≠ S.F z (π z) w := fun h ↦ hz' (h ▸ hC z hz w)
    simp [viabilityKernel, hne]
  · simp [purePolicyMatrix, ha]

private lemma pow_mulVec_zero_on_closed {Q : Matrix X X ℝ} {c : X → ℝ} {C : Set X}
    (hc : ∀ z ∈ C, c z = 0)
    (hclosed : ∀ z ∈ C, ∀ z', z' ∉ C → Q z z' = 0) :
    ∀ n : ℕ, ∀ z ∈ C, ((Q ^ n) *ᵥ c) z = 0 := by
  intro n
  induction n with
  | zero =>
    intro z hz
    simp [hc z hz]
  | succ n ih =>
    intro z hz
    rw [pow_succ', ← mulVec_mulVec]
    show (∑ z', Q z z' * ((Q ^ n) *ᵥ c) z') = 0
    refine Finset.sum_eq_zero fun z' _ ↦ ?_
    by_cases hz' : z' ∈ C
    · rw [ih z' hz', mul_zero]
    · rw [hclosed z hz z' hz', zero_mul]

/-- **Viability kernel → zero discounted Markov-game cost:** for any finite-state OWRV system `S`
with unrestricted world moves (`adm _ = Set.univ`), there is a single pure stationary feedback
policy `π : X → A` such that from every `x ∈ Kern S`, against every randomized stationary
adversary `y` and every discount factor `γ ∈ [0, 1)`, the unregularized discounted Markov-game
violation cost equals `0`. -/
theorem kern_purePolicy_zero_discounted_cost [Nonempty A] (S : Sys X A W)
    (hadm : ∀ x, S.adm x = Set.univ) :
    ∃ π : X → A, ∀ x ∈ Kern S, ∀ (y : Matrix X W ℝ), IsStochasticMatrix y →
      ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
        mgRegPolicyValue (viabilityKernel S) (violationCost S) (fun _ ↦ 0) (fun _ ↦ 0)
          γ 0 (purePolicyMatrix π) y x = 0 := by
  classical
  let π : X → A := fun z ↦
    if h : ∃ a, ∀ w ∈ S.adm z, S.F z a w ∈ Kern S then h.choose else Classical.arbitrary A
  have hπ_closed : ∀ z ∈ Kern S, ∀ w : W, S.F z (π z) w ∈ Kern S := fun z hz w ↦ by
    have h := (kern_inv S).2 z hz
    simp only [π, dite_eq_left h]
    exact h.choose_spec w (by rw [hadm]; trivial)
  refine ⟨π, fun x hx y hy γ hγ₀ hγ₁ ↦ ?_⟩
  rw [mgRegPolicyValue_eq_tsum (isMarkovGameKernel_viabilityKernel S) (violationCost S)
    (fun _ ↦ 0) (fun _ ↦ 0) hγ₀ hγ₁ 0 (isStochasticMatrix_purePolicyMatrix π) hy x]
  simp only [zero_smul, add_zero]
  have hpow : ∀ n : ℕ, (((mgPolicyTransitionMatrix (viabilityKernel S) (purePolicyMatrix π) y) ^ n) *ᵥ
      mgPolicyCost (violationCost S) (purePolicyMatrix π) y) x = 0 := fun n ↦
    pow_mulVec_zero_on_closed (C := Kern S)
      (fun z hz ↦ mgPolicyCost_violation_eq_zero_of_mem ((kern_inv S).1 hz))
      (fun z hz z' hz' ↦ mgPolicyTransitionMatrix_pure_eq_zero_outside hπ_closed y hz hz') n x hx
  simp [hpow]

/-- **Viability kernel → zero multichain Cesàro failure rate:** the exact same pure stationary
feedback policy `π` keeps the multichain Cesàro limiting violation cost `(Q* c)(x)` equal to `0`
from every `x ∈ Kern S` against every randomized stationary adversary `y`. -/
theorem kern_purePolicy_zero_cesaro_cost [Nonempty A] (S : Sys X A W)
    (hadm : ∀ x, S.adm x = Set.univ) :
    ∃ π : X → A, ∀ x ∈ Kern S, ∀ (y : Matrix X W ℝ), IsStochasticMatrix y →
      (cesaroLimitMatrix (mgPolicyTransitionMatrix (viabilityKernel S) (purePolicyMatrix π) y) *ᵥ
        mgPolicyCost (violationCost S) (purePolicyMatrix π) y) x = 0 := by
  classical
  let π : X → A := fun z ↦
    if h : ∃ a, ∀ w ∈ S.adm z, S.F z a w ∈ Kern S then h.choose else Classical.arbitrary A
  have hπ_closed : ∀ z ∈ Kern S, ∀ w : W, S.F z (π z) w ∈ Kern S := fun z hz w ↦ by
    have h := (kern_inv S).2 z hz
    simp only [π, dite_eq_left h]
    exact h.choose_spec w (by rw [hadm]; trivial)
  refine ⟨π, fun x hx y hy ↦ ?_⟩
  let Q := mgPolicyTransitionMatrix (viabilityKernel S) (purePolicyMatrix π) y
  let c := mgPolicyCost (violationCost S) (purePolicyMatrix π) y
  have hQ : IsStochasticMatrix Q :=
    isStochasticMatrix_mgPolicyTransitionMatrix (isMarkovGameKernel_viabilityKernel S)
      (isStochasticMatrix_purePolicyMatrix π) hy
  have hpow : ∀ n : ℕ, ((Q ^ n) *ᵥ c) x = 0 := fun n ↦
    pow_mulVec_zero_on_closed (C := Kern S)
      (fun z hz ↦ mgPolicyCost_violation_eq_zero_of_mem ((kern_inv S).1 hz))
      (fun z hz z' hz' ↦ mgPolicyTransitionMatrix_pure_eq_zero_outside hπ_closed y hz hz') n x hx
  have havg : ∀ n : ℕ, (cesaroAvgMatrix Q n *ᵥ c) x = 0 := fun n ↦ by
    rw [cesaroAvgMatrix_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.sum_mulVec, Finset.sum_apply]
    simp [hpow]
  have htend := (tendsto_pi_nhds.mp (tendsto_cesaroAvgMatrix_mulVec hQ c)) x
  simp_rw [havg] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- **Worst-case opponent payoff vanishes on `Kern S`:** against any randomized stationary
adversary `y`, the discounted violation cost is non-negative everywhere and identically `0` on
`Kern S` under the pure kernel feedback policy `π`, so `π` attains the exact global minimax floor
`0` at every `x ∈ Kern S`. -/
theorem kern_unregularized_worstCase_zero [Nonempty A] [Nonempty W] (S : Sys X A W)
    (hadm : ∀ x, S.adm x = Set.univ) :
    ∃ π : X → A,
      (∀ (xMat : Matrix X A ℝ) (y : Matrix X W ℝ), IsStochasticMatrix xMat → IsStochasticMatrix y →
        ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ x : X,
          0 ≤ mgRegPolicyValue (viabilityKernel S) (violationCost S) (fun _ ↦ 0) (fun _ ↦ 0)
            γ 0 xMat y x) ∧
      (∀ x ∈ Kern S, ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
        sSup ((fun y ↦ mgRegPolicyValue (viabilityKernel S) (violationCost S)
          (fun _ ↦ 0) (fun _ ↦ 0) γ 0 (purePolicyMatrix π) y x) '' {y | IsStochasticMatrix y}) = 0) := by
  obtain ⟨π, hπ⟩ := kern_purePolicy_zero_discounted_cost S hadm
  refine ⟨π, fun xMat y hx hy γ hγ₀ hγ₁ x ↦ ?_, fun x hx γ hγ₀ hγ₁ ↦ ?_⟩
  · have hM := isStochasticMatrix_mgPolicyTransitionMatrix (isMarkovGameKernel_viabilityKernel S) hx hy
    have hc_nn : ∀ z, 0 ≤ (mgPolicyCost (violationCost S) xMat y +
        (0 : ℝ) • mgRegTerm (fun _ ↦ 0) (fun _ ↦ 0) xMat y) z := fun z ↦ by
      simp only [zero_smul, add_zero, mgPolicyCost_apply]
      exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun w _ ↦
        mul_nonneg (mul_nonneg (hx.nonneg z a) (hy.nonneg z w)) (violationCost_nonneg S z a w)
    exact one_sub_smul_inv_mulVec_nonneg hM hγ₀ hγ₁ hc_nn x
  · obtain ⟨w₀⟩ := ‹Nonempty W›
    classical
    let y₀ : Matrix X W ℝ := Matrix.of fun _ w ↦ if w = w₀ then 1 else 0
    have hy₀ : IsStochasticMatrix y₀ := by
      classical
      rw [isStochasticMatrix_iff]
      refine ⟨fun _ w ↦ by simp only [y₀, Matrix.of_apply]; split_ifs <;> norm_num,
        fun _ ↦ by simp [y₀]⟩
    have himg : ((fun y ↦ mgRegPolicyValue (viabilityKernel S) (violationCost S)
        (fun _ ↦ 0) (fun _ ↦ 0) γ 0 (purePolicyMatrix π) y x) '' {y | IsStochasticMatrix y}) = {0} := by
      ext r
      simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hπ x hx y hy γ hγ₀ hγ₁
      · rintro rfl; exact ⟨y₀, hy₀, hπ x hx y₀ hy₀ γ hγ₀ hγ₁⟩
    rw [himg, csSup_singleton]

end ViabilityMarkovGame

/-! ### 2. Blackwell safety optimality and Cesàro viability rate -/

section BlackwellViability

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Blackwell optimal safety policy theorem:** for any finite-state, finite-action controlled
MDP with nonempty action sets and target safe set `K : Set S`, there exists a pure stationary
policy `d : ∀ s, A s` that is Blackwell optimal for the safety indicator reward `1_K`, hence
maximizes the multichain Cesàro long-run safety rate over all randomized stationary policies and
obeys the multichain Howard gain–bias Bellman inequalities. -/
theorem exists_blackwell_optimal_safety_policy {A : S → Type*} [∀ s, Fintype (A s)]
    [∀ s, DecidableEq (A s)] [∀ s, Nonempty (A s)]
    {q : ∀ s, A s → S → ℝ} (hq : IsStateDepMDPKernel q) (K : Set S) :
    let r : ∀ s, A s → ℝ := fun s _ ↦ by classical exact if s ∈ K then 1 else 0
    ∃ d : ∀ s, A s,
      IsBlackwellOptimalPolicy q r (stateDepPurePolicy d) ∧
      (∀ f', IsStateDepPolicy f' → ∀ s,
        (cesaroLimitMatrix (stateDepMDPMatrix q f') *ᵥ stateDepMDPReward r f') s ≤
          (cesaroLimitMatrix (stateDepMDPMatrix q (stateDepPurePolicy d)) *ᵥ
            stateDepMDPReward r (stateDepPurePolicy d)) s) ∧
      (∀ s (a : A s),
        let Q := stateDepMDPMatrix q (stateDepPurePolicy d)
        let rf := stateDepMDPReward r (stateDepPurePolicy d)
        let φ := cesaroLimitMatrix Q *ᵥ rf
        let h := deviationMatrix Q *ᵥ rf
        (∑ s', q s a s' * φ s' ≤ φ s) ∧
          (∑ s', q s a s' * φ s' = φ s → r s a + ∑ s', q s a s' * h s' ≤ φ s + h s)) := by
  intro r
  obtain ⟨d, hd⟩ := exists_pure_isBlackwellOptimalPolicy hq r
  exact ⟨d, hd, fun f' hf' s ↦ cesaroGain_le_of_isBlackwellOptimalPolicy hq hd hf' s,
    fun s a ↦ gain_bias_bellman_of_isBlackwellOptimalPolicy hq hd s a⟩

/-- Deterministic single-controller OWRV system viewed as a state-dependent MDP kernel. -/
def detMDPKernel {A : Type*} (F : S → A → S) : ∀ _ : S, A → S → ℝ :=
  fun s a s' ↦ if s' = F s a then 1 else 0

theorem isStateDepMDPKernel_detMDPKernel {A : Type*} (F : S → A → S) :
    IsStateDepMDPKernel (detMDPKernel F) := fun s a ↦
  ⟨fun s' ↦ by simp only [detMDPKernel]; split_ifs <;> norm_num, by simp [detMDPKernel]⟩

/-- **Deterministic viability kernel → Blackwell Cesàro safety rate `1`:** for a deterministic
controlled system `F : S → A → S` with safe set `K`, every state `s ∈ Kern ⟨fun x a _ ↦ F x a,
fun _ ↦ Set.univ, K⟩` achieves exact multichain Cesàro safety rate `= 1` under ANY Blackwell-optimal
policy `f` for the safety indicator reward `1_K`. (Contrapositively, a Blackwell Cesàro safety rate
strictly below `1` certifies `s ∉ Kern`.) -/
theorem kern_implies_blackwell_cesaro_safety_one {A : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] (F : S → A → S) (K : Set S)
    {f : S → A → ℝ}
    (hf : IsBlackwellOptimalPolicy (detMDPKernel F)
      (fun s _ ↦ by classical exact if s ∈ K then 1 else 0) f)
    {s : S} (hs : s ∈ Kern (⟨fun x a (_ : Unit) ↦ F x a, fun _ ↦ Set.univ, K⟩ : Sys S A Unit)) :
    (cesaroLimitMatrix (stateDepMDPMatrix (detMDPKernel F) f) *ᵥ
      stateDepMDPReward (fun z (_ : A) ↦ by classical exact if z ∈ K then 1 else 0) f) s = 1 := by
  classical
  let Sys₀ : Sys S A Unit := ⟨fun x a _ ↦ F x a, fun _ ↦ Set.univ, K⟩
  let r : S → A → ℝ := fun z _ ↦ if z ∈ K then 1 else 0
  have hq := isStateDepMDPKernel_detMDPKernel F
  -- Upper bound ≤ 1 since Q_f^* is row-stochastic and r ≤ 1
  have hQf : IsStochasticMatrix (stateDepMDPMatrix (detMDPKernel F) f) :=
    isStochasticMatrix_stateDepMDPMatrix hq hf.1
  have hLim : IsStochasticMatrix (cesaroLimitMatrix (stateDepMDPMatrix (detMDPKernel F) f)) :=
    isStochasticMatrix_cesaroLimitMatrix hQf
  have hle1 : (cesaroLimitMatrix (stateDepMDPMatrix (detMDPKernel F) f) *ᵥ
      stateDepMDPReward r f) s ≤ 1 := by
    have hr_le : ∀ z, stateDepMDPReward r f z ≤ 1 := fun z ↦ by
      rw [stateDepMDPReward_apply]
      calc ∑ a, f z a * r z a ≤ ∑ a, f z a * 1 :=
            Finset.sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_left (by simp only [r]; split_ifs <;> norm_num) (hf.1.nonneg z a)
        _ = 1 := by simp [(hf.1.sum_eq_one z)]
    calc (cesaroLimitMatrix (stateDepMDPMatrix (detMDPKernel F) f) *ᵥ stateDepMDPReward r f) s
        = ∑ z, cesaroLimitMatrix (stateDepMDPMatrix (detMDPKernel F) f) s z *
            stateDepMDPReward r f z := rfl
      _ ≤ ∑ z, cesaroLimitMatrix (stateDepMDPMatrix (detMDPKernel F) f) s z * 1 :=
            Finset.sum_le_sum fun z _ ↦
              mul_le_mul_of_nonneg_left (hr_le z) (hLim.nonneg s z)
      _ = 1 := by simp only [mul_one]; exact hLim.row_sum s
  -- Lower bound ≥ 1 by comparing against the pure kernel-preserving feedback policy
  let d : S → A := fun z ↦
    if h : ∃ a, ∀ u ∈ Sys₀.adm z, Sys₀.F z a u ∈ Kern Sys₀ then h.choose else Classical.arbitrary A
  have hd_closed : ∀ z ∈ Kern Sys₀, F z (d z) ∈ Kern Sys₀ := fun z hz ↦ by
    have h := (kern_inv Sys₀).2 z hz
    simp only [d, dite_eq_left h]
    exact h.choose_spec () trivial
  let Qd := stateDepMDPMatrix (detMDPKernel F) (stateDepPurePolicy d)
  let rd := stateDepMDPReward r (stateDepPurePolicy d)
  have hQd : IsStochasticMatrix Qd :=
    isStochasticMatrix_stateDepMDPMatrix hq (isStateDepPolicy_stateDepPurePolicy d)
  have hrd_one : ∀ z ∈ Kern Sys₀, rd z = 1 := fun z hz ↦ by
    have hzK : z ∈ K := (kern_inv Sys₀).1 hz
    simp [rd, stateDepMDPReward_apply, stateDepPurePolicy, r, hzK]
  have hQd_step : ∀ z ∈ Kern Sys₀, ∀ v : S → ℝ, (Qd *ᵥ v) z = v (F z (d z)) := fun z _ v ↦ by
    simp only [mulVec, dotProduct, Qd, stateDepMDPMatrix_apply, stateDepPurePolicy, detMDPKernel]
    simp
    rw [Finset.sum_eq_single (F z (d z))]
    · rw [Finset.sum_eq_single (d z)]
      · simp
      · intro a _ ha
        have h2 : ¬ (d z = a) := fun h ↦ ha h.symm
        simp [h2]
      · simp
    · intro x _ hx
      refine mul_eq_zero_of_left (Finset.sum_eq_zero fun a _ ↦ ?_) _
      by_cases ha : d z = a
      · have h1 : x ≠ F z a := by rw [← ha]; exact hx
        simp [h1]
      · simp [ha]
    · simp
  have hpow_one : ∀ n : ℕ, ∀ z ∈ Kern Sys₀, ((Qd ^ n) *ᵥ rd) z = 1 := fun n ↦ by
    induction n with
    | zero => intro z hz; simp [hrd_one z hz]
    | succ n ih =>
      intro z hz
      rw [pow_succ', ← mulVec_mulVec, hQd_step z hz]
      exact ih (F z (d z)) (hd_closed z hz)
  have havg_one : ∀ n : ℕ, (cesaroAvgMatrix Qd n *ᵥ rd) s = 1 := fun n ↦ by
    rw [cesaroAvgMatrix_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.sum_mulVec, Finset.sum_apply]
    have hsum : ∑ m ∈ Finset.range (n + 1), ((Qd ^ m) *ᵥ rd) s = (n + 1 : ℝ) := by
      simp [hpow_one _ s hs]
    rw [hsum, inv_mul_cancel₀ (Nat.cast_add_one_pos n).ne']
  have hgain_d : (cesaroLimitMatrix Qd *ᵥ rd) s = 1 := by
    have htend := (tendsto_pi_nhds.mp (tendsto_cesaroAvgMatrix_mulVec hQd rd)) s
    simp_rw [havg_one] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hge1 : 1 ≤ (cesaroLimitMatrix (stateDepMDPMatrix (detMDPKernel F) f) *ᵥ
      stateDepMDPReward r f) s := by
    rw [← hgain_d]
    exact cesaroGain_le_of_isBlackwellOptimalPolicy hq hf (isStateDepPolicy_stateDepPurePolicy d) s
  exact le_antisymm hle1 hge1

end BlackwellViability

/-! ### 3. Shapley strong duality and zero global Nash duality gap -/

section ShapleyDualityBridge

/-- **Shapley strong duality with zero global Nash duality gap:** whenever every stage game of a
regularized discounted Markov game admits a simplex saddle point with value `Φ M`, there exist
stationary stochastic policies `(x*, y*)` attaining `mgOptimalValue P c γ Φ`, exact strong
minimax–maximin equality at every state, AND exact `mgDualityGap P c wA wB γ τ x* y* = 0`. -/
theorem shapley_saddle_zero_duality_gap
    {S A B : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (c : S → A → B → ℝ) {wA : (A → ℝ) → ℝ} {wB : (B → ℝ) → ℝ}
    (hwA : ∃ CA, ∀ p, IsProbDist p → |wA p| ≤ CA)
    (hwB : ∃ CB, ∀ q, IsProbDist q → |wB q| ≤ CB)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (τ : ℝ) {Φ : Matrix A B ℝ → ℝ}
    (hstage : ∀ M : Matrix A B ℝ, ∃ p, IsProbDist p ∧ ∃ q, IsProbDist q ∧
      IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
        (fun p q ↦ (∑ a, ∑ b, p a * M a b * q b) + τ * wA p - τ * wB q) p q ∧
      (∑ a, ∑ b, p a * M a b * q b) + τ * wA p - τ * wB q = Φ M) :
    ∃ xstar : Matrix S A ℝ, ∃ ystar : Matrix S B ℝ,
      IsStochasticMatrix xstar ∧ IsStochasticMatrix ystar ∧
      mgRegPolicyValue P c wA wB γ τ xstar ystar = mgOptimalValue P c γ Φ ∧
      mgDualityGap P c wA wB γ τ xstar ystar = 0 ∧
      ∀ s : S,
        GameTheory.minimaxValue {x | IsStochasticMatrix x} {y | IsStochasticMatrix y}
          (fun x y ↦ mgRegPolicyValue P c wA wB γ τ x y s) = mgOptimalValue P c γ Φ s ∧
        GameTheory.maximinValue {x | IsStochasticMatrix x} {y | IsStochasticMatrix y}
          (fun x y ↦ mgRegPolicyValue P c wA wB γ τ x y s) = mgOptimalValue P c γ Φ s := by
  obtain ⟨xstar, ystar, hxstar, hystar, hval, hsaddle, hminmax⟩ :=
    exists_stationary_saddle_of_stage_saddle hP c hwA hwB hγ₀ hγ₁ τ hstage
  have hgap : mgDualityGap P c wA wB γ τ xstar ystar = 0 :=
    (mgDualityGap_eq_zero_iff hP c hwA hwB hγ₀ hγ₁ τ hxstar hystar).mpr hsaddle
  exact ⟨xstar, ystar, hxstar, hystar, hval, hgap, hminmax⟩

end ShapleyDualityBridge

end OWRV.MarkovGameViabilityBridge
