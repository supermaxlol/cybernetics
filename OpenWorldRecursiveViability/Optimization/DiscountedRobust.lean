/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-!
# Finite discounted robust control

This is the reusable discounted minimax result developed in the ROIE scenario
work. A controller chooses an action, an adversary chooses an admissible
outcome, and the state changes. Under a finite state/action/outcome model and
discount factor in `[0, 1)`, the Bellman operator has a unique fixed point;
its stationary policy minimizes worst-case discounted lifetime cost even
against history-dependent policies.
-/

namespace OWRV.DiscountedRobust

noncomputable section
open Finset Function Filter

variable {V : Type*} [Fintype V]
  (A : V → Type*) (W : (x : V) → A x → Type*)
  [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
  [∀ x a, Fintype (W x a)] [∀ x a, Nonempty (W x a)]
  (next : (x : V) → (a : A x) → W x a → V)
  (cost : (x : V) → (a : A x) → W x a → ℝ)
  (β : ℝ)

/-- Worst continuation cost for a particular action. -/
def worst (f : V → ℝ) (x : V) (a : A x) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun w : W x a => cost x a w + β * f (next x a w))

/-- Choose the action with the least worst continuation cost. -/
def best (f : V → ℝ) (x : V) : A x :=
  Classical.choose (Finset.exists_min_image Finset.univ
    (worst A W next cost β f x) Finset.univ_nonempty)

omit [Fintype V] in
theorem best_le (f : V → ℝ) (x : V) (a : A x) :
    worst A W next cost β f x (best A W next cost β f x) ≤
      worst A W next cost β f x a :=
  (Classical.choose_spec (Finset.exists_min_image Finset.univ
    (worst A W next cost β f x) Finset.univ_nonempty)).2 a (Finset.mem_univ a)

/-- One step of discounted minimax dynamic programming. -/
def bellman (f : V → ℝ) (x : V) : ℝ :=
  worst A W next cost β f x (best A W next cost β f x)

omit [Fintype V] in
theorem bellman_le_shift (hβ : 0 ≤ β) {f g : V → ℝ} {d : ℝ}
    (h : ∀ x, f x ≤ g x + d) (x : V) :
    bellman A W next cost β f x ≤ bellman A W next cost β g x + β * d := by
  let a := best A W next cost β g x
  calc
    bellman A W next cost β f x ≤ worst A W next cost β f x a :=
      best_le A W next cost β f x a
    _ ≤ bellman A W next cost β g x + β * d := by
      unfold worst
      apply Finset.sup'_le
      intro w _
      have hw : cost x a w + β * g (next x a w) ≤
          bellman A W next cost β g x :=
        Finset.le_sup' (fun w : W x a => cost x a w + β * g (next x a w))
          (Finset.mem_univ w)
      have hh := mul_le_mul_of_nonneg_left (h (next x a w)) hβ
      linarith

theorem bellman_dist_le (hβ : 0 ≤ β) (f g : V → ℝ) :
    dist (bellman A W next cost β f) (bellman A W next cost β g) ≤
      β * dist f g := by
  apply (dist_pi_le_iff (mul_nonneg hβ dist_nonneg)).2
  intro x
  rw [Real.dist_eq]
  apply abs_le.mpr
  have hfg (y : V) : f y ≤ g y + dist f g := by
    have h := dist_le_pi_dist f g y
    rw [Real.dist_eq] at h
    linarith [le_abs_self (f y - g y)]
  have hgf (y : V) : g y ≤ f y + dist f g := by
    have h := dist_le_pi_dist f g y
    rw [Real.dist_eq] at h
    linarith [neg_le_of_abs_le h]
  have h1 := bellman_le_shift A W next cost β hβ hfg x
  have h2 := bellman_le_shift A W next cost β hβ hgf x
  constructor <;> linarith

theorem bellman_contracting (hβ : 0 ≤ β) (hβ' : β < 1) :
    ContractingWith ⟨β, hβ⟩ (bellman A W next cost β) := by
  refine ⟨?_, ?_⟩
  · exact_mod_cast hβ'
  · exact (lipschitzWith_iff_dist_le_mul).2
      (bellman_dist_le A W next cost β hβ)

/-- The unique fixed point of discounted minimax allocation. -/
def optimalValue (hβ : 0 ≤ β) (hβ' : β < 1) : V → ℝ :=
  (bellman_contracting A W next cost β hβ hβ').fixedPoint
    (bellman A W next cost β)

theorem optimalValue_fixed (hβ : 0 ≤ β) (hβ' : β < 1) :
    bellman A W next cost β (optimalValue A W next cost β hβ hβ') =
      optimalValue A W next cost β hβ hβ' :=
  (bellman_contracting A W next cost β hβ hβ').fixedPoint_isFixedPt

theorem optimalValue_unique (hβ : 0 ≤ β) (hβ' : β < 1) {f : V → ℝ}
    (hf : bellman A W next cost β f = f) :
    f = optimalValue A W next cost β hβ hβ' :=
  (bellman_contracting A W next cost β hβ hβ').fixedPoint_unique hf

theorem value_iteration_converges (hβ : 0 ≤ β) (hβ' : β < 1)
    (f : V → ℝ) :
    Filter.Tendsto (fun n : ℕ => (bellman A W next cost β)^[n] f)
      Filter.atTop (nhds (optimalValue A W next cost β hβ hβ')) :=
  (bellman_contracting A W next cost β hβ hβ').tendsto_iterate_fixedPoint f

/-- Stationary action selected by the fixed-point value. -/
def optimalPolicy (hβ : 0 ≤ β) (hβ' : β < 1) (x : V) : A x :=
  best A W next cost β (optimalValue A W next cost β hβ hβ') x

theorem optimal_policy_bound (hβ : 0 ≤ β) (hβ' : β < 1) (x : V)
    (w : W x (optimalPolicy A W next cost β hβ hβ' x)) :
    cost x _ w + β * optimalValue A W next cost β hβ hβ'
        (next x _ w) ≤ optimalValue A W next cost β hβ hβ' x := by
  have h : cost x _ w + β * optimalValue A W next cost β hβ hβ'
      (next x _ w) ≤ bellman A W next cost β
        (optimalValue A W next cost β hβ hβ') x :=
    Finset.le_sup' (fun w : W x (optimalPolicy A W next cost β hβ hβ' x) =>
      cost x _ w + β * optimalValue A W next cost β hβ hβ'
        (next x _ w)) (Finset.mem_univ w)
  rwa [optimalValue_fixed] at h

def partialCost (β : ℝ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, β^i * c i

def lifetimeCost (β : ℝ) (c : ℕ → ℝ) : ℝ :=
  ∑' i, β^i * c i

theorem discounted_summable {β D : ℝ} {c : ℕ → ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) (hc : ∀ n, |c n| ≤ D) :
    Summable (fun n => β^n * c n) := by
  apply ((summable_geometric_of_lt_one hβ hβ').mul_right D).of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ n)]
  exact mul_le_mul_of_nonneg_left (hc n) (pow_nonneg hβ n)

theorem partial_upper {β : ℝ} {c v : ℕ → ℝ}
    (hβ : 0 ≤ β) (hs : ∀ n, c n + β * v (n+1) ≤ v n) (n : ℕ) :
    partialCost β c n + β^n * v n ≤ v 0 := by
  induction n with
  | zero => simp [partialCost]
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left (hs n) (pow_nonneg hβ n)
    simp only [partialCost, sum_range_succ, pow_succ] at *
    nlinarith only [h, ih]

theorem partial_lower {β : ℝ} {c v : ℕ → ℝ}
    (hβ : 0 ≤ β) (hs : ∀ n, v n ≤ c n + β * v (n+1)) (n : ℕ) :
    v 0 ≤ partialCost β c n + β^n * v n := by
  induction n with
  | zero => simp [partialCost]
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left (hs n) (pow_nonneg hβ n)
    simp only [partialCost, sum_range_succ, pow_succ] at *
    nlinarith only [h, ih]

theorem lifetime_upper {β D M : ℝ} {c v : ℕ → ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) (hc : ∀ n, |c n| ≤ D)
    (hv : ∀ n, |v n| ≤ M)
    (hs : ∀ n, c n + β * v (n+1) ≤ v n) :
    lifetimeCost β c ≤ v 0 := by
  have ht : Tendsto (partialCost β c) atTop (nhds (lifetimeCost β c)) :=
    (discounted_summable hβ hβ' hc).hasSum.tendsto_sum_nat
  have hr : Tendsto (fun n : ℕ => v 0 + β^n * M) atTop (nhds (v 0)) := by
    simpa using (tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ hβ').mul_const M))
  apply le_of_tendsto_of_tendsto ht hr
  filter_upwards [] with n
  have hp := partial_upper hβ hs n
  have hl := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hv n))
    (pow_nonneg hβ n)
  linarith

theorem lifetime_lower {β D M : ℝ} {c v : ℕ → ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) (hc : ∀ n, |c n| ≤ D)
    (hv : ∀ n, |v n| ≤ M)
    (hs : ∀ n, v n ≤ c n + β * v (n+1)) :
    v 0 ≤ lifetimeCost β c := by
  have ht : Tendsto (partialCost β c) atTop (nhds (lifetimeCost β c)) :=
    (discounted_summable hβ hβ' hc).hasSum.tendsto_sum_nat
  have hr : Tendsto (fun n : ℕ => v 0 - β^n * M) atTop (nhds (v 0)) := by
    simpa using (tendsto_const_nhds.sub
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ hβ').mul_const M))
  apply le_of_tendsto_of_tendsto hr ht
  filter_upwards [] with n
  have hp := partial_lower hβ hs n
  have hl := mul_le_mul_of_nonneg_left
    ((le_abs_self (v n)).trans (hv n)) (pow_nonneg hβ n)
  linarith

abbrev Strategy := List V → (x : V) → A x
abbrev Response := List V → (x : V) → (a : A x) → W x a

/-- Histories are stored most recent first; the state remains an explicit
argument so a policy can use both its inherited record and current condition. -/
def path (π : Strategy A) (ω : Response A W) (x₀ : V) :
    ℕ → List V × V
  | 0 => ([], x₀)
  | n+1 =>
    let (hist, x) := path π ω x₀ n
    let a := π hist x
    (x :: hist, next x a (ω hist x a))

def stageCost (π : Strategy A) (ω : Response A W) (x₀ : V) (n : ℕ) : ℝ :=
  let (hist, x) := path A W next π ω x₀ n
  let a := π hist x
  cost x a (ω hist x a)

def stationary (hβ : 0 ≤ β) (hβ' : β < 1) : Strategy A :=
  fun _ x => optimalPolicy A W next cost β hβ hβ' x

theorem finite_abs_bound {I : Type*} [Finite I] (f : I → ℝ) :
    ∃ M : ℝ, ∀ i, |f i| ≤ M := by
  obtain ⟨M, hM⟩ := Finite.bddAbove_range (fun i => |f i|)
  exact ⟨M, fun i => hM ⟨i, rfl⟩⟩

theorem exists_adverse (hβ : 0 ≤ β) (hβ' : β < 1) (x : V) (a : A x) :
    ∃ w : W x a,
      optimalValue A W next cost β hβ hβ' x ≤
        cost x a w + β * optimalValue A W next cost β hβ hβ'
          (next x a w) := by
  have h := best_le A W next cost β
    (optimalValue A W next cost β hβ hβ') x a
  change bellman A W next cost β
    (optimalValue A W next cost β hβ hβ') x ≤ _ at h
  rw [optimalValue_fixed] at h
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty (α := W x a))
    (fun w : W x a => cost x a w + β * optimalValue A W next cost β hβ hβ'
      (next x a w))
  refine ⟨w, ?_⟩
  simpa only [worst, hw] using h

/-- The stationary Bellman policy is no worse than the fixed-point value
against every admissible response sequence. -/
theorem stationary_upper (hβ : 0 ≤ β) (hβ' : β < 1) (x₀ : V)
    (ω : Response A W) :
    lifetimeCost β (stageCost A W next cost
      (stationary A W next cost β hβ hβ') ω x₀) ≤
      optimalValue A W next cost β hβ hβ' x₀ := by
  obtain ⟨D, hD⟩ := finite_abs_bound
    (fun z : (Σ x : V, Σ a : A x, W x a) => cost z.1 z.2.1 z.2.2)
  obtain ⟨M, hM⟩ := finite_abs_bound (optimalValue A W next cost β hβ hβ')
  let π := stationary A W next cost β hβ hβ'
  apply lifetime_upper (D := D) (M := M)
    (v := fun n => optimalValue A W next cost β hβ hβ'
      (path A W next π ω x₀ n).2) hβ hβ'
  · intro n
    exact hD ⟨(path A W next π ω x₀ n).2,
      π (path A W next π ω x₀ n).1 (path A W next π ω x₀ n).2,
      ω (path A W next π ω x₀ n).1 (path A W next π ω x₀ n).2
        (π (path A W next π ω x₀ n).1 (path A W next π ω x₀ n).2)⟩
  · intro n
    exact hM _
  · intro n
    let hist := (path A W next π ω x₀ n).1
    let x := (path A W next π ω x₀ n).2
    change cost x (optimalPolicy A W next cost β hβ hβ' x) _ +
      β * optimalValue A W next cost β hβ hβ'
        (next x _ _) ≤ optimalValue A W next cost β hβ hβ' x
    exact optimal_policy_bound A W next cost β hβ hβ' x _

/-- For any history-dependent strategy, an admissible response can attain at
least the minimax discounted lifetime cost. -/
theorem adversarial_lower (hβ : 0 ≤ β) (hβ' : β < 1) (x₀ : V)
    (π : Strategy A) :
    ∃ ω : Response A W,
      optimalValue A W next cost β hβ hβ' x₀ ≤
        lifetimeCost β (stageCost A W next cost π ω x₀) := by
  let ω : Response A W := fun _ x a =>
    Classical.choose (exists_adverse A W next cost β hβ hβ' x a)
  obtain ⟨D, hD⟩ := finite_abs_bound
    (fun z : (Σ x : V, Σ a : A x, W x a) => cost z.1 z.2.1 z.2.2)
  obtain ⟨M, hM⟩ := finite_abs_bound (optimalValue A W next cost β hβ hβ')
  refine ⟨ω, ?_⟩
  apply lifetime_lower (D := D) (M := M)
    (v := fun n => optimalValue A W next cost β hβ hβ'
      (path A W next π ω x₀ n).2) hβ hβ'
  · intro n
    exact hD ⟨(path A W next π ω x₀ n).2,
      π (path A W next π ω x₀ n).1 (path A W next π ω x₀ n).2,
      ω (path A W next π ω x₀ n).1 (path A W next π ω x₀ n).2
        (π (path A W next π ω x₀ n).1 (path A W next π ω x₀ n).2)⟩
  · intro n
    exact hM _
  · intro n
    let hist := (path A W next π ω x₀ n).1
    let x := (path A W next π ω x₀ n).2
    change optimalValue A W next cost β hβ hβ' x ≤
      cost x (π hist x)
        (Classical.choose (exists_adverse A W next cost β hβ hβ' x (π hist x))) +
        β * optimalValue A W next cost β hβ hβ'
          (next x (π hist x)
            (Classical.choose (exists_adverse A W next cost β hβ hβ' x (π hist x))))
    exact Classical.choose_spec
      (exists_adverse A W next cost β hβ hβ' x (π hist x))

end
end OWRV.DiscountedRobust
