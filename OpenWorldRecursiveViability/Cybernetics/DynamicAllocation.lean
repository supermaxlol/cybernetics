/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib.Order.FixedPoints
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic

/-!
# Dynamic allocation inside a reflexive viability state

The ship's state includes the material world, ontology, evidence, capabilities,
reserve, and current scenario catalogue. A transition may update all of them.
The viability kernel is the greatest region from which some affordable action
keeps every possible next state inside that region. A finite action menu then
lets us choose the highest-value action that preserves the kernel.
-/

namespace RDS.DynamicAllocation

/-- The represented world and the representation itself are both stateful.
Capabilities can include sensors, hull condition, reserves, wear, and upkeep
obligations. -/
structure ReflexiveShipState (W O V C S : Type*) [DecidableEq S] where
  world : W
  ontology : O
  evidence : V
  capabilities : C
  reserve : ℝ
  scenarios : Finset S

/-- `feasible` encodes current affordability and operating constraints. The
transition includes physical changes, evidence updates, ontology revisions,
and changes to the scenario catalogue. -/
structure Model (X A E : Type*) where
  safe : X → Prop
  admissible : X → E → Prop
  feasible : X → A → Prop
  next : X → A → E → X
  value : X → A → ℝ

/-- Robust one-step predecessor: the ship is safe now and has an affordable
action that keeps it in a candidate region under every disturbance. -/
def viabilityOperator {X A E : Type*} (m : Model X A E) (K : Set X) : Set X :=
  {x | m.safe x ∧ ∃ a, m.feasible x a ∧
    ∀ ξ, m.admissible x ξ → m.next x a ξ ∈ K}

noncomputable def viabilityMap {X A E : Type*} (m : Model X A E) : Set X →o Set X where
  toFun := viabilityOperator m
  monotone' := by
    intro K L hKL x hx
    rcases hx with ⟨hs, a, ha, hnext⟩
    exact ⟨hs, a, ha, fun ξ hξ => hKL (hnext ξ hξ)⟩

/-- Greatest robustly viable region for the supplied safety, affordability,
transition, and disturbance model. -/
noncomputable def viabilityKernel {X A E : Type*} (m : Model X A E) : Set X :=
  (viabilityMap m).gfp

theorem viabilityKernel_fixed {X A E : Type*} (m : Model X A E) :
    viabilityMap m (viabilityKernel m) = viabilityKernel m :=
  (viabilityMap m).map_gfp

def kernelAction {X A E : Type*} (m : Model X A E) (x : X) (a : A) : Prop :=
  m.feasible x a ∧ ∀ ξ, m.admissible x ξ → m.next x a ξ ∈ viabilityKernel m

/-- Every state in the kernel has at least one action that returns every
possible next state to the kernel. -/
theorem kernel_action_exists {X A E : Type*} (m : Model X A E) {x : X}
    (hx : x ∈ viabilityKernel m) : m.safe x ∧ ∃ a, kernelAction m x a := by
  have hx' : x ∈ viabilityOperator m (viabilityKernel m) := by
    change x ∈ viabilityMap m (viabilityKernel m)
    rw [viabilityKernel_fixed m]
    exact hx
  change m.safe x ∧ ∃ a, m.feasible x a ∧
    ∀ ξ, m.admissible x ξ → m.next x a ξ ∈ viabilityKernel m at hx'
  exact hx'

/-- Any region that is safe and can keep itself closed under all disturbances
is contained in the greatest viability kernel. -/
theorem invariant_subset_kernel {X A E : Type*} (m : Model X A E) (K : Set X)
    (hK : ∀ x ∈ K, m.safe x ∧ ∃ a, m.feasible x a ∧
      ∀ ξ, m.admissible x ξ → m.next x a ξ ∈ K) :
    K ⊆ viabilityKernel m := by
  apply (viabilityMap m).le_gfp
  intro x hx
  exact hK x hx

/-- A finite set of actions always contains a best action among the
kernel-preserving feasible actions, whenever at least one such action exists. -/
theorem exists_best_kernel_action {X A E : Type*} [Fintype A]
    (m : Model X A E) (x : X) (hex : ∃ a, kernelAction m x a) :
    ∃ a, kernelAction m x a ∧
      ∀ b, kernelAction m x b → m.value x b ≤ m.value x a := by
  classical
  let options : Finset A := Finset.univ.filter (fun a => kernelAction m x a)
  have hoptions : options.Nonempty := by
    rcases hex with ⟨a, ha⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image options (m.value x) hoptions
  refine ⟨a, (Finset.mem_filter.mp ha).2, ?_⟩
  intro b hb
  apply hmax b
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩

noncomputable def bestKernelAction {X A E : Type*} [Fintype A]
    (m : Model X A E) (x : X) (hex : ∃ a, kernelAction m x a) : A :=
  Classical.choose (exists_best_kernel_action m x hex)

theorem bestKernelAction_spec {X A E : Type*} [Fintype A]
    (m : Model X A E) (x : X) (hex : ∃ a, kernelAction m x a) :
    kernelAction m x (bestKernelAction m x hex) ∧
      ∀ b, kernelAction m x b → m.value x b ≤ m.value x (bestKernelAction m x hex) :=
  Classical.choose_spec (exists_best_kernel_action m x hex)

/-- The feedback policy re-evaluates the current state and chooses its best
kernel-preserving affordable action. -/
noncomputable def feedbackPolicy {X A E : Type*} [Fintype A] [Nonempty A]
    (m : Model X A E) : X → A := by
  classical
  exact fun x => if hx : x ∈ viabilityKernel m then
    bestKernelAction m x (kernel_action_exists m hx).2
    else Classical.choice ‹Nonempty A›

theorem feedbackPolicy_preserves {X A E : Type*} [Fintype A] [Nonempty A]
    (m : Model X A E) {x : X} (hx : x ∈ viabilityKernel m) :
    kernelAction m x (feedbackPolicy m x) := by
  classical
  have hspec := bestKernelAction_spec m x (kernel_action_exists m hx).2
  simpa [feedbackPolicy, hx] using hspec.1

theorem feedbackPolicy_best {X A E : Type*} [Fintype A] [Nonempty A]
    (m : Model X A E) {x : X} (hx : x ∈ viabilityKernel m) {b : A}
    (hb : kernelAction m x b) :
    m.value x b ≤ m.value x (feedbackPolicy m x) := by
  classical
  have hspec := bestKernelAction_spec m x (kernel_action_exists m hx).2
  simpa [feedbackPolicy, hx] using hspec.2 b hb

def trajectory {X A E : Type*} (m : Model X A E) (π : X → A)
    (x₀ : X) (ξ : ℕ → E) : ℕ → X
  | 0 => x₀
  | n + 1 => m.next (trajectory m π x₀ ξ n) (π (trajectory m π x₀ ξ n)) (ξ n)

/-- Starting in the greatest viability kernel, the state-feedback investment
policy remains viable forever for every disturbance sequence. -/
theorem trajectory_stays_viable {X A E : Type*} [Fintype A] [Nonempty A]
    (m : Model X A E) (x₀ : X) (h₀ : x₀ ∈ viabilityKernel m) (ξ : ℕ → E) :
    (∀ n, m.admissible (trajectory m (feedbackPolicy m) x₀ ξ n) (ξ n)) →
    ∀ n, trajectory m (feedbackPolicy m) x₀ ξ n ∈ viabilityKernel m := by
  intro hξ n
  induction n with
  | zero => exact h₀
  | succ n ih =>
    simp only [trajectory]
    exact (feedbackPolicy_preserves m ih).2 (ξ n) (hξ n)

end RDS.DynamicAllocation
