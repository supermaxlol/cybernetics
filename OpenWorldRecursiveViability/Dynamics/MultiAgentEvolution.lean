/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Core.RecursiveViability

/-!
# Other agents: guarantees, joint policies and agreements

World moves of `RecursiveViability.Sys` are the other agent's actions `b`.

* `joint_of_guarantee` — if I can stay viable whatever the other does, the pair can stay viable.
* `cooperation_needed` — the converse fails: a state with a viable joint policy and no individual
  guarantee.
* `agreement_helps` — an agreement that restricts the other agent's actions never shrinks my kernel.
* `agreement_is_necessary` — in the example, restricting the other agent is what creates the guarantee.
-/

namespace OWRV.MultiAgentEvolution
open RecursiveViability

variable {X A B : Type*}

/-- My system against an unrestricted other agent. -/
def solo (F : X → A → B → X) (K : Set X) : Sys X A B := ⟨F, fun _ => Set.univ, K⟩

/-- The pair acting as one controller. -/
def joint (F : X → A → B → X) (K : Set X) : Sys X (A × B) Unit :=
  ⟨fun x p _ => F x p.1 p.2, fun _ => Set.univ, K⟩

theorem joint_of_guarantee [Nonempty B] (F : X → A → B → X) (K : Set X) :
    Kern (solo F K) ⊆ Kern (joint F K) := by
  intro x hx
  refine ⟨Kern (solo F K), ⟨(kern_inv (solo F K)).1, fun y hy => ?_⟩, hx⟩
  obtain ⟨a, ha⟩ := (kern_inv (solo F K)).2 y hy
  exact ⟨(a, Classical.arbitrary B), fun _ _ => ha _ trivial⟩

/-- A shared store: alive (`true`) next step only if both contribute. -/
def commons : Bool → Bool → Bool → Bool := fun x a b => x && a && b

theorem cooperation_needed :
    true ∈ Kern (joint commons {x | x = true}) ∧ true ∉ Kern (solo commons {x | x = true}) := by
  constructor
  · refine ⟨{x | x = true}, ⟨le_rfl, ?_⟩, rfl⟩
    rintro x rfl
    exact ⟨(true, true), fun _ _ => rfl⟩
  · intro h
    have e := unrestricted_empty (solo commons {x | x = true})
      (fun x _ a => ⟨false, trivial, by simp [solo, commons]⟩)
    rw [e] at h; exact h

theorem agreement_helps (F : X → A → B → X) (K : Set X) (agr : X → Set B) :
    Kern (solo F K) ⊆ Kern ⟨F, agr, K⟩ :=
  kern_mono fun _ => Set.subset_univ _

theorem agreement_is_necessary :
    true ∈ Kern ⟨commons, fun _ => {true}, {x | x = true}⟩ ∧
      true ∉ Kern (solo commons {x | x = true}) := by
  refine ⟨⟨{x | x = true}, ⟨le_rfl, ?_⟩, rfl⟩, cooperation_needed.2⟩
  rintro x rfl
  exact ⟨true, fun w hw => by simp only [Set.mem_singleton_iff] at hw; subst hw; rfl⟩

end OWRV.MultiAgentEvolution
