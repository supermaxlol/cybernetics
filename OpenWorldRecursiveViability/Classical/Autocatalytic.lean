/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Autocatalytic sets: closure, union, and the maximal RAF (N11)

Molecule types `M`, reactions `ρ`. Each reaction has reactants, products and catalysts (sets of
molecules). A food set `F` is given.

* `cl R` is the set of molecules generated from `F` by reactions in `R`: the least set that
  contains `F` and holds the products of every reaction in `R` whose reactants it holds.
* `R` is **RAF** (reflexively autocatalytic and food-generated) if every reaction in `R` has
  its reactants in `cl R` and at least one catalyst in `cl R`.

Results.
* `cl_mono`: more reactions generate more.
* `raf_sUnion`: any union of RAFs is a RAF.
* `maxRAF_raf`, `le_maxRAF`: the union of all RAFs inside a reaction set is itself a RAF, and it
  contains every RAF there. So a unique maximal RAF exists (Hordijk–Steel).

Nothing here says that life began with a RAF; that is an empirical hypothesis. Statements about
the set system.
-/

namespace OWRV.Autocatalytic

variable {M ρ : Type*} (F : Set M) (reac prod cat : ρ → Set M)

/-- Molecules generated from the food set by the reactions in `R`. -/
def cl (R : Set ρ) : Set M :=
  ⋂₀ {S | F ⊆ S ∧ ∀ r ∈ R, reac r ⊆ S → prod r ⊆ S}

theorem food_sub (R : Set ρ) : F ⊆ cl F reac prod R :=
  Set.subset_sInter fun _ h => h.1

theorem cl_closed {R : Set ρ} {r : ρ} (hr : r ∈ R) (h : reac r ⊆ cl F reac prod R) :
    prod r ⊆ cl F reac prod R :=
  Set.subset_sInter fun S hS => hS.2 r hr (h.trans (Set.sInter_subset_of_mem hS))

theorem cl_mono {R R' : Set ρ} (h : R ⊆ R') : cl F reac prod R ⊆ cl F reac prod R' :=
  Set.sInter_subset_sInter fun S hS => ⟨hS.1, fun r hr => hS.2 r (h hr)⟩

/-- Reflexively autocatalytic and food-generated. -/
def RAF (R : Set ρ) : Prop :=
  ∀ r ∈ R, reac r ⊆ cl F reac prod R ∧ ∃ c ∈ cat r, c ∈ cl F reac prod R

/-- **A union of RAFs is a RAF.** -/
theorem raf_sUnion {𝓡 : Set (Set ρ)} (h : ∀ R ∈ 𝓡, RAF F reac prod cat R) :
    RAF F reac prod cat (⋃₀ 𝓡) := by
  intro r hr
  obtain ⟨R, hR, hrR⟩ := Set.mem_sUnion.1 hr
  obtain ⟨h1, c, hc, hcl⟩ := h R hR r hrR
  have hm := cl_mono F reac prod (Set.subset_sUnion_of_mem hR)
  exact ⟨h1.trans hm, c, hc, hm hcl⟩

/-- The union of all RAFs inside the reaction set `T`. -/
def maxRAF (T : Set ρ) : Set ρ := ⋃₀ {R | R ⊆ T ∧ RAF F reac prod cat R}

/-- **The maximal RAF is a RAF.** -/
theorem maxRAF_raf (T : Set ρ) : RAF F reac prod cat (maxRAF F reac prod cat T) :=
  raf_sUnion F reac prod cat fun _ hR => hR.2

theorem maxRAF_sub (T : Set ρ) : maxRAF F reac prod cat T ⊆ T :=
  Set.sUnion_subset fun _ hR => hR.1

/-- **Every RAF inside `T` lies in the maximal one.** -/
theorem le_maxRAF {T R : Set ρ} (hT : R ⊆ T) (h : RAF F reac prod cat R) :
    R ⊆ maxRAF F reac prod cat T :=
  Set.subset_sUnion_of_mem ⟨hT, h⟩

end OWRV.Autocatalytic
