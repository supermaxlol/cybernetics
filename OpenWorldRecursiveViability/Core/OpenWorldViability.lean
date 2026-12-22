/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Core.GenerativeSelf

/-!
# Open-world recursive viability (milestone OWRV-1)

The earlier modules each fix one coordinate of the agent–world state and vary another. This module
gives them one frame and moves the five-organ claim inside it as a hypothesis that can be tested.

**The world class is a hidden coordinate.** An open-world system has one dynamics `F` and a family of
world classes `ω : Ω`. The class decides which world moves are admissible. The agent sees the state `x`
and never sees `ω`. The other coordinates of the state proposed for OWRV, z = (x, e, B, R, C)
(physical state, environment, belief, resources, capacities), can all be packed into `X`. The belief
coordinate is not packed: it is built by `GenerativeSelf.beliefSys`.

* `uviable_iff` — one strategy over observations is safe forever in every class of `Θ`, the class being
  fixed but unknown, **iff** the prior `Θ × {x}` is in the belief kernel. This is
  `GenerativeSelf.viable_iff_belief_kern` with the class made part of the hidden state.
* `sandwich` — switching adversary ⊆ fixed unknown class ⊆ known class:
  `Kern (switching Θ) ⊆ {x | UViable Θ x} ⊆ ⋂ ω ∈ Θ, Kern (known ω)`.
* `repeat_switching` / `repeat_unknown` — the first inclusion is strict. If the class is fixed, the
  agent can learn it from the past and survive. If the world may switch class at every step, nothing
  survives. The gap is the value of a **stationary world plus memory**.
* `blind_known` / `blind_unknown` — the second inclusion is strict. The agent survives in every class it
  knows, but no single strategy survives when the class is unknown and it must act before it can sense.
  The gap is the value of **identifying the class before committing**.
* `novelty_unviable` — if, at the current state, every action has a fatal move in some class still
  possible, the agent is not viable under that ignorance. This is `OpenWorld.open_world_incomplete`
  in kernel form: unmet novelty met before it can be sensed is fatal.

**An architecture is a testable predicate, not an axiom.** An architecture `P : Set X` is a property of
the state, for example "each of the five capacities is present". It is *necessary* in a world if every
viable state has it (`Kern ⊆ P`). It is *sufficient* if every safe state that has it is viable.

* `necessary_up` / `sufficient_down` — necessity transfers from a milder world to a harsher one
  (more admissible moves). Sufficiency transfers the other way. A necessity found in a benign lab holds
  in the wild; a sufficiency found in the lab does not.
* `not_necessary_iff` — a single viable state without the property refutes necessity.
* `benign_necessary_iff` — in a benign world (safe states stay safe whatever happens), only a property
  shared by every safe state is necessary. This generalises `OpenWorld.organ_not_universal`.
* `hostile_sufficient_iff` — in a world where every action has a fatal reply, no architecture is
  sufficient.
* `FiveOrgan`, `fiveOrgan_iff`, `fiveOrgan_refuted`, `fiveOrgan_up` — the Five-Organ hypothesis for a
  world: each of the five capacities read off the state is necessary. It is refuted by one viable state
  lacking one organ, and it transfers to harsher worlds.
* `kern_action_mono` — adding actions (for example reconfiguring capacities) never shrinks the
  kernel; any cost of reconfiguring has to be written into `F`.

Reading. The values that the five-organ story treats as organs show up here as gaps between kernels:
a memory gap (`repeat_*`) and a sensing gap (`blind_*`). Whether a real world class has those gaps,
and which capacities close them, is an empirical question about that class. Nothing in this module is
about a real organism. The kernel constructions are standard viability and safety-game theory.
-/

namespace OWRV.OpenWorldViability

open RecursiveViability GenerativeSelf

section Family

variable {Ω X A W : Type*}

/-- An open-world system: one dynamics; the world class `ω` decides the admissible moves. -/
structure OWSys (Ω X A W : Type*) where
  F : X → A → W → X
  adm : Ω → X → Set W
  K : Set X

variable (S : OWSys Ω X A W)

/-- The system when the class is known. -/
def known (ω : Ω) : Sys X A W := ⟨S.F, S.adm ω, S.K⟩

/-- The system when the world may use any class in `Θ` at every step (a switching adversary). -/
def switching (Θ : Set Ω) : Sys X A W := ⟨S.F, fun x => ⋃ ω ∈ Θ, S.adm ω x, S.K⟩

/-- The class as a fixed hidden coordinate; the agent observes `x` only. -/
def hidden : POSys (Ω × X) A W X where
  F := fun z a w => (z.1, S.F z.2 a w)
  adm := fun z => S.adm z.1 z.2
  K := {z | z.2 ∈ S.K}
  obs := Prod.snd

/-- Prior: the class is somewhere in `Θ`, the state is `x`. -/
def prior (Θ : Set Ω) (x : X) : Set (Ω × X) := Θ ×ˢ {x}

/-- Viable with the class fixed but unknown within `Θ`. -/
def UViable (Θ : Set Ω) (x : X) : Prop := prior Θ x ∈ Kern (beliefSys (hidden S))

/-- **Unknown class is hidden state.** -/
theorem uviable_iff [Nonempty A] (Θ : Set Ω) (x : X) :
    (∃ σ : Strat A X, ∀ n, ∀ z ∈ prior Θ x, HSafe (hidden S) n z σ) ↔ UViable S Θ x :=
  viable_iff_belief_kern (hidden S) (prior Θ x)

/-- Not knowing the class can only hurt. -/
theorem uviable_known {Θ : Set Ω} {x : X} (h : UViable S Θ x) {ω : Ω} (hω : ω ∈ Θ) :
    x ∈ Kern (known S ω) := by
  refine ⟨{y | ∃ B ∈ Kern (beliefSys (hidden S)), (ω, y) ∈ B}, ⟨?_, ?_⟩, prior Θ x, h, hω, rfl⟩
  · rintro y ⟨B, hB, hy⟩
    exact (kern_inv _).1 hB hy
  · rintro y ⟨B, hB, hy⟩
    obtain ⟨a, ha⟩ := (kern_inv _).2 B hB
    exact ⟨a, fun w hw => ⟨_, ha (S.F y a w) (Set.mem_univ _), ⟨(ω, y), hy, w, hw, rfl⟩, rfl⟩⟩

/-- A guarantee against a switching world is a guarantee under a fixed unknown class. -/
theorem switching_uviable {Θ : Set Ω} {x : X} (hx : x ∈ Kern (switching S Θ)) : UViable S Θ x := by
  refine ⟨{B | ∃ y ∈ Kern (switching S Θ), B ⊆ prior Θ y}, ⟨?_, ?_⟩, x, hx, subset_rfl⟩
  · rintro B ⟨y, hy, hB⟩ z hz
    have h2 : z.2 = y := (hB hz).2
    show z.2 ∈ S.K
    rw [h2]; exact (kern_inv _).1 hy
  · rintro B ⟨y, hy, hB⟩
    obtain ⟨a, ha⟩ := (kern_inv _).2 y hy
    refine ⟨a, fun o _ => ?_⟩
    by_cases ho : o ∈ Kern (switching S Θ)
    · refine ⟨o, ho, ?_⟩
      rintro z' ⟨⟨z, hz, w, _, rfl⟩, hobs⟩
      exact ⟨(hB hz).1, hobs⟩
    · refine ⟨y, hy, ?_⟩
      rintro z' ⟨⟨z, hz, w, hw, rfl⟩, hobs⟩
      exfalso; apply ho
      have h1 : z.1 ∈ Θ := (hB hz).1
      have h2 : z.2 = y := (hB hz).2
      have hw' : w ∈ S.adm z.1 y := h2 ▸ hw
      rw [← hobs]
      show S.F z.2 a w ∈ _
      rw [h2]
      exact ha w (Set.mem_biUnion h1 hw')

/-- **Sandwich:** switching world ⊆ fixed unknown class ⊆ every known class. -/
theorem sandwich {Θ : Set Ω} {x : X} :
    (x ∈ Kern (switching S Θ) → UViable S Θ x) ∧
      (UViable S Θ x → ∀ ω ∈ Θ, x ∈ Kern (known S ω)) :=
  ⟨switching_uviable S, fun h _ hω => uviable_known S h hω⟩

/-- **Novelty met before it can be sensed is fatal.** -/
theorem novelty_unviable {Θ : Set Ω} {x : X}
    (h : ∀ a, ∃ ω ∈ Θ, ∃ w ∈ S.adm ω x, S.F x a w ∉ S.K) : ¬ UViable S Θ x := by
  intro hv
  obtain ⟨a, ha⟩ := (kern_inv _).2 _ hv
  obtain ⟨ω, hω, w, hw, hout⟩ := h a
  exact hout ((kern_inv _).1 (ha (S.F x a w) (Set.mem_univ _)) ⟨⟨(ω, x), ⟨hω, rfl⟩, w, hw, rfl⟩, rfl⟩)

end Family

/-! ### The two gaps are real -/

/-- Memory gap: survive iff the action repeats the world's move, except on the first step. -/
def repeatW : OWSys Bool (Bool × Option Bool) Bool Bool where
  F := fun x a w => (x.1 && (x.2.isNone || a == w), some w)
  adm := fun ω _ => {ω}
  K := {x | x.1 = true}

theorem repeat_switching :
    ((true, none) : Bool × Option Bool) ∉ Kern (switching repeatW Set.univ) := by
  intro h
  obtain ⟨a, ha⟩ := (kern_inv _).2 _ h
  have h1 := ha true (Set.mem_biUnion (Set.mem_univ true) rfl)
  obtain ⟨b, hb⟩ := (kern_inv _).2 _ h1
  have h2 := (kern_inv _).1 (hb (!b) (Set.mem_biUnion (Set.mem_univ (!b)) rfl))
  revert h2
  cases a <;> cases b <;> simp [repeatW, switching]

theorem repeat_unknown : UViable repeatW Set.univ ((true, none) : Bool × Option Bool) := by
  refine ⟨{B | ∃ y : Bool × Option Bool, ∀ z ∈ B, z.2 = y ∧ y.1 = true ∧
      (y.2 = none ∨ y.2 = some z.1)}, ⟨?_, ?_⟩, (true, none), fun z hz => ⟨hz.2, rfl, Or.inl rfl⟩⟩
  · rintro B ⟨y, hy⟩ z hz
    obtain ⟨h1, h2, -⟩ := hy z hz
    show z.2.1 = true
    rw [h1]; exact h2
  · rintro B ⟨y, hy⟩
    refine ⟨y.2.getD false, fun o _ => ⟨o, ?_⟩⟩
    rintro z' ⟨⟨z, hz, w, hw, rfl⟩, hobs⟩
    obtain ⟨h1, h2, h3⟩ := hy z hz
    have hw' : w = z.1 := hw
    subst hw'
    refine ⟨hobs, ?_, Or.inr ?_⟩
    · rw [← hobs]
      show (z.2.1 && (z.2.2.isNone || y.2.getD false == z.1)) = true
      rw [h1, h2]
      rcases h3 with h3 | h3 <;> simp [h3]
    · rw [← hobs]; rfl

/-- Sensing gap: survive iff the first action already matches the class. -/
def blind : OWSys Bool Bool Bool Bool where
  F := fun x a w => x && (a == w)
  adm := fun ω _ => {ω}
  K := {x | x = true}

theorem blind_known (ω : Bool) : true ∈ Kern (known blind ω) := by
  refine ⟨{x | x = true}, ⟨fun _ h => h, fun x hx => ⟨ω, fun w hw => ?_⟩⟩, rfl⟩
  have hw' : w = ω := hw
  have hx' : x = true := hx
  subst hw' hx'
  show (true && (w == w)) = true
  simp

theorem blind_unknown : ¬ UViable blind Set.univ true :=
  novelty_unviable blind fun a => ⟨!a, trivial, !a, rfl, by cases a <;> simp [blind]⟩

/-- **Both inclusions of `sandwich` are strict in some world.** -/
theorem gaps_strict :
    (UViable repeatW Set.univ ((true, none) : Bool × Option Bool) ∧
        ((true, none) : Bool × Option Bool) ∉ Kern (switching repeatW Set.univ)) ∧
      ((∀ ω ∈ (Set.univ : Set Bool), true ∈ Kern (known blind ω)) ∧ ¬ UViable blind Set.univ true) :=
  ⟨⟨repeat_unknown, repeat_switching⟩, ⟨fun ω _ => blind_known ω, blind_unknown⟩⟩

/-! ### Architectures as testable predicates -/

section Architecture

variable {X A W : Type*}

/-- Every viable state has the property. -/
def Necessary (S : Sys X A W) (P : Set X) : Prop := Kern S ⊆ P

/-- Every safe state with the property is viable. -/
def Sufficient (S : Sys X A W) (P : Set X) : Prop := P ∩ S.K ⊆ Kern S

theorem necessary_up {F : X → A → W → X} {K : Set X} {adm adm' : X → Set W}
    (h : ∀ x, adm x ⊆ adm' x) {P : Set X} (hN : Necessary ⟨F, adm, K⟩ P) :
    Necessary ⟨F, adm', K⟩ P :=
  (kern_mono h).trans hN

theorem sufficient_down {F : X → A → W → X} {K : Set X} {adm adm' : X → Set W}
    (h : ∀ x, adm x ⊆ adm' x) {P : Set X} (hS : Sufficient ⟨F, adm', K⟩ P) :
    Sufficient ⟨F, adm, K⟩ P :=
  hS.trans (kern_mono h)

theorem not_necessary_iff (S : Sys X A W) (P : Set X) :
    ¬ Necessary S P ↔ ∃ x ∈ Kern S, x ∉ P :=
  Set.not_subset

/-- In a benign world the kernel is the whole safe set. -/
theorem benign_kern [Nonempty A] (S : Sys X A W)
    (hcl : ∀ x ∈ S.K, ∀ a, ∀ w ∈ S.adm x, S.F x a w ∈ S.K) : Kern S = S.K := by
  refine Set.Subset.antisymm (kern_inv S).1 fun x hx => ?_
  exact ⟨S.K, ⟨subset_rfl, fun y hy => ⟨Classical.arbitrary A, fun w hw => hcl y hy _ w hw⟩⟩, hx⟩

theorem benign_necessary_iff [Nonempty A] (S : Sys X A W)
    (hcl : ∀ x ∈ S.K, ∀ a, ∀ w ∈ S.adm x, S.F x a w ∈ S.K) (P : Set X) :
    Necessary S P ↔ S.K ⊆ P := by
  show Kern S ⊆ P ↔ _
  rw [benign_kern S hcl]

theorem hostile_sufficient_iff (S : Sys X A W)
    (h : ∀ x ∈ S.K, ∀ a, ∃ w ∈ S.adm x, S.F x a w ∉ S.K) (P : Set X) :
    Sufficient S P ↔ P ∩ S.K = ∅ := by
  show P ∩ S.K ⊆ Kern S ↔ _
  rw [unrestricted_empty S h, Set.subset_empty_iff]

/-- **The Five-Organ hypothesis for a world:** each of the five capacities, read off the state by
`organ`, is necessary. -/
def FiveOrgan (S : Sys X A W) (organ : X → Fin 5 → Prop) : Prop :=
  ∀ k, Necessary S {x | organ x k}

theorem fiveOrgan_iff (S : Sys X A W) (organ : X → Fin 5 → Prop) :
    FiveOrgan S organ ↔ Necessary S {x | ∀ k, organ x k} :=
  ⟨fun h _ hx k => h k hx, fun h _ _ hx => h hx _⟩

theorem fiveOrgan_refuted (S : Sys X A W) (organ : X → Fin 5 → Prop) :
    ¬ FiveOrgan S organ ↔ ∃ k, ∃ x ∈ Kern S, ¬ organ x k := by
  simp only [FiveOrgan, not_forall, Necessary, Set.not_subset, Set.mem_ofPred_eq]

theorem fiveOrgan_up {F : X → A → W → X} {K : Set X} {adm adm' : X → Set W}
    (h : ∀ x, adm x ⊆ adm' x) {organ : X → Fin 5 → Prop} (h5 : FiveOrgan ⟨F, adm, K⟩ organ) :
    FiveOrgan ⟨F, adm', K⟩ organ :=
  fun k => necessary_up h (h5 k)

/-- **More actions never shrink the kernel** (for example, actions that reconfigure capacities). -/
theorem kern_action_mono {A' : Type*} (S : Sys X A W) (S' : Sys X A' W) (ι : A → A')
    (hF : ∀ x a w, S'.F x (ι a) w = S.F x a w) (hadm : ∀ x, S'.adm x = S.adm x) (hK : S'.K = S.K) :
    Kern S ⊆ Kern S' := by
  rintro x ⟨C, ⟨hCK, hC⟩, hx⟩
  refine ⟨C, ⟨by rw [hK]; exact hCK, fun y hy => ?_⟩, hx⟩
  obtain ⟨a, ha⟩ := hC y hy
  exact ⟨ι a, fun w hw => by rw [hF]; exact ha w (by rw [← hadm]; exact hw)⟩

end Architecture

end OWRV.OpenWorldViability
