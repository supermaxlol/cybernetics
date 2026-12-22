/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.ROIE.ReflexiveDynamics
import OpenWorldRecursiveViability.Core.RecursiveViability

/-!
# Reflexive ontology as a coupled whole-state recursion

Earlier ROIE layers factor the state into material, evidence, ontology, active model, and governance
components and update them in stages. This layer represents them as one joint configuration. Every
meaning, recognition, action, forecast, and realized transition is evaluated from the complete
current configuration. Revision receives the full predicted and realized next configurations and
returns one complete next configuration.

This avoids a built-in ceteris-paribus assumption. It allows all components to co-determine one
another. The structure alone does not prove that every component has a nonzero causal effect on every
other component; that requires explicit influence assumptions or evidence for a particular model.
-/

namespace OWRV.ROIE

open OWRV.RecursiveViability

universe u

/-- A system configuration carries material and resource conditions alongside observation,
evidence, claims, ontology, active model, and governance. An instance may use richer component types. -/
structure JointROIEConfiguration
    (Material Resource Observation Evidence Claim Ontology ActiveModel Governance : Type u) where
  material : Material
  resources : Resource
  observation : Observation
  evidence : Evidence
  claim : Claim
  ontology : Ontology
  activeModel : ActiveModel
  governance : Governance

/-- Every operation is indexed by the entire state. Forecast and realization each produce a whole
candidate next state; revision receives both and returns the complete next configuration. -/
structure JointStateModel
    (State Concept Meaning Claim Action Disturbance : Type u) where
  meaning : State → Concept → Meaning
  recognize : State → Claim → InstitutionalStatus
  chooseAction : State → Action
  predict : State → Action → Disturbance → State
  realize : State → Action → Disturbance → State
  reviseJointly : State → State → State → State
  admissible : State → Set Disturbance
  safe : State → Prop

/-- Forecast, actual evolution, and revision all see the same complete current configuration. The
revision law jointly constructs the next configuration from the current, predicted, and realized
whole states. -/
def jointStateStep
    {State Concept Meaning Claim Action Disturbance : Type u}
    (model : JointStateModel State Concept Meaning Claim Action Disturbance)
    (state : State) (disturbance : Disturbance) : State :=
  let action := model.chooseAction state
  let predicted := model.predict state action disturbance
  let realized := model.realize state action disturbance
  model.reviseJointly state predicted realized

/-- The joint recursion makes the active action endogenous to the full current state. -/
def jointStateSystem
    {State Concept Meaning Claim Action Disturbance : Type u}
    (model : JointStateModel State Concept Meaning Claim Action Disturbance) :
    Sys State Unit Disturbance where
  F := fun state _ disturbance => jointStateStep model state disturbance
  adm := model.admissible
  K := {state | model.safe state}

/-- The meaning of a concept is evaluated in the current whole configuration. -/
def stateDependentMeaning
    {State Concept Meaning Claim Action Disturbance : Type u}
    (model : JointStateModel State Concept Meaning Claim Action Disturbance)
    (state : State) (concept : Concept) : Meaning :=
  model.meaning state concept

/-- After a joint transition, meaning is evaluated in the newly returned whole configuration. -/
theorem meaning_is_recomputed_in_joint_next_state
    {State Concept Meaning Claim Action Disturbance : Type u}
    (model : JointStateModel State Concept Meaning Claim Action Disturbance)
    (state : State) (disturbance : Disturbance) (concept : Concept) :
    stateDependentMeaning model (jointStateStep model state disturbance) concept =
      model.meaning (jointStateStep model state disturbance) concept := rfl

/-- The revision function receives both the model's whole-state prediction and the actual whole-state
outcome generated from the same current state and action. -/
theorem joint_step_uses_prediction_and_realization
    {State Concept Meaning Claim Action Disturbance : Type u}
    (model : JointStateModel State Concept Meaning Claim Action Disturbance)
    (state : State) (disturbance : Disturbance) :
    jointStateStep model state disturbance =
      model.reviseJointly state
        (model.predict state (model.chooseAction state) disturbance)
        (model.realize state (model.chooseAction state) disturbance) := rfl

/-- For the joint self-revising system, recursive safety is exactly membership in its viability
kernel. The state includes every changing component, including the active ontology/model. -/
theorem joint_recursive_iff_kernel
    {State Concept Meaning Claim Action Disturbance : Type u}
    (model : JointStateModel State Concept Meaning Claim Action Disturbance)
    (state : State) :
    Recursive (jointStateSystem model) state ↔ state ∈ Kern (jointStateSystem model) :=
  OWRV.RecursiveViability.recursive_iff _ state

/-- Any controlled invariant over the entire coupled configuration proves indefinite safety of
that joint process. This does not construct the invariant. -/
theorem joint_invariant_gives_indefinite_safety
    {State Concept Meaning Claim Action Disturbance : Type u}
    (model : JointStateModel State Concept Meaning Claim Action Disturbance)
    (invariant : Set State)
    (hInvariant : Inv (jointStateSystem model) invariant)
    {state : State} (hState : state ∈ invariant) :
    Recursive (jointStateSystem model) state := by
  apply (joint_recursive_iff_kernel model state).2
  exact ⟨invariant, hInvariant, hState⟩

end OWRV.ROIE
