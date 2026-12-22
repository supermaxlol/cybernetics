/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.ROIE.JointStateRecursion

/-!
# A machine that revises its ontology and mathematical model

This layer makes the current ontology and model explicit state variables. The active model code
interprets the entire current configuration to assign meanings, recognize claims, select actions,
and predict the next configuration. A separate realization function gives the actual next
configuration. The joint revision rule receives the old state, whole-state prediction, and whole-state
outcome, then returns one new configuration containing the revised ontology, model, claim, and
governance state alongside the realized material and evidential outcomes.

The interpretation/revision interface is a fixed mathematical metalevel in this module. The
ontology and operational model being interpreted are endogenous and can change on every step. A
system whose revision procedure itself changes can be represented by putting its code in
`Governance` or `ModelCode`; Lean's checking logic remains the external metatheory.
-/

namespace OWRV.ROIE

open OWRV.RecursiveViability

universe u

/-- The complete configuration: physical and resource conditions, observations and evidence, claims,
the active ontology and model, and governance. All fields evolve together. -/
structure ReflexiveOntologyState
    (World Resource Observation Evidence Claim Ontology ModelCode Governance : Type u) where
  material : World
  resources : Resource
  observation : Observation
  evidence : Evidence
  claim : Claim
  ontology : Ontology
  activeModel : ModelCode
  governance : Governance

/-- An interpreter for a revisable ontology/model over whole joint states. It also supplies actual
world evolution and a joint revision rule. Prediction, action, meaning, recognition, and revision
can therefore depend on every component of the current configuration. -/
structure ReflexiveOntologyMachine
    (World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance : Type u) where
  meaning : ModelCode → Ontology →
    ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance →
    Concept → Meaning
  recognize : ModelCode → Ontology →
    ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance →
    Claim → InstitutionalStatus
  chooseAction : ModelCode → Ontology →
    ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance →
    Action
  predict : ModelCode → Ontology →
    ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance →
    Action → Disturbance →
    ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance
  realize :
    ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance →
    Action → Disturbance →
    ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance
  reviseOntology :
    ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance →
    ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance →
    ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance →
    Ontology
  reviseModel :
    ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance →
    ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance →
    ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance →
    ModelCode
  reviseClaim :
    ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance →
    ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance →
    ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance →
    Claim
  reviseGovernance :
    ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance →
    ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance →
    ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance →
    Governance
  admissible :
    ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance →
    Set Disturbance
  safe : World → Resource → Prop

/-- Meaning is computed using the currently active model, ontology, and full joint state. -/
def currentReflexiveMeaning
    {World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance : Type u}
    (machine : ReflexiveOntologyMachine World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance)
    (state : ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance)
    (concept : Concept) : Meaning :=
  machine.meaning state.activeModel state.ontology state concept

/-- Recognition uses the active model and ontology in the context of the complete current state. -/
def currentReflexiveRecognition
    {World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance : Type u}
    (machine : ReflexiveOntologyMachine World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance)
    (state : ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance)
    (claim : Claim) : InstitutionalStatus :=
  machine.recognize state.activeModel state.ontology state claim

/-- One step selects an action under the current definitions, compares a whole-state forecast with
the actual whole-state outcome, and revises the ontology/model/governance while installing the
realized material and evidential fields. -/
def reflexiveOntologyStep
    {World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance : Type u}
    (machine : ReflexiveOntologyMachine World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance)
    (state : ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance)
    (disturbance : Disturbance) :
    ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance :=
  let action := machine.chooseAction state.activeModel state.ontology state
  let predicted := machine.predict state.activeModel state.ontology state action disturbance
  let actual := machine.realize state action disturbance
  {
    material := actual.material
    resources := actual.resources
    observation := actual.observation
    evidence := actual.evidence
    claim := machine.reviseClaim state predicted actual
    ontology := machine.reviseOntology state predicted actual
    activeModel := machine.reviseModel state predicted actual
    governance := machine.reviseGovernance state predicted actual
  }

/-- The model/ontology in the next state are the jointly revised outputs computed from the old,
predicted, and actual full configurations. -/
theorem reflexiveOntologyStep_installs_joint_revision
    {World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance : Type u}
    (machine : ReflexiveOntologyMachine World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance)
    (state : ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance)
    (disturbance : Disturbance) :
    let action := machine.chooseAction state.activeModel state.ontology state
    let predicted := machine.predict state.activeModel state.ontology state action disturbance
    let actual := machine.realize state action disturbance
    (reflexiveOntologyStep machine state disturbance).ontology =
        machine.reviseOntology state predicted actual ∧
      (reflexiveOntologyStep machine state disturbance).activeModel =
        machine.reviseModel state predicted actual := by
  constructor <;> rfl

/-- Physical conditions in the next state come from the actual realization, not from the model's
forecast or its semantic revision. -/
theorem reflexiveOntologyStep_preserves_realized_material
    {World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance : Type u}
    (machine : ReflexiveOntologyMachine World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance)
    (state : ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance)
    (disturbance : Disturbance) :
    let action := machine.chooseAction state.activeModel state.ontology state
    (reflexiveOntologyStep machine state disturbance).material =
        (machine.realize state action disturbance).material ∧
      (reflexiveOntologyStep machine state disturbance).resources =
        (machine.realize state action disturbance).resources := by
  constructor <;> rfl

/-- After the revision, the next interpretation uses the revised ontology and model at the revised
whole-state configuration. -/
theorem next_meaning_uses_revised_definitions
    {World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance : Type u}
    (machine : ReflexiveOntologyMachine World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance)
    (state : ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance)
    (disturbance : Disturbance) (concept : Concept) :
    currentReflexiveMeaning machine (reflexiveOntologyStep machine state disturbance) concept =
      machine.meaning
        (reflexiveOntologyStep machine state disturbance).activeModel
        (reflexiveOntologyStep machine state disturbance).ontology
        (reflexiveOntologyStep machine state disturbance) concept := rfl

/-- Repeated self-revision is a standard recursive viability system over the complete configuration. -/
def reflexiveOntologySystem
    {World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance : Type u}
    (machine : ReflexiveOntologyMachine World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance) :
    Sys (ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance)
      Unit Disturbance where
  F := fun state _ disturbance => reflexiveOntologyStep machine state disturbance
  adm := machine.admissible
  K := {state | machine.safe state.material state.resources}

/-- Infinite recursive safety for the changing ontology/model state is characterized by its viability
kernel. -/
theorem reflexive_ontology_recursive_iff_kernel
    {World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance : Type u}
    (machine : ReflexiveOntologyMachine World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance)
    (state : ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance) :
    Recursive (reflexiveOntologySystem machine) state ↔
      state ∈ Kern (reflexiveOntologySystem machine) :=
  OWRV.RecursiveViability.recursive_iff _ state

/-- A controlled invariant that includes the model and ontology proves indefinite safety of the
entire reflexive process. Establishing such an invariant for a substantive application remains a
separate mathematical task. -/
theorem reflexive_ontology_invariant_gives_indefinite_safety
    {World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance : Type u}
    (machine : ReflexiveOntologyMachine World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance)
    (invariant : Set (ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance))
    (hInvariant : Inv (reflexiveOntologySystem machine) invariant)
    {state : ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance}
    (hState : state ∈ invariant) :
    Recursive (reflexiveOntologySystem machine) state := by
  apply (reflexive_ontology_recursive_iff_kernel machine state).2
  exact ⟨invariant, hInvariant, hState⟩

end OWRV.ROIE
