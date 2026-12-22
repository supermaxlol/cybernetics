/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.ROIE.ReflexiveDynamics

/-!
# A system whose active mathematical model is part of its state

Unlike `ReflexiveDynamics`, this layer stores the executable model itself in the evolving state.
The active model contains the ontology and recognition schemas as well as observation,
interpretation, action, claim-update, and transition functions. A fixed meta-level revision process
may propose and approve a replacement after new evidence arrives. The replacement governs later
steps. The meta-level proposal and approval rules remain fixed in this first formalization.
-/

namespace OWRV.ROIE

universe u

/-- An executable model packages semantics and the functions that govern system behavior. -/
structure ExecutableTheory
    (World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance : Type u) where
  version : Nat
  schemas : Institution → InstitutionalSchema Entity Category Attribute Claim Evidence
  observe : World → Resource → Observation
  interpret : Observation → Evidence
  updateClaim : Claim → Evidence → Claim
  chooseAction : World → Resource → Claim → Evidence →
    (Institution → InstitutionalStatus) → Action
  evolve : World → Resource → Action → Disturbance → World × Resource

/-- The full state now contains the currently active executable model. -/
structure SelfModelState
    (World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u) where
  material : World
  resources : Resource
  observation : Observation
  evidence : Evidence
  claim : Claim
  activeTheory : ExecutableTheory World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance
  governance : Governance

/-- A fixed meta-level mechanism proposes model revisions and governs their adoption. -/
structure ModelRevisionMechanism
    (World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u) where
  propose :
    SelfModelState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance →
    Evidence →
    ExecutableTheory World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance
  decide : Governance →
    SelfModelState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance →
    Evidence →
    ExecutableTheory World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance →
    RevisionDecision
  updateGovernance : Governance → RevisionDecision → Governance

/-- The candidate advances the model version and has internally aligned institutional schemas. -/
def WellFormedTheoryRevision
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance : Type u}
    (current proposed : ExecutableTheory World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance) : Prop :=
  current.version < proposed.version ∧ CoherentSchemas proposed.schemas

/-- The model package changes only after approval; otherwise the active model is retained. -/
def enactTheoryRevision
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance : Type u}
    (current proposed : ExecutableTheory World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance)
    (decision : RevisionDecision) :
    ExecutableTheory World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance :=
  match decision with
  | .approved => proposed
  | .rejected | .contested | .deferred => current

/-- Institutional statuses are computed under the active theory's versioned schemas. -/
def theoryStatuses
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance : Type u}
    (theory : ExecutableTheory World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance)
    (claim : Claim) (evidence : Evidence) : Institution → InstitutionalStatus :=
  fun institution => (theory.schemas institution).recognition.decide claim evidence

/-- The action rule being executed is the one contained in the active theory. -/
def selfModelAction
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (state : SelfModelState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance) : Action :=
  state.activeTheory.chooseAction state.material state.resources state.claim state.evidence
    (theoryStatuses state.activeTheory state.claim state.evidence)

/-- The transition law applied at the current time is read from the active theory. -/
def modelStepResult
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (state : SelfModelState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (disturbance : Disturbance) : World × Resource :=
  state.activeTheory.evolve state.material state.resources (selfModelAction state) disturbance

/-- The active model observes its own realized next material state. -/
def modelStepObservation
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (state : SelfModelState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (disturbance : Disturbance) : Observation :=
  state.activeTheory.observe (modelStepResult state disturbance).1 (modelStepResult state disturbance).2

/-- The active model interprets that new observation as evidence. -/
def modelStepEvidence
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (state : SelfModelState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (disturbance : Disturbance) : Evidence :=
  state.activeTheory.interpret (modelStepObservation state disturbance)

/-- A replacement theory is proposed from the current state and newly interpreted evidence. -/
def proposedTheory
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (mechanism : ModelRevisionMechanism World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (state : SelfModelState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (disturbance : Disturbance) :
    ExecutableTheory World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance :=
  mechanism.propose state (modelStepEvidence state disturbance)

/-- Governance decides whether the proposed replacement becomes active. -/
def theoryRevisionDecision
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (mechanism : ModelRevisionMechanism World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (state : SelfModelState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (disturbance : Disturbance) : RevisionDecision :=
  mechanism.decide state.governance state (modelStepEvidence state disturbance)
    (proposedTheory mechanism state disturbance)

/-- One step executes the current theory, observes the result, then considers revising the theory. -/
def selfModelStep
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (mechanism : ModelRevisionMechanism World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (state : SelfModelState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (disturbance : Disturbance) :
    SelfModelState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance :=
  let result := modelStepResult state disturbance
  let observation' := modelStepObservation state disturbance
  let evidence' := modelStepEvidence state disturbance
  let proposed := proposedTheory mechanism state disturbance
  let decision := theoryRevisionDecision mechanism state disturbance
  {
    material := result.1
    resources := result.2
    observation := observation'
    evidence := evidence'
    claim := state.activeTheory.updateClaim state.claim evidence'
    activeTheory := enactTheoryRevision state.activeTheory proposed decision
    governance := mechanism.updateGovernance state.governance decision
  }

/-- Rejected, contested, or deferred decisions preserve the complete model package. -/
theorem enactTheoryRevision_unchanged_without_approval
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance : Type u}
    (current proposed : ExecutableTheory World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance)
    (decision : RevisionDecision) (h : decision ≠ .approved) :
    enactTheoryRevision current proposed decision = current := by
  cases decision with
  | approved => exact (h rfl).elim
  | rejected => rfl
  | contested => rfl
  | deferred => rfl

/-- Governance approval installs the proposed functions and ontology as the active theory. -/
theorem selfModelStep_installs_approved_theory
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (mechanism : ModelRevisionMechanism World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (state : SelfModelState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (disturbance : Disturbance)
    (h : theoryRevisionDecision mechanism state disturbance = .approved) :
    (selfModelStep mechanism state disturbance).activeTheory = proposedTheory mechanism state disturbance := by
  change enactTheoryRevision state.activeTheory (proposedTheory mechanism state disturbance)
    (theoryRevisionDecision mechanism state disturbance) = _
  rw [h]
  rfl

/-- A well-formed approved replacement advances the active model's semantic version. -/
theorem selfModelStep_approved_version_increases
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (mechanism : ModelRevisionMechanism World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (state : SelfModelState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (disturbance : Disturbance)
    (hApproved : theoryRevisionDecision mechanism state disturbance = .approved)
    (hWellFormed : WellFormedTheoryRevision state.activeTheory
      (proposedTheory mechanism state disturbance)) :
    state.activeTheory.version < (selfModelStep mechanism state disturbance).activeTheory.version := by
  rw [selfModelStep_installs_approved_theory mechanism state disturbance hApproved]
  exact hWellFormed.1

/-- Without approval, the entire active mathematical model remains unchanged. -/
theorem selfModelStep_keeps_theory_without_approval
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (mechanism : ModelRevisionMechanism World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (state : SelfModelState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (disturbance : Disturbance)
    (h : theoryRevisionDecision mechanism state disturbance ≠ .approved) :
    (selfModelStep mechanism state disturbance).activeTheory = state.activeTheory := by
  change enactTheoryRevision state.activeTheory (proposedTheory mechanism state disturbance)
    (theoryRevisionDecision mechanism state disturbance) = _
  exact enactTheoryRevision_unchanged_without_approval _ _ _ h

/-- Schema coherence is preserved when a proposed model is coherent and current schemas are coherent. -/
theorem enactTheoryRevision_preserves_schema_coherence
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance : Type u}
    (current proposed : ExecutableTheory World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance)
    (hCurrent : CoherentSchemas current.schemas)
    (hProposed : WellFormedTheoryRevision current proposed)
    (decision : RevisionDecision) :
    CoherentSchemas (enactTheoryRevision current proposed decision).schemas := by
  cases decision with
  | approved => exact hProposed.2
  | rejected => exact hCurrent
  | contested => exact hCurrent
  | deferred => exact hCurrent

/-- Schema coherence survives a step given a coherent current and proposed theory. -/
theorem selfModelStep_preserves_schema_coherence
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (mechanism : ModelRevisionMechanism World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (state : SelfModelState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (disturbance : Disturbance)
    (hCurrent : CoherentSchemas state.activeTheory.schemas)
    (hProposed : WellFormedTheoryRevision state.activeTheory
      (proposedTheory mechanism state disturbance)) :
    CoherentSchemas (selfModelStep mechanism state disturbance).activeTheory.schemas := by
  change CoherentSchemas
    (enactTheoryRevision state.activeTheory (proposedTheory mechanism state disturbance)
      (theoryRevisionDecision mechanism state disturbance)).schemas
  exact enactTheoryRevision_preserves_schema_coherence _ _ hCurrent hProposed _

/-- Later actions are computed by the theory currently stored in the revised state. -/
theorem nextAction_uses_currently_active_theory
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (mechanism : ModelRevisionMechanism World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (state : SelfModelState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (disturbance : Disturbance) :
    selfModelAction (selfModelStep mechanism state disturbance) =
      (selfModelStep mechanism state disturbance).activeTheory.chooseAction
        (selfModelStep mechanism state disturbance).material
        (selfModelStep mechanism state disturbance).resources
        (selfModelStep mechanism state disturbance).claim
        (selfModelStep mechanism state disturbance).evidence
        (theoryStatuses (selfModelStep mechanism state disturbance).activeTheory
          (selfModelStep mechanism state disturbance).claim
          (selfModelStep mechanism state disturbance).evidence) := rfl

end OWRV.ROIE
