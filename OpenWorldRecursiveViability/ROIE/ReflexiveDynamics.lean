/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.ROIE.Foundation

/-!
# Reflexive ontology inside a system transition

This is a first dynamic ROIE model. It keeps a material state separate from observations, evidence,
institution-specific ontology versions, recognition rules, and governance. Actions may depend on the
recognition status assigned by each institution. Actions change the material state; new observations
produce evidence; governance then approves, rejects, or defers proposed schema revisions.

The category and attribute carriers are fixed across versions in this first model. A schema may
activate, deactivate, or reclassify their members. Adding a genuinely new carrier requires a separate
translation/extension bridge. This module does not claim that any real institution follows these
dynamics or that its revision process is legitimate.
-/

namespace OWRV.ROIE

universe u

/-- One institution's ontology at a semantic version, over a stable carrier of concepts. -/
structure VersionedOntology (Entity Category Attribute : Type u) where
  version : Nat
  categoryActive : Category → Prop
  classifies : Entity → Category → Prop
  attributeActive : Attribute → Prop
  hasAttribute : Entity → Attribute → Prop

/-- A recognition rule is explicitly tied to the ontology version it applies. -/
structure VersionedRecognitionRule (Claim Evidence : Type u) where
  ontologyVersion : Nat
  decide : Claim → Evidence → InstitutionalStatus

/-- The schema used by one institution at one point in the institutional process. -/
structure InstitutionalSchema (Entity Category Attribute Claim Evidence : Type u) where
  ontology : VersionedOntology Entity Category Attribute
  recognition : VersionedRecognitionRule Claim Evidence

/-- Recognition and ontology must refer to the same semantic version. -/
def CoherentSchema {Entity Category Attribute Claim Evidence : Type u}
    (schema : InstitutionalSchema Entity Category Attribute Claim Evidence) : Prop :=
  schema.recognition.ontologyVersion = schema.ontology.version

/-- A proposed revision advances the version and aligns the proposed recognition rule to it. -/
def WellFormedRevision {Entity Category Attribute Claim Evidence : Type u}
    (current proposed : InstitutionalSchema Entity Category Attribute Claim Evidence) : Prop :=
  current.ontology.version < proposed.ontology.version ∧
    proposed.recognition.ontologyVersion = proposed.ontology.version

/-- Governance may approve, reject, contest, or defer a proposed semantic change. -/
inductive RevisionDecision where
  | approved
  | rejected
  | contested
  | deferred
  deriving DecidableEq, Repr

/-- A proposal changes the active schema only when governance approves it. -/
def enactRevision {Entity Category Attribute Claim Evidence : Type u}
    (current proposed : InstitutionalSchema Entity Category Attribute Claim Evidence)
    (decision : RevisionDecision) : InstitutionalSchema Entity Category Attribute Claim Evidence :=
  match decision with
  | .approved => proposed
  | .rejected | .contested | .deferred => current

/-- Without approval, the institutional schema is unchanged. -/
theorem enactRevision_unchanged_without_approval
    {Entity Category Attribute Claim Evidence : Type u}
    (current proposed : InstitutionalSchema Entity Category Attribute Claim Evidence)
    (decision : RevisionDecision) (h : decision ≠ .approved) :
    enactRevision current proposed decision = current := by
  cases decision with
  | approved => exact (h rfl).elim
  | rejected => rfl
  | contested => rfl
  | deferred => rfl

/-- An approved well-formed revision, or an unchanged coherent schema, remains version-coherent. -/
theorem enactRevision_preserves_coherence
    {Entity Category Attribute Claim Evidence : Type u}
    (current proposed : InstitutionalSchema Entity Category Attribute Claim Evidence)
    (hCurrent : CoherentSchema current)
    (hProposed : WellFormedRevision current proposed)
    (decision : RevisionDecision) :
    CoherentSchema (enactRevision current proposed decision) := by
  cases decision with
  | approved => exact hProposed.2
  | rejected => exact hCurrent
  | contested => exact hCurrent
  | deferred => exact hCurrent

/-- A complete current state keeps material conditions separate from institutional representations. -/
structure ReflexiveState
    (World Resource Observation Evidence Claim Institution Entity Category Attribute Governance : Type u) where
  material : World
  resources : Resource
  observation : Observation
  evidence : Evidence
  claim : Claim
  schemas : Institution → InstitutionalSchema Entity Category Attribute Claim Evidence
  governance : Governance

/-- Every institution has its own schema version and recognition rule. -/
def CoherentSchemas
    {Evidence Claim Institution Entity Category Attribute : Type u}
    (schemas : Institution → InstitutionalSchema Entity Category Attribute Claim Evidence) : Prop :=
  ∀ institution, CoherentSchema (schemas institution)

/-- The transition model separates physical change, evidence production, action, and schema governance. -/
structure ReflexiveModel
    (World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u) where
  chooseAction :
    ReflexiveState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance →
    (Institution → InstitutionalStatus) → Action
  evolveMaterial : World → Resource → Action → Disturbance → World × Resource
  observe : World → Resource → Observation
  makeEvidence : Observation → Evidence
  updateClaim :
    ReflexiveState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance →
    Evidence → Claim
  proposeSchema :
    ReflexiveState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance →
    Evidence → Institution → InstitutionalSchema Entity Category Attribute Claim Evidence
  decideRevision :
    Governance →
    ReflexiveState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance →
    Evidence → Institution → InstitutionalSchema Entity Category Attribute Claim Evidence → RevisionDecision
  updateGovernance : Governance → (Institution → RevisionDecision) → Governance

/-- Current institutional statuses are computed from the current ontology/rule version and evidence. -/
def currentStatuses
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance : Type u}
    (state : ReflexiveState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance) :
    Institution → InstitutionalStatus :=
  fun institution =>
    (state.schemas institution).recognition.decide state.claim state.evidence

/-- The action is selected using the statuses produced by the current institutional schemas. -/
def chosenAction
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (model : ReflexiveModel World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (state : ReflexiveState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance) : Action :=
  model.chooseAction state (currentStatuses state)

/-- Material and resource consequences follow the chosen action and the realized disturbance. -/
def nextMaterialAndResources
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (model : ReflexiveModel World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (state : ReflexiveState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance)
    (disturbance : Disturbance) : World × Resource :=
  model.evolveMaterial state.material state.resources (chosenAction model state) disturbance

/-- New evidence is produced by observing the resulting material state and resources. -/
def nextEvidence
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (model : ReflexiveModel World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (state : ReflexiveState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance)
    (disturbance : Disturbance) : Evidence :=
  let result := nextMaterialAndResources model state disturbance
  model.makeEvidence (model.observe result.1 result.2)

/-- Each institution proposes a revision after the new evidence is available. -/
def proposedSchema
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (model : ReflexiveModel World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (state : ReflexiveState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance)
    (disturbance : Disturbance) (institution : Institution) :
    InstitutionalSchema Entity Category Attribute Claim Evidence :=
  model.proposeSchema state (nextEvidence model state disturbance) institution

/-- Governance evaluates each institution's proposal against the new evidence. -/
def revisionDecision
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (model : ReflexiveModel World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (state : ReflexiveState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance)
    (disturbance : Disturbance) (institution : Institution) : RevisionDecision :=
  model.decideRevision state.governance state (nextEvidence model state disturbance) institution
    (proposedSchema model state disturbance institution)

/-- Only revisions approved by governance enter the next institutional state. -/
def nextSchemas
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (model : ReflexiveModel World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (state : ReflexiveState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance)
    (disturbance : Disturbance) :
    Institution → InstitutionalSchema Entity Category Attribute Claim Evidence :=
  fun institution =>
    enactRevision (state.schemas institution) (proposedSchema model state disturbance institution)
      (revisionDecision model state disturbance institution)

/-- One reflexive step: act, change material conditions, observe, form evidence, then govern revisions. -/
def reflexiveStep
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (model : ReflexiveModel World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (state : ReflexiveState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance)
    (disturbance : Disturbance) :
    ReflexiveState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance :=
  let result := nextMaterialAndResources model state disturbance
  let observation' := model.observe result.1 result.2
  let evidence' := model.makeEvidence observation'
  let decisions := fun institution => revisionDecision model state disturbance institution
  {
    material := result.1
    resources := result.2
    observation := observation'
    evidence := evidence'
    claim := model.updateClaim state evidence'
    schemas := nextSchemas model state disturbance
    governance := model.updateGovernance state.governance decisions
  }

/-- Version agreement survives a step when each proposed revision is well formed. -/
theorem reflexiveStep_preserves_schema_coherence
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (model : ReflexiveModel World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (state : ReflexiveState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance)
    (disturbance : Disturbance)
    (hCurrent : CoherentSchemas state.schemas)
    (hProposed : ∀ institution,
      WellFormedRevision (state.schemas institution) (proposedSchema model state disturbance institution)) :
    CoherentSchemas (reflexiveStep model state disturbance).schemas := by
  intro institution
  exact enactRevision_preserves_coherence (state.schemas institution)
    (proposedSchema model state disturbance institution) (hCurrent institution)
    (hProposed institution) (revisionDecision model state disturbance institution)

/-- A rejected, contested, or deferred proposal leaves that institution's current schema unchanged. -/
theorem reflexiveStep_keeps_schema_without_approval
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (model : ReflexiveModel World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (state : ReflexiveState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance)
    (disturbance : Disturbance) (institution : Institution)
    (h : revisionDecision model state disturbance institution ≠ .approved) :
    (reflexiveStep model state disturbance).schemas institution = state.schemas institution := by
  exact enactRevision_unchanged_without_approval (state.schemas institution)
    (proposedSchema model state disturbance institution)
    (revisionDecision model state disturbance institution) h

/-- An approved proposal becomes the institution's schema in the next state. -/
theorem reflexiveStep_installs_approved_revision
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (model : ReflexiveModel World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (state : ReflexiveState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance)
    (disturbance : Disturbance) (institution : Institution)
    (h : revisionDecision model state disturbance institution = .approved) :
    (reflexiveStep model state disturbance).schemas institution =
      proposedSchema model state disturbance institution := by
  change enactRevision (state.schemas institution)
    (proposedSchema model state disturbance institution)
    (revisionDecision model state disturbance institution) = _
  rw [h]
  rfl

/-- Institutional rule changes affect the next action through the next state's recognized statuses. -/
theorem reflexiveStep_action_uses_recognition
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (model : ReflexiveModel World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (state : ReflexiveState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance)
    (disturbance : Disturbance) :
    chosenAction model (reflexiveStep model state disturbance) =
      model.chooseAction (reflexiveStep model state disturbance)
        (currentStatuses (reflexiveStep model state disturbance)) := rfl

end OWRV.ROIE
