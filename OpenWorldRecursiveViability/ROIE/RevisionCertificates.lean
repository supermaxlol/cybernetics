/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.ROIE.ReflexiveOntologyMachine

/-!
# Safety certificates across model revisions

An indexed certificate can depend on the active ontology and model. The physical transition
establishes an arrival condition. A separate transport condition uses that arrival to establish
the certificate under the newly installed definitions. Together these conditions give an invariant
for arbitrarily many revisions. The arrival need not satisfy the old certificate.

This is a sufficient condition. It does not assert that every revision admits a certificate or
that a revised definition makes an unsafe physical state safe.
-/

namespace OWRV.ROIE

open OWRV.RecursiveViability

universe u

/-- A safety certificate and the two obligations needed to carry it through a step. -/
structure RevisionSafetyCertificate
    {World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance : Type u}
    (machine : ReflexiveOntologyMachine World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance) where
  protects : Ontology → ModelCode → World → Resource → Prop
  impliesSafe : ∀ ontology model world resources,
    protects ontology model world resources → machine.safe world resources
  arrival :
    ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance →
    ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance → Prop
  plantEstablishes : ∀
    (state : ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance)
    (disturbance : Disturbance), disturbance ∈ machine.admissible state →
    protects state.ontology state.activeModel state.material state.resources →
    let action := machine.chooseAction state.activeModel state.ontology state
    let actual := machine.realize state action disturbance
    arrival state actual
  revisionTransports : ∀
    (state : ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance)
    (disturbance : Disturbance), disturbance ∈ machine.admissible state →
    let action := machine.chooseAction state.activeModel state.ontology state
    let predicted := machine.predict state.activeModel state.ontology state action disturbance
    let actual := machine.realize state action disturbance
    arrival state actual →
    protects (machine.reviseOntology state predicted actual)
      (machine.reviseModel state predicted actual) actual.material actual.resources

/-- Evaluate the certificate using the ontology and model currently stored in the state. -/
def revisionProtected
    {World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance : Type u}
    {machine : ReflexiveOntologyMachine World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance}
    (certificate : RevisionSafetyCertificate machine)
    (state : ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance) : Prop :=
  certificate.protects state.ontology state.activeModel state.material state.resources

/-- Physical preservation and revision transport make the indexed certificate invariant over the
whole changing state. -/
theorem revisionProtected_invariant
    {World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance : Type u}
    (machine : ReflexiveOntologyMachine World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance)
    (certificate : RevisionSafetyCertificate machine) :
    Inv (reflexiveOntologySystem machine) {state | revisionProtected certificate state} := by
  constructor
  · intro state hState
    exact certificate.impliesSafe state.ontology state.activeModel state.material state.resources hState
  · intro state hState
    refine ⟨(), ?_⟩
    intro disturbance hDisturbance
    exact certificate.revisionTransports state disturbance hDisturbance
      (certificate.plantEstablishes state disturbance hDisturbance hState)

/-- A protected initial state remains safe at every horizon, including across repeated revisions. -/
theorem revisionProtected_survives
    {World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance : Type u}
    (machine : ReflexiveOntologyMachine World Resource Observation Evidence Claim Ontology ModelCode Governance Concept Meaning Action Disturbance)
    (certificate : RevisionSafetyCertificate machine)
    {state : ReflexiveOntologyState World Resource Observation Evidence Claim Ontology ModelCode Governance}
    (hState : revisionProtected certificate state) :
    Recursive (reflexiveOntologySystem machine) state :=
  reflexive_ontology_invariant_gives_indefinite_safety machine
    {state | revisionProtected certificate state} (revisionProtected_invariant machine certificate) hState

end OWRV.ROIE
