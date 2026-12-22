/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.ROIE.RevisionCertificates

/-!
# Repeated revision with a changing reserve requirement

In this finite-description example, each period brings one resource unit and advances both model
and ontology versions. Version `m` requires at least `4 + m` units. The requirement therefore grows
with the model, and the certificate must move to the new version at every step. The example assumes
the stated resource income and revision rule. It is not an empirical forecast.
-/

namespace OWRV.ROIE

open OWRV.RecursiveViability

private abbrev GrowingState := ReflexiveOntologyState Nat Nat Nat Nat Unit Nat Nat Unit

private def growingMachine :
    ReflexiveOntologyMachine Nat Nat Nat Nat Unit Nat Nat Unit Unit Nat Unit Unit where
  meaning := fun model _ _ _ => model
  recognize := fun _ _ _ _ => .recognized
  chooseAction := fun _ _ _ => ()
  predict := fun _ _ state _ _ => state
  realize := fun state _ _ => {state with resources := state.resources + 1}
  reviseOntology := fun state _ _ => state.ontology + 1
  reviseModel := fun state _ _ => state.activeModel + 1
  reviseClaim := fun state _ _ => state.claim
  reviseGovernance := fun state _ _ => state.governance
  admissible := fun _ => Set.univ
  safe := fun _ resources => 4 ≤ resources

private def growingCertificate : RevisionSafetyCertificate growingMachine where
  protects := fun ontology model _ resources => ontology = model ∧ 4 + model ≤ resources
  arrival := fun state actual =>
    state.ontology = state.activeModel ∧ 4 + state.activeModel + 1 ≤ actual.resources
  impliesSafe := by
    intro ontology model world resources h
    change 4 ≤ resources
    change ontology = model ∧ 4 + model ≤ resources at h
    omega
  plantEstablishes := by
    intro state disturbance _ h
    change state.ontology = state.activeModel ∧ 4 + state.activeModel ≤ state.resources at h
    change state.ontology = state.activeModel ∧ 4 + state.activeModel + 1 ≤ state.resources + 1
    omega
  revisionTransports := by
    intro state disturbance _
    change (state.ontology = state.activeModel ∧
      4 + state.activeModel + 1 ≤ state.resources + 1) →
      (state.ontology + 1 = state.activeModel + 1 ∧
        4 + (state.activeModel + 1) ≤ state.resources + 1)
    omega

private def growingInitial : GrowingState where
  material := 0
  resources := 5
  observation := 0
  evidence := 0
  claim := ()
  ontology := 1
  activeModel := 1
  governance := ()

/-- The initial state meets the version-specific certificate. -/
theorem growing_initial_is_protected : revisionProtected growingCertificate growingInitial := by
  change 1 = 1 ∧ 4 + 1 ≤ 5
  decide

/-- The certificate establishes indefinite safety despite a new model and ontology each period. -/
theorem growing_revisions_preserve_safety :
    Recursive (reflexiveOntologySystem growingMachine) growingInitial :=
  revisionProtected_survives growingMachine growingCertificate growing_initial_is_protected

/-- The actual trajectory for repeated steps with the sole disturbance. -/
private def growingTrajectory : Nat → GrowingState
  | 0 => growingInitial
  | n + 1 => reflexiveOntologyStep growingMachine (growingTrajectory n) ()

/-- Both semantic versions and resources increase on every step. -/
theorem growing_trajectory_values (n : Nat) :
    (growingTrajectory n).ontology = n + 1 ∧
      (growingTrajectory n).activeModel = n + 1 ∧
      (growingTrajectory n).resources = n + 5 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (growingTrajectory n).ontology + 1 = n.succ + 1 ∧
      (growingTrajectory n).activeModel + 1 = n.succ + 1 ∧
      (growingTrajectory n).resources + 1 = n.succ + 5
    omega

end OWRV.ROIE
