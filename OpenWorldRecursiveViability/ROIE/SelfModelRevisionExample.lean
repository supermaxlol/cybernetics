/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.ROIE.SelfModelRevision

/-!
# A toy system revises its own executable theory

The candidate model changes both recognition and the world-transition function. Approval installs
the entire candidate package. In the next period its recognition rule enables a different action,
and its revised transition law maps that action to a different material outcome. All values and
rules here are stipulated for illustration, not fitted to a real institution.
-/

namespace OWRV.ROIE

private def revisionExampleSchema (version : Nat) (status : InstitutionalStatus) :
    InstitutionalSchema Unit Bool Unit Unit Nat where
  ontology := {
    version := version
    categoryActive := fun category => category = true
    classifies := fun _ category => category = true
    attributeActive := fun _ => True
    hasAttribute := fun _ _ => True
  }
  recognition := {
    ontologyVersion := version
    decide := fun _ _ => status
  }

private def theoryBeforeRevision :
    ExecutableTheory Nat Nat Nat Nat Unit Unit Unit Bool Unit Nat Unit where
  version := 0
  schemas := fun _ => revisionExampleSchema 0 .pending
  observe := fun world _ => world
  interpret := id
  updateClaim := fun claim _ => claim
  chooseAction := fun _ _ _ _ statuses => if statuses () == .recognized then 2 else 0
  evolve := fun world resources action _ => (world + action, resources - action)

private def theoryAfterRevision :
    ExecutableTheory Nat Nat Nat Nat Unit Unit Unit Bool Unit Nat Unit where
  version := 1
  schemas := fun _ => revisionExampleSchema 1 .recognized
  observe := fun world _ => world
  interpret := id
  updateClaim := fun claim _ => claim
  chooseAction := fun _ _ _ _ statuses => if statuses () == .recognized then 2 else 0
  evolve := fun world resources action _ => (world + 2 * action, resources - action)

private def revisionExampleMechanism :
    ModelRevisionMechanism Nat Nat Nat Nat Unit Unit Unit Bool Unit Unit Nat Unit where
  propose := fun _ _ => theoryAfterRevision
  decide := fun _ _ _ _ => .approved
  updateGovernance := fun governance _ => governance

private def revisionExampleInitialState :
    SelfModelState Nat Nat Nat Nat Unit Unit Unit Bool Unit Unit Nat Unit where
  material := 0
  resources := 5
  observation := 0
  evidence := 0
  claim := ()
  activeTheory := theoryBeforeRevision
  governance := ()

/-- Approval replaces the previous theory with the proposed full model package. -/
theorem self_model_example_installs_new_theory :
    (selfModelStep revisionExampleMechanism revisionExampleInitialState ()).activeTheory =
      theoryAfterRevision := rfl

/-- The revised ontology recognizes the claim, so the next policy selects action 2. -/
theorem self_model_example_revised_policy_selects_action :
    selfModelAction (selfModelStep revisionExampleMechanism revisionExampleInitialState ()) = 2 := rfl

/-- The revised transition law maps that action to material value 4 and reserve 3. -/
theorem self_model_example_revised_transition_changes_outcome :
    (selfModelStep revisionExampleMechanism
      (selfModelStep revisionExampleMechanism revisionExampleInitialState ()) ()).material = 4 := rfl

theorem self_model_example_revised_transition_spends_two_units :
    (selfModelStep revisionExampleMechanism
      (selfModelStep revisionExampleMechanism revisionExampleInitialState ()) ()).resources = 3 := rfl

end OWRV.ROIE
