/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.ROIE.EndogenousModelSystem

/-!
# A toy map-versus-territory revision

The initial model predicts a one-unit change when the system acts, but the physical environment
produces a two-unit change. The proposal mechanism sees this residual, governance approves an updated
transition model, and the updated model correctly predicts the next physical transition. All rules
are stipulated for illustration; this is not an empirical model of an organization.
-/

namespace OWRV.ROIE

private def mapWorldSchema (version : Nat) :
    InstitutionalSchema Unit Bool Unit Unit Nat where
  ontology := {
    version := version
    categoryActive := fun category => category
    classifies := fun _ category => category
    attributeActive := fun _ => True
    hasAttribute := fun _ _ => True
  }
  recognition := {
    ontologyVersion := version
    decide := fun _ _ => .recognized
  }

private def initialMapTheory :
    ExecutableTheory Nat Nat Nat Nat Unit Unit Unit Bool Unit Nat Unit where
  version := 0
  schemas := fun _ => mapWorldSchema 0
  observe := fun world _ => world
  interpret := id
  updateClaim := fun claim _ => claim
  chooseAction := fun _ _ _ _ _ => 1
  evolve := fun world resources action _ => (world + action, resources - action)

private def revisedMapTheory :
    ExecutableTheory Nat Nat Nat Nat Unit Unit Unit Bool Unit Nat Unit where
  version := 1
  schemas := fun _ => mapWorldSchema 1
  observe := fun world _ => world
  interpret := id
  updateClaim := fun claim _ => claim
  chooseAction := fun _ _ _ _ _ => 2
  evolve := fun world resources action _ => (world + 2 * action, resources - action)

private def mapRevisionMechanism :
    EndogenousRevisionMechanism Nat Nat Nat Nat Unit Unit Unit Bool Unit Unit Nat Unit where
  propose := fun _ _ _ _ _ => revisedMapTheory
  decide := fun _ _ _ predicted actual _ _ =>
    if predicted = actual then .deferred else .approved
  updateGovernance := fun governance _ => governance

private def actualMapWorld : PhysicalEnvironment Nat Nat Nat Nat Unit where
  evolve := fun world resources action _ => (world + 2 * action, resources - action)
  observe := fun world _ => world
  admissible := fun _ => Set.univ
  safe := fun _ _ => True

private def initialMapState :
    SelfModelState Nat Nat Nat Nat Unit Unit Unit Bool Unit Unit Nat Unit where
  material := 0
  resources := 5
  observation := 0
  evidence := 0
  claim := ()
  activeTheory := initialMapTheory
  governance := ()

/-- Before revision, the active model predicts `(1, 4)` while the actual environment produces
`(2, 4)`: one unit of prediction error in the material coordinate. -/
theorem map_example_prediction_and_actual_outcomes_differ :
    endogenousPrediction initialMapState () = (1, 4) ∧
      endogenousActualOutcome actualMapWorld initialMapState () = (2, 4) := by
  constructor <;> rfl

/-- The revision mechanism sees the prediction error and governance approves the replacement. -/
theorem map_example_discrepancy_triggers_approval :
    endogenousDecision mapRevisionMechanism actualMapWorld initialMapState () = .approved := rfl

/-- The next recursive state contains the revised model. -/
theorem map_example_revision_changes_active_model :
    (endogenousStep mapRevisionMechanism actualMapWorld initialMapState ()).activeTheory =
      revisedMapTheory := by
  exact endogenousStep_installs_approved_model mapRevisionMechanism actualMapWorld
    initialMapState () map_example_discrepancy_triggers_approval

/-- With the updated map active, its prediction agrees with the next actual transition. -/
theorem map_example_updated_model_matches_next_world_step :
    endogenousPrediction
      (endogenousStep mapRevisionMechanism actualMapWorld initialMapState ()) () =
    endogenousActualOutcome actualMapWorld
      (endogenousStep mapRevisionMechanism actualMapWorld initialMapState ()) () := by
  rfl

/-- The changed map also changes the action chosen in the following period. -/
theorem map_example_revised_model_changes_next_action :
    selfModelAction (endogenousStep mapRevisionMechanism actualMapWorld initialMapState ()) = 2 := rfl

end OWRV.ROIE
