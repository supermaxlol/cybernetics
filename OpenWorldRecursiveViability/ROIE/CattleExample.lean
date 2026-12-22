/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.ROIE.ReflexiveDynamics

/-!
# A tiny cattle-collateral example of reflexive classification

This is an illustrative finite-state instance, not an empirical claim about cattle finance or any
particular bank. A first period produces evidence of documented ownership. Governance then approves
a revised collateral schema. In the next period, recognition under that schema permits an investment
action, which changes the modeled material state and consumes one unit of resources.
-/

namespace OWRV.ROIE

private def collateralSchema (version : Nat)
    (rule : Bool → Bool → InstitutionalStatus) :
    InstitutionalSchema Unit Bool Unit Bool Bool where
  ontology := {
    version := version
    categoryActive := fun category => category = true
    classifies := fun _ category => category = true
    attributeActive := fun _ => True
    hasAttribute := fun _ _ => True
  }
  recognition := {
    ontologyVersion := version
    decide := rule
  }

private def initialCollateralSchema : InstitutionalSchema Unit Bool Unit Bool Bool :=
  collateralSchema 0 (fun _ _ => .pending)

private def revisedCollateralSchema : InstitutionalSchema Unit Bool Unit Bool Bool :=
  collateralSchema 1 fun ownershipClaim ownershipRecord =>
    if ownershipClaim && ownershipRecord then .recognized else .rejected

/-- The institution initially has no rule that recognizes the ownership claim. -/
def cattleCollateralModel :
    ReflexiveModel Nat Nat Bool Bool Bool Unit Unit Bool Unit Unit Bool Unit where
  chooseAction := fun _ statuses => statuses () == .recognized
  evolveMaterial := fun condition reserve invest _ =>
    (condition + if invest && reserve > 0 then 1 else 0,
      reserve - if invest && reserve > 0 then 1 else 0)
  observe := fun _ reserve => reserve > 0
  makeEvidence := id
  updateClaim := fun state _ => state.claim
  proposeSchema := fun _ _ _ => revisedCollateralSchema
  decideRevision := fun _ _ evidence _ _ =>
    if evidence then .approved else .deferred
  updateGovernance := fun governance _ => governance

/-- One evidence-bearing period is enough for governance to install the revised schema. -/
def cattleCollateralInitialState :
    ReflexiveState Nat Nat Bool Bool Bool Unit Unit Bool Unit Unit where
  material := 0
  resources := 1
  observation := true
  evidence := true
  claim := true
  schemas := fun _ => initialCollateralSchema
  governance := ()

theorem cattle_collateral_revision_is_approved :
    revisionDecision cattleCollateralModel cattleCollateralInitialState () () = .approved := rfl

theorem cattle_collateral_revision_changes_recognition :
    currentStatuses (reflexiveStep cattleCollateralModel cattleCollateralInitialState ()) () =
      .recognized := rfl

theorem cattle_collateral_recognition_changes_next_action :
    chosenAction cattleCollateralModel
      (reflexiveStep cattleCollateralModel cattleCollateralInitialState ()) = true := rfl

theorem cattle_collateral_action_changes_material_state :
    (reflexiveStep cattleCollateralModel
      (reflexiveStep cattleCollateralModel cattleCollateralInitialState ()) ()).material = 1 := rfl

theorem cattle_collateral_action_uses_one_reserve :
    (reflexiveStep cattleCollateralModel
      (reflexiveStep cattleCollateralModel cattleCollateralInitialState ()) ()).resources = 0 := rfl

end OWRV.ROIE
