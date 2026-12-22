/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.ROIE.ReflexiveOntologyMachine

/-!
# A finite example of ontology and model co-revision

The model initially predicts a one-unit material change, while the environment realizes two units.
That discrepancy changes both the ontology version and active model code. The new code changes the
meaning and recognition of a claim, changes the next action, and predicts the next realized state.
All rules are stipulated to show the recursion, not fitted to an empirical system.
-/

namespace OWRV.ROIE

open OWRV.RecursiveViability

private abbrev MachineToyState := ReflexiveOntologyState Nat Nat Nat Nat Bool Nat Nat Nat

private def machineToy :
    ReflexiveOntologyMachine Nat Nat Nat Nat Bool Nat Nat Nat Bool Bool Bool Unit where
  meaning := fun model ontology state concept =>
    concept && decide (0 < model) && decide (0 < ontology) &&
      decide (0 < state.material) && decide (0 < state.resources)
  recognize := fun model ontology state claim =>
    if claim && decide (0 < model) && decide (0 < ontology) && decide (0 < state.evidence)
      then .recognized else .pending
  chooseAction := fun model _ state => model == 1 && state.claim && (0 < state.resources)
  predict := fun model _ state action _ => {
    material := state.material + if action then model else 0
    resources := state.resources - if action then 1 else 0
    observation := state.material + if action then model else 0
    evidence := state.material + if action then model else 0
    claim := state.claim
    ontology := state.ontology
    activeModel := state.activeModel
    governance := state.governance
  }
  realize := fun state action _ => {
    material := state.material + if action then 2 else 0
    resources := state.resources - if action then 1 else 0
    observation := state.material + if action then 2 else 0
    evidence := state.material + if action then 2 else 0
    claim := state.claim
    ontology := state.ontology
    activeModel := state.activeModel
    governance := state.governance
  }
  reviseOntology := fun old predicted actual =>
    if predicted.material = actual.material then old.ontology else old.ontology + 1
  reviseModel := fun old predicted actual =>
    if predicted.material = actual.material then old.activeModel else 2
  reviseClaim := fun _ _ actual => actual.claim
  reviseGovernance := fun old predicted actual =>
    old.governance + if predicted.material = actual.material then 0 else 1
  admissible := fun _ => Set.univ
  safe := fun _ resources => 4 ≤ resources

private def machineToyInitial : MachineToyState where
  material := 0
  resources := 5
  observation := 0
  evidence := 0
  claim := true
  ontology := 0
  activeModel := 1
  governance := 0

private def machineToyAfterRevision : MachineToyState :=
  reflexiveOntologyStep machineToy machineToyInitial ()

/-- The finite invariant contains the initial configuration and the post-revision fixed point. -/
private def machineToyViableRegion : Set MachineToyState :=
  {state | state = machineToyInitial ∨ state = machineToyAfterRevision}

/-- The current model's one-unit prediction differs from the environment's two-unit outcome. -/
theorem machine_toy_initial_prediction_differs_from_actual :
    (machineToy.predict machineToyInitial.activeModel machineToyInitial.ontology machineToyInitial
      (machineToy.chooseAction machineToyInitial.activeModel machineToyInitial.ontology machineToyInitial) ()).material = 1 ∧
    (machineToy.realize machineToyInitial
      (machineToy.chooseAction machineToyInitial.activeModel machineToyInitial.ontology machineToyInitial) ()).material = 2 := by
  constructor <;> rfl

/-- One joint revision installs both a new ontology version and a new active model code. -/
theorem machine_toy_jointly_revises_ontology_and_model :
    (reflexiveOntologyStep machineToy machineToyInitial ()).ontology = 1 ∧
    (reflexiveOntologyStep machineToy machineToyInitial ()).activeModel = 2 := by
  constructor <;> rfl

/-- The new joint configuration changes the meaning and institutional recognition of the claim. -/
theorem machine_toy_revision_changes_meaning_and_recognition :
    currentReflexiveMeaning machineToy machineToyInitial true = false ∧
    currentReflexiveMeaning machineToy (reflexiveOntologyStep machineToy machineToyInitial ()) true = true ∧
    currentReflexiveRecognition machineToy (reflexiveOntologyStep machineToy machineToyInitial ()) true = .recognized := by
  constructor
  · simp [currentReflexiveMeaning, machineToy, machineToyInitial]
  constructor <;> simp [currentReflexiveMeaning, currentReflexiveRecognition,
    reflexiveOntologyStep, machineToy, machineToyInitial]

/-- The revised model code changes the next policy's action. -/
theorem machine_toy_revised_model_changes_action :
    machineToy.chooseAction machineToyInitial.activeModel machineToyInitial.ontology machineToyInitial = true ∧
    machineToy.chooseAction
      (reflexiveOntologyStep machineToy machineToyInitial ()).activeModel
      (reflexiveOntologyStep machineToy machineToyInitial ()).ontology
      (reflexiveOntologyStep machineToy machineToyInitial ()) = false := by
  constructor <;> rfl

/-- Under the revised model and policy, the next forecast matches the next actual outcome. -/
theorem machine_toy_revised_model_predicts_next_outcome :
    (machineToy.predict
      (reflexiveOntologyStep machineToy machineToyInitial ()).activeModel
      (reflexiveOntologyStep machineToy machineToyInitial ()).ontology
      (reflexiveOntologyStep machineToy machineToyInitial ())
      (machineToy.chooseAction
        (reflexiveOntologyStep machineToy machineToyInitial ()).activeModel
        (reflexiveOntologyStep machineToy machineToyInitial ()).ontology
        (reflexiveOntologyStep machineToy machineToyInitial ())) ()).material =
    (machineToy.realize
      (reflexiveOntologyStep machineToy machineToyInitial ())
      (machineToy.chooseAction
        (reflexiveOntologyStep machineToy machineToyInitial ()).activeModel
        (reflexiveOntologyStep machineToy machineToyInitial ()).ontology
        (reflexiveOntologyStep machineToy machineToyInitial ())) ()).material := by
  rfl

/-- Both the pre-revision and post-revision configurations satisfy the reserve safety threshold. -/
theorem machine_toy_viable_region_is_safe :
    machineToyViableRegion ⊆ (reflexiveOntologySystem machineToy).K := by
  intro state hState
  change state = machineToyInitial ∨ state = machineToyAfterRevision at hState
  change 4 ≤ state.resources
  rcases hState with rfl | rfl <;> decide

/-- The initial configuration transitions into the post-revision configuration, which is a fixed
point under the revised action rule. Hence the finite set is controlled invariant. -/
theorem machine_toy_viable_region_is_invariant :
    Inv (reflexiveOntologySystem machineToy) machineToyViableRegion := by
  constructor
  · exact machine_toy_viable_region_is_safe
  · intro state hState
    refine ⟨(), ?_⟩
    intro disturbance _
    change state = machineToyInitial ∨ state = machineToyAfterRevision at hState
    change reflexiveOntologyStep machineToy state disturbance ∈ machineToyViableRegion
    cases disturbance
    rcases hState with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inr rfl

/-- Lean proves this toy system maintains at least four reserve units indefinitely, including the
model/ontology revision triggered by its initial prediction error. -/
theorem machine_toy_preserves_reserve_forever :
    Recursive (reflexiveOntologySystem machineToy) machineToyInitial := by
  apply reflexive_ontology_invariant_gives_indefinite_safety machineToy
    machineToyViableRegion machine_toy_viable_region_is_invariant
  left
  rfl

end OWRV.ROIE
