/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Cybernetics.DynamicAllocation
import OpenWorldRecursiveViability.Information.TruthFeedback
import OpenWorldRecursiveViability.Architectures.FiveOrgan.WatcherCompliance
import OpenWorldRecursiveViability.ROIE.ReflexiveOntologyMachine
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Integrated cybernetic viability with a revisable ontology

This module composes the existing Watcher, evidence-review, reflexive-ontology,
and dynamic-allocation results into one state-feedback system. The five organs
are explicit capabilities. A decision bundles a control action with maintenance,
upgrades, and a Watcher check. All expenditure draws on one reserve. Capacity
depreciates, evidence can expand and filter the candidate catalogue, and the
scenario catalogue is revised as observations arrive. The robust viability
kernel then selects a highest-valued decision among those that preserve the
kernel under every admissible disturbance and scenario.

The predictor receives a forecast made from the current state, never the storm
that is subsequently realized. A forecast records estimated features and a set
of possible storms; the actual storm is supplied only to the realization and
resource-update functions. The proof is conditional on forecast coverage and
the other supplied transition, measurement, scenario, and adequacy rules. It
does not establish them for a real institution or prove global infinite-horizon
reward optimality.
-/

namespace OWRV.IntegratedShip

open OWRV.ROIE

inductive Organ where
  | skin
  | memory
  | spotlight
  | brake
  | watcher
  deriving DecidableEq, Repr

instance : Fintype Organ := ⟨{.skin, .memory, .spotlight, .brake, .watcher}, by
  intro organ
  cases organ <;> simp⟩

structure Resources (H S : Type) : Type where
  capacity : Organ → ℝ
  reserve : ℝ
  hypotheses : Finset H
  scenarioCatalog : Finset S
  watcherAccuracy : ℝ

abbrev State (W H S Observation I Claim Ontology ModelCode Governance : Type)
    :=
  ReflexiveOntologyState W (Resources H S) Observation (List (I × ℝ)) Claim
    Ontology ModelCode Governance

/-- A forecast describes storm features and the set of actual storms that are
still considered possible. It is not itself the storm that will occur. -/
structure StormForecast (Storm Features : Type) where
  summary : Features
  possibleStorms : Set Storm

variable {W H S Observation I Claim Ontology ModelCode Governance Concept Meaning
  Control Storm Features Decision : Type}

/-- Reflexive state machine with separate forecast and realization inputs.
The forecast is generated from the current joint state. The environment later
supplies an actual storm to `realize`; it does not feed that storm to `predict`.
Every admissible actual storm must be contained in the forecast's possibility
set, though the forecast need not identify which member will occur. -/
structure ForecastedReflexiveMachine (W H S Observation I Claim Ontology ModelCode
    Governance Concept Meaning Control Storm Features : Type) where
  meaning : ModelCode → Ontology → State W H S Observation I Claim Ontology ModelCode Governance →
    Concept → Meaning
  recognize : ModelCode → Ontology → State W H S Observation I Claim Ontology ModelCode Governance →
    Claim → InstitutionalStatus
  chooseAction : ModelCode → Ontology → State W H S Observation I Claim Ontology ModelCode Governance →
    Control
  admissibleStorm : State W H S Observation I Claim Ontology ModelCode Governance → Storm → Prop
  forecast : State W H S Observation I Claim Ontology ModelCode Governance → StormForecast Storm Features
  forecastSound : ∀ x storm, admissibleStorm x storm → storm ∈ (forecast x).possibleStorms
  predict : ModelCode → Ontology → State W H S Observation I Claim Ontology ModelCode Governance →
    Control → StormForecast Storm Features →
    State W H S Observation I Claim Ontology ModelCode Governance
  realize : State W H S Observation I Claim Ontology ModelCode Governance → Control → Storm →
    State W H S Observation I Claim Ontology ModelCode Governance
  reviseOntology : State W H S Observation I Claim Ontology ModelCode Governance →
    State W H S Observation I Claim Ontology ModelCode Governance →
    State W H S Observation I Claim Ontology ModelCode Governance → Ontology
  reviseModel : State W H S Observation I Claim Ontology ModelCode Governance →
    State W H S Observation I Claim Ontology ModelCode Governance →
    State W H S Observation I Claim Ontology ModelCode Governance → ModelCode
  reviseClaim : State W H S Observation I Claim Ontology ModelCode Governance →
    State W H S Observation I Claim Ontology ModelCode Governance →
    State W H S Observation I Claim Ontology ModelCode Governance → Claim
  reviseGovernance : State W H S Observation I Claim Ontology ModelCode Governance →
    State W H S Observation I Claim Ontology ModelCode Governance →
    State W H S Observation I Claim Ontology ModelCode Governance → Governance
  safe : W → Resources H S → Prop

/-- The full rule set that connects the cybernetic organs to the reflexive
state machine. `Decision` is a finite menu supplied by an application; its
control component must agree with the reflexive controller's current choice.
The remaining components allocate upkeep, upgrades, and sensing. -/
structure Protocol (W H S Observation I Claim Ontology ModelCode Governance Concept Meaning
    Control Storm Features Decision : Type) where
  machine : ForecastedReflexiveMachine W H S Observation I Claim Ontology ModelCode Governance
    Concept Meaning Control Storm Features
  controlOf : Decision → Control
  maintenance : Decision → Organ → ℝ
  upgrade : Decision → Organ → ℝ
  inspect : Decision → Bool
  depreciation : State W H S Observation I Claim Ontology ModelCode Governance → Organ → ℝ
  maintenancePrice : State W H S Observation I Claim Ontology ModelCode Governance → Organ → ℝ
  upgradePrice : State W H S Observation I Claim Ontology ModelCode Governance → Organ → ℝ
  income : State W H S Observation I Claim Ontology ModelCode Governance → Storm → S → ℝ
  essentialCost : State W H S Observation I Claim Ontology ModelCode Governance → Storm → S → ℝ
  /-- Conservative estimate of net operating cashflow, computed from the
  forecast's features and possibility set without access to the realized storm. -/
  forecastNetFlow : State W H S Observation I Claim Ontology ModelCode Governance → Decision →
    StormForecast Storm Features → ℝ
  inspectionCost : State W H S Observation I Claim Ontology ModelCode Governance → ℝ
  watcherAlpha : State W H S Observation I Claim Ontology ModelCode Governance → ℝ
  watcherBeta : State W H S Observation I Claim Ontology ModelCode Governance → ℝ
  watcherR1 : State W H S Observation I Claim Ontology ModelCode Governance → ℝ
  watcherR0 : State W H S Observation I Claim Ontology ModelCode Governance → ℝ
  watcherCompliance : State W H S Observation I Claim Ontology ModelCode Governance → ℝ
  admissibleScenario : State W H S Observation I Claim Ontology ModelCode Governance → S → Prop
  /-- Forecast soundness: for every covered admissible event, the forecasted
  operating margin is no more optimistic than the realized margin. -/
  forecastNetFlowSound : ∀ x a d s,
    machine.admissibleStorm x d → d ∈ (machine.forecast x).possibleStorms →
    admissibleScenario x s →
    forecastNetFlow x a (machine.forecast x) ≤ income x d s - essentialCost x d s
  proposeScenarios : State W H S Observation I Claim Ontology ModelCode Governance →
    List (I × ℝ) → Finset S
  successors : State W H S Observation I Claim Ontology ModelCode Governance → W → H → Finset H
  additions : State W H S Observation I Claim Ontology ModelCode Governance → W → Finset H
  predictCandidate : State W H S Observation I Claim Ontology ModelCode Governance → H → I → ℝ
  tolerance : State W H S Observation I Claim Ontology ModelCode Governance → I → ℝ
  capacityFloor : Organ → ℝ
  reserveFloor : ℝ
  ontologyAdequate : State W H S Observation I Claim Ontology ModelCode Governance → Prop
  representationAdequate : State W H S Observation I Claim Ontology ModelCode Governance → Prop
  value : State W H S Observation I Claim Ontology ModelCode Governance → Decision → ℝ

def upkeepUpgradeCost (p : Protocol W H S Observation I Claim Ontology ModelCode Governance
    Concept Meaning Control Storm Features Decision) (x : State W H S Observation I Claim Ontology ModelCode Governance) (a : Decision) : ℝ :=
  Finset.univ.sum fun organ =>
    p.maintenancePrice x organ * p.maintenance a organ +
      p.upgradePrice x organ * p.upgrade a organ

def outlay (p : Protocol W H S Observation I Claim Ontology ModelCode Governance
    Concept Meaning Control Storm Features Decision) (x : State W H S Observation I Claim Ontology ModelCode Governance) (a : Decision) : ℝ :=
  upkeepUpgradeCost p x a + if p.inspect a then p.inspectionCost x else 0

def capacityAfter (p : Protocol W H S Observation I Claim Ontology ModelCode Governance
    Concept Meaning Control Storm Features Decision) (x : State W H S Observation I Claim Ontology ModelCode Governance) (a : Decision)
    (organ : Organ) : ℝ :=
  x.resources.capacity organ + p.maintenance a organ - p.depreciation x organ + p.upgrade a organ

def reserveAfter (p : Protocol W H S Observation I Claim Ontology ModelCode Governance
    Concept Meaning Control Storm Features Decision) (x : State W H S Observation I Claim Ontology ModelCode Governance) (a : Decision)
    (d : Storm) (s : S) : ℝ :=
  x.resources.reserve + (p.income x d s - p.essentialCost x d s) - outlay p x a

/-- Predicted reserve uses only the current state and state-based forecast. -/
def forecastReserveAfter (p : Protocol W H S Observation I Claim Ontology ModelCode Governance
    Concept Meaning Control Storm Features Decision)
    (x : State W H S Observation I Claim Ontology ModelCode Governance) (a : Decision) : ℝ :=
  x.resources.reserve + p.forecastNetFlow x a (p.machine.forecast x) - outlay p x a

def watcherAfter (p : Protocol W H S Observation I Claim Ontology ModelCode Governance
    Concept Meaning Control Storm Features Decision) (x : State W H S Observation I Claim Ontology ModelCode Governance) (a : Decision) : ℝ :=
  if p.inspect a then
    OWRV.WatcherCompliance.accQ x.resources.watcherAccuracy (p.watcherAlpha x)
      (p.watcherBeta x) (p.watcherR1 x) (p.watcherR0 x) (p.watcherCompliance x)
  else x.resources.watcherAccuracy

def candidateBase [DecidableEq H] (p : Protocol W H S Observation I Claim Ontology ModelCode Governance
    Concept Meaning Control Storm Features Decision) (x : State W H S Observation I Claim Ontology ModelCode Governance) (w : W) : Finset H :=
  (x.resources.hypotheses.biUnion (p.successors x w)) ∪ p.additions x w

noncomputable def candidatesAfter [DecidableEq H] (p : Protocol W H S Observation I Claim Ontology ModelCode Governance
    Concept Meaning Control Storm Features Decision) (x : State W H S Observation I Claim Ontology ModelCode Governance) (a : Decision)
    (w : W) (samples : List (I × ℝ)) : Finset H :=
  let expanded := candidateBase p x w
  if p.inspect a then
    RDS.TruthFeedback.review (p.predictCandidate x) (p.tolerance x) expanded samples
  else expanded

noncomputable def resourcesAfterForecast [DecidableEq H] [DecidableEq S]
    (p : Protocol W H S Observation I Claim Ontology ModelCode Governance
    Concept Meaning Control Storm Features Decision) (x : State W H S Observation I Claim Ontology ModelCode Governance) (a : Decision)
    (w : W) (samples : List (I × ℝ)) : Resources H S :=
  { capacity := capacityAfter p x a
    reserve := forecastReserveAfter p x a
    hypotheses := candidatesAfter p x a w samples
    scenarioCatalog := x.resources.scenarioCatalog ∪ p.proposeScenarios x samples
    watcherAccuracy := watcherAfter p x a }

noncomputable def resourcesAfterActual [DecidableEq H] [DecidableEq S]
    (p : Protocol W H S Observation I Claim Ontology ModelCode Governance
    Concept Meaning Control Storm Features Decision) (x : State W H S Observation I Claim Ontology ModelCode Governance) (a : Decision)
    (d : Storm) (s : S) (w : W) (samples : List (I × ℝ)) : Resources H S :=
  { capacity := capacityAfter p x a
    reserve := reserveAfter p x a d s
    hypotheses := candidatesAfter p x a w samples
    scenarioCatalog := x.resources.scenarioCatalog ∪ p.proposeScenarios x samples ∪ {s}
    watcherAccuracy := watcherAfter p x a }

def withResources (x : State W H S Observation I Claim Ontology ModelCode Governance) (r : Resources H S) : State W H S Observation I Claim Ontology ModelCode Governance :=
  { x with resources := r }

/-- One complete step: the reflexive controller acts under its current model;
the chosen decision funds upkeep/upgrades and optional checking; realized
evidence updates candidate and scenario catalogues; then ontology, model,
claim, and governance are revised from forecast versus outcome. -/
noncomputable def step [DecidableEq H] [DecidableEq S]
    (p : Protocol W H S Observation I Claim Ontology ModelCode Governance
    Concept Meaning Control Storm Features Decision) (x : State W H S Observation I Claim Ontology ModelCode Governance) (a : Decision)
    (z : Storm × S) : State W H S Observation I Claim Ontology ModelCode Governance := by
  let d := z.1
  let s := z.2
  let control := p.controlOf a
  let forecast := p.machine.forecast x
  let predictedRaw := p.machine.predict x.activeModel x.ontology x control forecast
  let actualRaw := p.machine.realize x control d
  let predicted := withResources predictedRaw
    (resourcesAfterForecast p x a predictedRaw.material predictedRaw.evidence)
  let actual := withResources actualRaw
    (resourcesAfterActual p x a d s actualRaw.material actualRaw.evidence)
  exact {
    material := actual.material
    resources := actual.resources
    observation := actual.observation
    evidence := actual.evidence
    claim := p.machine.reviseClaim x predicted actual
    ontology := p.machine.reviseOntology x predicted actual
    activeModel := p.machine.reviseModel x predicted actual
    governance := p.machine.reviseGovernance x predicted actual
  }

theorem forecast_reserve_is_conservative
    (p : Protocol W H S Observation I Claim Ontology ModelCode Governance
      Concept Meaning Control Storm Features Decision)
    (x : State W H S Observation I Claim Ontology ModelCode Governance)
    (a : Decision) (storm : Storm) (scenario : S)
    (hadmissible : p.machine.admissibleStorm x storm)
    (hscenario : p.admissibleScenario x scenario) :
    forecastReserveAfter p x a ≤ reserveAfter p x a storm scenario := by
  unfold forecastReserveAfter reserveAfter
  have hmargin := p.forecastNetFlowSound x a storm scenario hadmissible
    (p.machine.forecastSound x storm hadmissible) hscenario
  linarith

def safeState (p : Protocol W H S Observation I Claim Ontology ModelCode Governance
    Concept Meaning Control Storm Features Decision) (x : State W H S Observation I Claim Ontology ModelCode Governance) : Prop :=
  p.machine.safe x.material x.resources ∧
  p.ontologyAdequate x ∧ p.representationAdequate x ∧
  x.resources.reserve ≥ p.reserveFloor ∧
  (∀ organ, x.resources.capacity organ ≥ p.capacityFloor organ) ∧
  0 ≤ x.resources.watcherAccuracy ∧ x.resources.watcherAccuracy ≤ 1 ∧
  x.resources.hypotheses.Nonempty ∧ x.resources.scenarioCatalog.Nonempty ∧
  (∀ storm, p.machine.admissibleStorm x storm →
    storm ∈ (p.machine.forecast x).possibleStorms)

def actionFeasible (p : Protocol W H S Observation I Claim Ontology ModelCode Governance
    Concept Meaning Control Storm Features Decision) (x : State W H S Observation I Claim Ontology ModelCode Governance) (a : Decision) : Prop :=
  p.controlOf a = p.machine.chooseAction x.activeModel x.ontology x ∧
  (∀ organ, 0 ≤ p.maintenance a organ ∧ 0 ≤ p.upgrade a organ ∧
    0 ≤ p.depreciation x organ ∧
    p.depreciation x organ ≤ x.resources.capacity organ + p.maintenance a organ) ∧
  (∀ d s, p.machine.admissibleStorm x d → p.admissibleScenario x s →
    reserveAfter p x a d s ≥ p.reserveFloor ∧
    (∀ organ, capacityAfter p x a organ ≥ p.capacityFloor organ) ∧
    0 ≤ watcherAfter p x a ∧ watcherAfter p x a ≤ 1)

noncomputable def allocationModel [DecidableEq H] [DecidableEq S]
    (p : Protocol W H S Observation I Claim Ontology ModelCode Governance
      Concept Meaning Control Storm Features Decision) :
    RDS.DynamicAllocation.Model (State W H S Observation I Claim Ontology ModelCode Governance)
      Decision (Storm × S) where
  safe := safeState p
  admissible := fun x z => p.machine.admissibleStorm x z.1 ∧ p.admissibleScenario x z.2
  feasible := actionFeasible p
  next := step p
  value := p.value

/-- Every admissible realized storm is one of the outcomes the current forecast
still considers possible. It need not identify which one will occur. -/
theorem forecast_covers_admissible_storm
    (p : Protocol W H S Observation I Claim Ontology ModelCode Governance
      Concept Meaning Control Storm Features Decision)
    (x : State W H S Observation I Claim Ontology ModelCode Governance)
    (storm : Storm) (hadmissible : p.machine.admissibleStorm x storm) :
    storm ∈ (p.machine.forecast x).possibleStorms :=
  p.machine.forecastSound x storm hadmissible

theorem inspected_watcher_gain
    (p : Protocol W H S Observation I Claim Ontology ModelCode Governance
      Concept Meaning Control Storm Features Decision)
    (x : State W H S Observation I Claim Ontology ModelCode Governance) (a : Decision) (hinspect : p.inspect a = true) :
    watcherAfter p x a - x.resources.watcherAccuracy =
      p.watcherCompliance x * ((1 - x.resources.watcherAccuracy) * p.watcherBeta x *
        p.watcherR0 x - x.resources.watcherAccuracy * p.watcherAlpha x *
          (1 - p.watcherR1 x)) := by
  simp [watcherAfter, hinspect, OWRV.WatcherCompliance.gainQ_eq]

theorem uninspected_watcher_unchanged
    (p : Protocol W H S Observation I Claim Ontology ModelCode Governance
      Concept Meaning Control Storm Features Decision)
    (x : State W H S Observation I Claim Ontology ModelCode Governance) (a : Decision) (hinspect : p.inspect a = false) :
    watcherAfter p x a = x.resources.watcherAccuracy := by
  simp [watcherAfter, hinspect]

theorem step_installs_reflexive_revision
    [DecidableEq H] [DecidableEq S]
    (p : Protocol W H S Observation I Claim Ontology ModelCode Governance
      Concept Meaning Control Storm Features Decision)
    (x : State W H S Observation I Claim Ontology ModelCode Governance) (a : Decision) (z : Storm × S) :
    let predictedRaw := p.machine.predict x.activeModel x.ontology x (p.controlOf a) (p.machine.forecast x)
    let actualRaw := p.machine.realize x (p.controlOf a) z.1
    let predicted := withResources predictedRaw
      (resourcesAfterForecast p x a predictedRaw.material predictedRaw.evidence)
    let actual := withResources actualRaw
      (resourcesAfterActual p x a z.1 z.2 actualRaw.material actualRaw.evidence)
    (step p x a z).ontology = p.machine.reviseOntology x predicted actual ∧
      (step p x a z).activeModel = p.machine.reviseModel x predicted actual ∧
      (step p x a z).governance = p.machine.reviseGovernance x predicted actual := by
  constructor
  · rfl
  · constructor <;> rfl

theorem represented_candidate_survives_inspection
    [DecidableEq H]
    (p : Protocol W H S Observation I Claim Ontology ModelCode Governance
      Concept Meaning Control Storm Features Decision)
    (x : State W H S Observation I Claim Ontology ModelCode Governance) (a : Decision) (w : W) (samples : List (I × ℝ))
    (truth nextTruth : H) (hinspect : p.inspect a = true)
    (hin : truth ∈ x.resources.hypotheses)
    (htransition : nextTruth ∈ p.successors x w truth ∨ nextTruth ∈ p.additions x w)
    (haccurate : ∀ z ∈ samples,
      RDS.TruthFeedback.agrees (p.predictCandidate x) (p.tolerance x) nextTruth z) :
    nextTruth ∈ candidatesAfter p x a w samples := by
  simp only [candidatesAfter, hinspect, ↓reduceIte]
  apply RDS.TruthFeedback.truth_retained
    (p.predictCandidate x) (p.tolerance x)
  · unfold candidateBase
    rcases htransition with hnext | hadd
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨truth, hin, hnext⟩)
    · exact Finset.mem_union_right _ hadd
  · exact haccurate

theorem feedback_policy_safe_forever
    [DecidableEq H] [DecidableEq S] [Fintype Decision] [Nonempty Decision]
    (p : Protocol W H S Observation I Claim Ontology ModelCode Governance
      Concept Meaning Control Storm Features Decision)
    (x₀ : State W H S Observation I Claim Ontology ModelCode Governance) (h₀ : x₀ ∈ RDS.DynamicAllocation.viabilityKernel (allocationModel p))
    (z : ℕ → Storm × S)
    (hadmissible : ∀ n,
      (allocationModel p).admissible
        (RDS.DynamicAllocation.trajectory (allocationModel p)
          (RDS.DynamicAllocation.feedbackPolicy (allocationModel p)) x₀ z n) (z n)) :
    ∀ n, safeState p (RDS.DynamicAllocation.trajectory (allocationModel p)
      (RDS.DynamicAllocation.feedbackPolicy (allocationModel p)) x₀ z n) := by
  intro n
  have hkernel := RDS.DynamicAllocation.trajectory_stays_viable
    (allocationModel p) x₀ h₀ z hadmissible n
  exact (RDS.DynamicAllocation.kernel_action_exists (allocationModel p) hkernel).1

theorem feedback_policy_chooses_best_viability_preserving_decision
    [DecidableEq H] [DecidableEq S] [Fintype Decision] [Nonempty Decision]
    (p : Protocol W H S Observation I Claim Ontology ModelCode Governance
      Concept Meaning Control Storm Features Decision)
    {x : State W H S Observation I Claim Ontology ModelCode Governance} (hx : x ∈ RDS.DynamicAllocation.viabilityKernel (allocationModel p))
    {a : Decision}
    (ha : RDS.DynamicAllocation.kernelAction (allocationModel p) x a) :
    p.value x a ≤ p.value x
      (RDS.DynamicAllocation.feedbackPolicy (allocationModel p) x) :=
  RDS.DynamicAllocation.feedbackPolicy_best (allocationModel p) hx ha

end OWRV.IntegratedShip
