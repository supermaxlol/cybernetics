/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Cybernetics.LongRunViablePolicy

/-!
# The generative seed recursion

The seed is not a prewritten trajectory. It is a state, a forecast/realization
split, a rule for revising the state and inherited record, and a viability-
constrained decision rule. Different current states, actions, and outcomes
generate different continuations. The application must specify and prove what
the inherited record retains; this interface alone does not guarantee lossless
memory. The transition interface is the fixed formal metalevel here; the
configuration can contain revisable ontology, model, and governance code, but
the recursion mechanism itself changes only in a higher-level model.
-/

namespace OWRV.GenerativeSeed

noncomputable section

/-- The forecast contains a summary and the set of outcomes still considered
possible; it does not reveal which outcome will actually occur. -/
structure ForecastEnvelope (Outcome Features : Type*) where
  summary : Features
  possible : Set Outcome

/-- Current configuration and inherited work/history are separate but
co-evolving parts of the state. `Inherited` may hold a bounded sufficient
summary, versioned records, prior decisions, pipeline state, or another
application-specific memory. -/
structure State (Configuration Inherited : Type*) where
  configuration : Configuration
  inherited : Inherited
  deriving Fintype

/-- The seed mechanism used at every generation. Forecasting sees the current
state but not the realized outcome. The prediction and actual configuration
are compared by `revise`; the inherited record is updated from the same event.
The material projection is required to remain the one produced by realization.
-/
structure Mechanism (Configuration Material Inherited Decision Outcome Features : Type*) where
  material : Configuration → Material
  admissible : State Configuration Inherited → Outcome → Prop
  forecast : State Configuration Inherited → ForecastEnvelope Outcome Features
  forecastCovers : ∀ x outcome, admissible x outcome → outcome ∈ (forecast x).possible
  admissibleNonempty : ∀ x, ∃ outcome, admissible x outcome
  feasible : State Configuration Inherited → Decision → Prop
  safe : State Configuration Inherited → Prop
  predict : State Configuration Inherited → Decision → ForecastEnvelope Outcome Features → Configuration
  realize : State Configuration Inherited → Decision → Outcome → Configuration
  revise : State Configuration Inherited → Decision → ForecastEnvelope Outcome Features →
    Configuration → Configuration → Configuration
  inherit : State Configuration Inherited → Decision → ForecastEnvelope Outcome Features →
    Outcome → Configuration → Configuration → Configuration → Inherited
  materialConsistent : ∀ x decision forecast predicted actual,
    material (revise x decision forecast predicted actual) = material actual
  stageCost : State Configuration Inherited → Decision → Outcome → ℝ
  oneStepValue : State Configuration Inherited → Decision → ℝ

variable {Configuration Material Inherited Decision Outcome Features : Type*}
  (seed : Mechanism Configuration Material Inherited Decision Outcome Features)

/-- One seed transition: form a forecast; predict from that forecast; receive
the actual outcome; revise the configuration; and update the inherited record
from the decision and prediction/realization pair. Whether this update keeps
all raw history or a sufficient summary is specified by the application. -/
def step (x : State Configuration Inherited) (decision : Decision)
    (outcome : Outcome) : State Configuration Inherited :=
  let forecast := seed.forecast x
  let predicted := seed.predict x decision forecast
  let actual := seed.realize x decision outcome
  let revised := seed.revise x decision forecast predicted actual
  { configuration := revised
    inherited := seed.inherit x decision forecast outcome predicted actual revised }

/-- The material part of the next configuration comes from actual realization;
ontology/model revision cannot rewrite the event that already occurred. -/
theorem step_material_is_realized (x : State Configuration Inherited)
    (decision : Decision) (outcome : Outcome) :
    seed.material (step seed x decision outcome).configuration =
      seed.material (seed.realize x decision outcome) := by
  simp [step, seed.materialConsistent]

/-- The recursive seed becomes an ordinary viability allocation model. The
finite Bellman module then chooses among decisions that preserve the robust
kernel and optimizes the supplied discounted lifetime objective. -/
def allocationModel : RDS.DynamicAllocation.Model
    (State Configuration Inherited) Decision Outcome where
  safe := seed.safe
  admissible := seed.admissible
  feasible := seed.feasible
  next := step seed
  value := seed.oneStepValue

instance : OWRV.LongRunViability.AdmissibleOutcomesNonempty (allocationModel seed) where
  exists_at := fun x => seed.admissibleNonempty x.1

/-- Bellman-selected seed action at the current viable inherited state. -/
noncomputable def policy [Fintype Configuration] [Fintype Inherited]
    [Fintype Decision] [Fintype Outcome]
    (β : ℝ) (hβ : 0 ≤ β) (hβ' : β < 1)
    (x : OWRV.LongRunViability.ViableState (allocationModel seed)) :
    OWRV.LongRunViability.ViableAction (allocationModel seed) x :=
  OWRV.LongRunViability.policy (allocationModel seed) seed.stageCost β hβ hβ' x

/-- Each outcome following the Bellman-selected decision remains safe. The
discounted lifetime minimax statement is `LongRunViability.lifetime_minimax`
applied to `allocationModel seed`. -/
theorem selected_step_safe [Fintype Configuration] [Fintype Inherited]
    [Fintype Decision] [Fintype Outcome]
    (β : ℝ) (hβ : 0 ≤ β) (hβ' : β < 1)
    (x : OWRV.LongRunViability.ViableState (allocationModel seed))
    (outcome : Outcome) (houtcome : seed.admissible x.1 outcome) :
    seed.safe (step seed x.1 (policy seed β hβ hβ' x).1 outcome) := by
  have hnext :
      step seed x.1 (policy seed β hβ hβ' x).1 outcome ∈
        RDS.DynamicAllocation.viabilityKernel (allocationModel seed) :=
    (policy seed β hβ hβ' x).2.2 outcome houtcome
  exact (RDS.DynamicAllocation.kernel_action_exists
    (allocationModel seed) hnext).1

end
end OWRV.GenerativeSeed
