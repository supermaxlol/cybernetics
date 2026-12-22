/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.World.MarketDynamics
import Mathlib.Tactic.Ring

/-!
# Capital reproduction for an adaptive fund

This layer makes explicit four flows missing from the single-fund market model:
investor subscriptions, investor return payments, maintenance, and capacity
expansion. Existing capacity depreciates between periods. Subscriptions depend
on the fund's recorded performance through an investor-response function; this
is a modeling assumption, not a theorem that investors always behave this way.

The model remains conditional on the market scenario support, funding-response
rule, return obligations, and resource technology supplied by an application.
It describes one fund. A decentralized network of funds requires a coupled
state, local information and policies, and shared-market transitions.
-/

namespace OWRV.FundCapitalCycle

open OWRV.MarketDynamics

variable {Belief Trade : Type}

noncomputable section

/-- Fund condition, internal market model, productive resource stock, a public
performance record relevant to fundraising, and the currently due investor
return. -/
structure State (Belief : Type) where
  market : OWRV.MarketDynamics.SystemState Belief
  productiveCapacity : ℝ
  trackRecord : ℝ
  investorReturnDue : ℝ

/-- One-period choices: market order, upkeep, capacity expansion, and investor
payment. Upkeep and expansion amounts are spending budgets. -/
structure Action (Trade : Type) where
  trade : Trade
  maintenanceSpend : ℝ
  expansionSpend : ℝ
  investorPayment : ℝ

/-- Protocol for raising capital, maintaining and expanding capacity, updating
the performance record, and setting next period's return obligation. -/
structure Protocol (Belief Trade : Type) where
  market : OWRV.MarketDynamics.Protocol Belief Trade
  marketAction : Action Trade → Trade
  actionValue : State Belief → Action Trade → ℝ
  capacityFloor : ℝ
  /-- Baseline upkeep required to keep the currently deployed resource stock
  from being allowed to run without maintenance. -/
  mandatoryMaintenance : State Belief → ℝ
  mandatoryMaintenance_nonneg : ∀ x, 0 ≤ mandatoryMaintenance x
  /-- Nonnegative new subscriptions as a function of the recorded performance.
  The application must supply and validate this investor-response relationship. -/
  investorResponse : ℝ → ℝ
  investorResponse_nonneg : ∀ record, 0 ≤ investorResponse record
  investorResponse_mono : Monotone investorResponse
  /-- Capital that an action must set aside against its worst modeled loss.
  This is an application-defined risk measure, not a probability forecast. -/
  riskCapitalRequired : State Belief → Action Trade → ℝ
  riskCapitalRequired_nonneg : ∀ x a, 0 ≤ riskCapitalRequired x a
  depreciation : State Belief → OWRV.MarketDynamics.MarketEvent → ℝ
  depreciation_nonneg : ∀ x e, 0 ≤ depreciation x e
  maintenanceRestoration : State Belief → Action Trade → OWRV.MarketDynamics.MarketEvent → ℝ
  maintenanceRestoration_nonneg : ∀ x a e, 0 ≤ maintenanceRestoration x a e
  expansionGain : State Belief → Action Trade → OWRV.MarketDynamics.MarketEvent → ℝ
  expansionGain_nonneg : ∀ x a e, 0 ≤ expansionGain x a e
  updateTrackRecord : State Belief → Action Trade → OWRV.MarketDynamics.MarketEvent → ℝ
  nextReturnDue : State Belief → Action Trade → OWRV.MarketDynamics.MarketEvent → ℝ
  nextReturnDue_nonneg : ∀ x a e, 0 ≤ nextReturnDue x a e

/-- Investor money raised this round, based on the fund's inherited performance
record. It is an inflow; investor payments are a separate outflow. -/
def newInvestorCapital (p : Protocol Belief Trade) (x : State Belief) : ℝ :=
  p.investorResponse x.trackRecord

/-- Fund safety includes market liquidity, enough productive capacity to run,
and cash available for the investor return currently due. -/
def safe (p : Protocol Belief Trade) (x : State Belief) : Prop :=
  OWRV.MarketDynamics.safe p.market.reserveFloor x.market ∧
    p.capacityFloor ≤ x.productiveCapacity ∧
    0 ≤ x.investorReturnDue ∧
    x.investorReturnDue ≤ x.market.fund.cash

/-- Cash-equivalent risk headroom after protecting the reserve, baseline upkeep,
and the investor payment selected for this round. -/
def riskBudget (p : Protocol Belief Trade) (x : State Belief) (a : Action Trade) : ℝ :=
  max (OWRV.MarketMicrostructure.executableNetLiquidity
    x.market.market x.market.fund - p.market.reserveFloor -
    a.maintenanceSpend - a.expansionSpend - a.investorPayment) 0

/-- More executable liquidity gives at least as much risk headroom when the
reserve, upkeep spending, expansion spending, and investor payment are held
fixed. -/
theorem riskBudget_mono_liquidity (p : Protocol Belief Trade) (x y : State Belief)
    (a : Action Trade)
    (hliquid : OWRV.MarketMicrostructure.executableNetLiquidity
        x.market.market x.market.fund ≤
      OWRV.MarketMicrostructure.executableNetLiquidity
        y.market.market y.market.fund) :
    riskBudget p x a ≤ riskBudget p y a := by
  unfold riskBudget
  apply max_le_max
  · linarith
  · exact le_rfl

/-- If the same action needs the same modeled risk capital, added executable
liquidity cannot make that risk requirement less affordable. Other feasibility
conditions and the all-future viability test still apply. -/
theorem riskRequirement_remains_affordable (p : Protocol Belief Trade)
    (x y : State Belief) (a : Action Trade)
    (hliquid : OWRV.MarketMicrostructure.executableNetLiquidity
        x.market.market x.market.fund ≤
      OWRV.MarketMicrostructure.executableNetLiquidity
        y.market.market y.market.fund)
    (hsameRisk : p.riskCapitalRequired x a = p.riskCapitalRequired y a)
    (hbudget : p.riskCapitalRequired x a ≤ riskBudget p x a) :
    p.riskCapitalRequired y a ≤ riskBudget p y a := by
  rw [← hsameRisk]
  exact le_trans hbudget (riskBudget_mono_liquidity p x y a hliquid)

/-- Resource upkeep, expansion, and investor payment must be nonnegative;
investor payment must meet the current due return; and those outflows must be
affordable from cash left after the selected market order. -/
def feasible (p : Protocol Belief Trade) (x : State Belief) (a : Action Trade) : Prop :=
  OWRV.MarketDynamics.orderFeasible p.market x.market (p.marketAction a) ∧
    p.mandatoryMaintenance x ≤ a.maintenanceSpend ∧
    0 ≤ a.expansionSpend ∧
    x.investorReturnDue ≤ a.investorPayment ∧
    let q := p.market.orderQuantity (p.marketAction a)
    let cost := OWRV.MarketDynamics.executionCost x.market.market q
    a.maintenanceSpend + a.expansionSpend + a.investorPayment ≤
      OWRV.MarketDynamics.cashAfterExecution x.market.fund cost ∧
    p.riskCapitalRequired x a ≤ riskBudget p x a

/-- One capital-cycle transition. First realize the market step, then add
subscriptions, pay operating and funding costs, finance upkeep/expansion, pay
investors, depreciate old capacity, and revise the fund's record and obligation. -/
def nextState (p : Protocol Belief Trade) (x : State Belief) (a : Action Trade)
    (e : OWRV.MarketDynamics.MarketEvent) : State Belief :=
  let marketNext := OWRV.MarketDynamics.nextState p.market x.market
    (p.marketAction a) e
  { market := { marketNext with fund :=
      { marketNext.fund with cash :=
          marketNext.fund.cash + newInvestorCapital p x - a.maintenanceSpend -
            a.expansionSpend - a.investorPayment } }
    productiveCapacity := x.productiveCapacity - p.depreciation x e +
      p.maintenanceRestoration x a e + p.expansionGain x a e
    trackRecord := p.updateTrackRecord x a e
    investorReturnDue := p.nextReturnDue x a e }

/-- The capital cycle as a robust viability model. Its admissible disturbances
are the market protocol's forecast support. -/
def dynamicModel (p : Protocol Belief Trade) :
    RDS.DynamicAllocation.Model (State Belief) (Action Trade)
      OWRV.MarketDynamics.MarketEvent where
  safe := safe p
  admissible := fun x e => e ∈ p.market.forecastSupport x.market
  feasible := feasible p
  next := nextState p
  value := p.actionValue

theorem investor_capital_is_nonnegative (p : Protocol Belief Trade) (x : State Belief) :
    0 ≤ newInvestorCapital p x :=
  p.investorResponse_nonneg x.trackRecord

/-- Cash accounting: subscriptions and market cash flow fund resource spending
and investor payments. This identity makes investor inflows and payouts
separate, visible terms. -/
theorem cash_cycle_identity (p : Protocol Belief Trade) (x : State Belief)
    (a : Action Trade) (e : OWRV.MarketDynamics.MarketEvent) :
    (nextState p x a e).market.fund.cash + a.maintenanceSpend + a.expansionSpend +
        a.investorPayment =
      (OWRV.MarketDynamics.nextState p.market x.market (p.marketAction a) e).fund.cash +
        newInvestorCapital p x := by
  simp [nextState]
  ring

/-- Capacity follows the balance of depreciation, maintenance restoration,
and expansion gain. -/
theorem capacity_cycle_identity (p : Protocol Belief Trade) (x : State Belief)
    (a : Action Trade) (e : OWRV.MarketDynamics.MarketEvent) :
    (nextState p x a e).productiveCapacity =
      x.productiveCapacity - p.depreciation x e +
        p.maintenanceRestoration x a e + p.expansionGain x a e := rfl

/-- If a state is in the robust kernel, the selected action preserves it for
every market event covered by the forecast. -/
theorem feedbackPolicy_preserves_forecasted_viability
    [Fintype (Action Trade)] [Nonempty (Action Trade)]
    (p : Protocol Belief Trade) {x : State Belief}
    (hx : x ∈ RDS.DynamicAllocation.viabilityKernel (dynamicModel p)) :
    ∀ e, e ∈ p.market.forecastSupport x.market →
      nextState p x (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p) x) e ∈
        RDS.DynamicAllocation.viabilityKernel (dynamicModel p) := by
  intro e he
  have hpres := RDS.DynamicAllocation.feedbackPolicy_preserves (dynamicModel p) hx
  exact hpres.2 e he

/-- Forecast coverage extends the robust kernel guarantee to every admissible
realized market event. -/
theorem feedbackPolicy_preserves_actual_viability
    [Fintype (Action Trade)] [Nonempty (Action Trade)]
    (p : Protocol Belief Trade) {x : State Belief}
    (hx : x ∈ RDS.DynamicAllocation.viabilityKernel (dynamicModel p))
    (e : OWRV.MarketDynamics.MarketEvent)
    (he : p.market.actualAdmissible x.market e) :
      nextState p x (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p) x) e ∈
        RDS.DynamicAllocation.viabilityKernel (dynamicModel p) := by
  apply feedbackPolicy_preserves_forecasted_viability p hx e
  exact p.market.forecastCoversActual x.market e he

/-- Starting in the viability kernel, the capital-cycle policy remains viable
for every infinite sequence of actual events admitted by and covered by the
current market forecast. -/
theorem feedback_trajectory_stays_safe
    [Fintype (Action Trade)] [Nonempty (Action Trade)]
    (p : Protocol Belief Trade) (x₀ : State Belief)
    (h₀ : x₀ ∈ RDS.DynamicAllocation.viabilityKernel (dynamicModel p))
    (events : ℕ → OWRV.MarketDynamics.MarketEvent)
    (hactual : ∀ n,
      p.market.actualAdmissible
        (RDS.DynamicAllocation.trajectory (dynamicModel p)
          (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p)) x₀ events n).market
        (events n)) :
      ∀ n, safe p
        (RDS.DynamicAllocation.trajectory (dynamicModel p)
          (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p)) x₀ events n) := by
  intro n
  have hviable := RDS.DynamicAllocation.trajectory_stays_viable
    (dynamicModel p) x₀ h₀ events (fun k => p.market.forecastCoversActual _ _ (hactual k)) n
  exact (RDS.DynamicAllocation.kernel_action_exists (dynamicModel p) hviable).1

end
end OWRV.FundCapitalCycle
