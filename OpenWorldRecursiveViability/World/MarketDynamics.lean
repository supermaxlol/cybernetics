/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.World.MarketMicrostructure
import OpenWorldRecursiveViability.Cybernetics.DynamicAllocation
import Mathlib.Tactic.Ring

/-!
# Adaptive fund dynamics under forecasted market scenarios

This module connects market execution to the generic robust viability kernel. A decision submits a
signed order; the order consumes cash or funding room and changes inventory. A realized event then
updates the market, charges operating and funding costs, and revises the fund's model state. The
controller sees a forecast support, while actual events are separate and must be covered by it.

All claims remain conditional on the supplied scenario support and simplified execution/funding
rules. The module is a formal control model, not a calibrated trading strategy.
-/

namespace OWRV.MarketDynamics

open OWRV.MarketMicrostructure

variable {Belief Action : Type}

noncomputable section

/-- Fund plus the currently observed market and the fund's internal model/belief state. -/
structure SystemState (Belief : Type) where
  fund : FundState
  market : MarketState
  belief : Belief

/-- A realized outcome contains the post-external-shock market snapshot and operating cash flow.
Own-order impact is applied by the system transition after this event is observed. -/
structure MarketEvent where
  market : MarketState
  operatingCashFlow : ℝ

/-- Basic physical conditions required for a market snapshot to be meaningful in this model. -/
def wellFormedMarket (m : MarketState) : Prop :=
  0 ≤ m.markPrice ∧ 0 ≤ m.spread ∧ 0 ≤ m.bidDepth ∧
    0 ≤ m.impactPerDepth ∧ 0 ≤ m.volatility ∧ 0 ≤ m.marginRate

/-- Signed execution cost: buys spend the marked notional plus spread and impact; sells receive
the corresponding amount net of those costs. -/
def executionCost (m : MarketState) (signedQuantity : ℝ) : ℝ :=
  signedQuantity * m.markPrice +
    |signedQuantity| * (m.spread / 2 +
      m.impactPerDepth * |signedQuantity| / max m.bidDepth 1)

/-- Facility draw covers the part of an order cost that exceeds cash on hand. -/
def fundingDraw (f : FundState) (cost : ℝ) : ℝ := max (cost - f.cash) 0

/-- Cash after execution and any draw from the available funding line. -/
def cashAfterExecution (f : FundState) (cost : ℝ) : ℝ :=
  f.cash - cost + fundingDraw f cost

/-- Remaining funding room after execution. -/
def fundingRoomAfterExecution (f : FundState) (cost : ℝ) : ℝ :=
  f.fundingRoom - fundingDraw f cost

/-- Apply a fully feasible order to cash, funding room, and inventory. -/
def executeOrder (m : MarketState) (f : FundState) (signedQuantity : ℝ) : FundState :=
  let cost := executionCost m signedQuantity
  { cash := cashAfterExecution f cost
    collateral := f.collateral
    fundingRoom := fundingRoomAfterExecution f cost
    longPosition := f.longPosition + signedQuantity }

/-- Positive funding rates incur a recurring charge on marked exposure. -/
def fundingCharge (m : MarketState) (f : FundState) : ℝ :=
  |f.longPosition| * m.markPrice * max m.fundingRate 0

/-- The order also changes the realized market mark through its own linear impact. -/
def marketAfterOrder (m : MarketState) (signedQuantity : ℝ) : MarketState :=
  { m with markPrice := markAfterOwnOrder m signedQuantity }

/-- Realize a market event after executing the order, charging funding, and collecting operating
cash flow. -/
def realizeEvent (f : FundState) (externalMarket : MarketState)
    (operatingCashFlow : ℝ) : FundState :=
  { f with cash := f.cash + operatingCashFlow - fundingCharge externalMarket f }

/-- Protocol specifying forecast support, which outcomes are physically admissible, and how the
internal model changes after observing a realized event. -/
structure Protocol (Belief Action : Type) where
  reserveFloor : ℝ
  orderQuantity : Action → ℝ
  actionValue : SystemState Belief → Action → ℝ
  forecastSupport : SystemState Belief → Set MarketEvent
  actualAdmissible : SystemState Belief → MarketEvent → Prop
  forecastCoversActual : ∀ x e, actualAdmissible x e → e ∈ forecastSupport x
  reviseBelief : SystemState Belief → Action → MarketEvent → Belief

/-- Market-specific safety includes nonnegative cash, funding room, collateral, and long inventory,
valid market parameters, and enough executable liquidity to meet the reserve floor. -/
def safe (reserve : ℝ) (x : SystemState Belief) : Prop :=
  wellFormedMarket x.market ∧
    0 ≤ x.fund.cash ∧ 0 ≤ x.fund.fundingRoom ∧ 0 ≤ x.fund.collateral ∧
    0 ≤ x.fund.longPosition ∧ reserve ≤ executableNetLiquidity x.market x.fund

/-- A trade must fit current inventory and depth, use an online venue unless it is a no-op, and be
affordable from cash plus the remaining funding line. -/
def orderFeasible (p : Protocol Belief Action) (x : SystemState Belief) (a : Action) : Prop :=
  let q := p.orderQuantity a
  let cost := executionCost x.market q
  0 ≤ x.fund.cash ∧ 0 ≤ x.fund.fundingRoom ∧
    0 ≤ x.fund.longPosition + q ∧
    |q| ≤ max x.market.bidDepth 0 ∧
    (q = 0 ∨ x.market.venueOnline = true) ∧
    cost ≤ x.fund.cash + x.fund.fundingRoom

/-- One adaptive fund step: execute the chosen order, apply its impact to the realized market,
charge funding, collect operating cash flow, and update the internal belief. -/
def nextState (p : Protocol Belief Action) (x : SystemState Belief) (a : Action)
    (e : MarketEvent) : SystemState Belief :=
  let q := p.orderQuantity a
  let traded := executeOrder x.market x.fund q
  let realizedMarket := marketAfterOrder e.market q
  { fund := realizeEvent traded realizedMarket e.operatingCashFlow
    market := realizedMarket
    belief := p.reviseBelief x a e }

/-- The market protocol as an instance of the repository's generic robust viability model. Its
disturbances are the forecasted market-event support. -/
def dynamicModel (p : Protocol Belief Action) : RDS.DynamicAllocation.Model
    (SystemState Belief) Action MarketEvent where
  safe := safe p.reserveFloor
  admissible := fun x e => e ∈ p.forecastSupport x
  feasible := orderFeasible p
  next := nextState p
  value := p.actionValue

theorem fundingDraw_le_room (f : FundState) (cost : ℝ)
    (hroom : 0 ≤ f.fundingRoom)
    (haffordable : cost ≤ f.cash + f.fundingRoom) :
    fundingDraw f cost ≤ f.fundingRoom := by
  unfold fundingDraw
  apply max_le
  · linarith
  · exact hroom

theorem cashAfterExecution_nonneg (f : FundState) (cost : ℝ) :
    0 ≤ cashAfterExecution f cost := by
  unfold cashAfterExecution fundingDraw
  by_cases h : cost ≤ f.cash
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith
  · have h' : 0 ≤ cost - f.cash := by linarith
    rw [max_eq_left h']
    nlinarith

theorem fundingRoomAfterExecution_nonneg (f : FundState) (cost : ℝ)
    (hroom : 0 ≤ f.fundingRoom)
    (haffordable : cost ≤ f.cash + f.fundingRoom) :
    0 ≤ fundingRoomAfterExecution f cost := by
  unfold fundingRoomAfterExecution
  exact sub_nonneg.mpr (fundingDraw_le_room f cost hroom haffordable)

theorem execution_conserves_cash_plus_funding (f : FundState) (cost : ℝ) :
    cashAfterExecution f cost + fundingRoomAfterExecution f cost =
      f.cash + f.fundingRoom - cost := by
  unfold cashAfterExecution fundingRoomAfterExecution
  ring

theorem executeOrder_preserves_nonnegative_cash_and_room
    (m : MarketState) (f : FundState) (q : ℝ)
    (hroom : 0 ≤ f.fundingRoom)
    (haffordable : executionCost m q ≤ f.cash + f.fundingRoom) :
    0 ≤ (executeOrder m f q).cash ∧ 0 ≤ (executeOrder m f q).fundingRoom := by
  constructor
  · exact cashAfterExecution_nonneg f (executionCost m q)
  · exact fundingRoomAfterExecution_nonneg f (executionCost m q) hroom haffordable

/-- From a kernel state, the value-maximizing feedback order keeps every forecasted next state in
the market viability kernel. -/
theorem feedbackPolicy_preserves_forecasted_viability
    [Fintype Action] [Nonempty Action]
    (p : Protocol Belief Action) {x : SystemState Belief}
    (hx : x ∈ RDS.DynamicAllocation.viabilityKernel (dynamicModel p)) :
    ∀ e, e ∈ p.forecastSupport x →
      nextState p x (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p) x) e ∈
        RDS.DynamicAllocation.viabilityKernel (dynamicModel p) := by
  intro e he
  have hpres := RDS.DynamicAllocation.feedbackPolicy_preserves (dynamicModel p) hx
  exact hpres.2 e he

/-- Among the finite menu of feasible orders that preserve the kernel, the feedback policy chooses
one with maximal supplied value. -/
theorem feedbackPolicy_best_value
    [Fintype Action] [Nonempty Action]
    (p : Protocol Belief Action) {x : SystemState Belief}
    (hx : x ∈ RDS.DynamicAllocation.viabilityKernel (dynamicModel p))
    {a : Action}
    (ha : RDS.DynamicAllocation.kernelAction (dynamicModel p) x a) :
      p.actionValue x a ≤
        p.actionValue x (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p) x) := by
  exact RDS.DynamicAllocation.feedbackPolicy_best (dynamicModel p) hx ha

/-- Forecast coverage turns robust protection of the forecast support into protection of every
admissible realized market event. -/
theorem feedbackPolicy_preserves_actual_viability
    [Fintype Action] [Nonempty Action]
    (p : Protocol Belief Action) {x : SystemState Belief}
    (hx : x ∈ RDS.DynamicAllocation.viabilityKernel (dynamicModel p))
    (e : MarketEvent) (he : p.actualAdmissible x e) :
      nextState p x (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p) x) e ∈
        RDS.DynamicAllocation.viabilityKernel (dynamicModel p) := by
  apply feedbackPolicy_preserves_forecasted_viability p hx e
  exact p.forecastCoversActual x e he

/-- The chosen policy's next state is safe after any actual event covered by its forecast. -/
theorem feedbackPolicy_next_state_safe
    [Fintype Action] [Nonempty Action]
    (p : Protocol Belief Action) {x : SystemState Belief}
    (hx : x ∈ RDS.DynamicAllocation.viabilityKernel (dynamicModel p))
    (e : MarketEvent) (he : p.actualAdmissible x e) :
      safe p.reserveFloor
        (nextState p x (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p) x) e) := by
  have hnext := feedbackPolicy_preserves_actual_viability p hx e he
  exact (RDS.DynamicAllocation.kernel_action_exists (dynamicModel p) hnext).1

/-- Starting in the robust kernel, repeated feedback remains viable for every sequence of actual
events admitted by the protocol and covered by each current forecast. -/
theorem feedback_trajectory_stays_viable
    [Fintype Action] [Nonempty Action]
    (p : Protocol Belief Action) (x₀ : SystemState Belief)
    (h₀ : x₀ ∈ RDS.DynamicAllocation.viabilityKernel (dynamicModel p))
    (events : ℕ → MarketEvent)
    (hactual : ∀ n,
      p.actualAdmissible
        (RDS.DynamicAllocation.trajectory (dynamicModel p)
          (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p)) x₀ events n)
        (events n)) :
      ∀ n, RDS.DynamicAllocation.trajectory (dynamicModel p)
        (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p)) x₀ events n ∈
          RDS.DynamicAllocation.viabilityKernel (dynamicModel p) := by
  apply RDS.DynamicAllocation.trajectory_stays_viable (dynamicModel p) x₀ h₀ events
  intro n
  exact p.forecastCoversActual _ _ (hactual n)

/-- In addition to viability, every trajectory state is safe. -/
theorem feedback_trajectory_stays_safe
    [Fintype Action] [Nonempty Action]
    (p : Protocol Belief Action) (x₀ : SystemState Belief)
    (h₀ : x₀ ∈ RDS.DynamicAllocation.viabilityKernel (dynamicModel p))
    (events : ℕ → MarketEvent)
    (hactual : ∀ n,
      p.actualAdmissible
        (RDS.DynamicAllocation.trajectory (dynamicModel p)
          (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p)) x₀ events n)
        (events n)) :
      ∀ n, safe p.reserveFloor
        (RDS.DynamicAllocation.trajectory (dynamicModel p)
          (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p)) x₀ events n) := by
  intro n
  have hviable := feedback_trajectory_stays_viable p x₀ h₀ events hactual n
  exact (RDS.DynamicAllocation.kernel_action_exists (dynamicModel p) hviable).1

end

end OWRV.MarketDynamics
