/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.World.MarketDynamics
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# A decentralized shared fund with a reserve risk budget

Participants submit a joint plan containing local orders and votes. A weighted quorum gates the
plan. The fund pays execution, chain, compute/data, infrastructure, maintenance, governance, and
distribution costs from one treasury. A plan is accepted only when its costs are budgeted above the
protected reserve. The viability kernel decides whether modeled losses can be absorbed; a stronger
break-even condition is available when income must cover costs in every event.

The resulting state transition has no external-capital term. Conditional on forecast coverage and
the stated resource model, an initially viable fund stays liquid and above its reserve floor. The
theorem does not prove that any real strategy earns enough revenue to justify a particular risk.
-/

namespace OWRV.DecentralizedFund

open OWRV.MarketDynamics OWRV.MarketMicrostructure

variable {Member Belief Plan : Type} [Fintype Member]

noncomputable section

/-- Shared fund ledger. Member positions, common treasury, collateral, and the model belief all
travel together with the current market. -/
structure State (Member Belief : Type) where
  treasury : ℝ
  collateral : ℝ
  fundingRoom : ℝ
  positions : Member → ℝ
  market : MarketState
  belief : Belief

/-- Realized external market conditions. The fund's aggregate order impact is applied in the
transition. -/
structure Event where
  market : MarketState

/-- Weighted yes-votes in a joint plan. -/
def yesWeight (weights : Member → ℕ) (votes : Member → Bool) : ℕ :=
  Finset.univ.sum fun i => if votes i then weights i else 0

theorem yesWeight_unanimous (weights : Member → ℕ) :
    yesWeight weights (fun _ => true) = Finset.univ.sum weights := by
  simp [yesWeight]

/-- Market friction paid on an order, excluding the notional exchanged. -/
def executionFriction (m : MarketState) (q : ℝ) : ℝ :=
  |q| * (m.spread / 2 + m.impactPerDepth * |q| / max m.bidDepth 1)

/-- Network state viewed as one aggregate fund for executable-liquidity and margin checks. -/
def aggregateFund (x : State Member Belief) : FundState :=
  { cash := x.treasury
    collateral := x.collateral
    fundingRoom := x.fundingRoom
    longPosition := Finset.univ.sum x.positions }

/-- A collective plan is finite when instantiated. It contains a yes/no ballot and a signed local
order for each participant; the protocol supplies costs, revenues, and model revision. -/
structure Protocol (Member Belief Plan : Type) [Fintype Member] where
  reserveFloor : ℝ
  liquidityFloor : ℝ
  votingWeight : Member → ℕ
  quorum : ℕ
  voteYes : Plan → Member → Bool
  orderQuantity : Plan → Member → ℝ
  plannedOutlay : State Member Belief → Plan → ℝ
  tradingIncome : State Member Belief → Plan → Event → Member → ℝ
  protocolFeeIncome : State Member Belief → Plan → Event → Member → ℝ
  chainCost : State Member Belief → Plan → Event → Member → ℝ
  computeAndDataCost : State Member Belief → Plan → Event → Member → ℝ
  infrastructureCost : State Member Belief → Plan → Event → Member → ℝ
  maintenanceCost : State Member Belief → Plan → Event → Member → ℝ
  governanceCost : State Member Belief → Plan → Event → Member → ℝ
  distributionCost : State Member Belief → Plan → Event → Member → ℝ
  reviseBelief : State Member Belief → Plan → Event → Belief
  actionValue : State Member Belief → Plan → ℝ
  forecastSupport : State Member Belief → Set Event
  forecastSupportNonempty : ∀ x, ∃ e, e ∈ forecastSupport x
  actualAdmissible : State Member Belief → Event → Prop
  actualAdmissibleNonempty : ∀ x, ∃ e, actualAdmissible x e
  forecastCoversActual : ∀ x e, actualAdmissible x e → e ∈ forecastSupport x

/-- Aggregate signed order submitted by all participants in a plan. -/
def totalOrder (p : Protocol Member Belief Plan) (a : Plan) : ℝ :=
  Finset.univ.sum (p.orderQuantity a)

/-- Sum of modeled trading returns and protocol fees paid into the common treasury. -/
def totalIncome (p : Protocol Member Belief Plan) (x : State Member Belief)
    (a : Plan) (e : Event) : ℝ :=
  Finset.univ.sum (fun i => p.tradingIncome x a e i + p.protocolFeeIncome x a e i)

/-- All recurring and discretionary costs charged to the shared treasury, including market
execution friction, chain fees, compute/data, infrastructure, maintenance, governance, and payouts.
-/
def totalCosts (p : Protocol Member Belief Plan) (x : State Member Belief)
    (a : Plan) (e : Event) : ℝ :=
  executionFriction x.market (totalOrder p a) +
    Finset.univ.sum (fun i =>
      p.chainCost x a e i + p.computeAndDataCost x a e i +
      p.infrastructureCost x a e i + p.maintenanceCost x a e i +
      p.governanceCost x a e i + p.distributionCost x a e i)

/-- Treasury headroom above the protected reserve is the fund's direct cash risk budget. -/
def reserveHeadroom (reserveFloor treasury : ℝ) : ℝ := treasury - reserveFloor

/-- Net loss charged to reserve in one modeled event, clipped at zero. -/
def eventDrawdown (p : Protocol Member Belief Plan) (x : State Member Belief)
    (a : Plan) (e : Event) : ℝ :=
  max (totalCosts p x a e - totalIncome p x a e) 0

/-- Safety protects the common reserve, every member's long position, and the aggregate fund's
executable liquidity after spread, depth, impact, and margin. -/
def safe (reserveFloor liquidityFloor : ℝ) (x : State Member Belief) : Prop :=
  wellFormedMarket x.market ∧ reserveFloor ≤ x.treasury ∧
    0 ≤ x.collateral ∧ 0 ≤ x.fundingRoom ∧
    (∀ i, 0 ≤ x.positions i) ∧
    liquidityFloor ≤ executableNetLiquidity x.market (aggregateFund x)

/-- A plan needs quorum approval and an up-front budget above the protected reserve. In each
forecasted event, the modeled cost must fit that budget; any net loss is then constrained by the
viability kernel and the reserve available in successor states.
-/
def planFeasible (p : Protocol Member Belief Plan) (x : State Member Belief) (a : Plan) : Prop :=
  p.quorum ≤ yesWeight p.votingWeight (p.voteYes a) ∧
    0 ≤ p.plannedOutlay x a ∧
    p.plannedOutlay x a ≤ x.treasury - p.reserveFloor ∧
    ∀ e ∈ p.forecastSupport x,
      totalCosts p x a e ≤ p.plannedOutlay x a

/-- A stricter operating condition for plans that break even in every forecasted event. -/
def breakEvenOnForecast (p : Protocol Member Belief Plan) (x : State Member Belief)
    (a : Plan) : Prop :=
  ∀ e ∈ p.forecastSupport x, totalCosts p x a e ≤ totalIncome p x a e

/-- The common-treasury transition credits income and charges every modeled cost. No external
deposit or token issuance appears in this equation. -/
def nextState (p : Protocol Member Belief Plan) (x : State Member Belief)
    (a : Plan) (e : Event) : State Member Belief :=
  { treasury := x.treasury + totalIncome p x a e - totalCosts p x a e
    collateral := x.collateral
    fundingRoom := x.fundingRoom
    positions := fun i => x.positions i + p.orderQuantity a i
    market := marketAfterOrder e.market (totalOrder p a)
    belief := p.reviseBelief x a e }

/-- The shared fund as a robust viability model. The forecast support is the modeled disturbance
set; quorum and upfront affordability are part of action feasibility. -/
def dynamicModel (p : Protocol Member Belief Plan) :
    RDS.DynamicAllocation.Model (State Member Belief) Plan Event where
  safe := safe p.reserveFloor p.liquidityFloor
  admissible := fun x e => e ∈ p.forecastSupport x
  feasible := planFeasible p
  next := nextState p
  value := p.actionValue

theorem funded_plan_costs_fit_reserve
    (p : Protocol Member Belief Plan) (x : State Member Belief) (a : Plan)
    (hplan : planFeasible p x a) (e : Event) (he : e ∈ p.forecastSupport x) :
    totalCosts p x a e ≤ x.treasury - p.reserveFloor := by
  rcases hplan with ⟨_, _, hbudget, hrobust⟩
  exact (hrobust e he).trans hbudget

/-- A break-even plan increases or preserves treasury in every covered event. -/
theorem breakEven_plan_treasury_nondecreasing
    (p : Protocol Member Belief Plan) (x : State Member Belief) (a : Plan)
    (hbreakEven : breakEvenOnForecast p x a) (e : Event)
    (he : e ∈ p.forecastSupport x) :
    x.treasury ≤ (nextState p x a e).treasury := by
  have hnet := hbreakEven e he
  simp only [nextState]
  linarith

/-- Forecast coverage transfers a break-even guarantee to actual events. -/
theorem actual_event_treasury_nondecreasing
    (p : Protocol Member Belief Plan) (x : State Member Belief) (a : Plan)
    (hbreakEven : breakEvenOnForecast p x a) (e : Event)
    (he : p.actualAdmissible x e) :
    x.treasury ≤ (nextState p x a e).treasury :=
  breakEven_plan_treasury_nondecreasing p x a hbreakEven e
    (p.forecastCoversActual x e he)

/-- Raising treasury while keeping the reserve floor fixed increases risk headroom one-for-one. -/
theorem reserveHeadroom_mono {floor lowerTreasury higherTreasury : ℝ}
    (h : lowerTreasury ≤ higherTreasury) :
    reserveHeadroom floor lowerTreasury ≤ reserveHeadroom floor higherTreasury := by
  unfold reserveHeadroom
  linarith

/-- A quorum gate admits unanimous ballots whenever the threshold does not exceed total voting
weight. -/
theorem unanimous_plan_has_quorum
    (p : Protocol Member Belief Plan)
    (hquorum : p.quorum ≤ Finset.univ.sum p.votingWeight) :
    p.quorum ≤ yesWeight p.votingWeight (fun _ => true) := by
  rw [yesWeight_unanimous]
  exact hquorum

/-- From a viable state, the highest-valued quorum-approved feasible plan preserves viability
through every forecasted event. -/
theorem feedbackPolicy_preserves_forecasted_viability
    [Fintype Plan] [Nonempty Plan]
    (p : Protocol Member Belief Plan) {x : State Member Belief}
    (hx : x ∈ RDS.DynamicAllocation.viabilityKernel (dynamicModel p)) :
    ∀ e, e ∈ p.forecastSupport x →
      nextState p x (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p) x) e ∈
        RDS.DynamicAllocation.viabilityKernel (dynamicModel p) := by
  intro e he
  have hpres := RDS.DynamicAllocation.feedbackPolicy_preserves (dynamicModel p) hx
  exact hpres.2 e he

/-- The feedback policy maximizes the supplied value among quorum-approved, budgeted plans that
preserve the viability kernel. -/
theorem feedbackPolicy_best_value
    [Fintype Plan] [Nonempty Plan]
    (p : Protocol Member Belief Plan) {x : State Member Belief}
    (hx : x ∈ RDS.DynamicAllocation.viabilityKernel (dynamicModel p))
    {a : Plan}
    (ha : RDS.DynamicAllocation.kernelAction (dynamicModel p) x a) :
      p.actionValue x a ≤
        p.actionValue x (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p) x) := by
  exact RDS.DynamicAllocation.feedbackPolicy_best (dynamicModel p) hx ha

/-- The viability filter bounds each selected plan's treasury drawdown by current reserve headroom.
-/
theorem feedbackPolicy_drawdown_within_headroom
    [Fintype Plan] [Nonempty Plan]
    (p : Protocol Member Belief Plan) {x : State Member Belief}
    (hx : x ∈ RDS.DynamicAllocation.viabilityKernel (dynamicModel p)) :
      ∀ e, e ∈ p.forecastSupport x →
        eventDrawdown p x (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p) x) e ≤
          reserveHeadroom p.reserveFloor x.treasury := by
  intro e he
  have hnext := feedbackPolicy_preserves_forecasted_viability p hx e he
  have hsafeNow := (RDS.DynamicAllocation.kernel_action_exists (dynamicModel p) hx).1
  have hsafeNext := (RDS.DynamicAllocation.kernel_action_exists (dynamicModel p) hnext).1
  have hfloorNow : p.reserveFloor ≤ x.treasury := hsafeNow.2.1
  have hfloorNext : p.reserveFloor ≤
      (nextState p x (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p) x) e).treasury :=
    hsafeNext.2.1
  unfold eventDrawdown reserveHeadroom
  apply max_le
  · have hnextTreasury : p.reserveFloor ≤
        x.treasury + totalIncome p x
          (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p) x) e -
          totalCosts p x (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p) x) e := by
      simpa only [nextState] using hfloorNext
    linarith
  · linarith

/-- Forecast coverage extends the reserve-risk limit to every admissible realized event. -/
theorem feedbackPolicy_actual_drawdown_within_headroom
    [Fintype Plan] [Nonempty Plan]
    (p : Protocol Member Belief Plan) {x : State Member Belief}
    (hx : x ∈ RDS.DynamicAllocation.viabilityKernel (dynamicModel p))
    (e : Event) (he : p.actualAdmissible x e) :
      eventDrawdown p x (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p) x) e ≤
        reserveHeadroom p.reserveFloor x.treasury := by
  apply feedbackPolicy_drawdown_within_headroom p hx e
  exact p.forecastCoversActual x e he

/-- Forecast coverage gives one-step viability for every actual market event. -/
theorem feedbackPolicy_preserves_actual_viability
    [Fintype Plan] [Nonempty Plan]
    (p : Protocol Member Belief Plan) {x : State Member Belief}
    (hx : x ∈ RDS.DynamicAllocation.viabilityKernel (dynamicModel p))
    (e : Event) (he : p.actualAdmissible x e) :
      nextState p x (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p) x) e ∈
        RDS.DynamicAllocation.viabilityKernel (dynamicModel p) := by
  apply feedbackPolicy_preserves_forecasted_viability p hx e
  exact p.forecastCoversActual x e he

/-- Starting in the kernel, the quorum-gated feedback policy stays liquid and above its reserve
floor through every sequence of actual events covered by the current forecasts. -/
theorem feedback_trajectory_stays_safe
    [Fintype Plan] [Nonempty Plan]
    (p : Protocol Member Belief Plan) (x₀ : State Member Belief)
    (h₀ : x₀ ∈ RDS.DynamicAllocation.viabilityKernel (dynamicModel p))
    (events : ℕ → Event)
    (hactual : ∀ n,
      p.actualAdmissible
        (RDS.DynamicAllocation.trajectory (dynamicModel p)
          (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p)) x₀ events n)
        (events n)) :
      ∀ n, safe p.reserveFloor p.liquidityFloor
        (RDS.DynamicAllocation.trajectory (dynamicModel p)
          (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p)) x₀ events n) := by
  have hmodelEvents : ∀ n,
      (dynamicModel p).admissible
        (RDS.DynamicAllocation.trajectory (dynamicModel p)
          (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p)) x₀ events n)
        (events n) := by
    intro n
    exact p.forecastCoversActual _ _ (hactual n)
  intro n
  have hviable := RDS.DynamicAllocation.trajectory_stays_viable
    (dynamicModel p) x₀ h₀ events hmodelEvents n
  exact (RDS.DynamicAllocation.kernel_action_exists (dynamicModel p) hviable).1

/-- The treasury never drops below its protected floor along the same reserve-preserving viable
policy. -/
theorem feedback_trajectory_reserve_above_floor
    [Fintype Plan] [Nonempty Plan]
    (p : Protocol Member Belief Plan) (x₀ : State Member Belief)
    (h₀ : x₀ ∈ RDS.DynamicAllocation.viabilityKernel (dynamicModel p))
    (events : ℕ → Event)
    (hactual : ∀ n,
      p.actualAdmissible
        (RDS.DynamicAllocation.trajectory (dynamicModel p)
          (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p)) x₀ events n)
        (events n)) :
      ∀ n, p.reserveFloor ≤
        (RDS.DynamicAllocation.trajectory (dynamicModel p)
          (RDS.DynamicAllocation.feedbackPolicy (dynamicModel p)) x₀ events n).treasury := by
  intro n
  have hsafe := feedback_trajectory_stays_safe p x₀ h₀ events hactual n
  exact hsafe.2.1

end

end OWRV.DecentralizedFund
