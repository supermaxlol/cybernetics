/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Market liquidity, execution, and forecast support

This module formalizes a one-period market-risk layer for the fund-as-boat model. It distinguishes
marked value from executable liquidation value, includes finite bid depth, spread, linear price
impact, venue outages, and a collateral requirement, and makes robust safety conditional on the
forecast support containing the realized admissible market state.

The impact and margin equations here are deliberately simple abstractions. This file does not
calibrate them to market data or prove that a forecast support covers real markets.
-/

namespace OWRV.MarketMicrostructure

noncomputable section

/-- One market snapshot. Stress variables can distinguish forecast scenarios even when they do not
enter the immediate liquidation calculation directly. -/
structure MarketState where
  markPrice : ℝ
  spread : ℝ
  bidDepth : ℝ
  impactPerDepth : ℝ
  volatility : ℝ
  correlationStress : ℝ
  marginRate : ℝ
  fundingRate : ℝ
  venueOnline : Bool

/-- The fund's immediately available resources and long inventory. -/
structure FundState where
  cash : ℝ
  collateral : ℝ
  fundingRoom : ℝ
  longPosition : ℝ

/-- Units that can be sold immediately, limited by both inventory and displayed bid depth. -/
def executableQuantity (m : MarketState) (f : FundState) : ℝ :=
  if m.venueOnline then min (max f.longPosition 0) (max m.bidDepth 0) else 0

/-- Fraction of modeled bid depth used by the immediate liquidation, clipped at one. -/
def depthUtilization (m : MarketState) (f : FundState) : ℝ :=
  executableQuantity m f / max m.bidDepth 1

/-- Conservative executable bid after half the spread and linear own-order impact. -/
def executableBid (m : MarketState) (f : FundState) : ℝ :=
  if m.venueOnline then
    max 0 (m.markPrice - m.spread / 2 - m.impactPerDepth * depthUtilization m f)
  else 0

/-- Position value at the displayed mark. -/
def markedPositionValue (m : MarketState) (f : FundState) : ℝ :=
  f.longPosition * m.markPrice

/-- Proceeds from immediately selling what the modeled book can absorb. -/
def executableLiquidationValue (m : MarketState) (f : FundState) : ℝ :=
  executableQuantity m f * executableBid m f

/-- Collateral required against the marked long exposure. -/
def marginRequirement (m : MarketState) (f : FundState) : ℝ :=
  f.longPosition * m.markPrice * m.marginRate

/-- Resources after liquidation proceeds and the modeled collateral requirement. -/
def executableNetLiquidity (m : MarketState) (f : FundState) : ℝ :=
  f.cash + f.collateral + f.fundingRoom + executableLiquidationValue m f - marginRequirement m f

/-- The same calculation if the entire position could be realized at its displayed mark. -/
def markedNetLiquidity (m : MarketState) (f : FundState) : ℝ :=
  f.cash + f.collateral + f.fundingRoom + markedPositionValue m f - marginRequirement m f

/-- A forecast is a set of market snapshots considered plausible given current evidence. -/
structure Forecast where
  support : Set MarketState

/-- Robust one-period reserve condition over every state admitted by the forecast. -/
def robustlyLiquidSafe (forecast : Forecast) (f : FundState) (reserve : ℝ) : Prop :=
  ∀ m ∈ forecast.support, reserve ≤ executableNetLiquidity m f

theorem executableQuantity_nonneg (m : MarketState) (f : FundState) :
    0 ≤ executableQuantity m f := by
  by_cases hOnline : m.venueOnline = true
  · simp only [executableQuantity, hOnline, ↓reduceIte]
    exact le_min (le_max_right _ _) (le_max_right _ _)
  · simp [executableQuantity, hOnline]

theorem executableQuantity_le_position (m : MarketState) (f : FundState)
    (hf : 0 ≤ f.longPosition) : executableQuantity m f ≤ f.longPosition := by
  by_cases hOnline : m.venueOnline = true
  · simp only [executableQuantity, hOnline, ↓reduceIte, max_eq_left hf]
    exact (min_le_left _ _)
  · simpa [executableQuantity, hOnline] using hf

theorem executableQuantity_le_depth (m : MarketState) (f : FundState)
    (hm : 0 ≤ m.bidDepth) : executableQuantity m f ≤ m.bidDepth := by
  by_cases hOnline : m.venueOnline = true
  · simp only [executableQuantity, hOnline, ↓reduceIte, max_eq_left hm]
    exact (min_le_right _ _)
  · simpa [executableQuantity, hOnline] using hm

theorem executableBid_le_mark (m : MarketState) (f : FundState)
    (hmark : 0 ≤ m.markPrice) (hspread : 0 ≤ m.spread)
    (himpact : 0 ≤ m.impactPerDepth) : executableBid m f ≤ m.markPrice := by
  by_cases hOnline : m.venueOnline
  · simp only [executableBid, hOnline, ↓reduceIte]
    apply max_le
    · exact hmark
    · have hu : 0 ≤ depthUtilization m f := by
        unfold depthUtilization
        exact div_nonneg (executableQuantity_nonneg m f) (le_of_lt (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
      nlinarith [mul_nonneg himpact hu]
  · simp [executableBid, hOnline]
    exact hmark

theorem executableLiquidationValue_le_marked (m : MarketState) (f : FundState)
    (hf : 0 ≤ f.longPosition) (hmark : 0 ≤ m.markPrice) (hspread : 0 ≤ m.spread)
    (himpact : 0 ≤ m.impactPerDepth) :
    executableLiquidationValue m f ≤ markedPositionValue m f := by
  have hq0 : 0 ≤ executableQuantity m f := executableQuantity_nonneg m f
  have hq : executableQuantity m f ≤ f.longPosition := executableQuantity_le_position m f hf
  have hb0 : 0 ≤ executableBid m f := by
    unfold executableBid
    split_ifs <;> simp
  have hb : executableBid m f ≤ m.markPrice := executableBid_le_mark m f hmark hspread himpact
  unfold executableLiquidationValue markedPositionValue
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) hmark,
    mul_nonneg hq0 (sub_nonneg.mpr hb)]

theorem offline_has_no_immediate_liquidation (m : MarketState) (f : FundState)
    (hoffline : m.venueOnline = false) : executableLiquidationValue m f = 0 := by
  simp [executableLiquidationValue, executableQuantity, executableBid, hoffline]

/-- A signed market order moves the mark by linear impact per unit of normalized depth. -/
def markAfterOwnOrder (m : MarketState) (signedQuantity : ℝ) : ℝ :=
  m.markPrice + m.impactPerDepth * signedQuantity / max m.bidDepth 1

theorem buy_order_moves_mark_up (m : MarketState) (q : ℝ)
    (himpact : 0 < m.impactPerDepth) (hq : 0 < q) :
    m.markPrice < markAfterOwnOrder m q := by
  unfold markAfterOwnOrder
  have hden : 0 < max m.bidDepth 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hmove : 0 < m.impactPerDepth * q / max m.bidDepth 1 := by
    exact div_pos (mul_pos himpact hq) hden
  linarith

theorem sell_order_moves_mark_down (m : MarketState) (q : ℝ)
    (himpact : 0 < m.impactPerDepth) (hq : q < 0) :
    markAfterOwnOrder m q < m.markPrice := by
  unfold markAfterOwnOrder
  have hden : 0 < max m.bidDepth 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hmove : m.impactPerDepth * q / max m.bidDepth 1 < 0 := by
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg himpact hq) hden
  linarith

/-- Forecast coverage: every market state called admissible is inside the forecast support. -/
def coversAdmissible (forecast : Forecast) (admissible : Set MarketState) : Prop :=
  admissible ⊆ forecast.support

theorem robust_safety_covers_admissible
    (forecast : Forecast) (admissible : Set MarketState) (f : FundState) (reserve : ℝ)
    (hsafe : robustlyLiquidSafe forecast f reserve)
    (hcoverage : coversAdmissible forecast admissible) :
    ∀ m ∈ admissible, reserve ≤ executableNetLiquidity m f := by
  intro m hm
  exact hsafe m (hcoverage hm)

/-- Example market: the displayed mark values two units at 200, while depth permits selling only
one unit at 99. The 100-unit reserve passes on marks and fails on executable liquidation. -/
def exampleMarket : MarketState :=
  { markPrice := 100
    spread := 2
    bidDepth := 1
    impactPerDepth := 0
    volatility := 0.2
    correlationStress := 0.1
    marginRate := 0.4
    fundingRate := 0
    venueOnline := true }

def exampleFund : FundState :=
  { cash := 0
    collateral := 0
    fundingRoom := 0
    longPosition := 2 }

theorem example_marked_value : markedPositionValue exampleMarket exampleFund = 200 := by
  norm_num [markedPositionValue, exampleMarket, exampleFund]

theorem example_executable_value :
    executableLiquidationValue exampleMarket exampleFund = 99 := by
  norm_num [executableLiquidationValue, executableQuantity, executableBid, depthUtilization,
    exampleMarket, exampleFund]

theorem example_marked_reserve_passes : 100 ≤ markedNetLiquidity exampleMarket exampleFund := by
  norm_num [markedNetLiquidity, markedPositionValue, marginRequirement, exampleMarket, exampleFund]

theorem example_executable_reserve_fails :
    executableNetLiquidity exampleMarket exampleFund < 100 := by
  norm_num [executableNetLiquidity, executableLiquidationValue, executableQuantity,
    executableBid, depthUtilization, marginRequirement, exampleMarket, exampleFund]

end

end OWRV.MarketMicrostructure
