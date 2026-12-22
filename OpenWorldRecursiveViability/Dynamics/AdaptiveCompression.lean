/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Adaptive compression: what a kept feature is worth, and when reorganising beats keeping everything

Elementary accounting about an abstract agent. Nothing here is about a real animal or model.
`G` gain, `I` income per step when competent, `m` metabolism, `c` upkeep per tracked feature,
`k` further features beyond the kept one, `d` fraction of time spent reorganising (or wrong). -/

namespace OWRV.AdaptiveCompression

/-- A code independent of the value of approaching (both uniform) is worth nothing under any policy `a`,
however predictable the coded feature is. -/
theorem irrelevant_code {α : Type*} [Fintype α] (a : α → ℝ) (G : ℝ) :
    ∑ x : α, ∑ v : Bool, a x * (if v then G else -G) = 0 := by
  simp

/-- A code that equals the value is worth `G` per pair of values, for the policy that follows it. -/
theorem relevant_code (G : ℝ) :
    ∑ v : Bool, (if v then (1 : ℝ) else 0) * (if v then G else -G) = G := by
  simp

/-- The two facts together: with a relevant and an irrelevant feature, keeping the irrelevant one earns strictly
less than keeping the relevant one, for every policy on it. -/
theorem predictable_not_valuable (a : Bool → ℝ) {G : ℝ} (hG : 0 < G) :
    ∑ x : Bool, ∑ v : Bool, a x * (if v then G else -G) <
      ∑ v : Bool, (if v then (1 : ℝ) else 0) * (if v then G else -G) := by
  rw [irrelevant_code, relevant_code]; exact hG

/-- Net gain of keeping one feature, reorganising a fraction `d` of the time (no income, all features tracked). -/
def revNet (I m c k d : ℝ) : ℝ := (1 - d) * I - m - c * (1 + k * d)

/-- Net gain of tracking every feature all the time and never reorganising. -/
def fullNet (I m c k : ℝ) : ℝ := I - m - c * (1 + k)

/-- Full tracking has positive surplus iff upkeep is below its break-even. -/
theorem full_breakeven {I m c k : ℝ} (hk : 0 < 1 + k) :
    0 < fullNet I m c k ↔ c < (I - m) / (1 + k) := by
  unfold fullNet; rw [lt_div_iff₀ hk]; constructor <;> intro h <;> linarith

/-- Reorganising beats tracking everything iff the time it costs is below `k c / (I + k c)`. -/
theorem revise_beats_full {I m c k d : ℝ} (hI : 0 < I) (hk : 0 ≤ k) (hc : 0 ≤ c) :
    fullNet I m c k < revNet I m c k d ↔ d < k * c / (I + k * c) := by
  have hp : 0 < I + k * c := by positivity
  unfold fullNet revNet; rw [lt_div_iff₀ hp]; constructor <;> intro h <;> nlinarith

/-- With free tracking, reorganising never strictly beats tracking everything. -/
theorem free_tracking_wins {I m k d : ℝ} (hI : 0 < I) (hd : 0 ≤ d) : revNet I m 0 k d ≤ fullNet I m 0 k := by
  unfold fullNet revNet; nlinarith [mul_nonneg hd hI.le]

/-- If each change costs `S` steps and changes come at rate `lam`, reorganising wins iff `lam` is below a threshold. -/
theorem rate_threshold {I m c k S lam : ℝ} (hI : 0 < I) (hk : 0 ≤ k) (hc : 0 ≤ c) (hS : 0 < S) :
    fullNet I m c k < revNet I m c k (lam * S) ↔ lam < k * c / (I + k * c) / S := by
  rw [revise_beats_full hI hk hc, lt_div_iff₀ hS]

/-- The threshold increases with upkeep: dearer tracking favours reorganising. -/
theorem threshold_mono {I k c c' : ℝ} (hI : 0 < I) (hk : 0 ≤ k) (hc : 0 ≤ c) (h : c ≤ c') :
    k * c / (I + k * c) ≤ k * c' / (I + k * c') := by
  have h1 : 0 < I + k * c := by positivity
  have h2 : 0 < I + k * c' := by have := hc.trans h; positivity
  rw [div_le_div_iff₀ h1 h2]; nlinarith [mul_le_mul_of_nonneg_left h hk, mul_nonneg hk (sub_nonneg.2 h)]

/-- A regime where full tracking is not viable and reorganising is. -/
theorem revise_only_viable : fullNet (1 / 10) (1 / 25) (1 / 125) 8 < 0 ∧
    0 < revNet (1 / 10) (1 / 25) (1 / 125) 8 (1 / 10) := by
  unfold fullNet revNet; constructor <;> norm_num

end OWRV.AdaptiveCompression
