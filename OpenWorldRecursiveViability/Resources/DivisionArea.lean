/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Dividing needs extra membrane: the sphere arithmetic of division (N13)

Spheres only. A sphere of radius `R` has volume `4/3 π R³` and area `4 π R²`.

* `halves_area_cube`: if a sphere splits into two spheres of half its volume (`ρ³ = R³/2`),
  then (total daughter area)³ = 2 · (mother area)³. So the daughters have `2^{1/3}` times the
  mother's area (`halves_area_gt`): division needs membrane that the mother did not have.
* `cycle_area`: over one cycle a cell of radius `R` grows to double volume (`R'³ = 2R³`) and
  then splits into two cells of radius `R`. A sphere of the doubled volume has area `4^{1/3}`
  times the start (`(A')³ = 4 A³`), but the two daughters need exactly `2` times the start.
  So `2A > A'`: membrane must grow faster than the surface of the growing volume
  (`membrane_outpaces`).

This replaces a line in the source chat ("the Helfrich energy is stationary ⟹ division"), which is
not correct: a stationary bending energy gives an equilibrium shape, not a split. What holds is
this necessary geometric condition. Statements about spheres; no claim about real cells.
-/

namespace OWRV.DivisionArea

open Real

noncomputable def area (R : ℝ) : ℝ := 4 * π * R ^ 2

/-- **Two half-volume spheres: area cubed doubles.** -/
theorem halves_area_cube {R ρ : ℝ} (h : ρ ^ 3 = R ^ 3 / 2) :
    (2 * area ρ) ^ 3 = 2 * area R ^ 3 := by
  unfold area
  have : ρ ^ 6 = (ρ ^ 3) ^ 2 := by ring
  have h6 : (2 * (4 * π * ρ ^ 2)) ^ 3 = 512 * π ^ 3 * (ρ ^ 3) ^ 2 := by ring
  rw [h6, h]; ring

theorem cube_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 3 < b ^ 3) : a < b := by
  by_contra hc
  push_neg at hc
  have := pow_le_pow_left₀ hb hc 3
  linarith

theorem area_pos {R : ℝ} (hR : 0 < R) : 0 < area R := by unfold area; positivity

/-- **Daughters need more membrane than the mother has.** -/
theorem halves_area_gt {R ρ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ) (h : ρ ^ 3 = R ^ 3 / 2) :
    area R < 2 * area ρ := by
  apply cube_lt (area_pos hR).le (by unfold area; positivity)
  rw [halves_area_cube h]
  have := pow_pos (area_pos hR) 3
  linarith

/-- **Growing the volume alone gives area ×4^{1/3}.** -/
theorem grown_area_cube {R R' : ℝ} (h : R' ^ 3 = 2 * R ^ 3) : area R' ^ 3 = 4 * area R ^ 3 := by
  unfold area
  have e : (4 * π * R' ^ 2) ^ 3 = 64 * π ^ 3 * (R' ^ 3) ^ 2 := by ring
  rw [e, h]; ring

/-- **Membrane must outpace the surface of the growing volume.** -/
theorem membrane_outpaces {R R' : ℝ} (hR : 0 < R) (hR' : 0 ≤ R') (h : R' ^ 3 = 2 * R ^ 3) :
    area R' < 2 * area R := by
  apply cube_lt (by unfold area; positivity) (by have := area_pos hR; linarith)
  rw [grown_area_cube h]
  have := pow_pos (area_pos hR) 3
  nlinarith

end OWRV.DivisionArea
