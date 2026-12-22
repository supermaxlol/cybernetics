/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib.Analysis.MeanInequalities

/-!
# Murray's law with a general exponent

`MurrayLaw` treats laminar flow: transport cost `∝ Q²/r⁴`, upkeep `∝ r²`, giving `r³ ∝ Q`.
Here the transport cost of a segment is `W · r^(-m)` with `W = A Qᵖ` (flow `Q`, flow
exponent `p`, radius exponent `m`), and upkeep is `B r²`.

* `cost_min`: a radius satisfying the stationarity condition `m W = 2 B r^(m+2)` minimises
  the total cost over **all** radii `r > 0`. The proof is weighted AM–GM with weights
  `2/(m+2)` and `m/(m+2)`; no calculus is needed.
* `rStar_stationary`: the stationary radius exists, `r* = (m W / (2B))^(1/(m+2))`.
* `stationary_flow_iff`: with `W = A Qᵖ` the optimum is `r^(m+2) = (m A /(2B)) Qᵖ`.
* `branch_law`: if every segment is optimal and flow is conserved at a junction
  (`Q₀ = Σ Qᵢ`) then `r₀^α = Σ rᵢ^α` with `α = (m+2)/p`. The law depends only on the two
  exponents, not on `A` or `B`.
* `alpha_laminar = 3` (`p = 2`, `m = 4`), `alpha_rough = 7/3` (`p = 3`, `m = 5`),
  `alpha_blasius = 27/11` (`p = 11/4`, `m = 19/4`).

The exponents `(p, m)` for each flow regime are inputs from fluid mechanics. They are not
derived here. Statements are about the cost model only.
-/

namespace OWRV.MurrayGeneral
open Real

/-- Total cost of a segment: transport `W r^(-m)` plus upkeep `B r²`. -/
noncomputable def cost (W B m r : ℝ) : ℝ := W * r ^ (-m) + B * r ^ (2 : ℝ)

/-- First-order condition: marginal transport saving equals marginal upkeep. -/
def Stationary (W B m r : ℝ) : Prop := m * W = 2 * B * r ^ (m + 2)

/-- AM–GM weights. -/
noncomputable def w₁ (m : ℝ) : ℝ := 2 / (m + 2)
noncomputable def w₂ (m : ℝ) : ℝ := m / (m + 2)

/-- The AM–GM lower bound at radius `r`. -/
noncomputable def G (W B m r : ℝ) : ℝ :=
  (W * r ^ (-m) / w₁ m) ^ w₁ m * (B * r ^ (2 : ℝ) / w₂ m) ^ w₂ m

theorem w_sum {m : ℝ} (hm : 0 < m) : w₁ m + w₂ m = 1 := by
  unfold w₁ w₂; field_simp; ring

theorem w₁_pos {m : ℝ} (hm : 0 < m) : 0 < w₁ m := by unfold w₁; positivity
theorem w₂_pos {m : ℝ} (hm : 0 < m) : 0 < w₂ m := by unfold w₂; positivity

/-- The bound does not depend on the radius. -/
theorem G_const {W B m r : ℝ} (hW : 0 ≤ W) (hB : 0 ≤ B) (hm : 0 < m) (hr : 0 < r) :
    G W B m r = (W / w₁ m) ^ w₁ m * (B / w₂ m) ^ w₂ m := by
  have h1 := w₁_pos hm
  have h2 := w₂_pos hm
  unfold G
  rw [show W * r ^ (-m) / w₁ m = W / w₁ m * r ^ (-m) by ring,
    show B * r ^ (2 : ℝ) / w₂ m = B / w₂ m * r ^ (2 : ℝ) by ring,
    mul_rpow (by positivity) (rpow_nonneg hr.le _), mul_rpow (by positivity) (rpow_nonneg hr.le _),
    ← rpow_mul hr.le, ← rpow_mul hr.le]
  have hexp : -m * w₁ m + 2 * w₂ m = 0 := by unfold w₁ w₂; field_simp; ring
  have hone : r ^ (-m * w₁ m) * r ^ ((2 : ℝ) * w₂ m) = 1 := by
    rw [← rpow_add hr, hexp, rpow_zero]
  calc (W / w₁ m) ^ w₁ m * r ^ (-m * w₁ m) * ((B / w₂ m) ^ w₂ m * r ^ ((2 : ℝ) * w₂ m))
      = (W / w₁ m) ^ w₁ m * (B / w₂ m) ^ w₂ m * (r ^ (-m * w₁ m) * r ^ ((2 : ℝ) * w₂ m)) := by
        ring
    _ = _ := by rw [hone, mul_one]

theorem G_le_cost {W B m r : ℝ} (hW : 0 ≤ W) (hB : 0 ≤ B) (hm : 0 < m) (hr : 0 < r) :
    G W B m r ≤ cost W B m r := by
  have h1 := w₁_pos hm
  have h2 := w₂_pos hm
  have key := geom_mean_le_arith_mean2_weighted h1.le h2.le
    (div_nonneg (mul_nonneg hW (rpow_nonneg hr.le (-m))) h1.le)
    (div_nonneg (mul_nonneg hB (rpow_nonneg hr.le (2 : ℝ))) h2.le) (w_sum hm)
  unfold G cost
  calc _ ≤ _ := key
    _ = _ := by field_simp

theorem cost_eq_G_of_stationary {W B m s : ℝ} (hm : 0 < m) (hs : 0 < s)
    (hst : Stationary W B m s) (hW : 0 ≤ W) : cost W B m s = G W B m s := by
  have h1 := w₁_pos hm
  have h2 := w₂_pos hm
  have hsplit : s ^ (m + 2) = s ^ m * s ^ (2 : ℝ) := rpow_add hs m 2
  have hneg : s ^ (-m) = (s ^ m)⁻¹ := rpow_neg hs.le m
  have hsm : 0 < s ^ m := rpow_pos_of_pos hs m
  -- `m X = 2 Y` for `X = W s^(-m)`, `Y = B s²`
  have hbal : m * (W * s ^ (-m)) = 2 * (B * s ^ (2 : ℝ)) := by
    unfold Stationary at hst
    rw [hsplit] at hst
    rw [hneg]; field_simp; linarith
  set t := W * s ^ (-m) / w₁ m with ht
  have hY : B * s ^ (2 : ℝ) / w₂ m = t := by
    rw [ht]; unfold w₁ w₂; field_simp; linarith
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hW (rpow_nonneg hs.le _)) h1.le
  unfold G
  rw [hY, ← ht]
  have hX : W * s ^ (-m) = w₁ m * t := by rw [ht]; field_simp
  have hY' : B * s ^ (2 : ℝ) = w₂ m * t := by rw [← hY]; field_simp
  unfold cost
  rw [hX, hY']
  rcases ht0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp [zero_rpow h1.ne', zero_rpow h2.ne']
  · rw [← rpow_add hpos, w_sum hm, rpow_one, ← add_mul, w_sum hm, one_mul]

/-- **Global optimality.** A stationary radius minimises the cost over all radii. -/
theorem cost_min {W B m s : ℝ} (hW : 0 ≤ W) (hB : 0 ≤ B) (hm : 0 < m) (hs : 0 < s)
    (hst : Stationary W B m s) (r : ℝ) (hr : 0 < r) : cost W B m s ≤ cost W B m r := by
  rw [cost_eq_G_of_stationary hm hs hst hW, G_const hW hB hm hs, ← G_const hW hB hm hr]
  exact G_le_cost hW hB hm hr

/-- The stationary radius. -/
noncomputable def rStar (W B m : ℝ) : ℝ := (m * W / (2 * B)) ^ (1 / (m + 2))

theorem rStar_pos {W B m : ℝ} (hW : 0 < W) (hB : 0 < B) (hm : 0 < m) : 0 < rStar W B m := by
  unfold rStar; positivity

theorem rStar_stationary {W B m : ℝ} (hW : 0 < W) (hB : 0 < B) (hm : 0 < m) :
    Stationary W B m (rStar W B m) := by
  unfold Stationary rStar
  rw [← rpow_mul (by positivity), show 1 / (m + 2) * (m + 2) = 1 by field_simp, rpow_one]
  field_simp

/-- With `W = A Qᵖ`: the optimum is `r^(m+2) = (m A / (2B)) Qᵖ`. -/
theorem stationary_flow_iff {A B m p Q r : ℝ} (hB : 0 < B) :
    Stationary (A * Q ^ p) B m r ↔ r ^ (m + 2) = m * A / (2 * B) * Q ^ p := by
  unfold Stationary
  constructor <;> intro h
  · field_simp; linarith
  · field_simp at h; linarith

/-- Each optimal segment carries `r^α = c^(1/p) Q` with `α = (m+2)/p`. -/
theorem optimal_power {c m p Q r : ℝ} (hc : 0 ≤ c) (hp : 0 < p) (hQ : 0 ≤ Q) (hr : 0 < r)
    (h : r ^ (m + 2) = c * Q ^ p) : r ^ ((m + 2) / p) = c ^ (1 / p) * Q := by
  rw [show (m + 2) / p = (m + 2) * (1 / p) by ring, rpow_mul hr.le, h,
    mul_rpow hc (rpow_nonneg hQ p), ← rpow_mul hQ, show p * (1 / p) = 1 by field_simp, rpow_one]

/-- **Generalised Murray branching law.** -/
theorem branch_law {ι : Type*} (s : Finset ι) {A B m p : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hm : 0 ≤ m) (hp : 0 < p) (Q r : ι → ℝ) (Q₀ r₀ : ℝ)
    (hQ : ∀ i ∈ s, 0 ≤ Q i) (hr : ∀ i ∈ s, 0 < r i) (hQ₀ : 0 ≤ Q₀) (hr₀ : 0 < r₀)
    (hopt : ∀ i ∈ s, Stationary (A * Q i ^ p) B m (r i))
    (hopt₀ : Stationary (A * Q₀ ^ p) B m r₀) (hcons : Q₀ = ∑ i ∈ s, Q i) :
    r₀ ^ ((m + 2) / p) = ∑ i ∈ s, r i ^ ((m + 2) / p) := by
  have hc : 0 ≤ m * A / (2 * B) := by positivity
  rw [optimal_power hc hp hQ₀ hr₀ ((stationary_flow_iff hB).mp hopt₀), hcons, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [optimal_power hc hp (hQ i hi) (hr i hi) ((stationary_flow_iff hB).mp (hopt i hi))]

theorem alpha_laminar : ((4 : ℝ) + 2) / 2 = 3 := by norm_num
theorem alpha_rough : ((5 : ℝ) + 2) / 3 = 7 / 3 := by norm_num
theorem alpha_blasius : ((19 / 4 : ℝ) + 2) / (11 / 4) = 27 / 11 := by norm_num

end OWRV.MurrayGeneral
