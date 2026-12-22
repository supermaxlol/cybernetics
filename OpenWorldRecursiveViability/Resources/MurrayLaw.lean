/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Murray's law: a locally sensed signal is enough for the global optimum

A vessel segment of length `L` carries a given flow `Q` at radius `r`. Running it costs viscous
dissipation plus upkeep of its volume:

  cost(r) = c₁ L Q² / r⁴ + c₂ L r²       (Poiseuille: `c₁ = 8μ/π`; upkeep `c₂ = α π`).

* `cost_sub`, `cost_min`, `cost_eq_imp`: if `2 c₁ Q² = c₂ s⁶` then `s` is the unique minimiser
  over `r > 0`.
* `opt_iff`: `r` is optimal **iff** `2 c₁ Q² = c₂ r⁶`. The segment length `L` cancels.
* `opt_iff_cube`: equivalently `r³ = K Q` with `K = √(2 c₁ / c₂)`. Optimal flow ∝ radius cubed.
* `murray`: if the parent and every child at a junction are optimal and flow is conserved
  (`Q₀ = Σ Qᵢ`), then `r₀³ = Σ rᵢ³` (Murray 1926).
* `opt_iff_shear`: with wall shear `τ = c₃ Q / r³` (`c₃ = 4μ/π`), a segment is optimal **iff** it
  senses the fixed value `τ* = c₃ / K`. `τ*` does not depend on `Q` or `L`.
* `network_opt_iff`: a network of segments with given flows has least total cost **iff** every
  segment senses `τ*`. A purely local rule ("remodel until the shear you feel is `τ*`") is
  exactly the global optimum, and the one local scalar is all a segment needs to sense.

Statements about the model. Flows are taken as given (Murray's setting). In a pressure-driven
network the flows change with the radii; that case is not covered here.
-/

namespace OWRV.MurrayLaw

/-- Cost per unit time of a segment: dissipation plus upkeep. -/
noncomputable def cost (c₁ c₂ L Q r : ℝ) : ℝ := c₁ * L * Q ^ 2 / r ^ 4 + c₂ * L * r ^ 2

/-- `r` is an optimal radius for flow `Q` on a segment of length `L`. -/
def IsOpt (c₁ c₂ L Q r : ℝ) : Prop :=
  0 < r ∧ ∀ r', 0 < r' → cost c₁ c₂ L Q r ≤ cost c₁ c₂ L Q r'

/-- Wall shear stress sensed by the segment. -/
noncomputable def shear (c₃ Q r : ℝ) : ℝ := c₃ * Q / r ^ 3

/-- The scaling constant `K` with optimal `r³ = K Q`. -/
noncomputable def K (c₁ c₂ : ℝ) : ℝ := Real.sqrt (2 * c₁ / c₂)

/-- The target shear. -/
noncomputable def tauStar (c₁ c₂ c₃ : ℝ) : ℝ := c₃ / K c₁ c₂

theorem cost_sub {c₁ c₂ L Q r s : ℝ} (hr : r ≠ 0) (hs0 : s ≠ 0)
    (hs : 2 * c₁ * Q ^ 2 = c₂ * s ^ 6) :
    cost c₁ c₂ L Q r - cost c₁ c₂ L Q s =
      c₂ * L * (r ^ 2 - s ^ 2) ^ 2 * (2 * r ^ 2 + s ^ 2) / (2 * r ^ 4) := by
  have hA : c₁ * L * Q ^ 2 = c₂ * L * s ^ 6 / 2 := by linear_combination (L / 2) * hs
  unfold cost
  have hs4 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs0
  rw [hA]
  field_simp [hr, hs4]
  ring

theorem cost_min {c₁ c₂ L Q r s : ℝ} (hc₂ : 0 < c₂) (hL : 0 < L) (hr : 0 < r) (hs0 : 0 < s)
    (hs : 2 * c₁ * Q ^ 2 = c₂ * s ^ 6) : cost c₁ c₂ L Q s ≤ cost c₁ c₂ L Q r := by
  have h := cost_sub (L := L) hr.ne' hs0.ne' hs
  have : 0 ≤ c₂ * L * (r ^ 2 - s ^ 2) ^ 2 * (2 * r ^ 2 + s ^ 2) / (2 * r ^ 4) := by positivity
  linarith

theorem cost_eq_imp {c₁ c₂ L Q r s : ℝ} (hc₂ : 0 < c₂) (hL : 0 < L) (hr : 0 < r) (hs0 : 0 < s)
    (hs : 2 * c₁ * Q ^ 2 = c₂ * s ^ 6) (heq : cost c₁ c₂ L Q r ≤ cost c₁ c₂ L Q s) : r = s := by
  have h := cost_sub (L := L) hr.ne' hs0.ne' hs
  have hnum : c₂ * L * (r ^ 2 - s ^ 2) ^ 2 * (2 * r ^ 2 + s ^ 2) / (2 * r ^ 4) = 0 := by
    have : 0 ≤ c₂ * L * (r ^ 2 - s ^ 2) ^ 2 * (2 * r ^ 2 + s ^ 2) / (2 * r ^ 4) := by positivity
    linarith
  have h2 : (r ^ 2 - s ^ 2) ^ 2 = 0 := by
    rcases div_eq_zero_iff.mp hnum with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h (by positivity)
        · exact h
      · exact absurd h (by positivity)
    · exact absurd h (by positivity)
  have h3 : (r - s) * (r + s) = 0 := by nlinarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.mp h2]
  rcases mul_eq_zero.mp h3 with h | h
  · linarith
  · linarith

/-- For `Q ≠ 0` an optimal radius exists. -/
theorem exists_root {c₁ c₂ Q : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hQ : Q ≠ 0) :
    ∃ s, 0 < s ∧ 2 * c₁ * Q ^ 2 = c₂ * s ^ 6 := by
  have hx : 0 < 2 * c₁ * Q ^ 2 / c₂ := by positivity
  refine ⟨(2 * c₁ * Q ^ 2 / c₂) ^ (((6 : ℕ) : ℝ)⁻¹), Real.rpow_pos_of_pos hx _, ?_⟩
  rw [Real.rpow_inv_natCast_pow hx.le (by norm_num)]
  field_simp

theorem opt_iff {c₁ c₂ L Q r : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hL : 0 < L) (hQ : Q ≠ 0)
    (hr : 0 < r) : IsOpt c₁ c₂ L Q r ↔ 2 * c₁ * Q ^ 2 = c₂ * r ^ 6 := by
  constructor
  · rintro ⟨-, hopt⟩
    obtain ⟨s, hs0, hs⟩ := exists_root hc₁ hc₂ hQ
    have := cost_eq_imp hc₂ hL hr hs0 hs (hopt s hs0)
    rw [this]; exact hs
  · intro h
    exact ⟨hr, fun r' hr' => cost_min hc₂ hL hr' hr h⟩

theorem K_pos {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) : 0 < K c₁ c₂ :=
  Real.sqrt_pos.mpr (by positivity)

theorem K_sq {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) : K c₁ c₂ ^ 2 = 2 * c₁ / c₂ :=
  Real.sq_sqrt (by positivity)

theorem opt_iff_cube {c₁ c₂ L Q r : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hL : 0 < L) (hQ : 0 < Q)
    (hr : 0 < r) : IsOpt c₁ c₂ L Q r ↔ r ^ 3 = K c₁ c₂ * Q := by
  rw [opt_iff hc₁ hc₂ hL hQ.ne' hr]
  have hK := K_sq hc₁ hc₂
  have hK0 := K_pos hc₁ hc₂
  constructor
  · intro h
    have hsq : (r ^ 3) ^ 2 = (K c₁ c₂ * Q) ^ 2 := by
      rw [mul_pow, hK]; field_simp; linear_combination -h
    have h1 : 0 ≤ r ^ 3 := by positivity
    have h2 : 0 ≤ K c₁ c₂ * Q := by positivity
    nlinarith [sq_nonneg (r ^ 3 - K c₁ c₂ * Q), sq_nonneg (r ^ 3 + K c₁ c₂ * Q)]
  · intro h
    have : r ^ 6 = (r ^ 3) ^ 2 := by ring
    rw [this, h, mul_pow, hK]
    field_simp

theorem murray {ι : Type*} (S : Finset ι) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {L₀ Q₀ r₀ : ℝ} {L Q r : ι → ℝ} (hL₀ : 0 < L₀) (hQ₀ : 0 < Q₀) (hr₀ : 0 < r₀)
    (hL : ∀ i ∈ S, 0 < L i) (hQ : ∀ i ∈ S, 0 < Q i) (hr : ∀ i ∈ S, 0 < r i)
    (hopt₀ : IsOpt c₁ c₂ L₀ Q₀ r₀) (hopt : ∀ i ∈ S, IsOpt c₁ c₂ (L i) (Q i) (r i))
    (hcons : Q₀ = ∑ i ∈ S, Q i) : r₀ ^ 3 = ∑ i ∈ S, r i ^ 3 := by
  rw [(opt_iff_cube hc₁ hc₂ hL₀ hQ₀ hr₀).mp hopt₀, hcons, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact ((opt_iff_cube hc₁ hc₂ (hL i hi) (hQ i hi) (hr i hi)).mp (hopt i hi)).symm

theorem opt_iff_shear {c₁ c₂ c₃ L Q r : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : c₃ ≠ 0)
    (hL : 0 < L) (hQ : 0 < Q) (hr : 0 < r) :
    IsOpt c₁ c₂ L Q r ↔ shear c₃ Q r = tauStar c₁ c₂ c₃ := by
  rw [opt_iff_cube hc₁ hc₂ hL hQ hr]
  have hK0 := (K_pos hc₁ hc₂).ne'
  have hr3 : r ^ 3 ≠ 0 := by positivity
  unfold shear tauStar
  constructor
  · intro h; rw [h]; field_simp
  · intro h
    rw [div_eq_div_iff hr3 hK0] at h
    have : c₃ * (Q * K c₁ c₂ - r ^ 3) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hc₃
    · linarith

/-- Total cost of a network of segments with given lengths and flows. -/
noncomputable def total {ι : Type*} [Fintype ι] (c₁ c₂ : ℝ) (L Q r : ι → ℝ) : ℝ :=
  ∑ i, cost c₁ c₂ (L i) (Q i) (r i)

theorem network_opt_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : c₃ ≠ 0) {L Q r : ι → ℝ}
    (hL : ∀ i, 0 < L i) (hQ : ∀ i, 0 < Q i) (hr : ∀ i, 0 < r i) :
    (∀ r' : ι → ℝ, (∀ i, 0 < r' i) → total c₁ c₂ L Q r ≤ total c₁ c₂ L Q r') ↔
      ∀ i, shear c₃ (Q i) (r i) = tauStar c₁ c₂ c₃ := by
  constructor
  · intro hopt i
    rw [← opt_iff_shear hc₁ hc₂ hc₃ (hL i) (hQ i) (hr i)]
    refine ⟨hr i, fun ρ hρ => ?_⟩
    have hpos : ∀ j, 0 < Function.update r i ρ j := by
      intro j
      by_cases hj : j = i
      · subst hj; simpa using hρ
      · simpa [Function.update_of_ne hj] using hr j
    have h := hopt _ hpos
    unfold total at h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
    have hrest : ∑ j ∈ Finset.univ.erase i, cost c₁ c₂ (L j) (Q j) (Function.update r i ρ j) =
        ∑ j ∈ Finset.univ.erase i, cost c₁ c₂ (L j) (Q j) (r j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, Function.update_self] at h
    linarith
  · intro hsh r' hr'
    unfold total
    refine Finset.sum_le_sum fun i _ => ?_
    exact ((opt_iff_shear hc₁ hc₂ hc₃ (hL i) (hQ i) (hr i)).mpr (hsh i)).2 _ (hr' i)

end OWRV.MurrayLaw
