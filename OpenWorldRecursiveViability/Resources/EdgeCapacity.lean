/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.CapacityCost

/-!
# Exact viability kernel with buyable capacity at the zero-slack edge

`CapacityCost.reconf_viable` gave only a sufficient condition for the reconfigurable system
`reconfSys η v X κ g p` (error `e`, reserve `R`, capacity `ρ`; correction `u = clip ρ a`, capacity
bought at price `p`). Here we take the case with no decay (`η = 0`) and income exactly equal to the
upkeep of full correction (`g = κ v`), where every unit of reserve matters.

* `potential_le` — `Φ = R − κ e + p ρ` never increases along any run.
* `capacity_necessary` — from `Φ` alone: a viable state with `ρ ≥ 0` satisfies
  `p (v − ρ) ≤ R + κ (X − e)`. Missing capacity must be paid for out of the reserve plus the
  headroom `X − e`, valued at the upkeep price `κ`.
* `edge_kern_iff` — on the region `X − v ≤ e` (the error will reach the edge within one step) this
  is exact: `(e, R, ρ)` is viable iff `|e| ≤ X`, `R ≥ 0`, `e + v − X ≤ ρ` (the first step can be
  held) and `p · max 0 (v − ρ) ≤ R + κ (X − e)`.
* `reserve_decides'` — `CapacityCost.reserve_decides` recovered as a special case.

Not covered: states with `e < X − v` (whole-step timing then matters), `g > κ v`, `η > 0`.
-/

namespace OWRV.EdgeCapacity

open OWRV.RecursiveViability OWRV.KernelBridges OWRV.CapacityCost

/-- The potential `R − κ e + p ρ`. -/
def Φ (κ p : ℝ) (s : ℝ × ℝ × ℝ) : ℝ := s.2.1 - κ * s.1 + p * s.2.2

/-- **The potential never increases** (`η = 0`, `g = κ v`). -/
theorem potential_le {v X κ p : ℝ} (hκ : 0 ≤ κ) (s : ℝ × ℝ × ℝ) (a : ℝ × {j : ℝ // 0 ≤ j}) :
    Φ κ p ((reconfSys 0 v X κ (κ * v) p).F s a ()) ≤ Φ κ p s := by
  simp only [Φ, reconfSys]
  have := le_abs_self (CoupledEndogenous.clip s.2.2 a.1)
  nlinarith

/-- **Capacity–reserve necessary condition.** -/
theorem capacity_necessary {v X κ p e R ρ : ℝ} (hp : 0 < p) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (h : (e, R, ρ) ∈ Kern (reconfSys 0 v X κ (κ * v) p)) : p * (v - ρ) ≤ R + κ * (X - e) := by
  have : Nonempty (ℝ × {j : ℝ // 0 ≤ j}) := ⟨(0, ⟨0, le_rfl⟩)⟩
  obtain ⟨z, a, h0, hz, hK⟩ := (kern_iff_run _ (fun _ => Set.mem_univ _) _).mp h
  have hΦ : ∀ n, Φ κ p (z n) ≤ Φ κ p (e, R, ρ) := by
    intro n; induction n with
    | zero => rw [h0]
    | succ n ih => rw [hz n]; exact (potential_le hκ _ _).trans ih
  have hρn : ∀ n, 0 ≤ (z n).2.2 := by
    intro n; induction n with
    | zero => rw [h0]; exact hρ
    | succ n ih => rw [hz n]; simp only [reconfSys]; linarith [(a n).2.2]
  -- `p ρ_n ≤ Φ₀ + κ X`
  have hcap : ∀ n, p * (z n).2.2 ≤ Φ κ p (e, R, ρ) + κ * X := by
    intro n
    have k := hK n
    simp only [reconfSys, Set.mem_ofPred_eq] at k
    have := hΦ n
    simp only [Φ] at this ⊢
    nlinarith [(abs_le.mp k.1).2]
  by_contra hcon
  push_neg at hcon
  set D := p * v - (Φ κ p (e, R, ρ) + κ * X) with hD
  have hDpos : 0 < D := by simp only [hD, Φ]; linarith
  -- `p e_{n+1} ≥ p e_n + D`
  have hstep : ∀ n, p * (z n).1 + D ≤ p * (z (n + 1)).1 := by
    intro n
    rw [hz n]; simp only [reconfSys]
    have hu := clip_le (y := (a n).1) (hρn n)
    nlinarith [hcap n]
  have hgrow : ∀ n : ℕ, p * e + n * D ≤ p * (z n).1 := by
    intro n; induction n with
    | zero => rw [h0]; simp
    | succ n ih => push_cast; linarith [hstep n]
  obtain ⟨n, hn⟩ := exists_nat_gt ((p * X - p * e) / D)
  have h1 := (div_lt_iff₀ hDpos).mp hn
  have k := hK n
  simp only [reconfSys, Set.mem_ofPred_eq] at k
  nlinarith [(abs_le.mp k.1).2, hgrow n]

/-- **Exact kernel near the edge.** -/
theorem edge_kern_iff {v X κ p e R ρ : ℝ} (hp : 0 < p) (hκ : 0 ≤ κ) (hv : 0 ≤ v) (hX : 0 ≤ X)
    (hρ : 0 ≤ ρ) (hreg : X - v ≤ e) :
    (e, R, ρ) ∈ Kern (reconfSys 0 v X κ (κ * v) p) ↔
      |e| ≤ X ∧ 0 ≤ R ∧ e + v - X ≤ ρ ∧ p * max 0 (v - ρ) ≤ R + κ * (X - e) := by
  have : Nonempty (ℝ × {j : ℝ // 0 ≤ j}) := ⟨(0, ⟨0, le_rfl⟩)⟩
  constructor
  · intro h
    have hnec := capacity_necessary hp hκ hρ h
    obtain ⟨z, a, h0, hz, hK⟩ := (kern_iff_run _ (fun _ => Set.mem_univ _) _).mp h
    have k0 := hK 0
    have k1 := hK 1
    rw [h0] at k0
    rw [hz 0, h0] at k1
    simp only [reconfSys, Set.mem_ofPred_eq] at k0 k1
    have hu := clip_le (y := (a 0).1) hρ
    have he := (abs_le.mp k1.1).2
    refine ⟨k0.1, k0.2, by linarith, ?_⟩
    rw [mul_max_of_nonneg _ _ hp.le, mul_zero]
    refine max_le ?_ hnec
    nlinarith [(abs_le.mp k0.1).2]
  · rintro ⟨he, hR, hfirst, hbuy⟩
    set u0 := e + v - X with hu0
    set j := max 0 (v - ρ) with hj
    have hj0 : 0 ≤ j := le_max_left _ _
    have hvj : v ≤ ρ + j := by linarith [le_max_right 0 (v - ρ)]
    have hc0 : CoupledEndogenous.clip ρ u0 = u0 := clip_of_mem (by linarith) hfirst
    have hcv : CoupledEndogenous.clip (ρ + j) v = v := clip_of_mem hv hvj
    set c : ℝ × ℝ × ℝ := (X, R + κ * v - κ * u0 - p * j, ρ + j) with hc
    refine (kern_iff_run _ (fun _ => Set.mem_univ _) _).mpr ⟨fun n => if n = 0 then (e, R, ρ) else c,
      fun n => if n = 0 then (u0, ⟨j, hj0⟩) else (v, ⟨0, le_rfl⟩), by simp, ?_, ?_⟩
    · intro n
      rcases n with _ | n
      · simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, reconfSys, hc]
        rw [hc0, abs_of_nonneg (by linarith : (0:ℝ) ≤ u0)]
        ext <;> simp only [hu0] <;> ring
      · simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, reconfSys, hc]
        rw [hcv, abs_of_nonneg hv]
        ext <;> simp
    · intro n
      rcases n with _ | n
      · simpa [reconfSys] using ⟨he, hR⟩
      · simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, reconfSys, hc,
          Set.mem_ofPred_eq, abs_of_nonneg hX, le_refl, true_and]
        simp only [hu0]
        linarith

/-- `CapacityCost.reserve_decides` as a special case of `edge_kern_iff`. -/
theorem reserve_decides' (R : ℝ) :
    ((0 : ℝ), R, (0 : ℝ)) ∈ Kern (reconfSys 0 1 1 1 (1 * 1) 4) ↔ 3 ≤ R := by
  rw [edge_kern_iff (by norm_num) zero_le_one zero_le_one zero_le_one le_rfl (by norm_num)]
  constructor
  · rintro ⟨-, -, -, h⟩; norm_num at h; linarith
  · intro h; refine ⟨by norm_num, by linarith, by norm_num, ?_⟩; norm_num; linarith

end OWRV.EdgeCapacity
