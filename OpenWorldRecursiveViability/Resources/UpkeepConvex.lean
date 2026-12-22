/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.CapacityCost

/-!
# Capacity that costs upkeep (OWRV-3c)

In `CapacityCost.reconfSys` capacity is bought once at price `p` and then kept for free. Here
keeping capacity `ρ` also costs `c(ρ)` per step, and the agent may resize capacity at every step:

  e' = (1 − η)·e + v − u,   R' = R + g − κ·|u| − c(ρ) − p·max(ρ' − ρ, 0),   u = clip ρ a,

viable while `|e| ≤ X`, `R ≥ 0` and `ρ ≥ 0`. As before `d = v − η·X`.

* `upkeep_convex_necessary`: if `c` has a supporting line of nonnegative slope at `d`
  (`c y ≥ c d + s·(y − d)` for all `y ≥ 0`, `s ≥ 0`; for a convex, nondecreasing, differentiable `c`
  take `s = c'(d)`), a non-empty kernel needs

    `κ·d + c(d) ≤ g`.

  Income must pay for the response the drift demands and also for keeping the capacity that
  response needs. Resizing capacity over time does not help: on average capacity must cover the
  average response, and the supporting line turns that into an average upkeep of at least `c(d)`.
* `upkeep_convex_recovers`: with `c = 0` this is `reconf_upkeep_necessary`'s bound `κ·d ≤ g`.

This is a statement about the model only.
-/

namespace OWRV.UpkeepConvex

open OWRV.RecursiveViability OWRV.KernelBridges

/-- State `(e, R, ρ)`; action `(a, ρ')`: requested response and next capacity. -/
noncomputable def upkeepSys (η v X κ g p : ℝ) (c : ℝ → ℝ) :
    Sys (ℝ × ℝ × ℝ) (ℝ × {j : ℝ // 0 ≤ j}) Unit where
  F s a _ :=
    let u := CoupledEndogenous.clip s.2.2 a.1
    ((1 - η) * s.1 + v - u,
      s.2.1 + g - κ * |u| - c s.2.2 - p * max (a.2.1 - s.2.2) 0, a.2.1)
  adm _ := Set.univ
  K := {s | |s.1| ≤ X ∧ 0 ≤ s.2.1 ∧ 0 ≤ s.2.2}

/-- **Upkeep of the needed capacity must be paid from income.** -/
theorem upkeep_convex_necessary {η v X κ g p s : ℝ} {c : ℝ → ℝ} (hη0 : 0 ≤ η) (hκ : 0 < κ)
    (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hsupp : ∀ y, 0 ≤ y → c (v - η * X) + s * (y - (v - η * X)) ≤ c y)
    (hne : (Kern (upkeepSys η v X κ g p c)).Nonempty) :
    κ * (v - η * X) + c (v - η * X) ≤ g := by
  have : Nonempty (ℝ × {j : ℝ // 0 ≤ j}) := ⟨(0, ⟨0, le_rfl⟩)⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨z, a, -, hz, hK⟩ := (kern_iff_run _ (fun _ => Set.mem_univ _) x).mp hx
  set d := v - η * X with hd
  set u : ℕ → ℝ := fun k => CoupledEndogenous.clip (z k).2.2 (a k).1 with hu
  have h1 : ∀ k, (z (k + 1)).1 = (1 - η) * (z k).1 + v - u k := fun k => by rw [hz k]; rfl
  have h2 : ∀ k, (z (k + 1)).2.1 ≤ (z k).2.1 + g - κ * |u k| - c (z k).2.2 := fun k => by
    rw [hz k]
    have : 0 ≤ p * max ((a k).2.1 - (z k).2.2) 0 := mul_nonneg hp (le_max_right _ _)
    show (z k).2.1 + g - κ * |u k| - c (z k).2.2 - p * max ((a k).2.1 - (z k).2.2) 0 ≤ _
    linarith
  have hX : ∀ k, |(z k).1| ≤ X := fun k => (hK k).1
  have hR : ∀ k, 0 ≤ (z k).2.1 := fun k => (hK k).2.1
  have hρ : ∀ k, 0 ≤ (z k).2.2 := fun k => (hK k).2.2
  have hcap : ∀ k, |u k| ≤ (z k).2.2 := fun k => CoupledEndogenous.clip_abs (hρ k)
  have he : ∀ n : ℕ, (z 0).1 + n * d - ∑ k ∈ Finset.range n, u k ≤ (z n).1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, h1 k]
      have hle : η * (z k).1 ≤ η * X := mul_le_mul_of_nonneg_left (abs_le.mp (hX k)).2 hη0
      push_cast; nlinarith
  have hres : ∀ n : ℕ, (z n).2.1 ≤ (z 0).2.1 + n * g - κ * ∑ k ∈ Finset.range n, |u k|
      - ∑ k ∈ Finset.range n, c (z k).2.2 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; push_cast; linarith [h2 k]
  -- upkeep along the run is at least `n·c(d) + s·(∑ |u| − n·d)`
  have hup : ∀ n : ℕ, n * c d + s * (∑ k ∈ Finset.range n, |u k| - n * d)
      ≤ ∑ k ∈ Finset.range n, c (z k).2.2 := by
    intro n
    have hlin : ∑ k ∈ Finset.range n, (c d + s * ((z k).2.2 - d))
        ≤ ∑ k ∈ Finset.range n, c (z k).2.2 :=
      Finset.sum_le_sum fun k _ => hsupp _ (hρ k)
    have hcov : ∑ k ∈ Finset.range n, |u k| ≤ ∑ k ∈ Finset.range n, (z k).2.2 :=
      Finset.sum_le_sum fun k _ => hcap k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hlin
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlin
    nlinarith [mul_le_mul_of_nonneg_left hcov hs]
  by_contra hc
  push_neg at hc
  have hgap : 0 < κ * d + c d - g := by linarith
  set B := (z 0).2.1 + 2 * (κ + s) * X
  obtain ⟨n, hn⟩ := exists_nat_gt (B / (κ * d + c d - g))
  have hn' : B < n * (κ * d + c d - g) := by
    have := (div_lt_iff₀ hgap).mp hn; linarith
  have hsum : ∑ k ∈ Finset.range n, u k ≤ ∑ k ∈ Finset.range n, |u k| :=
    Finset.sum_le_sum fun k _ => le_abs_self _
  have hlo : n * d - 2 * X ≤ ∑ k ∈ Finset.range n, |u k| := by
    have := he n
    linarith [(abs_le.mp (hX n)).2, (abs_le.mp (hX 0)).1]
  have hk : (κ + s) * (n * d - 2 * X) ≤ (κ + s) * ∑ k ∈ Finset.range n, |u k| :=
    mul_le_mul_of_nonneg_left hlo (by linarith)
  have := hres n
  have := hR n
  have := hup n
  nlinarith

/-- With no upkeep this is the earlier bound `κ·d ≤ g`. -/
theorem upkeep_convex_recovers {η v X κ g p : ℝ} (hη0 : 0 ≤ η) (hκ : 0 < κ) (hp : 0 ≤ p)
    (hne : (Kern (upkeepSys η v X κ g p (fun _ => 0))).Nonempty) : κ * (v - η * X) ≤ g := by
  have := upkeep_convex_necessary (s := 0) hη0 hκ hp le_rfl (fun _ _ => by simp) hne
  simpa using this

end OWRV.UpkeepConvex
