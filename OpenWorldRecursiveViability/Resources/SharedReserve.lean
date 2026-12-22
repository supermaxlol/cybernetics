/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Core.KernelBridges

/-!
# Two agents, one reserve (OWRV-3e)

Two agents each hold an error against its own drift and pay for their responses out of one shared
reserve:

  e₁' = e₁ + d₁ − u₁,   e₂' = e₂ + d₂ − u₂,   R' = R + g − κ (|u₁| + |u₂|),

viable while `|e₁| ≤ X`, `|e₂| ≤ X` and `R ≥ 0`.

* `shared_necessary`: a non-empty kernel needs `κ (d₁ + d₂) ≤ g`.
* `shared_sufficient`: with `d₁, d₂ ≥ 0` that is also enough (both agents cancel their drift).
* `each_not_enough`: the agents' separate conditions `κ dᵢ ≤ g` do not give a viable system
  (`d₁ = d₂ = κ = 1`, `g = 3/2`).

A commons version of the upkeep bound: what matters is the sum of the demands on the reserve.
This is about the model only.
-/

namespace OWRV.SharedReserve

open OWRV.RecursiveViability OWRV.KernelBridges

/-- State `(e₁, e₂, R)`, action `(u₁, u₂)`. -/
def sharedSys (d₁ d₂ X κ g : ℝ) : Sys (ℝ × ℝ × ℝ) (ℝ × ℝ) Unit where
  F s a _ := (s.1 + d₁ - a.1, s.2.1 + d₂ - a.2, s.2.2 + g - κ * (|a.1| + |a.2|))
  adm _ := Set.univ
  K := {s | |s.1| ≤ X ∧ |s.2.1| ≤ X ∧ 0 ≤ s.2.2}

/-- **The reserve must cover the sum of the drifts.** -/
theorem shared_necessary {d₁ d₂ X κ g : ℝ} (hκ : 0 ≤ κ)
    (hne : (Kern (sharedSys d₁ d₂ X κ g)).Nonempty) : κ * (d₁ + d₂) ≤ g := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨z, a, -, hz, hK⟩ := (kern_iff_run _ (fun _ => Set.mem_univ _) x).mp hx
  have h1 : ∀ n : ℕ, (z n).1 = (z 0).1 + n * d₁ - ∑ k ∈ Finset.range n, (a k).1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [hz n, Finset.sum_range_succ]; simp only [sharedSys]; push_cast; linarith
  have h2 : ∀ n : ℕ, (z n).2.1 = (z 0).2.1 + n * d₂ - ∑ k ∈ Finset.range n, (a k).2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [hz n, Finset.sum_range_succ]; simp only [sharedSys]; push_cast; linarith
  have h3 : ∀ n : ℕ, (z n).2.2 = (z 0).2.2 + n * g
      - κ * ∑ k ∈ Finset.range n, (|(a k).1| + |(a k).2|) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hz n, Finset.sum_range_succ]; simp only [sharedSys]; push_cast; rw [ih]; ring
  by_contra hc
  push_neg at hc
  have hgap : 0 < κ * (d₁ + d₂) - g := by linarith
  set B := (z 0).2.2 + 4 * κ * X
  obtain ⟨n, hn⟩ := exists_nat_gt (B / (κ * (d₁ + d₂) - g))
  have hn' : B < n * (κ * (d₁ + d₂) - g) := by have := (div_lt_iff₀ hgap).mp hn; linarith
  have s1 : ∑ k ∈ Finset.range n, (a k).1 ≤ ∑ k ∈ Finset.range n, |(a k).1| :=
    Finset.sum_le_sum fun k _ => le_abs_self _
  have s2 : ∑ k ∈ Finset.range n, (a k).2 ≤ ∑ k ∈ Finset.range n, |(a k).2| :=
    Finset.sum_le_sum fun k _ => le_abs_self _
  have hsplit : ∑ k ∈ Finset.range n, (|(a k).1| + |(a k).2|)
      = ∑ k ∈ Finset.range n, |(a k).1| + ∑ k ∈ Finset.range n, |(a k).2| :=
    Finset.sum_add_distrib
  have e1n := abs_le.mp (hK n).1
  have e10 := abs_le.mp (hK 0).1
  have e2n := abs_le.mp (hK n).2.1
  have e20 := abs_le.mp (hK 0).2.1
  have hlo : n * (d₁ + d₂) - 4 * X
      ≤ ∑ k ∈ Finset.range n, (|(a k).1| + |(a k).2|) := by
    rw [hsplit]; have := h1 n; have := h2 n; linarith
  have hk := mul_le_mul_of_nonneg_left hlo hκ
  have hR := (hK n).2.2
  rw [h3 n] at hR
  nlinarith

/-- **Enough when the drifts are nonnegative**: each agent cancels its drift. -/
theorem shared_sufficient {d₁ d₂ X κ g R : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hX : 0 ≤ X)
    (hR : 0 ≤ R) (hg : κ * (d₁ + d₂) ≤ g) : (0, 0, R) ∈ Kern (sharedSys d₁ d₂ X κ g) := by
  refine (kern_iff_run _ (fun _ => Set.mem_univ _) _).mpr
    ⟨fun n => (0, 0, R + n * (g - κ * (d₁ + d₂))), fun _ => (d₁, d₂), by simp, ?_, ?_⟩
  · intro n
    simp only [sharedSys, abs_of_nonneg hd₁, abs_of_nonneg hd₂]
    ext <;> simp <;> push_cast <;> ring
  · intro n
    simp only [sharedSys, Set.mem_setOf_eq, abs_zero]
    exact ⟨hX, hX, by nlinarith [show (0 : ℝ) ≤ n from n.cast_nonneg]⟩

/-- **Each agent's own condition is not enough.** -/
theorem each_not_enough :
    1 * 1 ≤ (3 / 2 : ℝ) ∧ (Kern (sharedSys 1 1 1 1 (3 / 2))) = ∅ := by
  refine ⟨by norm_num, Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_⟩
  have := shared_necessary (d₁ := 1) (d₂ := 1) (X := 1) (κ := 1) (g := 3 / 2) zero_le_one ⟨x, hx⟩
  norm_num at this

end OWRV.SharedReserve
