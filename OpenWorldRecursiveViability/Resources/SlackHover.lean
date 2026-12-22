/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.EdgeCapacity

/-!
# Buyable capacity with positive slack: what extra income buys (C1, partial)

`EdgeCapacity.edge_kern_iff` and `ClimbKernel` give exact kernels at zero slack (`g = κ·d`). Here
income may exceed upkeep (`g > κ·d`). The exact kernel at positive slack is not derived; these are
the pieces that are proved.

* `mem_of_step` — a state in `K` with one action leading into the kernel is in the kernel.
* `kern_mono_income` — more income never shrinks the kernel.
* `hover_mem` — the agent can hold the error at any level `e` it can afford to hold: if
  `0 ≤ v − η e ≤ ρ` and `κ (v − η e) ≤ g`, then `(e, R, ρ)` is viable for every `R ≥ 0`. Unlike
  the zero-slack case, holding need not happen at the edge.
* `full_capacity_all` — with no decay, capacity at least the drift and income covering full
  correction, every state of `K` is viable.
* `slack_strict` — positive slack strictly enlarges the kernel: `(0, 0, 0)` is not viable at
  zero slack (`g = 1`) but is viable at `g = 2` (buy one unit of capacity with the first step's
  surplus, then hold the edge).

The exact kernel as a finite-horizon kernel is in `SlackKernel` (no decay) and `SlackDecay` (decay).
Statements about the model.
-/

namespace OWRV.SlackHover

open OWRV.RecursiveViability OWRV.KernelBridges OWRV.CapacityCost

/-- **One step into the kernel suffices.** -/
theorem mem_of_step {α A W : Type*} {S : Sys α A W} {x : α} (hx : x ∈ S.K)
    (h : ∃ a, ∀ w ∈ S.adm x, S.F x a w ∈ Kern S) : x ∈ Kern S := by
  refine ⟨insert x (Kern S), ⟨?_, ?_⟩, Set.mem_insert _ _⟩
  · rintro y (rfl | hy)
    exacts [hx, (kern_inv S).1 hy]
  · rintro y (rfl | hy)
    · obtain ⟨a, ha⟩ := h
      exact ⟨a, fun w hw => Or.inr (ha w hw)⟩
    · obtain ⟨a, ha⟩ := (kern_inv S).2 y hy
      exact ⟨a, fun w hw => Or.inr (ha w hw)⟩

/-- **More income never shrinks the kernel.** -/
theorem kern_mono_income {η v X κ g g' p : ℝ} (hg : g ≤ g') :
    Kern (reconfSys η v X κ g p) ⊆ Kern (reconfSys η v X κ g' p) := by
  intro s hs
  refine ⟨{t | ∃ R, R ≤ t.2.1 ∧ (t.1, R, t.2.2) ∈ Kern (reconfSys η v X κ g p)}, ⟨?_, ?_⟩,
    s.2.1, le_rfl, hs⟩
  · rintro t ⟨R, hR, ht⟩
    have h := (kern_inv _).1 ht
    exact ⟨h.1, le_trans h.2 hR⟩
  · rintro t ⟨R, hR, ht⟩
    obtain ⟨a, ha⟩ := (kern_inv _).2 _ ht
    refine ⟨a, fun w _ => ⟨R + g - κ * |CoupledEndogenous.clip t.2.2 a.1| - p * a.2.1, ?_,
      ha () (Set.mem_univ _)⟩⟩
    simp only [reconfSys]
    linarith

/-- **Holding the error where it is.** -/
theorem hover_mem {η v X κ g p e R ρ : ℝ} (he : |e| ≤ X) (hR : 0 ≤ R) (hu0 : 0 ≤ v - η * e)
    (hu : v - η * e ≤ ρ) (hg : κ * (v - η * e) ≤ g) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ g p) := by
  refine ⟨{s | s.1 = e ∧ 0 ≤ s.2.1 ∧ s.2.2 = ρ}, ⟨?_, ?_⟩, rfl, hR, rfl⟩
  · rintro s ⟨h1, h2, -⟩
    exact ⟨h1 ▸ he, h2⟩
  · rintro s ⟨h1, h2, h3⟩
    refine ⟨(v - η * e, ⟨0, le_rfl⟩), fun _ _ => ?_⟩
    have hc : CoupledEndogenous.clip s.2.2 (v - η * e) = v - η * e := by
      rw [h3]; exact clip_of_mem hu0 hu
    refine ⟨?_, ?_, ?_⟩
    · show (1 - η) * s.1 + v - CoupledEndogenous.clip s.2.2 (v - η * e) = e
      rw [hc, h1]; ring
    · show 0 ≤ s.2.1 + g - κ * |CoupledEndogenous.clip s.2.2 (v - η * e)| - p * 0
      rw [hc, abs_of_nonneg hu0]; linarith
    · show s.2.2 + 0 = ρ
      rw [h3, add_zero]

/-- **Enough capacity and income: all of `K` is viable** (no decay). -/
theorem full_capacity_all {v X κ g p e R ρ : ℝ} (hv : 0 ≤ v) (hρ : v ≤ ρ) (hg : κ * v ≤ g) :
    (e, R, ρ) ∈ Kern (reconfSys 0 v X κ g p) ↔ |e| ≤ X ∧ 0 ≤ R := by
  constructor
  · intro h; exact (kern_inv _).1 h
  · rintro ⟨he, hR⟩
    exact hover_mem he hR (by simpa using hv) (by simpa using hρ) (by simpa using hg)

/-- **Positive slack strictly enlarges the kernel.** -/
theorem slack_strict :
    ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ Kern (reconfSys 0 1 1 1 1 2) ∧
      ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ Kern (reconfSys 0 1 1 1 2 2) := by
  constructor
  · intro h
    have key := (EdgeCapacity.edge_kern_iff (v := 1) (X := 1) (κ := 1) (p := 2) (e := 0) (R := 0)
      (ρ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)).1
    rw [mul_one] at key
    have := (key h).2.2.2
    norm_num at this
  · refine mem_of_step (by simp [reconfSys]) ⟨(0, ⟨1, zero_le_one⟩), fun _ _ => ?_⟩
    have hc : CoupledEndogenous.clip 0 0 = 0 := by simp [CoupledEndogenous.clip]
    have hF : (reconfSys 0 1 1 1 2 2).F ((0 : ℝ), (0 : ℝ), (0 : ℝ)) (0, ⟨1, zero_le_one⟩) ()
        = (1, 0, 1) := by
      simp only [reconfSys, hc]; norm_num
    rw [hF]
    exact hover_mem (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)

end OWRV.SlackHover
