/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.EdgeSlack

/-!
# The buyable-capacity kernel with decay, away from the edge (OWRV-3e)

`EdgeSlack.edge_kern_iff_eta` is exact only where the error can reach the edge `X` in one step
(`X − v ≤ (1 − η) e`). Here: what holds everywhere, in particular for `e < X − v`. Same system,
`g = κ d` with `d = v − η X`.

* `hold_sufficient`: in every region, `(e, R, ρ)` is viable if `|e| ≤ X`, `0 ≤ ρ`,
  `(1 − η) e + v − X ≤ ρ` and `p · max 0 (d − ρ) ≤ R`. Strategy: buy the missing capacity at once,
  let the error drift up, and cancel only the part that would cross `X`. This differs from the
  one-step exact kernel only by the bonus `κ (1 − η)(X − e)`.
* `necessary_everywhere`: the necessary side `p (d − ρ) ≤ R + κ (1 − η)(X − e)` from
  `capacity_necessary_eta` holds in every region (restated). So away from the edge the kernel is
  pinned between the two, and the gap is at most `κ (1 − η)(X − e)`.
* `climb_step`, `climb_sufficient`: the bonus can be partly collected by climbing first. With
  `u = 0` the error moves to `(1 − η) e + v` and the reserve gains `κ d`. If after `k` such steps
  the state is viable, the start is viable. Combined with `edge_sufficient_eta` this gives
  climb-then-jump strategies.

Not proved here: the exact kernel for `e < X − v`. Faster climbing with `u < 0` costs `2 κ |u|` of
the potential, slower climbing costs `κ η (X − e_k)` per step. Later closed at zero slack in
`ClimbKernel` (`climb_kern_iff`, `climb_kern_iff_buy`): climbing with no response is optimal.
Positive slack (`g > κ d`) is still open; see `SlackHover`. A statement about the model only.
-/

namespace OWRV.EdgeClimb

open OWRV.RecursiveViability OWRV.KernelBridges OWRV.CapacityCost

/-- **Sufficient condition in every region**: buy at once, then cancel only the overshoot. -/
theorem hold_sufficient {η v X κ p e R ρ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hκ : 0 ≤ κ)
    (hp : 0 ≤ p) (hd : η * X ≤ v) (he : |e| ≤ X) (hρ : 0 ≤ ρ)
    (hfirst : (1 - η) * e + v - X ≤ ρ) (hbuy : p * max 0 (v - η * X - ρ) ≤ R) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X)) p) := by
  set d := v - η * X with hdd
  set C : Set (ℝ × ℝ × ℝ) := {s | |s.1| ≤ X ∧ 0 ≤ s.2.2 ∧ (1 - η) * s.1 + v - X ≤ s.2.2 ∧
    p * max 0 (d - s.2.2) ≤ s.2.1} with hC
  refine ⟨C, ⟨?_, ?_⟩, ⟨he, hρ, hfirst, hbuy⟩⟩
  · rintro s ⟨h1, -, -, h4⟩
    exact ⟨h1, le_trans (mul_nonneg hp (le_max_left _ _)) h4⟩
  · rintro ⟨e, R, ρ⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    set o := (1 - η) * e + v - X with ho
    set u := max 0 o with hu
    set j := max 0 (d - ρ) with hj
    refine ⟨(u, ⟨j, le_max_left _ _⟩), fun _ _ => ?_⟩
    have heX : e ≤ X := (abs_le.mp h1).2
    have heX' : -X ≤ e := (abs_le.mp h1).1
    have hu0 : 0 ≤ u := le_max_left _ _
    have huρ : u ≤ ρ := max_le h2 h3
    have hod : o ≤ d := by
      have : (1 - η) * e ≤ (1 - η) * X := mul_le_mul_of_nonneg_left heX (by linarith)
      simp only [ho, hdd]; linarith
    have hd0 : 0 ≤ d := by simp only [hdd]; linarith
    have hud : u ≤ d := max_le hd0 hod
    have hcl : CoupledEndogenous.clip ρ u = u := clip_of_mem hu0 huρ
    have hρj : d ≤ ρ + j := by linarith [le_max_right 0 (d - ρ)]
    have hve : η * e ≤ v := le_trans (mul_le_mul_of_nonneg_left heX hη0) hd
    simp only [reconfSys, hcl, abs_of_nonneg hu0, hC, Set.mem_setOf_eq]
    -- the new error is `min ((1 − η) e + v) X`
    have hlow : -X ≤ (1 - η) * e + v - u := by
      rcases le_total o 0 with h | h
      · rw [show u = 0 from max_eq_left h]; nlinarith
      · rw [show u = o from max_eq_right h]; simp only [ho]; linarith
    have hhigh : (1 - η) * e + v - u ≤ X := by
      have := le_max_right 0 o; simp only [ho] at this; linarith
    refine ⟨abs_le.mpr ⟨hlow, hhigh⟩, by linarith [le_max_left 0 (d - ρ)], ?_, ?_⟩
    · have : (1 - η) * ((1 - η) * e + v - u) ≤ (1 - η) * X :=
        mul_le_mul_of_nonneg_left hhigh (by linarith)
      simp only [hdd] at hρj; linarith
    · rw [max_eq_left (by linarith : d - (ρ + j) ≤ 0), mul_zero]
      have : κ * u ≤ κ * d := mul_le_mul_of_nonneg_left hud hκ
      linarith

/-- **Necessary condition, every region** (restated from `capacity_necessary_eta`). -/
theorem necessary_everywhere {η v X κ p e R ρ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hp : 0 < p)
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (h : (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X)) p)) :
    p * max 0 (v - η * X - ρ) ≤ R + κ * (1 - η) * (X - e) := by
  have hK := (kern_inv _).1 h
  simp only [reconfSys, Set.mem_setOf_eq] at hK
  rw [mul_max_of_nonneg _ _ hp.le, mul_zero]
  refine max_le ?_ (EdgeSlack.capacity_necessary_eta hη0 hη1 hp hκ hρ h)
  have : 0 ≤ κ * (1 - η) * (X - e) :=
    mul_nonneg (mul_nonneg hκ (by linarith)) (by linarith [(abs_le.mp hK.1).2])
  linarith [hK.2]

/-- **The gap between the two sides is at most the bonus `κ (1 − η)(X − e)`.** -/
theorem gap_le {η v X κ p e R ρ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hκ : 0 ≤ κ) (hp : 0 ≤ p)
    (hd : η * X ≤ v) (he : |e| ≤ X) (hρ : 0 ≤ ρ) (hfirst : (1 - η) * e + v - X ≤ ρ)
    (hbuy : p * max 0 (v - η * X - ρ) + κ * (1 - η) * (X - e) ≤ R) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X)) p) := by
  refine hold_sufficient hη0 hη1 hκ hp hd he hρ hfirst ?_
  have : 0 ≤ κ * (1 - η) * (X - e) :=
    mul_nonneg (mul_nonneg hκ (by linarith)) (by linarith [(abs_le.mp he).2])
  linarith

/-- **One climbing step**: with `u = 0` and no purchase, the next state is
`((1 − η) e + v, R + κ d, ρ)`. If it is viable, so is the start. -/
theorem climb_step {η v X κ p e R ρ : ℝ} (he : |e| ≤ X) (hR : 0 ≤ R) (hρ : 0 ≤ ρ)
    (hnext : ((1 - η) * e + v, R + κ * (v - η * X), ρ) ∈
      Kern (reconfSys η v X κ (κ * (v - η * X)) p)) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X)) p) := by
  refine ⟨insert (e, R, ρ) (Kern (reconfSys η v X κ (κ * (v - η * X)) p)), ⟨?_, ?_⟩,
    Set.mem_insert _ _⟩
  · rintro s (rfl | hs)
    · exact ⟨he, hR⟩
    · exact (kern_inv _).1 hs
  · rintro s (rfl | hs)
    · refine ⟨(0, ⟨0, le_rfl⟩), fun _ _ => Set.mem_insert_of_mem _ ?_⟩
      have hcl : CoupledEndogenous.clip ρ 0 = 0 := clip_of_mem le_rfl hρ
      simp only [reconfSys, hcl, abs_zero, mul_zero, sub_zero, add_zero]
      exact hnext
    · obtain ⟨a, ha⟩ := (kern_inv _).2 s hs
      exact ⟨a, fun w hw => Set.mem_insert_of_mem _ (ha w hw)⟩

/-- The error path when no response is made. -/
def climb (η v e : ℝ) : ℕ → ℝ
  | 0 => e
  | k + 1 => (1 - η) * climb η v e k + v

/-- **Climb `k` steps, then be viable**: the start is viable. -/
theorem climb_sufficient {η v X κ p ρ : ℝ} (hρ : 0 ≤ ρ) (hκd : 0 ≤ κ * (v - η * X)) :
    ∀ (k : ℕ) (e R : ℝ), (∀ i < k, |climb η v e i| ≤ X) → 0 ≤ R →
      (climb η v e k, R + k * (κ * (v - η * X)), ρ) ∈
        Kern (reconfSys η v X κ (κ * (v - η * X)) p) →
      (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X)) p) := by
  intro k
  induction k with
  | zero => intro e R _ _ h; simpa [climb] using h
  | succ k ih =>
    intro e R hpath hR h
    refine climb_step (hpath 0 (Nat.succ_pos k)) hR hρ ?_
    have hshift : ∀ i, climb η v ((1 - η) * e + v) i = climb η v e (i + 1) := by
      intro i
      induction i with
      | zero => rfl
      | succ i ihi => simp only [climb] at ihi ⊢; rw [ihi]
    refine ih _ _ (fun i hi => ?_) (by linarith) ?_
    · rw [hshift]; exact hpath (i + 1) (by omega)
    · rw [hshift]
      have e2 : R + κ * (v - η * X) + k * (κ * (v - η * X))
          = R + ((k + 1 : ℕ) : ℝ) * (κ * (v - η * X)) := by push_cast; ring
      rw [e2]; exact h

end OWRV.EdgeClimb
