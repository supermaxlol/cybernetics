/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.SlackKernel

/-!
# Buyable capacity with positive slack and decay: the exact kernel is a finite-horizon kernel (C1)

Model `reconfSys η v X κ (κ d + s) p` with `0 ≤ η ≤ 1`, drift `d = v − η X ≥ 0` and slack `s`.
This extends `SlackKernel` (the case `η = 0`) to decay. Write `D = R − p (d − ρ)`.

* `hold_all` — with capacity at least `d`, every state of `K` is viable: respond with `d`, so the
  error moves to `(1 − η) e + η X`, toward the edge, and the reserve never falls.
* While `ρ < d`, every step raises `D` by at least `s`. So a state that survives long enough can, at
  its last step, buy capacity `d` and then use `hold_all`.
* `kern_of_kernN`, `kern_iff_kernN` — if `p (d − ρ) ≤ R + (n + 1) s`, viability is the same as
  surviving `n + 1` steps.
* `kern_iff_horizon` — for `s > 0`: viable iff it survives `⌈p (d − ρ) / s⌉ + 1` steps.
* `rich_iff` — closed form when `ρ ≤ d` and `p (d − ρ) ≤ R + s`: viable iff `|e| ≤ X`, `0 ≤ R` and
  `(1 − η) e + v − ρ ≤ X`.

At `η = 0` these are the statements of `SlackKernel`. `d < 0` is in `DriftSigns`. Not covered: a
closed formula for the whole kernel; `DecayGreedy` shows the greedy plan behind the no-decay formula
(`SlackFormula`) is not optimal here. Statements about the model.
-/

namespace OWRV.SlackDecay

open OWRV.RecursiveViability OWRV.KernelBridges OWRV.CapacityCost OWRV.SlackHover

variable {η v X κ s p : ℝ}

/-- **Capacity at least the drift: all of `K` is viable.** -/
theorem hold_all {e R ρ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hd : 0 ≤ v - η * X) (hs : 0 ≤ s)
    (he : |e| ≤ X) (hR : 0 ≤ R) (hρ : v - η * X ≤ ρ) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X) + s) p) := by
  refine ⟨{t | |t.1| ≤ X ∧ 0 ≤ t.2.1 ∧ v - η * X ≤ t.2.2}, ⟨fun t ht => ⟨ht.1, ht.2.1⟩, ?_⟩,
    he, hR, hρ⟩
  rintro t ⟨h1, h2, h3⟩
  refine ⟨(v - η * X, ⟨0, le_rfl⟩), fun _ _ => ?_⟩
  have hc : CoupledEndogenous.clip t.2.2 (v - η * X) = v - η * X := clip_of_mem hd h3
  show |(1 - η) * t.1 + v - CoupledEndogenous.clip t.2.2 (v - η * X)| ≤ X ∧
    0 ≤ t.2.1 + (κ * (v - η * X) + s) - κ * |CoupledEndogenous.clip t.2.2 (v - η * X)| - p * 0 ∧
    v - η * X ≤ t.2.2 + 0
  rw [hc, abs_of_nonneg hd]
  have hX : 0 ≤ X := (abs_nonneg _).trans h1
  obtain ⟨hl, hu⟩ := abs_le.1 h1
  have a1 := mul_le_mul_of_nonneg_left hu (by linarith : (0 : ℝ) ≤ 1 - η)
  have a2 := mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ 1 - η)
  have a3 := mul_nonneg hη0 hX
  refine ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, by linarith, by linarith⟩

/-- **The last step: buy up to the drift, keep the response.** -/
lemma last_step {e R ρ : ℝ} (hκ : 0 ≤ κ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hd : 0 ≤ v - η * X)
    (hs : 0 ≤ s) (hρ : 0 ≤ ρ)
    (h : (e, R, ρ) ∈ KernN (reconfSys η v X κ (κ * (v - η * X) + s) p) 1)
    (hD : p * (v - η * X - ρ) ≤ R + s) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X) + s) p) := by
  obtain ⟨hK, a, ha⟩ := h
  rcases le_or_gt (v - η * X) ρ with hvρ | hvρ
  · exact hold_all hη0 hη1 hd hs hK.1 hK.2 hvρ
  have h1 : |(1 - η) * e + v - CoupledEndogenous.clip ρ a.1| ≤ X := (ha () (Set.mem_univ _)).1
  have hc := CoupledEndogenous.clip_abs (y := a.1) hρ
  refine mem_of_step hK ⟨(a.1, ⟨v - η * X - ρ, by linarith⟩), fun _ _ => ?_⟩
  show ((1 - η) * e + v - CoupledEndogenous.clip ρ a.1,
      R + (κ * (v - η * X) + s) - κ * |CoupledEndogenous.clip ρ a.1| - p * (v - η * X - ρ),
      ρ + (v - η * X - ρ)) ∈ _
  refine hold_all hη0 hη1 hd hs h1 ?_ (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left (hc.trans hvρ.le) hκ]

/-- **Surviving long enough is enough.** -/
theorem kern_of_kernN (hκ : 0 ≤ κ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hd : 0 ≤ v - η * X) (hs : 0 ≤ s)
    (n : ℕ) : ∀ {e R ρ : ℝ}, 0 ≤ ρ →
      (e, R, ρ) ∈ KernN (reconfSys η v X κ (κ * (v - η * X) + s) p) (n + 1) →
      p * (v - η * X - ρ) ≤ R + (n + 1) * s →
      (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X) + s) p) := by
  induction n with
  | zero =>
    intro e R ρ hρ h hD
    exact last_step hκ hη0 hη1 hd hs hρ h (by simpa using hD)
  | succ n ih =>
    intro e R ρ hρ h hD
    obtain ⟨hK, a, ha⟩ := h
    rcases le_or_gt (v - η * X) ρ with hvρ | hvρ
    · exact hold_all hη0 hη1 hd hs hK.1 hK.2 hvρ
    have hc := CoupledEndogenous.clip_abs (y := a.1) hρ
    have hj := a.2.2
    refine mem_of_step hK ⟨a, fun _ _ => ?_⟩
    show ((1 - η) * e + v - CoupledEndogenous.clip ρ a.1,
        R + (κ * (v - η * X) + s) - κ * |CoupledEndogenous.clip ρ a.1| - p * a.2.1,
        ρ + a.2.1) ∈ _
    refine ih (by linarith) (ha () (Set.mem_univ _)) ?_
    push_cast at hD ⊢
    nlinarith [mul_le_mul_of_nonneg_left (hc.trans hvρ.le) hκ]

/-- **Exact kernel with decay, given a horizon bound.** -/
theorem kern_iff_kernN {e R ρ : ℝ} (hκ : 0 ≤ κ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hd : 0 ≤ v - η * X) (hs : 0 ≤ s) (hρ : 0 ≤ ρ) (n : ℕ)
    (hD : p * (v - η * X - ρ) ≤ R + (n + 1) * s) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X) + s) p) ↔
      (e, R, ρ) ∈ KernN (reconfSys η v X κ (κ * (v - η * X) + s) p) (n + 1) :=
  ⟨fun h => kern_sub_kernN _ _ h, fun h => kern_of_kernN hκ hη0 hη1 hd hs n hρ h hD⟩

/-- **Positive slack with decay: the kernel is a finite-horizon kernel.** -/
theorem kern_iff_horizon {e R ρ : ℝ} (hκ : 0 ≤ κ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hd : 0 ≤ v - η * X) (hs : 0 < s) (hρ : 0 ≤ ρ) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X) + s) p) ↔
      (e, R, ρ) ∈ KernN (reconfSys η v X κ (κ * (v - η * X) + s) p)
        (⌈p * (v - η * X - ρ) / s⌉₊ + 1) := by
  constructor
  · exact fun h => kern_sub_kernN _ _ h
  · intro h
    have hR : 0 ≤ R := h.1.2
    have hN : p * (v - η * X - ρ) / s ≤ (⌈p * (v - η * X - ρ) / s⌉₊ : ℝ) := Nat.le_ceil _
    have hN' : p * (v - η * X - ρ) ≤ (⌈p * (v - η * X - ρ) / s⌉₊ : ℝ) * s := by
      rwa [div_le_iff₀ hs] at hN
    exact kern_of_kernN hκ hη0 hη1 hd hs.le _ hρ h (by nlinarith)

/-- **Closed form when the reserve nearly covers the missing capacity.** -/
theorem rich_iff {e R ρ : ℝ} (hκ : 0 ≤ κ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hs : 0 ≤ s) (hρ : 0 ≤ ρ)
    (hρd : ρ ≤ v - η * X) (hD : p * (v - η * X - ρ) ≤ R + s) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X) + s) p) ↔
      |e| ≤ X ∧ 0 ≤ R ∧ (1 - η) * e + v - ρ ≤ X := by
  have hd : 0 ≤ v - η * X := hρ.trans hρd
  constructor
  · intro h
    obtain ⟨hK, a, ha⟩ := kern_sub_kernN _ 1 h
    have h1 : |(1 - η) * e + v - CoupledEndogenous.clip ρ a.1| ≤ X := (ha () (Set.mem_univ _)).1
    have hc := clip_le (y := a.1) hρ
    refine ⟨hK.1, hK.2, ?_⟩
    have := (abs_le.1 h1).2
    linarith
  · rintro ⟨he, hR, hX⟩
    refine last_step hκ hη0 hη1 hd hs hρ ⟨⟨he, hR⟩, (ρ, ⟨0, le_rfl⟩), fun _ _ => ?_⟩ hD
    have hc : CoupledEndogenous.clip ρ ρ = ρ := clip_of_mem hρ le_rfl
    show |(1 - η) * e + v - CoupledEndogenous.clip ρ ρ| ≤ X ∧
      0 ≤ R + (κ * (v - η * X) + s) - κ * |CoupledEndogenous.clip ρ ρ| - p * 0
    rw [hc, abs_of_nonneg hρ, abs_le]
    have hX0 : 0 ≤ X := (abs_nonneg _).trans he
    have a2 := mul_le_mul_of_nonneg_left (abs_le.1 he).1 (by linarith : (0 : ℝ) ≤ 1 - η)
    have a3 := mul_nonneg hη0 hX0
    refine ⟨⟨by nlinarith, by linarith⟩, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hρd hκ]

end OWRV.SlackDecay
