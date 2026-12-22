/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.SlackDecay

/-!
# Buyable capacity when decay outweighs the upward drift (`d = v − η X < 0`) (C1)

`SlackKernel` and `SlackDecay` assume `d = v − η X ≥ 0`: the error, left alone, is pushed past the
upper edge `X`. Here the other signs. All for `reconfSys η v X κ g p` with `0 ≤ η ≤ 1`.

* `empty_of_neg_income` — negative income (`g < 0`, with `κ, p ≥ 0`): no state is viable; the
  reserve falls by at least `|g|` every step.
* `free_iff` — decay contains the drift (`−η X ≤ v ≤ η X`): doing nothing keeps the error in the
  band, so with `0 ≤ ρ`, `(e, R, ρ)` is viable iff `|e| ≤ X`, `0 ≤ R` and `0 ≤ g`. No capacity is
  needed.
* `kern_reflect` — the model is symmetric under `e ↦ −e`, `v ↦ −v` (for `0 ≤ ρ`).
* `lower_iff_horizon`, `lower_rich_iff` — strong downward drift (`v < −η X`): the lower edge binds,
  the drift is `d' = −v − η X > 0`, and by reflection the `SlackDecay` results apply with `d'`:
  with income `κ d' + s`, `s > 0`, the kernel is a finite-horizon kernel.

With `SlackKernel` and `SlackDecay` this covers every sign of the drift at nonnegative slack.
Statements about the model.
-/

namespace OWRV.DriftSigns

open OWRV.RecursiveViability OWRV.KernelBridges OWRV.CapacityCost OWRV.SlackHover

/-- The clip is odd. -/
lemma clip_neg {r y : ℝ} (hr : 0 ≤ r) :
    CoupledEndogenous.clip r (-y) = -CoupledEndogenous.clip r y := by
  unfold CoupledEndogenous.clip
  rcases le_total r y with h | h <;> rcases le_total (-r) y with h' | h'
  all_goals
    simp only [min_def, max_def]
    split_ifs <;> linarith

/-- **Negative income: nothing is viable.** -/
theorem empty_of_neg_income {η v X κ g p : ℝ} (hκ : 0 ≤ κ) (hp : 0 ≤ p) (hg : g < 0) :
    Kern (reconfSys η v X κ g p) = ∅ := by
  have key : ∀ n : ℕ, ∀ x ∈ Kern (reconfSys η v X κ g p), (n : ℝ) * (-g) ≤ x.2.1 := by
    intro n
    induction n with
    | zero => intro x hx; simpa using ((kern_inv _).1 hx).2
    | succ n ih =>
      intro x hx
      obtain ⟨a, ha⟩ := (kern_inv _).2 x hx
      have h := ih _ (ha () (Set.mem_univ _))
      have h1 : (0 : ℝ) ≤ κ * |CoupledEndogenous.clip x.2.2 a.1| := mul_nonneg hκ (abs_nonneg _)
      have h2 : (0 : ℝ) ≤ p * a.2.1 := mul_nonneg hp a.2.2
      change (n : ℝ) * (-g) ≤
        x.2.1 + g - κ * |CoupledEndogenous.clip x.2.2 a.1| - p * a.2.1 at h
      push_cast
      linarith
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (x.2.1 / (-g))
  have := key n x hx
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith

/-- **Decay contains the drift: viable iff in `K` with nonnegative income.** -/
theorem free_iff {η v X κ g p e R ρ : ℝ} (hκ : 0 ≤ κ) (hp : 0 ≤ p) (hη1 : η ≤ 1)
    (hvl : -(η * X) ≤ v) (hvu : v ≤ η * X) (hρ : 0 ≤ ρ) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ g p) ↔ |e| ≤ X ∧ 0 ≤ R ∧ 0 ≤ g := by
  constructor
  · intro h
    refine ⟨((kern_inv _).1 h).1, ((kern_inv _).1 h).2, ?_⟩
    by_contra hg
    rw [empty_of_neg_income hκ hp (not_le.1 hg)] at h
    exact h
  · rintro ⟨he, hR, hg⟩
    refine ⟨{t | |t.1| ≤ X ∧ 0 ≤ t.2.1 ∧ 0 ≤ t.2.2}, ⟨fun t ht => ⟨ht.1, ht.2.1⟩, ?_⟩,
      he, hR, hρ⟩
    rintro t ⟨h1, h2, h3⟩
    refine ⟨(0, ⟨0, le_rfl⟩), fun _ _ => ?_⟩
    have hc : CoupledEndogenous.clip t.2.2 0 = 0 := clip_of_mem le_rfl h3
    show |(1 - η) * t.1 + v - CoupledEndogenous.clip t.2.2 0| ≤ X ∧
      0 ≤ t.2.1 + g - κ * |CoupledEndogenous.clip t.2.2 0| - p * 0 ∧ 0 ≤ t.2.2 + 0
    rw [hc]
    obtain ⟨hl, hu⟩ := abs_le.1 h1
    have a1 := mul_le_mul_of_nonneg_left hu (by linarith : (0 : ℝ) ≤ 1 - η)
    have a2 := mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ 1 - η)
    refine ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, by simp; linarith, by linarith⟩

/-- One direction of the reflection. -/
lemma reflect_mem {η v X κ g p : ℝ} :
    ∀ {e R ρ : ℝ}, 0 ≤ ρ → (-e, R, ρ) ∈ Kern (reconfSys η v X κ g p) →
      (e, R, ρ) ∈ Kern (reconfSys η (-v) X κ g p) := by
  intro e R ρ hρ h
  refine ⟨{t | 0 ≤ t.2.2 ∧ (-t.1, t.2.1, t.2.2) ∈ Kern (reconfSys η v X κ g p)}, ⟨?_, ?_⟩,
    hρ, h⟩
  · rintro t ⟨-, ht⟩
    have := (kern_inv _).1 ht
    exact ⟨by simpa [abs_neg] using this.1, this.2⟩
  · rintro t ⟨h0, ht⟩
    obtain ⟨a, ha⟩ := (kern_inv _).2 _ ht
    refine ⟨(-a.1, a.2), fun _ _ => ⟨add_nonneg h0 a.2.2, ?_⟩⟩
    have hk := ha () (Set.mem_univ _)
    have hc := clip_neg (y := a.1) h0
    change (-((1 - η) * t.1 + -v - CoupledEndogenous.clip t.2.2 (-a.1)),
      t.2.1 + g - κ * |CoupledEndogenous.clip t.2.2 (-a.1)| - p * a.2.1, t.2.2 + a.2.1) ∈ _
    change ((1 - η) * (-t.1) + v - CoupledEndogenous.clip t.2.2 a.1,
      t.2.1 + g - κ * |CoupledEndogenous.clip t.2.2 a.1| - p * a.2.1, t.2.2 + a.2.1) ∈ _ at hk
    rw [hc, abs_neg]
    convert hk using 2
    ring

/-- **Reflection symmetry.** -/
theorem kern_reflect {η v X κ g p e R ρ : ℝ} (hρ : 0 ≤ ρ) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ g p) ↔ (-e, R, ρ) ∈ Kern (reconfSys η (-v) X κ g p) := by
  constructor
  · intro h
    exact reflect_mem hρ (by simpa using h)
  · intro h
    have := reflect_mem (v := -v) (e := e) hρ h
    simpa using this

/-- **Strong downward drift: the kernel is a finite-horizon kernel (by reflection).** -/
theorem lower_iff_horizon {η v X κ s p e R ρ : ℝ} (hκ : 0 ≤ κ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hd : 0 ≤ -v - η * X) (hs : 0 < s) (hρ : 0 ≤ ρ) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (-v - η * X) + s) p) ↔
      (-e, R, ρ) ∈ KernN (reconfSys η (-v) X κ (κ * (-v - η * X) + s) p)
        (⌈p * (-v - η * X - ρ) / s⌉₊ + 1) := by
  rw [kern_reflect hρ]
  exact SlackDecay.kern_iff_horizon hκ hη0 hη1 hd hs hρ

/-- **Strong downward drift: closed form when the reserve nearly covers the missing capacity.** -/
theorem lower_rich_iff {η v X κ s p e R ρ : ℝ} (hκ : 0 ≤ κ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hs : 0 ≤ s) (hρ : 0 ≤ ρ) (hρd : ρ ≤ -v - η * X) (hD : p * (-v - η * X - ρ) ≤ R + s) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (-v - η * X) + s) p) ↔
      |e| ≤ X ∧ 0 ≤ R ∧ -((1 - η) * e) - v - ρ ≤ X := by
  rw [kern_reflect hρ, SlackDecay.rich_iff hκ hη0 hη1 hs hρ hρd hD, abs_neg]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by linarith⟩

end OWRV.DriftSigns
