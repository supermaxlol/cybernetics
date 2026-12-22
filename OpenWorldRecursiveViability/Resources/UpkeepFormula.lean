/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.UpkeepKernel
import OpenWorldRecursiveViability.Resources.SlackFormula

/-!
# Upkeep that grows with capacity: closed formula without decay (affine upkeep)

`UpkeepKernel` left open the kernel of `UpkeepConvex.upkeepSys` when buying is costly (`p > 0`)
and capacity is below the drift. This file closes it for affine upkeep `c(y) = c₀ + γ y` and no
decay, by reduction to the fixed-upkeep model `CapacityCost.reconfSys` of `SlackFormula`.

* **`kern_le_reconf`** (any `η`, any upkeep with an affine minorant `c y ≥ c₀ + γ y`, `γ ≥ 0`): every
  kernel state of the upkeep model is a kernel state of `reconfSys` with answer cost `κ + γ` and
  income `g − c₀`. Upkeep on capacity costs at least `γ` per unit of answer, and spare capacity
  is free in `reconfSys`.
* **`affine_iff`** (`η = 0`, `c y = c₀ + γ y`, `g = c₀ + (κ + γ) v + s`, `s ≥ 0`, `κ + γ ≤ p`,
  `0 ≤ ρ ≤ v`): `(e, R, ρ)` is viable iff `|e| ≤ X`, `0 ≤ R` and for every `n`
  `e + (v − ρ) + climbSum (κ + γ) s p R (v − ρ) n ≤ X` — the `SlackFormula` closed formula with
  the answer cost raised by the upkeep slope. Sufficiency: the greedy plan (answer fully, spend
  the whole reserve on capacity, never above `v`) answers with all of its capacity, so its upkeep
  equals `γ` per unit of answer and it runs exactly as in `reconfSys`.
* **`affine_cheap_iff`** (`p ≤ κ + γ`): viable iff `|e| ≤ X`, `0 ≤ R`, `e + (v − ρ) ≤ X`.

So the upkeep slope acts as an extra answer cost: `q = 1 − (κ + γ)/p`. Not covered: decay `η > 0`
(greedy is not optimal there, as in `DecayGreedy`; scratch LP: greedy above the optimum in 13 of
56 random cases) and strictly convex upkeep (scratch LP: greedy optimal in all 145 random convex
cases at `η = 0`, unproved). Statements about the model.
-/

namespace OWRV.UpkeepFormula

open OWRV.RecursiveViability OWRV.UpkeepConvex OWRV.UpkeepKernel OWRV.CapacityCost
  OWRV.SlackFormula Finset

variable {η v X κ g p : ℝ} {c : ℝ → ℝ}

/-- **Upper bound by reduction.** Upkeep with an affine minorant of slope `γ ≥ 0` is at least
as costly as answering at `κ + γ` with income `g − c₀`. -/
theorem kern_le_reconf {c₀ γ g' : ℝ} (hγ : 0 ≤ γ) (hp : 0 ≤ p)
    (hc : ∀ y, 0 ≤ y → c₀ + γ * y ≤ c y) (hg : g = c₀ + g') {s : ℝ × ℝ × ℝ}
    (hs : s ∈ Kern (upkeepSys η v X κ g p c)) :
    s ∈ Kern (reconfSys η v X (κ + γ) g' p) := by
  set U := upkeepSys η v X κ g p c
  let D : Set (ℝ × ℝ × ℝ) :=
    {y | ∃ x ∈ Kern U, y.1 = x.1 ∧ x.2.1 ≤ y.2.1 ∧ x.2.2 ≤ y.2.2}
  refine ⟨D, ⟨?_, ?_⟩, ⟨s, hs, rfl, le_rfl, le_rfl⟩⟩
  · rintro y ⟨x, hx, h1, h2, -⟩
    obtain ⟨he, hR, -⟩ := (kern_inv U).1 hx
    exact ⟨h1 ▸ he, hR.trans h2⟩
  · rintro y ⟨x, hx, h1, h2, h3⟩
    obtain ⟨-, -, hρ⟩ := (kern_inv U).1 hx
    obtain ⟨a, ha⟩ := (kern_inv U).2 x hx
    have hnext := ha () (Set.mem_univ _)
    set u := CoupledEndogenous.clip x.2.2 a.1
    have hu : |u| ≤ x.2.2 := CoupledEndogenous.clip_abs hρ
    have hcu : CoupledEndogenous.clip y.2.2 u = u := clip_of_abs_le (hu.trans h3)
    refine ⟨(u, ⟨max (a.2.1 - y.2.2) 0, le_max_right _ _⟩), fun _ _ => ⟨_, hnext, ?_, ?_, ?_⟩⟩
    · show (1 - η) * y.1 + v - CoupledEndogenous.clip y.2.2 u = (1 - η) * x.1 + v - u
      rw [hcu, h1]
    · show x.2.1 + g - κ * |u| - c x.2.2 - p * max (a.2.1 - x.2.2) 0 ≤
        y.2.1 + g' - (κ + γ) * |CoupledEndogenous.clip y.2.2 u| - p * max (a.2.1 - y.2.2) 0
      rw [hcu]
      have hmax : max (a.2.1 - y.2.2) 0 ≤ max (a.2.1 - x.2.2) 0 :=
        max_le_max (by linarith) le_rfl
      have := hc x.2.2 hρ
      nlinarith [mul_le_mul_of_nonneg_left hu hγ, mul_le_mul_of_nonneg_left hmax hp]
    · show a.2.1 ≤ y.2.2 + max (a.2.1 - y.2.2) 0
      linarith [le_max_left (a.2.1 - y.2.2) 0]

/-- Affine upkeep. -/
def aff (c₀ γ : ℝ) : ℝ → ℝ := fun y => c₀ + γ * y

/-- The greedy plan works in the upkeep model whenever the formula holds. -/
theorem affine_sufficient {c₀ γ s : ℝ} (hκ : 0 ≤ κ) (hγ : 0 ≤ γ) (hp : 0 < p) (hs : 0 ≤ s)
    (hv : 0 ≤ v) {e R ρ : ℝ} (hρ : 0 ≤ ρ) (hρv : ρ ≤ v) (he : |e| ≤ X) (hR : 0 ≤ R)
    (hcond : ∀ n, e + max 0 (v - ρ) + climbSum (κ + γ) s p R (v - ρ) n ≤ X) :
    (e, R, ρ) ∈ Kern (upkeepSys 0 v X κ (c₀ + (κ + γ) * v + s) p (aff c₀ γ)) := by
  set U := upkeepSys 0 v X κ (c₀ + (κ + γ) * v + s) p (aff c₀ γ)
  set k' := κ + γ
  have hk' : 0 ≤ k' := add_nonneg hκ hγ
  have hhold : Inv U (Hold 0 v X) :=
    hold_inv le_rfl zero_le_one (by simpa using hv) hκ (by simp [aff]; nlinarith)
  have hHK : Hold 0 v X ⊆ Kern U := fun x hx => ⟨_, hhold, hx⟩
  let C : Set (ℝ × ℝ × ℝ) := {x | 0 ≤ x.2.2 ∧ x.2.2 ≤ v ∧ |x.1| ≤ X ∧ 0 ≤ x.2.1 ∧
    ∀ n, x.1 + max 0 (v - x.2.2) + climbSum k' s p x.2.1 (v - x.2.2) n ≤ X}
  suffices hD : Inv U (C ∪ Kern U) from ⟨_, hD, Or.inl ⟨hρ, hρv, he, hR, hcond⟩⟩
  refine ⟨?_, ?_⟩
  · rintro x (hx | hx)
    exacts [⟨hx.2.2.1, hx.2.2.2.1, hx.1⟩, (kern_inv U).1 hx]
  rintro ⟨e, R, ρ⟩ (⟨hρ, hρv, he, hR, hcond⟩ | hx)
  rotate_left
  · obtain ⟨a, ha⟩ := (kern_inv U).2 _ hx
    exact ⟨a, fun w hw => Or.inr (ha w hw)⟩
  simp only at hρ hρv he hR hcond
  have hm : 0 ≤ v - ρ := by linarith
  have h0 := hcond 0
  simp only [climbSum, range_zero, sum_empty, add_zero, max_eq_right hm] at h0
  have hc : CoupledEndogenous.clip ρ ρ = ρ := clip_of_abs_le (by rw [abs_of_nonneg hρ])
  have hstep : ∀ ρ' (h : 0 ≤ ρ'), U.F (e, R, ρ) (ρ, ⟨ρ', h⟩) () =
      (e + v - ρ, R + k' * v + s - k' * ρ - p * max (ρ' - ρ) 0, ρ') := by
    intro ρ' h
    rw [F_eq]; simp only [hc, abs_of_nonneg hρ, aff]
    ext <;> simp; ring
  have heb : |e + v - ρ| ≤ X := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le e]
  by_cases hb : p * (v - ρ) ≤ R + k' * (v - ρ) + s
  · refine ⟨(ρ, ⟨v, hv⟩), fun _ _ => Or.inr (hHK ?_)⟩
    rw [hstep, max_eq_left (by linarith)]
    refine ⟨heb, by linarith, by simp⟩
  · push Not at hb
    have hj : 0 ≤ (R + k' * (v - ρ) + s) / p :=
      div_nonneg (by nlinarith [mul_nonneg hk' hm]) hp.le
    have hpj : p * ((R + k' * (v - ρ) + s) / p) = R + k' * (v - ρ) + s :=
      mul_div_cancel₀ _ hp.ne'
    have hm' : v - (ρ + (R + k' * (v - ρ) + s) / p) =
        (1 - k' / p) * (v - ρ) - (R + s) / p := by
      field_simp; ring
    have hpos : 0 < (1 - k' / p) * (v - ρ) - (R + s) / p := by
      rw [← hm']
      have : (R + k' * (v - ρ) + s) / p < v - ρ := by rw [div_lt_iff₀ hp]; linarith
      linarith
    refine ⟨(ρ, ⟨ρ + (R + k' * (v - ρ) + s) / p, by linarith⟩), fun _ _ => Or.inl ?_⟩
    rw [hstep, max_eq_left (by linarith), add_sub_cancel_left, hpj]
    have hR0 : R + k' * v + s - k' * ρ - (R + k' * (v - ρ) + s) = 0 := by ring
    refine ⟨by linarith, by linarith, heb, by rw [hR0], fun n => ?_⟩
    rw [hR0, hm', max_eq_right hpos.le]
    have hn := hcond (n + 1)
    simp only [climbSum] at hn ⊢
    rw [sum_range_succ', max_eq_right hm] at hn
    simp only [zero_add, tl_shift] at hn ⊢
    have h00 : max 0 (tl (1 - k' / p) (s / p) ((1 - k' / p) * (v - ρ) - (R + s) / p) 0) =
        (1 - k' / p) * (v - ρ) - (R + s) / p := max_eq_right hpos.le
    rw [h00] at hn
    linarith

/-- **Closed formula for affine upkeep without decay** (`κ + γ ≤ p`). -/
theorem affine_iff {c₀ γ s : ℝ} (hκ : 0 ≤ κ) (hγ : 0 ≤ γ) (hkp : κ + γ ≤ p) (hp : 0 < p)
    (hs : 0 ≤ s) (hv : 0 ≤ v) {e R ρ : ℝ} (hρ : 0 ≤ ρ) (hρv : ρ ≤ v) :
    (e, R, ρ) ∈ Kern (upkeepSys 0 v X κ (c₀ + (κ + γ) * v + s) p (aff c₀ γ)) ↔
      |e| ≤ X ∧ 0 ≤ R ∧ ∀ n, e + max 0 (v - ρ) + climbSum (κ + γ) s p R (v - ρ) n ≤ X := by
  constructor
  · intro h
    have hK := (kern_inv _).1 h
    have hr := kern_le_reconf (g' := (κ + γ) * v + s) hγ hp.le (fun y _ => le_rfl)
      (by ring) h
    exact ⟨hK.1, hK.2.1, fun n => necessary (add_nonneg hκ hγ) hkp hp hs n hρ hr⟩
  · rintro ⟨he, hR, hc⟩
    exact affine_sufficient hκ hγ hp hs hv hρ hρv he hR hc

/-- **Cheap capacity relative to answer plus upkeep slope** (`p ≤ κ + γ`). -/
theorem affine_cheap_iff {c₀ γ s : ℝ} (hκ : 0 ≤ κ) (hγ : 0 ≤ γ) (hkp : p ≤ κ + γ) (hp : 0 ≤ p)
    (hs : 0 ≤ s) {e R ρ : ℝ} (hρ : 0 ≤ ρ) (hρv : ρ ≤ v) :
    (e, R, ρ) ∈ Kern (upkeepSys 0 v X κ (c₀ + (κ + γ) * v + s) p (aff c₀ γ)) ↔
      |e| ≤ X ∧ 0 ≤ R ∧ e + (v - ρ) ≤ X := by
  have hv : 0 ≤ v := hρ.trans hρv
  constructor
  · intro h
    have hr := kern_le_reconf (g' := (κ + γ) * v + s) hγ hp (fun y _ => le_rfl) (by ring) h
    exact (cheap_iff hkp hs hρ hρv).1 hr
  · rintro ⟨he, hR, hX⟩
    have hhold : Inv (upkeepSys 0 v X κ (c₀ + (κ + γ) * v + s) p (aff c₀ γ)) (Hold 0 v X) :=
      hold_inv le_rfl zero_le_one (by simpa using hv) hκ (by simp [aff]; nlinarith)
    refine kern_of_step ⟨he, hR, hρ⟩ (ρ, ⟨v, hv⟩) ⟨_, hhold, ?_⟩
    have hc : CoupledEndogenous.clip ρ ρ = ρ := clip_of_abs_le (by rw [abs_of_nonneg hρ])
    rw [F_eq]; simp only [hc, abs_of_nonneg hρ, aff, max_eq_left (by linarith : 0 ≤ v - ρ)]
    refine ⟨?_, ?_, by simp⟩
    · show |(1 - 0) * e + v - ρ| ≤ X
      rw [abs_le]; constructor <;> linarith [neg_abs_le e]
    · show 0 ≤ R + (c₀ + (κ + γ) * v + s) - κ * ρ - (c₀ + γ * ρ) - p * (v - ρ)
      nlinarith [mul_le_mul_of_nonneg_right hkp (by linarith : (0 : ℝ) ≤ v - ρ)]

end OWRV.UpkeepFormula
