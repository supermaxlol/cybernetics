/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.SlackKernel

/-!
# Buyable capacity with positive slack, no decay: a closed formula for the whole kernel (C1)

Model `reconfSys 0 v X κ (κ v + s) p` (no decay, slack `s ≥ 0`), state `(e, R, ρ)`, missing
capacity `m = v − ρ`. Write `q = 1 − κ/p` and `c = s/p`.

**The greedy plan.** Each step, respond as fully as capacity allows (`u = ρ`, so the error climbs
by the deficit), and spend the whole reserve on capacity. Its deficits are `M₀ = m`,
`M₁ = q m − (R + s)/p`, `M_{k+1} = q M_k − c` (`tl`), and its total climb is `m⁺ + Σ_k M_k⁺`.

* `formula_iff` — for `0 ≤ κ ≤ p`: `(e, R, ρ)` is viable iff `|e| ≤ X`, `0 ≤ R` and, for every
  `n`, `e + m⁺ + Σ_{k<n} (M_{k+1})⁺ ≤ X`. Sufficiency: the greedy plan works. Necessity: any other
  first step that climbs `δ` more than the deficit saves at most `δ` of later climbing (the saving
  is a geometric series with ratio `q` and total at most `δ`).
* `cheap_iff` — for `κ ≥ p`: capacity is cheap enough that one step pays for all of it, and
  `(e, R, ρ)` with `ρ ≤ v` is viable iff `|e| ≤ X`, `0 ≤ R` and `e + (v − ρ) ≤ X`.

The sum is finite in effect: for `s > 0` the deficits fall below `0` after finitely many steps and
the later terms vanish (not formalised here). Numerically (scratch LP, 300 random cases) the formula agrees with the
finite-horizon kernel of `SlackKernel`. Not covered: a closed formula with decay `η > 0`.
Statements about the model.
-/

namespace OWRV.SlackFormula

open OWRV.RecursiveViability OWRV.KernelBridges OWRV.CapacityCost OWRV.SlackHover Finset

/-- The greedy deficit sequence. -/
def tl (q c a : ℝ) : ℕ → ℝ
  | 0 => a
  | k + 1 => q * tl q c a k - c

lemma tl_shift (q c a : ℝ) (k : ℕ) : tl q c (q * a - c) k = tl q c a (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show q * tl q c (q * a - c) k - c = q * tl q c a (k + 1) - c
    rw [ih]

lemma tl_sub (q c a b : ℝ) (k : ℕ) : tl q c b k - tl q c a k = q ^ k * (b - a) := by
  induction k with
  | zero => simp [tl]
  | succ k ih =>
    show (q * tl q c b k - c) - (q * tl q c a k - c) = q ^ (k + 1) * (b - a)
    rw [pow_succ]; linear_combination q * ih

lemma tl_nonpos {q c a : ℝ} (hq : 0 ≤ q) (hc : 0 ≤ c) (ha : a ≤ 0) (k : ℕ) : tl q c a k ≤ 0 := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    show q * tl q c a k - c ≤ 0
    have := mul_nonpos_of_nonneg_of_nonpos hq ih
    linarith

/-- Greedy climb after the first step, over `n` steps. -/
noncomputable def climbSum (κ s p R m : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, max 0 (tl (1 - κ / p) (s / p) ((1 - κ / p) * m - (R + s) / p) k)

/-- **One step of any plan saves at most its extra climb.** -/
lemma step_ineq {q r c a m' a' δ : ℝ} (n : ℕ) (hq : q = 1 - r) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (h1 : a - m' ≤ r * δ) (h2 : (q * a - c) - a' ≤ r * (δ - (a - m'))) :
    ∑ k ∈ range (n + 1), max 0 (tl q c a k) ≤
      δ + max 0 m' + ∑ k ∈ range n, max 0 (tl q c a' k) := by
  have hq0 : 0 ≤ q := by linarith
  have hε : a - m' ≤ δ := h1.trans (by nlinarith)
  have hS0 : 0 ≤ ∑ k ∈ range n, max 0 (tl q c a' k) :=
    sum_nonneg fun _ _ => le_max_left _ _
  by_cases ha : a ≤ 0
  · rw [sum_eq_zero fun k _ => max_eq_left (tl_nonpos hq0 hc ha k)]
    linarith [le_max_left 0 m']
  push Not at ha
  rw [sum_range_succ']
  have hf0 : max 0 (tl q c a 0) = a := max_eq_right ha.le
  have hterm : ∀ k, max 0 (tl q c a (k + 1)) ≤
      max 0 (tl q c a' k) + q ^ k * (r * (δ - (a - m'))) := by
    intro k
    have hs := tl_sub q c (q * a - c) a' k
    rw [tl_shift] at hs
    have hqk : 0 ≤ q ^ k := pow_nonneg hq0 k
    have h3 := mul_le_mul_of_nonneg_left h2 hqk
    have hpos : 0 ≤ q ^ k * (r * (δ - (a - m'))) :=
      mul_nonneg hqk (mul_nonneg hr0 (by linarith))
    have : tl q c a (k + 1) ≤ tl q c a' k + q ^ k * (r * (δ - (a - m'))) := by nlinarith
    exact max_le (by linarith [le_max_left 0 (tl q c a' k)])
      (by linarith [le_max_right 0 (tl q c a' k)])
  have hsum := sum_le_sum fun k (_ : k ∈ range n) => hterm k
  rw [sum_add_distrib, ← sum_mul] at hsum
  have hgeom : (∑ k ∈ range n, q ^ k) * r ≤ 1 := by
    have := geom_sum_mul q n
    have hqn : 0 ≤ q ^ n := pow_nonneg hq0 n
    have : (∑ k ∈ range n, q ^ k) * r = 1 - q ^ n := by rw [hq] at this ⊢; linarith
    linarith
  have hG : 0 ≤ ∑ k ∈ range n, q ^ k := sum_nonneg fun k _ => pow_nonneg hq0 k
  have hmul : (∑ k ∈ range n, q ^ k) * (r * (δ - (a - m'))) ≤ δ - (a - m') := by
    have : (∑ k ∈ range n, q ^ k) * (r * (δ - (a - m'))) =
        ((∑ k ∈ range n, q ^ k) * r) * (δ - (a - m')) := by ring
    rw [this]
    nlinarith
  rw [hf0]
  linarith [le_max_right 0 m']

variable {v X κ s p : ℝ}

/-- **Necessity.** -/
theorem necessary (hκ : 0 ≤ κ) (hκp : κ ≤ p) (hp : 0 < p) (hs : 0 ≤ s) (n : ℕ) :
    ∀ {e R ρ : ℝ}, 0 ≤ ρ → (e, R, ρ) ∈ Kern (reconfSys 0 v X κ (κ * v + s) p) →
      e + max 0 (v - ρ) + climbSum κ s p R (v - ρ) n ≤ X := by
  have hr0 : 0 ≤ κ / p := div_nonneg hκ hp.le
  have hr1 : κ / p ≤ 1 := (div_le_one hp).2 hκp
  have hrp : κ / p * p = κ := div_mul_cancel₀ κ hp.ne'
  have hc : 0 ≤ s / p := div_nonneg hs hp.le
  induction n with
  | zero =>
    intro e R ρ hρ h
    have hK := (kern_inv _).1 h
    simp only [climbSum, range_zero, sum_empty, add_zero]
    rcases le_or_gt (v - ρ) 0 with hm | hm
    · rw [max_eq_left hm]; linarith [le_abs_self e, hK.1]
    obtain ⟨a, ha⟩ := (kern_inv _).2 _ h
    have h1 : |(1 - 0) * e + v - CoupledEndogenous.clip ρ a.1| ≤ X :=
      ((kern_inv _).1 (ha () (Set.mem_univ _))).1
    have hcl := clip_le (y := a.1) hρ
    rw [max_eq_right hm.le]
    linarith [(abs_le.1 h1).2]
  | succ n ih =>
    intro e R ρ hρ h
    have hK := (kern_inv _).1 h
    have hR : 0 ≤ R := hK.2
    rcases le_or_gt (v - ρ) 0 with hm | hm
    · have ha0 : (1 - κ / p) * (v - ρ) - (R + s) / p ≤ 0 := by
        have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ 1 - κ / p) hm
        have := div_nonneg (by linarith : (0 : ℝ) ≤ R + s) hp.le
        linarith
      simp only [climbSum]
      rw [sum_eq_zero fun k _ => max_eq_left (tl_nonpos (by linarith) hc ha0 k), max_eq_left hm]
      linarith [le_abs_self e, hK.1]
    obtain ⟨a, ha⟩ := (kern_inv _).2 _ h
    have hk' := ha () (Set.mem_univ _)
    have hK' := (kern_inv _).1 hk'
    change |(1 - 0) * e + v - CoupledEndogenous.clip ρ a.1| ≤ X ∧
      0 ≤ R + (κ * v + s) - κ * |CoupledEndogenous.clip ρ a.1| - p * a.2.1 at hK'
    have hIH := ih (e := (1 - 0) * e + v - CoupledEndogenous.clip ρ a.1)
      (R := R + (κ * v + s) - κ * |CoupledEndogenous.clip ρ a.1| - p * a.2.1)
      (ρ := ρ + a.2.1) (by linarith [a.2.2]) hk'
    set cl := CoupledEndogenous.clip ρ a.1 with hcl_def
    set j := a.2.1
    set R' := R + (κ * v + s) - κ * |cl| - p * j
    have hcl : cl ≤ ρ := clip_le hρ
    have hcla : cl ≤ |cl| := le_abs_self cl
    have hR' : 0 ≤ R' := hK'.2
    set δ := ρ - cl
    set m := v - ρ
    set am := (1 - κ / p) * m - (R + s) / p
    set m' := v - (ρ + j)
    set a' := (1 - κ / p) * m' - (R' + s) / p
    have hw : (R + s) / p * p = R + s := div_mul_cancel₀ _ hp.ne'
    have hw' : (R' + s) / p * p = R' + s := div_mul_cancel₀ _ hp.ne'
    have hcp : s / p * p = s := div_mul_cancel₀ _ hp.ne'
    -- `p j ≤ R + s + κ (m + δ)` from `R' ≥ 0`
    have hpj : p * j ≤ R + s + κ * (m + δ) := by
      have := mul_le_mul_of_nonneg_left (by linarith : v - |cl| ≤ m + δ) hκ
      simp only [R'] at hR'; nlinarith
    have hp0 : p ≠ 0 := hp.ne'
    have e1 : am - m' - κ / p * δ = (p * j - (R + s + κ * (m + δ))) / p := by
      simp only [am, m', m]; field_simp; ring
    have h1 : am - m' ≤ κ / p * δ := by
      have : (p * j - (R + s + κ * (m + δ))) / p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
      linarith
    have e2 : ((1 - κ / p) * am - s / p) - a' - κ / p * (δ - (am - m')) = κ * (cl - |cl|) / p := by
      simp only [a', am, m', m, R', δ]; field_simp; ring
    have h2 : ((1 - κ / p) * am - s / p) - a' ≤ κ / p * (δ - (am - m')) := by
      have : κ * (cl - |cl|) / p ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hκ (by linarith)) hp.le
      linarith
    have key := step_ineq n rfl hr0 hr1 hc (by linarith : 0 ≤ δ) h1 h2
    simp only [climbSum] at hIH ⊢
    rw [max_eq_right hm.le]
    have hshape : (1 - 0) * e + v - cl = e + m + δ := by simp only [m, δ]; ring
    rw [hshape] at hIH
    linarith

/-- **Sufficiency: the greedy plan.** -/
theorem sufficient (hκ : 0 ≤ κ) (hp : 0 < p) (hs : 0 ≤ s) (hv : 0 ≤ v)
    {e R ρ : ℝ} (hρ : 0 ≤ ρ) (he : |e| ≤ X) (hR : 0 ≤ R)
    (hcond : ∀ n, e + max 0 (v - ρ) + climbSum κ s p R (v - ρ) n ≤ X) :
    (e, R, ρ) ∈ Kern (reconfSys 0 v X κ (κ * v + s) p) := by
  set S := reconfSys 0 v X κ (κ * v + s) p
  let C : Set (ℝ × ℝ × ℝ) := {x | 0 ≤ x.2.2 ∧ |x.1| ≤ X ∧ 0 ≤ x.2.1 ∧
    ∀ n, x.1 + max 0 (v - x.2.2) + climbSum κ s p x.2.1 (v - x.2.2) n ≤ X}
  suffices hD : Inv S (C ∪ Kern S) from ⟨_, hD, Or.inl ⟨hρ, he, hR, hcond⟩⟩
  refine ⟨?_, ?_⟩
  · rintro x (hx | hx)
    exacts [⟨hx.2.1, hx.2.2.1⟩, (kern_inv S).1 hx]
  rintro ⟨e, R, ρ⟩ (⟨hρ, he, hR, hcond⟩ | hx)
  rotate_left
  · obtain ⟨a, ha⟩ := (kern_inv S).2 _ hx
    exact ⟨a, fun w hw => Or.inr (ha w hw)⟩
  simp only at hρ he hR hcond
  rcases le_or_gt v ρ with hvρ | hvρ
  · obtain ⟨a, ha⟩ := (kern_inv S).2 _ (SlackKernel.hold hv hs he hR hvρ)
    exact ⟨a, fun w hw => Or.inr (ha w hw)⟩
  have hm : 0 < v - ρ := by linarith
  have h0 := hcond 0
  simp only [climbSum, range_zero, sum_empty, add_zero, max_eq_right hm.le] at h0
  have hc : CoupledEndogenous.clip ρ ρ = ρ := clip_of_mem hρ le_rfl
  by_cases hb : p * (v - ρ) ≤ R + κ * (v - ρ) + s
  · refine ⟨(ρ, ⟨v - ρ, hm.le⟩), fun _ _ => Or.inr ?_⟩
    show ((1 - 0) * e + v - CoupledEndogenous.clip ρ ρ,
      R + (κ * v + s) - κ * |CoupledEndogenous.clip ρ ρ| - p * (v - ρ), ρ + (v - ρ)) ∈ Kern S
    rw [hc, abs_of_nonneg hρ]
    refine SlackKernel.hold hv hs ?_ (by linarith) (by linarith)
    rw [abs_le]; constructor <;> linarith [neg_abs_le e]
  · push Not at hb
    have hj : 0 ≤ (R + κ * (v - ρ) + s) / p :=
      div_nonneg (by nlinarith [mul_nonneg hκ hm.le]) hp.le
    have hpj : p * ((R + κ * (v - ρ) + s) / p) = R + κ * (v - ρ) + s := mul_div_cancel₀ _ hp.ne'
    refine ⟨(ρ, ⟨(R + κ * (v - ρ) + s) / p, hj⟩), fun _ _ => Or.inl ?_⟩
    show 0 ≤ ρ + (R + κ * (v - ρ) + s) / p ∧
      |(1 - 0) * e + v - CoupledEndogenous.clip ρ ρ| ≤ X ∧
      0 ≤ R + (κ * v + s) - κ * |CoupledEndogenous.clip ρ ρ| - p * ((R + κ * (v - ρ) + s) / p) ∧
      ∀ n, ((1 - 0) * e + v - CoupledEndogenous.clip ρ ρ) +
        max 0 (v - (ρ + (R + κ * (v - ρ) + s) / p)) +
        climbSum κ s p (R + (κ * v + s) - κ * |CoupledEndogenous.clip ρ ρ| -
          p * ((R + κ * (v - ρ) + s) / p)) (v - (ρ + (R + κ * (v - ρ) + s) / p)) n ≤ X
    have hR0 : R + (κ * v + s) - κ * |CoupledEndogenous.clip ρ ρ| -
        p * ((R + κ * (v - ρ) + s) / p) = 0 := by
      rw [hc, abs_of_nonneg hρ, hpj]; ring
    have hm' : v - (ρ + (R + κ * (v - ρ) + s) / p) = (1 - κ / p) * (v - ρ) - (R + s) / p := by
      field_simp; ring
    have hpos : 0 < (1 - κ / p) * (v - ρ) - (R + s) / p := by
      rw [← hm']
      have : (R + κ * (v - ρ) + s) / p < v - ρ := by rw [div_lt_iff₀ hp]; linarith
      linarith
    rw [hR0, hm', hc]
    refine ⟨by linarith, ?_, le_rfl, fun n => ?_⟩
    · rw [abs_le]; constructor <;> linarith [neg_abs_le e]
    have hn := hcond (n + 1)
    simp only [climbSum] at hn ⊢
    rw [sum_range_succ', max_eq_right hm.le] at hn
    rw [max_eq_right hpos.le, zero_add]
    simp only [tl_shift] at *
    have h00 : max 0 (tl (1 - κ / p) (s / p) ((1 - κ / p) * (v - ρ) - (R + s) / p) 0) =
        (1 - κ / p) * (v - ρ) - (R + s) / p := max_eq_right hpos.le
    rw [h00] at hn
    linarith

/-- **Closed formula for the whole kernel (no decay, `κ ≤ p`).** -/
theorem formula_iff (hκ : 0 ≤ κ) (hκp : κ ≤ p) (hp : 0 < p) (hs : 0 ≤ s) (hv : 0 ≤ v)
    {e R ρ : ℝ} (hρ : 0 ≤ ρ) :
    (e, R, ρ) ∈ Kern (reconfSys 0 v X κ (κ * v + s) p) ↔
      |e| ≤ X ∧ 0 ≤ R ∧ ∀ n, e + max 0 (v - ρ) + climbSum κ s p R (v - ρ) n ≤ X :=
  ⟨fun h => ⟨((kern_inv _).1 h).1, ((kern_inv _).1 h).2,
      fun n => necessary hκ hκp hp hs n hρ h⟩,
    fun ⟨he, hR, hc⟩ => sufficient hκ hp hs hv hρ he hR hc⟩

/-- **Cheap capacity (`p ≤ κ`): one step buys it all.** -/
theorem cheap_iff (hκp : p ≤ κ) (hs : 0 ≤ s) {e R ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρv : ρ ≤ v) :
    (e, R, ρ) ∈ Kern (reconfSys 0 v X κ (κ * v + s) p) ↔ |e| ≤ X ∧ 0 ≤ R ∧ e + (v - ρ) ≤ X := by
  have hv : 0 ≤ v := hρ.trans hρv
  constructor
  · intro h
    obtain ⟨hK, a, ha⟩ := kern_sub_kernN _ 1 h
    have h1 : |(1 - 0) * e + v - CoupledEndogenous.clip ρ a.1| ≤ X := (ha () (Set.mem_univ _)).1
    have hc := clip_le (y := a.1) hρ
    exact ⟨hK.1, hK.2, by linarith [(abs_le.1 h1).2]⟩
  · rintro ⟨he, hR, hX⟩
    have hc : CoupledEndogenous.clip ρ ρ = ρ := clip_of_mem hρ le_rfl
    refine mem_of_step ⟨he, hR⟩ ⟨(ρ, ⟨v - ρ, by linarith⟩), fun _ _ => ?_⟩
    show ((1 - 0) * e + v - CoupledEndogenous.clip ρ ρ,
      R + (κ * v + s) - κ * |CoupledEndogenous.clip ρ ρ| - p * (v - ρ), ρ + (v - ρ)) ∈ _
    rw [hc, abs_of_nonneg hρ]
    refine SlackKernel.hold hv hs ?_ ?_ (by linarith)
    · rw [abs_le]; constructor <;> linarith [neg_abs_le e]
    · nlinarith [mul_le_mul_of_nonneg_right hκp (by linarith : (0 : ℝ) ≤ v - ρ)]

end OWRV.SlackFormula
