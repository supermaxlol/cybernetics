/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.SlackDecay

/-!
# Decay with positive slack: viability as headroom against a value function (C1)

Model `reconfSys η v X κ (κ d + s) p` with decay `0 ≤ η < 1`, drift `d = v − η X ≥ 0`, slack `s`.
Write the headroom `X − e`. One step with answer `c` changes it to `(1 − η)(X − e) − (d − c)`
(`headroom_step`): the headroom decays and loses the climb `d − c`.

This file reduces viability to a value function `U R ρ` (the least headroom a state with reserve `R`
and capacity `ρ` needs):

* `necessary_of_bellman` — if `U` satisfies the Bellman inequality
  `(1 − η) U R ρ ≤ (d − c) + U R' ρ'` for every move, is at most `(d − ρ)/(1 − η)` in the rich region
  (`p (d − ρ) ≤ R + s`) and at most `0` once `ρ ≥ d`, then every viable state has `U R ρ ≤ X − e`.
* `sufficient_of_policy` — if `U ≥ 0` and every state with `ρ < d` has a move with `0 ≤ c ≤ ρ` that
  achieves `(d − c) + U R' ρ' ≤ (1 − η) U R ρ`, then `|e| ≤ X`, `R ≥ 0` and `U R ρ ≤ X − e` give
  viability.

A closed formula for the kernel therefore amounts to an explicit `U` with both properties.
Numerically (scratch LP, 450 random cases) the optimal `U` is the cost of a deadline plan: spend
the whole reserve on capacity and climb only the minimum, unless more than `L*` steps would remain,
where `L*` depends only on `κ/p` and `η`; that is not formalised here. Statements about the model.
-/

namespace OWRV.DecayValue

open OWRV.RecursiveViability OWRV.KernelBridges OWRV.CapacityCost OWRV.SlackHover

variable {η v X κ s p : ℝ}

/-- **Headroom after one step.** -/
lemma headroom_step (e c : ℝ) :
    X - ((1 - η) * e + v - c) = (1 - η) * (X - e) - ((v - η * X) - c) := by ring

/-- Base of the induction: rich states and finished states. -/
lemma base (hκ : 0 ≤ κ) (hη0 : 0 ≤ η) (hη1 : η < 1) (hs : 0 ≤ s) (U : ℝ → ℝ → ℝ)
    (hbase : ∀ R ρ, 0 ≤ R → 0 ≤ ρ → ρ < v - η * X → p * (v - η * X - ρ) ≤ R + s →
      (1 - η) * U R ρ ≤ v - η * X - ρ)
    (hdone : ∀ R ρ, 0 ≤ R → v - η * X ≤ ρ → U R ρ ≤ 0)
    {e R ρ : ℝ} (hρ : 0 ≤ ρ) (h : (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X) + s) p))
    (hD : p * (v - η * X - ρ) ≤ R + s) : U R ρ ≤ X - e := by
  have hK := (kern_inv _).1 h
  have hR : 0 ≤ R := hK.2
  have he : e ≤ X := (le_abs_self e).trans hK.1
  rcases le_or_gt (v - η * X) ρ with hd | hd
  · linarith [hdone R ρ hR hd]
  have hr := ((SlackDecay.rich_iff hκ hη0 hη1.le hs hρ hd.le hD).1 h).2.2
  have hb := hbase R ρ hR hρ hd hD
  have h1 : 0 < 1 - η := by linarith
  have : (1 - η) * U R ρ ≤ (1 - η) * (X - e) := by nlinarith
  exact le_of_mul_le_mul_left this h1

/-- **Necessity from a Bellman inequality.** -/
theorem necessary_of_bellman (hκ : 0 ≤ κ) (hη0 : 0 ≤ η) (hη1 : η < 1) (hs : 0 ≤ s) (hp : 0 ≤ p)
    (U : ℝ → ℝ → ℝ)
    (hbase : ∀ R ρ, 0 ≤ R → 0 ≤ ρ → ρ < v - η * X → p * (v - η * X - ρ) ≤ R + s →
      (1 - η) * U R ρ ≤ v - η * X - ρ)
    (hdone : ∀ R ρ, 0 ≤ R → v - η * X ≤ ρ → U R ρ ≤ 0)
    (hbell : ∀ R ρ c j, 0 ≤ R → 0 ≤ ρ → ρ < v - η * X → |c| ≤ ρ → 0 ≤ j →
      0 ≤ R + (κ * (v - η * X) + s) - κ * |c| - p * j →
      (1 - η) * U R ρ ≤ (v - η * X - c) + U (R + (κ * (v - η * X) + s) - κ * |c| - p * j) (ρ + j))
    (n : ℕ) : ∀ {e R ρ : ℝ}, 0 ≤ ρ →
      (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X) + s) p) →
      p * (v - η * X - ρ) ≤ R + (n + 1) * s → U R ρ ≤ X - e := by
  induction n with
  | zero =>
    intro e R ρ hρ h hD
    exact base hκ hη0 hη1 hs U hbase hdone hρ h (by simpa using hD)
  | succ n ih =>
    intro e R ρ hρ h hD
    by_cases hr : p * (v - η * X - ρ) ≤ R + s
    · exact base hκ hη0 hη1 hs U hbase hdone hρ h hr
    push Not at hr
    have hK := (kern_inv _).1 h
    have hR : 0 ≤ R := hK.2
    have hd : ρ < v - η * X := by
      by_contra hc; push Not at hc
      have : p * (v - η * X - ρ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp (by linarith)
      linarith
    obtain ⟨a, ha⟩ := (kern_inv _).2 _ h
    have hk' := ha () (Set.mem_univ _)
    set c := CoupledEndogenous.clip ρ a.1 with hc_def
    have hca : |c| ≤ ρ := CoupledEndogenous.clip_abs hρ
    have hK' := (kern_inv _).1 hk'
    change |(1 - η) * e + v - c| ≤ X ∧
      0 ≤ R + (κ * (v - η * X) + s) - κ * |c| - p * a.2.1 at hK'
    have hj : 0 ≤ a.2.1 := a.2.2
    have hD' : p * (v - η * X - (ρ + a.2.1)) ≤
        (R + (κ * (v - η * X) + s) - κ * |c| - p * a.2.1) + (n + 1) * s := by
      have : κ * |c| ≤ κ * (v - η * X) := mul_le_mul_of_nonneg_left (by linarith) hκ
      push_cast at hD
      nlinarith
    have hIH := ih (e := (1 - η) * e + v - c) (by linarith) hk' hD'
    have hb := hbell R ρ c a.2.1 hR hρ hd hca hj hK'.2
    have h1 : 0 < 1 - η := by linarith
    have : (1 - η) * U R ρ ≤ (1 - η) * (X - e) := by
      have := headroom_step (η := η) (v := v) (X := X) e c
      linarith
    exact le_of_mul_le_mul_left this h1

/-- **Necessity, at the natural horizon.** -/
theorem viable_le (hκ : 0 ≤ κ) (hη0 : 0 ≤ η) (hη1 : η < 1) (hs : 0 < s) (hp : 0 ≤ p)
    (U : ℝ → ℝ → ℝ)
    (hbase : ∀ R ρ, 0 ≤ R → 0 ≤ ρ → ρ < v - η * X → p * (v - η * X - ρ) ≤ R + s →
      (1 - η) * U R ρ ≤ v - η * X - ρ)
    (hdone : ∀ R ρ, 0 ≤ R → v - η * X ≤ ρ → U R ρ ≤ 0)
    (hbell : ∀ R ρ c j, 0 ≤ R → 0 ≤ ρ → ρ < v - η * X → |c| ≤ ρ → 0 ≤ j →
      0 ≤ R + (κ * (v - η * X) + s) - κ * |c| - p * j →
      (1 - η) * U R ρ ≤ (v - η * X - c) + U (R + (κ * (v - η * X) + s) - κ * |c| - p * j) (ρ + j))
    {e R ρ : ℝ} (hρ : 0 ≤ ρ) (h : (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X) + s) p)) :
    U R ρ ≤ X - e := by
  have hR : 0 ≤ R := ((kern_inv _).1 h).2
  refine necessary_of_bellman hκ hη0 hη1 hs.le hp U hbase hdone hbell ⌈p * (v - η * X - ρ) / s⌉₊ hρ h ?_
  have h1 := Nat.le_ceil (p * (v - η * X - ρ) / s)
  have h2 : p * (v - η * X - ρ) / s * s = p * (v - η * X - ρ) := div_mul_cancel₀ _ hs.ne'
  nlinarith

/-- **Sufficiency from a policy.** -/
theorem sufficient_of_policy (hη0 : 0 ≤ η) (hη1 : η < 1) (hd0 : 0 ≤ v - η * X) (hs : 0 ≤ s)
    (U : ℝ → ℝ → ℝ) (hU0 : ∀ R ρ, 0 ≤ U R ρ)
    (hpol : ∀ R ρ, 0 ≤ R → 0 ≤ ρ → ρ < v - η * X → ∃ c j, 0 ≤ c ∧ c ≤ ρ ∧ 0 ≤ j ∧
      0 ≤ R + (κ * (v - η * X) + s) - κ * c - p * j ∧
      (v - η * X - c) + U (R + (κ * (v - η * X) + s) - κ * c - p * j) (ρ + j) ≤ (1 - η) * U R ρ)
    {e R ρ : ℝ} (he : |e| ≤ X) (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (hU : U R ρ ≤ X - e) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X) + s) p) := by
  set S := reconfSys η v X κ (κ * (v - η * X) + s) p
  let C : Set (ℝ × ℝ × ℝ) := {t | |t.1| ≤ X ∧ 0 ≤ t.2.1 ∧ 0 ≤ t.2.2 ∧ U t.2.1 t.2.2 ≤ X - t.1}
  suffices hI : Inv S (C ∪ Kern S) from ⟨_, hI, Or.inl ⟨he, hR, hρ, hU⟩⟩
  refine ⟨?_, ?_⟩
  · rintro t (ht | ht)
    exacts [⟨ht.1, ht.2.1⟩, (kern_inv S).1 ht]
  rintro ⟨e, R, ρ⟩ (⟨he, hR, hρ, hU⟩ | hx)
  rotate_left
  · obtain ⟨a, ha⟩ := (kern_inv S).2 _ hx
    exact ⟨a, fun w hw => Or.inr (ha w hw)⟩
  simp only at he hR hρ hU
  rcases le_or_gt (v - η * X) ρ with hd | hd
  · obtain ⟨a, ha⟩ := (kern_inv S).2 _ (SlackDecay.hold_all hη0 hη1.le hd0 hs he hR hd)
    exact ⟨a, fun w hw => Or.inr (ha w hw)⟩
  obtain ⟨c, j, hc0, hcρ, hj, hR', hstep⟩ := hpol R ρ hR hρ hd
  have hcl : CoupledEndogenous.clip ρ c = c := clip_of_mem hc0 hcρ
  refine ⟨(c, ⟨j, hj⟩), fun _ _ => Or.inl ?_⟩
  show |(1 - η) * e + v - CoupledEndogenous.clip ρ c| ≤ X ∧
    0 ≤ R + (κ * (v - η * X) + s) - κ * |CoupledEndogenous.clip ρ c| - p * j ∧ 0 ≤ ρ + j ∧
    U (R + (κ * (v - η * X) + s) - κ * |CoupledEndogenous.clip ρ c| - p * j) (ρ + j) ≤
      X - ((1 - η) * e + v - CoupledEndogenous.clip ρ c)
  rw [hcl, abs_of_nonneg hc0]
  have hU' := hU0 (R + (κ * (v - η * X) + s) - κ * c - p * j) (ρ + j)
  have h1 : 0 ≤ 1 - η := by linarith
  have hhead := headroom_step (η := η) (v := v) (X := X) e c
  have hmul : (1 - η) * U R ρ ≤ (1 - η) * (X - e) := mul_le_mul_of_nonneg_left hU h1
  have hlow : -X ≤ e := (abs_le.1 he).1
  refine ⟨abs_le.2 ⟨?_, by linarith⟩, hR', by linarith, by linarith⟩
  nlinarith

/-- **Cheap capacity under decay.** When a unit of capacity costs no more than the reserve it saves
(`p ≤ κ`), the kernel is given by one inequality: the decayed error plus the missing capacity must
fit, `(1 − η) e + v − ρ ≤ X`. Sufficiency goes through `sufficient_of_policy` with
`U R ρ = max 0 (d − ρ) / (1 − η)`: answer fully and buy all the missing capacity at once. -/
theorem cheap_iff {e R ρ : ℝ} (hκp : p ≤ κ) (hη0 : 0 ≤ η) (hη1 : η < 1) (hs : 0 ≤ s)
    (hρ : 0 ≤ ρ) (hρd : ρ ≤ v - η * X) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X) + s) p) ↔
      |e| ≤ X ∧ 0 ≤ R ∧ (1 - η) * e + v - ρ ≤ X := by
  have h1 : 0 < 1 - η := by linarith
  constructor
  · intro h
    have hK := (kern_inv _).1 h
    obtain ⟨a, ha⟩ := (kern_inv _).2 _ h
    have hK' := ((kern_inv _).1 (ha () (Set.mem_univ _))).1
    change |(1 - η) * e + v - CoupledEndogenous.clip ρ a.1| ≤ X at hK'
    have hc := clip_le (y := a.1) hρ
    exact ⟨hK.1, hK.2, by linarith [le_abs_self ((1 - η) * e + v - CoupledEndogenous.clip ρ a.1)]⟩
  · rintro ⟨he, hR, hx⟩
    refine sufficient_of_policy hη0 hη1 (hρ.trans hρd) hs (fun _ ρ => max 0 (v - η * X - ρ) / (1 - η))
      (fun _ _ => div_nonneg (le_max_left _ _) h1.le) ?_ he hR hρ ?_
    · intro R ρ hR hρ hd
      refine ⟨ρ, v - η * X - ρ, hρ, le_rfl, by linarith, by nlinarith, ?_⟩
      simp only [add_sub_cancel, sub_self, max_self, zero_div, add_zero]
      rw [max_eq_right (by linarith), mul_div_cancel₀ _ h1.ne']
    · show max 0 (v - η * X - ρ) / (1 - η) ≤ X - e
      rw [max_eq_right (by linarith), div_le_iff₀ h1]
      linarith

/-! ## A dual family of lower bounds

Weights `μ i` with `0 ≤ μ i ≤ λ^(i+1)` (`λ = 1/(1 − η)`) give a lower bound on the headroom of every
viable state: `gain − d · pen ≤ X − e` (`dual_bound`). Here `b k` is the capacity shortfall that the
reserve available before step `k` cannot cover, and `pen` charges the weights that over-reward
climbing beyond the drift. It is the dual of the linear programme of the climbs; numerically (scratch
LP, 200 random cases) the best weights recover the exact threshold. -/

/-- Shortfall left before step `k` when everything available has been spent on capacity. -/
noncomputable def b (s p x R : ℝ) (k : ℕ) : ℝ := if k = 0 then x else x - (R + k * s) / p

/-- Weighted shortfalls. -/
noncomputable def gain (s p x R : ℝ) (μ : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, μ k * b s p x R k

/-- Penalty for steps whose weights exceed `l^(i+1)` once later reserve gains are counted. -/
noncomputable def pen (r l : ℝ) (μ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, max 0 (μ i + r * ∑ k ∈ Finset.range n with i < k, μ k - l ^ (i + 1))

lemma tail_succ (μ : ℕ → ℝ) (i n : ℕ) :
    ∑ k ∈ Finset.range (n + 1) with i + 1 < k, μ k = ∑ k ∈ Finset.range n with i < k, μ (k + 1) := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ']; simp

lemma tail_zero (μ : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1) with 0 < k, μ k = ∑ k ∈ Finset.range n, μ (k + 1) := by
  rw [Finset.sum_filter, Finset.sum_range_succ']; simp

lemma pen_succ (r l : ℝ) (μ : ℕ → ℝ) (n : ℕ) (hl0 : 0 ≤ l) {η : ℝ} (hl : l * (1 - η) = 1) :
    pen r l μ (n + 1) = max 0 (μ 0 + r * ∑ k ∈ Finset.range n, μ (k + 1) - l) +
      l * pen r l (fun k => (1 - η) * μ (k + 1)) n := by
  unfold pen
  rw [Finset.sum_range_succ', add_comm, tail_zero, pow_one]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tail_succ, mul_max_of_nonneg _ _ hl0, mul_zero, ← Finset.mul_sum]
  congr 1
  rw [pow_succ]; linear_combination
    -(μ (i + 1) + r * ∑ k ∈ Finset.range n with i < k, μ (k + 1)) * hl

lemma b_nonpos {s p x R : ℝ} (hs : 0 ≤ s) (hp : 0 < p) (hx : x ≤ 0) (hR : 0 ≤ R) (k : ℕ) :
    b s p x R k ≤ 0 := by
  unfold b; split_ifs
  · exact hx
  · have : 0 ≤ (R + k * s) / p := div_nonneg (by positivity) hp.le
    linarith

lemma b_shift {s p κ x j R g : ℝ} (hp : 0 < p) (hR' : 0 ≤ R + s + κ * g - p * j) (k : ℕ) :
    b s p x R (k + 1) - κ / p * g ≤ b s p (x - j) (R + s + κ * g - p * j) k := by
  unfold b
  rcases k with _ | k
  · simp only [ite_true, Nat.cast_one, Nat.zero_add, one_ne_zero, ite_false]
    have : (R + 1 * s) / p + κ / p * g - j = (R + s + κ * g - p * j) / p := by
      field_simp
    have := div_nonneg hR' hp.le
    linarith
  · simp only [Nat.succ_ne_zero, ite_false]
    have : (R + ((k + 1 + 1 : ℕ) : ℝ) * s) / p + κ / p * g =
        j + (R + s + κ * g - p * j + ((k + 1 : ℕ) : ℝ) * s) / p := by
      push_cast; field_simp; ring
    linarith

/-- The one-step inequality behind `dual_bound`. -/
lemma step_dual {μ0 T r l x z g d : ℝ} (hμ0 : 0 ≤ μ0) (hμl : μ0 ≤ l) (hT : 0 ≤ T) (hr : 0 ≤ r)
    (hd : 0 ≤ d) (hxz : x ≤ z) (hz : 0 ≤ z) (hgz : g ≤ z) (hgd : g ≤ d) :
    μ0 * x + r * T * g - d * max 0 (μ0 + r * T - l) ≤ l * z := by
  have hrT : 0 ≤ r * T := mul_nonneg hr hT
  have h1 : μ0 * x ≤ μ0 * z := mul_le_mul_of_nonneg_left hxz hμ0
  rcases le_total z d with hzd | hzd
  · have h2 : r * T * g ≤ r * T * z := mul_le_mul_of_nonneg_left hgz hrT
    rcases le_total (μ0 + r * T) l with ha | ha
    · rw [max_eq_left (by linarith)]
      nlinarith
    · rw [max_eq_right (by linarith)]
      nlinarith
  · have h2 : r * T * g ≤ r * T * d := mul_le_mul_of_nonneg_left hgd hrT
    have h3 : d * (μ0 + r * T - l) ≤ d * max 0 (μ0 + r * T - l) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hd
    nlinarith

/-- **The dual bound.** For weights `0 ≤ μ i ≤ (1/(1 − η))^(i+1)`, every viable state satisfies
`gain − d · pen ≤ X − e`, where `gain` weighs the shortfalls the reserve cannot cover in time. -/
theorem dual_bound (hκ : 0 ≤ κ) (hp : 0 < p) (hs : 0 ≤ s) (hη1 : η < 1) (hd : 0 ≤ v - η * X)
    (n : ℕ) : ∀ μ : ℕ → ℝ, (∀ i < n, 0 ≤ μ i ∧ μ i ≤ (1 - η)⁻¹ ^ (i + 1)) →
      ∀ {e R ρ : ℝ}, 0 ≤ ρ → (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X) + s) p) →
      gain s p (v - η * X - ρ) R μ n - (v - η * X) * pen (κ / p) (1 - η)⁻¹ μ n ≤ X - e := by
  have h1 : 0 < 1 - η := by linarith
  set l := (1 - η)⁻¹ with hl_def
  have hl0 : 0 < l := inv_pos.2 h1
  have hl : l * (1 - η) = 1 := inv_mul_cancel₀ h1.ne'
  induction n with
  | zero =>
    intro μ _ e R ρ _ h
    have := ((kern_inv _).1 h).1
    simp only [gain, pen, Finset.range_zero, Finset.sum_empty]
    linarith [le_abs_self e]
  | succ n ih =>
    intro μ hμ e R ρ hρ h
    have hK := (kern_inv _).1 h
    have hR : 0 ≤ R := hK.2
    have he : e ≤ X := (le_abs_self e).trans hK.1
    have hpen0 : 0 ≤ pen (κ / p) l μ (n + 1) :=
      Finset.sum_nonneg fun _ _ => le_max_left _ _
    rcases le_or_gt (v - η * X) ρ with hdρ | hdρ
    · have : gain s p (v - η * X - ρ) R μ (n + 1) ≤ 0 :=
        Finset.sum_nonpos fun k hk => mul_nonpos_of_nonneg_of_nonpos
          (hμ k (Finset.mem_range.1 hk)).1 (b_nonpos hs hp (by linarith) hR k)
      nlinarith
    obtain ⟨a, ha⟩ := (kern_inv _).2 _ h
    have hk' := ha () (Set.mem_univ _)
    set c := CoupledEndogenous.clip ρ a.1 with hc_def
    set j := a.2.1 with hj_def
    have hj : 0 ≤ j := a.2.2
    have hca : |c| ≤ ρ := CoupledEndogenous.clip_abs hρ
    have hK' := (kern_inv _).1 hk'
    change |(1 - η) * e + v - c| ≤ X ∧
      0 ≤ R + (κ * (v - η * X) + s) - κ * |c| - p * j at hK'
    set g := v - η * X - |c| with hg_def
    have hR'eq : R + (κ * (v - η * X) + s) - κ * |c| - p * j = R + s + κ * g - p * j := by ring
    have hR' : 0 ≤ R + s + κ * g - p * j := hR'eq ▸ hK'.2
    set μ' : ℕ → ℝ := fun k => (1 - η) * μ (k + 1) with hμ'_def
    have hμ' : ∀ i < n, 0 ≤ μ' i ∧ μ' i ≤ l ^ (i + 1) := by
      intro i hi
      obtain ⟨h0, h1'⟩ := hμ (i + 1) (by omega)
      refine ⟨mul_nonneg h1.le h0, ?_⟩
      calc (1 - η) * μ (i + 1) ≤ (1 - η) * l ^ (i + 1 + 1) := mul_le_mul_of_nonneg_left h1' h1.le
        _ = l ^ (i + 1) := by rw [pow_succ]; linear_combination l ^ (i + 1) * hl
    have IH := ih μ' hμ' (by linarith : 0 ≤ ρ + j) hk'
    -- rewrite the successor sums
    set T := ∑ k ∈ Finset.range n, μ (k + 1) with hT_def
    have hT : 0 ≤ T := Finset.sum_nonneg fun k hk =>
      (hμ (k + 1) (by have := Finset.mem_range.1 hk; omega)).1
    have hpen := pen_succ (κ / p) l μ n hl0.le hl
    have hgain : gain s p (v - η * X - ρ) R μ (n + 1) =
        μ 0 * (v - η * X - ρ) + ∑ k ∈ Finset.range n, μ (k + 1) * b s p (v - η * X - ρ) R (k + 1) := by
      unfold gain; rw [Finset.sum_range_succ', add_comm]; simp [b]
    have hgain' : ∑ k ∈ Finset.range n, μ (k + 1) * b s p (v - η * X - ρ) R (k + 1) - κ / p * g * T ≤
        l * gain s p (v - η * X - (ρ + j)) (R + (κ * (v - η * X) + s) - κ * |c| - p * j) μ' n := by
      unfold gain
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      have hμk := (hμ (k + 1) (by have := Finset.mem_range.1 hk; omega)).1
      have hb := b_shift (s := s) (x := v - η * X - ρ) (j := j) (R := R) hp hR' k
      rw [hR'eq, show v - η * X - (ρ + j) = v - η * X - ρ - j by ring]
      have : l * (μ' k * b s p (v - η * X - ρ - j) (R + s + κ * g - p * j) k) =
          μ (k + 1) * b s p (v - η * X - ρ - j) (R + s + κ * g - p * j) k := by
        simp only [hμ'_def]; linear_combination
          (μ (k + 1) * b s p (v - η * X - ρ - j) (R + s + κ * g - p * j) k) * hl
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hb hμk]
    have hstep := step_dual (μ0 := μ 0) (T := T) (r := κ / p) (l := l) (x := v - η * X - ρ)
      (z := v - η * X - c) (g := g) (d := v - η * X) (hμ 0 (by omega)).1
      (by simpa using (hμ 0 (by omega)).2) hT (div_nonneg hκ hp.le) hd
      (by linarith [le_abs_self c]) (by linarith [le_abs_self c])
      (by linarith [le_abs_self c]) (by linarith [abs_nonneg c])
    have hmul := mul_le_mul_of_nonneg_left IH hl0.le
    have hhead : l * (X - ((1 - η) * e + v - c)) = (X - e) - l * (v - η * X - c) := by
      rw [headroom_step]; linear_combination (X - e) * hl
    rw [hgain, hpen]
    have : κ / p * T * g = κ / p * g * T := by ring
    nlinarith

/-! ## Sufficiency from an explicit plan

An open-loop plan answers `c k` and buys `j k` at step `k`. If it never answers above the drift,
keeps the reserve nonnegative, reaches capacity `d` after `n` steps, and its weighted climbs fit the
headroom, the start is viable (`plan_sufficient`). Matched with `dual_bound`, a plan whose cost
equals a dual bound pins the kernel down exactly (`exact_of_match`). -/

/-- **A feasible plan gives viability.** -/
theorem plan_sufficient (hη0 : 0 ≤ η) (hη1 : η < 1) (hd0 : 0 ≤ v - η * X) (hs : 0 ≤ s) (n : ℕ) :
    ∀ (c j : ℕ → ℝ) {e R ρ : ℝ}, |e| ≤ X → 0 ≤ R → 0 ≤ ρ →
      (∀ k < n, 0 ≤ c k ∧ c k ≤ ρ + ∑ i ∈ Finset.range k, j i ∧ c k ≤ v - η * X ∧ 0 ≤ j k ∧
        0 ≤ R + (k + 1) * (κ * (v - η * X) + s) - κ * ∑ i ∈ Finset.range (k + 1), c i -
          p * ∑ i ∈ Finset.range (k + 1), j i) →
      v - η * X ≤ ρ + ∑ i ∈ Finset.range n, j i →
      ∑ k ∈ Finset.range n, (1 - η)⁻¹ ^ (k + 1) * (v - η * X - c k) ≤ X - e →
      (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X) + s) p) := by
  have h1 : 0 < 1 - η := by linarith
  set l := (1 - η)⁻¹ with hl_def
  have hl0 : 0 < l := inv_pos.2 h1
  have hl : (1 - η) * l = 1 := mul_inv_cancel₀ h1.ne'
  induction n with
  | zero =>
    intro c j e R ρ he hR _ _ hfin _
    simp only [Finset.range_zero, Finset.sum_empty, add_zero] at hfin
    exact SlackDecay.hold_all hη0 hη1.le hd0 hs he hR hfin
  | succ n ih =>
    intro c j e R ρ he hR hρ hplan hfin hcost
    obtain ⟨hc0, hcρ, hcd, hj0, hR1⟩ := hplan 0 (by omega)
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, Finset.sum_range_one,
      CharP.cast_eq_zero, zero_add, one_mul] at hcρ hR1
    have hsj : ∀ m, ∑ i ∈ Finset.range (m + 1), j i = ∑ i ∈ Finset.range m, j (i + 1) + j 0 :=
      fun m => Finset.sum_range_succ' _ _
    have hsc : ∀ m, ∑ i ∈ Finset.range (m + 1), c i = ∑ i ∈ Finset.range m, c (i + 1) + c 0 :=
      fun m => Finset.sum_range_succ' _ _
    -- the rest of the plan, after one step
    have hrest : ∑ k ∈ Finset.range n, l ^ (k + 1) * (v - η * X - c (k + 1)) ≤
        X - ((1 - η) * e + v - c 0) := by
      rw [Finset.sum_range_succ'] at hcost
      have hsplit : ∑ k ∈ Finset.range n, l ^ (k + 1 + 1) * (v - η * X - c (k + 1)) =
          l * ∑ k ∈ Finset.range n, l ^ (k + 1) * (v - η * X - c (k + 1)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
      rw [hsplit] at hcost
      have := mul_le_mul_of_nonneg_left hcost h1.le
      rw [headroom_step]
      have e2 : (1 - η) * (l * ∑ k ∈ Finset.range n, l ^ (k + 1) * (v - η * X - c (k + 1)) +
          l ^ (0 + 1) * (v - η * X - c 0)) =
          ∑ k ∈ Finset.range n, l ^ (k + 1) * (v - η * X - c (k + 1)) + (v - η * X - c 0) := by
        rw [pow_one]; linear_combination
          (∑ k ∈ Finset.range n, l ^ (k + 1) * (v - η * X - c (k + 1)) + (v - η * X - c 0)) * hl
      linarith
    have hrest0 : 0 ≤ ∑ k ∈ Finset.range n, l ^ (k + 1) * (v - η * X - c (k + 1)) :=
      Finset.sum_nonneg fun k hk => mul_nonneg (pow_nonneg hl0.le _)
        (by linarith [(hplan (k + 1) (by have := Finset.mem_range.1 hk; omega)).2.2.1])
    have hX : 0 ≤ X := (abs_nonneg e).trans he
    have he' : |(1 - η) * e + v - c 0| ≤ X := by
      have hlow := (abs_le.1 he).1
      refine abs_le.2 ⟨?_, by linarith⟩
      nlinarith
    have hnext : ((1 - η) * e + v - c 0, R + (κ * (v - η * X) + s) - κ * c 0 - p * j 0, ρ + j 0) ∈
        Kern (reconfSys η v X κ (κ * (v - η * X) + s) p) := by
      refine ih (fun k => c (k + 1)) (fun k => j (k + 1)) he' (by linarith) (by linarith)
        ?_ ?_ hrest
      · intro k hk
        obtain ⟨a1, a2, a3, a4, a5⟩ := hplan (k + 1) (by omega)
        refine ⟨a1, ?_, a3, a4, ?_⟩
        · rw [hsj] at a2; linarith
        · rw [hsj (k + 1), hsc (k + 1)] at a5; push_cast at a5 ⊢; linarith
      · rw [hsj] at hfin; linarith
    refine mem_of_step ⟨he, hR⟩ ⟨(c 0, ⟨j 0, hj0⟩), fun _ _ => ?_⟩
    have hcl : CoupledEndogenous.clip ρ (c 0) = c 0 := clip_of_mem hc0 hcρ
    show ((1 - η) * e + v - CoupledEndogenous.clip ρ (c 0),
      R + (κ * (v - η * X) + s) - κ * |CoupledEndogenous.clip ρ (c 0)| - p * j 0, ρ + j 0) ∈ _
    rw [hcl, abs_of_nonneg hc0]
    exact hnext

/-- **Exactness from a matched pair.** If a feasible plan's weighted climbs equal a dual bound,
that common value is the exact headroom threshold at this reserve and capacity. -/
theorem exact_of_match (hκ : 0 ≤ κ) (hp : 0 < p) (hs : 0 ≤ s) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hd : 0 ≤ v - η * X) {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (n m : ℕ) (c j μ : ℕ → ℝ)
    (hμ : ∀ i < m, 0 ≤ μ i ∧ μ i ≤ (1 - η)⁻¹ ^ (i + 1))
    (hplan : ∀ k < n, 0 ≤ c k ∧ c k ≤ ρ + ∑ i ∈ Finset.range k, j i ∧ c k ≤ v - η * X ∧ 0 ≤ j k ∧
        0 ≤ R + (k + 1) * (κ * (v - η * X) + s) - κ * ∑ i ∈ Finset.range (k + 1), c i -
          p * ∑ i ∈ Finset.range (k + 1), j i)
    (hfin : v - η * X ≤ ρ + ∑ i ∈ Finset.range n, j i)
    (hmatch : ∑ k ∈ Finset.range n, (1 - η)⁻¹ ^ (k + 1) * (v - η * X - c k) =
      gain s p (v - η * X - ρ) R μ m - (v - η * X) * pen (κ / p) (1 - η)⁻¹ μ m)
    (e : ℝ) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X) + s) p) ↔
      |e| ≤ X ∧ ∑ k ∈ Finset.range n, (1 - η)⁻¹ ^ (k + 1) * (v - η * X - c k) ≤ X - e := by
  constructor
  · intro h
    exact ⟨((kern_inv _).1 h).1, hmatch ▸ dual_bound hκ hp hs hη1 hd m μ hμ hρ h⟩
  · rintro ⟨he, hc⟩
    exact plan_sufficient hη0 hη1 hd hs n c j he hR hρ hplan hfin hc

/-! ## The greedy regime

Greedy plan: answer fully and spend the whole reserve on capacity each step. The shortfall
`w k = d − ρ k` then follows `w (k+1) = (1 − κ/p) w k − s/p` (minus `R/p` at the first step), as in
the η = 0 formula. When it closes the gap in `N` steps and `φ(N − 1) ≥ 0`, with
`φ(L) = 1 − (κ/p) λ Σ_{t<L} ((1 − κ/p) λ)^t` and `λ = 1/(1 − η)`, the greedy cost is the exact
threshold (`greedy_exact`). `φ` depends only on `κ/p` and `η`. Numerically (scratch LP, 368 random
cases in this regime) there is no mismatch. Outside the regime greedy can fail (`DecayGreedy`). -/

/-- Greedy shortfall. -/
noncomputable def gw (q c Rp x0 : ℝ) : ℕ → ℝ
  | 0 => x0
  | k + 1 => q * gw q c Rp x0 k - c - if k = 0 then Rp else 0

/-- Tail sums for the weights. -/
noncomputable def T (q l : ℝ) (M i : ℕ) : ℝ := ∑ t ∈ Finset.range M, q ^ t * l ^ (i + t + 1)

/-- The weights that certify greedy. -/
noncomputable def mu (r l : ℝ) (N i : ℕ) : ℝ := l ^ (i + 1) - r * T (1 - r) l (N - (i + 1)) (i + 1)

lemma gw_tel {κ s p R x0 : ℝ} (hp : p ≠ 0) (k : ℕ) :
    p * (x0 - gw (1 - κ / p) (s / p) (R / p) x0 (k + 1)) =
      R + (k + 1) * s + κ * ∑ i ∈ Finset.range (k + 1), gw (1 - κ / p) (s / p) (R / p) x0 i := by
  induction k with
  | zero => simp [gw]; field_simp; ring
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have : gw (1 - κ / p) (s / p) (R / p) x0 (k + 1 + 1) =
        (1 - κ / p) * gw (1 - κ / p) (s / p) (R / p) x0 (k + 1) - s / p := by simp [gw]
    rw [this]; push_cast
    have e : p * (x0 - ((1 - κ / p) * gw (1 - κ / p) (s / p) (R / p) x0 (k + 1) - s / p)) =
        p * (x0 - gw (1 - κ / p) (s / p) (R / p) x0 (k + 1)) +
          κ * gw (1 - κ / p) (s / p) (R / p) x0 (k + 1) + s := by field_simp; ring
    rw [e, ih]; ring

lemma b_gw {κ s p R x0 : ℝ} (hp : p ≠ 0) (k : ℕ) :
    b s p x0 R k = gw (1 - κ / p) (s / p) (R / p) x0 k +
      κ / p * ∑ i ∈ Finset.range k, gw (1 - κ / p) (s / p) (R / p) x0 i := by
  rcases k with _ | k
  · simp [b, gw]
  · have h := gw_tel (κ := κ) (s := s) (R := R) (x0 := x0) hp k
    simp only [b, Nat.succ_ne_zero, ite_false]
    push_cast
    generalize gw (1 - κ / p) (s / p) (R / p) x0 (k + 1) = G at h ⊢
    generalize ∑ i ∈ Finset.range (k + 1), gw (1 - κ / p) (s / p) (R / p) x0 i = S at h ⊢
    field_simp
    linarith

lemma T_succ (q l : ℝ) (M a : ℕ) : T q l (M + 1) a = l ^ (a + 1) + q * T q l M (a + 1) := by
  unfold T; rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [show a + (t + 1) + 1 = a + 1 + t + 1 by ring]; ring

lemma mu_Ico (r l : ℝ) (N : ℕ) : ∀ M a, a + M = N →
    ∑ k ∈ Finset.Ico a N, mu r l N k = T (1 - r) l M a := by
  intro M
  induction M with
  | zero => intro a h; subst h; simp [T]
  | succ M ih =>
    intro a h
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), ih (a + 1) (by omega), T_succ]
    unfold mu
    rw [show N - (a + 1) = M by omega]
    ring

lemma filter_lt (i N : ℕ) : (Finset.range N).filter (fun k => i < k) = Finset.Ico (i + 1) N := by
  ext k; simp [Finset.mem_Ico]; omega

lemma mu_prop (r l : ℝ) {N i : ℕ} (hi : i < N) :
    mu r l N i + r * ∑ k ∈ Finset.range N with i < k, mu r l N k = l ^ (i + 1) := by
  rw [filter_lt, mu_Ico r l N (N - (i + 1)) (i + 1) (by omega)]
  unfold mu; ring

lemma T_eq (q l : ℝ) (M i : ℕ) :
    T q l M i = l ^ (i + 1) * ∑ t ∈ Finset.range M, (q * l) ^ t := by
  unfold T; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_pow, pow_add, pow_add]; ring

lemma mu_bounds {r l : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hl : 0 < l) {N i : ℕ} (hi : i < N)
    (hφ : r * l * ∑ t ∈ Finset.range (N - 1), ((1 - r) * l) ^ t ≤ 1) :
    0 ≤ mu r l N i ∧ mu r l N i ≤ l ^ (i + 1) := by
  have hS : ∀ M, 0 ≤ ∑ t ∈ Finset.range M, ((1 - r) * l) ^ t := fun M =>
    Finset.sum_nonneg fun t _ => pow_nonneg (mul_nonneg (by linarith) hl.le) t
  have hli : 0 < l ^ (i + 1) := pow_pos hl _
  unfold mu; rw [T_eq, pow_succ l (i + 1)]
  set S := ∑ t ∈ Finset.range (N - (i + 1)), ((1 - r) * l) ^ t
  have hS0 : 0 ≤ S := hS _
  constructor
  · have hmono : ∑ t ∈ Finset.range (N - (i + 1)), ((1 - r) * l) ^ t ≤
        ∑ t ∈ Finset.range (N - 1), ((1 - r) * l) ^ t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun t _ _ => pow_nonneg (mul_nonneg (by linarith) hl.le) t
    have hS1 : r * l * S ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hmono (mul_nonneg hr0 hl.le)) hφ
    have e : l ^ (i + 1) - r * (l ^ (i + 1) * l * S) = l ^ (i + 1) * (1 - r * l * S) := by ring
    rw [e]; exact mul_nonneg hli.le (by linarith)
  · exact sub_le_self _ (mul_nonneg hr0 (mul_nonneg (mul_nonneg hli.le hl.le) hS0))

/-- **Greedy is exact in its regime.** With cheap-enough capacity bought at `p ≥ κ`, suppose the greedy
shortfall `w` stays nonnegative for `N` steps and is closed at step `N`, and `φ(N − 1) ≥ 0`. Then the
kernel at reserve `R` and capacity `ρ` is `|e| ≤ X` and `Σ_{k<N} λ^(k+1) w k ≤ X − e`. -/
theorem greedy_exact (hκ : 0 ≤ κ) (hκp : κ ≤ p) (hp : 0 < p) (hs : 0 ≤ s) (hη0 : 0 ≤ η)
    (hη1 : η < 1) (hd : 0 ≤ v - η * X) {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (N : ℕ)
    (hpos : ∀ k < N, 0 ≤ gw (1 - κ / p) (s / p) (R / p) (v - η * X - ρ) k)
    (hend : gw (1 - κ / p) (s / p) (R / p) (v - η * X - ρ) N ≤ 0)
    (hφ : κ / p * (1 - η)⁻¹ * ∑ t ∈ Finset.range (N - 1), ((1 - κ / p) * (1 - η)⁻¹) ^ t ≤ 1)
    (e : ℝ) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X) + s) p) ↔
      |e| ≤ X ∧ ∑ k ∈ Finset.range N,
        (1 - η)⁻¹ ^ (k + 1) * gw (1 - κ / p) (s / p) (R / p) (v - η * X - ρ) k ≤ X - e := by
  have h1 : 0 < 1 - η := by linarith
  set l := (1 - η)⁻¹ with hl_def
  have hl0 : 0 < l := inv_pos.2 h1
  set r := κ / p with hr_def
  have hr0 : 0 ≤ r := div_nonneg hκ hp.le
  have hr1 : r ≤ 1 := (div_le_one hp).2 hκp
  set x0 := v - η * X - ρ with hx0
  set w := gw (1 - r) (s / p) (R / p) x0 with hw
  -- the greedy plan
  let c : ℕ → ℝ := fun k => v - η * X - w k
  let j : ℕ → ℝ := fun k => if k + 1 < N then w k - w (k + 1) else w k
  have hstep : ∀ k, w k - w (k + 1) = r * w k + s / p + if k = 0 then R / p else 0 := by
    intro k; simp only [hw, gw]; ring
  have hdec : ∀ k < N, w (k + 1) ≤ w k := by
    intro k hk
    have := hstep k
    have : 0 ≤ r * w k := mul_nonneg hr0 (hpos k hk)
    have : 0 ≤ s / p := div_nonneg hs hp.le
    have : 0 ≤ (if k = 0 then R / p else 0) := by split_ifs <;> [exact div_nonneg hR hp.le; exact le_rfl]
    linarith
  have hle0 : ∀ k, k < N → w k ≤ x0 := by
    intro k
    induction k with
    | zero => intro _; simp [hw, gw]
    | succ k ih => intro hk; exact (hdec k (by omega)).trans (ih (by omega))
  have hjsum : ∀ k, k < N → ∑ i ∈ Finset.range k, j i = x0 - w k := by
    intro k hk
    have : ∑ i ∈ Finset.range k, j i = ∑ i ∈ Finset.range k, (w i - w (i + 1)) :=
      Finset.sum_congr rfl fun i hi => by
        have := Finset.mem_range.1 hi
        simp only [j]; rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    rw [this, Finset.sum_range_sub']
    simp [hw, gw]
  have hcsum : ∀ k, ∑ i ∈ Finset.range k, c i = k * (v - η * X) - ∑ i ∈ Finset.range k, w i := by
    intro k; simp only [c]; rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hplan : ∀ k < N, 0 ≤ c k ∧ c k ≤ ρ + ∑ i ∈ Finset.range k, j i ∧ c k ≤ v - η * X ∧
      0 ≤ j k ∧ 0 ≤ R + (k + 1) * (κ * (v - η * X) + s) - κ * ∑ i ∈ Finset.range (k + 1), c i -
        p * ∑ i ∈ Finset.range (k + 1), j i := by
    intro k hk
    have hwk := hpos k hk
    have hwx := hle0 k hk
    refine ⟨by simp only [c]; linarith, by rw [hjsum k hk]; simp only [c]; linarith,
      by simp only [c]; linarith, ?_, ?_⟩
    · simp only [j]; split_ifs
      · linarith [hdec k hk]
      · exact hwk
    · have htel := gw_tel (κ := κ) (s := s) (R := R) (x0 := x0) hp.ne' k
      rw [← hr_def, ← hw] at htel
      rw [hcsum]; push_cast
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hk1 | hk1
      · rw [hjsum (k + 1) hk1]
        nlinarith
      · rw [Finset.sum_range_succ j k, hjsum k hk]
        simp only [j]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        have : w (k + 1) ≤ 0 := by have h' := hend; rwa [← hk1] at h'
        nlinarith
  have hfin : v - η * X ≤ ρ + ∑ i ∈ Finset.range N, j i := by
    rcases N with _ | N
    · simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      have : w 0 ≤ 0 := hend
      simp [hw, gw] at this; linarith
    · rw [Finset.sum_range_succ, hjsum N (by omega)]
      simp only [j]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      linarith
  have hcost : ∀ k, (v - η * X - c k) = w k := fun k => by simp only [c]; ring
  have hμ : ∀ i < N, 0 ≤ mu r l N i ∧ mu r l N i ≤ l ^ (i + 1) :=
    fun i hi => mu_bounds hr0 hr1 hl0 hi hφ
  have hpen : pen r l (mu r l N) N = 0 := by
    unfold pen
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [mu_prop r l (Finset.mem_range.1 hi)]; simp
  have hgain : gain s p x0 R (mu r l N) N = ∑ k ∈ Finset.range N, l ^ (k + 1) * w k := by
    unfold gain
    simp_rw [b_gw (κ := κ) hp.ne', ← hr_def, ← hw, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have hswap : ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range k, mu r l N k * (r * w i) =
        ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N with i < k, mu r l N k * (r * w i) := by
      refine Finset.sum_comm' fun k i => ?_
      simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hm := mu_prop r l (N := N) (Finset.mem_range.1 hi)
    have hc : ∑ k ∈ Finset.range N with i < k, mu r l N k * (r * w i) =
        r * (∑ k ∈ Finset.range N with i < k, mu r l N k) * w i := by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hc]; linear_combination w i * hm
  have hmatch : ∑ k ∈ Finset.range N, l ^ (k + 1) * (v - η * X - c k) =
      gain s p (v - η * X - ρ) R (mu r l N) N - (v - η * X) * pen (κ / p) l (mu r l N) N := by
    rw [← hr_def, hpen, ← hx0, hgain, mul_zero, sub_zero]
    exact Finset.sum_congr rfl fun k _ => by rw [hcost]
  rw [exact_of_match hκ hp hs hη0 hη1 hd hR hρ N N c j (mu r l N) hμ hplan hfin hmatch e]
  have hs' : ∑ k ∈ Finset.range N, (1 - η)⁻¹ ^ (k + 1) * (v - η * X - c k) =
      ∑ k ∈ Finset.range N, l ^ (k + 1) * w k :=
    Finset.sum_congr rfl fun k _ => by rw [hcost]
  rw [hs']

/-! ## Complementary slackness

A general certificate. Write `z k = d − c k` for the climb at step `k` and
`a i = μ i + (κ/p) Σ_{i<k<n} μ k`. If every weighted step is tight
(`z k + (κ/p) Σ_{i<k} z i = b k`), a step with `a i > λ^(i+1)` answers nothing (`c i = 0`), and a
step with `a i < λ^(i+1)` answers fully (`c i = d`), then the plan cost equals the dual bound. -/

lemma cost_eq_of_cs {s p r l d x R : ℝ} (n : ℕ) (c μ : ℕ → ℝ)
    (htight : ∀ k < n, μ k = 0 ∨
      (d - c k) + r * ∑ i ∈ Finset.range k, (d - c i) = b s p x R k)
    (hcs : ∀ i < n, (c i ≠ 0 → μ i + r * ∑ k ∈ Finset.range n with i < k, μ k ≤ l ^ (i + 1)) ∧
      (c i ≠ d → l ^ (i + 1) ≤ μ i + r * ∑ k ∈ Finset.range n with i < k, μ k)) :
    ∑ k ∈ Finset.range n, l ^ (k + 1) * (d - c k) = gain s p x R μ n - d * pen r l μ n := by
  have hgain : gain s p x R μ n = ∑ i ∈ Finset.range n,
      (μ i + r * ∑ k ∈ Finset.range n with i < k, μ k) * (d - c i) := by
    unfold gain
    have h1 : ∑ k ∈ Finset.range n, μ k * b s p x R k = ∑ k ∈ Finset.range n,
        (μ k * (d - c k) + ∑ i ∈ Finset.range k, μ k * (r * (d - c i))) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rcases htight k (Finset.mem_range.1 hk) with h | h
      · simp [h]
      · rw [← h, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    have hswap : ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range k, μ k * (r * (d - c i)) =
        ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n with i < k, μ k * (r * (d - c i)) := by
      refine Finset.sum_comm' fun k i => ?_
      simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [h1, Finset.sum_add_distrib, hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hgain]; unfold pen
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨h1, h2⟩ := hcs i (Finset.mem_range.1 hi)
  set a := μ i + r * ∑ k ∈ Finset.range n with i < k, μ k
  rcases lt_trichotomy a (l ^ (i + 1)) with h | h | h
  · have : c i = d := by by_contra hc; exact absurd (h2 hc) (not_le.2 h)
    rw [this, max_eq_left (by linarith)]; ring
  · rw [h, max_eq_left (by linarith)]; ring
  · have : c i = 0 := by by_contra hc; exact absurd (h1 hc) (not_le.2 h)
    rw [this, max_eq_right (by linarith)]; ring

/-- **Exact kernel from a complementary-slackness certificate.** A feasible plan of `n` steps and
weights `0 ≤ μ i ≤ λ^(i+1)` meeting the slackness conditions of `cost_eq_of_cs` give the kernel
`|e| ≤ X ∧ cost ≤ X − e`. -/
theorem exact_of_cs (hκ : 0 ≤ κ) (hp : 0 < p) (hs : 0 ≤ s) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hd : 0 ≤ v - η * X) {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (n : ℕ) (c j μ : ℕ → ℝ)
    (hμ : ∀ i < n, 0 ≤ μ i ∧ μ i ≤ (1 - η)⁻¹ ^ (i + 1))
    (hplan : ∀ k < n, 0 ≤ c k ∧ c k ≤ ρ + ∑ i ∈ Finset.range k, j i ∧ c k ≤ v - η * X ∧ 0 ≤ j k ∧
      0 ≤ R + (k + 1) * (κ * (v - η * X) + s) - κ * ∑ i ∈ Finset.range (k + 1), c i -
        p * ∑ i ∈ Finset.range (k + 1), j i)
    (hfin : v - η * X ≤ ρ + ∑ i ∈ Finset.range n, j i)
    (htight : ∀ k < n, μ k = 0 ∨ ((v - η * X) - c k) +
      κ / p * ∑ i ∈ Finset.range k, ((v - η * X) - c i) = b s p (v - η * X - ρ) R k)
    (hcs : ∀ i < n,
      (c i ≠ 0 → μ i + κ / p * ∑ k ∈ Finset.range n with i < k, μ k ≤ (1 - η)⁻¹ ^ (i + 1)) ∧
      (c i ≠ v - η * X → (1 - η)⁻¹ ^ (i + 1) ≤ μ i + κ / p * ∑ k ∈ Finset.range n with i < k, μ k))
    (e : ℝ) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X) + s) p) ↔
      |e| ≤ X ∧ ∑ k ∈ Finset.range n, (1 - η)⁻¹ ^ (k + 1) * (v - η * X - c k) ≤ X - e :=
  exact_of_match hκ hp hs hη0 hη1 hd hR hρ n n c j μ hμ hplan hfin
    (cost_eq_of_cs n c μ htight hcs) e

/-! ## Full-spend plans

Every step spends the whole reserve on capacity and climbs `z k`. The capacity shortfall before
step `k` is then `xs z k = b k − (κ/p) Σ_{i<k} z i`. -/

/-- Shortfall of the full-spend plan with climbs `z`. -/
noncomputable def xs (s p x0 R r : ℝ) (z : ℕ → ℝ) (k : ℕ) : ℝ :=
  b s p x0 R k - r * ∑ i ∈ Finset.range k, z i

lemma xs_zero (s p x0 R r : ℝ) (z : ℕ → ℝ) : xs s p x0 R r z 0 = x0 := by simp [xs, b]

lemma xs_succ {s p x0 R r : ℝ} (z : ℕ → ℝ) (k : ℕ) :
    x0 - xs s p x0 R r z (k + 1) = (R + (k + 1) * s) / p + r * ∑ i ∈ Finset.range (k + 1), z i := by
  simp only [xs, b, Nat.succ_ne_zero, ite_false]; push_cast; ring

lemma xs_step {s p x0 R r : ℝ} (hp : p ≠ 0) (z : ℕ → ℝ) (k : ℕ) :
    xs s p x0 R r z k - xs s p x0 R r z (k + 1) = s / p + r * z k + if k = 0 then R / p else 0 := by
  rcases k with _ | k
  · simp [xs, b]; field_simp; ring
  · simp only [xs, b, Nat.succ_ne_zero, ite_false, Finset.sum_range_succ]; push_cast
    field_simp; ring

/-- **Exact kernel for a full-spend plan.** Climbs `z` over `n` steps with
`0 ≤ z k`, `xs k ≤ z k ≤ d`, ending at capacity (`xs n ≤ 0`), and weights `0 ≤ μ i ≤ λ^(i+1)` with
`μ k = 0 ∨ z k = xs k`, `z i ≠ d → a i ≤ λ^(i+1)`, `z i ≠ 0 → λ^(i+1) ≤ a i`. Then the kernel at
`(R, ρ)` is `|e| ≤ X ∧ Σ_{k<n} λ^(k+1) z k ≤ X − e`. -/
theorem fullspend_exact (hκ : 0 ≤ κ) (hp : 0 < p) (hs : 0 ≤ s) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hd : 0 ≤ v - η * X) {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (n : ℕ) (z μ : ℕ → ℝ)
    (hz : ∀ k < n, 0 ≤ z k ∧ xs s p (v - η * X - ρ) R (κ / p) z k ≤ z k ∧ z k ≤ v - η * X)
    (hend : xs s p (v - η * X - ρ) R (κ / p) z n ≤ 0)
    (hμ : ∀ i < n, 0 ≤ μ i ∧ μ i ≤ (1 - η)⁻¹ ^ (i + 1))
    (htight : ∀ k < n, μ k = 0 ∨ z k = xs s p (v - η * X - ρ) R (κ / p) z k)
    (hcs : ∀ i < n,
      (z i ≠ v - η * X → μ i + κ / p * ∑ k ∈ Finset.range n with i < k, μ k ≤ (1 - η)⁻¹ ^ (i + 1)) ∧
      (z i ≠ 0 → (1 - η)⁻¹ ^ (i + 1) ≤ μ i + κ / p * ∑ k ∈ Finset.range n with i < k, μ k))
    (e : ℝ) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X) + s) p) ↔
      |e| ≤ X ∧ ∑ k ∈ Finset.range n, (1 - η)⁻¹ ^ (k + 1) * z k ≤ X - e := by
  set x := xs s p (v - η * X - ρ) R (κ / p) z with hx
  let c : ℕ → ℝ := fun k => v - η * X - z k
  let j : ℕ → ℝ := fun k => x k - x (k + 1)
  have hjsum : ∀ k, ∑ i ∈ Finset.range k, j i = (v - η * X - ρ) - x k := by
    intro k; simp only [j]; rw [Finset.sum_range_sub']; rw [hx, xs_zero]
  have hcz : ∀ k, v - η * X - c k = z k := fun k => by simp only [c]; ring
  have hsk : ∀ m : ℕ, ∑ i ∈ Finset.range m, c i = m * (v - η * X) - ∑ i ∈ Finset.range m, z i := by
    intro m; simp only [c]; rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hplan : ∀ k < n, 0 ≤ c k ∧ c k ≤ ρ + ∑ i ∈ Finset.range k, j i ∧ c k ≤ v - η * X ∧
      0 ≤ j k ∧ 0 ≤ R + (k + 1) * (κ * (v - η * X) + s) - κ * ∑ i ∈ Finset.range (k + 1), c i -
        p * ∑ i ∈ Finset.range (k + 1), j i := by
    intro k hk
    obtain ⟨h0, hxz, hzd⟩ := hz k hk
    refine ⟨by simp only [c]; linarith, by rw [hjsum]; simp only [c]; linarith,
      by simp only [c]; linarith, ?_, ?_⟩
    · have := xs_step (s := s) (x0 := v - η * X - ρ) (R := R) (r := κ / p) hp.ne' z k
      simp only [j]; rw [← hx] at this; rw [this]
      have : 0 ≤ s / p := div_nonneg hs hp.le
      have : 0 ≤ κ / p * z k := mul_nonneg (div_nonneg hκ hp.le) h0
      have : 0 ≤ (if k = 0 then R / p else 0) := by
        split_ifs
        · exact div_nonneg hR hp.le
        · exact le_rfl
      linarith
    · have hsucc := xs_succ (s := s) (p := p) (x0 := v - η * X - ρ) (R := R) (r := κ / p) z k
      rw [← hx] at hsucc
      rw [hjsum, hsk, hsucc]
      have : p * ((R + (↑k + 1) * s) / p + κ / p * ∑ i ∈ Finset.range (k + 1), z i) =
          R + (k + 1) * s + κ * ∑ i ∈ Finset.range (k + 1), z i := by field_simp
      push_cast
      nlinarith
  have hfin : v - η * X ≤ ρ + ∑ i ∈ Finset.range n, j i := by rw [hjsum]; linarith
  have ht : ∀ k < n, μ k = 0 ∨ ((v - η * X) - c k) +
      κ / p * ∑ i ∈ Finset.range k, ((v - η * X) - c i) = b s p (v - η * X - ρ) R k := by
    intro k hk
    rcases htight k hk with h | h
    · exact Or.inl h
    · right; simp_rw [hcz]; rw [h, hx]; unfold xs; ring
  have hc : ∀ i < n,
      (c i ≠ 0 → μ i + κ / p * ∑ k ∈ Finset.range n with i < k, μ k ≤ (1 - η)⁻¹ ^ (i + 1)) ∧
      (c i ≠ v - η * X → (1 - η)⁻¹ ^ (i + 1) ≤ μ i + κ / p * ∑ k ∈ Finset.range n with i < k, μ k) := by
    intro i hi
    obtain ⟨h1, h2⟩ := hcs i hi
    refine ⟨fun h => h1 fun hz' => h ?_, fun h => h2 fun hz' => h ?_⟩
    · simp only [c]; rw [hz']; ring
    · simp only [c]; rw [hz']; ring
  rw [exact_of_cs hκ hp hs hη0 hη1 hd hR hρ n c j μ hμ hplan hfin ht hc e]
  simp_rw [hcz]

/-! ## The deadline plan

Out of the greedy regime the optimal plan is: `q − 1` capped steps (answer nothing, `z = d`), one
adjusting step, then exactly `M` greedy steps that close the gap exactly, where
`φ(M) ≥ 0 ≥ φ(M + 1)`. The certifying weights vanish on the prefix; on the tail they come from
`A i = φ(i) / (r (1 − r)^i)` (`At`), with `ν i = λ^(i+1) − r A (i+1)` (`nu`) and terminal weight
`A M`. -/

/-- `φ(m) = 1 − rλ Σ_{t<m} ((1 − r) λ)^t`. -/
noncomputable def phi (r l : ℝ) (m : ℕ) : ℝ :=
  1 - r * l * ∑ t ∈ Finset.range m, ((1 - r) * l) ^ t

lemma phi_succ (r l : ℝ) (m : ℕ) : phi r l (m + 1) = phi r l m - r * l * ((1 - r) * l) ^ m := by
  unfold phi; rw [Finset.sum_range_succ]; ring

lemma phi_anti {r l : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hl : 0 ≤ l) : Antitone (phi r l) := by
  refine antitone_nat_of_succ_le fun m => ?_
  rw [phi_succ]
  have : 0 ≤ r * l * ((1 - r) * l) ^ m :=
    mul_nonneg (mul_nonneg hr0 hl) (pow_nonneg (mul_nonneg (by linarith) hl) m)
  linarith

lemma phi_le_pow {r l : ℝ} (hr1 : r ≤ 1) (hl1 : 1 ≤ l) (m : ℕ) : phi r l m ≤ ((1 - r) * l) ^ m := by
  induction m with
  | zero => simp [phi]
  | succ m ih =>
    rw [phi_succ, pow_succ]
    have hg : 0 ≤ ((1 - r) * l) ^ m := pow_nonneg (mul_nonneg (by linarith) (by linarith)) m
    nlinarith

/-- Tail sums of the deadline weights. -/
noncomputable def At (r l : ℝ) (i : ℕ) : ℝ := phi r l i / (r * (1 - r) ^ i)

/-- Deadline tail weights. -/
noncomputable def nu (r l : ℝ) (i : ℕ) : ℝ := l ^ (i + 1) - r * At r l (i + 1)

lemma At_step {r l : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (i : ℕ) :
    At r l i = nu r l i + At r l (i + 1) := by
  have h1 : (1 - r) ^ i ≠ 0 := pow_ne_zero _ (by linarith)
  have h2 : (1 - r) ≠ 0 := by linarith
  unfold nu At; rw [phi_succ, mul_pow, pow_succ (1 - r)]
  field_simp
  ring

lemma At_zero {r l : ℝ} (hr0 : 0 < r) : r * At r l 0 = 1 := by
  unfold At phi; field_simp; simp

lemma At_nonneg {r l : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {i : ℕ} (h : 0 ≤ phi r l i) : 0 ≤ At r l i :=
  div_nonneg h (mul_nonneg hr0.le (pow_nonneg (by linarith) _))

lemma At_le {r l : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {M : ℕ}
    (h : phi r l (M + 1) ≤ 0) : At r l M ≤ l ^ (M + 1) := by
  have hpos : 0 < r * (1 - r) ^ M := mul_pos hr0 (pow_pos (by linarith) _)
  unfold At; rw [div_le_iff₀ hpos]
  rw [phi_succ, mul_pow] at h
  have : l ^ (M + 1) * (r * (1 - r) ^ M) = r * l * ((1 - r) ^ M * l ^ M) := by ring
  linarith

lemma nu_nonneg {r l : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hl1 : 1 ≤ l) (i : ℕ) : 0 ≤ nu r l i := by
  have hpos : 0 < (1 - r) ^ (i + 1) := pow_pos (by linarith) _
  have h := phi_le_pow hr1.le hl1 (i + 1)
  unfold nu At
  rw [show r * (phi r l (i + 1) / (r * (1 - r) ^ (i + 1))) = phi r l (i + 1) / (1 - r) ^ (i + 1) by
    field_simp]
  rw [sub_nonneg, div_le_iff₀ hpos, ← mul_pow, mul_comm l]; exact h

lemma nu_le {r l : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {i : ℕ} (h : 0 ≤ phi r l (i + 1)) :
    nu r l i ≤ l ^ (i + 1) := by
  unfold nu; have := At_nonneg hr0 hr1 h; nlinarith

/-- Deadline weights: zero on the prefix, `λ^q ν` on the tail, `λ^q A M` at the end. -/
noncomputable def muD (r l : ℝ) (q M : ℕ) (k : ℕ) : ℝ :=
  if k < q then 0 else if k < q + M then l ^ q * nu r l (k - q)
  else if k = q + M then l ^ q * At r l M else 0

lemma muD_tail {r l : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (q M : ℕ) :
    ∀ j ≤ M, ∑ k ∈ Finset.Ico (q + M - j) (q + M + 1), muD r l q M k = l ^ q * At r l (M - j) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [Nat.sub_zero, Finset.Ico_add_one_right_eq_Icc, Finset.Icc_self, Finset.sum_singleton, Nat.sub_zero]
    unfold muD; simp
  | succ j ih =>
    intro hj
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), show q + M - (j + 1) + 1 = q + M - j by omega,
      ih (by omega)]
    have hA := At_step (l := l) hr0 hr1 (M - (j + 1))
    rw [show M - (j + 1) + 1 = M - j by omega] at hA
    unfold muD
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show q + M - (j + 1) - q = M - (j + 1) by omega, hA]
    ring

lemma muD_pre {r l : ℝ} {q M i : ℕ} (hi : i < q) :
    ∑ k ∈ Finset.Ico (i + 1) (q + M + 1), muD r l q M k =
      ∑ k ∈ Finset.Ico q (q + M + 1), muD r l q M k := by
  rw [← Finset.sum_Ico_consecutive _ (show i + 1 ≤ q by omega) (show q ≤ q + M + 1 by omega)]
  rw [Finset.sum_eq_zero (s := Finset.Ico (i + 1) q) fun k hk => by
    unfold muD; rw [ite_eq_left (Finset.mem_Ico.1 hk).2]]
  ring

/-- **The deadline plan is exact.** With `0 < κ < p`, let the climbs `z` be: `d` on the first `q − 1`
steps, any feasible adjusting climb at step `q − 1`, greedy (`z k = xs k`) for `M` steps, and `0` at
step `q + M`, with the shortfall closed exactly (`xs (q + M) = 0`) and `φ(M) ≥ 0 ≥ φ(M + 1)`.
Then the kernel at `(R, ρ)` is `|e| ≤ X ∧ Σ_{k ≤ q+M} λ^(k+1) z k ≤ X − e`. -/
theorem deadline_exact (hκ0 : 0 < κ) (hκp : κ < p) (hs : 0 ≤ s) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hd : 0 ≤ v - η * X) {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (q M : ℕ) (hq : 1 ≤ q) (z : ℕ → ℝ)
    (hφM : 0 ≤ phi (κ / p) (1 - η)⁻¹ M) (hφM1 : phi (κ / p) (1 - η)⁻¹ (M + 1) ≤ 0)
    (hcap : ∀ k, k + 1 < q → z k = v - η * X)
    (hmid : 0 ≤ z (q - 1) ∧ xs s p (v - η * X - ρ) R (κ / p) z (q - 1) ≤ z (q - 1) ∧
      z (q - 1) ≤ v - η * X)
    (htail : ∀ k, q ≤ k → k < q + M → z k = xs s p (v - η * X - ρ) R (κ / p) z k)
    (hterm : z (q + M) = 0) (hxT : xs s p (v - η * X - ρ) R (κ / p) z (q + M) = 0) (e : ℝ) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X) + s) p) ↔
      |e| ≤ X ∧ ∑ k ∈ Finset.range (q + M + 1), (1 - η)⁻¹ ^ (k + 1) * z k ≤ X - e := by
  have hp : 0 < p := hκ0.trans hκp
  have h1 : 0 < 1 - η := by linarith
  set l := (1 - η)⁻¹ with hl_def
  have hl1 : 1 ≤ l := by rw [hl_def]; exact one_le_inv₀ h1 |>.2 (by linarith)
  have hl0 : 0 ≤ l := by linarith
  set r := κ / p with hr_def
  have hr0 : 0 < r := div_pos hκ0 hp
  have hr1 : r < 1 := (div_lt_one hp).2 hκp
  set d := v - η * X with hd_def
  set x := xs s p (d - ρ) R r z with hx
  have hstep : ∀ k, x k - x (k + 1) = s / p + r * z k + if k = 0 then R / p else 0 := fun k =>
    xs_step hp.ne' z k
  have hite : ∀ k, 0 ≤ (if k = 0 then R / p else 0) := fun k => by
    split_ifs
    · exact div_nonneg hR hp.le
    · exact le_rfl
  have hsp : 0 ≤ s / p := div_nonneg hs hp.le
  -- tail shortfalls are nonnegative
  have hback : ∀ j ≤ M, 0 ≤ x (q + M - j) := by
    intro j
    induction j with
    | zero => intro _; rw [Nat.sub_zero, hxT]
    | succ j ih =>
      intro hj
      have hk := hstep (q + M - (j + 1))
      rw [show q + M - (j + 1) + 1 = q + M - j by omega,
        htail _ (by omega) (by omega)] at hk
      have := ih (by omega)
      have := hite (q + M - (j + 1))
      nlinarith
  have hz0 : ∀ k < q + M + 1, 0 ≤ z k := by
    intro k hk
    rcases lt_or_ge (k + 1) q with h | h
    · rw [hcap k h]; exact hd
    rcases eq_or_lt_of_le h with h | h
    · rw [show k = q - 1 by omega]; exact hmid.1
    rcases lt_or_ge k (q + M) with h' | h'
    · rw [htail k (by omega) h']
      have := hback (q + M - k) (by omega); rwa [show q + M - (q + M - k) = k by omega] at this
    · rw [show k = q + M by omega, hterm]
  have hfwd : ∀ k ≤ q + M + 1, x k ≤ d - ρ := by
    intro k
    induction k with
    | zero => intro _; rw [hx, xs_zero]
    | succ k ih =>
      intro hk
      have := hstep k; have := hz0 k (by omega); have := hite k
      have := ih (by omega)
      nlinarith
  have hμsum : ∀ i < q + M, ∑ k ∈ Finset.range (q + M + 1) with i < k, muD r l q M k =
      if i < q then l ^ q * At r l 0 else l ^ q * At r l (i + 1 - q) := by
    intro i hi
    rw [filter_lt]
    split_ifs with h
    · rw [muD_pre h]
      have := muD_tail (l := l) hr0 hr1 q M M le_rfl
      rwa [show q + M - M = q by omega, Nat.sub_self] at this
    · have := muD_tail (l := l) hr0 hr1 q M (q + M - (i + 1)) (by omega)
      rwa [show q + M - (q + M - (i + 1)) = i + 1 by omega,
        show M - (q + M - (i + 1)) = i + 1 - q by omega] at this
  have hφ : ∀ m ≤ M, 0 ≤ phi r l m := fun m hm => le_trans hφM (phi_anti hr0.le hr1.le hl0 hm)
  refine fullspend_exact hκ0.le hp hs hη0 hη1 hd hR hρ (q + M + 1) z (muD r l q M) ?_ ?_ ?_ ?_ ?_ e
  · -- feasibility
    intro k hk
    refine ⟨hz0 k hk, ?_, ?_⟩
    · rcases lt_or_ge (k + 1) q with h | h
      · rw [hcap k h]; have := hfwd k (by omega); linarith
      rcases eq_or_lt_of_le h with h | h
      · rw [show k = q - 1 by omega]; exact hmid.2.1
      rcases lt_or_ge k (q + M) with h' | h'
      · exact le_of_eq (htail k (by omega) h').symm
      · rw [show k = q + M by omega, hterm]; exact hxT.le
    · rcases lt_or_ge (k + 1) q with h | h
      · rw [hcap k h]
      rcases eq_or_lt_of_le h with h | h
      · rw [show k = q - 1 by omega]; exact hmid.2.2
      rcases lt_or_ge k (q + M) with h' | h'
      · rw [htail k (by omega) h']; have := hfwd k (by omega); linarith
      · rw [show k = q + M by omega, hterm]; exact hd
  · -- closed at the end
    have := hstep (q + M); rw [hxT, hterm] at this
    have := hite (q + M)
    linarith
  · -- weight bounds
    intro i hi
    have hlq : 0 ≤ l ^ q := pow_nonneg hl0 q
    unfold muD
    split_ifs with h1 h2 h3
    · exact ⟨le_rfl, pow_nonneg hl0 _⟩
    · refine ⟨mul_nonneg hlq (nu_nonneg hr0 hr1 hl1 _), ?_⟩
      have := nu_le (l := l) hr0 hr1 (i := i - q) (hφ _ (by omega))
      calc l ^ q * nu r l (i - q) ≤ l ^ q * l ^ (i - q + 1) := mul_le_mul_of_nonneg_left this hlq
        _ = l ^ (i + 1) := by rw [← pow_add]; congr 1; omega
    · refine ⟨mul_nonneg hlq (At_nonneg hr0 hr1 hφM), ?_⟩
      calc l ^ q * At r l M ≤ l ^ q * l ^ (M + 1) :=
            mul_le_mul_of_nonneg_left (At_le hr0 hr1 hφM1) hlq
        _ = l ^ (i + 1) := by rw [← pow_add, h3]; ring_nf
    · exact ⟨le_rfl, pow_nonneg hl0 _⟩
  · -- tightness
    intro k hk
    unfold muD
    split_ifs with h1 h2 h3
    · exact Or.inl rfl
    · exact Or.inr (htail k (by omega) h2)
    · right; rw [h3]; exact hterm.trans hxT.symm
    · exact Or.inl rfl
  · -- slackness
    intro i hi
    rcases lt_or_ge i (q + M) with hiT | hiT
    · rw [hμsum i hiT]
      by_cases hiq : i < q
      · have hmu : muD r l q M i = 0 := by unfold muD; rw [ite_eq_left hiq]
        rw [ite_eq_left hiq, hmu, zero_add, ← mul_assoc, mul_comm r, mul_assoc, At_zero hr0, mul_one]
        refine ⟨fun hne => ?_, fun _ => pow_le_pow_right₀ hl1 (by omega)⟩
        have : i = q - 1 := by
          by_contra hc; exact hne (hcap i (by omega))
        rw [this, Nat.sub_add_cancel hq]
      · rw [ite_eq_right hiq]
        have ha : muD r l q M i + r * (l ^ q * At r l (i + 1 - q)) = l ^ (i + 1) := by
          unfold muD
          rw [ite_eq_right hiq, ite_eq_left hiT, show i + 1 - q = i - q + 1 by omega]
          unfold nu
          rw [show l ^ (i + 1) = l ^ q * l ^ (i - q + 1) by rw [← pow_add]; congr 1; omega]
          ring
        rw [ha]; exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
    · have hiT' : i = q + M := by omega
      subst hiT'
      have he : ∑ k ∈ Finset.range (q + M + 1) with q + M < k, muD r l q M k = 0 := by
        rw [filter_lt, Finset.Ico_self, Finset.sum_empty]
      rw [he, mul_zero, add_zero]
      refine ⟨fun _ => ?_, fun hne => absurd hterm hne⟩
      have hm : muD r l q M (q + M) = l ^ q * At r l M := by
        unfold muD; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      rw [hm, show q + M + 1 = q + (M + 1) by ring, pow_add]
      exact mul_le_mul_of_nonneg_left (At_le hr0 hr1 hφM1) (pow_nonneg hl0 q)

/-! ## The capped-then-greedy plan

The other out-of-regime shape: `q` capped steps, then exactly `N` greedy steps that overshoot to a
nonpositive shortfall, where `φ(N − 1) ≥ 0 ≥ φ(N)`. Tail weights are `λ^q λ^(i+1) φ(N − i − 1)`. -/

lemma phi_diff (r l : ℝ) (m j : ℕ) :
    phi r l m - phi r l (m + j) = ((1 - r) * l) ^ m * (1 - phi r l j) := by
  induction j with
  | zero => simp [phi]
  | succ j ih =>
    rw [show m + (j + 1) = (m + j) + 1 by ring, phi_succ, phi_succ r l j, pow_add]
    linear_combination ih

/-- Tail sums of the capped-then-greedy weights. -/
noncomputable def Bt (r l : ℝ) (N i : ℕ) : ℝ := (phi r l i - phi r l N) / (r * (1 - r) ^ i)

/-- Capped-then-greedy tail weights. -/
noncomputable def nuB (r l : ℝ) (N i : ℕ) : ℝ := l ^ (i + 1) - r * Bt r l N (i + 1)

lemma Bt_step {r l : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (N i : ℕ) :
    Bt r l N i = nuB r l N i + Bt r l N (i + 1) := by
  have h1 : (1 - r) ^ i ≠ 0 := pow_ne_zero _ (by linarith)
  have h2 : (1 - r) ≠ 0 := by linarith
  unfold nuB Bt; rw [phi_succ, mul_pow, pow_succ (1 - r)]
  field_simp
  ring

lemma Bt_self (r l : ℝ) (N : ℕ) : Bt r l N N = 0 := by simp [Bt]

lemma Bt_zero {r l : ℝ} (hr0 : 0 < r) (N : ℕ) : r * Bt r l N 0 = 1 - phi r l N := by
  have : phi r l 0 = 1 := by simp [phi]
  unfold Bt; rw [this]; field_simp

lemma nuB_eq {r l : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {N i : ℕ} (hi : i < N) :
    nuB r l N i = l ^ (i + 1) * phi r l (N - (i + 1)) := by
  have hd := phi_diff r l (i + 1) (N - (i + 1))
  rw [show i + 1 + (N - (i + 1)) = N by omega] at hd
  have h1 : (1 - r) ^ (i + 1) ≠ 0 := pow_ne_zero _ (by linarith)
  unfold nuB Bt; rw [hd, mul_pow]
  field_simp
  ring

lemma nuB_nonneg {r l : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hl0 : 0 ≤ l) {N i : ℕ} (hi : i < N)
    (hφ : 0 ≤ phi r l (N - 1)) : 0 ≤ nuB r l N i := by
  rw [nuB_eq hr0 hr1 hi]
  exact mul_nonneg (pow_nonneg hl0 _) (le_trans hφ (phi_anti hr0.le hr1.le hl0 (by omega)))

lemma nuB_le {r l : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hl0 : 0 ≤ l) {N i : ℕ} (hi : i < N) :
    nuB r l N i ≤ l ^ (i + 1) := by
  rw [nuB_eq hr0 hr1 hi]
  have : phi r l (N - (i + 1)) ≤ 1 := by
    have := phi_anti hr0.le hr1.le hl0 (Nat.zero_le (N - (i + 1))); simpa [phi] using this
  have := pow_nonneg hl0 (i + 1)
  nlinarith

/-- Capped-then-greedy weights. -/
noncomputable def muC (r l : ℝ) (q N : ℕ) (k : ℕ) : ℝ :=
  if k < q then 0 else if k < q + N then l ^ q * nuB r l N (k - q) else 0

lemma muC_tail {r l : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (q N : ℕ) :
    ∀ j ≤ N, ∑ k ∈ Finset.Ico (q + N - j) (q + N), muC r l q N k = l ^ q * Bt r l N (N - j) := by
  intro j
  induction j with
  | zero => intro _; simp [Bt_self]
  | succ j ih =>
    intro hj
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), show q + N - (j + 1) + 1 = q + N - j by omega,
      ih (by omega)]
    have hB := Bt_step (l := l) hr0 hr1 N (N - (j + 1))
    rw [show N - (j + 1) + 1 = N - j by omega] at hB
    unfold muC
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show q + N - (j + 1) - q = N - (j + 1) by omega, hB]
    ring

lemma muC_pre {r l : ℝ} {q N i : ℕ} (hi : i < q) :
    ∑ k ∈ Finset.Ico (i + 1) (q + N), muC r l q N k = ∑ k ∈ Finset.Ico q (q + N), muC r l q N k := by
  rw [← Finset.sum_Ico_consecutive _ (show i + 1 ≤ q by omega) (show q ≤ q + N by omega)]
  rw [Finset.sum_eq_zero (s := Finset.Ico (i + 1) q) fun k hk => by
    unfold muC; rw [ite_eq_left (Finset.mem_Ico.1 hk).2]]
  ring

/-- **The capped-then-greedy plan is exact.** With `0 < κ < p`: `q` capped steps (`z = d`), then `N`
greedy steps (`z k = xs k ≥ 0`) ending at a nonpositive shortfall, with `φ(N − 1) ≥ 0 ≥ φ(N)`.
Then the kernel at `(R, ρ)` is `|e| ≤ X ∧ Σ_{k < q+N} λ^(k+1) z k ≤ X − e`. -/
theorem capgreedy_exact (hκ0 : 0 < κ) (hκp : κ < p) (hs : 0 ≤ s) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hd : 0 ≤ v - η * X) {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (q N : ℕ) (z : ℕ → ℝ)
    (hφN1 : 0 ≤ phi (κ / p) (1 - η)⁻¹ (N - 1)) (hφN : phi (κ / p) (1 - η)⁻¹ N ≤ 0)
    (hcap : ∀ k < q, z k = v - η * X)
    (htail : ∀ k, q ≤ k → k < q + N → z k = xs s p (v - η * X - ρ) R (κ / p) z k)
    (hnn : ∀ k, q ≤ k → k < q + N → 0 ≤ z k)
    (hend : xs s p (v - η * X - ρ) R (κ / p) z (q + N) ≤ 0) (e : ℝ) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X) + s) p) ↔
      |e| ≤ X ∧ ∑ k ∈ Finset.range (q + N), (1 - η)⁻¹ ^ (k + 1) * z k ≤ X - e := by
  have hp : 0 < p := hκ0.trans hκp
  have h1 : 0 < 1 - η := by linarith
  set l := (1 - η)⁻¹ with hl_def
  have hl1 : 1 ≤ l := by rw [hl_def]; exact one_le_inv₀ h1 |>.2 (by linarith)
  have hl0 : 0 ≤ l := by linarith
  set r := κ / p with hr_def
  have hr0 : 0 < r := div_pos hκ0 hp
  have hr1 : r < 1 := (div_lt_one hp).2 hκp
  set d := v - η * X with hd_def
  set x := xs s p (d - ρ) R r z with hx
  have hstep : ∀ k, x k - x (k + 1) = s / p + r * z k + if k = 0 then R / p else 0 := fun k =>
    xs_step hp.ne' z k
  have hite : ∀ k, 0 ≤ (if k = 0 then R / p else 0) := fun k => by
    split_ifs
    · exact div_nonneg hR hp.le
    · exact le_rfl
  have hsp : 0 ≤ s / p := div_nonneg hs hp.le
  have hz0 : ∀ k < q + N, 0 ≤ z k := by
    intro k hk
    rcases lt_or_ge k q with h | h
    · rw [hcap k h]; exact hd
    · exact hnn k h hk
  have hfwd : ∀ k ≤ q + N, x k ≤ d - ρ := by
    intro k
    induction k with
    | zero => intro _; rw [hx, xs_zero]
    | succ k ih =>
      intro hk
      have := hstep k; have := hz0 k (by omega); have := hite k
      have := ih (by omega)
      nlinarith
  have hμsum : ∀ i < q + N, ∑ k ∈ Finset.range (q + N) with i < k, muC r l q N k =
      if i < q then l ^ q * Bt r l N 0 else l ^ q * Bt r l N (i + 1 - q) := by
    intro i hi
    rw [filter_lt]
    split_ifs with h
    · rw [muC_pre h]
      have := muC_tail (l := l) hr0 hr1 q N N le_rfl
      rwa [show q + N - N = q by omega, Nat.sub_self] at this
    · have := muC_tail (l := l) hr0 hr1 q N (q + N - (i + 1)) (by omega)
      rwa [show q + N - (q + N - (i + 1)) = i + 1 by omega,
        show N - (q + N - (i + 1)) = i + 1 - q by omega] at this
  refine fullspend_exact hκ0.le hp hs hη0 hη1 hd hR hρ (q + N) z (muC r l q N) ?_ hend ?_ ?_ ?_ e
  · -- feasibility
    intro k hk
    refine ⟨hz0 k hk, ?_, ?_⟩
    · rcases lt_or_ge k q with h | h
      · rw [hcap k h]; have := hfwd k (by omega); linarith
      · exact le_of_eq (htail k h hk).symm
    · rcases lt_or_ge k q with h | h
      · rw [hcap k h]
      · rw [htail k h hk]; have := hfwd k (by omega); linarith
  · -- weight bounds
    intro i hi
    have hlq : 0 ≤ l ^ q := pow_nonneg hl0 q
    unfold muC
    split_ifs with h1
    · exact ⟨le_rfl, pow_nonneg hl0 _⟩
    · refine ⟨mul_nonneg hlq (nuB_nonneg hr0 hr1 hl0 (by omega) hφN1), ?_⟩
      calc l ^ q * nuB r l N (i - q) ≤ l ^ q * l ^ (i - q + 1) :=
            mul_le_mul_of_nonneg_left (nuB_le hr0 hr1 hl0 (by omega)) hlq
        _ = l ^ (i + 1) := by rw [← pow_add]; congr 1; omega
  · -- tightness
    intro k hk
    unfold muC
    split_ifs with h1
    · exact Or.inl rfl
    · exact Or.inr (htail k (by omega) hk)
  · -- slackness
    intro i hi
    rw [hμsum i hi]
    by_cases hiq : i < q
    · have hmu : muC r l q N i = 0 := by unfold muC; rw [ite_eq_left hiq]
      rw [ite_eq_left hiq, hmu, zero_add, ← mul_assoc, mul_comm r, mul_assoc, Bt_zero hr0]
      refine ⟨fun hne => absurd (hcap i hiq) hne, fun _ => ?_⟩
      have : l ^ (i + 1) ≤ l ^ q := pow_le_pow_right₀ hl1 (by omega)
      have := pow_nonneg hl0 q
      nlinarith
    · rw [ite_eq_right hiq]
      have ha : muC r l q N i + r * (l ^ q * Bt r l N (i + 1 - q)) = l ^ (i + 1) := by
        unfold muC
        rw [ite_eq_right hiq, ite_eq_left (by omega), show i + 1 - q = i - q + 1 by omega]
        unfold nuB
        rw [show l ^ (i + 1) = l ^ q * l ^ (i - q + 1) by rw [← pow_add]; congr 1; omega]
        ring
      rw [ha]; exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩

/-! ## Existence of the optimal plan

`Wd m` is the shortfall from which exactly `m` greedy steps close the gap to zero. -/

/-- Exact-close levels: `Wd 0 = 0`, `Wd (m + 1) = (Wd m + c) / (1 − r)`. -/
noncomputable def Wd (r c : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => (Wd r c m + c) / (1 - r)

lemma Wd_back {r c : ℝ} (hr1 : r < 1) (m : ℕ) : (1 - r) * Wd r c (m + 1) - c = Wd r c m := by
  have : 1 - r ≠ 0 := by linarith
  simp only [Wd]; field_simp; ring

lemma Wd_nonneg {r c : ℝ} (hr1 : r < 1) (hc : 0 ≤ c) : ∀ m, 0 ≤ Wd r c m
  | 0 => le_rfl
  | m + 1 => by
    simp only [Wd]; exact div_nonneg (by linarith [Wd_nonneg hr1 hc m]) (by linarith)

lemma gw0_succ (q c y : ℝ) (i : ℕ) : gw q c 0 y (i + 1) = q * gw q c 0 y i - c := by
  simp only [gw, ite_self, sub_zero]

lemma gwR_succ (q c Rp y : ℝ) {k : ℕ} (hk : k ≠ 0) : gw q c Rp y (k + 1) = q * gw q c Rp y k - c := by
  simp only [gw, hk, ite_false, sub_zero]

lemma gw0_le {r c y : ℝ} (hr1 : r < 1) {m : ℕ} (h : y ≤ Wd r c m) :
    ∀ i ≤ m, gw (1 - r) c 0 y i ≤ Wd r c (m - i) := by
  intro i
  induction i with
  | zero => intro _; simpa [gw] using h
  | succ i ih =>
    intro hi
    have hb := Wd_back (c := c) hr1 (m - (i + 1))
    rw [show m - (i + 1) + 1 = m - i by omega] at hb
    rw [gw0_succ]
    have := mul_le_mul_of_nonneg_left (ih (by omega)) (show 0 ≤ 1 - r by linarith)
    linarith

lemma gw0_gt {r c y : ℝ} (hr1 : r < 1) {m : ℕ} (h : Wd r c m < y) :
    ∀ i ≤ m, Wd r c (m - i) < gw (1 - r) c 0 y i := by
  intro i
  induction i with
  | zero => intro _; simpa [gw] using h
  | succ i ih =>
    intro hi
    have hb := Wd_back (c := c) hr1 (m - (i + 1))
    rw [show m - (i + 1) + 1 = m - i by omega] at hb
    rw [gw0_succ]
    have := mul_lt_mul_of_pos_left (ih (by omega)) (show 0 < 1 - r by linarith)
    linarith

lemma gw0_W {r c : ℝ} (hr1 : r < 1) (m : ℕ) :
    ∀ i ≤ m, gw (1 - r) c 0 (Wd r c m) i = Wd r c (m - i) := by
  intro i
  induction i with
  | zero => intro _; simp [gw]
  | succ i ih =>
    intro hi
    have hb := Wd_back (c := c) hr1 (m - (i + 1))
    rw [show m - (i + 1) + 1 = m - i by omega] at hb
    rw [gw0_succ, ih (by omega), hb]

lemma gwR_le {r c Rp y : ℝ} (hr1 : r < 1) {m : ℕ} (h : gw (1 - r) c Rp y 1 ≤ Wd r c m) :
    ∀ i ≤ m, gw (1 - r) c Rp y (1 + i) ≤ Wd r c (m - i) := by
  intro i
  induction i with
  | zero => intro _; simpa using h
  | succ i ih =>
    intro hi
    have hb := Wd_back (c := c) hr1 (m - (i + 1))
    rw [show m - (i + 1) + 1 = m - i by omega] at hb
    rw [show 1 + (i + 1) = (1 + i) + 1 by ring, gwR_succ _ _ _ _ (by omega)]
    have := mul_le_mul_of_nonneg_left (ih (by omega)) (show 0 ≤ 1 - r by linarith)
    linarith

/-- With strict decay (`λ > 1`) the regime index exists: `φ(M) ≥ 0 ≥ φ(M + 1)`. -/
lemma phi_ev {r l : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hl : 1 < l) : ∃ m, phi r l m ≤ 0 := by
  set u := (1 - r) * l with hu
  have hu0 : 0 < u := mul_pos (by linarith) (by linarith)
  have hrl : 0 < r * l := mul_pos hr0 (by linarith)
  rcases le_or_gt 1 u with h | h
  · obtain ⟨m, hm⟩ := exists_nat_gt (1 / (r * l))
    refine ⟨m, ?_⟩
    have hS : (m : ℝ) ≤ ∑ t ∈ Finset.range m, u ^ t := by
      have := Finset.card_nsmul_le_sum (Finset.range m) (fun t => u ^ t) 1
        (fun t _ => one_le_pow₀ h)
      simpa using this
    have : 1 < r * l * m := by rw [div_lt_iff₀ hrl] at hm; linarith
    unfold phi; rw [← hu]; nlinarith
  · have hε : 0 < (l - 1) / (r * l) := div_pos (by linarith) hrl
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε h
    refine ⟨m, ?_⟩
    have hg := geom_sum_mul u m
    have hm' : r * l * u ^ m < l - 1 := by rw [lt_div_iff₀ hrl] at hm; linarith
    have hrlu : r * l = l - u := by rw [hu]; ring
    unfold phi; rw [← hu]
    set S := ∑ t ∈ Finset.range m, u ^ t
    by_contra hc
    push Not at hc
    have : r * l * S * (1 - u) < 1 - u := by
      have := mul_lt_mul_of_pos_right (show r * l * S < 1 by linarith) (show 0 < 1 - u by linarith)
      linarith
    nlinarith

lemma exists_M {r l : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hl : 1 < l) :
    ∃ M, 0 ≤ phi r l M ∧ phi r l (M + 1) ≤ 0 := by
  classical
  obtain ⟨m, hm⟩ := phi_ev hr0 hr1 hl
  have h0 : phi r l 0 = 1 := by simp [phi]
  have hm1 : m ≠ 0 := by rintro rfl; rw [h0] at hm; linarith
  have hex : ∃ n, phi r l (n + 1) ≤ 0 := ⟨m - 1, by rwa [Nat.sub_add_cancel (by omega)]⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h, h0]; norm_num
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [Nat.sub_add_cancel h] at this; push Not at this; exact this.le

/-- Shortfall after `j` capped steps. -/
noncomputable def yc (x0 Rb c r d : ℝ) (j : ℕ) : ℝ := x0 - (if j = 0 then 0 else Rb) - j * c - r * j * d

lemma yc_step (x0 Rb c r d : ℝ) (j : ℕ) :
    yc x0 Rb c r d (j + 1) = yc x0 Rb c r d j - c - r * d - (if j = 0 then Rb else 0) := by
  unfold yc
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h; simp; ring
  · rw [ite_eq_right (Nat.succ_ne_zero j), ite_eq_right (Nat.pos_iff_ne_zero.1 h), ite_eq_right (Nat.pos_iff_ne_zero.1 h)]
    push_cast; ring

lemma xs_cap {s p x0 R r d : ℝ} (hp : p ≠ 0) (z : ℕ → ℝ) {j : ℕ} (hz : ∀ k < j, z k = d) :
    ∀ k ≤ j, xs s p x0 R r z k = yc x0 (R / p) (s / p) r d k := by
  intro k
  induction k with
  | zero => intro _; rw [xs_zero]; simp [yc]
  | succ k ih =>
    intro hk
    have h := xs_step (s := s) (x0 := x0) (R := R) (r := r) hp z k
    rw [hz k (by omega)] at h
    rw [yc_step]; have := ih (by omega); linarith

lemma xs_greedy {s p x0 R r w : ℝ} (hp : p ≠ 0) (z : ℕ → ℝ) {j K : ℕ} (hj : 1 ≤ j)
    (hw : xs s p x0 R r z j = w) (hz : ∀ i < K, z (j + i) = gw (1 - r) (s / p) 0 w i) :
    ∀ i ≤ K, xs s p x0 R r z (j + i) = gw (1 - r) (s / p) 0 w i := by
  intro i
  induction i with
  | zero => intro _; simpa [gw] using hw
  | succ i ih =>
    intro hi
    have h := xs_step (s := s) (x0 := x0) (R := R) (r := r) hp z (j + i)
    rw [ite_eq_right (by omega), hz i (by omega), ih (by omega)] at h
    rw [← add_assoc, gw0_succ]; linarith

/-- **C1, decay case (η > 0): the kernel is exact.** For `0 < κ < p` and `0 < η < 1` there is a
finite plan `z` (greedy, deadline, or capped-then-greedy) such that the kernel at `(R, ρ)` is exactly
`|e| ≤ X ∧ Σ_{k<n} λ^(k+1) z k ≤ X − e`. -/
theorem decay_exact (hκ0 : 0 < κ) (hκp : κ < p) (hs : 0 ≤ s) (hη0 : 0 < η) (hη1 : η < 1)
    (hd : 0 ≤ v - η * X) {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ) :
    ∃ (n : ℕ) (z : ℕ → ℝ), ∀ e, (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X) + s) p) ↔
      |e| ≤ X ∧ ∑ k ∈ Finset.range n, (1 - η)⁻¹ ^ (k + 1) * z k ≤ X - e := by
  classical
  have hp : 0 < p := hκ0.trans hκp
  have h1 : 0 < 1 - η := by linarith
  have hl : 1 < (1 - η)⁻¹ := (one_lt_inv₀ h1).2 (by linarith)
  have hr0 : 0 < κ / p := div_pos hκ0 hp
  have hr1 : κ / p < 1 := (div_lt_one hp).2 hκp
  obtain ⟨M, hM0, hM1⟩ := exists_M hr0 hr1 hl
  have hcc : 0 ≤ s / p := div_nonneg hs hp.le
  have hRb : 0 ≤ R / p := div_nonneg hR hp.le
  set r := κ / p with hr_def
  set d := v - η * X with hd_def
  set x0 := d - ρ with hx0
  set W := Wd r (s / p) M with hW
  have hW0 : 0 ≤ W := Wd_nonneg hr1 hcc M
  have hWz : Wd r (s / p) 0 = 0 := rfl
  by_cases hA : ∃ k, k ≤ M + 1 ∧ gw (1 - r) (s / p) (R / p) x0 k ≤ 0
  · have hex : ∃ k, gw (1 - r) (s / p) (R / p) x0 k ≤ 0 := hA.imp fun k hk => hk.2
    have hNM : Nat.find hex ≤ M + 1 := by
      obtain ⟨k, hk1, hk2⟩ := hA; exact (Nat.find_min' hex hk2).trans hk1
    have hpos : ∀ k < Nat.find hex, 0 ≤ gw (1 - r) (s / p) (R / p) x0 k :=
      fun k hk => le_of_lt (not_le.1 (Nat.find_min hex hk))
    have hφ : r * (1 - η)⁻¹ * ∑ t ∈ Finset.range (Nat.find hex - 1), ((1 - r) * (1 - η)⁻¹) ^ t ≤ 1 := by
      have := le_trans hM0 (phi_anti hr0.le hr1.le (by linarith) (show Nat.find hex - 1 ≤ M by omega))
      unfold phi at this; linarith
    exact ⟨Nat.find hex, gw (1 - r) (s / p) (R / p) x0, fun e =>
      greedy_exact hκ0.le hκp.le hp hs hη0.le hη1 hd hR hρ _ hpos (Nat.find_spec hex) hφ e⟩
  push Not at hA
  have hx0pos : 0 < x0 := by simpa [gw] using hA 0 (by omega)
  have hF0 : W < gw (1 - r) (s / p) (R / p) x0 1 := by
    by_contra hc; push Not at hc
    have := gwR_le hr1 hc M le_rfl
    rw [Nat.sub_self, hWz] at this
    have h2 := hA (1 + M) (by omega)
    linarith
  set y := yc x0 (R / p) (s / p) r d with hy
  have hy0 : y 0 = x0 := by simp [hy, yc]
  have hrd : 0 < r * d := mul_pos hr0 (by linarith)
  have hexj : ∃ j, y (j + 1) ≤ W := by
    obtain ⟨j, hj⟩ := exists_nat_gt (x0 / (r * d))
    refine ⟨j, ?_⟩
    have : x0 < j * (r * d) := by rwa [div_lt_iff₀ hrd] at hj
    rw [hy]; unfold yc; rw [ite_eq_right (Nat.succ_ne_zero j)]; push_cast
    have : 0 ≤ ((j : ℝ) + 1) * (s / p) := mul_nonneg (by positivity) hcc
    have e1 : r * ((j : ℝ) + 1) * d = (j : ℝ) * (r * d) + r * d := by ring
    linarith
  set j := Nat.find hexj with hj_def
  have hj1 : y (j + 1) ≤ W := Nat.find_spec hexj
  have hjprev : 1 ≤ j → W < y j := by
    intro h
    have := Nat.find_min hexj (show j - 1 < j by omega)
    rw [Nat.sub_add_cancel h] at this; exact not_le.1 this
  have hyj0 : 0 ≤ y j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, hy0]; linarith
    · linarith [hjprev h]
  have hystep := yc_step x0 (R / p) (s / p) r d j
  rw [← hy] at hystep
  have hxcap : ∀ z : ℕ → ℝ, (∀ k < j, z k = d) → ∀ k ≤ j, xs s p x0 R r z k = y k :=
    fun z hz => xs_cap hp.ne' z hz
  by_cases hB : W ≤ (1 - r) * y j - s / p - (if j = 0 then R / p else 0)
  · -- deadline plan: `j` capped steps, adjusting step `j`, then `M` greedy steps
    set zm := (y j - s / p - (if j = 0 then R / p else 0) - W) / r with hzm
    set z : ℕ → ℝ := fun k => if k < j then d else if k = j then zm
      else gw (1 - r) (s / p) 0 W (k - (j + 1)) with hz
    have hzc : ∀ k < j, z k = d := fun k hk => by simp only [hz]; rw [ite_eq_left hk]
    have hzj : z j = zm := by simp [hz]
    have hzt : ∀ i, z (j + 1 + i) = gw (1 - r) (s / p) 0 W i := fun i => by
      simp only [hz]; rw [ite_eq_right (by omega), ite_eq_right (by omega), show j + 1 + i - (j + 1) = i by omega]
    have hrzm : r * zm = y j - s / p - (if j = 0 then R / p else 0) - W := by
      rw [hzm]; field_simp
    have hxq : xs s p x0 R r z (j + 1) = W := by
      have h := xs_step (s := s) (x0 := x0) (R := R) (r := r) hp.ne' z j
      rw [hxcap z hzc j le_rfl, hzj] at h
      linarith
    have hxt := xs_greedy hp.ne' z (K := M) (by omega) hxq (fun i _ => hzt i)
    have hWM : gw (1 - r) (s / p) 0 W M = 0 := by
      rw [hW, gw0_W hr1 M M le_rfl, Nat.sub_self]; rfl
    refine ⟨j + 1 + M + 1, z, fun e =>
      deadline_exact hκ0 hκp hs hη0.le hη1 hd hR hρ (j + 1) M (by omega) z hM0 hM1 ?_ ?_ ?_ ?_ ?_ e⟩
    · intro k hk; exact hzc k (by omega)
    · rw [show j + 1 - 1 = j by omega, hxcap z hzc j le_rfl, hzj]
      have hyz : y j ≤ zm := by rw [hzm, le_div_iff₀ hr0]; linarith
      refine ⟨hyj0.trans hyz, hyz, ?_⟩
      rw [hzm, div_le_iff₀ hr0]; linarith
    · intro k hk1 hk2
      have h := hxt (k - (j + 1)) (by omega)
      have h' := hzt (k - (j + 1))
      rw [show j + 1 + (k - (j + 1)) = k by omega] at h h'
      rw [h, h']
    · rw [hzt M, hWM]
    · rw [hxt M le_rfl, hWM]
  · -- capped-then-greedy plan: `j` capped steps, then `M + 1` greedy steps
    push Not at hB
    have hj0 : j ≠ 0 := by
      intro h
      rw [h, hy0, ite_eq_left rfl] at hB
      have : gw (1 - r) (s / p) (R / p) x0 1 = (1 - r) * x0 - s / p - R / p := by simp [gw]
      linarith
    have hyjW : W < y j := hjprev (by omega)
    rw [ite_eq_right hj0, sub_zero] at hB
    have hyW1 : y j ≤ Wd r (s / p) (M + 1) := by
      have hb := Wd_back (c := s / p) hr1 M
      rw [← hW] at hb
      by_contra hc; push Not at hc
      have := mul_lt_mul_of_pos_left hc (show 0 < 1 - r by linarith)
      linarith
    set z : ℕ → ℝ := fun k => if k < j then d else gw (1 - r) (s / p) 0 (y j) (k - j) with hz
    have hzc : ∀ k < j, z k = d := fun k hk => by simp only [hz]; rw [ite_eq_left hk]
    have hzt : ∀ i, z (j + i) = gw (1 - r) (s / p) 0 (y j) i := fun i => by
      simp only [hz]; rw [ite_eq_right (by omega), show j + i - j = i by omega]
    have hxt := xs_greedy hp.ne' z (K := M + 1) (by omega) (hxcap z hzc j le_rfl) (fun i _ => hzt i)
    refine ⟨j + (M + 1), z, fun e =>
      capgreedy_exact hκ0 hκp hs hη0.le hη1 hd hR hρ j (M + 1) z (by rwa [Nat.add_sub_cancel]) hM1
        hzc ?_ ?_ ?_ e⟩
    · intro k hk1 hk2
      have h := hxt (k - j) (by omega)
      have h' := hzt (k - j)
      rw [show j + (k - j) = k by omega] at h h'
      rw [h, h']
    · intro k hk1 hk2
      have h' := hzt (k - j)
      rw [show j + (k - j) = k by omega] at h'
      rw [h']
      have := gw0_gt hr1 hyjW (k - j) (by omega)
      have := Wd_nonneg hr1 hcc (M - (k - j))
      linarith
    · rw [hxt (M + 1) le_rfl]
      have := gw0_le hr1 hyW1 (M + 1) le_rfl
      rwa [Nat.sub_self, hWz] at this

end OWRV.DecayValue
