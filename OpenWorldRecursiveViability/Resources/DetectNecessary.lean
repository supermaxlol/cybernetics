/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.AgentChain

/-!
# A case where detection is necessary: capacity must be bought, and in time

`AgentChain`'s instance survives without detecting anything, because error feedback absorbs
every jump that fits inside its fixed capacity. Here demand rises past the capacity, so no
policy that keeps the old capacity can survive, and the agent has to notice the change and buy.
Model: `upkeepSys` without decay. Each step the agent answers its believed demand plus the
current error (`AgentChain.dstep`), and capacity bought now can be used from the next step.

One change, from regime demand `w` with capacity `r = w + μ` (`μ ≥ 0` spare) to demand
`w' = r + γ` (`γ > 0` excess):
* `blind_exact`: the old policy's error after `k + 1` steps is exactly `max e₀ μ + (k+1) γ`.
* `no_buy_fails`: **any** action sequence that never sets capacity above `r` leaves the safe set
  in finite time (error grows by at least `γ` per step). This covers playing the old policy
  forever (no detection) and every other policy that doesn't buy capacity.
* `alarm_late`: if the alarm comes after `n = d + 1` blind steps with `X < max e₀ μ + (n+1) γ`,
  the alarm state is outside the viability kernel of the new regime. Nothing the agent does from
  then on keeps it safe forever, whatever it buys.
* `alarm_early`: if `max e₀ μ + (n+1) γ ≤ X`, upkeep of the new demand is covered by income, and
  reserve plus income covers the purchase `p γ` (with response and old upkeep), the alarm state is
  in the kernel. For alarms after at least one step, and from a settled pre-change state
  (`e₀ ≤ μ`), the error condition `μ + (n+1) γ ≤ X` is therefore exact. The `+1` is the one-step
  lag before bought capacity can be used. The reserve conditions are only sufficient (the
  necessary side is `kern_necessary`).

Chain with a time-varying certificate (`ncert`): demands `w i`, capacities `r i` with
`w i ≤ r i ≤ w (i+1)`. The agent buys `r (i+1)` when its detector alarms. The certificate
`nY` has two kinds of start state: *settled* (capacity `r i` already bought, reserve `≥` the
next purchase cost `q i`) and *pending* (alarm came at the end of the last window, capacity still
`r (i-1)`, reserve covers both purchases). Sufficient conditions: the deadline
`max (X − (T−1) μᵢ) μᵢ + (W+1) γᵢ ≤ X` (the hold phase brings the error down to that max; once
`X ≤ T μᵢ` this is `μᵢ + (W+1) γᵢ ≤ X`, sharp by `alarm_late`; with `γᵢ = 0` it only needs
`μᵢ ≤ X`, so demand may stop rising), income covers upkeep at every `r i`, and the surplus saved in
`T − 1` hold steps pays the next purchase. `nchain_survive` plugs this into `chain_survive`.
`inst_cert` checks that the conditions can all hold with `κ > 0` (demand `0 → 2`, capacity
`1 → 2`, then constant; `X = 4`, `T = 4`, `W = 2`), and `inst_late` shows `W = 2` is the largest
window there: after three blind steps the alarm state is outside the kernel.

Scope: deterministic demand within each regime, demand only increases, errors stay `≥ 0`, one
fixed band `X`. The kernel side (`alarm_late`, `alarm_early`) is about the single post-change
regime held forever. The state space does not grow; new *kinds* of demand are not modelled.
Statements about the model.
-/

namespace OWRV.DetectNecessary

open Finset Real OWRV.DetectSurvive OWRV.ExpTail OWRV.ChangePoint OWRV.MultiChange
  OWRV.RecursiveViability OWRV.UpkeepConvex OWRV.UpkeepKernel OWRV.AgentChain

variable {X κ g p : ℝ} {c : ℝ → ℝ}

theorem clip_min {r y : ℝ} (hr : 0 ≤ r) (hy : 0 ≤ y) : CoupledEndogenous.clip r y = min r y := by
  unfold CoupledEndogenous.clip
  exact max_eq_right (by have := le_min hr hy; linarith)

theorem dstep_eq {w v r : ℝ} (hr : 0 ≤ r) {s : ℝ × ℝ × ℝ} (hρ : 0 ≤ s.2.2) (hy : 0 ≤ v + s.1) :
    dstep X κ g p c r hr w v s = (s.1 + w - min s.2.2 (v + s.1),
      s.2.1 + g - κ * min s.2.2 (v + s.1) - c s.2.2 - p * max (r - s.2.2) 0, r) := by
  simp only [dstep, F_eq, clip_min hρ hy, abs_of_nonneg (le_min hρ hy), sub_zero, one_mul]

/-- One step of the regime policy at its own capacity: the error drops by the spare `r − w`. -/
theorem hold_one {w r : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w) (hκ : 0 ≤ κ) {s : ℝ × ℝ × ℝ}
    (hρ : s.2.2 = r) (he : 0 ≤ s.1) :
    (dstep X κ g p c r hr w w s).2.2 = r ∧ 0 ≤ (dstep X κ g p c r hr w w s).1 ∧
      (dstep X κ g p c r hr w w s).1 ≤ max 0 (s.1 - (r - w)) ∧
      s.2.1 + (g - κ * r - c r) ≤ (dstep X κ g p c r hr w w s).2.1 := by
  rw [dstep_eq hr (by rw [hρ]; exact hr) (add_nonneg hw he), hρ]
  dsimp only
  simp only [sub_self, max_self, mul_zero, sub_zero]
  have h1 : min r (w + s.1) ≤ r := min_le_left _ _
  have h2 : min r (w + s.1) ≤ w + s.1 := min_le_right _ _
  refine ⟨trivial, by linarith, ?_, by nlinarith [mul_le_mul_of_nonneg_left h1 hκ]⟩
  rcases min_cases r (w + s.1) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

/-- One step of the old policy in the new regime: error `max e μ + γ`. -/
theorem blind_one {w w' r : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w) (hκ : 0 ≤ κ) {s : ℝ × ℝ × ℝ}
    (hρ : s.2.2 = r) (he : 0 ≤ s.1) :
    (dstep X κ g p c r hr w' w s).2.2 = r ∧
      (dstep X κ g p c r hr w' w s).1 = max s.1 (r - w) + (w' - r) ∧
      s.2.1 + (g - κ * r - c r) ≤ (dstep X κ g p c r hr w' w s).2.1 := by
  rw [dstep_eq hr (by rw [hρ]; exact hr) (add_nonneg hw he), hρ]
  dsimp only
  simp only [sub_self, max_self, mul_zero, sub_zero]
  have h1 : min r (w + s.1) ≤ r := min_le_left _ _
  refine ⟨trivial, ?_, by nlinarith [mul_le_mul_of_nonneg_left h1 hκ]⟩
  rcases le_total s.1 (r - w) with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]; ring
  · rw [max_eq_left h, min_eq_left (by linarith)]; ring

/-- The first step after detection: capacity is still the old `r`, the purchase is paid now. -/
theorem pend_one {w' r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (hrw : r ≤ w') (hrr : r ≤ r')
    {s : ℝ × ℝ × ℝ} (hρ : s.2.2 = r) (he : 0 ≤ s.1) :
    (dstep X κ g p c r' hr' w' w' s).2.2 = r' ∧
      (dstep X κ g p c r' hr' w' w' s).1 = s.1 + (w' - r) ∧
      s.2.1 + (g - κ * r - c r) - p * (r' - r) ≤ (dstep X κ g p c r' hr' w' w' s).2.1 := by
  rw [dstep_eq hr' (by rw [hρ]; exact hr) (by linarith), hρ,
    min_eq_left (by linarith : r ≤ w' + s.1), max_eq_left (by linarith : (0 : ℝ) ≤ r' - r)]
  dsimp only
  exact ⟨rfl, by ring, by linarith⟩

theorem hold_iter {w r : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w) (hwr : w ≤ r) (hκ : 0 ≤ κ) {E R0 : ℝ}
    {s : ℝ × ℝ × ℝ} (hρ : s.2.2 = r) (he : 0 ≤ s.1) (hE : s.1 ≤ E) (hR : R0 ≤ s.2.1) (k : ℕ) :
    ((dstep X κ g p c r hr w w)^[k] s).2.2 = r ∧ 0 ≤ ((dstep X κ g p c r hr w w)^[k] s).1 ∧
      ((dstep X κ g p c r hr w w)^[k] s).1 ≤ max 0 (E - k * (r - w)) ∧
      R0 + k * (g - κ * r - c r) ≤ ((dstep X κ g p c r hr w w)^[k] s).2.1 := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id, Nat.cast_zero, zero_mul, sub_zero, add_zero]
    exact ⟨hρ, he, hE.trans (le_max_right _ _), hR⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨g1, g2, g3, g4⟩ := hold_one (X := X) (g := g) (p := p) (c := c) hr hw hκ h1 h2
    rw [Function.iterate_succ_apply']
    refine ⟨g1, g2, g3.trans (max_le (le_max_left _ _) ?_), by push_cast; linarith⟩
    rcases le_total (E - k * (r - w)) 0 with h | h
    · rw [max_eq_left h] at h3
      exact le_max_of_le_left (by linarith)
    · rw [max_eq_right h] at h3
      exact le_max_of_le_right (by push_cast; linarith)

theorem blind_iter {w w' r : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w) (hrw : r ≤ w') (hκ : 0 ≤ κ) {R0 : ℝ}
    {s : ℝ × ℝ × ℝ} (hρ : s.2.2 = r) (he : 0 ≤ s.1) (hR : R0 ≤ s.2.1) (k : ℕ) :
    ((dstep X κ g p c r hr w' w)^[k] s).2.2 = r ∧
      s.1 + k * (w' - r) ≤ ((dstep X κ g p c r hr w' w)^[k] s).1 ∧
      ((dstep X κ g p c r hr w' w)^[k] s).1 ≤ max s.1 (r - w) + k * (w' - r) ∧
      R0 + k * (g - κ * r - c r) ≤ ((dstep X κ g p c r hr w' w)^[k] s).2.1 := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id, Nat.cast_zero, zero_mul, add_zero]
    exact ⟨hρ, le_rfl, le_max_left _ _, hR⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hk : 0 ≤ (k : ℝ) * (w' - r) := mul_nonneg (Nat.cast_nonneg k) (by linarith)
    obtain ⟨g1, g2, g4⟩ := blind_one (X := X) (g := g) (p := p) (c := c) (w' := w') hr hw hκ h1
      (by linarith)
    rw [Function.iterate_succ_apply']
    have hm : max ((dstep X κ g p c r hr w' w)^[k] s).1 (r - w) ≤
        max s.1 (r - w) + k * (w' - r) := max_le h3 (by linarith [le_max_right s.1 (r - w)])
    refine ⟨g1, ?_, ?_, by push_cast; linarith⟩
    · rw [g2]; push_cast; linarith [le_max_left ((dstep X κ g p c r hr w' w)^[k] s).1 (r - w)]
    · rw [g2]; push_cast; linarith

/-- **The old policy's error grows linearly once demand exceeds capacity.** -/
theorem blind_exact {w w' r : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w) (hrw : r ≤ w') (hκ : 0 ≤ κ)
    {s : ℝ × ℝ × ℝ} (hρ : s.2.2 = r) (he : 0 ≤ s.1) (k : ℕ) :
    ((dstep X κ g p c r hr w' w)^[k + 1] s).1 = max s.1 (r - w) + (k + 1) * (w' - r) := by
  induction k with
  | zero =>
    rw [zero_add, Function.iterate_one,
      (blind_one (X := X) (g := g) (p := p) (c := c) (w' := w') hr hw hκ hρ he).2.1]
    push_cast; ring
  | succ k ih =>
    obtain ⟨h1, h2, -, -⟩ := blind_iter (X := X) (g := g) (p := p) (c := c) hr hw hrw hκ hρ he
      (le_refl s.2.1) (k + 1)
    have hk : 0 ≤ ((k : ℝ) + 1) * (w' - r) := mul_nonneg (by positivity) (by linarith)
    rw [Function.iterate_succ_apply',
      (blind_one (X := X) (g := g) (p := p) (c := c) (w' := w') hr hw hκ h1
        (by push_cast at h2; nlinarith)).2.1, ih,
      max_eq_left (by linarith [le_max_right s.1 (r - w)])]
    push_cast; ring

/-! ### No purchase, no survival -/

/-- The trajectory under an arbitrary action sequence in a fixed regime. -/
noncomputable def traj (X κ g p : ℝ) (c : ℝ → ℝ) (w : ℝ) (a : ℕ → ℝ × {j : ℝ // 0 ≤ j})
    (s : ℝ × ℝ × ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => s
  | k + 1 => (upkeepSys 0 w X κ g p c).F (traj X κ g p c w a s k) (a k) ()

theorem no_buy_error {w rb : ℝ} {a : ℕ → ℝ × {j : ℝ // 0 ≤ j}} {s : ℝ × ℝ × ℝ}
    (hs0 : 0 ≤ s.2.2) (hs : s.2.2 ≤ rb) (ha : ∀ k, (a k).2.1 ≤ rb) (k : ℕ) :
    0 ≤ (traj X κ g p c w a s k).2.2 ∧ (traj X κ g p c w a s k).2.2 ≤ rb ∧
      s.1 + k * (w - rb) ≤ (traj X κ g p c w a s k).1 := by
  induction k with
  | zero => simp only [traj, Nat.cast_zero, zero_mul, add_zero]; exact ⟨hs0, hs, le_rfl⟩
  | succ k ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have hc := (abs_le.mp (CoupledEndogenous.clip_abs (y := (a k).1) h0)).2
    simp only [traj, F_eq, sub_zero, one_mul]
    refine ⟨(a k).2.2, ha k, ?_⟩
    push_cast; linarith

/-- **Without buying capacity above `rb`, every policy fails** once demand exceeds `rb`. -/
theorem no_buy_fails {w rb : ℝ} (hgap : rb < w) {a : ℕ → ℝ × {j : ℝ // 0 ≤ j}}
    {s : ℝ × ℝ × ℝ} (hs0 : 0 ≤ s.2.2) (hs : s.2.2 ≤ rb) (ha : ∀ k, (a k).2.1 ≤ rb) :
    ∃ k, traj X κ g p c w a s k ∉ (upkeepSys 0 w X κ g p c).K := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((X - s.1) / (w - rb))
  refine ⟨k, fun hK => ?_⟩
  have h := (no_buy_error (X := X) (κ := κ) (g := g) (p := p) (c := c) (w := w) hs0 hs ha k).2.2
  have hpos : 0 < w - rb := sub_pos.mpr hgap
  have h' : X - s.1 < k * (w - rb) := by rwa [div_lt_iff₀ hpos] at hk
  obtain ⟨hX, -, -⟩ := hK
  linarith [le_abs_self (traj X κ g p c w a s k).1]

/-! ### The alarm deadline is exact -/

/-- A state whose error plus the excess exceeds the band is not viable in the new regime. -/
theorem late_not_kern (hκ : 0 ≤ κ) (hp : 0 ≤ p) {w' rb : ℝ} {s : ℝ × ℝ × ℝ} (hρ : s.2.2 = rb)
    (hlate : X < s.1 + (w' - rb)) : s ∉ Kern (upkeepSys 0 w' X κ g p c) := by
  intro hs
  obtain ⟨-, -, -, hm, -⟩ := kern_necessary hκ hp hs
  have h := (le_max_right _ _).trans hm
  simp only [sub_zero, one_mul] at h
  rw [hρ] at h
  linarith

/-- A state within one excess of the band, able to pay the purchase, is viable. -/
theorem early_kern (hκ : 0 ≤ κ) {w' rb : ℝ} (hrb : 0 ≤ rb) (hrw : rb ≤ w')
    (hg : κ * w' + c w' ≤ g) {s : ℝ × ℝ × ℝ} (hρ : s.2.2 = rb) (he : 0 ≤ s.1)
    (hearly : s.1 + (w' - rb) ≤ X) (hR : 0 ≤ s.2.1)
    (hpay : κ * w' + c rb + p * (w' - rb) ≤ s.2.1 + g) :
    s ∈ Kern (upkeepSys 0 w' X κ g p c) := by
  have hmm : m 0 w' X s.1 = max 0 (s.1 + w' - X) := by simp only [m, sub_zero, one_mul]
  refine kern_sufficient (η := 0) (v := w') le_rfl zero_le_one
    (by rw [zero_mul, sub_zero]; linarith) hκ (by rw [zero_mul, sub_zero]; exact hg)
    (abs_le.mpr ⟨by linarith, by linarith⟩) hR (by rw [hρ]; exact hrb) ?_ ?_
  · rw [hmm, hρ]; exact max_le hrb (by linarith)
  · rw [hmm, hρ, zero_mul, sub_zero, max_eq_left (by linarith : (0 : ℝ) ≤ w' - rb)]
    have : max 0 (s.1 + w' - X) ≤ w' := max_le (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left this hκ]

/-- **Late alarm:** after `d + 1` blind steps with `X < max e₀ μ + (d+2) γ`, no continuation
(whatever it buys) stays safe forever. -/
theorem alarm_late (hκ : 0 ≤ κ) (hp : 0 ≤ p) {w w' r : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w)
    (hrw : r ≤ w') {s : ℝ × ℝ × ℝ} (hρ : s.2.2 = r) (he : 0 ≤ s.1) (d : ℕ)
    (hlate : X < max s.1 (r - w) + (d + 2) * (w' - r)) :
    (dstep X κ g p c r hr w' w)^[d + 1] s ∉ Kern (upkeepSys 0 w' X κ g p c) := by
  refine late_not_kern hκ hp
    (blind_iter (X := X) (g := g) (p := p) (c := c) hr hw hrw hκ hρ he le_rfl (d + 1)).1 ?_
  rw [blind_exact hr hw hrw hκ hρ he d]
  linarith

/-- **Early alarm:** with `max e₀ μ + (d+2) γ ≤ X` and the purchase affordable, the alarm state
after `d + 1` blind steps is viable in the new regime. -/
theorem alarm_early (hκ : 0 ≤ κ) {w w' r : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w) (hrw : r ≤ w')
    (hS : κ * r + c r ≤ g) (hg : κ * w' + c w' ≤ g) {s : ℝ × ℝ × ℝ} (hρ : s.2.2 = r)
    (he : 0 ≤ s.1) (hR : 0 ≤ s.2.1) (hpay : κ * w' + c r + p * (w' - r) ≤ s.2.1 + g) (d : ℕ)
    (hearly : max s.1 (r - w) + (d + 2) * (w' - r) ≤ X) :
    (dstep X κ g p c r hr w' w)^[d + 1] s ∈ Kern (upkeepSys 0 w' X κ g p c) := by
  obtain ⟨h1, h2, -, h4⟩ :=
    blind_iter (X := X) (g := g) (p := p) (c := c) hr hw hrw hκ hρ he le_rfl (d + 1)
  have hγ : 0 ≤ ((d : ℝ) + 1) * (w' - r) := mul_nonneg (by positivity) (by linarith)
  have hS' : 0 ≤ ((d + 1 : ℕ) : ℝ) * (g - κ * r - c r) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have he' := blind_exact (X := X) (g := g) (p := p) (c := c) hr hw hrw hκ hρ he d
  push_cast at h2 h4 hS'
  refine early_kern hκ hr hrw hg h1 (by linarith) ?_ (by linarith) (by linarith)
  rw [he']; linarith

/-! ### A chain of rising demands with a time-varying certificate -/

/-- The agent: `hold i` answers `w i` plus error and keeps (or buys) capacity `r i`;
`blind i` still does that while demand is already `w (i+1)`. -/
noncomputable def nagent (X κ g p : ℝ) (c : ℝ → ℝ) (w r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i) :
    Agent (ℝ × ℝ × ℝ) where
  hold i := dstep X κ g p c (r i) (hr i) (w i) (w i)
  blind i := dstep X κ g p c (r i) (hr i) (w (i + 1)) (w i)
  K i := (upkeepSys 0 (w i) X κ g p c).K

/-- Cost of the purchase from `r i` to `r (i+1)`. -/
def q (p : ℝ) (r : ℕ → ℝ) (i : ℕ) : ℝ := p * (r (i + 1) - r i)

/-- Capacity `r i` in place, error in `[0, X]`, reserve at least `Q`. -/
def Settled (X : ℝ) (r : ℕ → ℝ) (Q : ℝ) (i : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {s | s.2.2 = r i ∧ 0 ≤ s.1 ∧ s.1 ≤ X ∧ Q ≤ s.2.1}

/-- The certificate: settled, or (after an alarm at the end of the previous window) still at the
old capacity with room for one more step and reserve for both purchases. -/
def nY (X p : ℝ) (w r : ℕ → ℝ) : ℕ → Set (ℝ × ℝ × ℝ)
  | 0 => Settled X r (q p r 0) 0
  | i + 1 => Settled X r (q p r (i + 1)) (i + 1) ∪
      {s | s.2.2 = r i ∧ 0 ≤ s.1 ∧ s.1 + (w (i + 1) - r i) ≤ X ∧
        q p r i + q p r (i + 1) ≤ s.2.1}

theorem mem_K {v : ℝ} {s : ℝ × ℝ × ℝ} (he : 0 ≤ s.1) (heX : s.1 ≤ X) (hR : 0 ≤ s.2.1)
    (hρ : 0 ≤ s.2.2) : s ∈ (upkeepSys 0 v X κ g p c).K :=
  ⟨abs_le.mpr ⟨by linarith, heX⟩, hR, hρ⟩

section Chain

variable {w r : ℕ → ℝ} {hr : ∀ i, 0 ≤ r i}

theorem q_nonneg (hp : 0 ≤ p) (hwr : ∀ i, w i ≤ r i) (hrw : ∀ i, r i ≤ w (i + 1)) (i : ℕ) :
    0 ≤ q p r i :=
  mul_nonneg hp (by linarith [hwr (i + 1), hrw i])

/-- From any certificate state, one step of `hold i` is settled. -/
theorem entry (hκ : 0 ≤ κ) (hw : ∀ i, 0 ≤ w i) (hwr : ∀ i, w i ≤ r i)
    (hrw : ∀ i, r i ≤ w (i + 1)) (hg : ∀ i, κ * r i + c (r i) ≤ g) {i : ℕ}
    {s : ℝ × ℝ × ℝ} (hs : s ∈ nY X p w r i) :
    dstep X κ g p c (r i) (hr i) (w i) (w i) s ∈ Settled X r (q p r i) i := by
  have settled : ∀ j, ∀ t ∈ Settled X r (q p r j) j,
      dstep X κ g p c (r j) (hr j) (w j) (w j) t ∈ Settled X r (q p r j) j := by
    rintro j t ⟨hρ, he, heX, hR⟩
    obtain ⟨g1, g2, g3, g4⟩ := hold_one (X := X) (g := g) (p := p) (c := c) (hr j) (hw j) hκ hρ he
    have hX : 0 ≤ X := he.trans heX
    exact ⟨g1, g2, g3.trans (max_le hX (by linarith [hwr j])), by linarith [hg j]⟩
  cases i with
  | zero => exact settled 0 s hs
  | succ j =>
    rcases hs with hs | ⟨hρ, he, heX, hR⟩
    · exact settled (j + 1) s hs
    · obtain ⟨g1, g2, g4⟩ := pend_one (X := X) (κ := κ) (g := g) (p := p) (c := c) (hr j)
        (hr (j + 1)) (hrw j) (by linarith [hrw j, hwr (j + 1)]) hρ he
      have hgj := hg j
      unfold q at hR ⊢
      exact ⟨g1, by rw [g2]; linarith [hrw j], by rw [g2]; exact heX, by linarith⟩

/-- **The time-varying certificate.** -/
theorem ncert (hκ : 0 ≤ κ) (hp : 0 ≤ p) (hw : ∀ i, 0 ≤ w i) (hwr : ∀ i, w i ≤ r i)
    (hrw : ∀ i, r i ≤ w (i + 1)) (hg : ∀ i, κ * r i + c (r i) ≤ g) {T W : ℕ} (hT1 : 1 ≤ T)
    (hdead : ∀ i, max (X - ((T : ℝ) - 1) * (r i - w i)) (r i - w i) +
      (W + 1) * (w (i + 1) - r i) ≤ X)
    (hsave : ∀ i, q p r (i + 1) ≤ ((T : ℝ) - 1) * (g - κ * r i - c (r i))) :
    Cert (nagent X κ g p c w r hr) T W (nY X p w r) := by
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  intro i s hs d hd
  have hμ : 0 ≤ r i - w i := by linarith [hwr i]
  have hγ : 0 ≤ w (i + 1) - r i := by linarith [hrw i]
  have hS : 0 ≤ g - κ * r i - c (r i) := by linarith [hg i]
  have hqi := q_nonneg hp hwr hrw i
  have hqi' := q_nonneg hp hwr hrw (i + 1)
  have hdd := hdead i
  rw [Nat.cast_succ, add_sub_cancel_right] at hdd
  have hsv := hsave i
  push_cast at hsv
  have hdW : (d : ℝ) ≤ W := by exact_mod_cast hd
  -- hold phase
  obtain ⟨e1, e2, e3, e4⟩ := entry (hr := hr) hκ hw hwr hrw hg hs
  have hX : 0 ≤ X := e2.trans e3
  have hH := hold_iter (X := X) (g := g) (p := p) (c := c) (hr i) (hw i) (hwr i) hκ e1 e2 e3 e4
  set h0 := dstep X κ g p c (r i) (hr i) (w i) (w i) s with hh0
  have hhold : ∀ k, (dstep X κ g p c (r i) (hr i) (w i) (w i))^[k + 1] s =
      (dstep X κ g p c (r i) (hr i) (w i) (w i))^[k] h0 := fun k =>
    Function.iterate_succ_apply _ _ _
  obtain ⟨a1, a2, a3, a4⟩ := hH T'
  set a := (dstep X κ g p c (r i) (hr i) (w i) (w i))^[T'] h0 with ha
  -- blind phase
  have hB := blind_iter (X := X) (g := g) (p := p) (c := c) (w' := w (i + 1)) (hr i) (hw i)
    (hrw i) hκ a1 a2 a4
  have hM : max a.1 (r i - w i) ≤ max (X - T' * (r i - w i)) (r i - w i) :=
    max_le (a3.trans (max_le (hμ.trans (le_max_right _ _)) (le_max_left _ _))) (le_max_right _ _)
  obtain ⟨b1, b2, b3, b4⟩ := hB d
  replace b3 := b3.trans (add_le_add hM le_rfl)
  have hTS : 0 ≤ (T' : ℝ) * (g - κ * r i - c (r i)) := mul_nonneg (Nat.cast_nonneg _) hS
  have hdS : 0 ≤ (d : ℝ) * (g - κ * r i - c (r i)) := mul_nonneg (Nat.cast_nonneg _) hS
  have hb0 : 0 ≤ ((dstep X κ g p c (r i) (hr i) (w (i + 1)) (w i))^[d] a).1 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hγ; linarith
  set b := (dstep X κ g p c (r i) (hr i) (w (i + 1)) (w i))^[d] a with hb
  have hbγ : b.1 + (w (i + 1) - r i) ≤ X := by
    have := mul_le_mul_of_nonneg_right hdW hγ; linarith
  have hbR : q p r i + T' * (g - κ * r i - c (r i)) ≤ b.2.1 := by linarith
  -- next hold phase: first step pays the purchase
  obtain ⟨c1, c2, c4⟩ := pend_one (X := X) (κ := κ) (g := g) (p := p) (c := c) (hr i)
    (hr (i + 1)) (hrw i) (by linarith [hrw i, hwr (i + 1)]) b1 hb0
  have hc0 : 0 ≤ (dstep X κ g p c (r (i + 1)) (hr (i + 1)) (w (i + 1)) (w (i + 1)) b).1 := by
    rw [c2]; linarith
  have hcX : (dstep X κ g p c (r (i + 1)) (hr (i + 1)) (w (i + 1)) (w (i + 1)) b).1 ≤ X := by
    rw [c2]; exact hbγ
  have hcR : q p r (i + 1) ≤
      (dstep X κ g p c (r (i + 1)) (hr (i + 1)) (w (i + 1)) (w (i + 1)) b).2.1 := by
    unfold q at hbR hsv ⊢; linarith
  have hN := hold_iter (X := X) (g := g) (p := p) (c := c) (hr (i + 1)) (hw (i + 1))
    (hwr (i + 1)) hκ c1 hc0 hcX hcR
  have hS1 : 0 ≤ g - κ * r (i + 1) - c (r (i + 1)) := by linarith [hg (i + 1)]
  have hnext : ∀ k, (dstep X κ g p c (r (i + 1)) (hr (i + 1)) (w (i + 1)) (w (i + 1)))^[k + 1] b
      ∈ Settled X r (q p r (i + 1)) (i + 1) := by
    intro k
    rw [Function.iterate_succ_apply]
    obtain ⟨n1, n2, n3, n4⟩ := hN k
    have hkS := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hS1
    have hkμ := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (show 0 ≤ r (i + 1) - w (i + 1) by
      linarith [hwr (i + 1)])
    exact ⟨n1, n2, n3.trans (max_le hX (by linarith)), by linarith⟩
  refine ⟨⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩, ?_⟩
  · -- hold phase safety
    show (dstep X κ g p c (r i) (hr i) (w i) (w i))^[k] s ∈ (upkeepSys 0 (w i) X κ g p c).K
    rcases k with _ | k
    · rw [Function.iterate_zero, id]
      cases i with
      | zero =>
        obtain ⟨hρ, he, heX, hR⟩ := hs
        exact mem_K he heX (hqi.trans hR) (by rw [hρ]; exact hr 0)
      | succ j =>
        rcases hs with ⟨hρ, he, heX, hR⟩ | ⟨hρ, he, heX, hR⟩
        · exact mem_K he heX (hqi.trans hR) (by rw [hρ]; exact hr _)
        · have hγj : 0 ≤ w (j + 1) - r j := by linarith [hrw j]
          exact mem_K he (by linarith) (by linarith [q_nonneg hp hwr hrw j]) (by rw [hρ]; exact hr _)
    · rw [hhold k]
      obtain ⟨n1, n2, n3, n4⟩ := hH k
      have hkS := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hS
      have hkμ := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hμ
      have hle : max 0 (X - k * (r i - w i)) ≤ X := max_le hX (by linarith)
      exact mem_K (v := w i) n2 (n3.trans hle) (by linarith) (by rw [n1]; exact hr i)
  · -- blind phase safety
    show (dstep X κ g p c (r i) (hr i) (w (i + 1)) (w i))^[k] a ∈
      (upkeepSys 0 (w (i + 1)) X κ g p c).K
    obtain ⟨k1, k2, k3, k4⟩ := hB k
    replace k3 := k3.trans (add_le_add hM le_rfl)
    have hkW : (k : ℝ) ≤ W := by exact_mod_cast hk.trans hd
    have hkγ := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hγ
    have hkS := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hS
    have hkWγ := mul_le_mul_of_nonneg_right hkW hγ
    exact mem_K (v := w (i + 1)) (by linarith) (by linarith) (by linarith) (by rw [k1]; exact hr i)
  · -- next hold phase safety
    show (dstep X κ g p c (r (i + 1)) (hr (i + 1)) (w (i + 1)) (w (i + 1)))^[k] b ∈
      (upkeepSys 0 (w (i + 1)) X κ g p c).K
    rcases k with _ | k
    · rw [Function.iterate_zero, id]
      exact mem_K (v := w (i + 1)) hb0 (by linarith) (by linarith) (by rw [b1]; exact hr i)
    · obtain ⟨n1, n2, n3, n4⟩ := hnext k
      exact mem_K (v := w (i + 1)) n2 n3 (hqi'.trans n4) (by rw [n1]; exact hr _)
  · -- the end state is in the next certificate set
    show (dstep X κ g p c (r (i + 1)) (hr (i + 1)) (w (i + 1)) (w (i + 1)))^[W - d] b ∈
      nY X p w r (i + 1)
    rcases hWd : W - d with _ | n
    · rw [Function.iterate_zero, id]
      exact Or.inr ⟨b1, hb0, hbγ, by linarith⟩
    · exact Or.inl (hnext n)

/-- **Survival probability for the chain where detection is necessary.** -/
theorem nchain_survive {Ω : Type*} [Fintype Ω] {m T W : ℕ} {μ ν : Fin m → Ω → ℝ}
    (hμ0 : ∀ i ω, 0 < μ i ω) (hν0 : ∀ i ω, 0 < ν i ω) (hsμ : ∀ i, ∑ ω, μ i ω = 1)
    (hsν : ∀ i, ∑ ω, ν i ω = 1) (L : Fin m → ℝ)
    (hκ : 0 ≤ κ) (hp : 0 ≤ p) (hw : ∀ i, 0 ≤ w i) (hwr : ∀ i, w i ≤ r i)
    (hrw : ∀ i, r i ≤ w (i + 1)) (hg : ∀ i, κ * r i + c (r i) ≤ g) (hT1 : 1 ≤ T)
    (hdead : ∀ i, max (X - ((T : ℝ) - 1) * (r i - w i)) (r i - w i) +
      (W + 1) * (w (i + 1) - r i) ≤ X)
    (hsave : ∀ i, q p r (i + 1) ≤ ((T : ℝ) - 1) * (g - κ * r i - c (r i)))
    {s₀ : ℝ × ℝ × ℝ} (h0 : s₀ ∈ nY X p w r 0) :
    1 - ∑ i, ((T + 1) * exp (-L i) + exp (L i / 2) * bc (μ i) (ν i) ^ W) ≤
      probMulti ν μ (fun x : Fin m → (Fin T → Ω) × (Fin W → Ω) => ∀ i : Fin m,
        (¬ calarm (μ i) (ν i) (L i) T 0 (x i).1 ∧
          calarm (μ i) (ν i) (L i) W (cstate (μ i) (ν i) T 0 (x i).1) (x i).2) ∧
        EpochSafe (nagent X κ g p c w r hr) T W i (delays μ ν L x i)
          (run (nagent X κ g p c w r hr) T W (delays μ ν L x) s₀ i)) :=
  chain_survive hμ0 hν0 hsμ hsν L
    (ncert hκ hp hw hwr hrw hg hT1 hdead hsave) h0

end Chain

/-! ### A concrete instance with `κ > 0` -/

/-- Demand `0` then `2`. -/
def wI (i : ℕ) : ℝ := if i = 0 then 0 else 2

/-- Capacity `1` then `2`: one rise past capacity, then constant. -/
def rI (i : ℕ) : ℝ := if i = 0 then 1 else 2

theorem rI_nonneg (i : ℕ) : 0 ≤ rI i := by unfold rI; split_ifs <;> norm_num

/-- With `X = 4`, `κ = 1`, `g = 2`, `p = 1`, `c = 0`, `T = 4`, the certificate holds for alarm
delays up to `W = 2`. -/
theorem inst_cert :
    Cert (nagent 4 1 2 1 (fun _ => 0) wI rI rI_nonneg) 4 2 (nY 4 1 wI rI) := by
  refine ncert (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ (by norm_num) ?_ ?_ <;> intro i <;>
    rcases i with _ | i <;> norm_num [wI, rI, q]

/-- In the same instance an alarm after three blind steps is too late: from capacity `1`, the
alarm state is outside the kernel of the demand-`2` regime, whatever is done afterwards. -/
theorem inst_late {s : ℝ × ℝ × ℝ} (hρ : s.2.2 = 1) (he : 0 ≤ s.1) :
    (dstep 4 1 2 1 (fun _ => 0) 1 zero_le_one 2 0)^[2 + 1] s ∉
      Kern (upkeepSys 0 2 4 1 2 1 (fun _ => 0)) := by
  refine alarm_late (by norm_num) (by norm_num) zero_le_one le_rfl (by norm_num) hρ he 2 ?_
  have := le_max_right s.1 (1 - 0)
  push_cast; linarith

end OWRV.DetectNecessary
