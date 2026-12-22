/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.AnytimeDetect

/-!
# Value of information: when the agent has to learn which world it is in

`DetectNecessary.no_buy_fails` shows that capacity must be bought, but an agent could buy it in
advance, without detecting anything. Here buying in advance is ruled out.

Two worlds share the start state and the action set (`upkeepSys`, no decay, upkeep linear in
capacity, `c ρ = c₁ ρ`):
* world A: demand `w_A`, income `g_A`; holding capacity `ρ` costs `c₁ ρ` per step;
* world B: demand `w_B`, any income and upkeep.

`no_blind_plan`: if `g_A < c₁ w_B` (world A's income cannot pay for the capacity world B needs),
then **no action sequence fixed in advance** is safe forever in both worlds. In world B the error
forces the average capacity up to `w_B`; in world A the reserve forces it below `g_A / c₁`. A plan
fixed in advance has the same capacities in both worlds, so it fails in one of them. The agent's
own error is an observation: a policy that reacts to it is already a detector, and is not covered.

With information the agent survives both (instance, `κ = 1/2`, `c₁ = 1`, `X = 4`):
* `instA_hold`: in world A (demand `0`, capacity `1`, income `3/2`) holding is safe forever;
* `instB_cert`: in world B (demand rising to `2`, income `3`) the `DetectNecessary` certificate holds,
  so `nchain_survive` applies;
* `instA_hold` + `AnytimeDetect.fa_anytime`: in world A the detector raises a false alarm with
  probability at most `1/A` over the whole run, with no bound on its length;
* `inst_no_plan`: no plan fixed in advance survives both worlds, since `3/2 < 1 · 2`.

`no_blind_plan_at`: the same for a world B that is identical to world A for any number `T` of
steps and only then switches; before the switch nothing distinguishes the two worlds.

Scope: plans fixed in advance only; the income differs between the worlds after the switch (in
this model a world in which capacity `w_B` is affordable must have higher income than one in which
it is not, since upkeep is the same). Statements about the model.
-/

namespace OWRV.ValueOfInfo

open Finset Real OWRV.RecursiveViability OWRV.UpkeepConvex OWRV.UpkeepKernel
  OWRV.DetectNecessary OWRV.AgentChain

variable {X κ p : ℝ}

/-- Capacity held at step `j` under a fixed plan. It does not depend on the world. -/
def cap (a : ℕ → ℝ × {j : ℝ // 0 ≤ j}) (s : ℝ × ℝ × ℝ) : ℕ → ℝ
  | 0 => s.2.2
  | j + 1 => (a j).2.1

theorem traj_cap {g w : ℝ} {c : ℝ → ℝ} (a : ℕ → ℝ × {j : ℝ // 0 ≤ j}) (s : ℝ × ℝ × ℝ)
    (j : ℕ) : (traj X κ g p c w a s j).2.2 = cap a s j := by
  cases j <;> rfl

theorem cap_nonneg {a : ℕ → ℝ × {j : ℝ // 0 ≤ j}} {s : ℝ × ℝ × ℝ} (hs : 0 ≤ s.2.2) (j : ℕ) :
    0 ≤ cap a s j := by
  cases j with
  | zero => exact hs
  | succ j => exact (a j).2.2

/-- In any world the error is at least start + demand − capacity, summed. -/
theorem err_lower {g w : ℝ} {c : ℝ → ℝ} {a : ℕ → ℝ × {j : ℝ // 0 ≤ j}} {s : ℝ × ℝ × ℝ}
    (hs : 0 ≤ s.2.2) (k : ℕ) :
    s.1 + k * w - ∑ j ∈ range k, cap a s j ≤ (traj X κ g p c w a s k).1 := by
  induction k with
  | zero => simp [traj]
  | succ k ih =>
    have h0 : 0 ≤ (traj X κ g p c w a s k).2.2 := by rw [traj_cap]; exact cap_nonneg hs k
    have hc := (abs_le.mp (CoupledEndogenous.clip_abs (y := (a k).1) h0)).2
    rw [traj_cap] at hc
    simp only [traj, F_eq, sub_zero, one_mul, sum_range_succ]
    rw [traj_cap]
    push_cast; linarith

/-- In a world with upkeep `c₁ ρ`, the reserve is at most start + income − upkeep, summed. -/
theorem res_upper {g w c₁ : ℝ} (hκ : 0 ≤ κ) (hp : 0 ≤ p) {a : ℕ → ℝ × {j : ℝ // 0 ≤ j}}
    {s : ℝ × ℝ × ℝ} (k : ℕ) :
    (traj X κ g p (fun ρ => c₁ * ρ) w a s k).2.1 ≤
      s.2.1 + k * g - c₁ * ∑ j ∈ range k, cap a s j := by
  induction k with
  | zero => simp [traj]
  | succ k ih =>
    have h1 := mul_nonneg hκ (abs_nonneg (CoupledEndogenous.clip
      (traj X κ g p (fun ρ => c₁ * ρ) w a s k).2.2 (a k).1))
    have h2 := mul_nonneg hp (le_max_right ((a k).2.1 -
      (traj X κ g p (fun ρ => c₁ * ρ) w a s k).2.2) 0)
    have h3 := traj_cap (X := X) (κ := κ) (g := g) (p := p) (c := fun ρ => c₁ * ρ) (w := w) a s k
    simp only [traj, F_eq, sum_range_succ] at h1 h2 ⊢
    rw [h3] at h1 h2 ⊢
    push_cast; linarith

/-- **No plan fixed in advance survives both worlds** when world A cannot pay for world B's
capacity. -/
theorem no_blind_plan (hκ : 0 ≤ κ) (hp : 0 ≤ p) {wA gA c₁ wB gB : ℝ} {cB : ℝ → ℝ}
    (hc₁ : 0 ≤ c₁) (hgap : gA < c₁ * wB) (a : ℕ → ℝ × {j : ℝ // 0 ≤ j}) {s : ℝ × ℝ × ℝ}
    (hs : 0 ≤ s.2.2) :
    (∃ k, traj X κ gA p (fun ρ => c₁ * ρ) wA a s k ∉
        (upkeepSys 0 wA X κ gA p (fun ρ => c₁ * ρ)).K) ∨
      ∃ k, traj X κ gB p cB wB a s k ∉ (upkeepSys 0 wB X κ gB p cB).K := by
  by_contra hno
  simp only [not_or, not_exists, not_not] at hno
  obtain ⟨hA, hB⟩ := hno
  have hpos : 0 < c₁ * wB - gA := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((s.2.1 + c₁ * (X - s.1)) / (c₁ * wB - gA))
  rw [div_lt_iff₀ hpos] at hk
  have e1 := err_lower (X := X) (κ := κ) (g := gB) (p := p) (c := cB) (w := wB) (a := a) hs k
  have r1 := res_upper (X := X) (g := gA) (w := wA) (c₁ := c₁) hκ hp (a := a) (s := s) k
  obtain ⟨hBX, -, -⟩ := hB k
  obtain ⟨-, hAR, -⟩ := hA k
  have hBX' := (le_abs_self _).trans hBX
  have hsum : s.1 + k * wB - X ≤ ∑ j ∈ range k, cap a s j := by linarith
  have := mul_le_mul_of_nonneg_left hsum hc₁
  nlinarith

theorem traj_shift {g w : ℝ} {c : ℝ → ℝ} (a : ℕ → ℝ × {j : ℝ // 0 ≤ j}) (s : ℝ × ℝ × ℝ)
    (T k : ℕ) : traj X κ g p c w a s (T + k) =
      traj X κ g p c w (fun j => a (T + j)) (traj X κ g p c w a s T) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show traj X κ g p c w a s ((T + k) + 1) = _
    simp only [traj, ih]

/-- **Identical until `T`, then different:** no plan fixed in advance survives both world A and
the world that follows A for `T` steps and then switches to B, whatever `T` is. -/
theorem no_blind_plan_at (hκ : 0 ≤ κ) (hp : 0 ≤ p) {wA gA c₁ wB gB : ℝ} {cB : ℝ → ℝ}
    (hc₁ : 0 ≤ c₁) (hgap : gA < c₁ * wB) (a : ℕ → ℝ × {j : ℝ // 0 ≤ j}) {s : ℝ × ℝ × ℝ}
    (hs : 0 ≤ s.2.2) (T : ℕ) :
    (∃ k, traj X κ gA p (fun ρ => c₁ * ρ) wA a s k ∉
        (upkeepSys 0 wA X κ gA p (fun ρ => c₁ * ρ)).K) ∨
      ∃ k, traj X κ gB p cB wB (fun j => a (T + j))
        (traj X κ gA p (fun ρ => c₁ * ρ) wA a s T) k ∉ (upkeepSys 0 wB X κ gB p cB).K := by
  have hs' : 0 ≤ (traj X κ gA p (fun ρ => c₁ * ρ) wA a s T).2.2 := by
    rw [traj_cap]; exact cap_nonneg hs T
  rcases no_blind_plan (cB := cB) (gB := gB) hκ hp hc₁ hgap (fun j => a (T + j)) hs' with
    ⟨k, hk⟩ | h
  · exact Or.inl ⟨T + k, by rwa [traj_shift]⟩
  · exact Or.inr h

/-! ### Instance: with information both worlds are survivable, without it neither plan works -/

/-- World A: demand `0`, capacity `1`, income `3/2`, upkeep `ρ`; holding is safe forever. -/
theorem instA_hold {s : ℝ × ℝ × ℝ} (hρ : s.2.2 = 1) (he : 0 ≤ s.1) (heX : s.1 ≤ 4)
    (hR : 0 ≤ s.2.1) (k : ℕ) :
    (dstep 4 (1 / 2) (3 / 2) 1 (fun ρ => ρ) 1 zero_le_one 0 0)^[k] s ∈
      (upkeepSys 0 0 4 (1 / 2) (3 / 2) 1 (fun ρ => ρ)).K := by
  obtain ⟨h1, h2, h3, h4⟩ := hold_iter (X := 4) (κ := 1 / 2) (g := 3 / 2) (p := 1)
    (c := fun ρ => ρ) zero_le_one le_rfl zero_le_one (by norm_num) hρ he heX hR k
  have hk := Nat.cast_nonneg (α := ℝ) k
  refine mem_K h2 (h3.trans (max_le (by norm_num) (by nlinarith))) (by nlinarith)
    (by rw [h1]; norm_num)

/-- World B: demand `0 → 2`, capacity `1 → 2`, income `3`; the certificate holds for `W = 2`. -/
theorem instB_cert :
    Cert (nagent 4 (1 / 2) 3 1 (fun ρ => ρ) wI rI rI_nonneg) 4 2 (nY 4 1 wI rI) := by
  refine ncert (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ (by norm_num) ?_ ?_ <;> intro i <;>
    rcases i with _ | i <;> norm_num [wI, rI, q]

/-- No plan fixed in advance survives both worlds of the instance. -/
theorem inst_no_plan (a : ℕ → ℝ × {j : ℝ // 0 ≤ j}) {s : ℝ × ℝ × ℝ} (hs : 0 ≤ s.2.2) :
    (∃ k, traj 4 (1 / 2) (3 / 2) 1 (fun ρ => 1 * ρ) 0 a s k ∉
        (upkeepSys 0 0 4 (1 / 2) (3 / 2) 1 (fun ρ => 1 * ρ)).K) ∨
      ∃ k, traj 4 (1 / 2) 3 1 (fun ρ => ρ) 2 a s k ∉
        (upkeepSys 0 2 4 (1 / 2) 3 1 (fun ρ => ρ)).K :=
  no_blind_plan (by norm_num) (by norm_num) zero_le_one (by norm_num) a hs

/-! ### Every surviving policy must react to the switch

A policy of any kind (history-dependent, reacting to the error or the reserve) produces one action
sequence in each world. If it is causal, the two sequences agree before the switch, because nothing
differs before it. -/

theorem traj_congr {g w : ℝ} {c : ℝ → ℝ} {a b : ℕ → ℝ × {j : ℝ // 0 ≤ j}} (s : ℝ × ℝ × ℝ) :
    ∀ k, (∀ j < k, a j = b j) → traj X κ g p c w a s k = traj X κ g p c w b s k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    simp only [traj]
    rw [ih fun j hj => h j (by omega), h k (by omega)]

/-- **Detection is necessary:** if the quiet world cannot afford the other's capacity, any policy
that survives world A and the world that switches to B after `T` steps, and acts the same in both
before the switch, acts differently in them at some time `≥ T`. -/
theorem policy_must_differ (hκ : 0 ≤ κ) (hp : 0 ≤ p) {wA gA c₁ wB gB : ℝ} {cB : ℝ → ℝ}
    (hc₁ : 0 ≤ c₁) (hgap : gA < c₁ * wB) {s : ℝ × ℝ × ℝ} (hs : 0 ≤ s.2.2) {T : ℕ}
    (aA aB : ℕ → ℝ × {j : ℝ // 0 ≤ j})
    (hA : ∀ k, traj X κ gA p (fun ρ => c₁ * ρ) wA aA s k ∈
      (upkeepSys 0 wA X κ gA p (fun ρ => c₁ * ρ)).K)
    (hB : ∀ k, traj X κ gB p cB wB (fun j => aB (T + j))
      (traj X κ gA p (fun ρ => c₁ * ρ) wA aB s T) k ∈ (upkeepSys 0 wB X κ gB p cB).K)
    (hpre : ∀ j < T, aA j = aB j) : ∃ k, T ≤ k ∧ aA k ≠ aB k := by
  by_contra hno
  simp only [not_exists, not_and, not_not] at hno
  have heq : aA = aB := funext fun k => by
    rcases lt_or_ge k T with h | h
    · exact hpre k h
    · exact hno k h
  subst heq
  rcases no_blind_plan_at (cB := cB) (gB := gB) hκ hp hc₁ hgap aA hs T with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact hk (hA k)
  · exact hk (hB k)

/-- Income set by one rule for both worlds: `g(w) = 3/2 + (3/4) w`; the worlds differ only in
demand. -/
noncomputable def gRule (w : ℝ) : ℝ := 3 / 2 + 3 / 4 * w

/-- **Instance, same income rule:** world A (demand `0`) and world B (demand `2`) both earn
`gRule`; world A is survivable by holding, world B by the certified detect-and-buy agent, and any
policy surviving both acts differently in them after the switch. -/
theorem inst_policy {T : ℕ} (aA aB : ℕ → ℝ × {j : ℝ // 0 ≤ j}) {s : ℝ × ℝ × ℝ}
    (hs : 0 ≤ s.2.2)
    (hA : ∀ k, traj 4 (1 / 2) (gRule 0) 1 (fun ρ => 1 * ρ) 0 aA s k ∈
      (upkeepSys 0 0 4 (1 / 2) (gRule 0) 1 (fun ρ => 1 * ρ)).K)
    (hB : ∀ k, traj 4 (1 / 2) (gRule 2) 1 (fun ρ => ρ) 2 (fun j => aB (T + j))
      (traj 4 (1 / 2) (gRule 0) 1 (fun ρ => 1 * ρ) 0 aB s T) k ∈
        (upkeepSys 0 2 4 (1 / 2) (gRule 2) 1 (fun ρ => ρ)).K)
    (hpre : ∀ j < T, aA j = aB j) : ∃ k, T ≤ k ∧ aA k ≠ aB k :=
  policy_must_differ (by norm_num) (by norm_num) zero_le_one (by norm_num [gRule]) hs aA aB hA hB
    hpre

theorem gRule_inst : gRule 0 = 3 / 2 ∧ gRule 2 = 3 := by norm_num [gRule]

end OWRV.ValueOfInfo
