/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.AnytimeChain

/-!
# One agent, all the pieces

A single minimal model with:
1. worlds that change at unknown times and look alike until observations separate them (each
   change is an `AnytimeChain.Epoch` with history-dependent laws `μ`, `ν`);
2. an anytime detector that decides when to act (the agent switches capacity at the alarm);
3. capacity with recurring upkeep: capacity `k` costs `κ k` per step; income `G v` depends on
   demand `v`;
4. too little capacity accumulates unmet demand (`e`), too much drains the reserve (`r`);
5. new demands arriving during operation: epoch `i` has `n i` components, each costing `c` per
   step; sensing costs `σ` per step;
6. one survival objective: the probability that some epoch has a false alarm, a miss, or an unsafe
   state (`|e| > X` or `r < 0`).

Results:
* `integrated_survival`: failure probability `≤ ∑ₑ (1/Aₑ + √(Aₑ(T₀+1)(T₀+2)) βₑ^(W+1))` under
  explicit budget conditions (`cert`).
* `never_detect_rise`, `never_detect_drop`: an agent that never switches fails — rising demand
  accumulates unmet demand without bound; falling demand with old capacity drains the reserve.
* `fixed_fails`: preparing in advance with one fixed capacity fails in one of two worlds whenever
  the high capacity is unaffordable on low-demand income.
* `inst_survival`, `inst_fixed_fails`, `inst_never_detect_fails`: one instance (demand alternating
  `0, 1`, components growing to `3`) where all three hold at once: the detecting agent has the
  bound, fixed preparation fails, never switching fails.

Not covered: the optimal adaptive policy is not computed or compared; sensing is always on (its cost
is paid every step) rather than chosen; capacity switches only at alarms; the component count is a
known schedule `n i`. Statements about the model.
-/

namespace OWRV.Integrated

open OWRV.AgentChain OWRV.AnytimeChain

/-- Parameters: demand per epoch, components per epoch, income rule, costs, error bound. -/
structure Params where
  v : ℕ → ℝ
  n : ℕ → ℕ
  G : ℝ → ℝ
  κ : ℝ
  c : ℝ
  σ : ℝ
  X : ℝ

variable (P : Params)

/-- Net income per step with capacity `k`, demand `v`, `m` components. -/
def surplus (k v : ℝ) (m : ℕ) : ℝ := P.G v - P.κ * k - P.c * m - P.σ

/-- One step: unmet demand accumulates if capacity is short (and is cleared otherwise); the reserve
gains the surplus. -/
noncomputable def stepI (k v : ℝ) (m : ℕ) (s : ℝ × ℝ) : ℝ × ℝ :=
  (if v ≤ k then 0 else s.1 + (v - k), s.2 + surplus P k v m)

/-- The safe set. -/
def Kset : Set (ℝ × ℝ) := {s | |s.1| ≤ P.X ∧ 0 ≤ s.2}

/-- The agent: matched capacity while holding, old capacity in the new world while blind. -/
noncomputable def agent : Agent (ℝ × ℝ) where
  hold i := stepI P (P.v i) (P.v i) (P.n i)
  blind i := stepI P (P.v i) (P.v (i + 1)) (P.n (i + 1))
  K _ := Kset P

/-- Surplus while matched in epoch `i`. -/
def a (i : ℕ) : ℝ := surplus P (P.v i) (P.v i) (P.n i)

/-- Surplus while blind after change `i`. -/
def b (i : ℕ) : ℝ := surplus P (P.v i) (P.v (i + 1)) (P.n (i + 1))

variable {P}

theorem iter_r {k v : ℝ} {m : ℕ} (s : ℝ × ℝ) (j : ℕ) :
    ((stepI P k v m)^[j] s).2 = s.2 + j * surplus P k v m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simp only [stepI, ih]; push_cast; ring

theorem iter_e_match {k v : ℝ} {m : ℕ} (hv : v ≤ k) (s : ℝ × ℝ) (j : ℕ) :
    ((stepI P k v m)^[j + 1] s).1 = 0 := by
  rw [Function.iterate_succ_apply']
  simp [stepI, hv]

theorem iter_e_short {k v : ℝ} {m : ℕ} (hv : k < v) (s : ℝ × ℝ) (j : ℕ) :
    ((stepI P k v m)^[j] s).1 = s.1 + j * (v - k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simp only [stepI, not_le.mpr hv, ↓reduceIte, ih]; push_cast; ring

theorem iter_e_bound {k v D : ℝ} {m : ℕ} (hD : |v - k| ≤ D) (s : ℝ × ℝ) (j : ℕ) :
    |((stepI P k v m)^[j] s).1| ≤ |s.1| + j * D := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hD
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simp only [stepI]
    push_cast
    split_ifs
    · rw [abs_zero]; positivity
    · calc |((stepI P k v m)^[j] s).1 + (v - k)|
          ≤ |((stepI P k v m)^[j] s).1| + |v - k| := abs_add_le _ _
        _ ≤ |s.1| + j * D + D := add_le_add ih hD
        _ = |s.1| + (j + 1) * D := by ring

/-- Holding keeps a state that is within `B` and solvent within `B` and solvent. -/
theorem hold_good {i : ℕ} (ha : 0 ≤ a P i) {B : ℝ} (hB : 0 ≤ B) {y : ℝ × ℝ}
    (hy : |y.1| ≤ B ∧ 0 ≤ y.2) (k : ℕ) :
    |(((agent P).hold i)^[k] y).1| ≤ B ∧ 0 ≤ (((agent P).hold i)^[k] y).2 := by
  cases k with
  | zero => exact hy
  | succ k =>
    refine ⟨?_, ?_⟩
    · show |((stepI P (P.v i) (P.v i) (P.n i))^[k + 1] y).1| ≤ B
      rw [iter_e_match le_rfl]; simpa using hB
    · show 0 ≤ ((stepI P (P.v i) (P.v i) (P.n i))^[k + 1] y).2
      rw [iter_r]; have := hy.2; unfold a at ha; positivity

/-- **The budget conditions give a certificate.** Demand jumps at most `D`; unmet demand over a
whole window fits under `X`; matched operation pays for itself; the surplus from `T` matched steps
covers up to `W` blind steps. -/
theorem cert {T W : ℕ} {D : ℝ} (hT : 1 ≤ T) (hD : ∀ i, |P.v (i + 1) - P.v i| ≤ D)
    (hBX : W * D ≤ P.X) (ha : ∀ i, 0 ≤ a P i) (hab : ∀ i, ∀ k ≤ W, 0 ≤ T * a P i + k * b P i) :
    Cert (agent P) T W (fun _ => {s | |s.1| ≤ W * D ∧ 0 ≤ s.2}) := by
  intro i s hs d hd
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hB0 : (0 : ℝ) ≤ W * D := by positivity
  have hK : ∀ j (y : ℝ × ℝ), |y.1| ≤ W * D ∧ 0 ≤ y.2 → y ∈ (agent P).K j :=
    fun j y hy => ⟨hy.1.trans hBX, hy.2⟩
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  have hy0 : ((agent P).hold i)^[T' + 1] s = (0, s.2 + ((T' + 1 : ℕ) : ℝ) * a P i) :=
    Prod.ext (iter_e_match le_rfl s T') (iter_r s (T' + 1))
  have hz : ∀ k ≤ W, |(((agent P).blind i)^[k] (((agent P).hold i)^[T' + 1] s)).1| ≤ W * D ∧
      0 ≤ (((agent P).blind i)^[k] (((agent P).hold i)^[T' + 1] s)).2 := by
    intro k hk
    rw [hy0]
    refine ⟨?_, ?_⟩
    · have := iter_e_bound (P := P) (k := P.v i) (v := P.v (i + 1)) (m := P.n (i + 1)) (hD i)
        ((0 : ℝ), s.2 + ((T' + 1 : ℕ) : ℝ) * a P i) k
      simp only [abs_zero, zero_add] at this
      exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hD0)
    · show 0 ≤ ((stepI P (P.v i) (P.v (i + 1)) (P.n (i + 1)))^[k]
        ((0 : ℝ), s.2 + ((T' + 1 : ℕ) : ℝ) * a P i)).2
      rw [iter_r]
      have h1 : 0 ≤ ((T' + 1 : ℕ) : ℝ) * a P i + k * b P i := hab i k hk
      have h2 : 0 ≤ s.2 := hs.2
      have h3 : b P i = surplus P (P.v i) (P.v (i + 1)) (P.n (i + 1)) := rfl
      rw [h3] at h1
      simp only
      linarith
  refine ⟨⟨fun k _ => hK _ _ (hold_good (ha i) hB0 hs k), fun k hk => hK _ _ (hz k (hk.trans hd)),
    fun k _ => hK _ _ (hold_good (ha (i + 1)) hB0 (hz d hd) k)⟩, ?_⟩
  exact hold_good (ha (i + 1)) hB0 (hz d hd) (W - d)

/-- **Integrated survival:** with history-dependent observations, an anytime detector per change,
capacity upkeep, growing components and sensing cost, the probability that some epoch has a false
alarm, a miss, or an unsafe state is at most the sum of the per-epoch bounds. -/
theorem integrated_survival {Ω : Type*} [Fintype Ω] {T₀ W : ℕ} {D : ℝ} (hT : 1 ≤ T₀)
    (hD : ∀ i, |P.v (i + 1) - P.v i| ≤ D) (hBX : (W + 1 : ℕ) * D ≤ P.X)
    (ha : ∀ i, 0 ≤ a P i) (hab : ∀ i, ∀ k ≤ W + 1, 0 ≤ T₀ * a P i + k * b P i)
    {s₀ : ℝ × ℝ} (h0 : |s₀.1| ≤ (W + 1 : ℕ) * D ∧ 0 ≤ s₀.2)
    (es : List (Epoch Ω)) (hes : ∀ e ∈ es, Good e ∧ e.W = W ∧ e.T = T₀) :
    chainL (agentLoss (agent P) T₀ (W + 1) s₀) es [] [] ≤ (es.map bound).sum :=
  agent_chain (cert hT hD hBX ha hab) h0 es hes

/-- **Never switching, rising demand:** unmet demand grows without bound. -/
theorem never_detect_rise {i : ℕ} (hup : P.v i < P.v (i + 1)) (s : ℝ × ℝ) :
    ∃ k, ((agent P).blind i)^[k] s ∉ (agent P).K (i + 1) := by
  have hΔ : 0 < P.v (i + 1) - P.v i := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((P.X - s.1) / (P.v (i + 1) - P.v i))
  refine ⟨k, fun h => ?_⟩
  have h1 := (abs_le.mp h.1).2
  have he := iter_e_short (P := P) (m := P.n (i + 1)) hup s k
  change ((stepI P (P.v i) (P.v (i + 1)) (P.n (i + 1)))^[k] s).1 ≤ P.X at h1
  rw [he] at h1
  rw [div_lt_iff₀ hΔ] at hk
  linarith

/-- **Never switching, falling demand:** if the old capacity costs more than the new income, the
reserve runs out. -/
theorem never_detect_drop {i : ℕ} (hb : b P i < 0) (s : ℝ × ℝ) :
    ∃ k, ((agent P).blind i)^[k] s ∉ (agent P).K (i + 1) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (s.2 / (-b P i))
  refine ⟨k, fun h => ?_⟩
  have h2 := h.2
  change 0 ≤ ((stepI P (P.v i) (P.v (i + 1)) (P.n (i + 1)))^[k] s).2 at h2
  rw [iter_r] at h2
  rw [div_lt_iff₀ (by linarith)] at hk
  unfold b at hk
  linarith

/-- **Preparing in advance fails:** with one fixed capacity `k`, if the high capacity is
unaffordable on low-demand income, `k` fails in the high world (too small) or in the low world
(too expensive). -/
theorem fixed_fails (hκ : 0 ≤ P.κ) {lo hi : ℝ} {m : ℕ}
    (hG : P.G lo < P.κ * hi + P.c * m + P.σ) (k : ℝ) (s : ℝ × ℝ) :
    (∃ j, (stepI P k hi m)^[j] s ∉ Kset P) ∨ (∃ j, (stepI P k lo m)^[j] s ∉ Kset P) := by
  rcases lt_or_ge k hi with hk | hk
  · left
    obtain ⟨j, hj⟩ := exists_nat_gt ((P.X - s.1) / (hi - k))
    refine ⟨j, fun h => ?_⟩
    have h1 := (abs_le.mp h.1).2
    rw [iter_e_short hk] at h1
    rw [div_lt_iff₀ (by linarith)] at hj
    linarith
  · right
    have hneg : surplus P k lo m < 0 := by
      unfold surplus; nlinarith [mul_le_mul_of_nonneg_left hk hκ]
    obtain ⟨j, hj⟩ := exists_nat_gt (s.2 / (-surplus P k lo m))
    refine ⟨j, fun h => ?_⟩
    have h2 := h.2
    rw [iter_r] at h2
    rw [div_lt_iff₀ (by linarith)] at hj
    linarith

/-! ### Instance

Demand alternates `0, 1, 0, 1, …`; components `min (i+1) 3`; income `1 + 2v`; capacity cost `1`
per unit; component cost and sensing cost `1/10`; error bound `X = W + 1`. -/

/-- The instance parameters for window `W`. -/
noncomputable def instP (W : ℕ) : Params where
  v i := if i % 2 = 0 then 0 else 1
  n i := min (i + 1) 3
  G w := 1 + 2 * w
  κ := 1
  c := 1 / 10
  σ := 1 / 10
  X := W + 1

theorem inst_v (W i : ℕ) : 0 ≤ (instP W).v i ∧ (instP W).v i ≤ 1 := by
  simp only [instP]; split_ifs <;> norm_num

theorem inst_n (W i : ℕ) : ((instP W).n i : ℝ) ≤ 3 := by
  simp only [instP]; exact_mod_cast min_le_right _ _

/-- **Instance, detecting agent:** with `2(W+1) ≤ 3 T₀`, the bound holds. -/
theorem inst_survival {Ω : Type*} [Fintype Ω] {T₀ W : ℕ} (hT : 1 ≤ T₀)
    (hTW : 2 * (W + 1) ≤ 3 * T₀) (es : List (Epoch Ω))
    (hes : ∀ e ∈ es, Good e ∧ e.W = W ∧ e.T = T₀) :
    chainL (agentLoss (agent (instP W)) T₀ (W + 1) ((0 : ℝ), (0 : ℝ))) es [] [] ≤
      (es.map bound).sum := by
  have ha : ∀ i, (3 : ℝ) / 5 ≤ a (instP W) i := by
    intro i
    have := inst_v W i; have := inst_n W i
    unfold a surplus
    simp only [instP] at *
    nlinarith
  have hb : ∀ i, -(2 : ℝ) / 5 ≤ b (instP W) i := by
    intro i
    have := inst_v W i; have := inst_v W (i + 1); have := inst_n W (i + 1)
    unfold b surplus
    simp only [instP] at *
    nlinarith
  refine integrated_survival (D := 1) hT (fun i => ?_) ?_ (fun i => le_trans (by norm_num) (ha i))
    (fun i k hk => ?_) (by simp; positivity) es hes
  · have h1 := inst_v W i; have h2 := inst_v W (i + 1)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · simp [instP]
  · have hk' : (k : ℝ) ≤ W + 1 := by exact_mod_cast hk
    have hT' : (2 : ℝ) * (W + 1) ≤ 3 * T₀ := by exact_mod_cast hTW
    have := ha i; have := hb i
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hT0 : (0 : ℝ) ≤ T₀ := Nat.cast_nonneg T₀
    nlinarith [mul_le_mul_of_nonneg_left (ha i) hT0, mul_le_mul_of_nonneg_left (hb i) hk0]

/-- **Instance, fixed preparation fails:** any fixed capacity fails in the demand-`1` world or the
demand-`0` world. -/
theorem inst_fixed_fails (W m : ℕ) (k : ℝ) (s : ℝ × ℝ) :
    (∃ j, (stepI (instP W) k 1 m)^[j] s ∉ Kset (instP W)) ∨
      (∃ j, (stepI (instP W) k 0 m)^[j] s ∉ Kset (instP W)) := by
  refine fixed_fails (by simp [instP]) ?_ k s
  simp only [instP]
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- **Instance, never switching fails:** at the first change demand rises from `0` to `1`. -/
theorem inst_never_detect_fails (W : ℕ) (s : ℝ × ℝ) :
    ∃ k, ((agent (instP W)).blind 0)^[k] s ∉ (agent (instP W)).K 1 :=
  never_detect_rise (by simp [instP]) s

end OWRV.Integrated
