/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.ExpTail

/-!
# A change-point (CUSUM) version of detect-and-survive

`DetectSurvive` and `ExpTail` start the test at the change. Here the detector runs from time
zero, not knowing when the change comes. It is CUSUM: the statistic starts at `0`, updates by
`z ↦ max 0 (z + ℓ)` (so it never drifts far below the threshold), and alarms at `z ≥ L`.

* `cusum_false`: under the old law `ν`, from state `z`,
  `P(alarm within k steps) ≤ e^{z − L} + k e^{−L}`. From `0` over `T` quiet steps,
  false alarm `≤ (T+1) e^{−L}`. (Induction: `e^{max 0 a} ≤ e^a + 1`.)
* `calarm_of_crossed`: from any state `z ≥ 0`, CUSUM alarms whenever the fresh test from `0`
  would, so `cusum_detect`: `P_μ(alarm within W) ≥ 1 − e^{L/2} BC^W` whatever state the
  detector carries into the change.
* `change_point`: `T` quiet outcomes from `ν`, then `W` outcomes from `μ` (law `ν^T ⊗ μ^W`).
  With `s₀` the state at the change and a delay of `W` survivable,
  `P(no false alarm ∧ alarm within W ∧ acting at the alarm survives)
     ≥ 1 − (T+1) e^{−L} − e^{L/2} BC^W`.
* `change_point_alpha`: with `L = log((T+1)/α)` the false-alarm term is `α`.

Scope: the change time `T` is fixed but unknown to the detector (the bound holds for every `T`,
the detector does not use it); false alarm counts as failure; i.i.d. finite alphabet with
`μ, ν > 0`; the pre-alarm policy ignores observations, so the state at the change is a fixed
`s₀`. Statements about the model.
-/

namespace OWRV.ChangePoint

open Finset Real OWRV.WatcherSequential OWRV.NoveltyTransition OWRV.DetectSurvive OWRV.ExpTail
  OWRV.UpkeepConvex OWRV.RecursiveViability

attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [Fintype Ω]

/-- CUSUM alarm within `k` steps from statistic `z`. -/
def calarm (μ ν : Ω → ℝ) (L : ℝ) : (k : ℕ) → ℝ → (Fin k → Ω) → Prop
  | 0, z, _ => L ≤ z
  | k + 1, z, x => L ≤ z ∨ calarm μ ν L k (max 0 (z + ell μ ν (x 0))) (Fin.tail x)

/-- CUSUM statistic after `k` steps. -/
noncomputable def cstate (μ ν : Ω → ℝ) : (k : ℕ) → ℝ → (Fin k → Ω) → ℝ
  | 0, z, _ => z
  | k + 1, z, x => cstate μ ν k (max 0 (z + ell μ ν (x 0))) (Fin.tail x)

/-- Steps before the CUSUM alarm, capped at `k`. -/
noncomputable def ctime (μ ν : Ω → ℝ) (L : ℝ) : (k : ℕ) → ℝ → (Fin k → Ω) → ℕ
  | 0, _, _ => 0
  | k + 1, z, x => if L ≤ z then 0 else 1 + ctime μ ν L k (max 0 (z + ell μ ν (x 0))) (Fin.tail x)

omit [Fintype Ω] in
theorem calarm_cons {μ ν : Ω → ℝ} {L z : ℝ} {k : ℕ} (ω : Ω) (y : Fin k → Ω) :
    calarm μ ν L (k + 1) z (Fin.cons ω y) ↔ L ≤ z ∨ calarm μ ν L k (max 0 (z + ell μ ν ω)) y := by
  simp only [calarm, Fin.cons_zero, Fin.tail_cons]

omit [Fintype Ω] in
theorem ctime_le {μ ν : Ω → ℝ} {L : ℝ} : ∀ k z (x : Fin k → Ω), ctime μ ν L k z x ≤ k := by
  intro k
  induction k with
  | zero => intro z x; simp [ctime]
  | succ k ih =>
    intro z x
    simp only [ctime]
    split_ifs
    · omega
    · have := ih (max 0 (z + ell μ ν (x 0))) (Fin.tail x); omega

omit [Fintype Ω] in
theorem cstate_nonneg {μ ν : Ω → ℝ} : ∀ k z (x : Fin k → Ω), 0 ≤ z → 0 ≤ cstate μ ν k z x := by
  intro k
  induction k with
  | zero => intro z x hz; simpa [cstate] using hz
  | succ k ih => intro z x _; exact ih _ _ (le_max_left _ _)

theorem prob_cons {r : Ω → ℝ} {k : ℕ} (E : (Fin (k + 1) → Ω) → Prop) :
    prob r E = ∑ ω, r ω * prob r (fun y : Fin k → Ω => E (Fin.cons ω y)) := by
  unfold prob
  rw [split_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

theorem prob_nonneg {r : Ω → ℝ} (hr : ∀ ω, 0 ≤ r ω) {k : ℕ} (E : (Fin k → Ω) → Prop) :
    0 ≤ prob r E :=
  sum_nonneg fun x _ => mul_nonneg (weight_nonneg hr x) (by split_ifs <;> norm_num)

theorem prob_true {r : Ω → ℝ} (hs : ∑ ω, r ω = 1) {k : ℕ} (E : (Fin k → Ω) → Prop)
    (h : ∀ x, E x) : prob r E = 1 := by
  unfold prob
  simp only [h, ite_true, mul_one]
  exact mass_one hs k

/-- The likelihood ratio has mean one under `ν`. -/
theorem lr_mean {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω) (hsμ : ∑ ω, μ ω = 1)
    (a : ℝ) : ∑ ω, ν ω * exp (a + ell μ ν ω) = exp a := by
  calc ∑ ω, ν ω * exp (a + ell μ ν ω) = ∑ ω, exp a * μ ω := by
        refine sum_congr rfl fun ω _ => ?_
        rw [exp_add, ell, exp_log (div_pos (hμ ω) (hν ω))]
        field_simp [(hν ω).ne']
    _ = exp a := by rw [← mul_sum, hsμ, mul_one]

/-- **CUSUM false alarm:** from state `z`, `P_ν(alarm within k) ≤ e^{z−L} + k e^{−L}`. -/
theorem cusum_false {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω)
    (hsμ : ∑ ω, μ ω = 1) (hsν : ∑ ω, ν ω = 1) (L : ℝ) :
    ∀ k z, prob ν (calarm μ ν L k z) ≤ exp (z - L) + k * exp (-L) := by
  intro k
  induction k with
  | zero =>
    intro z
    by_cases h : L ≤ z
    · rw [prob_true hsν (calarm μ ν L 0 z) fun x => (h : calarm μ ν L 0 z x)]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact one_le_exp (by linarith)
    · have : prob ν (calarm μ ν L 0 z) = 0 := by
        unfold prob
        refine sum_eq_zero fun x _ => ?_
        have : ¬ calarm μ ν L 0 z x := h
        simp [this]
      rw [this]; simp only [Nat.cast_zero, zero_mul, add_zero]; exact (exp_pos _).le
  | succ k ih =>
    intro z
    by_cases h : L ≤ z
    · rw [prob_true hsν _ fun x => by
        rw [← Fin.cons_self_tail x, calarm_cons]; exact Or.inl h]
      have := exp_pos (-L)
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * exp (-L) := by positivity
      linarith [one_le_exp (show 0 ≤ z - L by linarith)]
    · rw [prob_cons]
      have hstep : ∀ ω, ν ω * prob ν (fun y : Fin k → Ω => calarm μ ν L (k + 1) z (Fin.cons ω y))
          ≤ ν ω * exp (z + ell μ ν ω - L) + ν ω * ((k + 1) * exp (-L)) := fun ω => by
        have e : (fun y : Fin k → Ω => calarm μ ν L (k + 1) z (Fin.cons ω y)) =
            calarm μ ν L k (max 0 (z + ell μ ν ω)) := by
          funext y; rw [calarm_cons]; simp [h]
        rw [e]
        have h1 := ih (max 0 (z + ell μ ν ω))
        have h2 : exp (max 0 (z + ell μ ν ω) - L) ≤ exp (z + ell μ ν ω - L) + exp (-L) := by
          rcases le_total 0 (z + ell μ ν ω) with h3 | h3
          · rw [max_eq_right h3]; linarith [exp_pos (-L)]
          · rw [max_eq_left h3, zero_sub]; linarith [exp_pos (z + ell μ ν ω - L)]
        have := mul_le_mul_of_nonneg_left (h1.trans (by linarith : _ ≤ exp (z + ell μ ν ω - L) +
          exp (-L) + k * exp (-L))) (hν ω).le
        nlinarith
      calc _ ≤ ∑ ω, (ν ω * exp (z + ell μ ν ω - L) + ν ω * ((k + 1) * exp (-L))) :=
            sum_le_sum fun ω _ => hstep ω
        _ = exp (z - L) + ((k + 1 : ℕ) : ℝ) * exp (-L) := by
            rw [sum_add_distrib, ← sum_mul, hsν, one_mul]
            have := lr_mean hμ hν hsμ (z - L)
            simp only [show ∀ ω, z + ell μ ν ω - L = (z - L) + ell μ ν ω from fun ω => by ring]
            rw [this]; push_cast; ring

omit [Fintype Ω] in
/-- From any state `z ≥ s`, CUSUM alarms whenever the fresh test from `s` would. -/
theorem calarm_of_crossed {μ ν : Ω → ℝ} {L : ℝ} :
    ∀ k (s z : ℝ) (x : Fin k → Ω), s ≤ z → crossed μ ν L s x → calarm μ ν L k z x
  | 0, s, z, x, hsz, ⟨n, hn, h⟩ => by
      obtain rfl : n = 0 := by omega
      rw [psum_zero] at h
      show L ≤ z
      linarith
  | k + 1, s, z, x, hsz, h => by
      rw [← Fin.cons_self_tail x] at h ⊢
      rw [crossed_cons] at h
      rw [calarm_cons]
      rcases h with h | h
      · left; linarith
      · right
        exact calarm_of_crossed k _ _ _
          (by have := le_max_right 0 (z + ell μ ν (x 0)); linarith) h

/-- **Detection after the change**, whatever state `z ≥ 0` the detector carries in. -/
theorem cusum_detect {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hsμ : ∑ ω, μ ω = 1) (L : ℝ) (W : ℕ)
    {z : ℝ} (hz : 0 ≤ z) :
    1 - exp (L / 2) * bc μ ν ^ W ≤ prob μ (calarm μ ν L W z) :=
  (detect_exp hμ hsμ L W).trans (prob_mono hμ fun x hx => calarm_of_crossed W 0 z x hz hx)

/-- Weight of a (pre-change, post-change) pair under `ν^T ⊗ μ^W`. -/
noncomputable def cw (ν μ : Ω → ℝ) {T W : ℕ} (ab : (Fin T → Ω) × (Fin W → Ω)) : ℝ :=
  (∏ i, ν (ab.1 i)) * ∏ j, μ (ab.2 j)

/-- Probability under `ν^T ⊗ μ^W`. -/
noncomputable def probCP (ν μ : Ω → ℝ) {T W : ℕ} (E : (Fin T → Ω) → (Fin W → Ω) → Prop) : ℝ :=
  ∑ ab : (Fin T → Ω) × (Fin W → Ω), cw ν μ ab * (if E ab.1 ab.2 then 1 else 0)

theorem probCP_eq (ν μ : Ω → ℝ) {T W : ℕ} (E : (Fin T → Ω) → (Fin W → Ω) → Prop) :
    probCP ν μ E = ∑ a : Fin T → Ω, (∏ i, ν (a i)) * prob μ (fun b : Fin W → Ω => E a b) := by
  unfold probCP cw prob
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by ring

theorem probCP_nonneg {ν μ : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (hμ : ∀ ω, 0 ≤ μ ω) {T W : ℕ}
    (E : (Fin T → Ω) → (Fin W → Ω) → Prop) : 0 ≤ probCP ν μ E := by
  rw [probCP_eq]
  exact sum_nonneg fun a _ => mul_nonneg (weight_nonneg hν a) (prob_nonneg hμ _)

/-- No false alarm before the change, an alarm within `W` after it, and acting at the alarm
survives. -/
def CPDetectSurvive (μ ν : Ω → ℝ) (L η v X κ g p : ℝ) (c : ℝ → ℝ) (s₀ : ℝ × ℝ × ℝ) {T W : ℕ}
    (a : Fin T → Ω) (b : Fin W → Ω) : Prop :=
  ¬ calarm μ ν L T 0 a ∧ calarm μ ν L W (cstate μ ν T 0 a) b ∧
    Survives η v X κ g p c (ctime μ ν L W (cstate μ ν T 0 a) b) s₀

/-- **Change-point detect-and-survive.** -/
theorem change_point {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω)
    (hsμ : ∑ ω, μ ω = 1) (hsν : ∑ ω, ν ω = 1) (L : ℝ) (T W : ℕ)
    {η v X κ g p : ℝ} {c : ℝ → ℝ} {s₀ : ℝ × ℝ × ℝ} (hS : Survives η v X κ g p c W s₀) :
    1 - (T + 1) * exp (-L) - exp (L / 2) * bc μ ν ^ W ≤
      probCP ν μ (fun (a : Fin T → Ω) (b : Fin W → Ω) =>
        CPDetectSurvive μ ν L η v X κ g p c s₀ a b) := by
  set ε := exp (L / 2) * bc μ ν ^ W
  have hε : 0 ≤ ε := mul_nonneg (exp_pos _).le (pow_nonneg (bc_nonneg fun ω => (hμ ω).le) _)
  rw [probCP_eq]
  have hpt : ∀ a : Fin T → Ω, (∏ i, ν (a i)) * ((if ¬ calarm μ ν L T 0 a then 1 else 0) * (1 - ε))
      ≤ (∏ i, ν (a i)) * prob μ (fun b : Fin W → Ω => CPDetectSurvive μ ν L η v X κ g p c s₀ a b) :=
    fun a => by
      refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg (fun ω => (hν ω).le) a)
      by_cases ha : calarm μ ν L T 0 a
      · simp only [ha, not_true_eq_false, ite_false, zero_mul]
        exact prob_nonneg (fun ω => (hμ ω).le) _
      · simp only [ha, not_false_eq_true, ite_true, one_mul]
        refine (cusum_detect (fun ω => (hμ ω).le) hsμ L W
          (cstate_nonneg (μ := μ) (ν := ν) T 0 a le_rfl)).trans (prob_mono (fun ω => (hμ ω).le) fun b hb => ?_)
        exact ⟨ha, hb, survives_mono (ctime_le W _ b) hS⟩
  have hsum := sum_le_sum fun a (_ : a ∈ univ) => hpt a
  have e : ∑ a : Fin T → Ω, (∏ i, ν (a i)) * ((if ¬ calarm μ ν L T 0 a then 1 else 0) * (1 - ε))
      = (1 - ε) * prob ν (fun a : Fin T → Ω => ¬ calarm μ ν L T 0 a) := by
    unfold prob; rw [mul_sum]; exact sum_congr rfl fun a _ => by ring_nf
  rw [e, prob_compl hsν] at hsum
  have hf := cusum_false hμ hν hsμ hsν L T 0
  rw [zero_sub] at hf
  have hp0 := prob_nonneg (fun ω => (hν ω).le) (calarm μ ν L T 0)
  set q := prob ν (calarm μ ν L T 0)
  nlinarith [mul_nonneg hε hp0]

/-- With `L = log((T+1)/α)` the false-alarm term is exactly `α`. -/
theorem change_point_alpha {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω)
    (hsμ : ∑ ω, μ ω = 1) (hsν : ∑ ω, ν ω = 1) {α : ℝ} (hα : 0 < α) (T W : ℕ)
    {η v X κ g p : ℝ} {c : ℝ → ℝ} {s₀ : ℝ × ℝ × ℝ} (hS : Survives η v X κ g p c W s₀) :
    1 - α - exp (log ((T + 1) / α) / 2) * bc μ ν ^ W ≤
      probCP ν μ (fun (a : Fin T → Ω) (b : Fin W → Ω) =>
        CPDetectSurvive μ ν (log ((T + 1) / α)) η v X κ g p c s₀ a b) := by
  have h := change_point hμ hν hsμ hsν (log ((T + 1) / α)) T W hS
  have hT : (0 : ℝ) < T + 1 := by positivity
  have e : (T + 1) * exp (-log ((T + 1) / α)) = α := by
    rw [exp_neg, exp_log (div_pos hT hα)]; field_simp
  rw [e] at h
  exact h

end OWRV.ChangePoint
