/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.IntegratedGrow

/-!
# Unknown post-change laws, multi-step belief inference, adaptive arrivals, and component retirement

`IntegratedGrow.unified` left four structural limits:
1. the detector knew the exact post-change law `ν` in every epoch;
2. hidden newcomer types were revealed automatically after one step (`known := true`), rather than
   inferred from observations;
3. the arrival stream was fixed in advance (oblivious `w : ℕ → Option Z`), rather than reacting to
   the agent's state;
4. components could be declined beyond a cap `m` but never retired when regime conditions worsened.

This module closes all four limits and combines them into one indefinite-viability theorem.

## 1. Unknown post-change laws: mixture Shiryaev–Roberts detection

Given a finite family of candidate post-change laws `ν : Θ → List Ω → Ω → ℝ` with prior weights
`π : Θ → ℝ` (`0 ≤ π θ`, `∑ θ, π θ ≤ 1`), the detector maintains `M θ` for every `θ` and fires when
the mixture `∑ θ, π θ · M θ ≥ 1`. It never sees which `θ₀` actually occurs.

* `mix_fa_anytime`: with no change, alarm probability within `n` steps is at most `1/A` for every
  `n`, independent of `θ₀`.
* `mix_bad_anytime`: when any unknown `θ₀` with `π θ₀ > 0` occurs at time `T`, false alarm or miss
  within `W + 1` steps has probability at most `1/A + β^(W+1) √((A / π θ₀)(T+1)(T+2))`.
* `mix_agent_forever`, `mix_windows_exist`: extends to indefinitely many changes, each with its own
  unknown post-change law, keeping total failure probability `≤ ε` for every horizon `N`.

## 2. Multi-step observation-inferred hidden newcomer types

A component carries `(z, θ, B)` where `θ` is hidden and `B : Set Θ` is the agent's belief set.
Each step produces an observable `y = obs θ z a`; the belief updates strictly from `y` to
`{θ' ∈ B | obs θ' z a = y}`. The policy `polB : Set Θ → Z → Act` cannot read `θ` (`polB_blind`).

* `belief_sound`, `belief_ok`: invariance for arbitrary multi-step (or partial) identification.
* `multistep_beats_onestep`: on a 3-type family with binary observations, no 1-step-observation
  rule can stabilise all three types, whereas a 2-step belief-updating policy stabilises all three.

## 3. Adaptive arrivals, retirement, and the unified open-world theorem

The environment picks newcomers via an arbitrary state- and time-dependent adversary
`adv : OSt Z → Option Z`. Each regime `i` has its own cap `m i` and retirement rule `retire i`.

* `unified_open_world`: one theorem combining unknown post-change laws,
  indefinitely many changes, adaptive arrival adversary, interaction, upkeep, declining, retirement,
  multi-step belief-inferred hidden types, periodic sensing, and reserve solvency under one `≤ ε`
  failure bound (growing windows exist by `mix_windows_exist`).
* `retire_necessary`: when a bust regime cannot afford the components acquired during a boom, an
  agent without retirement fails deterministically while a retiring agent survives.
* `inst_open_world`, `inst_open_world_satisfiable`, `inst_no_retire_fails`: explicit non-vacuous
  boom/bust instance combining 2-step hidden type inference, shrinking cap `3 → 1` with retirement,
  adaptive adversary, and unknown post-change laws.

Not covered: the mixture detector assumes the unknown post-change law lies in a known finite family
with positive prior weights and known pre-change law `μ`; types are inferred deterministically from
noise-free component observations; the sensing period is fixed per change (see `TwoStageSense` for
observation-adaptive sensing). Statements about the model.
-/

namespace OWRV.OpenWorldUnified

open Finset Real OWRV.AnytimeDetect OWRV.AnytimeChain OWRV.AgentChain OWRV.Forever
  OWRV.RecursiveViability

/-! ### 1. Composite / unknown post-change law anytime detection -/

section UnknownLaw

variable {Ω Θ : Type*} [Fintype Ω] [Fintype Θ]

/-- Update the vector of per-hypothesis Shiryaev–Roberts statistics. -/
noncomputable def updM (μ : List Ω → Ω → ℝ) (ν : Θ → List Ω → Ω → ℝ) (A : ℝ)
    (h : List Ω) (M : Θ → ℝ) (ω : Ω) : Θ → ℝ :=
  fun θ => upd μ (ν θ) A h (M θ) ω

/-- Mixture Shiryaev–Roberts statistic (blind to the true post-change hypothesis). -/
noncomputable def mixStat (pr : Θ → ℝ) (M : Θ → ℝ) : ℝ := ∑ θ, pr θ * M θ

/-- Probability under `μ` of a mixture alarm within `n` further observations. -/
noncomputable def mixFaP (μ : List Ω → Ω → ℝ) (ν : Θ → List Ω → Ω → ℝ) (pr : Θ → ℝ) (A : ℝ) :
    ℕ → List Ω → (Θ → ℝ) → ℝ
  | 0, _, M => if 1 ≤ mixStat pr M then 1 else 0
  | n + 1, h, M =>
    if 1 ≤ mixStat pr M then 1
    else ∑ ω, μ h ω * mixFaP μ ν pr A n (ω :: h) (updM μ ν A h M ω)

/-- Probability under unknown true post-change law `ν θ₀` of no mixture alarm within `n` steps. -/
noncomputable def mixMissP (μ : List Ω → Ω → ℝ) (ν : Θ → List Ω → Ω → ℝ) (pr : Θ → ℝ) (A : ℝ)
    (θ₀ : Θ) : ℕ → List Ω → (Θ → ℝ) → ℝ
  | 0, _, M => if 1 ≤ mixStat pr M then 0 else 1
  | n + 1, h, M =>
    if 1 ≤ mixStat pr M then 0
    else ∑ ω, ν θ₀ h ω * mixMissP μ ν pr A θ₀ n (ω :: h) (updM μ ν A h M ω)

/-- Probability of a false alarm during `T` quiet steps under `μ`, or a miss during `W + 1`
post-change steps under unknown `ν θ₀`. -/
noncomputable def mixBadP (μ : List Ω → Ω → ℝ) (ν : Θ → List Ω → Ω → ℝ) (pr : Θ → ℝ) (A : ℝ)
    (θ₀ : Θ) (W : ℕ) : ℕ → List Ω → (Θ → ℝ) → ℝ
  | 0, h, M => if 1 ≤ mixStat pr M then 1 else mixMissP μ ν pr A θ₀ (W + 1) h M
  | T + 1, h, M =>
    if 1 ≤ mixStat pr M then 1
    else ∑ ω, μ h ω * mixBadP μ ν pr A θ₀ W T (ω :: h) (updM μ ν A h M ω)

omit [Fintype Ω] [Fintype Θ] in
theorem updM_nonneg {μ : List Ω → Ω → ℝ} {ν : Θ → List Ω → Ω → ℝ} {A : ℝ}
    (hμ : ∀ h ω, 0 < μ h ω) (hν : ∀ θ h ω, 0 ≤ ν θ h ω) (hA : 0 < A)
    {h : List Ω} {M : Θ → ℝ} (hM : ∀ θ, 0 ≤ M θ) (ω : Ω) (θ : Θ) :
    0 ≤ updM μ ν A h M ω θ :=
  upd_nonneg hμ (hν θ) hA (hM θ) ω

/-- One-step expectation of the mixture statistic under `μ`. -/
theorem mixStat_step {μ : List Ω → Ω → ℝ} {ν : Θ → List Ω → Ω → ℝ} {pr : Θ → ℝ} {A : ℝ}
    (hA : 0 < A) (hμ : ∀ h ω, 0 < μ h ω) (hsν : ∀ θ h, ∑ ω, ν θ h ω = 1)
    (hpr1 : ∑ θ, pr θ ≤ 1) (h : List Ω) (M : Θ → ℝ) :
    ∑ ω, μ h ω * mixStat pr (updM μ ν A h M ω) ≤ mixStat pr M + wt A h.length := by
  have hswap : ∑ ω, μ h ω * mixStat pr (updM μ ν A h M ω) =
      ∑ θ, pr θ * (M θ + wt A h.length) * ∑ ω, ν θ h ω := by
    simp only [mixStat, updM, upd, mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun θ _ => ?_
    refine sum_congr rfl fun ω _ => ?_
    have hne := (hμ h ω).ne'
    field_simp
  rw [hswap]
  have hsim : ∑ θ, pr θ * (M θ + wt A h.length) * ∑ ω, ν θ h ω =
      mixStat pr M + (∑ θ, pr θ) * wt A h.length := by
    simp only [hsν, mul_one, mul_add, sum_add_distrib, ← sum_mul, mixStat]
  rw [hsim]
  have hw := (wt_pos hA h.length).le
  nlinarith

/-- **Finite-horizon Ville bound for the mixture detector:** `mixFaP ≤ mixStat pr M + tail`. -/
theorem mix_fa_le {μ : List Ω → Ω → ℝ} {ν : Θ → List Ω → Ω → ℝ} {pr : Θ → ℝ} {A : ℝ}
    (hA : 0 < A) (hμ : ∀ h ω, 0 < μ h ω) (hν : ∀ θ h ω, 0 ≤ ν θ h ω)
    (hsμ : ∀ h, ∑ ω, μ h ω = 1) (hsν : ∀ θ h, ∑ ω, ν θ h ω = 1)
    (hpr0 : ∀ θ, 0 ≤ pr θ) (hpr1 : ∑ θ, pr θ ≤ 1) (n : ℕ) :
    ∀ (h : List Ω) (M : Θ → ℝ), (∀ θ, 0 ≤ M θ) →
      mixFaP μ ν pr A n h M ≤ mixStat pr M + tail A h.length := by
  induction n with
  | zero =>
    intro h M hM
    have hm0 : 0 ≤ mixStat pr M := sum_nonneg fun θ _ => mul_nonneg (hpr0 θ) (hM θ)
    have ht := tail_nonneg hA h.length
    simp only [mixFaP]; split_ifs <;> linarith
  | succ n ih =>
    intro h M hM
    have ht := tail_nonneg hA h.length
    simp only [mixFaP]
    split_ifs with h1
    · linarith
    · calc ∑ ω, μ h ω * mixFaP μ ν pr A n (ω :: h) (updM μ ν A h M ω)
          ≤ ∑ ω, μ h ω * (mixStat pr (updM μ ν A h M ω) + tail A (ω :: h).length) :=
            sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
              (ih _ _ (updM_nonneg hμ hν hA hM ω)) (hμ h ω).le
        _ = (∑ ω, μ h ω * mixStat pr (updM μ ν A h M ω)) + tail A (h.length + 1) := by
            simp only [mul_add, sum_add_distrib, List.length_cons, ← sum_mul, hsμ, one_mul]
        _ ≤ (mixStat pr M + wt A h.length) + tail A (h.length + 1) :=
            add_le_add (mixStat_step hA hμ hsν hpr1 h M) le_rfl
        _ = mixStat pr M + tail A h.length := by rw [wt_eq hA]; ring

/-- **Anytime false-alarm bound for unknown post-change laws:** with no change, the mixture
detector alarms within `n` steps with probability at most `1/A`, for every `n`. -/
theorem mix_fa_anytime {μ : List Ω → Ω → ℝ} {ν : Θ → List Ω → Ω → ℝ} {pr : Θ → ℝ} {A : ℝ}
    (hA : 0 < A) (hμ : ∀ h ω, 0 < μ h ω) (hν : ∀ θ h ω, 0 ≤ ν θ h ω)
    (hsμ : ∀ h, ∑ ω, μ h ω = 1) (hsν : ∀ θ h, ∑ ω, ν θ h ω = 1)
    (hpr0 : ∀ θ, 0 ≤ pr θ) (hpr1 : ∑ θ, pr θ ≤ 1) (n : ℕ) :
    mixFaP μ ν pr A n [] (fun _ => 0) ≤ 1 / A := by
  have := mix_fa_le hA hμ hν hsμ hsν hpr0 hpr1 n [] (fun _ => 0) (fun _ => le_rfl)
  simpa [mixStat, tail] using this

/-- **Mixture miss bound:** from `M θ₀ > 0`, missing an alarm under unknown `ν θ₀` in `n` steps
has probability at most `β^n / √(pr θ₀ · M θ₀)`. -/
theorem mix_miss_le {μ : List Ω → Ω → ℝ} {ν : Θ → List Ω → Ω → ℝ} {pr : Θ → ℝ} {A β : ℝ}
    {θ₀ : Θ} (hA : 0 < A) (hμ : ∀ h ω, 0 < μ h ω) (hν : ∀ θ h ω, 0 < ν θ h ω)
    (hpr0 : ∀ θ, 0 ≤ pr θ) (hprθ : 0 < pr θ₀) (hβ0 : 0 ≤ β)
    (hβ : ∀ h, ∑ ω, sqrt (μ h ω * ν θ₀ h ω) ≤ β) (n : ℕ) :
    ∀ (h : List Ω) (M : Θ → ℝ), (∀ θ, 0 ≤ M θ) → 0 < M θ₀ →
      mixMissP μ ν pr A θ₀ n h M ≤ β ^ n / sqrt (pr θ₀ * M θ₀) := by
  induction n with
  | zero =>
    intro h M hM hM0
    simp only [mixMissP, pow_zero]
    split_ifs with h1
    · positivity
    · have hle : pr θ₀ * M θ₀ ≤ mixStat pr M :=
        Finset.single_le_sum (fun θ _ => mul_nonneg (hpr0 θ) (hM θ)) (Finset.mem_univ θ₀)
      have hsq : sqrt (pr θ₀ * M θ₀) ≤ 1 := by
        rw [show (1 : ℝ) = sqrt 1 from Real.sqrt_one.symm]
        exact Real.sqrt_le_sqrt (by linarith)
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hprθ hM0))]; linarith
  | succ n ih =>
    intro h M hM hM0
    simp only [mixMissP]
    split_ifs with h1
    · positivity
    · have hx : ∀ ω, (pr θ₀ * M θ₀) * (ν θ₀ h ω / μ h ω) ≤ pr θ₀ * updM μ ν A h M ω θ₀ := by
        intro ω
        simp only [updM, upd]
        have hstep : M θ₀ * (ν θ₀ h ω / μ h ω) ≤ (M θ₀ + wt A h.length) * (ν θ₀ h ω / μ h ω) :=
          mul_le_mul_of_nonneg_right (by linarith [wt_pos hA h.length])
            (div_nonneg (hν θ₀ h ω).le (hμ h ω).le)
        nlinarith
      have hM0' : ∀ ω, 0 < updM μ ν A h M ω θ₀ := fun ω =>
        mul_pos (by linarith [wt_pos hA h.length]) (div_pos (hν θ₀ h ω) (hμ h ω))
      calc ∑ ω, ν θ₀ h ω * mixMissP μ ν pr A θ₀ n (ω :: h) (updM μ ν A h M ω)
          ≤ ∑ ω, ν θ₀ h ω * (β ^ n / sqrt (pr θ₀ * updM μ ν A h M ω θ₀)) :=
            sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
              (ih _ _ (updM_nonneg hμ (fun θ h ω => (hν θ h ω).le) hA hM ω) (hM0' ω))
              (hν θ₀ h ω).le
        _ ≤ ∑ ω, β ^ n / sqrt (pr θ₀ * M θ₀) * sqrt (μ h ω * ν θ₀ h ω) :=
            sum_le_sum fun ω _ => bc_step (hμ h ω) (hν θ₀ h ω) (mul_pos hprθ hM0) (hx ω)
              (by positivity)
        _ = β ^ n / sqrt (pr θ₀ * M θ₀) * ∑ ω, sqrt (μ h ω * ν θ₀ h ω) := by rw [mul_sum]
        _ ≤ β ^ n / sqrt (pr θ₀ * M θ₀) * β := mul_le_mul_of_nonneg_left (hβ h) (by positivity)
        _ = β ^ (n + 1) / sqrt (pr θ₀ * M θ₀) := by ring

/-- From any `M ≥ 0` at the change time, missing an alarm in `n + 1` post-change steps under
unknown `ν θ₀` has probability at most `β^(n+1) / √(pr θ₀ · wt A h.length)`. -/
theorem mix_miss_first {μ : List Ω → Ω → ℝ} {ν : Θ → List Ω → Ω → ℝ} {pr : Θ → ℝ} {A β : ℝ}
    {θ₀ : Θ} (hA : 0 < A) (hμ : ∀ h ω, 0 < μ h ω) (hν : ∀ θ h ω, 0 < ν θ h ω)
    (hpr0 : ∀ θ, 0 ≤ pr θ) (hprθ : 0 < pr θ₀) (hβ0 : 0 ≤ β)
    (hβ : ∀ h, ∑ ω, sqrt (μ h ω * ν θ₀ h ω) ≤ β) (n : ℕ) (h : List Ω)
    {M : Θ → ℝ} (hM : ∀ θ, 0 ≤ M θ) :
    mixMissP μ ν pr A θ₀ (n + 1) h M ≤ β ^ (n + 1) / sqrt (pr θ₀ * wt A h.length) := by
  have hw := wt_pos hA h.length
  simp only [mixMissP]
  split_ifs with h1
  · positivity
  · have hx : ∀ ω, (pr θ₀ * wt A h.length) * (ν θ₀ h ω / μ h ω) ≤
        pr θ₀ * updM μ ν A h M ω θ₀ := by
      intro ω
      simp only [updM, upd]
      have hstep : wt A h.length * (ν θ₀ h ω / μ h ω) ≤
          (M θ₀ + wt A h.length) * (ν θ₀ h ω / μ h ω) :=
        mul_le_mul_of_nonneg_right (by linarith [hM θ₀]) (div_nonneg (hν θ₀ h ω).le (hμ h ω).le)
      nlinarith
    have hM0' : ∀ ω, 0 < updM μ ν A h M ω θ₀ := fun ω =>
      mul_pos (by linarith [hM θ₀]) (div_pos (hν θ₀ h ω) (hμ h ω))
    calc ∑ ω, ν θ₀ h ω * mixMissP μ ν pr A θ₀ n (ω :: h) (updM μ ν A h M ω)
        ≤ ∑ ω, ν θ₀ h ω * (β ^ n / sqrt (pr θ₀ * updM μ ν A h M ω θ₀)) :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
            (mix_miss_le hA hμ hν hpr0 hprθ hβ0 hβ n _ _
              (updM_nonneg hμ (fun θ h ω => (hν θ h ω).le) hA hM ω) (hM0' ω))
            (hν θ₀ h ω).le
      _ ≤ ∑ ω, β ^ n / sqrt (pr θ₀ * wt A h.length) * sqrt (μ h ω * ν θ₀ h ω) :=
          sum_le_sum fun ω _ => bc_step (hμ h ω) (hν θ₀ h ω) (mul_pos hprθ hw) (hx ω)
            (by positivity)
      _ = β ^ n / sqrt (pr θ₀ * wt A h.length) * ∑ ω, sqrt (μ h ω * ν θ₀ h ω) := by rw [mul_sum]
      _ ≤ β ^ n / sqrt (pr θ₀ * wt A h.length) * β := mul_le_mul_of_nonneg_left (hβ h) (by positivity)
      _ = β ^ (n + 1) / sqrt (pr θ₀ * wt A h.length) := by ring

theorem mix_bad_le {μ : List Ω → Ω → ℝ} {ν : Θ → List Ω → Ω → ℝ} {pr : Θ → ℝ} {A β : ℝ}
    {θ₀ : Θ} (hA : 0 < A) (hμ : ∀ h ω, 0 < μ h ω) (hν : ∀ θ h ω, 0 < ν θ h ω)
    (hsμ : ∀ h, ∑ ω, μ h ω = 1) (hsν : ∀ θ h, ∑ ω, ν θ h ω = 1)
    (hpr0 : ∀ θ, 0 ≤ pr θ) (hpr1 : ∑ θ, pr θ ≤ 1) (hprθ : 0 < pr θ₀) (hβ0 : 0 ≤ β)
    (hβ : ∀ h, ∑ ω, sqrt (μ h ω * ν θ₀ h ω) ≤ β) (W T : ℕ) :
    ∀ (h : List Ω) (M : Θ → ℝ), (∀ θ, 0 ≤ M θ) →
      mixBadP μ ν pr A θ₀ W T h M ≤
        mixStat pr M + tail A h.length + β ^ (W + 1) / sqrt (pr θ₀ * wt A (h.length + T)) := by
  induction T with
  | zero =>
    intro h M hM
    have hm0 : 0 ≤ mixStat pr M := sum_nonneg fun θ _ => mul_nonneg (hpr0 θ) (hM θ)
    have ht := tail_nonneg hA h.length
    have hS : 0 ≤ β ^ (W + 1) / sqrt (pr θ₀ * wt A h.length) := by positivity
    simp only [mixBadP, add_zero]
    split_ifs with h1
    · linarith
    · linarith [mix_miss_first hA hμ hν hpr0 hprθ hβ0 hβ W h hM]
  | succ T ih =>
    intro h M hM
    have ht := tail_nonneg hA h.length
    have hS : 0 ≤ β ^ (W + 1) / sqrt (pr θ₀ * wt A (h.length + (T + 1))) := by positivity
    simp only [mixBadP]
    split_ifs with h1
    · linarith
    · set S := β ^ (W + 1) / sqrt (pr θ₀ * wt A (h.length + (T + 1)))
      have hlen : ∀ ω : Ω, (ω :: h).length + T = h.length + (T + 1) := by
        intro ω; simp only [List.length_cons]; omega
      calc ∑ ω, μ h ω * mixBadP μ ν pr A θ₀ W T (ω :: h) (updM μ ν A h M ω)
          ≤ ∑ ω, μ h ω * (mixStat pr (updM μ ν A h M ω) + tail A (ω :: h).length + S) := by
            refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hμ h ω).le
            exact (ih (ω :: h) _ (updM_nonneg hμ (fun θ h ω => (hν θ h ω).le) hA hM ω)).trans
              (le_of_eq (by rw [hlen ω]))
        _ = (∑ ω, μ h ω * mixStat pr (updM μ ν A h M ω)) + (tail A (h.length + 1) + S) := by
            have hre : ∀ ω, μ h ω * (mixStat pr (updM μ ν A h M ω) + tail A (ω :: h).length + S) =
                μ h ω * mixStat pr (updM μ ν A h M ω) +
                  μ h ω * (tail A (h.length + 1) + S) := by
              intro ω; simp only [List.length_cons]; ring
            simp only [hre, sum_add_distrib, ← sum_mul, hsμ, one_mul]
        _ ≤ (mixStat pr M + wt A h.length) + (tail A (h.length + 1) + S) :=
            add_le_add (mixStat_step hA hμ hsν hpr1 h M) le_rfl
        _ = mixStat pr M + tail A h.length + S := by rw [wt_eq hA]; ring

/-- **Joint anytime bound with an unknown post-change law `ν θ₀`:**
`P(false alarm or miss within W + 1) ≤ 1/A + β^(W+1) √((A / pr θ₀)(T+1)(T+2))`. -/
theorem mix_bad_anytime {μ : List Ω → Ω → ℝ} {ν : Θ → List Ω → Ω → ℝ} {pr : Θ → ℝ} {A β : ℝ}
    {θ₀ : Θ} (hA : 0 < A) (hμ : ∀ h ω, 0 < μ h ω) (hν : ∀ θ h ω, 0 < ν θ h ω)
    (hsμ : ∀ h, ∑ ω, μ h ω = 1) (hsν : ∀ θ h, ∑ ω, ν θ h ω = 1)
    (hpr0 : ∀ θ, 0 ≤ pr θ) (hpr1 : ∑ θ, pr θ ≤ 1) (hprθ : 0 < pr θ₀) (hβ0 : 0 ≤ β)
    (hβ : ∀ h, ∑ ω, sqrt (μ h ω * ν θ₀ h ω) ≤ β) (W T : ℕ) :
    mixBadP μ ν pr A θ₀ W T [] (fun _ => 0) ≤
      1 / A + β ^ (W + 1) * sqrt ((A / pr θ₀) * ((T : ℝ) + 1) * ((T : ℝ) + 2)) := by
  have h := mix_bad_le hA hμ hν hsμ hsν hpr0 hpr1 hprθ hβ0 hβ W T [] (fun _ => 0) (fun _ => le_rfl)
  have hwt : 1 / sqrt (pr θ₀ * wt A T) = sqrt ((A / pr θ₀) * ((T : ℝ) + 1) * ((T : ℝ) + 2)) := by
    have hpos : 0 < (A / pr θ₀) * ((T : ℝ) + 1) * ((T : ℝ) + 2) := by positivity
    have hinv : pr θ₀ * wt A T = ((A / pr θ₀) * ((T : ℝ) + 1) * ((T : ℝ) + 2))⁻¹ := by
      unfold wt; field_simp
    rw [hinv, Real.sqrt_inv, one_div, inv_inv]
  have h0 : mixStat pr (fun _ => (0 : ℝ)) = 0 := by simp [mixStat]
  have ht0 : tail A 0 = 1 / A := by simp [tail]
  have hdiv : β ^ (W + 1) / sqrt (pr θ₀ * wt A T) =
      β ^ (W + 1) * sqrt ((A / pr θ₀) * ((T : ℝ) + 1) * ((T : ℝ) + 2)) := by
    rw [div_eq_mul_one_div, hwt]
  simp only [List.length_nil, zero_add] at h
  rw [h0, ht0, zero_add, hdiv] at h
  exact h

/-! #### Multi-change and infinite-change chain with unknown post-change laws -/

/-- One epoch with an unknown post-change law `ν θ₀` from a known candidate family `ν`.
The detector uses `(μ, ν, pr, A)` and never reads `θ₀`. -/
structure MixEpoch (Ω Θ : Type*) where
  μ : List Ω → Ω → ℝ
  ν : Θ → List Ω → Ω → ℝ
  pr : Θ → ℝ
  θ₀ : Θ
  A : ℝ
  β : ℝ
  W : ℕ
  T : ℕ

/-- Conditions for a composite epoch. -/
def MixGood (e : MixEpoch Ω Θ) : Prop :=
  0 < e.A ∧ (∀ h ω, 0 < e.μ h ω) ∧ (∀ θ h ω, 0 < e.ν θ h ω) ∧
    (∀ h, ∑ ω, e.μ h ω = 1) ∧ (∀ θ h, ∑ ω, e.ν θ h ω = 1) ∧
    (∀ θ, 0 ≤ e.pr θ) ∧ (∑ θ, e.pr θ ≤ 1) ∧ 0 < e.pr e.θ₀ ∧
    0 ≤ e.β ∧ ∀ h, ∑ ω, sqrt (e.μ h ω * e.ν e.θ₀ h ω) ≤ e.β

/-- Per-epoch failure term for a composite epoch. -/
noncomputable def mixBound (e : MixEpoch Ω Θ) : ℝ :=
  1 / e.A + e.β ^ (e.W + 1) * sqrt ((e.A / e.pr e.θ₀) * ((e.T : ℝ) + 1) * ((e.T : ℝ) + 2))

theorem mixBound_nonneg {e : MixEpoch Ω Θ} (he : MixGood e) : 0 ≤ mixBound e := by
  obtain ⟨hA, -, -, -, -, -, -, hprθ, hβ, -⟩ := he
  unfold mixBound; positivity

/-- Post-change continuation for the mixture detector. -/
noncomputable def mixPostC (μ : List Ω → Ω → ℝ) (ν : Θ → List Ω → Ω → ℝ) (pr : Θ → ℝ) (A : ℝ)
    (θ₀ : Θ) (cont : ℕ → List Ω → ℝ) : ℕ → ℕ → List Ω → (Θ → ℝ) → ℝ
  | 0, d, h, M => if 1 ≤ mixStat pr M then cont d h else 1
  | n + 1, d, h, M =>
    if 1 ≤ mixStat pr M then cont d h
    else ∑ ω, ν θ₀ h ω * mixPostC μ ν pr A θ₀ cont n (d + 1) (ω :: h) (updM μ ν A h M ω)

/-- Pre-change continuation for the mixture detector. -/
noncomputable def mixPreC (μ : List Ω → Ω → ℝ) (ν : Θ → List Ω → Ω → ℝ) (pr : Θ → ℝ) (A : ℝ)
    (θ₀ : Θ) (W : ℕ) (cont : ℕ → List Ω → ℝ) : ℕ → List Ω → (Θ → ℝ) → ℝ
  | 0, h, M => if 1 ≤ mixStat pr M then 1 else mixPostC μ ν pr A θ₀ cont (W + 1) 0 h M
  | T + 1, h, M =>
    if 1 ≤ mixStat pr M then 1
    else ∑ ω, μ h ω * mixPreC μ ν pr A θ₀ W cont T (ω :: h) (updM μ ν A h M ω)

/-- Whole run across a list of composite epochs with unknown post-change laws. -/
noncomputable def mixChainL (loss : List ℕ → ℝ) :
    List (MixEpoch Ω Θ) → List Ω → List ℕ → ℝ
  | [], _, ds => loss ds
  | e :: es, g, ds =>
    mixPreC (fun h => e.μ (h ++ g)) (fun θ h => e.ν θ (h ++ g)) e.pr e.A e.θ₀ e.W
      (fun d h => idleC (fun h' => e.ν e.θ₀ (h' ++ g))
        (fun h' => mixChainL loss es (h' ++ g) (ds ++ [d])) (e.W + 1 - d) h)
      e.T [] (fun _ => 0)

theorem mix_post_le {μ : List Ω → Ω → ℝ} {ν : Θ → List Ω → Ω → ℝ} {pr : Θ → ℝ} {A : ℝ} {θ₀ : Θ}
    (hν : ∀ h ω, 0 ≤ ν θ₀ h ω) (hs : ∀ h, ∑ ω, ν θ₀ h ω = 1)
    {cont : ℕ → List Ω → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (n : ℕ) :
    ∀ (d : ℕ) (h : List Ω) (M : Θ → ℝ), (∀ j ≤ d + n, ∀ h, cont j h ≤ c) →
      mixPostC μ ν pr A θ₀ cont n d h M ≤ mixMissP μ ν pr A θ₀ n h M + c := by
  induction n with
  | zero =>
    intro d h M hc
    simp only [mixPostC, mixMissP]; split_ifs
    · linarith [hc d (by omega) h]
    · linarith
  | succ n ih =>
    intro d h M hc
    simp only [mixPostC, mixMissP]; split_ifs
    · linarith [hc d (by omega) h]
    · calc ∑ ω, ν θ₀ h ω * mixPostC μ ν pr A θ₀ cont n (d + 1) (ω :: h) (updM μ ν A h M ω)
          ≤ ∑ ω, ν θ₀ h ω * (mixMissP μ ν pr A θ₀ n (ω :: h) (updM μ ν A h M ω) + c) :=
            sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
              (ih (d + 1) _ _ fun j hj => hc j (by omega)) (hν h ω)
        _ = ∑ ω, ν θ₀ h ω * mixMissP μ ν pr A θ₀ n (ω :: h) (updM μ ν A h M ω) + c := by
            simp only [mul_add, sum_add_distrib, ← sum_mul, hs, one_mul]

theorem mix_pre_le {μ : List Ω → Ω → ℝ} {ν : Θ → List Ω → Ω → ℝ} {pr : Θ → ℝ} {A : ℝ} {θ₀ : Θ}
    (hμ : ∀ h ω, 0 ≤ μ h ω) (hsμ : ∀ h, ∑ ω, μ h ω = 1)
    (hν : ∀ h ω, 0 ≤ ν θ₀ h ω) (hsν : ∀ h, ∑ ω, ν θ₀ h ω = 1)
    {W : ℕ} {cont : ℕ → List Ω → ℝ} {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ j ≤ W + 1, ∀ h, cont j h ≤ c) (T : ℕ) :
    ∀ (h : List Ω) (M : Θ → ℝ),
      mixPreC μ ν pr A θ₀ W cont T h M ≤ mixBadP μ ν pr A θ₀ W T h M + c := by
  induction T with
  | zero =>
    intro h M
    simp only [mixPreC, mixBadP]; split_ifs
    · linarith
    · exact mix_post_le hν hsν hc0 (W + 1) 0 h M fun j hj => hc j (by omega)
  | succ T ih =>
    intro h M
    simp only [mixPreC, mixBadP]; split_ifs
    · linarith
    · calc ∑ ω, μ h ω * mixPreC μ ν pr A θ₀ W cont T (ω :: h) (updM μ ν A h M ω)
          ≤ ∑ ω, μ h ω * (mixBadP μ ν pr A θ₀ W T (ω :: h) (updM μ ν A h M ω) + c) :=
            sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ih _ _) (hμ h ω)
        _ = ∑ ω, μ h ω * mixBadP μ ν pr A θ₀ W T (ω :: h) (updM μ ν A h M ω) + c := by
            simp only [mul_add, sum_add_distrib, ← sum_mul, hsμ, one_mul]

theorem mix_good_shift {e : MixEpoch Ω Θ} (he : MixGood e) (g : List Ω) :
    MixGood ⟨fun h => e.μ (h ++ g), fun θ h => e.ν θ (h ++ g), e.pr, e.θ₀, e.A, e.β, e.W, e.T⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := he
  exact ⟨h1, fun h => h2 _, fun θ h => h3 θ _, fun h => h4 _, fun θ h => h5 θ _, h6, h7, h8, h9,
    fun h => h10 _⟩

/-- **Variable-window chain bound with unknown post-change laws.** -/
theorem mix_chain_var {loss : List ℕ → ℝ} (Wf : ℕ → ℕ)
    (hloss : ∀ ds : List ℕ, (∀ i (h : i < ds.length), ds[i] ≤ Wf i + 1) → loss ds ≤ 0) :
    ∀ (es : List (MixEpoch Ω Θ)) (g : List Ω) (ds : List ℕ), (∀ e ∈ es, MixGood e) →
      (∀ i (h : i < es.length), es[i].W = Wf (ds.length + i)) →
      (∀ i (h : i < ds.length), ds[i] ≤ Wf i + 1) →
      mixChainL loss es g ds ≤ (es.map mixBound).sum := by
  intro es
  induction es with
  | nil => intro g ds _ _ hds; simpa [mixChainL] using hloss ds hds
  | cons e es ih =>
    intro g ds hgood hW hds
    have hW0 : e.W = Wf ds.length := hW 0 (by simp)
    have hrest : ∀ e' ∈ es, MixGood e' := fun e' h' => hgood e' (by simp [h'])
    have hc0 : 0 ≤ (es.map mixBound).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
        exact mixBound_nonneg (hrest e' he')
    obtain ⟨hA, hμ, hν, hsμ, hsν, hpr0, hpr1, hprθ, hβ0, hβ⟩ := mix_good_shift (hgood e (by simp)) g
    simp only [mixChainL, List.map_cons, List.sum_cons]
    refine (mix_pre_le (fun h ω => (hμ h ω).le) hsμ (fun h ω => (hν e.θ₀ h ω).le) (hsν e.θ₀) hc0
      (fun j hj h => idle_le (fun h ω => (hν e.θ₀ h ω).le) (hsν e.θ₀)
        (fun h' => ih _ _ hrest ?_ ?_) _ h) e.T [] (fun _ => 0)).trans ?_
    · intro i hi
      have := hW (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [this, List.length_append, List.length_singleton]
      congr 1; omega
    · intro i hi
      rw [List.getElem_append]
      split_ifs with h1
      · exact hds i h1
      · simp only [List.length_append, List.length_singleton] at hi
        have : i = ds.length := by omega
        subst this
        simp only [Nat.sub_self, List.getElem_singleton]
        omega
    · have := mix_bad_anytime hA hμ hν hsμ hsν hpr0 hpr1 hprθ hβ0 hβ e.W e.T
      unfold mixBound; linarith

/-- **Indefinitely many changes with unknown post-change laws:** if an agent has a variable-window
certificate `CertV` and the composite per-change terms have partial sums `≤ ε`, then for every
horizon `N` the probability of any failure within the first `N` changes is at most `ε`. -/
theorem mix_agent_forever {S : Type*} {Ag : Agent S} {Tf Wf : ℕ → ℕ} {Y : ℕ → Set S}
    (hC : CertV Ag Tf (fun i => Wf i + 1) Y) {s₀ : S} (h0 : s₀ ∈ Y 0)
    (es : ℕ → MixEpoch Ω Θ) (hes : ∀ i, MixGood (es i) ∧ (es i).W = Wf i ∧ (es i).T = Tf i)
    {ε : ℝ} (hε : ∀ N, ∑ i ∈ range N, mixBound (es i) ≤ ε) (N : ℕ) :
    mixChainL (agentLossV Ag Tf Wf s₀) ((List.range N).map es) [] [] ≤ ε := by
  have hvar : mixChainL (agentLossV Ag Tf Wf s₀) ((List.range N).map es) [] [] ≤
      (((List.range N).map es).map mixBound).sum := by
    refine mix_chain_var Wf ?_ ((List.range N).map es) [] [] ?_ ?_ (by simp)
    · intro ds hds
      have hd : ∀ i, ds.getD i 0 ≤ Wf i + 1 := by
        intro i
        by_cases hi : i < ds.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact hds i hi
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp
      have hsafe := runV_safe hC h0 hd
      unfold agentLossV
      split_ifs with hP
      · exact le_rfl
      · exact absurd (fun i _ => (hsafe i).2) hP
    · intro e he
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      exact (hes i).1
    · intro i hi
      simp only [List.getElem_map, List.getElem_range, List.length_nil, zero_add]
      exact (hes i).2.1
  rw [List.map_map] at hvar
  exact hvar.trans ((sum_range_list (mixBound ∘ es) N).le.trans (hε N))

/-- **Growing windows exist for unknown post-change laws:** given `β < 1`, `ε > 0`, and any positive
lower bound `pmin` on the true hypothesis prior weight `pr θ₀`, there exist windows `Wf` making
every partial sum of `mixBound` at most `ε`. -/
theorem mix_windows_exist {β ε pmin : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε : 0 < ε)
    (hpmin : 0 < pmin) (Tf : ℕ → ℕ) :
    ∃ Wf : ℕ → ℕ, ∀ es : ℕ → MixEpoch Ω Θ,
      (∀ i, MixGood (es i) ∧ (es i).W = Wf i ∧ (es i).T = Tf i ∧
        (es i).A = 2 ^ (i + 2) / ε ∧ (es i).β ≤ β ∧ pmin ≤ (es i).pr (es i).θ₀) →
      ∀ N, ∑ i ∈ range N, mixBound (es i) ≤ ε := by
  have hQ : ∀ i, 0 < sqrt (2 ^ (i + 2) / ε / pmin * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) :=
    fun i => sqrt_pos.mpr (by positivity)
  have hex : ∀ i, ∃ n : ℕ, β ^ n <
      ε / 2 ^ (i + 2) / sqrt (2 ^ (i + 2) / ε / pmin * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) :=
    fun i => by
      rcases hβ0.lt_or_eq with hβ | hβ
      · exact exists_pow_lt_of_lt_one (by have := hQ i; positivity) hβ1
      · exact ⟨1, by rw [← hβ]; have := hQ i; simp; positivity⟩
  choose Wf hW using hex
  refine ⟨Wf, fun es hes N => ?_⟩
  have hterm : ∀ i, mixBound (es i) ≤ ε * (1 / 2) ^ (i + 1) := by
    intro i
    obtain ⟨hg, hWi, hTi, hAi, hβi, hpi⟩ := hes i
    obtain ⟨hA0, -, -, -, -, -, -, hprθ, hβi0, -⟩ := hg
    have hdiv : (es i).A / (es i).pr (es i).θ₀ ≤ 2 ^ (i + 2) / ε / pmin := by
      rw [hAi]; exact div_le_div_of_nonneg_left (by positivity) hpmin hpi
    have hsq : sqrt ((es i).A / (es i).pr (es i).θ₀ * (((es i).T : ℝ) + 1) * (((es i).T : ℝ) + 2)) ≤
        sqrt (2 ^ (i + 2) / ε / pmin * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) := by
      rw [hTi]; exact Real.sqrt_le_sqrt (by
        have : (0 : ℝ) ≤ ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2) := by positivity
        nlinarith)
    have hpow : (es i).β ^ ((es i).W + 1) ≤ β ^ Wf i := by
      rw [hWi]
      exact (pow_le_pow_left₀ hβi0 hβi _).trans (pow_le_pow_of_le_one hβ0 hβ1.le (by omega))
    have h2 : (es i).β ^ ((es i).W + 1) *
        sqrt ((es i).A / (es i).pr (es i).θ₀ * (((es i).T : ℝ) + 1) * (((es i).T : ℝ) + 2)) ≤
        ε / 2 ^ (i + 2) := by
      have hq := hQ i
      have hlt := (lt_div_iff₀ hq).mp (hW i)
      have hmul := mul_le_mul hpow hsq (Real.sqrt_nonneg _) (pow_nonneg hβ0 _)
      linarith
    have h1 : 1 / (es i).A = ε / 2 ^ (i + 2) := by rw [hAi]; field_simp
    have h4 : ε * (1 / 2) ^ (i + 1) = 2 * (ε / 2 ^ (i + 2)) := by
      rw [div_pow, one_pow, pow_succ 2 (i + 1)]; field_simp
    unfold mixBound
    linarith
  calc ∑ i ∈ range N, mixBound (es i)
      ≤ ∑ i ∈ range N, ε * (1 / 2) ^ (i + 1) := sum_le_sum fun i _ => hterm i
    _ = ε / 2 * ∑ i ∈ range N, (1 / 2 : ℝ) ^ i := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; rw [pow_succ]; ring
    _ ≤ ε / 2 * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by positivity)
    _ = ε := by ring

end UnknownLaw

/-! ### 2. Multi-step observation-inferred hidden newcomer types -/

section BeliefLearn

variable {Z Act U Θ Obs : Type*}

/-- Belief update by eliminating all types inconsistent with the observed output `y`. -/
def updB (obs : Θ → Z → Act → Obs) (B : Set Θ) (z : Z) (a : Act) (y : Obs) : Set Θ :=
  {θ' ∈ B | obs θ' z a = y}

/-- Soundness of belief update: the true type stays in the belief set. -/
theorem belief_sound (obs : Θ → Z → Act → Obs) {B : Set Θ} {θ : Θ} (hθ : θ ∈ B)
    (z : Z) (a : Act) : θ ∈ updB obs B z a (obs θ z a) :=
  ⟨hθ, rfl⟩

/-- Monotonicity of belief update: beliefs only narrow. -/
theorem belief_mono (obs : Θ → Z → Act → Obs) (B : Set Θ) (z : Z) (a : Act) (y : Obs) :
    updB obs B z a y ⊆ B :=
  fun _ h => h.1

/-- Component system with hidden type `θ` and observation-updated belief set `B : Set Θ`. -/
def beliefS (S : Θ → Sys Z Act U) (obs : Θ → Z → Act → Obs) :
    Sys (Z × Θ × Set Θ) Act U where
  F x a u := ((S x.2.1).F x.1 a u, x.2.1, updB obs x.2.2 x.1 a (obs x.2.1 x.1 a))
  adm x := (S x.2.1).adm x.1
  K := {x | x.1 ∈ (S x.2.1).K}

/-- A belief-based policy reads only `(B, z)`, never the hidden type `θ`. -/
def polFromBelief (polB : Set Θ → Z → Act) (x : Z × Θ × Set Θ) : Act :=
  polB x.2.2 x.1

/-- **Information blindness:** the belief-based policy cannot distinguish any two hidden types
given the same physical state `z` and belief set `B`. -/
theorem polB_blind (polB : Set Θ → Z → Act) (z : Z) (B : Set Θ) (θ θ' : Θ) :
    polFromBelief polB (z, θ, B) = polFromBelief polB (z, θ', B) := rfl

/-- Belief-indexed invariant set: true type is in belief `B` and `z ∈ C B θ`. -/
def Cb (C : Set Θ → Θ → Set Z) : Set (Z × Θ × Set Θ) :=
  {x | x.2.1 ∈ x.2.2 ∧ x.1 ∈ C x.2.2 x.2.1}

/-- **Multi-step belief-inferred type safety:** if `C B θ ⊆ (S θ).K` and applying `polB B z`
maps `C B θ` into `C (updB obs B z (polB B z) (obs θ z (polB B z))) θ`, then `Cb C` is a safe
invariant set under `polFromBelief polB`. -/
theorem belief_ok {S : Θ → Sys Z Act U} {obs : Θ → Z → Act → Obs}
    {C : Set Θ → Θ → Set Z} {polB : Set Θ → Z → Act}
    (hK : ∀ B θ, θ ∈ B → C B θ ⊆ (S θ).K)
    (hF : ∀ B θ, θ ∈ B → ∀ z ∈ C B θ, ∀ u ∈ (S θ).adm z,
      (S θ).F z (polB B z) u ∈ C (updB obs B z (polB B z) (obs θ z (polB B z))) θ) :
    Cb C ⊆ (beliefS S obs).K ∧
      ∀ x ∈ Cb C, ∀ u ∈ (beliefS S obs).adm x,
        (beliefS S obs).F x (polFromBelief polB x) u ∈ Cb C := by
  refine ⟨fun x hx => hK x.2.2 x.2.1 hx.1 hx.2, fun x hx u hu => ?_⟩
  exact ⟨belief_sound obs hx.1 x.1 _, hF x.2.2 x.2.1 hx.1 x.1 hx.2 u hu⟩

/-! #### Multi-step inference strictly beats 1-step revelation -/

/-- Three-type component dynamics (`Θ = Fin 3`, `Act = Fin 3`): safe exploration for steps `0, 1`,
then from step `2` onward must apply the type's own action `a = θ`. -/
def threeS (θ : Fin 3) : Sys (ℕ × Bool) (Fin 3) Unit where
  F z a _ := (z.1 + 1, if z.1 < 2 then z.2 else z.2 && decide (a = θ))
  adm _ := Set.univ
  K := {z | z.2 = true}

/-- Binary observation channel (`Obs = Bool`): step `0` splits `{0, 1}` from `{2}`,
step `1` splits `{0}` from `{1}`. -/
def threeObs (θ : Fin 3) (z : ℕ × Bool) (_ : Fin 3) : Bool :=
  if z.1 = 0 then decide (θ = 2) else decide (θ ≠ 0)

open Classical in
/-- 2-step belief-based policy: inspects `B` (never `θ`) and chooses the unique consistent type
once narrowed. -/
noncomputable def threePol (B : Set (Fin 3)) (_ : ℕ × Bool) : Fin 3 :=
  if (0 : Fin 3) ∈ B ∧ (1 : Fin 3) ∉ B ∧ (2 : Fin 3) ∉ B then 0
  else if (1 : Fin 3) ∈ B ∧ (0 : Fin 3) ∉ B ∧ (2 : Fin 3) ∉ B then 1
  else 2

/-- Belief-indexed invariant for `threeS`: at step `0`, any `B`; at step `1`, `B` already separates
`{0, 1}` from `{2}`; at step `≥ 2`, `B` is the singleton `{θ}`. -/
def threeC (B : Set (Fin 3)) (θ : Fin 3) : Set (ℕ × Bool) :=
  {z | z.2 = true ∧
    (z.1 = 1 → (θ = 2 → (0 : Fin 3) ∉ B ∧ (1 : Fin 3) ∉ B) ∧ (θ ≠ 2 → (2 : Fin 3) ∉ B)) ∧
    (2 ≤ z.1 → ∀ θ' ∈ B, θ' = θ)}

/-- **2-step belief inference beats every 1-step binary-observation rule:**
1. For every binary 1-step observation `obs0 : Fin 3 → Bool` and every rule `f : Bool → Fin 3`,
   some type `θ : Fin 3` fails (`f (obs0 θ) ≠ θ`).
2. Under `threeObs`, the belief-based policy `threePol` (which cannot read `θ`) preserves
   `Cb threeC ⊆ K` forever from any newcomer `( (0, true), θ, Set.univ )`. -/
theorem multistep_beats_onestep :
    (∀ (obs0 : Fin 3 → Bool) (f : Bool → Fin 3), ∃ θ : Fin 3, f (obs0 θ) ≠ θ) ∧
    (Cb threeC ⊆ (beliefS threeS threeObs).K ∧
      ∀ x ∈ Cb threeC, ∀ u ∈ (beliefS threeS threeObs).adm x,
        (beliefS threeS threeObs).F x (polFromBelief threePol x) u ∈ Cb threeC) := by
  refine ⟨fun obs0 f => ?_, ?_⟩
  · by_contra hall
    push Not at hall
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    cases hb0 : obs0 0 <;> cases hb1 : obs0 1 <;> cases hb2 : obs0 2 <;> simp_all
  · refine belief_ok (fun B θ _ z hz => hz.1) (fun B θ hθ z hz u _ => ?_)
    obtain ⟨hok, h1, h2⟩ := hz
    refine ⟨?_, ?_, ?_⟩
    · simp only [threeS]
      split_ifs with hlt
      · exact hok
      · have hge : 2 ≤ z.1 := by omega
        have hsing : ∀ θ' ∈ B, θ' = θ := h2 hge
        have hpol : threePol B z = θ := by
          fin_cases θ
          · have h0B : (0 : Fin 3) ∈ B := hθ
            have h1B : (1 : Fin 3) ∉ B := fun h => absurd (hsing 1 h) (by decide)
            have h2B : (2 : Fin 3) ∉ B := fun h => absurd (hsing 2 h) (by decide)
            simp [threePol, h0B, h1B, h2B]
          · have h1B : (1 : Fin 3) ∈ B := hθ
            have h0B : (0 : Fin 3) ∉ B := fun h => absurd (hsing 0 h) (by decide)
            have h2B : (2 : Fin 3) ∉ B := fun h => absurd (hsing 2 h) (by decide)
            simp [threePol, h0B, h1B, h2B]
          · have h2B : (2 : Fin 3) ∈ B := hθ
            have h0B : (0 : Fin 3) ∉ B := fun h => absurd (hsing 0 h) (by decide)
            have h1B : (1 : Fin 3) ∉ B := fun h => absurd (hsing 1 h) (by decide)
            simp [threePol, h0B, h1B, h2B]
        simp [hok, hpol]
    · intro hz1
      have hz0 : z.1 = 0 := by simp [threeS] at hz1; omega
      constructor
      · intro hθ2
        subst hθ2
        constructor <;> (intro hmem; have := hmem.2; simp [threeObs, hz0] at this)
      · intro hθne hmem
        have := hmem.2
        simp [threeObs, hz0, hθne] at this
    · intro hz2 θ' hθ'
      simp only [threeS] at hz2
      have hge1 : 1 ≤ z.1 := by omega
      rcases eq_or_lt_of_le hge1 with hz1 | hzgt
      · have h1' := h1 hz1.symm
        have hobs : threeObs θ' z (threePol B z) = threeObs θ z (threePol B z) := hθ'.2
        have hz0 : z.1 ≠ 0 := by omega
        simp only [threeObs, hz0, ↓reduceIte] at hobs
        fin_cases θ <;> fin_cases θ'
        · rfl
        · simp at hobs
        · exact absurd hθ'.1 (h1'.2 (by decide))
        · simp at hobs
        · rfl
        · exact absurd hθ'.1 (h1'.2 (by decide))
        · exact absurd hθ'.1 (h1'.1 rfl).1
        · exact absurd hθ'.1 (h1'.1 rfl).2
        · rfl
      · exact h2 (by omega) θ' hθ'.1

end BeliefLearn

/-! ### 3. Unified open-world agent: adaptive adversary, retirement, belief learning, unknown laws -/

section UnifiedOpenWorld

/-- State of the open-world agent: unmet demand `e`, reserve `r`, active components `xs`,
and real step clock `t`. -/
structure OSt (Z : Type*) where
  e : ℝ
  r : ℝ
  xs : List Z
  t : ℕ

/-- Open-world model:
* `v i`, `q i`, `m i`: demand, sensing period `q i + 1`, and component cap in regime `i`;
* `retire i`: retirement rule keeping at most `m i` components;
* `adv`: arbitrary state- and time-reacting arrival adversary (`OSt Z → Option Z`). -/
structure OModel (Z Act U : Type*) where
  v : ℕ → ℝ
  q : ℕ → ℕ
  m : ℕ → ℕ
  G : ℝ → ℝ
  κ : ℝ
  c : ℝ
  σ : ℝ
  X : ℝ
  S : Sys Z Act U
  inp : List Z → U
  pol : Z → Act
  retire : ℕ → List Z → List Z
  adv : OSt Z → Option Z

variable {Z Act U : Type*} (M : OModel Z Act U)

/-- One step under perceived regime `idx` (using `retire idx` and cap `m idx`), capacity `k`,
actual demand `v`, sensing flag `sn`, and adaptive arrival adversary `M.adv`. -/
noncomputable def stepO (idx : ℕ) (sn : Bool) (k v : ℝ) (s : OSt Z) : OSt Z :=
  let kept := M.retire idx s.xs
  { e := if v ≤ k then 0 else s.e + (v - k)
    r := s.r + (M.G v - M.κ * k - M.c * kept.length - if sn then M.σ else 0)
    xs := kept.map (fun x => M.S.F x (M.pol x) (M.inp kept)) ++
      (if kept.length < M.m idx then (M.adv s).toList else [])
    t := s.t + 1 }

/-- One sensing block (`q` non-sensing steps then 1 sensing step). -/
noncomputable def blkO (idx q : ℕ) (k v : ℝ) (s : OSt Z) : OSt Z :=
  stepO M idx true k v ((stepO M idx false k v)^[q] s)

/-- Safe set: unmet demand within `X`, reserve non-negative, all active components in `S.K`. -/
def Ko : Set (OSt Z) := {s | |s.e| ≤ M.X ∧ 0 ≤ s.r ∧ ∀ x ∈ s.xs, x ∈ M.S.K}

/-- The open-world agent in sensing blocks. -/
noncomputable def oAgent : Agent (OSt Z) where
  hold i := blkO M i (M.q i) (M.v i) (M.v i)
  blind i := blkO M i (M.q i) (M.v i) (M.v (i + 1))
  K _ := Ko M

/-- Invariant set: components in `C` (notice length is enforced automatically by `retire` on every
step, so `Yo` does not even need a fixed cap across regimes!). -/
def Yo (C : Set Z) : Set (OSt Z) := {s | |s.e| ≤ M.X ∧ 0 ≤ s.r ∧ ∀ x ∈ s.xs, x ∈ C}

/-- Step surplus with capacity `k`, demand `v`, and `m idx` components before sensing. -/
def Bo (idx : ℕ) (k v : ℝ) : ℝ := M.G v - M.κ * k - M.c * M.m idx

/-- Matched block surplus in regime `i`. -/
def ao (i : ℕ) : ℝ := (M.q i + 1) * Bo M i (M.v i) (M.v i) - M.σ

/-- Blind block surplus after change `i` (agent still operates with regime `i`'s cap `m i`
and capacity `v i` until the alarm fires). -/
def bo (i : ℕ) : ℝ := (M.q i + 1) * Bo M i (M.v i) (M.v (i + 1)) - M.σ

/-- Conditions on components, retirement, and the adaptive adversary. -/
def OCompOK (C : Set Z) : Prop :=
  C ⊆ M.S.K ∧
  (∀ x ∈ C, ∀ u ∈ M.S.adm x, M.S.F x (M.pol x) u ∈ C) ∧
  (∀ idx xs, (M.retire idx xs).length ≤ M.m idx ∧ ∀ x ∈ M.retire idx xs, x ∈ xs) ∧
  (∀ idx xs, (∀ x ∈ xs, x ∈ C) → xs.length ≤ M.m idx → ∀ x ∈ xs, M.inp xs ∈ M.S.adm x) ∧
  (∀ s : OSt Z, (∀ x ∈ s.xs, x ∈ C) → ∀ x ∈ M.adv s, x ∈ C)

variable {M}

theorem stepO_props {C : Set Z} (hC : OCompOK M C) (hc : 0 ≤ M.c) {idx : ℕ} {sn : Bool}
    {k v D : ℝ} (hD : |v - k| ≤ D) {s : OSt Z} (hxs : ∀ x ∈ s.xs, x ∈ C) :
    (∀ x ∈ (stepO M idx sn k v s).xs, x ∈ C) ∧
    |(stepO M idx sn k v s).e| ≤ |s.e| + D ∧
    s.r + Bo M idx k v - (if sn then M.σ else 0) ≤ (stepO M idx sn k v s).r := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hD
  obtain ⟨-, hpol, hret, hinp, hadv⟩ := hC
  obtain ⟨hlen, hsub⟩ := hret idx s.xs
  have hkept : ∀ x ∈ M.retire idx s.xs, x ∈ C := fun x hx => hxs x (hsub x hx)
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    simp only [stepO, List.mem_append, List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩ | hy
    · exact hpol x (hkept x hx) _ (hinp idx _ hkept hlen x hx)
    · split_ifs at hy
      · exact hadv s hxs y (Option.mem_toList.mp hy)
      · simp at hy
  · simp only [stepO]
    split_ifs
    · rw [abs_zero]; positivity
    · exact (abs_add_le _ _).trans (add_le_add le_rfl hD)
  · simp only [stepO, Bo]
    have : M.c * (M.retire idx s.xs).length ≤ M.c * M.m idx :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hlen) hc
    linarith

theorem quietO_props {C : Set Z} (hC : OCompOK M C) (hc : 0 ≤ M.c) {idx : ℕ} {k v D : ℝ}
    (hD : |v - k| ≤ D) (s : OSt Z) (hxs : ∀ x ∈ s.xs, x ∈ C) (j : ℕ) :
    (∀ x ∈ ((stepO M idx false k v)^[j] s).xs, x ∈ C) ∧
    |((stepO M idx false k v)^[j] s).e| ≤ |s.e| + j * D ∧
    s.r + j * Bo M idx k v ≤ ((stepO M idx false k v)^[j] s).r := by
  induction j with
  | zero => simpa using hxs
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨g1, g2, g3⟩ := stepO_props (idx := idx) (sn := false) hC hc hD h1
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at g3
    refine ⟨g1, ?_, ?_⟩ <;> push_cast <;> linarith

theorem blkO_props {C : Set Z} (hC : OCompOK M C) (hc : 0 ≤ M.c) {idx q : ℕ} {k v D : ℝ}
    (hD : |v - k| ≤ D) {s : OSt Z} (hxs : ∀ x ∈ s.xs, x ∈ C) :
    (∀ x ∈ (blkO M idx q k v s).xs, x ∈ C) ∧
    |(blkO M idx q k v s).e| ≤ |s.e| + (q + 1) * D ∧
    s.r + ((q + 1) * Bo M idx k v - M.σ) ≤ (blkO M idx q k v s).r := by
  obtain ⟨h1, h2, h3⟩ := quietO_props (idx := idx) hC hc hD s hxs q
  obtain ⟨g1, g2, g3⟩ := stepO_props (idx := idx) (sn := true) hC hc hD h1
  simp only [↓reduceIte] at g3
  exact ⟨g1, by unfold blkO; linarith, by unfold blkO; linarith⟩

theorem iter_blkO {C : Set Z} (hC : OCompOK M C) (hc : 0 ≤ M.c) {idx q : ℕ} {k v D : ℝ}
    (hD : |v - k| ≤ D) (s : OSt Z) (hxs : ∀ x ∈ s.xs, x ∈ C) (j : ℕ) :
    (∀ x ∈ ((blkO M idx q k v)^[j] s).xs, x ∈ C) ∧
    |((blkO M idx q k v)^[j] s).e| ≤ |s.e| + j * ((q + 1) * D) ∧
    s.r + j * ((q + 1) * Bo M idx k v - M.σ) ≤ ((blkO M idx q k v)^[j] s).r := by
  induction j with
  | zero => simpa using hxs
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨g1, g2, g3⟩ := blkO_props (idx := idx) (q := q) hC hc hD h1
    refine ⟨g1, ?_, ?_⟩ <;> push_cast <;> linarith

theorem blkO_match {idx q : ℕ} {k v : ℝ} (hv : v ≤ k) (s : OSt Z) : (blkO M idx q k v s).e = 0 := by
  simp [blkO, stepO, hv]

theorem iter_blkO_match {idx q : ℕ} {k v : ℝ} (hv : v ≤ k) (s : OSt Z) (j : ℕ) :
    ((blkO M idx q k v)^[j + 1] s).e = 0 := by
  rw [Function.iterate_succ_apply']; exact blkO_match hv _

theorem holdO_Y {C : Set Z} (hC : OCompOK M C) (hc : 0 ≤ M.c) {i : ℕ} (ha : 0 ≤ ao M i)
    {s : OSt Z} (hs : s ∈ Yo M C) (k : ℕ) :
    (blkO M i (M.q i) (M.v i) (M.v i))^[k] s ∈ Yo M C := by
  obtain ⟨he, hr, hxs⟩ := hs
  obtain ⟨h1, h2, h3⟩ := iter_blkO hC hc (idx := i) (q := M.q i) (k := M.v i) (v := M.v i) (D := 0)
    (by simp) s hxs k
  simp only [mul_zero, add_zero] at h2
  refine ⟨h2.trans he, ?_, h1⟩
  have : 0 ≤ (k : ℝ) * ao M i := by positivity
  unfold ao at this
  linarith

theorem Yo_K {C : Set Z} (hC : OCompOK M C) {s : OSt Z} (hs : s ∈ Yo M C) : s ∈ Ko M :=
  ⟨hs.1, hs.2.1, fun x hx => hC.1 (hs.2.2 x hx)⟩

/-- **Variable-window certificate with retirement and adaptive arrival adversary.** -/
theorem certO {C : Set Z} (hC : OCompOK M C) (hc : 0 ≤ M.c) {Tf Wf : ℕ → ℕ}
    (hT : ∀ i, 1 ≤ Tf i)
    (hX : ∀ i, (Wf i : ℝ) * ((M.q i + 1) * |M.v (i + 1) - M.v i|) ≤ M.X)
    (ha : ∀ i, 0 ≤ ao M i) (hab : ∀ i, ∀ k ≤ Wf i, 0 ≤ (Tf i : ℝ) * ao M i + k * bo M i) :
    CertV (oAgent M) Tf Wf (fun _ => Yo M C) := by
  intro i s hs d hd
  have hh : ∀ j, (oAgent M).hold j = blkO M j (M.q j) (M.v j) (M.v j) := fun _ => rfl
  have hb : (oAgent M).blind i = blkO M i (M.q i) (M.v i) (M.v (i + 1)) := rfl
  obtain ⟨T', hT'⟩ : ∃ T', Tf i = T' + 1 := ⟨Tf i - 1, by have := hT i; omega⟩
  set y := (blkO M i (M.q i) (M.v i) (M.v i))^[Tf i] s with hy
  obtain ⟨hy1, -, hy3⟩ := iter_blkO hC hc (idx := i) (q := M.q i) (k := M.v i) (v := M.v i)
    (D := 0) (by simp) s hs.2.2 (Tf i)
  have hye : y.e = 0 := by rw [hy, hT']; exact iter_blkO_match le_rfl s T'
  have hD0 : 0 ≤ (M.q i + 1 : ℝ) * |M.v (i + 1) - M.v i| := by positivity
  have hblind : ∀ k ≤ Wf i, (blkO M i (M.q i) (M.v i) (M.v (i + 1)))^[k] y ∈ Yo M C := by
    intro k hk
    obtain ⟨h1, h2, h3⟩ := iter_blkO hC hc (idx := i) (q := M.q i) le_rfl y hy1 k
    refine ⟨?_, ?_, h1⟩
    · rw [hye, abs_zero, zero_add] at h2
      refine h2.trans (le_trans ?_ (hX i))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hD0
    · have := hab i k hk
      unfold ao bo at this
      have := hs.2.1
      linarith
  have hz := hblind d hd
  refine ⟨⟨fun k _ => Yo_K hC (by rw [hh]; exact holdO_Y hC hc (ha i) hs k),
    fun k hk => Yo_K hC (by rw [hb, hh]; exact hblind k (hk.trans hd)),
    fun k _ => Yo_K hC (by rw [hh, hb, hh]; exact holdO_Y hC hc (ha (i + 1)) hz k)⟩, ?_⟩
  show ((oAgent M).hold (i + 1))^[Wf i - d] (((oAgent M).blind i)^[d]
    (((oAgent M).hold i)^[Tf i] s)) ∈ Yo M C
  rw [hh, hb, hh]
  exact holdO_Y hC hc (ha (i + 1)) hz _

/-- **Unified open-world theorem:** combines in one model and one `≤ ε` failure bound:
1. unknown post-change environment laws in every epoch (mixture Shiryaev–Roberts detector);
2. indefinitely many changes with growing windows;
3. adaptive state- and time-reacting arrival adversary `M.adv`;
4. multi-step observation-inferred hidden newcomer types (`beliefS`, `polFromBelief`);
5. component interaction, upkeep, declining, and regime-dependent retirement `M.retire`;
6. periodic sensing (`q i + 1`), capacity upkeep, unmet demand, and reserve solvency. -/
theorem unified_open_world {Ω Θ_env Θ_c Obs : Type*} [Fintype Ω] [Fintype Θ_env]
    (M : OModel (Z × Θ_c × Set Θ_c) Act U)
    {S : Θ_c → Sys Z Act U} {obs : Θ_c → Z → Act → Obs} (hS : M.S = beliefS S obs)
    {C : Set Θ_c → Θ_c → Set Z} {polB : Set Θ_c → Z → Act} (hpol : M.pol = polFromBelief polB)
    (hK : ∀ B θ, θ ∈ B → C B θ ⊆ (S θ).K)
    (hF : ∀ B θ, θ ∈ B → ∀ z ∈ C B θ, ∀ u ∈ (S θ).adm z,
      (S θ).F z (polB B z) u ∈ C (updB obs B z (polB B z) (obs θ z (polB B z))) θ)
    (hret : ∀ idx xs, (M.retire idx xs).length ≤ M.m idx ∧ ∀ x ∈ M.retire idx xs, x ∈ xs)
    (hinp : ∀ idx xs, (∀ x ∈ xs, x ∈ Cb C) → xs.length ≤ M.m idx →
      ∀ x ∈ xs, M.inp xs ∈ M.S.adm x)
    (hadv : ∀ s, (∀ x ∈ s.xs, x ∈ Cb C) → ∀ x ∈ M.adv s, x ∈ Cb C)
    (hc : 0 ≤ M.c) {Tf Wf : ℕ → ℕ} (hT : ∀ i, 1 ≤ Tf i)
    (hX : ∀ i, ((Wf i + 1 : ℕ) : ℝ) * ((M.q i + 1) * |M.v (i + 1) - M.v i|) ≤ M.X)
    (ha : ∀ i, 0 ≤ ao M i) (hab : ∀ i, ∀ k ≤ Wf i + 1, 0 ≤ (Tf i : ℝ) * ao M i + k * bo M i)
    {s₀ : OSt (Z × Θ_c × Set Θ_c)} (h0 : s₀ ∈ Yo M (Cb C))
    (es : ℕ → MixEpoch Ω Θ_env) (hes : ∀ i, MixGood (es i) ∧ (es i).W = Wf i ∧ (es i).T = Tf i)
    {ε : ℝ} (hε : ∀ N, ∑ i ∈ range N, mixBound (es i) ≤ ε) (N : ℕ) :
    mixChainL (agentLossV (oAgent M) Tf Wf s₀) ((List.range N).map es) [] [] ≤ ε := by
  have hok := belief_ok hK hF (polB := polB)
  have hC : OCompOK M (Cb C) := by
    refine ⟨?_, ?_, hret, hinp, hadv⟩
    · rw [hS]; exact hok.1
    · rw [hS, hpol]; exact hok.2
  exact mix_agent_forever (certO hC hc hT hX ha hab) h0 es hes hε N

/-- **Retirement is necessary during a bust:** if `M` has no retirement (`retire idx xs = xs`),
and an agent starts in regime `idx` with `n` components whose cost causes a block deficit
`(q + 1)(G v - κ k - c n) - σ < 0`, then the reserve runs out even with matched capacity and zero
new arrivals. -/
theorem retire_necessary (hc : 0 ≤ M.c) {idx q : ℕ} {k v : ℝ}
    (hnoret : ∀ xs, M.retire idx xs = xs)
    {s : OSt Z} (hneg : (q + 1) * (M.G v - M.κ * k - M.c * s.xs.length) - M.σ < 0) :
    ∃ j, (blkO M idx q k v)^[j] s ∉ Ko M := by
  set n := s.xs.length
  set δ := -((q + 1) * (M.G v - M.κ * k - M.c * n) - M.σ)
  have hδ0 : 0 < δ := by linarith
  have hstep : ∀ (sn : Bool) (u : OSt Z), n ≤ u.xs.length →
      n ≤ (stepO M idx sn k v u).xs.length ∧
      (stepO M idx sn k v u).r ≤ u.r + (M.G v - M.κ * k - M.c * n) - if sn then M.σ else 0 := by
    intro sn u hu
    simp only [stepO, hnoret, List.length_append, List.length_map]
    refine ⟨by omega, ?_⟩
    have : M.c * n ≤ M.c * u.xs.length := mul_le_mul_of_nonneg_left (by exact_mod_cast hu) hc
    linarith
  have hblk : ∀ u : OSt Z, n ≤ u.xs.length →
      n ≤ (blkO M idx q k v u).xs.length ∧ (blkO M idx q k v u).r ≤ u.r - δ := by
    intro u hu
    have hq : ∀ j, n ≤ ((stepO M idx false k v)^[j] u).xs.length ∧
        ((stepO M idx false k v)^[j] u).r ≤ u.r + j * (M.G v - M.κ * k - M.c * n) := by
      intro j
      induction j with
      | zero => simp [hu]
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨g1, g2⟩ := hstep false _ ih.1
        simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at g2
        exact ⟨g1, by push_cast; linarith [ih.2]⟩
    obtain ⟨g1, g2⟩ := hstep true _ (hq q).1
    simp only [↓reduceIte] at g2
    exact ⟨g1, by unfold blkO; linarith [(hq q).2]⟩
  have hiter : ∀ j, n ≤ ((blkO M idx q k v)^[j] s).xs.length ∧
      ((blkO M idx q k v)^[j] s).r ≤ s.r - j * δ := by
    intro j
    induction j with
    | zero => simp [n]
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨g1, g2⟩ := hblk _ ih.1
      exact ⟨g1, by push_cast; linarith [ih.2]⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (s.r / δ)
  refine ⟨j, fun h => ?_⟩
  have := (hiter j).2
  rw [div_lt_iff₀ hδ0] at hj
  linarith [h.2.1]

/-! ### 4. End-to-end boom/bust instance: 2-step belief learning + retirement + adaptive adversary -/

/-- Boom/bust model: even regimes (`v = 1`, cap `m = 3`) vs bust regimes (`v = 0`, cap `m = 1`),
`G v = 1/2 + 2v`, `κ = 1`, `c = 1/5`, `σ = 1/10`, `X = 1`, sensing every 2nd step (`q = 1`),
3-type components requiring 2-step binary observation inference, arbitrary adaptive adversary `adv`,
and retirement `xs.take (m i)`. -/
noncomputable def instO (v : ℕ → ℝ)
    (adv : OSt ((ℕ × Bool) × Fin 3 × Set (Fin 3)) → Option ((ℕ × Bool) × Fin 3 × Set (Fin 3))) :
    OModel ((ℕ × Bool) × Fin 3 × Set (Fin 3)) (Fin 3) Unit where
  v := v
  q _ := 1
  m i := if i % 2 = 0 then 3 else 1
  G w := 1 / 2 + 2 * w
  κ := 1
  c := 1 / 5
  σ := 1 / 10
  X := 1
  S := beliefS threeS threeObs
  inp _ := ()
  pol := polFromBelief threePol
  retire i xs := xs.take (if i % 2 = 0 then 3 else 1)
  adv := adv

/-- Boom/bust demand oscillating around the exact 3-component breakeven threshold `3/20`:
even regimes `3/20 + δ i` (3 components affordable, cap `3`), odd regimes `3/20 - δ i`
(3 components unaffordable, cap `1`). -/
noncomputable def oscV (δ : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i % 2 = 0 then 3 / 20 + δ i else 3 / 20 - δ i

/-- **End-to-end open-world instance (non-vacuous for any growing windows `Wf`):**
oscillating across the 3-component affordability threshold `3/20` with amplitude `δ i` shrinking as
`4 (Wf i + 1) δ i ≤ 1` (`δ (i + 1) ≤ δ i`, `0 < δ i ≤ 1/10`) and quiet lengths
`3 (Wf i + 1) ≤ Tf i`, the agent survives infinitely many boom/bust changes with unknown
post-change laws, 2-step hidden newcomer type inference, component retirement (`3 → 1`), and ANY
state-reacting arrival adversary offering newcomers `((0, true), θ, Set.univ)`. -/
theorem inst_open_world {Ω Θ_env : Type*} [Fintype Ω] [Fintype Θ_env]
    {δ : ℕ → ℝ} {Tf Wf : ℕ → ℕ}
    (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i ≤ 1 / 10) (hδdec : ∀ i, δ (i + 1) ≤ δ i)
    (hjump : ∀ i, 4 * ((Wf i + 1 : ℕ) : ℝ) * δ i ≤ 1)
    (hT : ∀ i, 3 * (Wf i + 1) ≤ Tf i)
    (adv : OSt ((ℕ × Bool) × Fin 3 × Set (Fin 3)) → Option ((ℕ × Bool) × Fin 3 × Set (Fin 3)))
    (hadv : ∀ s x, x ∈ adv s → x.1 = (0, true) ∧ x.2.2 = Set.univ)
    (es : ℕ → MixEpoch Ω Θ_env) (hes : ∀ i, MixGood (es i) ∧ (es i).W = Wf i ∧ (es i).T = Tf i)
    {ε : ℝ} (hε : ∀ N, ∑ i ∈ range N, mixBound (es i) ≤ ε) (N : ℕ) :
    mixChainL (agentLossV (oAgent (instO (oscV δ) adv)) Tf Wf ⟨0, 0, [], 0⟩)
      ((List.range N).map es) [] [] ≤ ε := by
  have hok := multistep_beats_onestep.2
  have hao : ∀ i, (i % 2 = 0 → ao (instO (oscV δ) adv) i = 2 * δ i) ∧
      (i % 2 ≠ 0 → ao (instO (oscV δ) adv) i = 4 / 5 - 2 * δ i) := by
    intro i
    constructor
    · intro hev; simp only [ao, Bo, instO, oscV, hev, ↓reduceIte]; ring
    · intro hodd; simp only [ao, Bo, instO, oscV, hodd, ↓reduceIte]; ring
  have hbo : ∀ i, (i % 2 = 0 → bo (instO (oscV δ) adv) i = -(4 * δ (i + 1) + 2 * δ i)) ∧
      (i % 2 ≠ 0 → bo (instO (oscV δ) adv) i = 4 / 5 + 4 * δ (i + 1) + 2 * δ i) := by
    intro i
    constructor
    · intro hev
      have hodd : (i + 1) % 2 ≠ 0 := by omega
      simp only [bo, Bo, instO, oscV, hev, hodd, ↓reduceIte]; ring
    · intro hodd
      have hev : (i + 1) % 2 = 0 := by omega
      simp only [bo, Bo, instO, oscV, hev, hodd, ↓reduceIte]; ring
  have hC : OCompOK (instO (oscV δ) adv) (Cb threeC) := by
    refine ⟨hok.1, hok.2, fun idx xs => ⟨by simp [instO], fun x hx => List.mem_of_mem_take hx⟩,
      fun _ _ _ _ _ _ => trivial, fun s _ x hx => ?_⟩
    obtain ⟨h1, h2⟩ := hadv s x hx
    refine ⟨by rw [h2]; trivial, ?_, ?_, ?_⟩
    · simp [h1]
    · intro h; simp [h1] at h
    · intro h; simp [h1] at h
  refine mix_agent_forever (certO hC (by simp [instO]) (fun i => by have := hT i; omega)
    (fun i => ?_) (fun i => ?_) (fun i k hk => ?_))
    ⟨by simp [instO], le_rfl, by simp⟩ es hes hε N
  · have hdiff : |oscV δ (i + 1) - oscV δ i| = δ (i + 1) + δ i := by
      have hpos : 0 ≤ δ (i + 1) + δ i := by linarith [hδ0 i, hδ0 (i + 1)]
      by_cases hev : i % 2 = 0
      · have hodd : (i + 1) % 2 ≠ 0 := by omega
        simp only [oscV, hev, hodd, ↓reduceIte]
        rw [show (3 / 20 - δ (i + 1)) - (3 / 20 + δ i) = -(δ (i + 1) + δ i) by ring, abs_neg,
          abs_of_nonneg hpos]
      · have hev1 : (i + 1) % 2 = 0 := by omega
        simp only [oscV, hev, hev1, ↓reduceIte]
        rw [show (3 / 20 + δ (i + 1)) - (3 / 20 - δ i) = δ (i + 1) + δ i by ring,
          abs_of_nonneg hpos]
    simp only [instO, hdiff]
    have hle : δ (i + 1) + δ i ≤ 2 * δ i := by linarith [hδdec i]
    have hW0 : (0 : ℝ) ≤ ((Wf i + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul : ((Wf i + 1 : ℕ) : ℝ) * (2 * (δ (i + 1) + δ i)) ≤
        4 * ((Wf i + 1 : ℕ) : ℝ) * δ i := by nlinarith
    push_cast at hmul ⊢
    have hj := hjump i; push_cast at hj
    linarith
  · by_cases hev : i % 2 = 0
    · rw [(hao i).1 hev]; linarith [hδ0 i]
    · rw [(hao i).2 hev]; linarith [hδ1 i]
  · have hk' : (k : ℝ) ≤ ((Wf i + 1 : ℕ) : ℝ) := by exact_mod_cast hk
    have hT' : (3 : ℝ) * ((Wf i + 1 : ℕ) : ℝ) ≤ (Tf i : ℝ) := by exact_mod_cast hT i
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hT0 : (0 : ℝ) ≤ Tf i := Nat.cast_nonneg _
    by_cases hev : i % 2 = 0
    · rw [(hao i).1 hev, (hbo i).1 hev]
      have hd0 := hδ0 i; have hd1 := hδdec i
      have h1 : 6 * ((Wf i + 1 : ℕ) : ℝ) * δ i ≤ (Tf i : ℝ) * (2 * δ i) := by nlinarith
      have h2 : (k : ℝ) * (4 * δ (i + 1) + 2 * δ i) ≤ 6 * ((Wf i + 1 : ℕ) : ℝ) * δ i := by
        nlinarith
      linarith
    · rw [(hao i).2 hev, (hbo i).2 hev]
      have ha_pos : 0 ≤ 4 / 5 - 2 * δ i := by linarith [hδ1 i]
      have hb_pos : 0 ≤ 4 / 5 + 4 * δ (i + 1) + 2 * δ i := by linarith [hδ0 i, hδ0 (i + 1)]
      nlinarith

/-- **Non-vacuity witness:** for any monotone growing windows `Wf`, there exist explicit amplitudes
`δ` and quiet lengths `Tf` satisfying every hypothesis of `inst_open_world` simultaneously. -/
theorem inst_open_world_satisfiable (Wf : ℕ → ℕ) (hWmono : ∀ i, Wf i ≤ Wf (i + 1)) :
    ∃ (δ : ℕ → ℝ) (Tf : ℕ → ℕ),
      (∀ i, 0 < δ i) ∧ (∀ i, δ i ≤ 1 / 10) ∧ (∀ i, δ (i + 1) ≤ δ i) ∧
      (∀ i, 4 * ((Wf i + 1 : ℕ) : ℝ) * δ i ≤ 1) ∧ (∀ i, 3 * (Wf i + 1) ≤ Tf i) := by
  refine ⟨fun i => 1 / (10 * ((Wf i + 1 : ℕ) : ℝ)), fun i => 3 * (Wf i + 1), ?_, ?_, ?_, ?_,
    fun _ => le_rfl⟩
  · intro i; positivity
  · intro i
    have h1 : (1 : ℝ) ≤ ((Wf i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (Wf i)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · intro i
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have hle : ((Wf i + 1 : ℕ) : ℝ) ≤ ((Wf (i + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (hWmono i)
    linarith
  · intro i
    have hpos : (0 : ℝ) < ((Wf i + 1 : ℕ) : ℝ) := by positivity
    have hne : ((Wf i + 1 : ℕ) : ℝ) ≠ 0 := hpos.ne'
    have hcalc : 4 * ((Wf i + 1 : ℕ) : ℝ) * (1 / (10 * ((Wf i + 1 : ℕ) : ℝ))) = 2 / 5 := by
      field_simp; ring
    rw [hcalc]; norm_num

/-- **Contrast — without retirement, EVERY bust regime `oscV δ i` (`i` odd) is fatal:** with the
exact same model parameters and any bust demand `3/20 - δ i` (`δ i > 0`), holding the 3 components
accumulated during the boom drains the reserve to failure. -/
theorem inst_no_retire_fails (δ : ℕ → ℝ) {i : ℕ} (hodd : i % 2 ≠ 0) (hδ0 : 0 < δ i)
    (adv : OSt ((ℕ × Bool) × Fin 3 × Set (Fin 3)) →
      Option ((ℕ × Bool) × Fin 3 × Set (Fin 3)))
    {s : OSt ((ℕ × Bool) × Fin 3 × Set (Fin 3))} (hlen : s.xs.length = 3) :
    let Mno : OModel ((ℕ × Bool) × Fin 3 × Set (Fin 3)) (Fin 3) Unit :=
      { instO (oscV δ) adv with retire := fun _ xs => xs }
    ∃ j, (blkO Mno i 1 (oscV δ i) (oscV δ i))^[j] s ∉ Ko Mno := by
  intro Mno
  refine retire_necessary (M := Mno) (by simp [Mno, instO]) (fun _ => rfl) ?_
  simp only [Mno, instO, oscV, hodd, ↓reduceIte, hlen]
  linarith

end UnifiedOpenWorld

end OWRV.OpenWorldUnified
