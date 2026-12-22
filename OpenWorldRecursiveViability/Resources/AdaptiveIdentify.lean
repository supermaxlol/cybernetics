/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.TwoStageSense

/-!
# Adaptive optional-stopping identification and uncountable world classes

Closes Open Question 5 ("Adaptive (optional-stopping) identification of the world, and uncountable
world classes"):

## 1. Adaptive optional-stopping identification (finite `Θ`, history-dependent laws)

Given a finite set of worlds `Θ`, prior `pr : Θ → ℝ`, and history-dependent observation laws
`P : Θ → List Ω → Ω → ℝ`, the agent maintains unnormalized posterior weights `W : Θ → ℝ`
(`W₀ θ = pr θ`, updating `W' θ = W θ · P θ h ω`) and may stop at any time with a declaration
`dec : List Ω → (Θ → ℝ) → Option Θ` provided it only declares `some θ̂` when the posterior mass
reaches at least `1 - δ` (`(1 - δ) · ∑_θ W θ ≤ W θ̂`).

* `bayes_opt_stop_error`: **anytime Bayes error bound** — under the prior mixture `∑_θ pr θ · P_θ`,
  the probability that the agent stops and outputs a wrong world `θ̂ ≠ θ` within any horizon `H` is
  at most `δ`, for **every** horizon `H` and **every** history-dependent stopping rule respecting
  the posterior threshold.
* `opt_stop_timeout_bound`: **exponential convergence of optional stopping** — under true world
  `θ₀` with pairwise Chernoff separation `∑_ω (P θ₀ h ω)^(1 - s) (P θ' h ω)^s ≤ β < 1` (`s ∈ (0, 1)`),
  the probability that the posterior threshold `1 - δ` has not yet been reached by time `H` is at
  most `∑_{θ' ≠ θ₀} (((1 - δ) (|Θ| - 1) pr θ') / (δ · pr θ₀))^s · β^H`.

## 2. Uncountable world classes (`[0, 1]` with Lipschitz observation kernels)

* `uncountable_exact_impossible`: for any Lipschitz observation kernel `P : ℝ → Ω → ℝ` on `[0, 1]`
  (`|P θ₁ ω - P θ₂ ω| ≤ L |θ₁ - θ₂|`), for every `n : ℕ` and every `η > 0`, there exist distinct
  `θ₁ ≠ θ₂` in `[0, 1]` such that **every** randomized adaptive policy with at most `n` observations
  has `P_{θ₁}(wrong) + P_{θ₂}(wrong) ≥ (1 - η) / 2` (so worst-case exact identification error on
  `[0, 1]` cannot fall below `1/4`, regardless of how many finite probes `n` are used).
* `uncountable_eps_net_ident`: **positive ε-net identification bound on `[0, 1]`** — covering
  `[0, 1]` by `M` grid cells of radius `≤ ε` (for any `ε > 0`, `M = ⌈1 / ε⌉`), if every true
  `θ ∈ [0, 1]` lies in a cell `k₀` whose observation law `P θ` is separated from far cells
  (`|g_j - g_{k₀}| ≥ 2 ε`) with Chernoff factor `≤ β_ε < 1`, then after `τ` probes the probability
  of selecting a cell at distance `> 2 ε` from `θ` is at most `M · β_ε^τ`.

Not covered: infinite-horizon expected stopping time `E[τ]` without a horizon cap (the results
give anytime error control and exponential tail decay of the stopping time `P(τ > H) ≤ C β^H`).
Statements about the model.
-/

namespace OWRV.AdaptiveIdentify

open Finset Real OWRV.TwoStageSense

/-! ### 1. Adaptive optional-stopping identification -/

section OptionalStopping

variable {Ω Θ : Type*} [Fintype Ω] [Fintype Θ] [DecidableEq Θ]

/-- One Bayesian weight update after observing `ω` at history `h`. -/
noncomputable def updW (P : Θ → List Ω → Ω → ℝ) (h : List Ω) (W : Θ → ℝ) (ω : Ω) : Θ → ℝ :=
  fun θ => W θ * P θ h ω

/-- Unnormalized posterior error mass of an optional-stopping rule `dec` up to horizon `H`:
when `dec h W = some θh`, incurs error mass `∑_{θ ≠ θh} W θ`; when `dec h W = none`, continues. -/
noncomputable def optStopErr (P : Θ → List Ω → Ω → ℝ)
    (dec : List Ω → (Θ → ℝ) → Option Θ) : ℕ → List Ω → (Θ → ℝ) → ℝ
  | 0, h, W =>
    match dec h W with
    | some θh => ∑ θ ∈ univ.erase θh, W θ
    | none => 0
  | H + 1, h, W =>
    match dec h W with
    | some θh => ∑ θ ∈ univ.erase θh, W θ
    | none => ∑ ω, optStopErr P dec H (ω :: h) (updW P h W ω)

/-- A stopping rule respects posterior threshold `1 - δ` if whenever it declares `some θh`,
the posterior mass on `θh` is at least `1 - δ`. -/
def RespectsThreshold (dec : List Ω → (Θ → ℝ) → Option Θ) (δ : ℝ) : Prop :=
  ∀ h W θh, (∀ θ, 0 ≤ W θ) → dec h W = some θh → (1 - δ) * (∑ θ, W θ) ≤ W θh

/-- **Anytime Bayes error bound for adaptive optional stopping:**
for any history-dependent observation laws `P`, any `δ ≥ 0`, and any stopping rule `dec` respecting
posterior threshold `1 - δ`, the total Bayes wrong-identification probability within `H` steps is at
most `δ · ∑_θ W θ` (hence `≤ δ` when `∑_θ pr θ = 1`), for **every** horizon `H`. -/
theorem bayes_opt_stop_error {P : Θ → List Ω → Ω → ℝ} {dec : List Ω → (Θ → ℝ) → Option Θ} {δ : ℝ}
    (hP0 : ∀ θ h ω, 0 ≤ P θ h ω) (hP1 : ∀ θ h, ∑ ω, P θ h ω = 1)
    (hδ : 0 ≤ δ) (hdec : RespectsThreshold dec δ) (H : ℕ) :
    ∀ (h : List Ω) (W : Θ → ℝ), (∀ θ, 0 ≤ W θ) →
      optStopErr P dec H h W ≤ δ * ∑ θ, W θ := by
  have hstop_le : ∀ h W θh, (∀ θ, 0 ≤ W θ) → dec h W = some θh →
      ∑ θ ∈ univ.erase θh, W θ ≤ δ * ∑ θ, W θ := by
    intro h W θh hW hd
    have hthr := hdec h W θh hW hd
    have hsplit : W θh + ∑ θ ∈ univ.erase θh, W θ = ∑ θ, W θ :=
      Finset.add_sum_erase univ W (Finset.mem_univ θh)
    linarith
  induction H with
  | zero =>
    intro h W hW
    simp only [optStopErr]
    cases hd : dec h W with
    | none => exact mul_nonneg hδ (sum_nonneg fun θ _ => hW θ)
    | some θh => exact hstop_le h W θh hW hd
  | succ H ih =>
    intro h W hW
    simp only [optStopErr]
    cases hd : dec h W with
    | some θh => exact hstop_le h W θh hW hd
    | none =>
      calc ∑ ω, optStopErr P dec H (ω :: h) (updW P h W ω)
          ≤ ∑ ω, δ * ∑ θ, updW P h W ω θ :=
            sum_le_sum fun ω _ => ih (ω :: h) (updW P h W ω)
              (fun θ => mul_nonneg (hW θ) (hP0 θ h ω))
        _ = δ * ∑ ω, ∑ θ, W θ * P θ h ω := by rw [← mul_sum]; rfl
        _ = δ * ∑ θ, W θ * ∑ ω, P θ h ω := by
            congr 1; rw [Finset.sum_comm]
            refine sum_congr rfl fun θ _ => by rw [mul_sum]
        _ = δ * ∑ θ, W θ := by simp [hP1]

open Classical in
/-- Probability under true world `θ₀` that posterior threshold `(1 - δ) ∑ W ≤ W θ₀` is NOT yet met
at horizon `H`. -/
noncomputable def notYetP (P : Θ → List Ω → Ω → ℝ) (θ₀ : Θ) (δ : ℝ) :
    ℕ → List Ω → (Θ → ℝ) → ℝ
  | 0, _, W => if (1 - δ) * (∑ θ, W θ) ≤ W θ₀ then 0 else 1
  | H + 1, h, W =>
    if (1 - δ) * (∑ θ, W θ) ≤ W θ₀ then 0
    else ∑ ω, P θ₀ h ω * notYetP P θ₀ δ H (ω :: h) (updW P h W ω)

/-- Pairwise threshold exceedance probability: under `θ₀`, probability that after `H` steps
`c · W θ₀ ≤ W θ'`. -/
noncomputable def pairExceedP (P : Θ → List Ω → Ω → ℝ) (θ₀ θ' : Θ) (c : ℝ) :
    ℕ → List Ω → ℝ → ℝ
  | 0, _, R => if c ≤ R then 1 else 0
  | H + 1, h, R =>
    ∑ ω, P θ₀ h ω * pairExceedP P θ₀ θ' c H (ω :: h) (R * (P θ' h ω / P θ₀ h ω))

omit [Fintype Θ] [DecidableEq Θ] in
theorem pairExceed_le {P : Θ → List Ω → Ω → ℝ} {θ₀ θ' : Θ} {c β s : ℝ}
    (hP0 : ∀ h ω, 0 < P θ₀ h ω) (hP' : ∀ h ω, 0 ≤ P θ' h ω)
    (hc : 0 < c) (hs0 : 0 < s) (hβ0 : 0 ≤ β)
    (hβ : ∀ h, ∑ ω, (P θ₀ h ω) ^ (1 - s) * (P θ' h ω) ^ s ≤ β) (H : ℕ) :
    ∀ (h : List Ω) (R : ℝ), 0 ≤ R → pairExceedP P θ₀ θ' c H h R ≤ (R / c) ^ s * β ^ H := by
  induction H with
  | zero =>
    intro h R hR
    simp only [pairExceedP, pow_zero, mul_one]
    split_ifs with h1
    · have hge1 : 1 ≤ R / c := (one_le_div hc).mpr h1
      exact one_le_rpow hge1 hs0.le
    · exact rpow_nonneg (div_nonneg hR hc.le) s
  | succ H ih =>
    intro h R hR
    simp only [pairExceedP]
    have hpt : ∀ ω, P θ₀ h ω * pairExceedP P θ₀ θ' c H (ω :: h) (R * (P θ' h ω / P θ₀ h ω)) ≤
        (R / c) ^ s * β ^ H * ((P θ₀ h ω) ^ (1 - s) * (P θ' h ω) ^ s) := by
      intro ω
      have hpos0 := hP0 h ω
      have hnn' := hP' h ω
      have hR' : 0 ≤ R * (P θ' h ω / P θ₀ h ω) := mul_nonneg hR (div_nonneg hnn' hpos0.le)
      have h1 := mul_le_mul_of_nonneg_left (ih (ω :: h) _ hR') hpos0.le
      have hdiv_rew : R * (P θ' h ω / P θ₀ h ω) / c = (R / c) * (P θ' h ω / P θ₀ h ω) := by ring
      have hpow : (R * (P θ' h ω / P θ₀ h ω) / c) ^ s =
          (R / c) ^ s * (P θ' h ω) ^ s / (P θ₀ h ω) ^ s := by
        rw [hdiv_rew, mul_rpow (div_nonneg hR hc.le) (div_nonneg hnn' hpos0.le),
          div_rpow hnn' hpos0.le, mul_div_assoc]
      have hsub : P θ₀ h ω / (P θ₀ h ω) ^ s = (P θ₀ h ω) ^ (1 - s) := by
        rw [rpow_sub hpos0, rpow_one]
      have heq : P θ₀ h ω * ((R * (P θ' h ω / P θ₀ h ω) / c) ^ s * β ^ H) =
          (R / c) ^ s * β ^ H * ((P θ₀ h ω) ^ (1 - s) * (P θ' h ω) ^ s) := by
        rw [hpow, ← hsub]
        have hne : (P θ₀ h ω) ^ s ≠ 0 := (rpow_pos_of_pos hpos0 s).ne'
        field_simp
      linarith
    calc ∑ ω, P θ₀ h ω * pairExceedP P θ₀ θ' c H (ω :: h) (R * (P θ' h ω / P θ₀ h ω))
        ≤ ∑ ω, (R / c) ^ s * β ^ H * ((P θ₀ h ω) ^ (1 - s) * (P θ' h ω) ^ s) :=
          sum_le_sum fun ω _ => hpt ω
      _ = (R / c) ^ s * β ^ H * ∑ ω, (P θ₀ h ω) ^ (1 - s) * (P θ' h ω) ^ s := by rw [mul_sum]
      _ ≤ (R / c) ^ s * β ^ H * β :=
          mul_le_mul_of_nonneg_left (hβ h)
            (mul_nonneg (rpow_nonneg (div_nonneg hR hc.le) s) (pow_nonneg hβ0 H))
      _ = (R / c) ^ s * β ^ (H + 1) := by ring

/-- **Exponential convergence of adaptive optional stopping:**
under true world `θ₀`, if `2 ≤ Fintype.card Θ`, `0 < δ < 1`, and pairwise Chernoff separation
is `≤ β`, the probability that the posterior threshold `1 - δ` has not been reached by step `H`
decays exponentially as `β^H`. -/
theorem opt_stop_timeout_bound {P : Θ → List Ω → Ω → ℝ} {θ₀ : Θ} {δ β s : ℝ}
    (hcard : 2 ≤ Fintype.card Θ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hP0 : ∀ h ω, 0 < P θ₀ h ω) (hP' : ∀ θ' h ω, 0 ≤ P θ' h ω)
    (hs0 : 0 < s) (hβ0 : 0 ≤ β)
    (hβ : ∀ θ' ∈ univ.erase θ₀, ∀ h, ∑ ω, (P θ₀ h ω) ^ (1 - s) * (P θ' h ω) ^ s ≤ β)
    (H : ℕ) :
    let m : ℝ := ((Fintype.card Θ - 1 : ℕ) : ℝ)
    let c : ℝ := δ / ((1 - δ) * m)
    ∀ (h : List Ω) (W : Θ → ℝ), 0 < W θ₀ → (∀ θ, 0 ≤ W θ) →
      notYetP P θ₀ δ H h W ≤
        (∑ θ' ∈ univ.erase θ₀, (W θ' / (c * W θ₀)) ^ s) * β ^ H := by
  intro m c
  have hcard_er : (univ.erase θ₀).card = Fintype.card Θ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ θ₀), Finset.card_univ]
  have hm_pos : 0 < m := by
    unfold m
    have : 0 < Fintype.card Θ - 1 := by omega
    exact_mod_cast this
  have hc_pos : 0 < c := by unfold c; positivity
  have hunion : ∀ (k : ℕ) (h : List Ω) (W : Θ → ℝ), 0 < W θ₀ → (∀ θ, 0 ≤ W θ) →
      notYetP P θ₀ δ k h W ≤ ∑ θ' ∈ univ.erase θ₀, pairExceedP P θ₀ θ' c k h (W θ' / W θ₀) := by
    intro k
    induction k with
    | zero =>
      intro h W hW0 hW
      simp only [notYetP, pairExceedP]
      split_ifs with hthr
      · exact sum_nonneg fun θ' _ => by split_ifs <;> norm_num
      · push Not at hthr
        have hsplit : W θ₀ + ∑ θ' ∈ univ.erase θ₀, W θ' = ∑ θ, W θ :=
          Finset.add_sum_erase univ W (Finset.mem_univ θ₀)
        have hsum_gt : δ / (1 - δ) * W θ₀ < ∑ θ' ∈ univ.erase θ₀, W θ' := by
          have h1 : δ * W θ₀ < (1 - δ) * ∑ θ' ∈ univ.erase θ₀, W θ' := by nlinarith
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
          linarith
        -- Pigeonhole: some θ' ∈ univ.erase θ₀ has W θ' ≥ c * W θ₀
        have hex : ∃ θ' ∈ univ.erase θ₀, c ≤ W θ' / W θ₀ := by
          by_contra hall
          push Not at hall
          have hle : ∑ θ' ∈ univ.erase θ₀, W θ' ≤ ∑ _θ' ∈ univ.erase θ₀, c * W θ₀ := by
            refine sum_le_sum fun θ' hmem => ?_
            have hlt := (div_lt_iff₀ hW0).mp (hall θ' hmem)
            exact hlt.le
          rw [Finset.sum_const, nsmul_eq_mul, hcard_er] at hle
          have hcm : m * (c * W θ₀) = δ / (1 - δ) * W θ₀ := by
            have hm_ne : m ≠ 0 := hm_pos.ne'
            have hd_ne : 1 - δ ≠ 0 := by linarith
            unfold c; field_simp
          change ∑ θ' ∈ univ.erase θ₀, W θ' ≤ m * (c * W θ₀) at hle
          linarith
        obtain ⟨θ', hmem, hge⟩ := hex
        have h1 : (1 : ℝ) ≤ if c ≤ W θ' / W θ₀ then 1 else 0 := by simp [hge]
        exact h1.trans (Finset.single_le_sum
          (f := fun x => if c ≤ W x / W θ₀ then (1 : ℝ) else 0)
          (fun x _ => by split_ifs <;> norm_num) hmem)
    | succ k ih =>
      intro h W hW0 hW
      simp only [notYetP, pairExceedP]
      split_ifs with hthr
      · have hnn : ∀ θ' ∈ univ.erase θ₀,
            0 ≤ ∑ ω, P θ₀ h ω * pairExceedP P θ₀ θ' c k (ω :: h)
              (W θ' / W θ₀ * (P θ' h ω / P θ₀ h ω)) := by
          intro θ' _
          refine sum_nonneg fun ω _ => mul_nonneg (hP0 h ω).le ?_
          clear ih hthr
          suffices ∀ n h' R', 0 ≤ pairExceedP P θ₀ θ' c n h' R' from this _ _ _
          intro n
          induction n with
          | zero => intro _ _; simp only [pairExceedP]; split_ifs <;> norm_num
          | succ n ihn =>
            intro h' R'; simp only [pairExceedP]
            exact sum_nonneg fun y _ => mul_nonneg (hP0 h' y).le (ihn _ _)
        exact sum_nonneg hnn
      · calc ∑ ω, P θ₀ h ω * notYetP P θ₀ δ k (ω :: h) (updW P h W ω)
            ≤ ∑ ω, P θ₀ h ω * ∑ θ' ∈ univ.erase θ₀,
                pairExceedP P θ₀ θ' c k (ω :: h) (updW P h W ω θ' / updW P h W ω θ₀) :=
              sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
                (ih (ω :: h) (updW P h W ω) (mul_pos hW0 (hP0 h ω))
                  (fun θ => mul_nonneg (hW θ) (hP' θ h ω))) (hP0 h ω).le
          _ = ∑ θ' ∈ univ.erase θ₀, ∑ ω, P θ₀ h ω *
                pairExceedP P θ₀ θ' c k (ω :: h) (W θ' / W θ₀ * (P θ' h ω / P θ₀ h ω)) := by
              simp only [mul_sum]
              rw [Finset.sum_comm]
              refine sum_congr rfl fun θ' _ => sum_congr rfl fun ω _ => ?_
              unfold updW
              congr 2
              ring
  intro h W hW0 hW
  refine (hunion H h W hW0 hW).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun θ' hmem => ?_
  have h1 := pairExceed_le hP0 (hP' θ') hc_pos hs0 hβ0 (hβ θ' hmem) H h (W θ' / W θ₀)
    (div_nonneg (hW θ') hW0.le)
  have hdiv : W θ' / W θ₀ / c = W θ' / (c * W θ₀) := by rw [div_div, mul_comm]
  rwa [hdiv] at h1

end OptionalStopping

/-! ### 2. Uncountable world classes on `[0, 1]` -/

section Uncountable

variable {Ω : Type*} [Fintype Ω]

/-- **Impossibility of exact finite-sample identification on `[0, 1]`:**
if `P : ℝ → Ω → ℝ` is positive and `L`-Lipschitz on `[0, 1]`, then for EVERY finite probe budget
`n : ℕ` and EVERY `η ∈ (0, 1)`, there exist distinct worlds `θ₁ ≠ θ₂` in `[0, 1]` such that EVERY
randomized adaptive policy `pol` using at most `n` probes satisfies
`P_{θ₁}(fire) + P_{θ₂}(quiet) ≥ (1 - η) / 2` (so worst-case error cannot fall below `1/4`). -/
theorem uncountable_exact_impossible [Nonempty Ω] {P : ℝ → Ω → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hPpos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ ω, 0 < P θ ω)
    (hPsum : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∑ ω, P θ ω = 1)
    (hLip : ∀ θ₁ ∈ Set.Icc (0 : ℝ) 1, ∀ θ₂ ∈ Set.Icc (0 : ℝ) 1, ∀ ω,
      |P θ₁ ω - P θ₂ ω| ≤ L * |θ₁ - θ₂|)
    (n : ℕ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ θ₁ ∈ Set.Icc (0 : ℝ) 1, ∃ θ₂ ∈ Set.Icc (0 : ℝ) 1, θ₁ ≠ θ₂ ∧
      ∀ (pol : RandPolicy Ω), ValidPolicy pol → ∀ H,
        (1 - η) / 2 ≤ rFireP (fun _ => P θ₁) pol H n [] + rQuietP (fun _ => P θ₂) pol H n [] := by
  -- Pick `δ > 0` small enough that `(1 - card Ω * L * δ)^(2n) ≥ 1 - η` and `δ ≤ 1`.
  -- By Bernoulli's inequality: `(1 - x)^(2n) ≥ 1 - 2n * x` for `x ∈ [0, 1]`.
  set N : ℝ := (Fintype.card Ω : ℝ)
  have hNpos : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos (α := Ω)
  set denom : ℝ := (2 * (n : ℝ) + 1) * (N * L + 1)
  have hden : 0 < denom := by positivity
  set δ : ℝ := min 1 (η / denom)
  have hδpos : 0 < δ := lt_min zero_lt_one (div_pos hη0 hden)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ_eta : δ ≤ η / denom := min_le_right _ _
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, δ, ⟨hδpos.le, hδ1⟩, hδpos.ne, fun pol hpol H => ?_⟩
  set ρ : ℝ := 1 - N * L * δ
  have hNLδ : N * L * δ ≤ η / (2 * (n : ℝ) + 1) := by
    have h1 : N * L ≤ N * L + 1 := by linarith
    have h2 : N * L * δ ≤ (N * L + 1) * (η / denom) :=
      mul_le_mul h1 hδ_eta hδpos.le (by positivity)
    have h3 : (N * L + 1) * (η / denom) = η / (2 * (n : ℝ) + 1) := by
      unfold denom; field_simp
    linarith
  have hη_le : η / (2 * (n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hρ0 : 0 ≤ ρ := by unfold ρ; linarith
  have hρ1 : ρ ≤ 1 := by
    unfold ρ
    have hnn : 0 ≤ N * L * δ := by positivity
    linarith
  have hbc : ∀ _h : List Ω, ρ ≤ ∑ ω, sqrt (P 0 ω * P δ ω) := by
    intro _
    have hpt : ∀ ω, P 0 ω - L * δ ≤ sqrt (P 0 ω * P δ ω) := by
      intro ω
      have h0 := hPpos 0 ⟨le_rfl, zero_le_one⟩ ω
      have hd := hPpos δ ⟨hδpos.le, hδ1⟩ ω
      have hlip := hLip 0 ⟨le_rfl, zero_le_one⟩ δ ⟨hδpos.le, hδ1⟩ ω
      rw [zero_sub, abs_neg, abs_of_pos hδpos] at hlip
      have hle_d : P 0 ω - L * δ ≤ P δ ω := by linarith [(abs_le.mp hlip).2]
      rcases le_or_gt (P 0 ω - L * δ) 0 with hneg | hpos
      · exact hneg.trans (Real.sqrt_nonneg _)
      · have hsq : (P 0 ω - L * δ) ^ 2 ≤ P 0 ω * P δ ω := by
          have : P 0 ω - L * δ ≤ P 0 ω := by nlinarith
          nlinarith
        rw [← Real.sqrt_sq hpos.le]
        exact Real.sqrt_le_sqrt hsq
    calc ρ = (∑ ω, P 0 ω) - N * L * δ := by rw [hPsum 0 ⟨le_rfl, zero_le_one⟩]
      _ = ∑ ω, (P 0 ω - L * δ) := by
          rw [sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; unfold N; ring
      _ ≤ ∑ ω, sqrt (P 0 ω * P δ ω) := sum_le_sum fun ω _ => hpt ω
  have hlow := rand_sense_lower (fun _ => hPpos 0 ⟨le_rfl, zero_le_one⟩)
    (fun _ => hPpos δ ⟨hδpos.le, hδ1⟩) (fun _ => hPsum 0 ⟨le_rfl, zero_le_one⟩)
    (fun _ => hPsum δ ⟨hδpos.le, hδ1⟩) hρ0 hρ1 hbc hpol H n []
  -- Bernoulli: `1 - (2 * n) * (N * L * δ) ≤ (1 - N * L * δ) ^ (2 * n)`
  have hbern : 1 - ((2 * n : ℕ) : ℝ) * (N * L * δ) ≤ ρ ^ (2 * n) := by
    have hx : -2 ≤ -(N * L * δ) := by linarith
    have h := one_add_mul_le_pow hx (2 * n)
    unfold ρ
    have hrew : (1 : ℝ) + -(N * L * δ) = 1 - N * L * δ := by ring
    rw [hrew] at h
    linarith
  have hbound : 1 - η ≤ ρ ^ (2 * n) := by
    have h2n : ((2 * n : ℕ) : ℝ) * (N * L * δ) ≤ η := by
      have hmul := mul_le_mul_of_nonneg_left hNLδ (Nat.cast_nonneg (α := ℝ) (2 * n))
      have hdiv : ((2 * n : ℕ) : ℝ) * (η / (2 * (n : ℝ) + 1)) ≤ η := by
        have hpos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
        rw [mul_div_assoc', div_le_iff₀ hpos]
        push_cast; nlinarith
      exact hmul.trans hdiv
    linarith
  linarith

/-- Grid center `k / M` for `k : Fin M`. -/
noncomputable def gridPt (M : ℕ) (k : Fin M) : ℝ := (k.1 : ℝ) / (M : ℝ)

omit [Fintype Ω] in
/-- **Covering `[0, 1]` by an `ε`-net:** for every `ε > 0`, there exists `M ≥ 1` such that every
`θ ∈ [0, 1]` is within distance `ε` of some grid point `gridPt M k`. -/
theorem eps_net_cover {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∃ k : Fin M, |θ - gridPt M k| ≤ ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  have hM1 : 1 ≤ M := by
    by_contra h
    have h0 : M = 0 := by omega
    subst h0; simp at hM; linarith [div_pos zero_lt_one hε]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  refine ⟨M, hM1, fun θ ⟨hθ0, hθ1⟩ => ?_⟩
  set idx := min (M - 1) ⌊θ * (M : ℝ)⌋₊
  have hidx_lt : idx < M := by omega
  refine ⟨⟨idx, hidx_lt⟩, ?_⟩
  unfold gridPt
  dsimp only
  have hinv : 1 / (M : ℝ) ≤ ε := by
    have := (div_lt_iff₀ hε).mp hM
    rw [div_le_iff₀ hMpos]; linarith
  by_cases htop : ⌊θ * (M : ℝ)⌋₊ ≤ M - 1
  · have hidx_eq : idx = ⌊θ * (M : ℝ)⌋₊ := min_eq_right htop
    rw [hidx_eq]
    have hfl1 : (⌊θ * (M : ℝ)⌋₊ : ℝ) ≤ θ * (M : ℝ) := Nat.floor_le (by positivity)
    have hfl2 : θ * (M : ℝ) < (⌊θ * (M : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [abs_le]
    constructor
    · have : (⌊θ * (M : ℝ)⌋₊ : ℝ) / (M : ℝ) ≤ θ := (div_le_iff₀ hMpos).mpr hfl1
      linarith
    · have : θ - (⌊θ * (M : ℝ)⌋₊ : ℝ) / (M : ℝ) ≤ 1 / (M : ℝ) := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hMpos]; linarith
      linarith
  · have hidx_eq : idx = M - 1 := min_eq_left (by omega)
    rw [hidx_eq]
    have hge : (M - 1 : ℕ) ≤ ⌊θ * (M : ℝ)⌋₊ := by omega
    have hge' : ((M - 1 : ℕ) : ℝ) ≤ θ * (M : ℝ) :=
      le_trans (by exact_mod_cast hge) (Nat.floor_le (by positivity))
    have hMsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub hM1]; simp
    rw [hMsub] at hge' ⊢
    rw [abs_le]
    constructor
    · have : ((M : ℝ) - 1) / (M : ℝ) ≤ θ := (div_le_iff₀ hMpos).mpr hge'
      linarith
    · have : θ - ((M : ℝ) - 1) / (M : ℝ) ≤ 1 / (M : ℝ) := by
        have : ((M : ℝ) - 1) / (M : ℝ) + 1 / (M : ℝ) = 1 := by field_simp; ring
        linarith
      linarith

open Classical in
/-- Probability under unknown `θ ∈ [0, 1]` that some far grid cell `j` (`|g_j - θ| > 2 ε`)
ties or beats the true cell `k₀`'s reference law `Q k₀` after `τ` noisy probes. -/
noncomputable def netErrP {M : ℕ} (Pθ : Ω → ℝ) (Q : Fin M → Ω → ℝ) (k₀ : Fin M)
    (far : Finset (Fin M)) : ℕ → (Fin M → ℝ) → ℝ
  | 0, R => if ∃ j ∈ far, 1 ≤ R j then 1 else 0
  | τ + 1, R =>
    ∑ ω, Pθ ω * netErrP Pθ Q k₀ far τ (fun j => R j * (Q j ω / Q k₀ ω))

/-- **Positive `ε`-net identification bound on the uncountable space `[0, 1]`:**
if for every `θ ∈ [0, 1]` in grid cell `k₀`, every far grid cell `j ∈ far` satisfies the
Chernoff separation `∑_ω P θ ω · (Q j ω / Q k₀ ω)^s ≤ β` (`s > 0`), then after `τ` noisy probes
the probability of outputting any far grid cell is at most `M · β^τ`. -/
theorem uncountable_eps_net_ident {M : ℕ} {Pθ : Ω → ℝ} {Q : Fin M → Ω → ℝ} {k₀ : Fin M}
    {far : Finset (Fin M)} {β s : ℝ}
    (hP0 : ∀ ω, 0 ≤ Pθ ω) (hQ0 : ∀ ω, 0 < Q k₀ ω) (hQj : ∀ j ω, 0 ≤ Q j ω)
    (hs0 : 0 < s) (hβ0 : 0 ≤ β)
    (hβ : ∀ j ∈ far, ∑ ω, Pθ ω * (Q j ω / Q k₀ ω) ^ s ≤ β) (τ : ℕ) :
    netErrP Pθ Q k₀ far τ (fun _ => 1) ≤ (M : ℝ) * β ^ τ := by
  have hgen : ∀ (t : ℕ) (R : Fin M → ℝ), (∀ j, 0 ≤ R j) →
      netErrP Pθ Q k₀ far t R ≤ (∑ j ∈ far, (R j) ^ s) * β ^ t := by
    intro t
    induction t with
    | zero =>
      intro R hR
      simp only [netErrP, pow_zero, mul_one]
      split_ifs with hex
      · obtain ⟨j, hj, h1⟩ := hex
        have hrp : (1 : ℝ) ≤ (R j) ^ s := one_le_rpow h1 hs0.le
        exact hrp.trans (Finset.single_le_sum (fun x _ => rpow_nonneg (hR x) s) hj)
      · exact sum_nonneg fun x _ => rpow_nonneg (hR x) s
    | succ t ih =>
      intro R hR
      simp only [netErrP]
      calc ∑ ω, Pθ ω * netErrP Pθ Q k₀ far t (fun j => R j * (Q j ω / Q k₀ ω))
          ≤ ∑ ω, Pθ ω * ((∑ j ∈ far, (R j * (Q j ω / Q k₀ ω)) ^ s) * β ^ t) :=
            sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
              (ih _ (fun j => mul_nonneg (hR j) (div_nonneg (hQj j ω) (hQ0 ω).le))) (hP0 ω)
        _ = (∑ j ∈ far, (R j) ^ s * ∑ ω, Pθ ω * (Q j ω / Q k₀ ω) ^ s) * β ^ t := by
            rw [sum_mul]
            have h1 : ∀ ω, Pθ ω * ((∑ j ∈ far, (R j * (Q j ω / Q k₀ ω)) ^ s) * β ^ t) =
                ∑ j ∈ far, ((R j) ^ s * (Pθ ω * (Q j ω / Q k₀ ω) ^ s)) * β ^ t := by
              intro ω
              rw [← mul_assoc, mul_sum, sum_mul]
              refine sum_congr rfl fun j _ => ?_
              rw [mul_rpow (hR j) (div_nonneg (hQj j ω) (hQ0 ω).le)]; ring
            rw [sum_congr rfl fun ω _ => h1 ω, Finset.sum_comm]
            refine sum_congr rfl fun j _ => ?_
            rw [← sum_mul, mul_sum]
        _ ≤ (∑ j ∈ far, (R j) ^ s * β) * β ^ t :=
            mul_le_mul_of_nonneg_right
              (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hβ j hj) (rpow_nonneg (hR j) s))
              (pow_nonneg hβ0 t)
        _ = (∑ j ∈ far, (R j) ^ s) * β ^ (t + 1) := by rw [← sum_mul, pow_succ]; ring
  have h1 := hgen τ (fun _ => 1) (fun _ => zero_le_one)
  have hcard : (far.card : ℝ) ≤ (M : ℝ) := by
    have : far.card ≤ Fintype.card (Fin M) := Finset.card_le_univ far
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hsum1 : ∑ _j ∈ far, (1 : ℝ) ^ s = (far.card : ℝ) := by simp
  rw [hsum1] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hcard (pow_nonneg hβ0 τ))

end Uncountable

end OWRV.AdaptiveIdentify
