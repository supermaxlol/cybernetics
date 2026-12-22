/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.OpenWorldUnified

/-!
# Unknown pre- and post-change laws, optimal Chernoff exponents, and noisy hidden-type inference

Closes three remaining mathematical limits noted in `OpenWorldUnified` and `README.md`:

1. **Optimal Chernoff exponent `s ∈ (0, 1)` (`chernoff_step`, `chernoff_strictly_better_than_bc`):**
   Every previous detection bound (`AnytimeDetect`, `AnytimeChain`, `OpenWorldUnified`) used
   `1 / √M`, locking the tail exponent to the Bhattacharyya coefficient (`s = 1/2`). Replacing
   `√M` by `M^s` for arbitrary `s ∈ (0, 1)` gives `β_s^(W+1) · ((A / pr θ₀)(T+1)(T+2))^s` with
   `β_s ≥ sup_h ∑_ω q(h, ω)^s · ν(h, ω)^(1 - s)`. On an asymmetric channel (`chernoff_strictly_better_than_bc`),
   `s = 3/4` achieves `β_{3/4} < 7/10 < β_{1/2}`, strictly improving the Bhattacharyya exponent.

2. **Unknown pre-change laws via dominating envelopes (`env_fa_anytime`, `env_bad_anytime`,
   `env_uncountable_family`, `env_agent_forever`):**
   Replacing the known pre-change law `μ` in the Shiryaev–Roberts denominator by ANY positive
   envelope `q : List Ω → Ω → ℝ` dominating the pre-change family (`∀ h ω, μ h ω ≤ q h ω`) preserves
   the supermartingale property `E_μ[ν_θ / q] ≤ 1` for **every** unknown `μ ≤ q` — including
   **uncountable**, history-dependent pre-change families — while the mixture over `ν_θ` handles an
   unknown post-change law simultaneously. `env_uncountable_family` proves a uniform separation
   `β_q < 4/5 < 1` across the uncountable family `{μ : ∀ h, μ h true ≤ 1/5}`.

3. **Noisy / stochastic hidden newcomer type inference (`pair_miss_le`, `noisy_ident_error`,
   `noisy_stream_exists`, `joint_env_and_noisy_types`):**
   Replaces `OpenWorldUnified`'s noise-free component observations with noisy history-dependent
   observation laws `P : Θ_c → List Ω_c → Ω_c → ℝ`. After `τ` probes, maximum-likelihood
   identification fails with probability at most `(|Θ_c| - 1) · β_c^τ` (`noisy_ident_error`) for
   any Chernoff exponent `s ∈ (0, 1)`. Across infinitely many newcomers with logarithmically growing
   probe lengths `τ k`, total misidentification risk is `≤ ε / 2` (`noisy_stream_exists`), combining
   with `env_agent_forever` into one `≤ ε` bound (`joint_env_and_noisy_types`).

Not covered: the pre-change envelope `q` must satisfy `∑_ω q(h, ω)^s ν(h, ω)^(1 - s) < 1` (which
rules out pre-change families whose envelope overlaps the post-change law too heavily); the post-change
mixture still ranges over a known finite candidate family `Θ_env`. Statements about the model.
-/

namespace OWRV.CompositeNoisy

open Finset Real OWRV.AnytimeDetect OWRV.AnytimeChain OWRV.AgentChain OWRV.Forever
  OWRV.OpenWorldUnified

/-! ### 1. Optimal Chernoff step & unknown pre-change envelope + unknown post-change mixture -/

section EnvelopeChernoff

variable {Ω Θ : Type*} [Fintype Ω] [Fintype Θ]

omit [Fintype Ω] [Fintype Θ] in
/-- **General Chernoff step (`s ∈ (0, 1)`):** replaces `AnytimeDetect.bc_step` (`s = 1/2`)
with an arbitrary exponent `s ∈ (0, 1)`: `b · (c / x^s) ≤ (c / M^s) · (a^s · b^(1 - s))`. -/
theorem chernoff_step {a b M x c s : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 0 < M)
    (hs0 : 0 < s) (hx : M * (b / a) ≤ x) (hc : 0 ≤ c) :
    b * (c / x ^ s) ≤ c / M ^ s * (a ^ s * b ^ (1 - s)) := by
  have hm0 : 0 < M * (b / a) := by positivity
  have h1 : (M * (b / a)) ^ s ≤ x ^ s := rpow_le_rpow hm0.le hx hs0.le
  have h2 : (M * (b / a)) ^ s = M ^ s * b ^ s / a ^ s := by
    rw [mul_rpow hM.le (div_nonneg hb.le ha.le), div_rpow hb.le ha.le, mul_div_assoc]
  have hpos : 0 < M ^ s * b ^ s / a ^ s := by
    have := rpow_pos_of_pos hM s
    have := rpow_pos_of_pos hb s
    have := rpow_pos_of_pos ha s
    positivity
  have hba : b / b ^ s = b ^ (1 - s) := by
    rw [rpow_sub hb, rpow_one]
  calc b * (c / x ^ s) = b * c / x ^ s := by ring
    _ ≤ b * c / (M ^ s * b ^ s / a ^ s) := by
        rw [← h2]; exact div_le_div_of_nonneg_left (by positivity) (by rw [h2]; exact hpos) h1
    _ = c / M ^ s * (a ^ s * (b / b ^ s)) := by
        have hMs : M ^ s ≠ 0 := (rpow_pos_of_pos hM s).ne'
        have hbs : b ^ s ≠ 0 := (rpow_pos_of_pos hb s).ne'
        have has : a ^ s ≠ 0 := (rpow_pos_of_pos ha s).ne'
        field_simp
    _ = c / M ^ s * (a ^ s * b ^ (1 - s)) := by rw [hba]

/-- Envelope-based Shiryaev–Roberts update: uses the dominating envelope `q` in the denominator,
never reading the unknown true pre-change law `μ`. -/
noncomputable def updEnv (q : List Ω → Ω → ℝ) (ν : Θ → List Ω → Ω → ℝ) (A : ℝ)
    (h : List Ω) (M : Θ → ℝ) (ω : Ω) : Θ → ℝ :=
  fun θ => (M θ + wt A h.length) * (ν θ h ω / q h ω)

omit [Fintype Ω] [Fintype Θ] in
theorem updEnv_nonneg {q : List Ω → Ω → ℝ} {ν : Θ → List Ω → Ω → ℝ} {A : ℝ}
    (hq : ∀ h ω, 0 < q h ω) (hν : ∀ θ h ω, 0 ≤ ν θ h ω) (hA : 0 < A)
    {h : List Ω} {M : Θ → ℝ} (hM : ∀ θ, 0 ≤ M θ) (ω : Ω) (θ : Θ) :
    0 ≤ updEnv q ν A h M ω θ :=
  mul_nonneg (add_nonneg (hM θ) (wt_pos hA _).le) (div_nonneg (hν θ h ω) (hq h ω).le)

/-- False-alarm probability under an unknown pre-change law `μ` when the detector uses envelope `q`. -/
noncomputable def envFaP (μ q : List Ω → Ω → ℝ) (ν : Θ → List Ω → Ω → ℝ) (pr : Θ → ℝ) (A : ℝ) :
    ℕ → List Ω → (Θ → ℝ) → ℝ
  | 0, _, M => if 1 ≤ mixStat pr M then 1 else 0
  | n + 1, h, M =>
    if 1 ≤ mixStat pr M then 1
    else ∑ ω, μ h ω * envFaP μ q ν pr A n (ω :: h) (updEnv q ν A h M ω)

/-- Miss probability under unknown post-change law `ν θ₀` when the detector uses envelope `q`. -/
noncomputable def envMissP (q : List Ω → Ω → ℝ) (ν : Θ → List Ω → Ω → ℝ) (pr : Θ → ℝ) (A : ℝ)
    (θ₀ : Θ) : ℕ → List Ω → (Θ → ℝ) → ℝ
  | 0, _, M => if 1 ≤ mixStat pr M then 0 else 1
  | n + 1, h, M =>
    if 1 ≤ mixStat pr M then 0
    else ∑ ω, ν θ₀ h ω * envMissP q ν pr A θ₀ n (ω :: h) (updEnv q ν A h M ω)

/-- Joint failure probability under unknown `μ ≤ q` before the change and unknown `ν θ₀` after. -/
noncomputable def envBadP (μ q : List Ω → Ω → ℝ) (ν : Θ → List Ω → Ω → ℝ) (pr : Θ → ℝ) (A : ℝ)
    (θ₀ : Θ) (W : ℕ) : ℕ → List Ω → (Θ → ℝ) → ℝ
  | 0, h, M => if 1 ≤ mixStat pr M then 1 else envMissP q ν pr A θ₀ (W + 1) h M
  | T + 1, h, M =>
    if 1 ≤ mixStat pr M then 1
    else ∑ ω, μ h ω * envBadP μ q ν pr A θ₀ W T (ω :: h) (updEnv q ν A h M ω)

/-- One-step supermartingale bound for the envelope mixture statistic under ANY `μ ≤ q`. -/
theorem envStat_step {μ q : List Ω → Ω → ℝ} {ν : Θ → List Ω → Ω → ℝ} {pr : Θ → ℝ} {A : ℝ}
    (hA : 0 < A) (hq : ∀ h ω, 0 < q h ω) (hdom : ∀ h ω, μ h ω ≤ q h ω)
    (hν : ∀ θ h ω, 0 ≤ ν θ h ω) (hsν : ∀ θ h, ∑ ω, ν θ h ω = 1)
    (hpr0 : ∀ θ, 0 ≤ pr θ) (hpr1 : ∑ θ, pr θ ≤ 1)
    (h : List Ω) {M : Θ → ℝ} (hM : ∀ θ, 0 ≤ M θ) :
    ∑ ω, μ h ω * mixStat pr (updEnv q ν A h M ω) ≤ mixStat pr M + wt A h.length := by
  have hle_q : ∑ ω, μ h ω * mixStat pr (updEnv q ν A h M ω) ≤
      ∑ ω, q h ω * mixStat pr (updEnv q ν A h M ω) := by
    refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_right (hdom h ω) ?_
    exact sum_nonneg fun θ _ => mul_nonneg (hpr0 θ) (updEnv_nonneg hq hν hA hM ω θ)
  have hswap : ∑ ω, q h ω * mixStat pr (updEnv q ν A h M ω) =
      ∑ θ, pr θ * (M θ + wt A h.length) * ∑ ω, ν θ h ω := by
    simp only [mixStat, updEnv, mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun θ _ => sum_congr rfl fun ω _ => ?_
    have hne := (hq h ω).ne'
    field_simp
  have hsim : ∑ θ, pr θ * (M θ + wt A h.length) * ∑ ω, ν θ h ω =
      mixStat pr M + (∑ θ, pr θ) * wt A h.length := by
    simp only [hsν, mul_one, mul_add, sum_add_distrib, ← sum_mul, mixStat]
  have hw := (wt_pos hA h.length).le
  have htop : ∑ ω, q h ω * mixStat pr (updEnv q ν A h M ω) ≤ mixStat pr M + wt A h.length := by
    rw [hswap, hsim]; nlinarith
  exact hle_q.trans htop

/-- **Anytime false-alarm bound for ANY unknown pre-change law `μ ≤ q`:**
for every `n`, `envFaP μ q ν pr A n [] 0 ≤ 1 / A`. -/
theorem env_fa_anytime {μ q : List Ω → Ω → ℝ} {ν : Θ → List Ω → Ω → ℝ} {pr : Θ → ℝ} {A : ℝ}
    (hA : 0 < A) (hμ0 : ∀ h ω, 0 ≤ μ h ω) (hsμ : ∀ h, ∑ ω, μ h ω = 1)
    (hq : ∀ h ω, 0 < q h ω) (hdom : ∀ h ω, μ h ω ≤ q h ω)
    (hν : ∀ θ h ω, 0 ≤ ν θ h ω) (hsν : ∀ θ h, ∑ ω, ν θ h ω = 1)
    (hpr0 : ∀ θ, 0 ≤ pr θ) (hpr1 : ∑ θ, pr θ ≤ 1) (n : ℕ) :
    envFaP μ q ν pr A n [] (fun _ => 0) ≤ 1 / A := by
  have hgen : ∀ (k : ℕ) (h : List Ω) (M : Θ → ℝ), (∀ θ, 0 ≤ M θ) →
      envFaP μ q ν pr A k h M ≤ mixStat pr M + tail A h.length := by
    intro k
    induction k with
    | zero =>
      intro h M hM
      have hm0 : 0 ≤ mixStat pr M := sum_nonneg fun θ _ => mul_nonneg (hpr0 θ) (hM θ)
      have ht := tail_nonneg hA h.length
      simp only [envFaP]; split_ifs <;> linarith
    | succ k ih =>
      intro h M hM
      have ht := tail_nonneg hA h.length
      simp only [envFaP]
      split_ifs with h1
      · linarith
      · calc ∑ ω, μ h ω * envFaP μ q ν pr A k (ω :: h) (updEnv q ν A h M ω)
            ≤ ∑ ω, μ h ω * (mixStat pr (updEnv q ν A h M ω) + tail A (ω :: h).length) :=
              sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
                (ih _ _ (updEnv_nonneg hq hν hA hM ω)) (hμ0 h ω)
          _ = (∑ ω, μ h ω * mixStat pr (updEnv q ν A h M ω)) + tail A (h.length + 1) := by
              simp only [mul_add, sum_add_distrib, List.length_cons, ← sum_mul, hsμ, one_mul]
          _ ≤ (mixStat pr M + wt A h.length) + tail A (h.length + 1) :=
              add_le_add (envStat_step hA hq hdom hν hsν hpr0 hpr1 h hM) le_rfl
          _ = mixStat pr M + tail A h.length := by rw [wt_eq hA]; ring
  have := hgen n [] (fun _ => 0) (fun _ => le_rfl)
  simpa [mixStat, tail] using this

/-- **Chernoff-exponent miss bound for the envelope mixture detector (`s ∈ (0, 1)`):**
from `M θ₀ > 0`, `envMissP ≤ β^n / (pr θ₀ · M θ₀)^s`. -/
theorem env_miss_le {q : List Ω → Ω → ℝ} {ν : Θ → List Ω → Ω → ℝ} {pr : Θ → ℝ} {A β s : ℝ}
    {θ₀ : Θ} (hA : 0 < A) (hq : ∀ h ω, 0 < q h ω) (hν : ∀ θ h ω, 0 < ν θ h ω)
    (hpr0 : ∀ θ, 0 ≤ pr θ) (hprθ : 0 < pr θ₀) (hs0 : 0 < s) (hβ0 : 0 ≤ β)
    (hβ : ∀ h, ∑ ω, (q h ω) ^ s * (ν θ₀ h ω) ^ (1 - s) ≤ β) (n : ℕ) :
    ∀ (h : List Ω) (M : Θ → ℝ), (∀ θ, 0 ≤ M θ) → 0 < M θ₀ →
      envMissP q ν pr A θ₀ n h M ≤ β ^ n / (pr θ₀ * M θ₀) ^ s := by
  induction n with
  | zero =>
    intro h M hM hM0
    simp only [envMissP, pow_zero]
    split_ifs with h1
    · exact div_nonneg zero_le_one (rpow_pos_of_pos (mul_pos hprθ hM0) s).le
    · have hle : pr θ₀ * M θ₀ ≤ mixStat pr M :=
        Finset.single_le_sum (fun θ _ => mul_nonneg (hpr0 θ) (hM θ)) (Finset.mem_univ θ₀)
      have hlt : pr θ₀ * M θ₀ ≤ 1 := by linarith
      have hrp : (pr θ₀ * M θ₀) ^ s ≤ 1 := rpow_le_one (mul_pos hprθ hM0).le hlt hs0.le
      rw [le_div_iff₀ (rpow_pos_of_pos (mul_pos hprθ hM0) s)]; linarith
  | succ n ih =>
    intro h M hM hM0
    simp only [envMissP]
    split_ifs with h1
    · exact div_nonneg (pow_nonneg hβ0 _) (rpow_pos_of_pos (mul_pos hprθ hM0) s).le
    · have hx : ∀ ω, (pr θ₀ * M θ₀) * (ν θ₀ h ω / q h ω) ≤ pr θ₀ * updEnv q ν A h M ω θ₀ := by
        intro ω; simp only [updEnv]
        have hstep : M θ₀ * (ν θ₀ h ω / q h ω) ≤ (M θ₀ + wt A h.length) * (ν θ₀ h ω / q h ω) :=
          mul_le_mul_of_nonneg_right (by linarith [wt_pos hA h.length])
            (div_nonneg (hν θ₀ h ω).le (hq h ω).le)
        nlinarith
      have hM0' : ∀ ω, 0 < updEnv q ν A h M ω θ₀ := fun ω =>
        mul_pos (by linarith [wt_pos hA h.length]) (div_pos (hν θ₀ h ω) (hq h ω))
      calc ∑ ω, ν θ₀ h ω * envMissP q ν pr A θ₀ n (ω :: h) (updEnv q ν A h M ω)
          ≤ ∑ ω, ν θ₀ h ω * (β ^ n / (pr θ₀ * updEnv q ν A h M ω θ₀) ^ s) :=
            sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
              (ih _ _ (updEnv_nonneg hq (fun θ h ω => (hν θ h ω).le) hA hM ω) (hM0' ω))
              (hν θ₀ h ω).le
        _ ≤ ∑ ω, β ^ n / (pr θ₀ * M θ₀) ^ s * ((q h ω) ^ s * (ν θ₀ h ω) ^ (1 - s)) :=
            sum_le_sum fun ω _ => chernoff_step (hq h ω) (hν θ₀ h ω) (mul_pos hprθ hM0) hs0
              (hx ω) (pow_nonneg hβ0 n)
        _ = β ^ n / (pr θ₀ * M θ₀) ^ s * ∑ ω, (q h ω) ^ s * (ν θ₀ h ω) ^ (1 - s) := by
            rw [mul_sum]
        _ ≤ β ^ n / (pr θ₀ * M θ₀) ^ s * β :=
            mul_le_mul_of_nonneg_left (hβ h)
              (div_nonneg (pow_nonneg hβ0 n) (rpow_pos_of_pos (mul_pos hprθ hM0) s).le)
        _ = β ^ (n + 1) / (pr θ₀ * M θ₀) ^ s := by ring

theorem env_miss_first {q : List Ω → Ω → ℝ} {ν : Θ → List Ω → Ω → ℝ} {pr : Θ → ℝ} {A β s : ℝ}
    {θ₀ : Θ} (hA : 0 < A) (hq : ∀ h ω, 0 < q h ω) (hν : ∀ θ h ω, 0 < ν θ h ω)
    (hpr0 : ∀ θ, 0 ≤ pr θ) (hprθ : 0 < pr θ₀) (hs0 : 0 < s) (hβ0 : 0 ≤ β)
    (hβ : ∀ h, ∑ ω, (q h ω) ^ s * (ν θ₀ h ω) ^ (1 - s) ≤ β) (n : ℕ) (h : List Ω)
    {M : Θ → ℝ} (hM : ∀ θ, 0 ≤ M θ) :
    envMissP q ν pr A θ₀ (n + 1) h M ≤ β ^ (n + 1) / (pr θ₀ * wt A h.length) ^ s := by
  have hw := wt_pos hA h.length
  simp only [envMissP]
  split_ifs with h1
  · exact div_nonneg (pow_nonneg hβ0 _) (rpow_pos_of_pos (mul_pos hprθ hw) s).le
  · have hx : ∀ ω, (pr θ₀ * wt A h.length) * (ν θ₀ h ω / q h ω) ≤
        pr θ₀ * updEnv q ν A h M ω θ₀ := by
      intro ω; simp only [updEnv]
      have hstep : wt A h.length * (ν θ₀ h ω / q h ω) ≤
          (M θ₀ + wt A h.length) * (ν θ₀ h ω / q h ω) :=
        mul_le_mul_of_nonneg_right (by linarith [hM θ₀]) (div_nonneg (hν θ₀ h ω).le (hq h ω).le)
      nlinarith
    have hM0' : ∀ ω, 0 < updEnv q ν A h M ω θ₀ := fun ω =>
      mul_pos (by linarith [hM θ₀]) (div_pos (hν θ₀ h ω) (hq h ω))
    calc ∑ ω, ν θ₀ h ω * envMissP q ν pr A θ₀ n (ω :: h) (updEnv q ν A h M ω)
        ≤ ∑ ω, ν θ₀ h ω * (β ^ n / (pr θ₀ * updEnv q ν A h M ω θ₀) ^ s) :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
            (env_miss_le hA hq hν hpr0 hprθ hs0 hβ0 hβ n _ _
              (updEnv_nonneg hq (fun θ h ω => (hν θ h ω).le) hA hM ω) (hM0' ω))
            (hν θ₀ h ω).le
      _ ≤ ∑ ω, β ^ n / (pr θ₀ * wt A h.length) ^ s * ((q h ω) ^ s * (ν θ₀ h ω) ^ (1 - s)) :=
          sum_le_sum fun ω _ => chernoff_step (hq h ω) (hν θ₀ h ω) (mul_pos hprθ hw) hs0
            (hx ω) (pow_nonneg hβ0 n)
      _ = β ^ n / (pr θ₀ * wt A h.length) ^ s * ∑ ω, (q h ω) ^ s * (ν θ₀ h ω) ^ (1 - s) := by
          rw [mul_sum]
      _ ≤ β ^ n / (pr θ₀ * wt A h.length) ^ s * β :=
          mul_le_mul_of_nonneg_left (hβ h)
            (div_nonneg (pow_nonneg hβ0 n) (rpow_pos_of_pos (mul_pos hprθ hw) s).le)
      _ = β ^ (n + 1) / (pr θ₀ * wt A h.length) ^ s := by ring

/-- **Joint anytime bound with unknown pre-change law `μ ≤ q`, unknown post-change law `ν θ₀`,
and arbitrary Chernoff exponent `s ∈ (0, 1)`:**
`envBadP ≤ 1/A + β^(W+1) · ((A / pr θ₀)(T+1)(T+2))^s`. -/
theorem env_bad_anytime {μ q : List Ω → Ω → ℝ} {ν : Θ → List Ω → Ω → ℝ} {pr : Θ → ℝ}
    {A β s : ℝ} {θ₀ : Θ} (hA : 0 < A) (hμ0 : ∀ h ω, 0 ≤ μ h ω) (hsμ : ∀ h, ∑ ω, μ h ω = 1)
    (hq : ∀ h ω, 0 < q h ω) (hdom : ∀ h ω, μ h ω ≤ q h ω)
    (hν : ∀ θ h ω, 0 < ν θ h ω) (hsν : ∀ θ h, ∑ ω, ν θ h ω = 1)
    (hpr0 : ∀ θ, 0 ≤ pr θ) (hpr1 : ∑ θ, pr θ ≤ 1) (hprθ : 0 < pr θ₀)
    (hs0 : 0 < s) (hβ0 : 0 ≤ β)
    (hβ : ∀ h, ∑ ω, (q h ω) ^ s * (ν θ₀ h ω) ^ (1 - s) ≤ β) (W T : ℕ) :
    envBadP μ q ν pr A θ₀ W T [] (fun _ => 0) ≤
      1 / A + β ^ (W + 1) * ((A / pr θ₀) * ((T : ℝ) + 1) * ((T : ℝ) + 2)) ^ s := by
  have hgen : ∀ (T' : ℕ) (h : List Ω) (M : Θ → ℝ), (∀ θ, 0 ≤ M θ) →
      envBadP μ q ν pr A θ₀ W T' h M ≤
        mixStat pr M + tail A h.length + β ^ (W + 1) / (pr θ₀ * wt A (h.length + T')) ^ s := by
    intro T'
    induction T' with
    | zero =>
      intro h M hM
      have hm0 : 0 ≤ mixStat pr M := sum_nonneg fun θ _ => mul_nonneg (hpr0 θ) (hM θ)
      have ht := tail_nonneg hA h.length
      have hS : 0 ≤ β ^ (W + 1) / (pr θ₀ * wt A h.length) ^ s :=
        div_nonneg (pow_nonneg hβ0 _) (rpow_pos_of_pos (mul_pos hprθ (wt_pos hA h.length)) s).le
      simp only [envBadP, add_zero]
      split_ifs with h1
      · linarith
      · linarith [env_miss_first hA hq hν hpr0 hprθ hs0 hβ0 hβ W h hM]
    | succ T' ih =>
      intro h M hM
      have ht := tail_nonneg hA h.length
      have hS : 0 ≤ β ^ (W + 1) / (pr θ₀ * wt A (h.length + (T' + 1))) ^ s :=
        div_nonneg (pow_nonneg hβ0 _)
          (rpow_pos_of_pos (mul_pos hprθ (wt_pos hA (h.length + (T' + 1)))) s).le
      simp only [envBadP]
      split_ifs with h1
      · linarith
      · set S := β ^ (W + 1) / (pr θ₀ * wt A (h.length + (T' + 1))) ^ s
        have hlen : ∀ ω : Ω, (ω :: h).length + T' = h.length + (T' + 1) := by
          intro ω; simp only [List.length_cons]; omega
        calc ∑ ω, μ h ω * envBadP μ q ν pr A θ₀ W T' (ω :: h) (updEnv q ν A h M ω)
            ≤ ∑ ω, μ h ω * (mixStat pr (updEnv q ν A h M ω) + tail A (ω :: h).length + S) := by
              refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hμ0 h ω)
              exact (ih (ω :: h) _
                (updEnv_nonneg hq (fun θ h ω => (hν θ h ω).le) hA hM ω)).trans
                (le_of_eq (by rw [hlen ω]))
          _ = (∑ ω, μ h ω * mixStat pr (updEnv q ν A h M ω)) + (tail A (h.length + 1) + S) := by
              have hre : ∀ ω, μ h ω * (mixStat pr (updEnv q ν A h M ω) + tail A (ω :: h).length + S) =
                  μ h ω * mixStat pr (updEnv q ν A h M ω) +
                    μ h ω * (tail A (h.length + 1) + S) := by
                intro ω; simp only [List.length_cons]; ring
              simp only [hre, sum_add_distrib, ← sum_mul, hsμ, one_mul]
          _ ≤ (mixStat pr M + wt A h.length) + (tail A (h.length + 1) + S) :=
              add_le_add (envStat_step hA hq hdom (fun θ h ω => (hν θ h ω).le) hsν hpr0 hpr1 h hM)
                le_rfl
          _ = mixStat pr M + tail A h.length + S := by rw [wt_eq hA]; ring
  have h := hgen T [] (fun _ => 0) (fun _ => le_rfl)
  have hwt : 1 / (pr θ₀ * wt A T) ^ s = ((A / pr θ₀) * ((T : ℝ) + 1) * ((T : ℝ) + 2)) ^ s := by
    have hpos : 0 < (A / pr θ₀) * ((T : ℝ) + 1) * ((T : ℝ) + 2) := by positivity
    have hinv : pr θ₀ * wt A T = ((A / pr θ₀) * ((T : ℝ) + 1) * ((T : ℝ) + 2))⁻¹ := by
      unfold wt; field_simp
    rw [hinv, inv_rpow hpos.le, one_div, inv_inv]
  have hdiv : β ^ (W + 1) / (pr θ₀ * wt A T) ^ s =
      β ^ (W + 1) * ((A / pr θ₀) * ((T : ℝ) + 1) * ((T : ℝ) + 2)) ^ s := by
    rw [div_eq_mul_one_div, hwt]
  have h0 : mixStat pr (fun _ => (0 : ℝ)) = 0 := by simp [mixStat]
  have ht0 : tail A 0 = 1 / A := by simp [tail]
  simp only [List.length_nil, zero_add] at h
  rw [h0, ht0, zero_add, hdiv] at h
  exact h

omit [Fintype Ω] [Fintype Θ] in
/-- **Chernoff `s ∈ (0, 1)` strictly beats Bhattacharyya (`s = 1/2`):**
for `μ = (1/2, 1/2)` and `ν = (1/65536, 65535/65536)` on `Bool`, the Chernoff factor at `s = 3/4`
is strictly less than `7/10`, while the Bhattacharyya coefficient (`s = 1/2`) is strictly greater
than `7/10`. -/
theorem chernoff_strictly_better_than_bc :
    let μ : Bool → ℝ := fun _ => 1 / 2
    let ν : Bool → ℝ := fun b => if b then 65535 / 65536 else 1 / 65536
    (∑ b : Bool, (μ b) ^ (3 / 4 : ℝ) * (ν b) ^ (1 - (3 / 4 : ℝ))) < 7 / 10 ∧
      (7 / 10 : ℝ) < ∑ b : Bool, sqrt (μ b * ν b) := by
  intro μ ν
  constructor
  · simp only [Fintype.sum_bool, μ, ν, ↓reduceIte, Bool.false_eq_true]
    have h14 : (1 : ℝ) - 3 / 4 = 1 / 4 := by norm_num
    rw [h14]
    have hle1 : (65535 / 65536 : ℝ) ^ (1 / 4 : ℝ) ≤ 1 :=
      rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have h16 : (1 / 65536 : ℝ) ^ (1 / 4 : ℝ) = 1 / 16 := by
      have hpow : (1 / 65536 : ℝ) = ((1 / 16 : ℝ) ^ (4 : ℕ)) := by norm_num
      rw [hpow, ← rpow_natCast, ← rpow_mul (by norm_num)]
      norm_num
    have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (3 / 4 : ℝ) := rpow_pos_of_pos (by norm_num) _
    have hsum_le : (1 / 2 : ℝ) ^ (3 / 4 : ℝ) * (65535 / 65536 : ℝ) ^ (1 / 4 : ℝ) +
        (1 / 2 : ℝ) ^ (3 / 4 : ℝ) * (1 / 65536 : ℝ) ^ (1 / 4 : ℝ) ≤
        (17 / 16 : ℝ) * (1 / 2 : ℝ) ^ (3 / 4 : ℝ) := by
      rw [h16]; nlinarith
    have hpow4 : ((17 / 16 : ℝ) * (1 / 2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) < (7 / 10 : ℝ) ^ (4 : ℕ) := by
      rw [mul_pow, ← rpow_natCast ((1 / 2 : ℝ) ^ (3 / 4 : ℝ)) 4, ← rpow_mul (by norm_num)]
      have h3 : (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ) := by norm_num
      rw [h3, rpow_natCast]
      norm_num
    have hlt : (17 / 16 : ℝ) * (1 / 2 : ℝ) ^ (3 / 4 : ℝ) < 7 / 10 := by
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 10) hge 4
      linarith
    linarith
  · simp only [Fintype.sum_bool, μ, ν, ↓reduceIte, Bool.false_eq_true]
    have h1 : (7 / 10 : ℝ) < sqrt (1 / 2 * (65535 / 65536)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : 0 ≤ sqrt (1 / 2 * (1 / 65536)) := Real.sqrt_nonneg _
    linarith

omit [Fintype Ω] [Fintype Θ] in
/-- **Uncountable pre-change family example:** for the envelope `q true = 1/5, q false = 1` on
`Bool` and post-change law `ν true = 9/10, ν false = 1/10`, EVERY history-dependent pre-change law
`μ` in the uncountable family `{μ | ∀ h, μ h true ≤ 1/5}` is dominated by `q`, and
`∑_b q(b)^(1/2) ν(b)^(1/2) < 4/5 < 1`, so `env_bad_anytime` applies uniformly to the entire
uncountable family. -/
theorem env_uncountable_family :
    let q : List Bool → Bool → ℝ := fun _ b => if b then 1 / 5 else 1
    let ν : List Bool → Bool → ℝ := fun _ b => if b then 9 / 10 else 1 / 10
    (∀ (μ : List Bool → Bool → ℝ), (∀ h b, 0 ≤ μ h b) → (∀ h, ∑ b, μ h b = 1) →
      (∀ h, μ h true ≤ 1 / 5) → ∀ h b, μ h b ≤ q h b) ∧
    (∀ h, ∑ b : Bool, (q h b) ^ (1 / 2 : ℝ) * (ν h b) ^ (1 - (1 / 2 : ℝ)) ≤ 4 / 5) := by
  intro q ν
  refine ⟨fun μ hμ0 hsμ hle h b => ?_, fun h => ?_⟩
  · cases b
    · simp only [q, Bool.false_eq_true, ↓reduceIte]
      have hsum := hsμ h
      simp only [Fintype.sum_bool] at hsum
      linarith [hμ0 h true]
    · simp only [q, ↓reduceIte]; exact hle h
  · simp only [Fintype.sum_bool, q, ν, ↓reduceIte, Bool.false_eq_true]
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf]
    have h1 : (1 / 5 : ℝ) ^ (1 / 2 : ℝ) * (9 / 10 : ℝ) ^ (1 / 2 : ℝ) ≤ 43 / 100 := by
      rw [← mul_rpow (by norm_num) (by norm_num), ← Real.sqrt_eq_rpow]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 43 / 100)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h2 : (1 : ℝ) ^ (1 / 2 : ℝ) * (1 / 10 : ℝ) ^ (1 / 2 : ℝ) ≤ 32 / 100 := by
      rw [one_rpow, one_mul, ← Real.sqrt_eq_rpow]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32 / 100)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith

/-! #### Infinite-change chain with unknown pre-change envelopes & optimal Chernoff exponents -/

/-- One epoch with unknown pre-change law `μ ≤ q`, unknown post-change law `ν θ₀`, and Chernoff
exponent `s ∈ (0, 1)`. -/
structure EnvEpoch (Ω Θ : Type*) where
  μ : List Ω → Ω → ℝ
  q : List Ω → Ω → ℝ
  ν : Θ → List Ω → Ω → ℝ
  pr : Θ → ℝ
  θ₀ : Θ
  A : ℝ
  β : ℝ
  s : ℝ
  W : ℕ
  T : ℕ

def EnvGood (e : EnvEpoch Ω Θ) : Prop :=
  0 < e.A ∧ (∀ h ω, 0 ≤ e.μ h ω) ∧ (∀ h, ∑ ω, e.μ h ω = 1) ∧
  (∀ h ω, 0 < e.q h ω) ∧ (∀ h ω, e.μ h ω ≤ e.q h ω) ∧
  (∀ θ h ω, 0 < e.ν θ h ω) ∧ (∀ θ h, ∑ ω, e.ν θ h ω = 1) ∧
  (∀ θ, 0 ≤ e.pr θ) ∧ (∑ θ, e.pr θ ≤ 1) ∧ 0 < e.pr e.θ₀ ∧
  0 < e.s ∧ 0 ≤ e.β ∧ ∀ h, ∑ ω, (e.q h ω) ^ e.s * (e.ν e.θ₀ h ω) ^ (1 - e.s) ≤ e.β

noncomputable def envBound (e : EnvEpoch Ω Θ) : ℝ :=
  1 / e.A + e.β ^ (e.W + 1) * ((e.A / e.pr e.θ₀) * ((e.T : ℝ) + 1) * ((e.T : ℝ) + 2)) ^ e.s

theorem envBound_nonneg {e : EnvEpoch Ω Θ} (he : EnvGood e) : 0 ≤ envBound e := by
  obtain ⟨hA, -, -, -, -, -, -, -, -, hprθ, -, hβ, -⟩ := he
  have h1 : 0 ≤ 1 / e.A := by positivity
  have h2 : 0 ≤ ((e.A / e.pr e.θ₀) * ((e.T : ℝ) + 1) * ((e.T : ℝ) + 2)) ^ e.s :=
    (rpow_pos_of_pos (by positivity) e.s).le
  unfold envBound
  exact add_nonneg h1 (mul_nonneg (pow_nonneg hβ _) h2)

noncomputable def envPostC (q : List Ω → Ω → ℝ) (ν : Θ → List Ω → Ω → ℝ) (pr : Θ → ℝ) (A : ℝ)
    (θ₀ : Θ) (cont : ℕ → List Ω → ℝ) : ℕ → ℕ → List Ω → (Θ → ℝ) → ℝ
  | 0, d, h, M => if 1 ≤ mixStat pr M then cont d h else 1
  | n + 1, d, h, M =>
    if 1 ≤ mixStat pr M then cont d h
    else ∑ ω, ν θ₀ h ω * envPostC q ν pr A θ₀ cont n (d + 1) (ω :: h) (updEnv q ν A h M ω)

noncomputable def envPreC (μ q : List Ω → Ω → ℝ) (ν : Θ → List Ω → Ω → ℝ) (pr : Θ → ℝ) (A : ℝ)
    (θ₀ : Θ) (W : ℕ) (cont : ℕ → List Ω → ℝ) : ℕ → List Ω → (Θ → ℝ) → ℝ
  | 0, h, M => if 1 ≤ mixStat pr M then 1 else envPostC q ν pr A θ₀ cont (W + 1) 0 h M
  | T + 1, h, M =>
    if 1 ≤ mixStat pr M then 1
    else ∑ ω, μ h ω * envPreC μ q ν pr A θ₀ W cont T (ω :: h) (updEnv q ν A h M ω)

noncomputable def envChainL (loss : List ℕ → ℝ) : List (EnvEpoch Ω Θ) → List Ω → List ℕ → ℝ
  | [], _, ds => loss ds
  | e :: es, g, ds =>
    envPreC (fun h => e.μ (h ++ g)) (fun h => e.q (h ++ g)) (fun θ h => e.ν θ (h ++ g))
      e.pr e.A e.θ₀ e.W
      (fun d h => idleC (fun h' => e.ν e.θ₀ (h' ++ g))
        (fun h' => envChainL loss es (h' ++ g) (ds ++ [d])) (e.W + 1 - d) h)
      e.T [] (fun _ => 0)

theorem env_post_le {q : List Ω → Ω → ℝ} {ν : Θ → List Ω → Ω → ℝ} {pr : Θ → ℝ} {A : ℝ} {θ₀ : Θ}
    (hν : ∀ h ω, 0 ≤ ν θ₀ h ω) (hs : ∀ h, ∑ ω, ν θ₀ h ω = 1)
    {cont : ℕ → List Ω → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (n : ℕ) :
    ∀ (d : ℕ) (h : List Ω) (M : Θ → ℝ), (∀ j ≤ d + n, ∀ h, cont j h ≤ c) →
      envPostC q ν pr A θ₀ cont n d h M ≤ envMissP q ν pr A θ₀ n h M + c := by
  induction n with
  | zero =>
    intro d h M hc; simp only [envPostC, envMissP]; split_ifs
    · linarith [hc d (by omega) h]
    · linarith
  | succ n ih =>
    intro d h M hc; simp only [envPostC, envMissP]; split_ifs
    · linarith [hc d (by omega) h]
    · calc ∑ ω, ν θ₀ h ω * envPostC q ν pr A θ₀ cont n (d + 1) (ω :: h) (updEnv q ν A h M ω)
          ≤ ∑ ω, ν θ₀ h ω * (envMissP q ν pr A θ₀ n (ω :: h) (updEnv q ν A h M ω) + c) :=
            sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
              (ih (d + 1) _ _ fun j hj => hc j (by omega)) (hν h ω)
        _ = ∑ ω, ν θ₀ h ω * envMissP q ν pr A θ₀ n (ω :: h) (updEnv q ν A h M ω) + c := by
            simp only [mul_add, sum_add_distrib, ← sum_mul, hs, one_mul]

theorem env_pre_le {μ q : List Ω → Ω → ℝ} {ν : Θ → List Ω → Ω → ℝ} {pr : Θ → ℝ} {A : ℝ} {θ₀ : Θ}
    (hμ : ∀ h ω, 0 ≤ μ h ω) (hsμ : ∀ h, ∑ ω, μ h ω = 1)
    (hν : ∀ h ω, 0 ≤ ν θ₀ h ω) (hsν : ∀ h, ∑ ω, ν θ₀ h ω = 1)
    {W : ℕ} {cont : ℕ → List Ω → ℝ} {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ j ≤ W + 1, ∀ h, cont j h ≤ c) (T : ℕ) :
    ∀ (h : List Ω) (M : Θ → ℝ),
      envPreC μ q ν pr A θ₀ W cont T h M ≤ envBadP μ q ν pr A θ₀ W T h M + c := by
  induction T with
  | zero =>
    intro h M; simp only [envPreC, envBadP]; split_ifs
    · linarith
    · exact env_post_le hν hsν hc0 (W + 1) 0 h M fun j hj => hc j (by omega)
  | succ T ih =>
    intro h M; simp only [envPreC, envBadP]; split_ifs
    · linarith
    · calc ∑ ω, μ h ω * envPreC μ q ν pr A θ₀ W cont T (ω :: h) (updEnv q ν A h M ω)
          ≤ ∑ ω, μ h ω * (envBadP μ q ν pr A θ₀ W T (ω :: h) (updEnv q ν A h M ω) + c) :=
            sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ih _ _) (hμ h ω)
        _ = ∑ ω, μ h ω * envBadP μ q ν pr A θ₀ W T (ω :: h) (updEnv q ν A h M ω) + c := by
            simp only [mul_add, sum_add_distrib, ← sum_mul, hsμ, one_mul]

theorem env_good_shift {e : EnvEpoch Ω Θ} (he : EnvGood e) (g : List Ω) :
    EnvGood ⟨fun h => e.μ (h ++ g), fun h => e.q (h ++ g), fun θ h => e.ν θ (h ++ g),
      e.pr, e.θ₀, e.A, e.β, e.s, e.W, e.T⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := he
  exact ⟨h1, fun h => h2 _, fun h => h3 _, fun h => h4 _, fun h => h5 _, fun θ h => h6 θ _,
    fun θ h => h7 θ _, h8, h9, h10, h11, h12, fun h => h13 _⟩

theorem env_chain_var {loss : List ℕ → ℝ} (Wf : ℕ → ℕ)
    (hloss : ∀ ds : List ℕ, (∀ i (h : i < ds.length), ds[i] ≤ Wf i + 1) → loss ds ≤ 0) :
    ∀ (es : List (EnvEpoch Ω Θ)) (g : List Ω) (ds : List ℕ), (∀ e ∈ es, EnvGood e) →
      (∀ i (h : i < es.length), es[i].W = Wf (ds.length + i)) →
      (∀ i (h : i < ds.length), ds[i] ≤ Wf i + 1) →
      envChainL loss es g ds ≤ (es.map envBound).sum := by
  intro es
  induction es with
  | nil => intro g ds _ _ hds; simpa [envChainL] using hloss ds hds
  | cons e es ih =>
    intro g ds hgood hW hds
    have hW0 : e.W = Wf ds.length := hW 0 (by simp)
    have hrest : ∀ e' ∈ es, EnvGood e' := fun e' h' => hgood e' (by simp [h'])
    have hc0 : 0 ≤ (es.map envBound).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
        exact envBound_nonneg (hrest e' he')
    obtain ⟨hA, hμ0, hsμ, hq, hdom, hν, hsν, hpr0, hpr1, hprθ, hs0, hβ0, hβ⟩ :=
      env_good_shift (hgood e (by simp)) g
    simp only [envChainL, List.map_cons, List.sum_cons]
    refine (env_pre_le hμ0 hsμ (fun h ω => (hν e.θ₀ h ω).le) (hsν e.θ₀) hc0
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
    · have := env_bad_anytime hA hμ0 hsμ hq hdom hν hsν hpr0 hpr1 hprθ hs0 hβ0 hβ e.W e.T
      unfold envBound; linarith

/-- **Indefinitely many changes with unknown pre-change envelopes, unknown post-change mixtures,
and per-epoch Chernoff exponents `s_i ∈ (0, 1)`.** -/
theorem env_agent_forever {S : Type*} {Ag : Agent S} {Tf Wf : ℕ → ℕ} {Y : ℕ → Set S}
    (hC : CertV Ag Tf (fun i => Wf i + 1) Y) {s₀ : S} (h0 : s₀ ∈ Y 0)
    (es : ℕ → EnvEpoch Ω Θ) (hes : ∀ i, EnvGood (es i) ∧ (es i).W = Wf i ∧ (es i).T = Tf i)
    {ε : ℝ} (hε : ∀ N, ∑ i ∈ range N, envBound (es i) ≤ ε) (N : ℕ) :
    envChainL (agentLossV Ag Tf Wf s₀) ((List.range N).map es) [] [] ≤ ε := by
  have hvar : envChainL (agentLossV Ag Tf Wf s₀) ((List.range N).map es) [] [] ≤
      (((List.range N).map es).map envBound).sum := by
    refine env_chain_var Wf ?_ ((List.range N).map es) [] [] ?_ ?_ (by simp)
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
  exact hvar.trans ((sum_range_list (envBound ∘ es) N).le.trans (hε N))

end EnvelopeChernoff

/-! ### 2. Noisy / stochastic hidden newcomer type inference -/

section NoisyTypes

variable {Ωc Θc : Type*} [Fintype Ωc] [Fintype Θc] [DecidableEq Θc]

/-- Pairwise likelihood-ratio error probability: under true hidden type `θ₀`, probability that
after `τ` noisy observations rival type `θ'` ties or beats `θ₀` (`1 ≤ R · ∏ P θ' / P θ₀`). -/
noncomputable def pairErrP (P : Θc → List Ωc → Ωc → ℝ) (θ₀ θ' : Θc) :
    ℕ → List Ωc → ℝ → ℝ
  | 0, _, R => if 1 ≤ R then 1 else 0
  | τ + 1, h, R =>
    ∑ y, P θ₀ h y * pairErrP P θ₀ θ' τ (y :: h) (R * (P θ' h y / P θ₀ h y))

open Classical in
/-- Full maximum-likelihood misidentification probability: under true hidden type `θ₀`,
probability that after `τ` noisy observations SOME rival `θ' ≠ θ₀` ties or beats `θ₀`. -/
noncomputable def mlErrP (P : Θc → List Ωc → Ωc → ℝ) (θ₀ : Θc) :
    ℕ → List Ωc → (Θc → ℝ) → ℝ
  | 0, _, R => if ∃ θ' ∈ univ.erase θ₀, 1 ≤ R θ' then 1 else 0
  | τ + 1, h, R =>
    ∑ y, P θ₀ h y * mlErrP P θ₀ τ (y :: h) (fun θ' => R θ' * (P θ' h y / P θ₀ h y))

omit [Fintype Θc] [DecidableEq Θc] in
/-- **Pairwise Chernoff bound (`s ∈ (0, 1)`):** `pairErrP ≤ R^s · β^τ`. -/
theorem pair_miss_le {P : Θc → List Ωc → Ωc → ℝ} {θ₀ θ' : Θc} {β s : ℝ}
    (hP0 : ∀ h y, 0 < P θ₀ h y) (hP' : ∀ h y, 0 ≤ P θ' h y)
    (hs0 : 0 < s) (hβ0 : 0 ≤ β)
    (hβ : ∀ h, ∑ y, (P θ₀ h y) ^ (1 - s) * (P θ' h y) ^ s ≤ β) (τ : ℕ) :
    ∀ (h : List Ωc) (R : ℝ), 0 ≤ R → pairErrP P θ₀ θ' τ h R ≤ R ^ s * β ^ τ := by
  induction τ with
  | zero =>
    intro h R hR
    simp only [pairErrP, pow_zero, mul_one]
    split_ifs with h1
    · exact one_le_rpow h1 hs0.le
    · exact rpow_nonneg hR s
  | succ τ ih =>
    intro h R hR
    simp only [pairErrP]
    have hpt : ∀ y, P θ₀ h y * pairErrP P θ₀ θ' τ (y :: h) (R * (P θ' h y / P θ₀ h y)) ≤
        R ^ s * β ^ τ * ((P θ₀ h y) ^ (1 - s) * (P θ' h y) ^ s) := by
      intro y
      have hpos0 := hP0 h y
      have hnn' := hP' h y
      have hR' : 0 ≤ R * (P θ' h y / P θ₀ h y) := mul_nonneg hR (div_nonneg hnn' hpos0.le)
      have h1 := mul_le_mul_of_nonneg_left (ih (y :: h) _ hR') hpos0.le
      have hpow : (R * (P θ' h y / P θ₀ h y)) ^ s = R ^ s * (P θ' h y) ^ s / (P θ₀ h y) ^ s := by
        rw [mul_rpow hR (div_nonneg hnn' hpos0.le), div_rpow hnn' hpos0.le, mul_div_assoc]
      have hsub : P θ₀ h y / (P θ₀ h y) ^ s = (P θ₀ h y) ^ (1 - s) := by
        rw [rpow_sub hpos0, rpow_one]
      have heq : P θ₀ h y * ((R * (P θ' h y / P θ₀ h y)) ^ s * β ^ τ) =
          R ^ s * β ^ τ * ((P θ₀ h y) ^ (1 - s) * (P θ' h y) ^ s) := by
        rw [hpow, ← hsub]
        have hne : (P θ₀ h y) ^ s ≠ 0 := (rpow_pos_of_pos hpos0 s).ne'
        field_simp
      linarith
    calc ∑ y, P θ₀ h y * pairErrP P θ₀ θ' τ (y :: h) (R * (P θ' h y / P θ₀ h y))
        ≤ ∑ y, R ^ s * β ^ τ * ((P θ₀ h y) ^ (1 - s) * (P θ' h y) ^ s) :=
          sum_le_sum fun y _ => hpt y
      _ = R ^ s * β ^ τ * ∑ y, (P θ₀ h y) ^ (1 - s) * (P θ' h y) ^ s := by rw [mul_sum]
      _ ≤ R ^ s * β ^ τ * β :=
          mul_le_mul_of_nonneg_left (hβ h) (mul_nonneg (rpow_nonneg hR s) (pow_nonneg hβ0 τ))
      _ = R ^ s * β ^ (τ + 1) := by ring

/-- Exact union bound: ML misidentification probability is at most the sum of pairwise errors. -/
theorem ml_err_union {P : Θc → List Ωc → Ωc → ℝ} {θ₀ : Θc}
    (hP0 : ∀ h y, 0 ≤ P θ₀ h y) (τ : ℕ) :
    ∀ (h : List Ωc) (R : Θc → ℝ),
      mlErrP P θ₀ τ h R ≤ ∑ θ' ∈ univ.erase θ₀, pairErrP P θ₀ θ' τ h (R θ') := by
  induction τ with
  | zero =>
    intro h R
    simp only [mlErrP, pairErrP]
    split_ifs with hex
    · obtain ⟨θ', hmem, h1⟩ := hex
      have hterm : (1 : ℝ) ≤ if 1 ≤ R θ' then 1 else 0 := by simp [h1]
      exact hterm.trans (Finset.single_le_sum (f := fun x => if 1 ≤ R x then (1 : ℝ) else 0)
        (fun x _ => by split_ifs <;> norm_num) hmem)
    · exact sum_nonneg fun x _ => by split_ifs <;> norm_num
  | succ τ ih =>
    intro h R
    simp only [mlErrP, pairErrP]
    calc ∑ y, P θ₀ h y * mlErrP P θ₀ τ (y :: h) (fun θ' => R θ' * (P θ' h y / P θ₀ h y))
        ≤ ∑ y, P θ₀ h y * ∑ θ' ∈ univ.erase θ₀,
            pairErrP P θ₀ θ' τ (y :: h) (R θ' * (P θ' h y / P θ₀ h y)) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih _ _) (hP0 h y)
      _ = ∑ θ' ∈ univ.erase θ₀, ∑ y, P θ₀ h y *
            pairErrP P θ₀ θ' τ (y :: h) (R θ' * (P θ' h y / P θ₀ h y)) := by
          simp only [mul_sum]; rw [Finset.sum_comm]

/-- **Noisy hidden newcomer type identification bound:**
after `τ` noisy probes under true hidden type `θ₀`, maximum-likelihood identification misidentifies
`θ₀` with probability at most `(|Θc| - 1) · β^τ` for any Chernoff exponent `s ∈ (0, 1)`. -/
theorem noisy_ident_error {P : Θc → List Ωc → Ωc → ℝ} {θ₀ : Θc} {β s : ℝ}
    (hP0 : ∀ h y, 0 < P θ₀ h y) (hP' : ∀ θ' h y, 0 ≤ P θ' h y)
    (hs0 : 0 < s) (hβ0 : 0 ≤ β)
    (hβ : ∀ θ' ∈ univ.erase θ₀, ∀ h, ∑ y, (P θ₀ h y) ^ (1 - s) * (P θ' h y) ^ s ≤ β)
    (τ : ℕ) (h : List Ωc) :
    mlErrP P θ₀ τ h (fun _ => 1) ≤ ((Fintype.card Θc - 1 : ℕ) : ℝ) * β ^ τ := by
  have hunion := ml_err_union (fun h y => (hP0 h y).le) τ h (fun _ => 1)
  have hbound : ∑ θ' ∈ univ.erase θ₀, pairErrP P θ₀ θ' τ h 1 ≤
      ∑ _θ' ∈ univ.erase θ₀, β ^ τ := by
    refine sum_le_sum fun θ' hmem => ?_
    have hp := pair_miss_le hP0 (hP' θ') hs0 hβ0 (hβ θ' hmem) τ h 1 zero_le_one
    simpa [one_rpow] using hp
  have hcard : (univ.erase θ₀).card = Fintype.card Θc - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ θ₀), Finset.card_univ]
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hbound
  exact hunion.trans hbound

omit [DecidableEq Θc] in
/-- **Infinitely many noisy hidden-type newcomers:** given pairwise separation `β < 1` and any
`ε_learn > 0`, there exists a probe schedule `τ : ℕ → ℕ` (growing logarithmically in `k`) such that
total misidentification risk over the first `K` newcomers is at most `ε_learn` for every `K`. -/
theorem noisy_stream_exists {β ε_learn : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε : 0 < ε_learn) :
    ∃ τ : ℕ → ℕ, ∀ K : ℕ,
      ∑ k ∈ range K, ((Fintype.card Θc - 1 : ℕ) : ℝ) * β ^ (τ k) ≤ ε_learn := by
  have hex : ∀ k : ℕ, ∃ n : ℕ,
      ((Fintype.card Θc - 1 : ℕ) : ℝ) * β ^ n ≤ ε_learn * (1 / 2) ^ (k + 1) := by
    intro k
    by_cases hc : Fintype.card Θc - 1 = 0
    · refine ⟨0, ?_⟩; simp only [hc, Nat.cast_zero, zero_mul]; positivity
    · have hcpos : (0 : ℝ) < ((Fintype.card Θc - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hc
      rcases hβ0.lt_or_eq with hβ | hβ
      · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
          (show 0 < ε_learn * (1 / 2) ^ (k + 1) / ((Fintype.card Θc - 1 : ℕ) : ℝ) by positivity) hβ1
        refine ⟨n, ?_⟩
        have := (lt_div_iff₀ hcpos).mp hn
        linarith
      · refine ⟨1, ?_⟩; rw [← hβ]; simp; positivity
  choose τ hτ using hex
  refine ⟨τ, fun K => ?_⟩
  calc ∑ k ∈ range K, ((Fintype.card Θc - 1 : ℕ) : ℝ) * β ^ (τ k)
      ≤ ∑ k ∈ range K, ε_learn * (1 / 2) ^ (k + 1) := sum_le_sum fun k _ => hτ k
    _ = ε_learn / 2 * ∑ k ∈ range K, (1 / 2 : ℝ) ^ k := by
        rw [mul_sum]; refine sum_congr rfl fun k _ => ?_; rw [pow_succ]; ring
    _ ≤ ε_learn / 2 * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le K) (by positivity)
    _ = ε_learn := by ring

/-- **Joint open-world bound: unknown pre- and post-change environment laws + optimal Chernoff
exponent + noisy stochastic hidden newcomer type inference across infinitely many changes and
newcomers (`≤ ε` total risk for every `(N, K)`).** -/
theorem joint_env_and_noisy_types {Ω Θ_env S : Type*} [Fintype Ω] [Fintype Θ_env]
    {Ag : Agent S} {Tf Wf : ℕ → ℕ} {Y : ℕ → Set S}
    (hC : CertV Ag Tf (fun i => Wf i + 1) Y) {s₀ : S} (h0 : s₀ ∈ Y 0)
    (es : ℕ → EnvEpoch Ω Θ_env) (hes : ∀ i, EnvGood (es i) ∧ (es i).W = Wf i ∧ (es i).T = Tf i)
    {P : ℕ → Θc → List Ωc → Ωc → ℝ} {θc : ℕ → Θc} {τ : ℕ → ℕ} {βc sc : ℝ}
    (hP0 : ∀ k h y, 0 < P k (θc k) h y) (hP' : ∀ k θ' h y, 0 ≤ P k θ' h y)
    (hsc : 0 < sc) (hβc0 : 0 ≤ βc)
    (hβc : ∀ k, ∀ θ' ∈ univ.erase (θc k), ∀ h,
      ∑ y, (P k (θc k) h y) ^ (1 - sc) * (P k θ' h y) ^ sc ≤ βc)
    {ε : ℝ}
    (hε_env : ∀ N, ∑ i ∈ range N, envBound (es i) ≤ ε / 2)
    (hε_typ : ∀ K, ∑ k ∈ range K, ((Fintype.card Θc - 1 : ℕ) : ℝ) * βc ^ (τ k) ≤ ε / 2)
    (N K : ℕ) :
    envChainL (agentLossV Ag Tf Wf s₀) ((List.range N).map es) [] [] +
      ∑ k ∈ range K, mlErrP (P k) (θc k) (τ k) [] (fun _ => 1) ≤ ε := by
  have h1 := env_agent_forever hC h0 es hes hε_env N
  have h2 : ∑ k ∈ range K, mlErrP (P k) (θc k) (τ k) [] (fun _ => 1) ≤ ε / 2 :=
    (sum_le_sum fun k _ => noisy_ident_error (hP0 k) (hP' k) hsc hβc0 (hβc k) (τ k) []).trans
      (hε_typ K)
  linarith

end NoisyTypes

end OWRV.CompositeNoisy
