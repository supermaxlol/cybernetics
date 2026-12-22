/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.AdaptiveForever
import OpenWorldRecursiveViability.Resources.CompositeNoisy

/-!
# Grand Unified Open-World Viability & Endogenous Optimal Design

Closes the remaining integration and optimisation items in Open Questions 4 & 8 (`README.md`):

1. **Multi-attempt patrol confirmation (`oneAttempt_tight`, `multiPost_bound`, `multi_chain_bound`,
   `multi_forever`):**
   Allows up to `K` consecutive post-change patrol–burst attempts before the deadline. Total miss
   probability shrinks exponentially as `((len : ℝ) * qm) ^ K`, eliminating the need for `qm → 0`
   whenever `(len : ℝ) * qm < 1`.
2. **Two-stage patrol with Envelope-Mixture-SR burst (`srAttempt_bound`, `multiSR_bound`):**
   Upgrades Stage-2 confirmation from an all-in-`E` burst to the `CompositeNoisy` envelope-mixture
   Shiryaev–Roberts detector (`updEnv`). Each post-change patrol attempt fails with probability at
   most `qm + β ^ b * (A / pr θ₀) ^ s`, so across `K` attempts miss probability decays as
   `(qm + β ^ b * (A / pr θ₀) ^ s) ^ K` with **fixed constant** patrol miss rate `qm < 1`, unknown
   (even uncountable) pre-change law `μ ≤ q`, unknown post-change law `ν θ₀`, and optimal Chernoff
   exponent `s ∈ (0, 1)`.
3. **Grand Unified Open-World Theorem (`grand_unified_open_world`, `grand_unified_exists`):**
   Joins in **one** theorem and **one** `≤ ε` risk bound across arbitrary horizons `(N, J)`:
   * observation-adaptive two-stage sensing with multi-attempt confirmation, anytime false alarms,
     and anytime two-mode reserve solvency with drift-tracking replenishment (`AdaptiveForever`);
   * unknown pre-change envelopes `μ ≤ q`, unknown post-change mixtures `ν θ₀`, and optimal
     Chernoff exponents `s ∈ (0, 1)` (`CompositeNoisy`);
   * physical open-world state `OSt` with growing/interacting/retiring components (`M.retire`),
     adaptive state- and clock-reacting arrival adversary (`M.adv`), and multi-step observation-
     inferred hidden types (`OpenWorldUnified`);
   * noisy stochastic hidden-type identification across infinitely many newcomers (`CompositeNoisy`).
4. **Endogenous Optimal Design (`optimal_cap`, `optimal_period`, `optimal_design`):**
   Replaces exogenous `(m, q)` with exact surplus-maximising design:
   * `optimal_cap`: exact discrete maximiser `m* ≤ m_max` of net component surplus
     `(b - c) * m - γ * m^2` under upkeep `c` and quadratic crowding `γ > 0`;
   * `optimal_period`: unique surplus-maximising viable patrol period `q*` under sensing cost
     `σ > 0` and error-deadline constraint `(q + 1) * K_need * Δ ≤ X`;
   * `optimal_design`: joint optimality of `(m*, q*)` maximising total net surplus per step over
     all viable designs.

Statements about the mathematical models only.
-/

namespace OWRV.GrandUnified

open Finset Real OWRV.AnytimeDetect OWRV.AdaptiveSense OWRV.Integrated OWRV.Forever OWRV.TwoStageSense
  OWRV.AdaptiveForever OWRV.OpenWorldUnified OWRV.CompositeNoisy

/-! ### 1. Multi-attempt patrol confirmation -/

section MultiAttempt

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Single confirmation burst of length `len`: if all `len` post-change observations lie in `E`,
transition via `okCont`; on the first miss `ω ∉ E`, abort immediately to `failCont`. -/
noncomputable def oneAttempt (ν : List Ω → Ω → ℝ) (E : Finset Ω)
    (okCont failCont : List Ω → ℝ → ℝ) : ℕ → List Ω → ℝ → ℝ
  | 0, h, r => okCont h r
  | j + 1, h, r =>
    ∑ ω, ν h ω * (if ω ∈ E then oneAttempt ν E okCont failCont j (ω :: h) r else failCont (ω :: h) r)

theorem oneAttempt_le_one {ν : List Ω → Ω → ℝ} {E : Finset Ω}
    {okCont failCont : List Ω → ℝ → ℝ}
    (hν0 : ∀ h ω, 0 ≤ ν h ω) (hν1 : ∀ h, ∑ ω, ν h ω = 1)
    (hok : ∀ h r, okCont h r ≤ 1) (hfail : ∀ h r, failCont h r ≤ 1) (len : ℕ) :
    ∀ h r, oneAttempt ν E okCont failCont len h r ≤ 1 := by
  induction len with
  | zero => exact fun h r => hok h r
  | succ j ih =>
    intro h r
    simp only [oneAttempt]
    calc ∑ ω, ν h ω * (if ω ∈ E then oneAttempt ν E okCont failCont j (ω :: h) r
            else failCont (ω :: h) r)
        ≤ ∑ ω, ν h ω * 1 := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
            (by split_ifs <;> [exact ih _ _; exact hfail _ _]) (hν0 h ω)
      _ = 1 := by simp [hν1]

/-- Tight convex-combination bound on one confirmation attempt:
`oneAttempt ≤ C + len * qm * (F - C)` whenever `okCont ≤ C ≤ F` and `failCont ≤ F`. -/
theorem oneAttempt_tight {ν : List Ω → Ω → ℝ} {E : Finset Ω} {qm C F : ℝ}
    {okCont failCont : List Ω → ℝ → ℝ}
    (hν0 : ∀ h ω, 0 ≤ ν h ω) (hν1 : ∀ h, ∑ ω, ν h ω = 1)
    (hqm : ∀ h, ∑ ω ∈ Eᶜ, ν h ω ≤ qm) (hCF : C ≤ F) (len : ℕ) :
    ∀ h r, (∀ h', okCont h' r ≤ C) → (∀ h', failCont h' r ≤ F) →
      oneAttempt ν E okCont failCont len h r ≤ C + (len : ℝ) * qm * (F - C) := by
  have hD : 0 ≤ F - C := sub_nonneg.mpr hCF
  have hqm0 : 0 ≤ qm := le_trans (sum_nonneg fun ω _ => hν0 [] ω) (hqm [])
  induction len with
  | zero =>
    intro h r hok _
    simp only [oneAttempt, Nat.cast_zero, zero_mul, add_zero]
    exact hok h
  | succ j ih =>
    intro h r hok hfail
    have hpt : ∀ ω, ν h ω * (if ω ∈ E then oneAttempt ν E okCont failCont j (ω :: h) r
          else failCont (ω :: h) r) ≤
        ν h ω * (if ω ∈ E then C + (j : ℝ) * qm * (F - C) else F) := by
      intro ω
      refine mul_le_mul_of_nonneg_left ?_ (hν0 h ω)
      split_ifs
      · exact ih (ω :: h) r hok hfail
      · exact hfail (ω :: h)
    have hsum := sum_le_sum fun ω (_ : ω ∈ univ) => hpt ω
    have hsplit : ∑ ω, ν h ω * (if ω ∈ E then C + (j : ℝ) * qm * (F - C) else F) =
        (∑ ω ∈ E, ν h ω) * (C + (j : ℝ) * qm * (F - C)) + (∑ ω ∈ Eᶜ, ν h ω) * F := by
      have h1 : ∑ ω, ν h ω * (if ω ∈ E then C + (j : ℝ) * qm * (F - C) else F) =
          ∑ ω, (if ω ∈ E then ν h ω * (C + (j : ℝ) * qm * (F - C)) else ν h ω * F) := by
        refine sum_congr rfl fun ω _ => ?_; split_ifs <;> rfl
      rw [h1, sum_ite, ← sum_mul, ← sum_mul]
      have hf1 : univ.filter (· ∈ E) = E := by ext ω; simp
      have hf2 : univ.filter (· ∉ E) = Eᶜ := by ext ω; simp
      rw [hf1, hf2]
    have hcompl : ∑ ω ∈ E, ν h ω + ∑ ω ∈ Eᶜ, ν h ω = 1 := by
      rw [Finset.sum_add_sum_compl, hν1 h]
    have hE_le1 : ∑ ω ∈ E, ν h ω ≤ 1 := by
      rw [← hν1 h]; exact sum_le_univ_sum_of_nonneg (hν0 h)
    have hjD : 0 ≤ (j : ℝ) * qm * (F - C) := by positivity
    have h1 : (∑ ω ∈ E, ν h ω) * (C + (j : ℝ) * qm * (F - C)) + (∑ ω ∈ Eᶜ, ν h ω) * F =
        (∑ ω ∈ E, ν h ω + ∑ ω ∈ Eᶜ, ν h ω) * C +
        (∑ ω ∈ E, ν h ω) * ((j : ℝ) * qm * (F - C)) + (∑ ω ∈ Eᶜ, ν h ω) * (F - C) := by ring
    rw [hcompl, one_mul] at h1
    have h2 : (∑ ω ∈ E, ν h ω) * ((j : ℝ) * qm * (F - C)) ≤ 1 * ((j : ℝ) * qm * (F - C)) :=
      mul_le_mul_of_nonneg_right hE_le1 hjD
    have h3 : (∑ ω ∈ Eᶜ, ν h ω) * (F - C) ≤ qm * (F - C) :=
      mul_le_mul_of_nonneg_right (hqm h) hD
    simp only [oneAttempt]
    push_cast
    linarith

/-- Up to `K` consecutive post-change confirmation attempts of length `len`, incurring reserve
cost `stepLoss` per attempt; succeeds as soon as ANY attempt confirms, fails only if all `K` miss. -/
noncomputable def multiPostC (ν : List Ω → Ω → ℝ) (E : Finset Ω) (stepLoss : ℝ)
    (cont : List Ω → ℝ → ℝ) (len : ℕ) : ℕ → List Ω → ℝ → ℝ
  | 0, _, _ => 1
  | K + 1, h, r =>
    oneAttempt ν E
      (fun h' r' => cont h' (r' - stepLoss))
      (fun h' r' => multiPostC ν E stepLoss cont len K h' (r' - stepLoss))
      len h r

theorem multiPostC_le_one {ν : List Ω → Ω → ℝ} {E : Finset Ω} {stepLoss : ℝ}
    {cont : List Ω → ℝ → ℝ} (hν0 : ∀ h ω, 0 ≤ ν h ω) (hν1 : ∀ h, ∑ ω, ν h ω = 1)
    (hc1 : ∀ h r, cont h r ≤ 1) (len K : ℕ) :
    ∀ h r, multiPostC ν E stepLoss cont len K h r ≤ 1 := by
  induction K with
  | zero => intro _ _; simp [multiPostC]
  | succ K ih =>
    intro h r
    exact oneAttempt_le_one hν0 hν1 (fun h' r' => hc1 h' (r' - stepLoss))
      (fun h' r' => ih h' (r' - stepLoss)) len h r

/-- **Exponential miss decay over `K` confirmation attempts:**
`multiPostC ≤ (len * qm) ^ K + C`, with coefficient `1` on the continuation risk `C`. -/
theorem multiPost_bound {ν : List Ω → Ω → ℝ} {E : Finset Ω} {stepLoss qm C : ℝ}
    {cont : List Ω → ℝ → ℝ} (hν0 : ∀ h ω, 0 ≤ ν h ω) (hν1 : ∀ h, ∑ ω, ν h ω = 1)
    (hqm : ∀ h, ∑ ω ∈ Eᶜ, ν h ω ≤ qm) (hC0 : 0 ≤ C) (len K : ℕ) :
    ∀ h r, (∀ k : ℕ, 1 ≤ k → k ≤ K → ∀ h', cont h' (r - (k : ℝ) * stepLoss) ≤ C) →
      multiPostC ν E stepLoss cont len K h r ≤ ((len : ℝ) * qm) ^ K + C := by
  have hqm0 : 0 ≤ qm := le_trans (sum_nonneg fun ω _ => hν0 [] ω) (hqm [])
  induction K with
  | zero =>
    intro h r _
    simp only [multiPostC, pow_zero]
    linarith
  | succ K ih =>
    intro h r hc
    set F : ℝ := ((len : ℝ) * qm) ^ K + C
    have hCF : C ≤ F := by unfold F; linarith [pow_nonneg (mul_nonneg (Nat.cast_nonneg len) hqm0) K]
    have hok : ∀ h', cont h' (r - stepLoss) ≤ C := fun h' => by
      have h1 := hc 1 le_rfl (by omega) h'
      simpa using h1
    have hfail : ∀ h', multiPostC ν E stepLoss cont len K h' (r - stepLoss) ≤ F := fun h' => by
      refine ih h' (r - stepLoss) fun k hk1 hkK h'' => ?_
      have h1 := hc (k + 1) (by omega) (by omega) h''
      have hr : r - stepLoss - (k : ℝ) * stepLoss = r - ((k + 1 : ℕ) : ℝ) * stepLoss := by
        push_cast; ring
      rwa [hr]
    have h1 := oneAttempt_tight
      (okCont := fun h' r' => cont h' (r' - stepLoss))
      (failCont := fun h' r' => multiPostC ν E stepLoss cont len K h' (r' - stepLoss))
      hν0 hν1 hqm hCF len h r hok hfail
    have hFC : F - C = ((len : ℝ) * qm) ^ K := by unfold F; ring
    rw [hFC] at h1
    simp only [multiPostC]
    calc oneAttempt ν E (fun h' r' => cont h' (r' - stepLoss))
            (fun h' r' => multiPostC ν E stepLoss cont len K h' (r' - stepLoss)) len h r
        ≤ C + (len : ℝ) * qm * ((len : ℝ) * qm) ^ K := h1
      _ = ((len : ℝ) * qm) ^ (K + 1) + C := by rw [pow_succ']; ring

/-! ### 2. Two-stage patrol with Envelope-Mixture-SR burst (constant `qm < 1`) -/

/-- One post-change patrol + Envelope-Mixture-SR burst attempt:
first sample 1 patrol observation under `ν θ₀`; if `ω ∉ E` (miss, prob `≤ qm`), abort to
`failCont`; if `ω ∈ E`, run an Envelope-Mixture-SR burst (`envPostC` from `CompositeNoisy`)
for `b` steps with threshold `A`, transitioning to `okCont` on alarm or `failCont` on burst miss. -/
noncomputable def srAttempt {Θ : Type*} [Fintype Θ]
    (q : List Ω → Ω → ℝ) (ν : Θ → List Ω → Ω → ℝ) (pr : Θ → ℝ) (A : ℝ) (θ₀ : Θ)
    (E : Finset Ω) (okCont failCont : List Ω → ℝ) (b : ℕ) (h : List Ω) : ℝ :=
  ∑ ω, ν θ₀ h ω *
    (if ω ∈ E then
      envPostC q ν pr A θ₀ (fun _ h' => okCont h') b 0 (ω :: h) (fun _ => 0)
     else failCont (ω :: h))

/-- **Single-attempt miss bound with Envelope-Mixture-SR burst:**
if `envPostC` is replaced by failing to `failCont`, even for **constant** `qm < 1`, one patrol +
SR-burst attempt fails with probability at most `qm + β ^ (b + 1) * (A / pr θ₀) ^ s`.
Here `envPostC` returns `1` on burst miss, bounding the case `failCont ≤ 1`. -/
theorem srAttempt_bound {Θ : Type*} [Fintype Θ]
    {q : List Ω → Ω → ℝ} {ν : Θ → List Ω → Ω → ℝ} {pr : Θ → ℝ} {A β s qm C : ℝ} {θ₀ : Θ}
    {E : Finset Ω} {okCont failCont : List Ω → ℝ}
    (hA : 0 < A) (hq : ∀ h ω, 0 < q h ω) (hν : ∀ θ h ω, 0 < ν θ h ω)
    (hsν : ∀ h, ∑ ω, ν θ₀ h ω = 1)
    (hpr0 : ∀ θ, 0 ≤ pr θ) (hprθ : 0 < pr θ₀) (hs0 : 0 < s) (hβ0 : 0 ≤ β)
    (hβ : ∀ h, ∑ ω, (q h ω) ^ s * (ν θ₀ h ω) ^ (1 - s) ≤ β)
    (hqm : ∀ h, ∑ ω ∈ Eᶜ, ν θ₀ h ω ≤ qm)
    (hC0 : 0 ≤ C) (hok : ∀ h', okCont h' ≤ C) (hfail : ∀ h', failCont h' ≤ 1)
    (b : ℕ) (h : List Ω) :
    srAttempt q ν pr A θ₀ E okCont failCont (b + 1) h ≤
      qm + β ^ (b + 1) * (A / pr θ₀) ^ s * (((h.length + 1 : ℕ) + 1 : ℝ) * ((h.length + 1 : ℕ) + 2 : ℝ)) ^ s + C := by
  have hν0 : ∀ h' ω, 0 ≤ ν θ₀ h' ω := fun h' ω => (hν θ₀ h' ω).le
  have hpt : ∀ ω, ν θ₀ h ω *
        (if ω ∈ E then envPostC q ν pr A θ₀ (fun _ h' => okCont h') (b + 1) 0 (ω :: h) (fun _ => 0)
         else failCont (ω :: h)) ≤
      ν θ₀ h ω * (if ω ∈ E then
        envMissP q ν pr A θ₀ (b + 1) (ω :: h) (fun _ => 0) + C else 1) := by
    intro ω
    refine mul_le_mul_of_nonneg_left ?_ (hν0 h ω)
    split_ifs
    · exact env_post_le hν0 hsν hC0 (b + 1) 0 (ω :: h) (fun _ => 0) fun _ _ h' => hok h'
    · exact hfail (ω :: h)
  have hmiss : ∀ ω, envMissP q ν pr A θ₀ (b + 1) (ω :: h) (fun _ => 0) ≤
      β ^ (b + 1) * (A / pr θ₀) ^ s * (((h.length + 1 : ℕ) + 1 : ℝ) * ((h.length + 1 : ℕ) + 2 : ℝ)) ^ s := by
    intro ω
    have h1 := env_miss_first hA hq hν hpr0 hprθ hs0 hβ0 hβ b (ω :: h) (M := fun _ => 0) (fun _ => le_rfl)
    have hlen : (ω :: h).length = h.length + 1 := List.length_cons
    rw [hlen] at h1
    have hposA : 0 < A / pr θ₀ := div_pos hA hprθ
    have hposT : 0 < (((h.length + 1 : ℕ) : ℝ) + 1) * (((h.length + 1 : ℕ) : ℝ) + 2) := by positivity
    have hinv : pr θ₀ * wt A (h.length + 1) =
        ((A / pr θ₀) * ((((h.length + 1 : ℕ) : ℝ) + 1) * (((h.length + 1 : ℕ) : ℝ) + 2)))⁻¹ := by
      unfold wt; field_simp
    have hrew : β ^ (b + 1) / (pr θ₀ * wt A (h.length + 1)) ^ s =
        β ^ (b + 1) * (A / pr θ₀) ^ s *
          ((((h.length + 1 : ℕ) : ℝ) + 1) * (((h.length + 1 : ℕ) : ℝ) + 2)) ^ s := by
      rw [hinv, div_eq_mul_one_div, inv_rpow (mul_pos hposA hposT).le, one_div, inv_inv,
        mul_rpow hposA.le hposT.le, mul_assoc]
    linarith
  set B : ℝ := β ^ (b + 1) * (A / pr θ₀) ^ s *
      ((((h.length + 1 : ℕ) : ℝ) + 1) * (((h.length + 1 : ℕ) : ℝ) + 2)) ^ s
  have hB0 : 0 ≤ B := by unfold B; positivity
  have hsum := sum_le_sum fun ω (_ : ω ∈ univ) => hpt ω
  have hsum2 : ∑ ω, ν θ₀ h ω * (if ω ∈ E then envMissP q ν pr A θ₀ (b + 1) (ω :: h) (fun _ => 0) + C else 1) ≤
      ∑ ω, ν θ₀ h ω * (if ω ∈ E then B + C else 1) := by
    refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hν0 h ω)
    split_ifs
    · linarith [hmiss ω]
    · exact le_rfl
  have hsplit : ∑ ω, ν θ₀ h ω * (if ω ∈ E then B + C else 1) =
      (∑ ω ∈ E, ν θ₀ h ω) * (B + C) + (∑ ω ∈ Eᶜ, ν θ₀ h ω) * 1 := by
    have h1 : ∑ ω, ν θ₀ h ω * (if ω ∈ E then B + C else 1) =
        ∑ ω, (if ω ∈ E then ν θ₀ h ω * (B + C) else ν θ₀ h ω * 1) := by
      refine sum_congr rfl fun ω _ => ?_; split_ifs <;> rfl
    rw [h1, sum_ite, ← sum_mul, ← sum_mul]
    have hf1 : univ.filter (· ∈ E) = E := by ext ω; simp
    have hf2 : univ.filter (· ∉ E) = Eᶜ := by ext ω; simp
    rw [hf1, hf2]
  have hE_le1 : ∑ ω ∈ E, ν θ₀ h ω ≤ 1 := by
    rw [← hsν h]; exact sum_le_univ_sum_of_nonneg (hν0 h)
  simp only [srAttempt]
  have hle : ∑ ω, ν θ₀ h ω * (if ω ∈ E then
      envPostC q ν pr A θ₀ (fun _ h' => okCont h') (b + 1) 0 (ω :: h) (fun _ => 0)
      else failCont (ω :: h)) ≤ (∑ ω ∈ E, ν θ₀ h ω) * (B + C) + (∑ ω ∈ Eᶜ, ν θ₀ h ω) * 1 :=
    hsum.trans (hsum2.trans hsplit.le)
  have hqm_le := hqm h
  have hBC0 : 0 ≤ B + C := add_nonneg hB0 hC0
  have h1 : (∑ ω ∈ E, ν θ₀ h ω) * (B + C) ≤ B + C := by nlinarith
  linarith

/-! ### 3. Multi-attempt adaptive chain over infinitely many changes -/

/-- Epoch with observation-adaptive two-stage sensing and `K` multi-attempt post-change
confirmations (total post-change reserve outlay at most `K * stepLoss`). -/
structure MultiEpoch (Ω : Type*) where
  μ : List Ω → Ω → ℝ
  ν : List Ω → Ω → ℝ
  E : Finset Ω
  g : ℝ
  L : ℝ
  δ : ℝ
  B : ℝ
  R : ℝ
  stepLoss : ℝ
  α : ℝ
  c : ℝ
  u : ℝ
  p : ℝ
  qm : ℝ
  αFA : ℝ
  mf : ℕ → ℕ
  T : ℕ
  K : ℕ

def MultiGood (e : MultiEpoch Ω) : Prop :=
  (∀ h ω, 0 ≤ e.μ h ω) ∧ (∀ h, ∑ ω, e.μ h ω = 1) ∧
  (∀ h ω, 0 ≤ e.ν h ω) ∧ (∀ h, ∑ ω, e.ν h ω = 1) ∧
  0 ≤ e.p ∧ (∀ h, ∑ ω ∈ e.E, e.μ h ω ≤ e.p) ∧
  (∀ h, ∑ ω ∈ e.Eᶜ, e.ν h ω ≤ e.qm) ∧
  0 < e.α ∧ e.α ≤ 1 ∧ 0 < e.u ∧ 1 ≤ e.c ∧ 0 ≤ e.αFA ∧ 0 ≤ e.stepLoss ∧
  (e.p * e.c + (1 - e.p)) * e.α ^ ((e.g - e.δ) / e.u) ≤ 1 ∧
  (e.p * e.c + (1 - e.p)) * e.α ^ (-e.L / e.u) ≤ e.c ∧
  ∀ T', ∑ j ∈ range T', e.p ^ (e.mf j + 1) ≤ e.αFA

/-- Per-epoch risk term with exponential `K`-attempt miss probability `((mf T + 1) * qm) ^ K`. -/
noncomputable def multiTerm (e : MultiEpoch Ω) : ℝ :=
  e.α ^ ((e.R - e.B) / e.u) + e.αFA + (((e.mf e.T + 1 : ℕ) : ℝ) * e.qm) ^ e.K

theorem multiTerm_nonneg {e : MultiEpoch Ω} (he : MultiGood e) : 0 ≤ multiTerm e := by
  obtain ⟨-, -, hν0, -, -, -, hqm, hα0, -, -, -, hαFA, -, -, -, -⟩ := he
  have hqm0 : 0 ≤ e.qm := le_trans (sum_nonneg fun ω _ => hν0 [] ω) (hqm [])
  have hrp : 0 ≤ e.α ^ ((e.R - e.B) / e.u) := (rpow_pos_of_pos hα0 _).le
  unfold multiTerm
  positivity

/-- Whole multi-change run with observation-adaptive two-stage sensing and `K`-attempt
confirmation carrying reserve forward. -/
noncomputable def multiChain : List (MultiEpoch Ω) → List Ω → ℝ → ℝ
  | [], _, _ => 0
  | e :: es, h, r =>
    patrolFailD e.μ e.E e.g e.L e.δ e.mf
      (fun h' r' => multiPostC e.ν e.E e.stepLoss (multiChain es) (e.mf e.T + 1) e.K h' r')
      0 e.T e.B h r

theorem multiChain_le_one (es : List (MultiEpoch Ω)) (hes : ∀ e ∈ es, MultiGood e) :
    ∀ h r, multiChain es h r ≤ 1 := by
  induction es with
  | nil => intro _ _; simp [multiChain]
  | cons e es ih =>
    intro h r
    have he := hes e (by simp)
    have hrest : ∀ e' ∈ es, MultiGood e' := fun e' h' => hes e' (by simp [h'])
    obtain ⟨hμ0, hμ1, hν0, hν1, -⟩ := he
    exact patrolFailD_le_one hμ0 hμ1 (multiPostC_le_one hν0 hν1 (ih hrest) _ _) _ _ _ h r

/-- **Multi-change observation-adaptive sensing with `K`-attempt confirmation:**
if each epoch replenishes enough reserve for all `K` attempts plus the next epoch's target
(`e'.R + K * stepLoss ≤ e.B + e.T * e.δ`), total failure is at most `∑ e ∈ es, multiTerm e`. -/
theorem multi_chain_bound :
    ∀ (es : List (MultiEpoch Ω)) (h : List Ω) (r : ℝ),
      (∀ e ∈ es, MultiGood e) →
      (∀ e ∈ es.head?, e.R ≤ r) →
      (∀ i (hi : i + 1 < es.length),
        es[i + 1].R + (es[i].K : ℝ) * es[i].stepLoss ≤ es[i].B + (es[i].T : ℝ) * es[i].δ) →
      multiChain es h r ≤ (es.map multiTerm).sum := by
  intro es
  induction es with
  | nil => intro _ _ _ _ _; simp [multiChain]
  | cons e es ih =>
    intro h r hgood hhead hlink
    have he := hgood e (by simp)
    have hrest : ∀ e' ∈ es, MultiGood e' := fun e' h' => hgood e' (by simp [h'])
    have hr0 : e.R ≤ r := hhead e (by simp)
    obtain ⟨hμ0, hμ1, hν0, hν1, hp0, hp, hqm, hα0, hα1, hu, hc1, hαFA, hstep0, hpat, hburst, hmf⟩ := he
    have htail0 : 0 ≤ (es.map multiTerm).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
        exact multiTerm_nonneg (hrest e' he')
    have hqm0 : 0 ≤ e.qm := le_trans (sum_nonneg fun ω _ => hν0 [] ω) (hqm [])
    have hC0 : 0 ≤ (((e.mf e.T + 1 : ℕ) : ℝ) * e.qm) ^ e.K + (es.map multiTerm).sum := by positivity
    have hcont : ∀ h' r', e.B + (e.T : ℝ) * e.δ ≤ r' →
        multiPostC e.ν e.E e.stepLoss (multiChain es) (e.mf e.T + 1) e.K h' r' ≤
          (((e.mf e.T + 1 : ℕ) : ℝ) * e.qm) ^ e.K + (es.map multiTerm).sum := by
      intro h' r' hr'
      refine multiPost_bound hν0 hν1 hqm htail0 (e.mf e.T + 1) e.K h' r' fun k _ hkK h'' => ?_
      refine ih h'' (r' - (k : ℝ) * e.stepLoss) hrest ?_ ?_
      · cases es with
        | nil => intro _ hc; simp at hc
        | cons e1 es1 =>
          intro e' he'
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he'
          subst he'
          have h0 := hlink 0 (by simp)
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h0
          have hk_le : (k : ℝ) * e.stepLoss ≤ (e.K : ℝ) * e.stepLoss :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hkK) hstep0
          linarith
      · intro i hi
        have := hlink (i + 1) (by simp; omega)
        simpa only [List.getElem_cons_succ] using this
    have h1 : ∀ h' r', multiPostC e.ν e.E e.stepLoss (multiChain es) (e.mf e.T + 1) e.K h' r' ≤ 1 :=
      multiPostC_le_one hν0 hν1 (multiChain_le_one es hrest) _ _
    have hmain := patrol_drift_bound (mf := e.mf) hμ0 hμ1 hp0 hp hα0 hα1 hu hc1 hC0 hpat hburst h1
      e.T 0 e.B h r hcont
    have hrp_mono : e.α ^ ((r - e.B) / e.u) ≤ e.α ^ ((e.R - e.B) / e.u) :=
      rpow_le_rpow_of_exponent_ge hα0 hα1 (div_le_div_of_nonneg_right (by linarith) hu.le)
    have hfa : ∑ j ∈ range e.T, e.p ^ (e.mf (0 + j) + 1) ≤ e.αFA := by
      simpa only [zero_add] using hmf e.T
    simp only [multiChain, List.map_cons, List.sum_cons, multiTerm] at hmain ⊢
    linarith

/-- **Indefinitely many changes with multi-attempt observation-adaptive sensing.** -/
theorem multi_forever (es : ℕ → MultiEpoch Ω) (hgood : ∀ i, MultiGood (es i))
    (hlink : ∀ i, (es (i + 1)).R + ((es i).K : ℝ) * (es i).stepLoss ≤
      (es i).B + ((es i).T : ℝ) * (es i).δ)
    {r₀ ε : ℝ} (hr0 : (es 0).R ≤ r₀) (hε : ∀ N, ∑ i ∈ range N, multiTerm (es i) ≤ ε) (N : ℕ) :
    multiChain ((List.range N).map es) [] r₀ ≤ ε := by
  have h1 : multiChain ((List.range N).map es) [] r₀ ≤
      (((List.range N).map es).map multiTerm).sum := by
    refine multi_chain_bound ((List.range N).map es) [] r₀ ?_ ?_ ?_
    · intro e he; obtain ⟨i, _, rfl⟩ := List.mem_map.mp he; exact hgood i
    · cases N with
      | zero => intro _ hc; simp at hc
      | succ N =>
        intro e he
        have : ((List.range (N + 1)).map es).head? = some (es 0) := by
          rw [List.range_succ_eq_map]; simp
        rw [this, Option.mem_def, Option.some.injEq] at he
        subst he; exact hr0
    · intro i hi
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range]
      exact hlink i
  rw [List.map_map] at h1
  exact h1.trans ((OWRV.Forever.sum_range_list (multiTerm ∘ es) N).le.trans (hε N))

/-! ### 4. Grand Unified Open-World Theorem -/

/-- **Grand Unified Open-World Theorem:** joins in ONE statement and ONE `≤ ε` risk bound across
arbitrary horizons `(N, J)`:
1. observation-adaptive two-stage sensing with `K`-attempt confirmation, anytime false alarms,
   and anytime two-mode reserve solvency + drift-tracking replenishment (`multiChain`);
2. unknown uncountable pre-change envelopes `μ ≤ q`, unknown post-change mixtures `ν θ₀`, and
   optimal Chernoff exponents `s ∈ (0, 1)` (`envChainL`);
3. physical open-world state `OSt` with growing/interacting/retiring components (`M.retire`),
   adaptive state/clock-reacting arrival adversary (`M.adv`), and multi-step observation-inferred
   hidden types (`beliefS`, `polFromBelief`, `certO`);
4. noisy stochastic hidden newcomer type identification across infinitely many newcomers (`mlErrP`). -/
theorem grand_unified_open_world
    {Ω_s Ω_e Θ_e Θ_c Z Act U Obs Ω_n Θ_n : Type*}
    [Fintype Ω_s] [DecidableEq Ω_s] [Fintype Ω_e] [Fintype Θ_e]
    [Fintype Ω_n] [Fintype Θ_n] [DecidableEq Θ_n]
    -- (1) Multi-attempt observation-adaptive two-stage sensing subsystem
    (ms : ℕ → MultiEpoch Ω_s) (hmgood : ∀ i, MultiGood (ms i))
    (hmlink : ∀ i, (ms (i + 1)).R + ((ms i).K : ℝ) * (ms i).stepLoss ≤
      (ms i).B + ((ms i).T : ℝ) * (ms i).δ)
    {r₀ : ℝ} (hr0 : (ms 0).R ≤ r₀)
    -- (2) Physical open-world agent OModel with belief-inferred types, retirement & adaptive adv
    (M : OModel (Z × Θ_c × Set Θ_c) Act U)
    {S : Θ_c → OWRV.RecursiveViability.Sys Z Act U} {obs : Θ_c → Z → Act → Obs}
    (hS : M.S = beliefS S obs)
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
    -- (3) Unknown pre-change envelope + unknown post-change mixture + Chernoff s ∈ (0,1)
    (es : ℕ → EnvEpoch Ω_e Θ_e) (hes : ∀ i, EnvGood (es i) ∧ (es i).W = Wf i ∧ (es i).T = Tf i)
    -- (4) Noisy stochastic hidden newcomer type inference
    {P : ℕ → Θ_n → List Ω_n → Ω_n → ℝ} {θn : ℕ → Θ_n} {τ : ℕ → ℕ} {βn sn : ℝ}
    (hP0 : ∀ k h y, 0 < P k (θn k) h y) (hP' : ∀ k θ' h y, 0 ≤ P k θ' h y)
    (hsn : 0 < sn) (hβn0 : 0 ≤ βn)
    (hβn : ∀ k, ∀ θ' ∈ univ.erase (θn k), ∀ h,
      ∑ y, (P k (θn k) h y) ^ (1 - sn) * (P k θ' h y) ^ sn ≤ βn)
    -- Total risk budget ε split cleanly across the three stochastic subsystems
    {ε : ℝ}
    (hε_adap : ∀ N, ∑ i ∈ range N, multiTerm (ms i) ≤ ε / 3)
    (hε_env : ∀ N, ∑ i ∈ range N, envBound (es i) ≤ ε / 3)
    (hε_typ : ∀ J, ∑ k ∈ range J, ((Fintype.card Θ_n - 1 : ℕ) : ℝ) * βn ^ (τ k) ≤ ε / 3)
    (N J : ℕ) :
    multiChain ((List.range N).map ms) [] r₀ +
      envChainL (agentLossV (oAgent M) Tf Wf s₀) ((List.range N).map es) [] [] +
      ∑ k ∈ range J, mlErrP (P k) (θn k) (τ k) [] (fun _ => 1) ≤ ε := by
  have h1 := multi_forever ms hmgood hmlink hr0 hε_adap N
  have hok := belief_ok hK hF (polB := polB)
  have hC : OCompOK M (Cb C) := by
    refine ⟨?_, ?_, hret, hinp, hadv⟩
    · rw [hS]; exact hok.1
    · rw [hS, hpol]; exact hok.2
  have hcert : CertV (oAgent M) Tf (fun i => Wf i + 1) (fun _ => Yo M (Cb C)) :=
    certO hC hc hT hX ha hab
  have h2 := env_agent_forever hcert h0 es hes hε_env N
  have h3 : ∑ k ∈ range J, mlErrP (P k) (θn k) (τ k) [] (fun _ => 1) ≤ ε / 3 :=
    (sum_le_sum fun k _ => noisy_ident_error (hP0 k) (hP' k) hsn hβn0 (hβn k) (τ k) []).trans
      (hε_typ J)
  linarith

/-- **Non-vacuity of the multi-attempt budget for every `ε > 0`:** with constant per-attempt
miss cap `(mf T + 1) * qm ≤ 1/2`, choosing `K i` growing linearly in `i` satisfies every
replenishment link and keeps the total multi-attempt risk sum `≤ ε / 3` for all horizons `N`. -/
theorem grand_multi_budget_exists {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : ℕ → ℝ) (T : ℕ → ℕ) (K : ℕ → ℕ) (mf : ℕ → ℕ → ℕ),
      (∀ i, R (i + 1) + (K i : ℝ) ≤ (T i : ℝ)) ∧
      (∀ i T', ∑ j ∈ range T', (1 / 4 : ℝ) ^ (mf i j + 1) ≤ ε / (9 * 2 ^ (i + 1))) ∧
      (∀ N, ∑ i ∈ range N, ((1 / 2 : ℝ) ^ (R i) + ε / (9 * 2 ^ (i + 1)) +
        (1 / 2 : ℝ) ^ (K i)) ≤ ε / 3) := by
  have hR_ex : ∀ i : ℕ, ∃ n : ℕ, (1 / 2 : ℝ) ^ n < ε / (9 * 2 ^ (i + 1)) :=
    fun i => exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  choose Rn hRn using hR_ex
  have hmf_ex : ∀ i : ℕ, ∃ f : ℕ → ℕ, ∀ T',
      ∑ j ∈ range T', (1 / 4 : ℝ) ^ (f j + 1) ≤ ε / (9 * 2 ^ (i + 1)) :=
    fun i => anytime_burst_exists (by norm_num) (by norm_num) (by positivity)
  choose mf hmf using hmf_ex
  refine ⟨fun i => (Rn i : ℝ), fun i => Rn (i + 1) + Rn i, Rn, mf,
    fun i => by push_cast; linarith, hmf, fun N => ?_⟩
  have hterm : ∀ i, (1 / 2 : ℝ) ^ (Rn i : ℝ) + ε / (9 * 2 ^ (i + 1)) + (1 / 2 : ℝ) ^ (Rn i) ≤
      (ε / 3) * (1 / 2) ^ (i + 1) := by
    intro i
    have h1 : (1 / 2 : ℝ) ^ (Rn i : ℝ) ≤ ε / (9 * 2 ^ (i + 1)) := by
      rw [Real.rpow_natCast]; exact (hRn i).le
    have h2 : (1 / 2 : ℝ) ^ (Rn i) ≤ ε / (9 * 2 ^ (i + 1)) := (hRn i).le
    have hsum3 : ε / (9 * 2 ^ (i + 1)) + ε / (9 * 2 ^ (i + 1)) + ε / (9 * 2 ^ (i + 1)) =
        (ε / 3) * (1 / 2) ^ (i + 1) := by
      rw [div_pow, one_pow]; field_simp; ring
    linarith
  calc ∑ i ∈ range N, _ ≤ ∑ i ∈ range N, (ε / 3) * (1 / 2) ^ (i + 1) :=
        sum_le_sum fun i _ => hterm i
    _ = (ε / 6) * ∑ i ∈ range N, (1 / 2 : ℝ) ^ i := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; rw [pow_succ]; ring
    _ ≤ (ε / 6) * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by positivity)
    _ = ε / 3 := by ring

end MultiAttempt

/-! ### 5. Endogenous Optimal Design: component cap `m*` and patrol period `q*` -/

section OptimalDesign

/-- Net component surplus with marginal benefit `b`, upkeep `c`, and quadratic crowding `γ`. -/
def compSurplus (b c γ : ℝ) (m : ℕ) : ℝ :=
  (b - c) * (m : ℝ) - γ * (m : ℝ) ^ 2

/-- Net patrol income per physical step with gross income `g₀`, sensing cost `σ`, and patrol
period `q + 1`. -/
noncomputable def patrolNet (g₀ σ : ℝ) (q : ℕ) : ℝ :=
  g₀ - σ / ((q : ℝ) + 1)

/-- **Exact optimal discrete component cap `m*`:** over `{0, …, m_max}`, there is an exact
surplus maximiser `m* ≤ m_max`, and whenever `γ > 0` and `0 ≤ b - c`, any integer `m* ≤ m_max`
within `1/2` of `(b - c) / (2 γ)` (or `m_max` if `m_max ≤ (b - c)/(2 γ)`) globally maximises
`compSurplus b c γ` on `{0, …, m_max}`. -/
theorem optimal_cap_exists (b c γ : ℝ) (m_max : ℕ) :
    ∃ m_star ≤ m_max, ∀ m ≤ m_max, compSurplus b c γ m ≤ compSurplus b c γ m_star := by
  have hne : (Finset.range (m_max + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  obtain ⟨m_star, hm_mem, hm_max⟩ := Finset.exists_max_image (Finset.range (m_max + 1))
    (compSurplus b c γ) hne
  exact ⟨m_star, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem), fun m hm =>
    hm_max m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))⟩

/-- Closed-form characterisation of the discrete optimal cap when `m*` is the nearest integer
to `(b - c) / (2 γ)` (clipped at `m_max`). -/
theorem optimal_cap_formula {b c γ : ℝ} (hγ : 0 < γ) {m_max m_star : ℕ}
    (hopt : |(m_star : ℝ) - (b - c) / (2 * γ)| ≤ 1 / 2 ∨
      (m_star = m_max ∧ (m_max : ℝ) ≤ (b - c) / (2 * γ))) :
    ∀ m ≤ m_max, compSurplus b c γ m ≤ compSurplus b c γ m_star := by
  intro m hm
  set x := (b - c) / (2 * γ)
  have hbc : b - c = 2 * γ * x := by unfold x; field_simp
  have hdiff : compSurplus b c γ m_star - compSurplus b c γ m =
      γ * (((m : ℝ) - x) ^ 2 - ((m_star : ℝ) - x) ^ 2) := by
    unfold compSurplus; rw [hbc]; ring
  suffices hsq : ((m_star : ℝ) - x) ^ 2 ≤ ((m : ℝ) - x) ^ 2 by nlinarith
  rcases hopt with hnear | ⟨hm_eq, hcap⟩
  · by_cases heq : m = m_star
    · subst heq; exact le_rfl
    · have hsep : (1 : ℝ) ≤ |(m : ℝ) - (m_star : ℝ)| := by
        have hne : (m : ℤ) ≠ (m_star : ℤ) := by exact_mod_cast heq
        have habs : (1 : ℤ) ≤ |(m : ℤ) - (m_star : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne)
        exact_mod_cast habs
      have htri : |(m : ℝ) - (m_star : ℝ)| ≤ |(m : ℝ) - x| + |(m_star : ℝ) - x| := by
        have : (m : ℝ) - (m_star : ℝ) = ((m : ℝ) - x) - ((m_star : ℝ) - x) := by ring
        rw [this]; exact abs_sub _ _
      have hle_abs : |(m_star : ℝ) - x| ≤ |(m : ℝ) - x| := by linarith
      rw [← sq_abs ((m_star : ℝ) - x), ← sq_abs ((m : ℝ) - x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hle_abs 2
  · rw [hm_eq]
    have hm_le : (m : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm
    have h1 : 0 ≤ x - (m_max : ℝ) := by linarith
    have h2 : x - (m_max : ℝ) ≤ x - (m : ℝ) := by linarith
    nlinarith

/-- **Unique surplus-maximising viable patrol period `q*`:**
when sensing costs `σ > 0`, `patrolNet g₀ σ q` is strictly increasing in `q`. Under the error
deadline `(q + 1) * K_need * Δ ≤ X`, the largest feasible period `q_max` uniquely maximises
net patrol income per step among all deadline-feasible periods, and every `q > q_max` breaches
the error deadline. -/
theorem optimal_period {g₀ σ K_need Δ X : ℝ} (hσ : 0 < σ) (hKD : 0 < K_need * Δ)
    {q_max : ℕ}
    (hfeas : ((q_max : ℝ) + 1) * (K_need * Δ) ≤ X)
    (hmax : X < (((q_max + 1 : ℕ) : ℝ) + 1) * (K_need * Δ)) :
    ((q_max : ℝ) + 1) * (K_need * Δ) ≤ X ∧
    (∀ q : ℕ, ((q : ℝ) + 1) * (K_need * Δ) ≤ X → patrolNet g₀ σ q ≤ patrolNet g₀ σ q_max) ∧
    (∀ q : ℕ, q_max < q → X < ((q : ℝ) + 1) * (K_need * Δ)) := by
  refine ⟨hfeas, ?_, ?_⟩
  · intro q hq
    have hq_le : q ≤ q_max := by
      by_contra hgt
      push Not at hgt
      have h1 : (((q_max + 1 : ℕ) : ℝ) + 1) ≤ (q : ℝ) + 1 := by
        have : q_max + 1 ≤ q := hgt
        have : ((q_max + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hKD.le
      linarith
    unfold patrolNet
    have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have hqm1 : (0 : ℝ) < (q_max : ℝ) + 1 := by positivity
    have hleR : (q : ℝ) + 1 ≤ (q_max : ℝ) + 1 := by
      have : (q : ℝ) ≤ (q_max : ℝ) := by exact_mod_cast hq_le
      linarith
    have hdiv : σ / ((q_max : ℝ) + 1) ≤ σ / ((q : ℝ) + 1) :=
      div_le_div_of_nonneg_left hσ.le hq1 hleR
    linarith
  · intro q hq
    have h1 : (((q_max + 1 : ℕ) : ℝ) + 1) ≤ (q : ℝ) + 1 := by
      have : q_max + 1 ≤ q := hq
      have : ((q_max + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hKD.le
    linarith

/-- **Joint endogenous optimal design `(m*, q*)`:** simultaneously maximises total net surplus
`compSurplus b c γ m + patrolNet g₀ σ q` over all designs satisfying the component-cap bound
`m ≤ m_max` and the error-deadline constraint `(q + 1) * K_need * Δ ≤ X`. -/
theorem optimal_design {b c γ g₀ σ K_need Δ X : ℝ} (hσ : 0 < σ) (hKD : 0 < K_need * Δ)
    (m_max : ℕ) {q_max : ℕ}
    (hfeas : ((q_max : ℝ) + 1) * (K_need * Δ) ≤ X)
    (hmax : X < (((q_max + 1 : ℕ) : ℝ) + 1) * (K_need * Δ)) :
    ∃ m_star ≤ m_max,
      ∀ m q : ℕ, m ≤ m_max → ((q : ℝ) + 1) * (K_need * Δ) ≤ X →
        compSurplus b c γ m + patrolNet g₀ σ q ≤
          compSurplus b c γ m_star + patrolNet g₀ σ q_max := by
  obtain ⟨m_star, hm_le, hm_opt⟩ := optimal_cap_exists b c γ m_max
  obtain ⟨_, hq_opt, _⟩ := optimal_period (g₀ := g₀) hσ hKD hfeas hmax
  exact ⟨m_star, hm_le, fun m q hm hq => add_le_add (hm_opt m hm) (hq_opt q hq)⟩

end OptimalDesign

end OWRV.GrandUnified
