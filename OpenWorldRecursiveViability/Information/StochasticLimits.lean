/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Architectures.FiveOrgan.TwoSpeed
import OpenWorldRecursiveViability.Information.GrowthValue

/-!
# Stochastic limits: `TwoSpeed` stationary variance and `GrowthValue` law of large numbers

Closes the remaining finite-alphabet stochastic items in Open Question 7 (`README.md`):

1. **Stationary variance of `TwoSpeed` EMA (`emaVar_rec`, `emaVar_formula`, `emaVar_tendsto`,
   `stochastic_single_rate_conflict`):**
   Under i.i.d. zero-mean noise with variance `σ²` on a finite alphabet `Ω`, the EMA trace
   `m_{n+1} = (1 - η) m_n + η y_n` (started at `0`) has exact variance
     `V n = (1 - (1 - η)^(2n)) · (η σ² / (2 - η))`,
   which converges as `n → ∞` (for `0 < η < 2`) to the stationary variance `η σ² / (2 - η)`.
   Requiring `η σ² / (2 - η) ≤ δ²` caps `η ≤ 2 δ² / (σ² + δ²)`, yielding the stochastic analogue
   of `TwoSpeed.single_rate_conflict`.
2. **Law of large numbers for `GrowthValue` (`growth_emp_mean`, `growth_emp_var`,
   `growth_lln_chebyshev`, `growth_lln_tendsto`):**
   For i.i.d. environments and cues drawn from `J x y`, the empirical `n`-generation log-growth
   rate `(1/n) ∑_{i < n} log (mean f (θ y_i) x_i)` has exact expectation `GrowthValue.growth J f θ`
   and exact variance `V / n`; by Chebyshev's inequality, for every `δ > 0`,
     `P_n(|empGrowth - growth J f θ| ≥ δ) ≤ V / (n δ²) → 0` as `n → ∞`.

Statements about i.i.d. finite-alphabet probability models only.
-/

namespace OWRV.StochasticLimits

open Finset Real Filter Topology OWRV.TwoSpeed OWRV.GrowthValue

/-! ### 1. Stationary variance of the exponential moving average (`TwoSpeed`) -/

section TwoSpeedVar

variable {Ω : Type*} [Fintype Ω]

/-- `n`-step EMA trace driven by an `n`-tuple of outcomes `w : Fin n → Ω` (with `w (Fin.last _)`
as the most recent sample). -/
def emaSeq (η m₀ : ℝ) (y : Ω → ℝ) : ∀ {n : ℕ}, (Fin n → Ω) → ℝ
  | 0, _ => m₀
  | n + 1, w => (1 - η) * emaSeq η m₀ y (fun i => w i.castSucc) + η * y (w (Fin.last n))

/-- Product probability weight of `w : Fin n → Ω`. -/
def prodW (p : Ω → ℝ) {n : ℕ} (w : Fin n → Ω) : ℝ := ∏ i : Fin n, p (w i)

omit [Fintype Ω] in
theorem prodW_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {n : ℕ} (w : Fin n → Ω) :
    0 ≤ prodW p w := Finset.prod_nonneg fun i _ => hp (w i)

theorem split_snoc {n : ℕ} (F : (Fin (n + 1) → Ω) → ℝ) :
    ∑ w : Fin (n + 1) → Ω, F w =
      ∑ v : Fin n → Ω, ∑ ω : Ω, F (Fin.snoc (α := fun _ => Ω) v ω) := by
  rw [← (Fin.snocEquiv fun _ => Ω).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem prodW_sum {p : Ω → ℝ} (hp1 : ∑ ω, p ω = 1) :
    ∀ n : ℕ, ∑ w : Fin n → Ω, prodW p w = 1 := by
  intro n
  induction n with
  | zero => simp [prodW]
  | succ n ih =>
    rw [split_snoc]
    have hstep : ∀ v : Fin n → Ω, ∀ ω : Ω,
        prodW p (Fin.snoc v ω) = prodW p v * p ω := fun v ω => by
      unfold prodW
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [hstep, ← mul_sum, hp1, mul_one, ih]

/-- Expected value of the `n`-step EMA under zero-mean i.i.d. noise decays as `(1 - η)^n * m₀`. -/
theorem emaMean_eq {p y : Ω → ℝ} (hp1 : ∑ ω, p ω = 1) (hmean : ∑ ω, p ω * y ω = 0)
    (η m₀ : ℝ) :
    ∀ n : ℕ, ∑ w : Fin n → Ω, prodW p w * emaSeq η m₀ y w = (1 - η) ^ n * m₀ := by
  intro n
  induction n with
  | zero => simp [prodW, emaSeq]
  | succ n ih =>
    rw [split_snoc]
    have hstep : ∀ v : Fin n → Ω, ∀ ω : Ω,
        prodW p (Fin.snoc v ω) * emaSeq η m₀ y (Fin.snoc v ω) =
          (1 - η) * (prodW p v * emaSeq η m₀ y v) * p ω +
          η * prodW p v * (p ω * y ω) := fun v ω => by
      have hp : prodW p (Fin.snoc v ω) = prodW p v * p ω := by
        unfold prodW; rw [Fin.prod_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
      have he : emaSeq η m₀ y (Fin.snoc (α := fun _ => Ω) v ω) = (1 - η) * emaSeq η m₀ y v + η * y ω := by
        conv_lhs => rw [emaSeq]
        have h1 : (fun i : Fin n => Fin.snoc (α := fun _ => Ω) v ω i.castSucc) = v := by
          funext i; simp [Fin.snoc_castSucc]
        rw [h1, Fin.snoc_last]
      rw [hp, he]; ring
    simp only [hstep, sum_add_distrib, ← mul_sum, hp1, hmean, mul_one, mul_zero, add_zero,
      ih, pow_succ']
    ring

/-- Second moment (= variance when `m₀ = 0`) of the `n`-step EMA trace. -/
def emaVar (p y : Ω → ℝ) (η : ℝ) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Ω, prodW p w * (emaSeq η 0 y w) ^ 2

/-- Exact one-step variance recursion `V(n+1) = (1 - η)^2 V(n) + η^2 σ^2`. -/
theorem emaVar_rec {p y : Ω → ℝ} {σ : ℝ} (hp1 : ∑ ω, p ω = 1)
    (hmean : ∑ ω, p ω * y ω = 0) (hvar : ∑ ω, p ω * (y ω) ^ 2 = σ ^ 2) (η : ℝ) (n : ℕ) :
    emaVar p y η (n + 1) = (1 - η) ^ 2 * emaVar p y η n + η ^ 2 * σ ^ 2 := by
  unfold emaVar
  rw [split_snoc]
  have hstep : ∀ v : Fin n → Ω, ∀ ω : Ω,
      prodW p (Fin.snoc v ω) * (emaSeq η 0 y (Fin.snoc v ω)) ^ 2 =
        (1 - η) ^ 2 * (prodW p v * (emaSeq η 0 y v) ^ 2) * p ω +
        (2 * (1 - η) * η * (prodW p v * emaSeq η 0 y v)) * (p ω * y ω) +
        (η ^ 2 * prodW p v) * (p ω * (y ω) ^ 2) := fun v ω => by
    have hp : prodW p (Fin.snoc v ω) = prodW p v * p ω := by
      unfold prodW; rw [Fin.prod_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
    have he : emaSeq η 0 y (Fin.snoc (α := fun _ => Ω) v ω) = (1 - η) * emaSeq η 0 y v + η * y ω := by
      conv_lhs => rw [emaSeq]
      have h1 : (fun i : Fin n => Fin.snoc (α := fun _ => Ω) v ω i.castSucc) = v := by
        funext i; simp [Fin.snoc_castSucc]
      rw [h1, Fin.snoc_last]
    rw [hp, he]; ring
  simp only [hstep, sum_add_distrib, ← mul_sum, hp1, hmean, hvar, mul_one, mul_zero, add_zero,
    ← sum_mul, prodW_sum hp1 n]

/-- **Closed-form variance at time `n`:** `V n = (1 - (1 - η)^(2n)) * (η σ^2 / (2 - η))`. -/
theorem emaVar_formula {p y : Ω → ℝ} {σ η : ℝ} (hp1 : ∑ ω, p ω = 1)
    (hmean : ∑ ω, p ω * y ω = 0) (hvar : ∑ ω, p ω * (y ω) ^ 2 = σ ^ 2) (hη2 : η ≠ 2) :
    ∀ n : ℕ, emaVar p y η n = (1 - (1 - η) ^ (2 * n)) * (η * σ ^ 2 / (2 - η)) := by
  have h2 : 2 - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη2)
  intro n
  induction n with
  | zero => simp [emaVar, emaSeq]
  | succ n ih =>
    rw [emaVar_rec hp1 hmean hvar η n, ih]
    have hpow : (1 - η) ^ (2 * (n + 1)) = (1 - η) ^ 2 * (1 - η) ^ (2 * n) := by
      rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add]
    rw [hpow]
    field_simp [h2]
    ring

/-- **Stationary variance limit:** for `0 < η < 2`, `emaVar p y η n → η σ^2 / (2 - η)`. -/
theorem emaVar_tendsto {p y : Ω → ℝ} {σ η : ℝ} (hp1 : ∑ ω, p ω = 1)
    (hmean : ∑ ω, p ω * y ω = 0) (hvar : ∑ ω, p ω * (y ω) ^ 2 = σ ^ 2)
    (hη0 : 0 < η) (hη2 : η < 2) :
    Tendsto (emaVar p y η) atTop (𝓝 (η * σ ^ 2 / (2 - η))) := by
  have hform : emaVar p y η = fun n => (1 - ((1 - η) ^ 2) ^ n) * (η * σ ^ 2 / (2 - η)) := by
    funext n
    rw [emaVar_formula hp1 hmean hvar (ne_of_lt hη2) n, ← pow_mul]
  rw [hform]
  have hr0 : 0 ≤ (1 - η) ^ 2 := sq_nonneg _
  have hr1 : (1 - η) ^ 2 < 1 := by nlinarith
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)).mul_const (η * σ ^ 2 / (2 - η))
  simpa using hlim

/-- **Stochastic single-rate conflict:** keeping stationary variance `η σ²/(2-η) ≤ δ²` forces
`η ≤ 2 δ² / (σ² + δ²)`; if that rate still leaves step-tracking error `> ε` at horizon `N`, no
single rate `η ∈ [0, 1]` satisfies both demands. -/
theorem stochastic_single_rate_conflict {σ δ Δ ε : ℝ} {N : ℕ}
    (hσ : 0 ≤ σ) (hδ : 0 < δ) (hδσ : δ ≤ σ) (hΔ : 0 ≤ Δ)
    (hconf : ε < (1 - 2 * δ ^ 2 / (σ ^ 2 + δ ^ 2)) ^ N * Δ) :
    ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      η * σ ^ 2 / (2 - η) ≤ δ ^ 2 →
      ε < Δ - ema η 0 (fun _ => Δ) N := by
  intro η hη0 hη1 hvar
  have h2 : 0 < 2 - η := by linarith
  have hden : 0 < σ ^ 2 + δ ^ 2 := by positivity
  have hmul : η * σ ^ 2 ≤ δ ^ 2 * (2 - η) := (div_le_iff₀ h2).mp hvar
  have hη_le : η ≤ 2 * δ ^ 2 / (σ ^ 2 + δ ^ 2) := by
    rw [le_div_iff₀ hden]; linarith
  have hsub : 1 - 2 * δ ^ 2 / (σ ^ 2 + δ ^ 2) ≤ 1 - η := by linarith
  have hnn : 0 ≤ 1 - 2 * δ ^ 2 / (σ ^ 2 + δ ^ 2) := by
    have hle1 : 2 * δ ^ 2 / (σ ^ 2 + δ ^ 2) ≤ 1 := (div_le_one hden).mpr (by nlinarith)
    linarith
  rw [step_error]
  have hpow : (1 - 2 * δ ^ 2 / (σ ^ 2 + δ ^ 2)) ^ N ≤ (1 - η) ^ N :=
    pow_le_pow_left₀ hnn hsub N
  nlinarith

end TwoSpeedVar

/-! ### 2. Weak Law of Large Numbers for `GrowthValue` -/

section GrowthLLN

variable {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]

/-- Single-generation realized log-growth on pair `z = (x, y)`. -/
noncomputable def stepLog (f : S → X → ℝ) (θ : Y → S → ℝ) (z : X × Y) : ℝ :=
  log (mean f (θ z.2) z.1)

/-- Product distribution weight of an `n`-generation sequence `w : Fin n → X × Y`. -/
def jointW (J : X → Y → ℝ) {n : ℕ} (w : Fin n → X × Y) : ℝ :=
  prodW (fun z : X × Y => J z.1 z.2) w

/-- Empirical `n`-generation log-growth rate. -/
noncomputable def empGrowth (f : S → X → ℝ) (θ : Y → S → ℝ) {n : ℕ} (w : Fin n → X × Y) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, stepLog f θ (w i)

/-- Single-generation variance of log-growth around `growth J f θ`. -/
noncomputable def growthVar (J : X → Y → ℝ) (f : S → X → ℝ) (θ : Y → S → ℝ) : ℝ :=
  ∑ z : X × Y, J z.1 z.2 * (stepLog f θ z - growth J f θ) ^ 2

theorem growth_eq_sum_prod (J : X → Y → ℝ) (f : S → X → ℝ) (θ : Y → S → ℝ) :
    growth J f θ = ∑ z : X × Y, J z.1 z.2 * stepLog f θ z := by
  unfold growth stepLog
  rw [Fintype.sum_prod_type]

/-- Exact mean of the sum of `n` centered i.i.d. log-growth increments is `0`. -/
private theorem sum_centered_mean {J : X → Y → ℝ} {f : S → X → ℝ} {θ : Y → S → ℝ}
    (hJ1 : ∑ x, ∑ y, J x y = 1) :
    ∀ n : ℕ, ∑ w : Fin n → X × Y, jointW J w *
      (∑ i : Fin n, (stepLog f θ (w i) - growth J f θ)) = 0 := by
  have hp1 : ∑ z : X × Y, J z.1 z.2 = 1 := by rw [Fintype.sum_prod_type]; exact hJ1
  have hc0 : ∑ z : X × Y, J z.1 z.2 * (stepLog f θ z - growth J f θ) = 0 := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul, ← growth_eq_sum_prod]
    ring
  intro n
  induction n with
  | zero => simp [jointW]
  | succ n ih =>
    rw [split_snoc]
    have hstep : ∀ v : Fin n → X × Y, ∀ z : X × Y,
        jointW J (Fin.snoc (α := fun _ => X × Y) v z) *
          (∑ i : Fin (n + 1), (stepLog f θ (Fin.snoc (α := fun _ => X × Y) v z i) - growth J f θ)) =
        (jointW J v * ∑ i : Fin n, (stepLog f θ (v i) - growth J f θ)) * J z.1 z.2 +
        jointW J v * (J z.1 z.2 * (stepLog f θ z - growth J f θ)) := fun v z => by
      have hp : jointW J (Fin.snoc (α := fun _ => X × Y) v z) = jointW J v * J z.1 z.2 := by
        unfold jointW prodW; rw [Fin.prod_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
      have hs : ∑ i : Fin (n + 1), (stepLog f θ (Fin.snoc (α := fun _ => X × Y) v z i) - growth J f θ) =
          (∑ i : Fin n, (stepLog f θ (v i) - growth J f θ)) +
            (stepLog f θ z - growth J f θ) := by
        rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hp, hs]; ring
    simp only [hstep, sum_add_distrib, ← mul_sum, hp1, hc0, mul_one, mul_zero, add_zero, ih]

/-- Exact variance of the sum of `n` centered i.i.d. log-growth increments is `n * growthVar`. -/
private theorem sum_centered_sq {J : X → Y → ℝ} {f : S → X → ℝ} {θ : Y → S → ℝ}
    (hJ1 : ∑ x, ∑ y, J x y = 1) :
    ∀ n : ℕ, ∑ w : Fin n → X × Y, jointW J w *
      (∑ i : Fin n, (stepLog f θ (w i) - growth J f θ)) ^ 2 =
        (n : ℝ) * growthVar J f θ := by
  have hp1 : ∑ z : X × Y, J z.1 z.2 = 1 := by rw [Fintype.sum_prod_type]; exact hJ1
  have hc0 : ∑ z : X × Y, J z.1 z.2 * (stepLog f θ z - growth J f θ) = 0 := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul, ← growth_eq_sum_prod]
    ring
  intro n
  induction n with
  | zero => simp [jointW]
  | succ n ih =>
    rw [split_snoc]
    have hstep : ∀ v : Fin n → X × Y, ∀ z : X × Y,
        jointW J (Fin.snoc (α := fun _ => X × Y) v z) *
          (∑ i : Fin (n + 1), (stepLog f θ (Fin.snoc (α := fun _ => X × Y) v z i) - growth J f θ)) ^ 2 =
        (jointW J v * (∑ i : Fin n, (stepLog f θ (v i) - growth J f θ)) ^ 2) * J z.1 z.2 +
        (2 * (jointW J v * ∑ i : Fin n, (stepLog f θ (v i) - growth J f θ))) *
          (J z.1 z.2 * (stepLog f θ z - growth J f θ)) +
        jointW J v * (J z.1 z.2 * (stepLog f θ z - growth J f θ) ^ 2) := fun v z => by
      have hp : jointW J (Fin.snoc (α := fun _ => X × Y) v z) = jointW J v * J z.1 z.2 := by
        unfold jointW prodW; rw [Fin.prod_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
      have hs : ∑ i : Fin (n + 1), (stepLog f θ (Fin.snoc (α := fun _ => X × Y) v z i) - growth J f θ) =
          (∑ i : Fin n, (stepLog f θ (v i) - growth J f θ)) +
            (stepLog f θ z - growth J f θ) := by
        rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hp, hs]; ring
    simp only [hstep, sum_add_distrib, ← mul_sum, hp1, hc0, mul_one, mul_zero, add_zero]
    have hgv : ∑ z : X × Y, J z.1 z.2 * (stepLog f θ z - growth J f θ) ^ 2 = growthVar J f θ := rfl
    simp_rw [hgv, ← sum_mul, ih]
    have hjw : ∑ v : Fin n → X × Y, jointW J v = 1 := prodW_sum hp1 n
    rw [hjw, one_mul]
    push_cast; ring

/-- **Exact expectation of empirical `n`-generation log-growth equals `GrowthValue.growth J f θ`.** -/
theorem growth_emp_mean {J : X → Y → ℝ} {f : S → X → ℝ} {θ : Y → S → ℝ}
    (hJ1 : ∑ x, ∑ y, J x y = 1) {n : ℕ} (hn : 0 < n) :
    ∑ w : Fin n → X × Y, jointW J w * empGrowth f θ w = growth J f θ := by
  have hp1 : ∑ z : X × Y, J z.1 z.2 = 1 := by rw [Fintype.sum_prod_type]; exact hJ1
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdiff : ∀ w : Fin n → X × Y,
      empGrowth f θ w - growth J f θ =
        (1 / (n : ℝ)) * ∑ i : Fin n, (stepLog f θ (w i) - growth J f θ) := by
    intro w
    unfold empGrowth
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hnR.ne']
  have hzero : ∑ w : Fin n → X × Y, jointW J w * (empGrowth f θ w - growth J f θ) = 0 := by
    simp_rw [hdiff, show ∀ w : Fin n → X × Y,
      jointW J w * ((1 / (n : ℝ)) * ∑ i : Fin n, (stepLog f θ (w i) - growth J f θ)) =
      (1 / (n : ℝ)) * (jointW J w * ∑ i : Fin n, (stepLog f θ (w i) - growth J f θ)) from
      fun _ => by ring, ← mul_sum, sum_centered_mean hJ1 n, mul_zero]
  have hjw : ∑ w : Fin n → X × Y, jointW J w = 1 := prodW_sum hp1 n
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hjw, one_mul] at hzero
  linarith

/-- **Exact variance of empirical `n`-generation log-growth is `growthVar J f θ / n`.** -/
theorem growth_emp_var {J : X → Y → ℝ} {f : S → X → ℝ} {θ : Y → S → ℝ}
    (hJ1 : ∑ x, ∑ y, J x y = 1) {n : ℕ} (hn : 0 < n) :
    ∑ w : Fin n → X × Y, jointW J w * (empGrowth f θ w - growth J f θ) ^ 2 =
      growthVar J f θ / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdiff : ∀ w : Fin n → X × Y,
      (empGrowth f θ w - growth J f θ) ^ 2 =
        (1 / (n : ℝ) ^ 2) * (∑ i : Fin n, (stepLog f θ (w i) - growth J f θ)) ^ 2 := by
    intro w
    unfold empGrowth
    have h1 : (1 / (n : ℝ)) * (∑ i : Fin n, stepLog f θ (w i)) - growth J f θ =
        (1 / (n : ℝ)) * ∑ i : Fin n, (stepLog f θ (w i) - growth J f θ) := by
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hnR.ne']
    rw [h1, mul_pow, one_div_pow]
  simp_rw [hdiff, show ∀ w : Fin n → X × Y,
    jointW J w * ((1 / (n : ℝ) ^ 2) * (∑ i : Fin n, (stepLog f θ (w i) - growth J f θ)) ^ 2) =
    (1 / (n : ℝ) ^ 2) * (jointW J w * (∑ i : Fin n, (stepLog f θ (w i) - growth J f θ)) ^ 2) from
    fun _ => by ring, ← mul_sum, sum_centered_sq hJ1 n]
  field_simp [hnR.ne']

/-- Deviation probability `P_n(|empGrowth - growth J f θ| ≥ δ)`. -/
noncomputable def growthDevP (J : X → Y → ℝ) (f : S → X → ℝ) (θ : Y → S → ℝ) (δ : ℝ) (n : ℕ) : ℝ :=
  ∑ w : Fin n → X × Y, jointW J w * (if δ ≤ |empGrowth f θ w - growth J f θ| then 1 else 0)

/-- **Law of large numbers for `GrowthValue` (Chebyshev concentration):**
for every `δ > 0` and `n ≥ 1`, `P_n(|empGrowth - growth J f θ| ≥ δ) ≤ growthVar J f θ / (n δ²)`. -/
theorem growth_lln_chebyshev {J : X → Y → ℝ} {f : S → X → ℝ} {θ : Y → S → ℝ}
    (hJ0 : ∀ x y, 0 ≤ J x y) (hJ1 : ∑ x, ∑ y, J x y = 1)
    {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n) :
    growthDevP J f θ δ n ≤ growthVar J f θ / ((n : ℝ) * δ ^ 2) := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmul : δ ^ 2 * growthDevP J f θ δ n ≤ growthVar J f θ / (n : ℝ) := by
    rw [← growth_emp_var hJ1 hn, growthDevP, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    have hw : 0 ≤ jointW J w := by
      unfold jointW; exact prodW_nonneg (fun z : X × Y => hJ0 z.1 z.2) w
    by_cases hge : δ ≤ |empGrowth f θ w - growth J f θ|
    · simp only [hge, ↓reduceIte, mul_one]
      have hsq : δ ^ 2 ≤ (empGrowth f θ w - growth J f θ) ^ 2 := by
        rw [← sq_abs (empGrowth f θ w - growth J f θ)]
        exact pow_le_pow_left₀ hδ.le hge 2
      nlinarith
    · simp only [hge, ↓reduceIte, mul_zero]
      exact mul_nonneg hw (sq_nonneg _)
  rw [le_div_iff₀ (mul_pos hnR hδ2)]
  have h2 := (le_div_iff₀ hnR).mp hmul
  linarith

/-- **Convergence in probability to `GrowthValue.growth J f θ`:**
for every `δ > 0`, `P_n(|empGrowth - growth J f θ| ≥ δ) → 0` as `n → ∞`. -/
theorem growth_lln_tendsto {J : X → Y → ℝ} {f : S → X → ℝ} {θ : Y → S → ℝ}
    (hJ0 : ∀ x y, 0 ≤ J x y) (hJ1 : ∑ x, ∑ y, J x y = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (growthDevP J f θ δ) atTop (𝓝 0) := by
  have hnn : ∀ n, 0 ≤ growthDevP J f θ δ n := fun n => by
    unfold growthDevP
    refine Finset.sum_nonneg fun w _ => mul_nonneg (by unfold jointW; exact prodW_nonneg (fun z : X × Y => hJ0 z.1 z.2) w) ?_
    split_ifs <;> norm_num
  have hlim : Tendsto (fun n : ℕ => (growthVar J f θ / δ ^ 2) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall hnn)
    (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
  have h1 := growth_lln_chebyshev (f := f) (θ := θ) hJ0 hJ1 hδ (show 0 < n by omega)
  have heq : growthVar J f θ / ((n : ℝ) * δ ^ 2) = (growthVar J f θ / δ ^ 2) / (n : ℝ) := by
    rw [div_div, mul_comm]
  rwa [← heq]

end GrowthLLN

end OWRV.StochasticLimits
