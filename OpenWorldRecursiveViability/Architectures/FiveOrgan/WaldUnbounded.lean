/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Architectures.FiveOrgan.WatcherSequential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Wald's identity for unbounded stopping times

Closes the Wald's-identity item in Open Question 7 (`README.md`). `WatcherSequential` proved
Wald's identity `gain = kl * steps` and the delay bound `steps * kl ≤ L + M` only for the
horizon-truncated stopping time `min(τ, k)`. This file extends both results to **unbounded**
stopping times in two complementary ways:

1. **General measure-theoretic Wald's identity (`wald_unbounded_general`):** on any measure space
   `(α, μ)`, for any integrable stopping time `τ : α → ℕ` (`Summable (fun n => (μ {n < τ}).toReal)`)
   and any sequence of random variables `X : ℕ → α → ℝ` satisfying the pre-stopping expectation
   condition `∫ ω in {n < τ}, X n ω ∂μ = m * (μ {n < τ}).toReal` and uniform `L¹` bound
   `∫ ω in {n < τ}, ‖X n ω‖ ∂μ ≤ C * (μ {n < τ}).toReal`,
     `∫ ω, (∑ i ∈ Finset.range (τ ω), X i ω) ∂μ = m * ∫ ω, (τ ω : ℝ) ∂μ`.
   Proof: express `∑_{i < τ} X_i` as `∑' n, indicator {n < τ} (X n)` and apply
   `MeasureTheory.integral_tsum`.
2. **Unbounded sequential Watcher (`stepsInf`, `gainInf`, `alarmInf`):** taking `k → ∞` in
   `WatcherSequential`:
   * **`steps_mono`**, **`alarmP_mono`**: truncated expected delay and false-alarm probability are
     monotone in the horizon `k`.
   * **`steps_tendsto_inf`**, **`gain_tendsto_inf`**: when `0 < kl p q`, `steps p q L k 0`
     converges to the finite unbounded expectation `stepsInf p q L 0`, and `gain p q L k 0`
     converges to `kl p q * stepsInf p q L 0`.
   * **`wald_unbounded_seq`**: `gainInf p q L 0 = kl p q * stepsInf p q L 0`.
   * **`delay_bound_unbounded`**: `stepsInf p q L 0 * kl p q ≤ L + M`.
   * **`false_alarm_unbounded`**: `alarmInf p q L 0 ≤ exp (-L)`.
   * **`no_stop_prob_tendsto_zero`**: under `p` with `0 < kl p q`, the probability of not having
     stopped by time `k` is at most `(L + M) / (k * kl p q)` and converges to `0` (`τ < ∞` a.s.).

Statements about mathematical probability models only.
-/

namespace OWRV.WaldUnbounded

open Finset Real Filter Topology MeasureTheory OWRV.WatcherKL OWRV.WatcherSequential

/-! ### Part 1: Measure-theoretic Wald's identity for arbitrary integrable stopping times -/

section MeasureWald

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

omit [MeasurableSpace α] in
/-- Pointwise finite-sum-to-tsum identity for indicators `{ω | n < τ ω}`. -/
theorem sum_range_eq_tsum_indicator (τ : α → ℕ) (X : ℕ → α → ℝ) (ω : α) :
    (∑ i ∈ Finset.range (τ ω), X i ω) =
      ∑' n : ℕ, ({ω' : α | n < τ ω'}.indicator (X n)) ω := by
  rw [tsum_eq_sum (s := Finset.range (τ ω))]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hlt : n < τ ω := Finset.mem_range.mp hn
    simp [Set.indicator, hlt]
  · intro n hn
    have hge : ¬ n < τ ω := by simpa [Finset.mem_range] using hn
    simp [Set.indicator, hge]

/-- Tail-sum expectation identity `∫ τ ∂μ = ∑' n, (μ {n < τ}).toReal`. -/
theorem integral_nat_eq_tsum_tail {τ : α → ℕ}
    (hmeas : ∀ n, MeasurableSet {ω | n < τ ω})
    (hfin : ∀ n, μ {ω | n < τ ω} ≠ ⊤)
    (hsum : Summable fun n => (μ {ω | n < τ ω}).toReal) :
    ∫ ω, (τ ω : ℝ) ∂μ = ∑' n : ℕ, (μ {ω | n < τ ω}).toReal := by
  have hpt : ∀ ω, (τ ω : ℝ) =
      ∑' n : ℕ, ({ω' : α | n < τ ω'}.indicator (fun _ => (1 : ℝ))) ω := by
    intro ω
    have h := sum_range_eq_tsum_indicator τ (fun _ _ => (1 : ℝ)) ω
    simpa using h
  simp_rw [hpt]
  have h1 : ∀ n, AEStronglyMeasurable
      ({ω' : α | n < τ ω'}.indicator (fun _ => (1 : ℝ))) μ := fun n =>
    aestronglyMeasurable_const.indicator (hmeas n)
  have h2 : (∑' n, ∫⁻ ω, ‖({ω' : α | n < τ ω'}.indicator (fun _ => (1 : ℝ))) ω‖ₑ ∂μ) ≠ ⊤ := by
    have heq : ∀ n, ∫⁻ ω, ‖({ω' : α | n < τ ω'}.indicator (fun _ => (1 : ℝ))) ω‖ₑ ∂μ =
        μ {ω | n < τ ω} := by
      intro n
      have hfn : (fun ω => ‖({ω' : α | n < τ ω'}.indicator (fun _ => (1 : ℝ))) ω‖ₑ) =
          {ω' : α | n < τ ω'}.indicator (fun _ => (1 : ENNReal)) := by
        funext ω
        by_cases h : n < τ ω <;> simp [h]
      rw [hfn, lintegral_indicator (hmeas n), lintegral_const, one_mul, Measure.restrict_apply_univ]
    simp_rw [heq]
    have hcoe : (∑' n, μ {ω | n < τ ω}) =
        ENNReal.ofReal (∑' n, (μ {ω | n < τ ω}).toReal) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hsum]
      refine tsum_congr fun n => ?_
      exact (ENNReal.ofReal_toReal (hfin n)).symm
    rw [hcoe]
    exact ENNReal.ofReal_ne_top
  rw [integral_tsum h1 h2]
  refine tsum_congr fun n => ?_
  rw [integral_indicator_const _ (hmeas n), smul_eq_mul, mul_one, Measure.real]

/-- **General unbounded Wald's identity.**
For any integrable stopping time `τ : α → ℕ` and any adapted sequence `X : ℕ → α → ℝ` whose
increments have mean `m` and uniformly bounded `L¹` norm `≤ C` on `{n < τ}`,
  `∫ ω, (∑ i < τ ω, X i ω) ∂μ = m * ∫ ω, τ ω ∂μ`. -/
theorem wald_unbounded_general {τ : α → ℕ} {X : ℕ → α → ℝ} {m C : ℝ}
    (hC : 0 ≤ C)
    (hmeas_set : ∀ n, MeasurableSet {ω | n < τ ω})
    (hmeas_X : ∀ n, AEStronglyMeasurable (X n) μ)
    (hfin : ∀ n, μ {ω | n < τ ω} ≠ ⊤)
    (hsum : Summable fun n => (μ {ω | n < τ ω}).toReal)
    (hmean : ∀ n, ∫ ω in {ω | n < τ ω}, X n ω ∂μ = m * (μ {ω | n < τ ω}).toReal)
    (hL1 : ∀ n, ∫⁻ ω in {ω | n < τ ω}, ‖X n ω‖ₑ ∂μ ≤
        ENNReal.ofReal C * μ {ω | n < τ ω}) :
    ∫ ω, (∑ i ∈ Finset.range (τ ω), X i ω) ∂μ = m * ∫ ω, (τ ω : ℝ) ∂μ := by
  simp_rw [sum_range_eq_tsum_indicator τ X]
  have h1 : ∀ n, AEStronglyMeasurable ({ω' : α | n < τ ω'}.indicator (X n)) μ := fun n =>
    (hmeas_X n).indicator (hmeas_set n)
  have h2 : (∑' n, ∫⁻ ω, ‖({ω' : α | n < τ ω'}.indicator (X n)) ω‖ₑ ∂μ) ≠ ⊤ := by
    have hle : ∀ n, ∫⁻ ω, ‖({ω' : α | n < τ ω'}.indicator (X n)) ω‖ₑ ∂μ ≤
        ENNReal.ofReal (C * (μ {ω | n < τ ω}).toReal) := by
      intro n
      have hfn : (fun ω => ‖({ω' : α | n < τ ω'}.indicator (X n)) ω‖ₑ) =
          {ω' : α | n < τ ω'}.indicator (fun ω => ‖X n ω‖ₑ) := by
        funext ω
        by_cases h : n < τ ω <;> simp [h]
      rw [hfn, lintegral_indicator (hmeas_set n)]
      calc ∫⁻ ω in {ω | n < τ ω}, ‖X n ω‖ₑ ∂μ
          ≤ ENNReal.ofReal C * μ {ω | n < τ ω} := hL1 n
        _ = ENNReal.ofReal C * ENNReal.ofReal (μ {ω | n < τ ω}).toReal := by
            rw [ENNReal.ofReal_toReal (hfin n)]
        _ = ENNReal.ofReal (C * (μ {ω | n < τ ω}).toReal) :=
            (ENNReal.ofReal_mul hC).symm
    have hsumC : Summable fun n => C * (μ {ω | n < τ ω}).toReal := hsum.mul_left C
    have htsum_le : (∑' n, ∫⁻ ω, ‖({ω' : α | n < τ ω'}.indicator (X n)) ω‖ₑ ∂μ) ≤
        ENNReal.ofReal (∑' n, C * (μ {ω | n < τ ω}).toReal) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hC ENNReal.toReal_nonneg) hsumC]
      exact ENNReal.tsum_le_tsum hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_le
  rw [integral_tsum h1 h2, integral_nat_eq_tsum_tail hmeas_set hfin hsum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [integral_indicator (hmeas_set n), hmean n]

end MeasureWald

/-! ### Part 2: Unbounded horizon limits of `WatcherSequential` -/

section SeqUnbounded

variable {Ω : Type*} [Fintype Ω]

theorem steps_nonneg {p q : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (L : ℝ) :
    ∀ k s, 0 ≤ steps p q L k s := by
  intro k
  induction k with
  | zero => intro s; simp [steps]
  | succ k ih =>
    intro s; simp only [steps]
    split_ifs
    · exact le_rfl
    · have hsum : 0 ≤ ∑ ω, p ω * steps p q L k (s + ell p q ω) :=
        Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (ih _)
      linarith

theorem steps_mono {p q : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (L : ℝ) :
    ∀ k s, steps p q L k s ≤ steps p q L (k + 1) s := by
  intro k
  induction k with
  | zero =>
    intro s; simp only [steps]
    split_ifs
    · exact le_rfl
    · simp
  | succ k ih =>
    intro s
    rw [steps, steps]
    split_ifs
    · exact le_rfl
    · have hle : ∑ ω, p ω * steps p q L k (s + ell p q ω) ≤
          ∑ ω, p ω * steps p q L (k + 1) (s + ell p q ω) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ih (s + ell p q ω)) (hp ω)
      linarith

theorem alarmP_nonneg {p q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) (L : ℝ) :
    ∀ k s, 0 ≤ alarmP p q L k s := by
  intro k
  induction k with
  | zero => intro s; simp only [alarmP]; split_ifs <;> norm_num
  | succ k ih =>
    intro s; simp only [alarmP]
    split_ifs
    · norm_num
    · exact Finset.sum_nonneg fun ω _ => mul_nonneg (hq ω) (ih _)

theorem alarmP_mono {p q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) (L : ℝ) :
    ∀ k s, alarmP p q L k s ≤ alarmP p q L (k + 1) s := by
  intro k
  induction k with
  | zero =>
    intro s; simp only [alarmP]
    split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun ω _ => mul_nonneg (hq ω) (alarmP_nonneg (p := p) hq L 0 _)
  | succ k ih =>
    intro s; simp only [alarmP]
    split_ifs
    · exact le_rfl
    · exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ih _) (hq ω)

/-- Unbounded expected stopping time `E_p[τ] = sup_k E_p[min(τ, k)]`. -/
noncomputable def stepsInf (p q : Ω → ℝ) (L s : ℝ) : ℝ :=
  ⨆ k : ℕ, steps p q L k s

/-- Unbounded expected stopped log-likelihood ratio `lim_k E_p[S_{min(τ, k)}]`. -/
noncomputable def gainInf (p q : Ω → ℝ) (L s : ℝ) : ℝ :=
  kl p q * stepsInf p q L s

/-- Unbounded false-alarm probability `P_q(τ < ∞) = sup_k P_q(τ ≤ k)`. -/
noncomputable def alarmInf (p q : Ω → ℝ) (L s : ℝ) : ℝ :=
  ⨆ k : ℕ, alarmP p q L k s

theorem steps_bddAbove {p q : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hsp : ∑ ω, p ω = 1)
    {L M : ℝ} (hL : 0 < L) (hkl : 0 < kl p q) (hM : ∀ ω, ell p q ω ≤ M) (hM0 : 0 ≤ M) :
    BddAbove (Set.range fun k : ℕ => steps p q L k 0) := by
  refine ⟨(L + M) / kl p q, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [le_div_iff₀ hkl]
  exact delay_bound hp hsp hL hM hM0 k

/-- **Monotone convergence of truncated expected delay to `stepsInf`.** -/
theorem steps_tendsto_inf {p q : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hsp : ∑ ω, p ω = 1)
    {L M : ℝ} (hL : 0 < L) (hkl : 0 < kl p q) (hM : ∀ ω, ell p q ω ≤ M) (hM0 : 0 ≤ M) :
    Tendsto (fun k => steps p q L k 0) atTop (𝓝 (stepsInf p q L 0)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k => steps_mono hp L k 0)
    (steps_bddAbove hp hsp hL hkl hM hM0)

/-- **Unbounded Wald's identity for the sequential Watcher:** `gain k → kl * stepsInf`. -/
theorem gain_tendsto_inf {p q : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hsp : ∑ ω, p ω = 1)
    {L M : ℝ} (hL : 0 < L) (hkl : 0 < kl p q) (hM : ∀ ω, ell p q ω ≤ M) (hM0 : 0 ≤ M) :
    Tendsto (fun k => gain p q L k 0) atTop (𝓝 (gainInf p q L 0)) := by
  have h := (steps_tendsto_inf hp hsp hL hkl hM hM0).const_mul (kl p q)
  have heq : (fun k => kl p q * steps p q L k 0) = (fun k => gain p q L k 0) :=
    funext fun k => (wald p q L k 0).symm
  rwa [heq] at h

/-- **Unbounded detection-delay bound:** `E_p[τ] * KL(p ‖ q) ≤ L + M`. -/
theorem delay_bound_unbounded {p q : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hsp : ∑ ω, p ω = 1)
    {L M : ℝ} (hL : 0 < L) (hkl : 0 < kl p q) (hM : ∀ ω, ell p q ω ≤ M) (hM0 : 0 ≤ M) :
    stepsInf p q L 0 * kl p q ≤ L + M := by
  rw [← le_div_iff₀ hkl]
  exact ciSup_le fun k => (le_div_iff₀ hkl).mpr (delay_bound hp hsp hL hM hM0 k)

/-- **Unbounded Ville false-alarm bound:** `P_q(τ < ∞) ≤ exp (-L)`. -/
theorem false_alarm_unbounded {p q : Ω → ℝ} (hp : ∀ ω, 0 < p ω) (hq : ∀ ω, 0 < q ω)
    (hsp : ∑ ω, p ω = 1) (L : ℝ) :
    alarmInf p q L 0 ≤ exp (-L) :=
  ciSup_le fun k => by simpa using false_alarm_seq hp hq hsp L k 0

open scoped Classical in
/-- Probability under `p` of NOT having stopped within `k` steps: `P_p(τ > k)`. -/
noncomputable def noStopP (p q : Ω → ℝ) (L : ℝ) (k : ℕ) : ℝ :=
  ∑ x : Fin k → Ω, (∏ i, p (x i)) * (if crossed p q L 0 x then 0 else 1)

/-- Markov inequality on `count`: `k * P_p(τ > k) ≤ E_p[min(τ, k)]`. -/
theorem noStopP_mul_le_steps {p q : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hsp : ∑ ω, p ω = 1)
    (L : ℝ) (k : ℕ) :
    (k : ℝ) * noStopP p q L k ≤ steps p q L k 0 := by
  classical
  rw [steps_eq hsp L k 0, noStopP, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hprod : 0 ≤ ∏ i : Fin k, p (x i) := Finset.prod_nonneg fun i _ => hp (x i)
  by_cases hc : crossed p q L 0 x
  · simp only [hc, ↓reduceIte, mul_zero]
    exact mul_nonneg hprod (by
      unfold count
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  · simp only [hc, ↓reduceIte, mul_one]
    have hcount : count p q L 0 x = (k : ℝ) := by
      unfold count
      have hall : ∀ j : Fin k, ∀ m ≤ (j : ℕ), psum p q 0 x m < L := by
        intro j m hm
        by_contra hge
        push Not at hge
        exact hc ⟨m, by omega, hge⟩
      have hsum1 : (∑ j : Fin k, if ∀ m ≤ (j : ℕ), psum p q 0 x m < L then (1 : ℝ) else 0) =
          ∑ _j : Fin k, (1 : ℝ) :=
        Finset.sum_congr rfl fun j _ => by
          split_ifs with h
          · rfl
          · exact absurd (hall j) h
      rw [hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hcount]; ring_nf; exact le_rfl

/-- **Almost-sure stopping (`P_p(τ < ∞) = 1`):** when `0 < kl p q`, `P_p(τ > k) → 0` as `k → ∞`. -/
theorem no_stop_prob_tendsto_zero {p q : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hsp : ∑ ω, p ω = 1)
    {L M : ℝ} (hL : 0 < L) (hkl : 0 < kl p q) (hM : ∀ ω, ell p q ω ≤ M) (hM0 : 0 ≤ M) :
    Tendsto (noStopP p q L) atTop (𝓝 0) := by
  have hnonneg : ∀ k, 0 ≤ noStopP p q L k := fun k => by
    classical
    unfold noStopP
    refine Finset.sum_nonneg fun x _ => mul_nonneg (Finset.prod_nonneg fun i _ => hp _) ?_
    split_ifs <;> norm_num
  have hupper : ∀ k : ℕ, 1 ≤ k → noStopP p q L k ≤ ((L + M) / kl p q) / (k : ℝ) := by
    intro k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    rw [le_div_iff₀ hkpos, mul_comm]
    calc (k : ℝ) * noStopP p q L k ≤ steps p q L k 0 := noStopP_mul_le_steps hp hsp L k
      _ ≤ (L + M) / kl p q := (le_div_iff₀ hkl).mpr (delay_bound hp hsp hL hM hM0 k)
  have hlim : Tendsto (fun k : ℕ => ((L + M) / kl p q) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall hnonneg)
    (Filter.eventually_atTop.mpr ⟨1, hupper⟩)

end SeqUnbounded

end OWRV.WaldUnbounded
