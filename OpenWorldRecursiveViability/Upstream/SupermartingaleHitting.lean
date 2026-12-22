/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Probability/Martingale/SupermartingaleHitting.lean @ 4573418837ba257bb7b870b5536c64527b803642).
-/

import Mathlib.Probability.Martingale.Basic

import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Supermartingale Hitting-Time Tail Bounds and Two-Event Variance Lower Bounds

This module establishes two-event second-moment lower bounds, the conditional-expectation `L²`
optimality inequality on `ℱ t`-measurable events, and the discrete-time supermartingale
hitting-time tail bound of Levin, Luczak, and Peres: if a nonnegative square-integrable
supermartingale starts at `k ≥ 0`, has upper-bounded increments `W (t + 1) - W t ≤ B`, and
accumulates conditional variance or squared-increment energy at rate at least `σ ^ 2 > 0`
before a stopping time `τ`, then for every `u > 4 * B ^ 2 / (3 * σ ^ 2)`,
`μ.real {ω | (⌊u⌋₊ : WithTop ℕ) < τ ω} ≤ 4 * k / (σ * Real.sqrt u)`.

## Main declarations

* `MeasureTheory.integral_sq_sub_ge_of_zero_and_abs_ge`,
  `MeasureTheory.integral_sq_sub_ge_of_ge_and_le_neg`,
  `MeasureTheory.setIntegral_sq_sub_ge_condVar`.
* `MeasureTheory.Supermartingale.measureReal_stoppingTime_gt_le_of_setIntegral_sq_diff`,
  `MeasureTheory.Supermartingale.measureReal_stoppingTime_gt_le_of_condExp_sq_diff`,
  `MeasureTheory.Supermartingale.measureReal_stoppingTime_gt_le_of_condVar`,
  `MeasureTheory.Supermartingale.measureReal_stoppingTime_gt_nat_le`.
-/


open Finset Filter MeasureTheory Set

namespace MeasureTheory

/-! ### Two-event variance lower bounds and conditional `L²` optimality -/

section VarianceLowerBounds

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Two-event second-moment lower bound (zero vs. large magnitude)**: on a finite measure space
`(Ω, m0, μ)`, if `X ∈ L²(μ)` puts mass at least `α ≥ 0` on `{X = 0}` and mass at least `α` on
`{|X| ≥ δ}` (`δ ≥ 0`), then for every `c : ℝ`,
`α * δ ^ 2 / 2 ≤ ∫ ω, (X ω - c) ^ 2 ∂μ`. -/
theorem integral_sq_sub_ge_of_zero_and_abs_ge [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : MemLp X 2 μ) {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (h0 : α ≤ μ.real {ω | X ω = 0}) (habs : α ≤ μ.real {ω | δ ≤ |X ω|}) (c : ℝ) :
    α * δ ^ 2 / 2 ≤ ∫ ω, (X ω - c) ^ 2 ∂μ := by
  have hint : Integrable (fun ω ↦ (X ω - c) ^ 2) μ := (hX.sub (memLp_const c)).integrable_sq
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  let Y : Ω → ℝ := hX.aestronglyMeasurable.mk X
  have hXY : X =ᵐ[μ] Y := hX.aestronglyMeasurable.ae_eq_mk
  have hYm : Measurable Y := hX.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hS0_ae : ({ω | X ω = 0} : Set Ω) =ᵐ[μ] {ω | Y ω = 0} :=
    hXY.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, hω]
  have hSd_ae : ({ω | δ ≤ |X ω|} : Set Ω) =ᵐ[μ] {ω | δ ≤ |Y ω|} :=
    hXY.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, hω]
  have h0' : α ≤ μ.real {ω | Y ω = 0} := h0.trans_eq (measureReal_congr hS0_ae)
  have habs' : α ≤ μ.real {ω | δ ≤ |Y ω|} := habs.trans_eq (measureReal_congr hSd_ae)
  have hS0_meas : MeasurableSet {ω | Y ω = 0} := measurableSet_eq_fun hYm measurable_const
  have hSd_meas : MeasurableSet {ω | δ ≤ |Y ω|} :=
    measurableSet_le measurable_const (_root_.continuous_abs.measurable.comp hYm)
  have hdisjY : Disjoint {ω | Y ω = 0} {ω | δ ≤ |Y ω|} := by
    rw [Set.disjoint_left]
    intro ω hω0 hωd
    have h1 : Y ω = 0 := hω0
    have h2 : δ ≤ |Y ω| := hωd
    rw [h1, abs_zero] at h2
    linarith
  have hintY : Integrable (fun ω ↦ (Y ω - c) ^ 2) μ :=
    hint.congr (hXY.mono fun ω hω ↦ by dsimp; rw [hω])
  have hint_eq : ∫ ω, (X ω - c) ^ 2 ∂μ = ∫ ω, (Y ω - c) ^ 2 ∂μ :=
    integral_congr_ae (hXY.mono fun ω hω ↦ by dsimp; rw [hω])
  rw [hint_eq]
  have hsub_union : ∫ ω in {ω | Y ω = 0}, (Y ω - c) ^ 2 ∂μ +
      ∫ ω in {ω | δ ≤ |Y ω|}, (Y ω - c) ^ 2 ∂μ ≤ ∫ ω, (Y ω - c) ^ 2 ∂μ := by
    rw [← setIntegral_union hdisjY hSd_meas hintY.integrableOn hintY.integrableOn]
    exact setIntegral_le_integral hintY (.of_forall fun _ ↦ sq_nonneg _)
  have hS0_lower : c ^ 2 * μ.real {ω | Y ω = 0} ≤ ∫ ω in {ω | Y ω = 0}, (Y ω - c) ^ 2 ∂μ := by
    have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
      hintY.integrableOn hS0_meas (f := fun _ ↦ c ^ 2) fun ω hω ↦ by
        have hY0 : Y ω = 0 := hω
        rw [hY0]; ring_nf; exact le_rfl
    simpa only [setIntegral_const, smul_eq_mul, mul_comm] using h1
  have hSd_lower : (max (δ - |c|) 0) ^ 2 * μ.real {ω | δ ≤ |Y ω|} ≤
      ∫ ω in {ω | δ ≤ |Y ω|}, (Y ω - c) ^ 2 ∂μ := by
    have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
      hintY.integrableOn hSd_meas (f := fun _ ↦ (max (δ - |c|) 0) ^ 2) fun ω hω ↦ by
        have hYd : δ ≤ |Y ω| := hω
        rcases le_total (δ - |c|) 0 with hle | hge
        · rw [max_eq_right hle]; norm_num; exact sq_nonneg _
        · rw [max_eq_left hge, ← sq_abs (Y ω - c)]
          refine pow_le_pow_left₀ hge ?_ 2
          have htri : |Y ω| - |c| ≤ |Y ω - c| := abs_sub_abs_le_abs_sub (Y ω) c
          linarith
    simpa only [setIntegral_const, smul_eq_mul, mul_comm] using h1
  have hsum_lower : α * (c ^ 2 + (max (δ - |c|) 0) ^ 2) ≤ ∫ ω, (Y ω - c) ^ 2 ∂μ := by
    have h1 : α * c ^ 2 ≤ c ^ 2 * μ.real {ω | Y ω = 0} := by
      rw [mul_comm (c ^ 2)]; exact mul_le_mul_of_nonneg_right h0' (sq_nonneg c)
    have h2 : α * (max (δ - |c|) 0) ^ 2 ≤ (max (δ - |c|) 0) ^ 2 * μ.real {ω | δ ≤ |Y ω|} := by
      rw [mul_comm ((max (δ - |c|) 0) ^ 2)]
      exact mul_le_mul_of_nonneg_right habs' (sq_nonneg _)
    linarith
  have halg : δ ^ 2 / 2 ≤ c ^ 2 + (max (δ - |c|) 0) ^ 2 := by
    rcases le_total (δ - |c|) 0 with hle | hge
    · rw [max_eq_right hle]
      have h1 : δ ≤ |c| := by linarith
      have h2 : δ ^ 2 ≤ c ^ 2 := by rw [← sq_abs c]; exact pow_le_pow_left₀ hδ h1 2
      nlinarith [sq_nonneg δ]
    · rw [max_eq_left hge]
      have h1 : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
      nlinarith [sq_nonneg (2 * |c| - δ), h1]
  calc α * δ ^ 2 / 2
      = α * (δ ^ 2 / 2) := by ring
    _ ≤ α * (c ^ 2 + (max (δ - |c|) 0) ^ 2) := mul_le_mul_of_nonneg_left halg hα
    _ ≤ ∫ ω, (Y ω - c) ^ 2 ∂μ := hsum_lower

/-- **Two-event second-moment lower bound (opposite tails `≥ δ` and `≤ -δ`)**: on a finite measure
space `(Ω, m0, μ)`, if `X ∈ L²(μ)` puts mass at least `α ≥ 0` on `{X ≥ δ}` and mass at least `α`
on `{X ≤ -δ}` (`δ ≥ 0`), then for every `c : ℝ`,
`2 * α * δ ^ 2 ≤ ∫ ω, (X ω - c) ^ 2 ∂μ`. -/
theorem integral_sq_sub_ge_of_ge_and_le_neg [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : MemLp X 2 μ) {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (hpos : α ≤ μ.real {ω | δ ≤ X ω}) (hneg : α ≤ μ.real {ω | X ω ≤ -δ}) (c : ℝ) :
    2 * α * δ ^ 2 ≤ ∫ ω, (X ω - c) ^ 2 ∂μ := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  let Y : Ω → ℝ := hX.aestronglyMeasurable.mk X
  have hXY : X =ᵐ[μ] Y := hX.aestronglyMeasurable.ae_eq_mk
  have hYm : Measurable Y := hX.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hSp_ae : ({ω | δ ≤ X ω} : Set Ω) =ᵐ[μ] {ω | δ ≤ Y ω} :=
    hXY.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, hω]
  have hSn_ae : ({ω | X ω ≤ -δ} : Set Ω) =ᵐ[μ] {ω | Y ω ≤ -δ} :=
    hXY.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, hω]
  have hpos' : α ≤ μ.real {ω | δ ≤ Y ω} := hpos.trans_eq (measureReal_congr hSp_ae)
  have hneg' : α ≤ μ.real {ω | Y ω ≤ -δ} := hneg.trans_eq (measureReal_congr hSn_ae)
  have hSp_meas : MeasurableSet {ω | δ ≤ Y ω} := measurableSet_le measurable_const hYm
  have hSn_meas : MeasurableSet {ω | Y ω ≤ -δ} := measurableSet_le hYm measurable_const
  have hdisjY : Disjoint {ω | δ ≤ Y ω} {ω | Y ω ≤ -δ} := by
    rw [Set.disjoint_left]
    intro ω hp hn
    have h1 : δ ≤ Y ω := hp
    have h2 : Y ω ≤ -δ := hn
    linarith
  have hint : Integrable (fun ω ↦ (X ω - c) ^ 2) μ := (hX.sub (memLp_const c)).integrable_sq
  have hintY : Integrable (fun ω ↦ (Y ω - c) ^ 2) μ :=
    hint.congr (hXY.mono fun ω hω ↦ by dsimp; rw [hω])
  have hint_eq : ∫ ω, (X ω - c) ^ 2 ∂μ = ∫ ω, (Y ω - c) ^ 2 ∂μ :=
    integral_congr_ae (hXY.mono fun ω hω ↦ by dsimp; rw [hω])
  rw [hint_eq]
  have hsub_union : ∫ ω in {ω | δ ≤ Y ω}, (Y ω - c) ^ 2 ∂μ +
      ∫ ω in {ω | Y ω ≤ -δ}, (Y ω - c) ^ 2 ∂μ ≤ ∫ ω, (Y ω - c) ^ 2 ∂μ := by
    rw [← setIntegral_union hdisjY hSn_meas hintY.integrableOn hintY.integrableOn]
    exact setIntegral_le_integral hintY (.of_forall fun _ ↦ sq_nonneg _)
  have hSp_lower : (max (δ - c) 0) ^ 2 * μ.real {ω | δ ≤ Y ω} ≤
      ∫ ω in {ω | δ ≤ Y ω}, (Y ω - c) ^ 2 ∂μ := by
    have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
      hintY.integrableOn hSp_meas (f := fun _ ↦ (max (δ - c) 0) ^ 2) fun ω hω ↦ by
        have hYp : δ ≤ Y ω := hω
        rcases le_total (δ - c) 0 with hle | hge
        · rw [max_eq_right hle]; norm_num; exact sq_nonneg _
        · rw [max_eq_left hge]; exact pow_le_pow_left₀ hge (by linarith) 2
    simpa only [setIntegral_const, smul_eq_mul, mul_comm] using h1
  have hSn_lower : (max (δ + c) 0) ^ 2 * μ.real {ω | Y ω ≤ -δ} ≤
      ∫ ω in {ω | Y ω ≤ -δ}, (Y ω - c) ^ 2 ∂μ := by
    have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
      hintY.integrableOn hSn_meas (f := fun _ ↦ (max (δ + c) 0) ^ 2) fun ω hω ↦ by
        have hYn : Y ω ≤ -δ := hω
        rcases le_total (δ + c) 0 with hle | hge
        · rw [max_eq_right hle]; norm_num; exact sq_nonneg _
        · rw [max_eq_left hge, ← neg_sq (Y ω - c)]
          exact pow_le_pow_left₀ hge (by linarith) 2
    simpa only [setIntegral_const, smul_eq_mul, mul_comm] using h1
  have hsum_lower : α * ((max (δ - c) 0) ^ 2 + (max (δ + c) 0) ^ 2) ≤ ∫ ω, (Y ω - c) ^ 2 ∂μ := by
    have h1 : α * (max (δ - c) 0) ^ 2 ≤ (max (δ - c) 0) ^ 2 * μ.real {ω | δ ≤ Y ω} := by
      rw [mul_comm ((max (δ - c) 0) ^ 2)]
      exact mul_le_mul_of_nonneg_right hpos' (sq_nonneg _)
    have h2 : α * (max (δ + c) 0) ^ 2 ≤ (max (δ + c) 0) ^ 2 * μ.real {ω | Y ω ≤ -δ} := by
      rw [mul_comm ((max (δ + c) 0) ^ 2)]
      exact mul_le_mul_of_nonneg_right hneg' (sq_nonneg _)
    linarith
  have halg : 2 * δ ^ 2 ≤ (max (δ - c) 0) ^ 2 + (max (δ + c) 0) ^ 2 := by
    rcases le_total (δ - c) 0 with h1 | h1 <;> rcases le_total (δ + c) 0 with h2 | h2
    · linarith
    · rw [max_eq_right h1, max_eq_left h2]; nlinarith
    · rw [max_eq_left h1, max_eq_right h2]; nlinarith
    · rw [max_eq_left h1, max_eq_left h2]; nlinarith [sq_nonneg c]
  calc 2 * α * δ ^ 2
      = α * (2 * δ ^ 2) := by ring
    _ ≤ α * ((max (δ - c) 0) ^ 2 + (max (δ + c) 0) ^ 2) := mul_le_mul_of_nonneg_left halg hα
    _ ≤ ∫ ω, (Y ω - c) ^ 2 ∂μ := hsum_lower

/-- **Conditional `L²` optimality on `ℱ t`-measurable events**: on a finite measure space, for any
`Y, X ∈ L²(μ)`, any event `A` measurable with respect to `ℱ t`, and any `ℱ t`-strongly measurable
`X`, `∫ ω in A, (Y ω - μ[Y | ℱ t] ω) ^ 2 ∂μ ≤ ∫ ω in A, (Y ω - X ω) ^ 2 ∂μ`. -/
theorem setIntegral_sq_sub_ge_condVar [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {t : ℕ}
    {Y X : Ω → ℝ} (hY : MemLp Y 2 μ) (hX : MemLp X 2 μ) {A : Set Ω}
    (hA : MeasurableSet[ℱ t] A) (hXm : StronglyMeasurable[ℱ t] X) :
    ∫ ω in A, (Y ω - μ[Y | ℱ t] ω) ^ 2 ∂μ ≤ ∫ ω in A, (Y ω - X ω) ^ 2 ∂μ := by
  let Z : Ω → ℝ := μ[Y | ℱ t]
  have hZ_lp : MemLp Z 2 μ := hY.condExp (m := ℱ t) one_le_two
  have hZX_sm : StronglyMeasurable[ℱ t] (fun ω ↦ Z ω - X ω) :=
    stronglyMeasurable_condExp.sub hXm
  have hZX_lp : MemLp (fun ω ↦ Z ω - X ω) 2 μ := hZ_lp.sub hX
  have hYZ_lp : MemLp (fun ω ↦ Y ω - Z ω) 2 μ := hY.sub hZ_lp
  have hprod_int : Integrable (fun ω ↦ (Z ω - X ω) * (Y ω - Z ω)) μ :=
    hZX_lp.integrable_mul hYZ_lp
  have hYZ_int : Integrable (fun ω ↦ Y ω - Z ω) μ := hYZ_lp.integrable one_le_two
  have hcond_zero : μ[fun ω ↦ Y ω - Z ω | ℱ t] =ᵐ[μ] 0 := by
    have h1 := condExp_sub (m := ℱ t) (hY.integrable one_le_two) (hZ_lp.integrable one_le_two)
    have h2 : μ[Z | ℱ t] = Z :=
      condExp_of_stronglyMeasurable (ℱ.le t) stronglyMeasurable_condExp
        (hZ_lp.integrable one_le_two)
    filter_upwards [h1] with ω hω
    change μ[Y - Z | ℱ t] ω = 0
    rw [hω, Pi.sub_apply, h2]
    exact sub_self (Z ω)
  have hcross_zero : ∫ ω in A, (Z ω - X ω) * (Y ω - Z ω) ∂μ = 0 := by
    rw [← setIntegral_condExp (ℱ.le t) hprod_int hA]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hZX_sm hprod_int hYZ_int, hcond_zero]
      with ω h1 h2 _
    have h1' : μ[fun ω' ↦ (Z ω' - X ω') * (Y ω' - Z ω') | ℱ t] ω =
        (Z ω - X ω) * μ[fun ω' ↦ Y ω' - Z ω' | ℱ t] ω := h1
    have h2' : μ[fun ω' ↦ Y ω' - Z ω' | ℱ t] ω = 0 := h2
    rw [h1', h2', mul_zero]
  have hsq1 : IntegrableOn (fun ω ↦ (Y ω - Z ω) ^ 2) A μ := hYZ_lp.integrable_sq.integrableOn
  have hsq2 : IntegrableOn (fun ω ↦ (Z ω - X ω) ^ 2) A μ := hZX_lp.integrable_sq.integrableOn
  have hcross_on : IntegrableOn (fun ω ↦ 2 * ((Z ω - X ω) * (Y ω - Z ω))) A μ :=
    (hprod_int.const_mul 2).integrableOn
  have hexp : ∫ ω in A, (Y ω - X ω) ^ 2 ∂μ =
      ∫ ω in A, (Y ω - Z ω) ^ 2 ∂μ + ∫ ω in A, (Z ω - X ω) ^ 2 ∂μ := by
    have hpt : (fun ω ↦ (Y ω - X ω) ^ 2) =
        fun ω ↦ ((Y ω - Z ω) ^ 2 + (Z ω - X ω) ^ 2) + 2 * ((Z ω - X ω) * (Y ω - Z ω)) := by
      ext ω; ring
    have h12 : Integrable (fun ω ↦ (Y ω - Z ω) ^ 2 + (Z ω - X ω) ^ 2) (μ.restrict A) :=
      hsq1.add hsq2
    rw [hpt, integral_add h12 hcross_on, integral_add hsq1 hsq2,
      integral_const_mul, hcross_zero, mul_zero, add_zero]
  have hnn : 0 ≤ ∫ ω in A, (Z ω - X ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  change ∫ ω in A, (Y ω - Z ω) ^ 2 ∂μ ≤ ∫ ω in A, (Y ω - X ω) ^ 2 ∂μ
  linarith

end VarianceLowerBounds

/-! ### Supermartingale hitting-time tail bound (Levin–Luczak–Peres) -/

namespace Supermartingale

section HittingTimeTailHelpers

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ℕ m0} {W : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ}

private lemma stoppingTime_lt_eq_succ_le (τ : Ω → WithTop ℕ) (t : ℕ) (ω : Ω) :
    ((t : WithTop ℕ) < τ ω) ↔ (((t + 1 : ℕ) : WithTop ℕ) ≤ τ ω) := by
  cases h : τ ω with
  | top =>
    exact ⟨fun _ ↦ le_top, fun _ ↦ WithTop.coe_lt_top t⟩
  | coe n =>
    exact (WithTop.coe_lt_coe).trans
      (Nat.lt_iff_add_one_le.trans WithTop.coe_le_coe.symm)

private lemma stoppedProcess_succ_sub_eq_indicator (u : ℕ → Ω → ℝ) (ρ : Ω → WithTop ℕ)
    (t : ℕ) (ω : Ω) :
    stoppedProcess u ρ (t + 1) ω - stoppedProcess u ρ t ω =
      Set.indicator {ω' | (t : WithTop ℕ) < ρ ω'} (fun ω' ↦ u (t + 1) ω' - u t ω') ω := by
  by_cases h : (t : WithTop ℕ) < ρ ω
  · rw [Set.indicator_of_mem (show ω ∈ {ω' | (t : WithTop ℕ) < ρ ω'} from h)]
    have hle1 : ((t + 1 : ℕ) : WithTop ℕ) ≤ ρ ω := (stoppingTime_lt_eq_succ_le ρ t ω).mp h
    have hle0 : (t : WithTop ℕ) ≤ ρ ω := h.le
    rw [stoppedProcess_eq_of_le (u := u) (i := t + 1) hle1,
      stoppedProcess_eq_of_le (u := u) (i := t) hle0]
  · rw [Set.indicator_of_notMem (show ω ∉ {ω' | (t : WithTop ℕ) < ρ ω'} from h)]
    have hge0 : ρ ω ≤ (t : WithTop ℕ) := not_lt.mp h
    have hge1 : ρ ω ≤ ((t + 1 : ℕ) : WithTop ℕ) :=
      hge0.trans (WithTop.coe_le_coe.mpr (Nat.le_succ t))
    rw [stoppedProcess_eq_of_ge (u := u) (i := t + 1) hge1,
      stoppedProcess_eq_of_ge (u := u) (i := t) hge0, sub_self]

private lemma stoppedProcess_sq_diff_eq (u : ℕ → Ω → ℝ) (ρ : Ω → WithTop ℕ) (t : ℕ) (ω : Ω) :
    stoppedProcess u ρ (t + 1) ω ^ 2 - stoppedProcess u ρ t ω ^ 2 =
      Set.indicator {ω' | (t : WithTop ℕ) < ρ ω'}
        (fun ω' ↦ (u (t + 1) ω' - u t ω') ^ 2 + 2 * u t ω' * (u (t + 1) ω' - u t ω')) ω := by
  by_cases h : (t : WithTop ℕ) < ρ ω
  · rw [Set.indicator_of_mem (show ω ∈ {ω' | (t : WithTop ℕ) < ρ ω'} from h)]
    have hle1 : ((t + 1 : ℕ) : WithTop ℕ) ≤ ρ ω := (stoppingTime_lt_eq_succ_le ρ t ω).mp h
    have hle0 : (t : WithTop ℕ) ≤ ρ ω := h.le
    rw [stoppedProcess_eq_of_le (u := u) (i := t + 1) hle1,
      stoppedProcess_eq_of_le (u := u) (i := t) hle0]; ring
  · rw [Set.indicator_of_notMem (show ω ∉ {ω' | (t : WithTop ℕ) < ρ ω'} from h)]
    have hge0 : ρ ω ≤ (t : WithTop ℕ) := not_lt.mp h
    have hge1 : ρ ω ≤ ((t + 1 : ℕ) : WithTop ℕ) :=
      hge0.trans (WithTop.coe_le_coe.mpr (Nat.le_succ t))
    rw [stoppedProcess_eq_of_ge (u := u) (i := t + 1) hge1,
      stoppedProcess_eq_of_ge (u := u) (i := t) hge0, sub_self]

private lemma stoppedProcess_ae_le_two_mul_of_hittingAfter
    {k B h : ℝ} (hinit : W 0 =ᵐ[μ] fun _ ↦ k)
    (hinc : ∀ t, ∀ᵐ ω ∂μ, W (t + 1) ω - W t ω ≤ B)
    (hkh : k < h) (hBh : B < h) (hh_pos : 0 < h)
    {ρ : Ω → WithTop ℕ} (hρ_le : ρ ≤ hittingAfter W (Ici h) 0) (t : ℕ) :
    ∀ᵐ ω ∂μ, stoppedProcess W ρ t ω ≤ 2 * h := by
  have hall_inc : ∀ᵐ ω ∂μ, ∀ j, W (j + 1) ω - W j ω ≤ B := ae_all_iff.mpr hinc
  filter_upwards [hinit, hall_inc] with ω h0 hincω
  induction t with
  | zero =>
    rw [stoppedProcess_eq_of_le (u := W) (i := 0) (bot_le : (0 : WithTop ℕ) ≤ ρ ω)]
    have h0' : W 0 ω = k := h0
    linarith
  | succ t ih =>
    by_cases hlt : (t : WithTop ℕ) < ρ ω
    · have hle1 : ((t + 1 : ℕ) : WithTop ℕ) ≤ ρ ω := (stoppingTime_lt_eq_succ_le ρ t ω).mp hlt
      rw [stoppedProcess_eq_of_le (u := W) (i := t + 1) hle1]
      have ht_h : (t : WithTop ℕ) < hittingAfter W (Ici h) 0 ω := lt_of_lt_of_le hlt (hρ_le ω)
      have hWt : W t ω < h := not_le.mp (notMem_of_lt_hittingAfter ht_h (Nat.zero_le t))
      linarith [hincω t]
    · have hge0 : ρ ω ≤ (t : WithTop ℕ) := not_lt.mp hlt
      have hge1 : ρ ω ≤ ((t + 1 : ℕ) : WithTop ℕ) :=
        hge0.trans (WithTop.coe_le_coe.mpr (Nat.le_succ t))
      rw [stoppedProcess_eq_of_ge (u := W) (i := t + 1) hge1,
        ← stoppedProcess_eq_of_ge (u := W) (i := t) hge0]
      exact ih

private lemma stoppedProcess_step_sq_bound [IsFiniteMeasure μ]
    (hW : Supermartingale W ℱ μ) (hWL2 : ∀ t, MemLp (W t) 2 μ)
    {ρ : Ω → WithTop ℕ} (hρ : IsStoppingTime ℱ ρ) (hρ_le_τ : ρ ≤ τ)
    {h σ : ℝ} (hρ_le_h : ρ ≤ hittingAfter W (Ici h) 0)
    (hvar : ∀ t : ℕ, ∀ A : Set Ω, MeasurableSet[ℱ t] A →
      A ⊆ {ω | (t : WithTop ℕ) < τ ω} →
      σ ^ 2 * μ.real A ≤ ∫ ω in A, (W (t + 1) ω - W t ω) ^ 2 ∂μ) (t : ℕ) :
    σ ^ 2 * μ.real {ω | (t : WithTop ℕ) < ρ ω} +
      2 * h * (∫ ω, stoppedProcess W ρ (t + 1) ω ∂μ - ∫ ω, stoppedProcess W ρ t ω ∂μ) ≤
    ∫ ω, stoppedProcess W ρ (t + 1) ω ^ 2 ∂μ - ∫ ω, stoppedProcess W ρ t ω ^ 2 ∂μ := by
  let M : ℕ → Ω → ℝ := stoppedProcess W ρ
  have hM_L2 : ∀ j, MemLp (M j) 2 μ := fun j ↦ memLp_stoppedProcess hρ hWL2 j
  have hM_int : ∀ j, Integrable (M j) μ := fun j ↦ (hM_L2 j).integrable one_le_two
  let A : Set Ω := {ω | (t : WithTop ℕ) < ρ ω}
  have hA_meas : MeasurableSet[ℱ t] A := hρ.measurableSet_gt t
  have hA_m0 : MeasurableSet A := ℱ.le t A hA_meas
  have hA_sub : A ⊆ {ω | (t : WithTop ℕ) < τ ω} := fun ω (hω : (t : WithTop ℕ) < ρ ω) ↦
    lt_of_lt_of_le hω (hρ_le_τ ω)
  have hvar_t : σ ^ 2 * μ.real A ≤ ∫ ω in A, (W (t + 1) ω - W t ω) ^ 2 ∂μ :=
    hvar t A hA_meas hA_sub
  have hdiff_L2 : MemLp (fun ω ↦ W (t + 1) ω - W t ω) 2 μ := (hWL2 (t + 1)).sub (hWL2 t)
  have hdiff_sq_int : Integrable (fun ω ↦ (W (t + 1) ω - W t ω) ^ 2) μ := hdiff_L2.integrable_sq
  have hcross_int : Integrable (fun ω ↦ 2 * W t ω * (W (t + 1) ω - W t ω)) μ :=
    (((hWL2 t).integrable_mul hdiff_L2).const_mul 2).congr (.of_forall fun ω ↦ by dsimp; ring)
  have hsq_diff_int : ∫ ω, M (t + 1) ω ^ 2 ∂μ - ∫ ω, M t ω ^ 2 ∂μ =
      ∫ ω in A, (W (t + 1) ω - W t ω) ^ 2 ∂μ +
        ∫ ω in A, 2 * W t ω * (W (t + 1) ω - W t ω) ∂μ := by
    rw [← integral_sub (hM_L2 (t + 1)).integrable_sq (hM_L2 t).integrable_sq]
    have hpt : (fun ω ↦ M (t + 1) ω ^ 2 - M t ω ^ 2) =
        A.indicator (fun ω ↦ (W (t + 1) ω - W t ω) ^ 2 +
          2 * W t ω * (W (t + 1) ω - W t ω)) := by
      ext ω; exact stoppedProcess_sq_diff_eq W ρ t ω
    rw [hpt, integral_indicator hA_m0,
      integral_add hdiff_sq_int.integrableOn hcross_int.integrableOn]
  have hlin_diff_int : ∫ ω, M (t + 1) ω ∂μ - ∫ ω, M t ω ∂μ =
      ∫ ω in A, (W (t + 1) ω - W t ω) ∂μ := by
    rw [← integral_sub (hM_int (t + 1)) (hM_int t)]
    have hpt : (fun ω ↦ M (t + 1) ω - M t ω) =
        A.indicator (fun ω ↦ W (t + 1) ω - W t ω) := by
      ext ω; exact stoppedProcess_succ_sub_eq_indicator W ρ t ω
    rw [hpt, integral_indicator hA_m0]
  have hweight_le : ∫ ω in A, 2 * (h - W t ω) * (W (t + 1) ω - W t ω) ∂μ ≤ 0 := by
    let g : Ω → ℝ := A.indicator (fun ω ↦ 2 * (h - W t ω))
    have hg_sm : StronglyMeasurable[ℱ t] g :=
      ((stronglyMeasurable_const.sub (hW.stronglyMeasurable t)).const_mul 2).indicator hA_meas
    have hg_L2 : MemLp g 2 μ :=
      (((memLp_const h).sub (hWL2 t)).const_mul 2).indicator hA_m0.nullMeasurableSet
    have hg_nn : ∀ ω, 0 ≤ g ω := fun ω ↦ by
      dsimp only [g]
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]
        have ht_h : (t : WithTop ℕ) < hittingAfter W (Ici h) 0 ω :=
          lt_of_lt_of_le hω (hρ_le_h ω)
        have hlt : W t ω < h := not_le.mp (notMem_of_lt_hittingAfter ht_h (Nat.zero_le t))
        linarith
      · rw [Set.indicator_of_notMem hω]
    have hprod_int : Integrable (fun ω ↦ g ω * (W (t + 1) ω - W t ω)) μ :=
      hg_L2.integrable_mul hdiff_L2
    have hdiff_int : Integrable (fun ω ↦ W (t + 1) ω - W t ω) μ :=
      (hW.integrable (t + 1)).sub (hW.integrable t)
    have hcond_le : μ[fun ω ↦ W (t + 1) ω - W t ω | ℱ t] ≤ᵐ[μ] 0 := by
      have h1 := condExp_sub (m := ℱ t) (hW.integrable (t + 1)) (hW.integrable t)
      have h2 : μ[W t | ℱ t] = W t :=
        condExp_of_stronglyMeasurable (ℱ.le t) (hW.stronglyMeasurable t) (hW.integrable t)
      filter_upwards [h1, hW.condExp_ae_le (Nat.le_succ t)] with ω hω1 hω2
      change μ[W (t + 1) - W t | ℱ t] ω ≤ 0
      rw [hω1, Pi.sub_apply, h2]
      exact sub_nonpos.mpr hω2
    have hrewrite : ∫ ω in A, 2 * (h - W t ω) * (W (t + 1) ω - W t ω) ∂μ =
        ∫ ω, g ω * (W (t + 1) ω - W t ω) ∂μ := by
      rw [← integral_indicator hA_m0]
      congr 1; ext ω
      by_cases hω : ω ∈ A <;> simp [g, hω]
    rw [hrewrite, ← integral_condExp (ℱ.le t)]
    refine integral_nonpos_of_ae ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hg_sm hprod_int hdiff_int, hcond_le]
      with ω h1 h2
    change μ[g * (fun ω' ↦ W (t + 1) ω' - W t ω') | ℱ t] ω ≤ 0
    rw [h1, Pi.mul_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (hg_nn ω) h2
  have hsplit : ∫ ω in A, 2 * (h - W t ω) * (W (t + 1) ω - W t ω) ∂μ =
      2 * h * ∫ ω in A, (W (t + 1) ω - W t ω) ∂μ -
        ∫ ω in A, 2 * W t ω * (W (t + 1) ω - W t ω) ∂μ := by
    have h1 : IntegrableOn (fun ω ↦ 2 * h * (W (t + 1) ω - W t ω)) A μ :=
      (((hW.integrable (t + 1)).sub (hW.integrable t)).const_mul (2 * h)).integrableOn
    have hpt : (fun ω ↦ 2 * (h - W t ω) * (W (t + 1) ω - W t ω)) =
        fun ω ↦ 2 * h * (W (t + 1) ω - W t ω) - 2 * W t ω * (W (t + 1) ω - W t ω) := by
      ext ω; ring
    rw [hpt, integral_sub h1 hcross_int.integrableOn, integral_const_mul]
  change σ ^ 2 * μ.real A + 2 * h * (∫ ω, M (t + 1) ω ∂μ - ∫ ω, M t ω ∂μ) ≤
    ∫ ω, M (t + 1) ω ^ 2 ∂μ - ∫ ω, M t ω ^ 2 ∂μ
  rw [hsq_diff_int, hlin_diff_int]
  linarith

end HittingTimeTailHelpers

section HittingTimeTail

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0} {W : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ}

/-- **Supermartingale hitting-time tail bound (set-integral squared-increment form)**:
let `W` be an `L²` nonnegative `(ℱ, μ)`-supermartingale on a probability space starting at
`W 0 =ᵐ[μ] k ≥ 0` with one-sided increment bound `W (t + 1) - W t ≤ B` a.s., and let `τ`
be an `ℱ`-stopping time. If every `ℱ t`-measurable event `A ⊆ {t < τ}` satisfies
`σ ^ 2 * μ.real A ≤ ∫ ω in A, (W (t + 1) ω - W t ω) ^ 2 ∂μ` (`σ > 0`), then for every real
`u > 4 * B ^ 2 / (3 * σ ^ 2)`,
`μ.real {ω | (⌊u⌋₊ : WithTop ℕ) < τ ω} ≤ 4 * k / (σ * Real.sqrt u)`. -/
theorem measureReal_stoppingTime_gt_le_of_setIntegral_sq_diff
    (hW : Supermartingale W ℱ μ) (hW0 : ∀ t, 0 ≤ᵐ[μ] W t) (hWL2 : ∀ t, MemLp (W t) 2 μ)
    (hτ : IsStoppingTime ℱ τ) {k B σ : ℝ} (hk : 0 ≤ k) (hσ : 0 < σ)
    (hinit : W 0 =ᵐ[μ] fun _ ↦ k)
    (hinc : ∀ t, ∀ᵐ ω ∂μ, W (t + 1) ω - W t ω ≤ B)
    (hvar : ∀ t : ℕ, ∀ A : Set Ω, MeasurableSet[ℱ t] A →
      A ⊆ {ω | (t : WithTop ℕ) < τ ω} →
      σ ^ 2 * μ.real A ≤ ∫ ω in A, (W (t + 1) ω - W t ω) ^ 2 ∂μ)
    {u : ℝ} (hu : 4 * B ^ 2 / (3 * σ ^ 2) < u) :
    μ.real {ω | (⌊u⌋₊ : WithTop ℕ) < τ ω} ≤ 4 * k / (σ * Real.sqrt u) := by
  have hu_pos : 0 < u := lt_of_le_of_lt (by positivity) hu
  have hsqrtu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let h : ℝ := Real.sqrt 3 / 2 * σ * Real.sqrt u
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hBh : B < h := by
    have hsq : B ^ 2 < h ^ 2 := by
      have h1 : h ^ 2 = (3 * σ ^ 2 / 4) * u := by
        dsimp [h]
        rw [show (Real.sqrt 3 / 2 * σ * Real.sqrt u) ^ 2 =
            Real.sqrt 3 ^ 2 / 4 * σ ^ 2 * Real.sqrt u ^ 2 by ring,
          Real.sq_sqrt (by norm_num), Real.sq_sqrt hu_pos.le]
        ring
      rw [h1]
      have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * σ ^ 2)).mp hu
      linarith
    nlinarith [sq_nonneg (h - B)]
  by_cases hkh : h ≤ k
  · have hge1 : (1 : ℝ) ≤ 4 * k / (σ * Real.sqrt u) := by
      have h2s3 : (1 : ℝ) ≤ 2 * Real.sqrt 3 := by
        have : (1 : ℝ) ≤ Real.sqrt 3 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      rw [le_div_iff₀ (mul_pos hσ hsqrtu)]
      have h4k : 4 * k ≥ 2 * Real.sqrt 3 * (σ * Real.sqrt u) := by dsimp [h] at hkh; linarith
      nlinarith [mul_pos hσ hsqrtu]
    exact (measureReal_mono (subset_univ _)).trans (by simpa [probReal_univ] using hge1)
  push Not at hkh
  let m : ℕ := ⌊u⌋₊ + 1
  have hum : u < (m : ℝ) := by dsimp [m]; push_cast; exact Nat.lt_floor_add_one u
  rw [show {ω | (⌊u⌋₊ : WithTop ℕ) < τ ω} = {ω | (m : WithTop ℕ) ≤ τ ω} by
    ext ω; exact stoppingTime_lt_eq_succ_le τ ⌊u⌋₊ ω]
  let τh : Ω → WithTop ℕ := hittingAfter W (Ici h) 0
  let ρ : Ω → WithTop ℕ := τ ⊓ τh
  have hρ : IsStoppingTime ℱ ρ :=
    hτ.min (hW.stronglyAdapted.adapted.isStoppingTime_hittingAfter measurableSet_Ici)
  let M : ℕ → Ω → ℝ := stoppedProcess W ρ
  have hM_sup : Supermartingale M ℱ μ := by
    have hneg : Submartingale (stoppedProcess (-W) ρ) ℱ μ := hW.neg.stoppedProcess hρ
    rw [show stoppedProcess (-W) ρ = -M by ext t ω; simp [M, stoppedProcess]] at hneg
    simpa using hneg.neg
  have hM_L2 : ∀ t, MemLp (M t) 2 μ := fun t ↦ memLp_stoppedProcess hρ hWL2 t
  have hM0_ae : M 0 =ᵐ[μ] fun _ ↦ k :=
    hinit.mono fun ω hω ↦ by simpa [M, stoppedProcess] using hω
  have hM_nn (t : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ M t ω :=
    (ae_all_iff.mpr hW0).mono fun ω hω ↦ by simp only [M, stoppedProcess]; exact hω _
  have hM_bound : ∀ᵐ ω ∂μ, M m ω ≤ 2 * h :=
    stoppedProcess_ae_le_two_mul_of_hittingAfter hinit hinc hkh hBh hh_pos (fun _ ↦ inf_le_right) m
  have hsum : ∑ t ∈ range m, (σ ^ 2 * μ.real {ω | (t : WithTop ℕ) < ρ ω} +
        2 * h * (∫ ω, M (t + 1) ω ∂μ - ∫ ω, M t ω ∂μ)) ≤
      ∑ t ∈ range m, (∫ ω, M (t + 1) ω ^ 2 ∂μ - ∫ ω, M t ω ^ 2 ∂μ) :=
    Finset.sum_le_sum fun t _ ↦ stoppedProcess_step_sq_bound hW hWL2 hρ (fun _ ↦ inf_le_left)
      (fun _ ↦ inf_le_right) hvar t
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub (fun t ↦ ∫ ω, M t ω ∂μ) m,
    Finset.sum_range_sub (fun t ↦ ∫ ω, M t ω ^ 2 ∂μ) m] at hsum
  have hM0_int : ∫ ω, M 0 ω ∂μ = k := by
    rw [integral_congr_ae hM0_ae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hM0_sq_int : ∫ ω, M 0 ω ^ 2 ∂μ = k ^ 2 := by
    have hsq : (fun ω ↦ M 0 ω ^ 2) =ᵐ[μ] fun _ ↦ k ^ 2 :=
      hM0_ae.mono fun ω hω ↦ by dsimp at hω ⊢; rw [hω]
    rw [integral_congr_ae hsq, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hM0_int, hM0_sq_int] at hsum
  have hMm_quad : ∫ ω, M m ω ^ 2 ∂μ - 2 * h * ∫ ω, M m ω ∂μ ≤ 0 := by
    rw [← integral_const_mul, ← integral_sub (hM_L2 m).integrable_sq
      ((hM_sup.integrable m).const_mul (2 * h))]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hM_nn m, hM_bound] with ω h0 h2h
    change M m ω ^ 2 - 2 * h * M m ω ≤ 0; nlinarith
  have hsum_ge : (m : ℝ) * μ.real {ω | (m : WithTop ℕ) ≤ ρ ω} ≤
      ∑ t ∈ range m, μ.real {ω | (t : WithTop ℕ) < ρ ω} := by
    calc (m : ℝ) * μ.real {ω | (m : WithTop ℕ) ≤ ρ ω}
        = ∑ _t ∈ range m, μ.real {ω | (m : WithTop ℕ) ≤ ρ ω} := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ range m, μ.real {ω | (t : WithTop ℕ) < ρ ω} :=
            Finset.sum_le_sum fun t ht ↦ measureReal_mono fun _ hω ↦
              lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Finset.mem_range.mp ht)) hω
  have hρ_bound : μ.real {ω | (m : WithTop ℕ) ≤ ρ ω} ≤ 2 * h * k / (σ ^ 2 * u) := by
    have h1 : σ ^ 2 * ((m : ℝ) * μ.real {ω | (m : WithTop ℕ) ≤ ρ ω}) ≤ 2 * h * k := by
      have := mul_le_mul_of_nonneg_left hsum_ge (sq_nonneg σ)
      nlinarith [sq_nonneg k]
    have h2 : σ ^ 2 * u * μ.real {ω | (m : WithTop ℕ) ≤ ρ ω} ≤
        σ ^ 2 * ((m : ℝ) * μ.real {ω | (m : WithTop ℕ) ≤ ρ ω}) := by
      have hmu_nn : 0 ≤ μ.real {ω | (m : WithTop ℕ) ≤ ρ ω} := measureReal_nonneg
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hum.le (sq_nonneg σ)) hmu_nn
      linarith
    exact (le_div_iff₀ (mul_pos (sq_pos_of_pos hσ) hu_pos)).mpr (by linarith)
  have hhit_sub : {ω | (m : WithTop ℕ) ≤ τ ω} \ {ω | (m : WithTop ℕ) ≤ ρ ω} ⊆
      {ω | h ≤ M m ω} := fun ω ⟨hτ_ge, hρ_not⟩ ↦ by
    have hρ_lt : ρ ω < (m : WithTop ℕ) := not_le.mp hρ_not
    have hτh_lt : τh ω < (m : WithTop ℕ) :=
      (min_lt_iff.mp hρ_lt).resolve_left (not_lt.mpr hτ_ge)
    have hρ_eq : ρ ω = τh ω := min_eq_right (hτh_lt.le.trans hτ_ge)
    rw [Set.mem_ofPred_eq, show M m ω = stoppedValue W ρ ω from
      stoppedProcess_eq_of_ge (u := W) (i := m) hρ_lt.le, stoppedValue, hρ_eq]
    exact hittingAfter_mem_set_of_ne_top (ne_top_of_lt hτh_lt)
  have hMm_markov : μ.real {ω | h ≤ M m ω} ≤ k / h := by
    have hEMm : ∫ ω, M m ω ∂μ ≤ k := by
      have hset := hM_sup.setIntegral_le (Nat.zero_le m) MeasurableSet.univ
      rw [Measure.restrict_univ] at hset; linarith [hM0_int]
    have hset_meas : MeasurableSet {ω | h ≤ M m ω} :=
      measurableSet_le measurable_const ((hM_sup.stronglyMeasurable m).mono (ℱ.le m)).measurable
    have hle_int : h * μ.real {ω | h ≤ M m ω} ≤ ∫ ω, M m ω ∂μ := by
      have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
        (hM_sup.integrable m).integrableOn hset_meas fun _ hω ↦ hω
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
      refine h1.trans ?_
      rw [← integral_indicator hset_meas]
      refine integral_mono_ae ((hM_sup.integrable m).indicator hset_meas) (hM_sup.integrable m) ?_
      filter_upwards [hM_nn m] with ω hω
      by_cases hmem : ω ∈ {ω | h ≤ M m ω}
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]; exact hω
    exact (le_div_iff₀ hh_pos).mpr (by linarith)
  have htotal : μ.real {ω | (m : WithTop ℕ) ≤ τ ω} ≤ k / h + 2 * h * k / (σ ^ 2 * u) := by
    have hsub : {ω | (m : WithTop ℕ) ≤ τ ω} ⊆
        ({ω | (m : WithTop ℕ) ≤ τ ω} \ {ω | (m : WithTop ℕ) ≤ ρ ω}) ∪
          {ω | (m : WithTop ℕ) ≤ ρ ω} := fun ω hω ↦
      if h2 : ω ∈ {ω | (m : WithTop ℕ) ≤ ρ ω} then Or.inr h2 else Or.inl ⟨hω, h2⟩
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_mono hhit_sub).trans hMm_markov) hρ_bound))
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsu_sq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
  have hsimp : k / h + 2 * h * k / (σ ^ 2 * u) =
      (5 / Real.sqrt 3) * (k / (σ * Real.sqrt u)) := by
    dsimp [h]
    have := hσ.ne'; have := hsqrtu.ne'; have := hsqrt3.ne'; have := hu_pos.ne'
    field_simp; rw [hs3_sq, hsu_sq]; ring
  refine htotal.trans ?_
  rw [hsimp]
  have hconst : 5 / Real.sqrt 3 ≤ 4 := by rw [div_le_iff₀ hsqrt3]; nlinarith [hs3_sq]
  calc (5 / Real.sqrt 3) * (k / (σ * Real.sqrt u))
      ≤ 4 * (k / (σ * Real.sqrt u)) :=
          mul_le_mul_of_nonneg_right hconst (div_nonneg hk (mul_pos hσ hsqrtu).le)
    _ = 4 * k / (σ * Real.sqrt u) := by ring

/-- **Supermartingale hitting-time tail bound (conditional second-moment increment form)**:
if `μ[fun ω' ↦ (W (t + 1) ω' - W t ω') ^ 2 | ℱ t] ω ≥ σ ^ 2` a.s. on `{t < τ}`, then for every
`u > 4 * B ^ 2 / (3 * σ ^ 2)`,
`μ.real {ω | (⌊u⌋₊ : WithTop ℕ) < τ ω} ≤ 4 * k / (σ * Real.sqrt u)`. -/
theorem measureReal_stoppingTime_gt_le_of_condExp_sq_diff
    (hW : Supermartingale W ℱ μ) (hW0 : ∀ t, 0 ≤ᵐ[μ] W t) (hWL2 : ∀ t, MemLp (W t) 2 μ)
    (hτ : IsStoppingTime ℱ τ) {k B σ : ℝ} (hk : 0 ≤ k) (hσ : 0 < σ)
    (hinit : W 0 =ᵐ[μ] fun _ ↦ k)
    (hinc : ∀ t, ∀ᵐ ω ∂μ, W (t + 1) ω - W t ω ≤ B)
    (hvar : ∀ t : ℕ, ∀ᵐ ω ∂μ, (t : WithTop ℕ) < τ ω →
      σ ^ 2 ≤ μ[fun ω' ↦ (W (t + 1) ω' - W t ω') ^ 2 | ℱ t] ω)
    {u : ℝ} (hu : 4 * B ^ 2 / (3 * σ ^ 2) < u) :
    μ.real {ω | (⌊u⌋₊ : WithTop ℕ) < τ ω} ≤ 4 * k / (σ * Real.sqrt u) := by
  refine hW.measureReal_stoppingTime_gt_le_of_setIntegral_sq_diff hW0 hWL2 hτ hk hσ hinit hinc
    (fun t A hA hA_sub ↦ ?_) hu
  have hsq_int : Integrable (fun ω ↦ (W (t + 1) ω - W t ω) ^ 2) μ :=
    ((hWL2 (t + 1)).sub (hWL2 t)).integrable_sq
  rw [← setIntegral_condExp (ℱ.le t) hsq_int hA]
  have hle : ∫ _ in A, σ ^ 2 ∂μ ≤
      ∫ ω in A, μ[fun ω' ↦ (W (t + 1) ω' - W t ω') ^ 2 | ℱ t] ω ∂μ := by
    refine setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ne_top μ _))
      integrable_condExp.integrableOn ?_
    filter_upwards [ae_restrict_of_ae (hvar t), ae_restrict_mem (ℱ.le t A hA)] with ω hω hmem
    exact hω (hA_sub hmem)
  simpa only [setIntegral_const, smul_eq_mul, mul_comm] using hle

/-- **Supermartingale hitting-time tail bound (Levin–Luczak–Peres conditional-variance form)**:
if the conditional variance `μ[fun ω' ↦ (W (t + 1) ω' - μ[W (t + 1) | ℱ t] ω') ^ 2 | ℱ t]` is at
least `σ ^ 2 > 0` a.s. on `{t < τ}`, then for every `u > 4 * B ^ 2 / (3 * σ ^ 2)`,
`μ.real {ω | (⌊u⌋₊ : WithTop ℕ) < τ ω} ≤ 4 * k / (σ * Real.sqrt u)`. -/
theorem measureReal_stoppingTime_gt_le_of_condVar
    (hW : Supermartingale W ℱ μ) (hW0 : ∀ t, 0 ≤ᵐ[μ] W t) (hWL2 : ∀ t, MemLp (W t) 2 μ)
    (hτ : IsStoppingTime ℱ τ) {k B σ : ℝ} (hk : 0 ≤ k) (hσ : 0 < σ)
    (hinit : W 0 =ᵐ[μ] fun _ ↦ k)
    (hinc : ∀ t, ∀ᵐ ω ∂μ, W (t + 1) ω - W t ω ≤ B)
    (hvar : ∀ t : ℕ, ∀ᵐ ω ∂μ, (t : WithTop ℕ) < τ ω →
      σ ^ 2 ≤ μ[fun ω' ↦ (W (t + 1) ω' - μ[W (t + 1) | ℱ t] ω') ^ 2 | ℱ t] ω)
    {u : ℝ} (hu : 4 * B ^ 2 / (3 * σ ^ 2) < u) :
    μ.real {ω | (⌊u⌋₊ : WithTop ℕ) < τ ω} ≤ 4 * k / (σ * Real.sqrt u) := by
  refine hW.measureReal_stoppingTime_gt_le_of_setIntegral_sq_diff hW0 hWL2 hτ hk hσ hinit hinc
    (fun t A hA hA_sub ↦ ?_) hu
  have hcv_int : Integrable (fun ω ↦ (W (t + 1) ω - μ[W (t + 1) | ℱ t] ω) ^ 2) μ :=
    ((hWL2 (t + 1)).sub ((hWL2 (t + 1)).condExp (m := ℱ t) one_le_two)).integrable_sq
  have h1 : σ ^ 2 * μ.real A ≤
      ∫ ω in A, (W (t + 1) ω - μ[W (t + 1) | ℱ t] ω) ^ 2 ∂μ := by
    rw [← setIntegral_condExp (ℱ.le t) hcv_int hA]
    have hle : ∫ _ in A, σ ^ 2 ∂μ ≤
        ∫ ω in A, μ[fun ω' ↦ (W (t + 1) ω' - μ[W (t + 1) | ℱ t] ω') ^ 2 | ℱ t] ω ∂μ := by
      refine setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ne_top μ _))
        integrable_condExp.integrableOn ?_
      filter_upwards [ae_restrict_of_ae (hvar t), ae_restrict_mem (ℱ.le t A hA)] with ω hω hmem
      exact hω (hA_sub hmem)
    simpa only [setIntegral_const, smul_eq_mul, mul_comm] using hle
  exact h1.trans
    (setIntegral_sq_sub_ge_condVar (hWL2 (t + 1)) (hWL2 t) hA (hW.stronglyMeasurable t))

/-- **Natural-number horizon specialization of the supermartingale hitting-time tail bound**:
for any `N : ℕ` with `4 * B ^ 2 / (3 * σ ^ 2) < (N : ℝ)`,
`μ.real {ω | (N : WithTop ℕ) < τ ω} ≤ 4 * k / (σ * Real.sqrt N)`. -/
theorem measureReal_stoppingTime_gt_nat_le
    (hW : Supermartingale W ℱ μ) (hW0 : ∀ t, 0 ≤ᵐ[μ] W t) (hWL2 : ∀ t, MemLp (W t) 2 μ)
    (hτ : IsStoppingTime ℱ τ) {k B σ : ℝ} (hk : 0 ≤ k) (hσ : 0 < σ)
    (hinit : W 0 =ᵐ[μ] fun _ ↦ k)
    (hinc : ∀ t, ∀ᵐ ω ∂μ, W (t + 1) ω - W t ω ≤ B)
    (hvar : ∀ t : ℕ, ∀ A : Set Ω, MeasurableSet[ℱ t] A →
      A ⊆ {ω | (t : WithTop ℕ) < τ ω} →
      σ ^ 2 * μ.real A ≤ ∫ ω in A, (W (t + 1) ω - W t ω) ^ 2 ∂μ)
    {N : ℕ} (hN : 4 * B ^ 2 / (3 * σ ^ 2) < (N : ℝ)) :
    μ.real {ω | (N : WithTop ℕ) < τ ω} ≤ 4 * k / (σ * Real.sqrt N) := by
  simpa only [Nat.floor_natCast] using
    hW.measureReal_stoppingTime_gt_le_of_setIntegral_sq_diff hW0 hWL2 hτ hk hσ hinit hinc
      hvar hN

end HittingTimeTail

end Supermartingale

end MeasureTheory
