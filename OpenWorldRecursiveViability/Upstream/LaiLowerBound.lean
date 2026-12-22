/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Statistics/Sequential/LaiLowerBound.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import Mathlib.Probability.Martingale.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Conditional Lebesgue Expectation Extensions, Conditional Doob Inequalities, and Lai's Lower Bound

This module develops three reusable components for sequential change-point detection and
martingale analysis, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Conditional Lebesgue expectation (`MeasureTheory.condLExp`) extensions**: pull-out property for
   sub-`σ`-algebra measurable multipliers
   (`PaperLib.MeasureTheory.condLExp_mul_of_measurable_left`), indicator pull-out, tower identity
   (`PaperLib.MeasureTheory.condLExp_condLExp`), monotone convergence
   (`PaperLib.MeasureTheory.condLExp_iSup`), essential-supremum characterization
   (`PaperLib.MeasureTheory.essSup_condLExp_le_iff`), conditional Markov inequality, and bridge to
   Bochner conditional expectation (`PaperLib.MeasureTheory.condLExp_ofReal_ae_eq_ofReal_condExp`).
2. **Conditional Doob maximal inequalities**: restriction of discrete submartingales to initial
   `σ`-algebra events (`PaperLib.MeasureTheory.Submartingale.restrict_measure`), square
   submartingales of `L²` martingales (`PaperLib.MeasureTheory.Martingale.sq_submartingale`),
   conditional Doob `L¹` and `L²` maximal inequalities on `ℱ 0`, and orthogonal-increment
   second-moment bounds.
3. **Lai's (1998) minimax Lorden delay lower bound**: the extended-nonnegative conditional Lorden
   delay `PaperLib.ProbabilityTheory.lordenDelay`, its monotonicity and set-integral interface, and
   Lai's asymptotic lower bound `PaperLib.ProbabilityTheory.lai_lorden_delay_lower_bound`
   (`log γ / I` to first asymptotic order).

## Main definitions

* `PaperLib.ProbabilityTheory.lordenDelay`: Lorden's minimax worst-case conditional expected
  detection delay in `ℝ≥0∞`.

## Main results

* `PaperLib.MeasureTheory.condLExp_mul_of_measurable_left`,
  `PaperLib.MeasureTheory.condLExp_indicator_mul`, `PaperLib.MeasureTheory.condLExp_condLExp`,
  `PaperLib.MeasureTheory.condLExp_iSup`, `PaperLib.MeasureTheory.ae_condLExp_le_iff`,
  `PaperLib.MeasureTheory.essSup_condLExp_le_iff`, `PaperLib.MeasureTheory.le_essSup_condLExp`,
  `PaperLib.MeasureTheory.mul_condLExp_indicator_le`,
  `PaperLib.MeasureTheory.condLExp_ofReal_ae_eq_ofReal_condExp`.
* `PaperLib.MeasureTheory.Submartingale.restrict_measure`,
  `PaperLib.MeasureTheory.Martingale.condExp_sq_eq_add_condExp_sub_sq`,
  `PaperLib.MeasureTheory.Martingale.sq_submartingale`,
  `PaperLib.MeasureTheory.Submartingale.ae_condExp_partialSups_ge_le`,
  `PaperLib.MeasureTheory.Martingale.ae_condExp_partialSups_sq_ge_le`,
  `PaperLib.MeasureTheory.Martingale.condExp_sq_le_mul_of_condExp_sub_sq_le`.
* `PaperLib.ProbabilityTheory.lordenDelay_def`,
  `PaperLib.ProbabilityTheory.essSup_condLExp_le_lordenDelay`,
  `PaperLib.ProbabilityTheory.lordenDelay_le_iff`,
  `PaperLib.ProbabilityTheory.lordenDelay_mono`,
  `PaperLib.ProbabilityTheory.setLIntegral_sub_le_lordenDelay_mul`,
  `PaperLib.ProbabilityTheory.lordenDelay_zero_measure`,
  `PaperLib.ProbabilityTheory.lai_lorden_delay_lower_bound`.

## References

* T. L. Lai, *Information bounds and quick detection of parameter changes in stochastic systems*,
  IEEE Trans. Inform. Theory **44** (1998), no. 7, 2917–2929, doi:10.1109/18.737522.
* G. Lorden, *Procedures for reacting to a change in distribution*, Ann. Math. Statist. **42**
  (1971), no. 6, 1897–1908, doi:10.1214/aoms/1177693055.
* A. Tartakovsky, I. Nikiforov, and M. Basseville, *Sequential Analysis: Hypothesis Testing and
  Changepoint Detection*, Chapman & Hall/CRC, 2014, doi:10.1201/b17279, ISBN 978-0-429-15234-4.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.

## Tags

conditional Lebesgue expectation, Doob maximal inequality, martingale, change-point detection,
Lorden delay, Lai lower bound
-/


open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Conditional Lebesgue expectation extensions -/

namespace PaperLib.MeasureTheory

section CondLExpExtensions

private lemma measurable_indicator_const {Ω : Type*} {m : MeasurableSpace Ω} {s : Set Ω}
    (hs : MeasurableSet[m] s) (c : ℝ≥0∞) :
    Measurable[m] (s.indicator fun _ ↦ c) := by
  let _ : MeasurableSpace Ω := m
  exact measurable_const.indicator hs

private lemma setLIntegral_simpleFunc_mul {Ω : Type*} {mΩ₀ mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ₀] Ω} (hm : mΩ ≤ mΩ₀)
    {s : Set Ω} (φ : @SimpleFunc Ω mΩ ℝ≥0∞) {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) :
    ∫⁻ ω in s, φ ω * f ω ∂P = ∑ r ∈ φ.range, r * ∫⁻ ω in s ∩ φ ⁻¹' {r}, f ω ∂P := by
  have hdecomp : (fun ω ↦ φ ω * f ω) =
      fun ω ↦ ∑ r ∈ φ.range, (φ ⁻¹' {r}).indicator (fun ω' ↦ r * f ω') ω := by
    ext ω
    rw [Finset.sum_eq_single (φ ω)
      (fun r _ hr ↦ Set.indicator_of_notMem (by simp [hr.symm]) _)]
    · simp
    · intro hmem; exact absurd (φ.mem_range_self ω) hmem
  simp_rw [hdecomp]
  have h_aem (r : ℝ≥0∞) :
      AEMeasurable (fun ω ↦ (φ ⁻¹' {r}).indicator (fun ω' ↦ r * f ω') ω) (P.restrict s) := by
    refine (((measurable_const (a := r)).mul hf.measurable_mk).indicator
      (hm _ (φ.measurableSet_preimage {r}))).aemeasurable.congr ?_
    filter_upwards [ae_restrict_of_ae hf.ae_eq_mk] with ω hω
    by_cases hmem : ω ∈ φ ⁻¹' {r} <;> simp [hmem, hω]
  rw [lintegral_finsetSum' _ fun r _ ↦ h_aem r]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hA : MeasurableSet[mΩ] (φ ⁻¹' {r}) := φ.measurableSet_preimage {r}
  rw [setLIntegral_indicator (hm _ hA), Set.inter_comm (φ ⁻¹' {r}) s]
  exact lintegral_const_mul'' r hf.restrict

variable {Ω : Type*} {mΩ₀ mΩ m₁ m₂ : MeasurableSpace Ω} {P : Measure[mΩ₀] Ω}

/-- Pull-out property for conditional Lebesgue expectation: an `mΩ`-measurable nonnegative
multiplier factors out `P`-almost everywhere. -/
theorem condLExp_mul_of_measurable_left (hm : mΩ ≤ mΩ₀) [SigmaFinite (P.trim hm)]
    {g X : Ω → ℝ≥0∞} (hg : Measurable[mΩ] g) (hX : AEMeasurable X P) :
    P⁻[fun ω ↦ g ω * X ω | mΩ] =ᵐ[P] fun ω ↦ g ω * P⁻[X | mΩ] ω := by
  refine (ae_eq_condLExp hm P _ (hg.mul (measurable_condLExp mΩ P X)) fun s hs ↦ ?_).symm
  -- Step 1: Approximate `g` from below by `mΩ`-measurable simple functions `gm n`.
  let gm : ℕ → @SimpleFunc Ω mΩ ℝ≥0∞ := @SimpleFunc.eapprox Ω mΩ g
  have hmono_e : Monotone gm := @SimpleFunc.monotone_eapprox Ω mΩ g
  have hgm_meas (n : ℕ) : Measurable[mΩ₀] (fun ω ↦ gm n ω) :=
    (gm n).measurable.mono hm le_rfl
  have hsup_lhs : (fun ω ↦ g ω * P⁻[X | mΩ] ω) = ⨆ n, fun ω ↦ gm n ω * P⁻[X | mΩ] ω := by
    ext ω; simp only [iSup_apply, ← ENNReal.iSup_mul]
    rw [@SimpleFunc.iSup_eapprox_apply Ω mΩ g hg ω]
  have hsup_rhs : (fun ω ↦ g ω * X ω) = ⨆ n, fun ω ↦ gm n ω * X ω := by
    ext ω; simp only [iSup_apply, ← ENNReal.iSup_mul]
    rw [@SimpleFunc.iSup_eapprox_apply Ω mΩ g hg ω]
  -- Step 2: Match set integrals on `s ∈ mΩ` for each simple approximant `gm n`.
  have heq_n (n : ℕ) :
      ∫⁻ ω in s, gm n ω * P⁻[X | mΩ] ω ∂P = ∫⁻ ω in s, gm n ω * X ω ∂P := by
    rw [setLIntegral_simpleFunc_mul hm (gm n) (measurable_condLExp' mΩ P X).aemeasurable,
      setLIntegral_simpleFunc_mul hm (gm n) hX]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [setLIntegral_condLExp hm P X (hs.inter ((gm n).measurableSet_preimage {r}))]
  -- Step 3: Pass to the limit by monotone convergence on `P.restrict s`.
  simp only [Pi.mul_apply]
  have hsup_lhs' : (fun ω ↦ g ω * P⁻[X | mΩ] ω) = fun ω ↦ ⨆ n, gm n ω * P⁻[X | mΩ] ω := by
    rw [hsup_lhs]; ext ω; simp
  have hsup_rhs' : (fun ω ↦ g ω * X ω) = fun ω ↦ ⨆ n, gm n ω * X ω := by
    rw [hsup_rhs]; ext ω; simp
  have hae_lhs (n : ℕ) : AEMeasurable (fun ω ↦ gm n ω * P⁻[X | mΩ] ω) (P.restrict s) :=
    ((hgm_meas n).aemeasurable.mul (measurable_condLExp' mΩ P X).aemeasurable).restrict
  have hae_rhs (n : ℕ) : AEMeasurable (fun ω ↦ gm n ω * X ω) (P.restrict s) :=
    ((hgm_meas n).aemeasurable.mul hX).restrict
  have h_iSup_lhs : ∫⁻ ω in s, ⨆ n, gm n ω * P⁻[X | mΩ] ω ∂P =
      ⨆ n, ∫⁻ ω in s, gm n ω * P⁻[X | mΩ] ω ∂P :=
    lintegral_iSup' hae_lhs (ae_of_all _ fun ω i j hij ↦ by dsimp only; gcongr; exact hmono_e hij ω)
  have h_iSup_rhs : ∫⁻ ω in s, ⨆ n, gm n ω * X ω ∂P = ⨆ n, ∫⁻ ω in s, gm n ω * X ω ∂P :=
    lintegral_iSup' hae_rhs (ae_of_all _ fun ω i j hij ↦ by dsimp only; gcongr; exact hmono_e hij ω)
  rw [hsup_lhs', hsup_rhs', h_iSup_lhs, h_iSup_rhs]
  exact iSup_congr heq_n

/-- Indicator pull-out for conditional Lebesgue expectation over an `mΩ`-measurable event. -/
theorem condLExp_indicator_mul (hm : mΩ ≤ mΩ₀) [SigmaFinite (P.trim hm)]
    {s : Set Ω} (hs : MeasurableSet[mΩ] s) {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) :
    P⁻[s.indicator X | mΩ] =ᵐ[P] s.indicator P⁻[X | mΩ] := by
  have h1 : s.indicator X = fun ω ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω * X ω := by
    ext ω; by_cases hω : ω ∈ s <;> simp [hω]
  have h2 : s.indicator P⁻[X | mΩ] =
      fun ω ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω * P⁻[X | mΩ] ω := by
    ext ω; by_cases hω : ω ∈ s <;> simp [hω]
  rw [h1, h2]
  exact condLExp_mul_of_measurable_left hm (measurable_indicator_const hs 1) hX

/-- Tower property for conditional Lebesgue expectation. -/
theorem condLExp_condLExp (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ mΩ₀)
    [SigmaFinite (P.trim hm₂)] [SigmaFinite (P.trim (hm₁₂.trans hm₂))]
    (X : Ω → ℝ≥0∞) :
    P⁻[P⁻[X | m₂] | m₁] =ᵐ[P] P⁻[X | m₁] := by
  refine ae_eq_condLExp (hm₁₂.trans hm₂) P X (measurable_condLExp m₁ P P⁻[X | m₂])
    fun s hs ↦ ?_
  rw [setLIntegral_condLExp (hm₁₂.trans hm₂) P P⁻[X | m₂] hs,
    setLIntegral_condLExp hm₂ P X (hm₁₂ _ hs)]

/-- Monotone convergence theorem for conditional Lebesgue expectation. -/
theorem condLExp_iSup (hm : mΩ ≤ mΩ₀) [SigmaFinite (P.trim hm)]
    {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) P) (hmono : Monotone f) :
    P⁻[⨆ n, f n | mΩ] =ᵐ[P] ⨆ n, P⁻[f n | mΩ] := by
  have h_eq : (⨆ n, P⁻[f n | mΩ]) = fun ω ↦ ⨆ n, P⁻[f n | mΩ] ω := by
    ext ω; simp
  have hm_sup : Measurable[mΩ] (⨆ n, P⁻[f n | mΩ]) := by
    rw [h_eq]
    let _ : MeasurableSpace Ω := mΩ
    exact Measurable.iSup fun n ↦ measurable_condLExp mΩ P (f n)
  have hle_ae : ∀ᵐ ω ∂P, ∀ i j : ℕ, i ≤ j → P⁻[f i | mΩ] ω ≤ P⁻[f j | mΩ] ω := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i ≤ j
    · filter_upwards [condLExp_mono (ae_of_all P fun ω ↦ hmono hij ω)] with ω hω _
      exact hω
    · exact ae_of_all P fun _ h ↦ absurd h hij
  have hmono_ae : ∀ᵐ ω ∂P, Monotone (fun n ↦ P⁻[f n | mΩ] ω) := by
    filter_upwards [hle_ae] with ω hω i j hij using hω i j hij
  refine (ae_eq_condLExp hm P (⨆ n, f n) hm_sup fun s hs ↦ ?_).symm
  have hf_eq : (⨆ n, f n) = fun ω ↦ ⨆ n, f n ω := by ext ω; simp
  calc ∫⁻ ω in s, (⨆ n, P⁻[f n | mΩ]) ω ∂P
      = ∫⁻ ω in s, ⨆ n, P⁻[f n | mΩ] ω ∂P := by rw [h_eq]
    _ = ⨆ n, ∫⁻ ω in s, P⁻[f n | mΩ] ω ∂P :=
          lintegral_iSup' (fun n ↦ (measurable_condLExp' mΩ P (f n)).aemeasurable.restrict)
            (ae_restrict_of_ae hmono_ae)
    _ = ⨆ n, ∫⁻ ω in s, f n ω ∂P :=
          iSup_congr fun n ↦ setLIntegral_condLExp hm P (f n) hs
    _ = ∫⁻ ω in s, ⨆ n, f n ω ∂P :=
          (lintegral_iSup' (fun n ↦ (hf n).restrict)
            (ae_restrict_of_ae (ae_of_all P fun ω i j hij ↦ hmono hij ω))).symm
    _ = ∫⁻ ω in s, (⨆ n, f n) ω ∂P := by rw [hf_eq]

/-- Almost-everywhere upper bound characterization of `condLExp`: `P⁻[X | mΩ] ≤ᵐ[P] C` iff
`∫⁻ ω in s, X ω ∂P ≤ C * P s` for all `mΩ`-measurable sets `s`. -/
theorem ae_condLExp_le_iff (hm : mΩ ≤ mΩ₀) [SigmaFinite (P.trim hm)]
    {X : Ω → ℝ≥0∞} {C : ℝ≥0∞} :
    P⁻[X | mΩ] ≤ᵐ[P] (fun _ ↦ C) ↔ ∀ s, MeasurableSet[mΩ] s → ∫⁻ ω in s, X ω ∂P ≤ C * P s := by
  constructor
  · intro hle s hs
    rw [← setLIntegral_condLExp hm P X hs]
    calc ∫⁻ ω in s, P⁻[X | mΩ] ω ∂P
        ≤ ∫⁻ _ in s, C ∂P := setLIntegral_mono_ae' (hm _ hs) (hle.mono fun _ hω _ ↦ hω)
      _ = C * P s := by rw [setLIntegral_const]
  · intro hset
    refine ae_le_of_ae_le_trim (ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (measurable_condLExp mΩ P X) fun s hs _ ↦ ?_)
    rw [setLIntegral_condLExp_trim hm P X hs]
    calc ∫⁻ ω in s, X ω ∂P
        ≤ C * P s := hset s hs
      _ = ∫⁻ _ in s, C ∂(P.trim hm) := by
          rw [setLIntegral_const, trim_measurableSet_eq hm hs]

/-- Essential-supremum characterization of `condLExp`: `essSup P⁻[X | mΩ] P ≤ C` iff
`∫⁻ ω in s, X ω ∂P ≤ C * P s` for all `mΩ`-measurable sets `s`. -/
theorem essSup_condLExp_le_iff (hm : mΩ ≤ mΩ₀) [SigmaFinite (P.trim hm)]
    {X : Ω → ℝ≥0∞} {C : ℝ≥0∞} :
    essSup P⁻[X | mΩ] P ≤ C ↔ ∀ s, MeasurableSet[mΩ] s → ∫⁻ ω in s, X ω ∂P ≤ C * P s := by
  rw [← ae_condLExp_le_iff hm]
  exact ⟨fun h ↦ (ENNReal.ae_le_essSup _).mono fun _ hω ↦ hω.trans h,
    fun h ↦ essSup_le_of_ae_le C h⟩

/-- On any `mΩ`-measurable event `s`, `∫⁻ ω in s, X ω ∂P ≤ essSup P⁻[X | mΩ] P * P s`. -/
theorem le_essSup_condLExp (hm : mΩ ≤ mΩ₀) [SigmaFinite (P.trim hm)]
    (X : Ω → ℝ≥0∞) {s : Set Ω} (hs : MeasurableSet[mΩ] s) :
    ∫⁻ ω in s, X ω ∂P ≤ essSup P⁻[X | mΩ] P * P s :=
  (essSup_condLExp_le_iff hm).mp le_rfl s hs

/-- Conditional Markov inequality for conditional Lebesgue expectation. -/
theorem mul_condLExp_indicator_le (m : MeasurableSpace Ω) (P : Measure[mΩ₀] Ω)
    {X : Ω → ℝ≥0∞} (c : ℝ≥0∞) :
    (fun ω ↦ c * P⁻[{ω' | c ≤ X ω'}.indicator 1 | m] ω) ≤ᵐ[P] P⁻[X | m] := by
  by_cases hm : m ≤ mΩ₀
  · by_cases hσ : SigmaFinite (P.trim hm)
    · have hsmul : (fun ω ↦ c * P⁻[{ω' | c ≤ X ω'}.indicator 1 | m] ω) ≤ᵐ[P]
          P⁻[fun ω ↦ c * {ω' | c ≤ X ω'}.indicator 1 ω | m] :=
        condLExp_smul_le ({ω' | c ≤ X ω'}.indicator 1)
      refine hsmul.trans (condLExp_mono (ae_of_all P fun ω ↦ ?_))
      by_cases hω : c ≤ X ω <;> simp [hω]
    · filter_upwards with ω; simp [condLExp_of_not_sigmaFinite hm hσ]
  · filter_upwards with ω; simp [condLExp_of_not_le hm]

/-- Bridge between conditional Lebesgue expectation `condLExp` and Bochner conditional expectation
`condExp` for a.e.-nonnegative integrable real-valued functions. -/
theorem condLExp_ofReal_ae_eq_ofReal_condExp (hm : mΩ ≤ mΩ₀) [SigmaFinite (P.trim hm)]
    {f : Ω → ℝ} (hf_nn : 0 ≤ᵐ[P] f) (hf_int : Integrable f P) :
    P⁻[fun ω ↦ ENNReal.ofReal (f ω) | mΩ] =ᵐ[P] fun ω ↦ ENNReal.ofReal (P[f | mΩ] ω) := by
  have hm_rhs : Measurable[mΩ] (fun ω ↦ ENNReal.ofReal (P[f | mΩ] ω)) := by
    let _ : MeasurableSpace Ω := mΩ
    exact (stronglyMeasurable_condExp (m := mΩ) (μ := P) (f := f)).measurable.ennreal_ofReal
  refine (ae_eq_condLExp hm P _ hm_rhs fun s hs ↦ ?_).symm
  have hcond_nn : 0 ≤ᵐ[P] P[f | mΩ] := condExp_nonneg hf_nn
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
      (ae_restrict_of_ae hcond_nn),
    setIntegral_condExp hm hf_int hs,
    ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_restrict_of_ae hf_nn)]

end CondLExpExtensions

/-! ### Conditional Doob maximal inequalities -/

section ConditionalDoob

variable {Ω : Type*} {mΩ₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ₀}

/-- Restricting a discrete-time submartingale to an `ℱ 0`-measurable event yields a submartingale
under the restricted measure. -/
theorem Submartingale.restrict_measure [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ}
    (hf : Submartingale f ℱ μ) {E : Set Ω} (hE : MeasurableSet[ℱ 0] E) :
    Submartingale f ℱ (μ.restrict E) := by
  refine submartingale_of_setIntegral_le hf.stronglyAdapted
    (fun i ↦ (hf.integrable i).integrableOn) fun i j hij s hs ↦ ?_
  have hEi : MeasurableSet[ℱ i] E := ℱ.mono (Nat.zero_le i) E hE
  have hsE : MeasurableSet[ℱ i] (s ∩ E) := hs.inter hEi
  rw [Measure.restrict_restrict (ℱ.le i s hs)]
  exact hf.setIntegral_le hij hsE

/-- Conditional orthogonal-increment decomposition of the square of an `L²` martingale:
`μ[M t ^ 2 | ℱ s] =ᵐ[μ] M s ^ 2 + μ[(M t - M s) ^ 2 | ℱ s]` whenever `s ≤ t`. -/
theorem Martingale.condExp_sq_eq_add_condExp_sub_sq [SigmaFiniteFiltration μ ℱ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (hLp : ∀ k, MemLp (M k) 2 μ) {s t : ℕ} (hst : s ≤ t) :
    μ[fun ω ↦ M t ω ^ 2 | ℱ s] =ᵐ[μ]
      fun ω ↦ M s ω ^ 2 + μ[fun ω' ↦ (M t ω' - M s ω') ^ 2 | ℱ s] ω := by
  have hMs2 : Integrable (fun ω ↦ M s ω ^ 2) μ := (hLp s).integrable_sq
  have hdiff_Lp : MemLp (fun ω ↦ M t ω - M s ω) 2 μ := (hLp t).sub (hLp s)
  have hdiff2 : Integrable (fun ω ↦ (M t ω - M s ω) ^ 2) μ := hdiff_Lp.integrable_sq
  have hcross_int : Integrable (fun ω ↦ 2 * M s ω * (M t ω - M s ω)) μ :=
    ((hLp s).const_mul 2).integrable_mul hdiff_Lp
  have hdec : (fun ω ↦ M t ω ^ 2) =
      ((fun ω ↦ M s ω ^ 2) + fun ω ↦ 2 * M s ω * (M t ω - M s ω)) +
        fun ω ↦ (M t ω - M s ω) ^ 2 := by
    ext ω; simp only [Pi.add_apply]; ring
  have hcross_cond : μ[fun ω ↦ 2 * M s ω * (M t ω - M s ω) | ℱ s] =ᵐ[μ] 0 := by
    have hmul_eq : (fun ω ↦ 2 * M s ω * (M t ω - M s ω)) =
        (fun ω ↦ 2 * M s ω) * (fun ω ↦ M t ω - M s ω) := rfl
    have hpull := condExp_mul_of_stronglyMeasurable_left
      ((hM.stronglyAdapted s).const_mul 2) hcross_int ((hM.integrable t).sub (hM.integrable s))
    have hdiff_zero : μ[fun ω ↦ M t ω - M s ω | ℱ s] =ᵐ[μ] 0 := by
      have hsub := condExp_sub (hM.integrable t) (hM.integrable s) (ℱ s)
      have hself : μ[M s | ℱ s] = M s :=
        condExp_of_stronglyMeasurable (ℱ.le s) (hM.stronglyAdapted s) (hM.integrable s)
      filter_upwards [hsub, hM.condExp_ae_eq hst] with ω h1 h2
      change μ[M t - M s | ℱ s] ω = 0
      rw [h1]; simp [h2, hself]
    filter_upwards [hpull, hdiff_zero] with ω h1 h2
    simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [hmul_eq]
    rw [h1, h2, mul_zero]
  have hMs2_cond : μ[fun ω ↦ M s ω ^ 2 | ℱ s] =ᵐ[μ] fun ω ↦ M s ω ^ 2 := by
    have h := condExp_of_stronglyMeasurable (ℱ.le s) ((hM.stronglyAdapted s).pow 2) hMs2
    exact EventuallyEq.of_eq h
  rw [hdec]
  have hadd1 := condExp_add (hMs2.add hcross_int) hdiff2 (ℱ s)
  have hadd2 := condExp_add hMs2 hcross_int (ℱ s)
  filter_upwards [hadd1, hadd2, hMs2_cond, hcross_cond] with ω ha1 ha2 hs2 hcr
  simp only [Pi.add_apply, Pi.zero_apply] at ha1 ha2 hs2 hcr ⊢
  rw [ha1, ha2, hs2, hcr, add_zero]

/-- The square of an `L²` real martingale is a submartingale. -/
theorem Martingale.sq_submartingale [SigmaFiniteFiltration μ ℱ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (hLp : ∀ k, MemLp (M k) 2 μ) :
    Submartingale (fun k ω ↦ M k ω ^ 2) ℱ μ := by
  refine ⟨fun k ↦ (hM.stronglyAdapted k).pow 2, fun s t hst ↦ ?_, fun k ↦ (hLp k).integrable_sq⟩
  have hnn : 0 ≤ᵐ[μ] μ[fun ω ↦ (M t ω - M s ω) ^ 2 | ℱ s] :=
    condExp_nonneg (ae_of_all μ fun _ ↦ sq_nonneg _)
  filter_upwards [Martingale.condExp_sq_eq_add_condExp_sub_sq hM hLp hst, hnn] with ω heq h0
  simp only [Pi.zero_apply] at h0
  linarith

/-- **Conditional Doob `L¹` maximal inequality** on `ℱ 0`: for a nonnegative submartingale `Z`,
`ε • μ[{ε ≤ partialSups Z n}.indicator 1 | ℱ 0] ≤ᵐ[μ] μ[Z n | ℱ 0]`. -/
theorem Submartingale.ae_condExp_partialSups_ge_le [IsFiniteMeasure μ] {Z : ℕ → Ω → ℝ}
    (hZ : Submartingale Z ℱ μ) (hnonneg : 0 ≤ Z) (ε : ℝ≥0) (n : ℕ) :
    (fun ω ↦ (ε : ℝ) * μ[{ω' | (ε : ℝ) ≤ partialSups Z n ω'}.indicator 1 | ℱ 0] ω) ≤ᵐ[μ]
      μ[Z n | ℱ 0] := by
  let A : Set Ω := {ω | (ε : ℝ) ≤ partialSups Z n ω}
  have hA_meas : MeasurableSet A := by
    have hsup_meas : Measurable (partialSups Z n) := by
      have heq : partialSups Z n = (Finset.Iic n).sup' Finset.nonempty_Iic Z := rfl
      rw [heq]
      exact Finset.measurable_sup' Finset.nonempty_Iic fun k _ ↦
        (hZ.stronglyMeasurable k).measurable.le (ℱ.le k)
    exact measurableSet_le measurable_const hsup_meas
  have hA_int : Integrable (A.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hA_meas
  refine ae_le_of_ae_le_trim (ae_le_of_forall_setIntegral_le
    ((integrable_condExp.const_mul (ε : ℝ)).trim (ℱ.le 0) (stronglyMeasurable_condExp.const_mul _))
    (integrable_condExp.trim (ℱ.le 0) stronglyMeasurable_condExp)
    fun E hE _ ↦ ?_)
  have hZ_rest : Submartingale Z ℱ (μ.restrict E) := Submartingale.restrict_measure hZ hE
  have hmax := maximal_ineq hZ_rest hnonneg (ε := ε) n
  have hsup_eq : ∀ ω, (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ Z k ω) =
      partialSups Z n ω := fun ω ↦ by
    rw [Pi.partialSups_apply, partialSups_apply]
    refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_) (Finset.sup'_le _ _ fun k hk ↦ ?_)
    · exact Finset.le_sup' (fun i ↦ Z i ω)
        (Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    · exact Finset.le_sup' (fun i ↦ Z i ω)
        (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp hk)))
  simp_rw [hsup_eq] at hmax
  have hleft_eq : (ε : ℝ≥0∞) * (μ.restrict E) A =
      ENNReal.ofReal (∫ ω in E, (ε : ℝ) * μ[A.indicator 1 | ℱ 0] ω ∂(μ.trim (ℱ.le 0))) := by
    rw [← setIntegral_trim (ℱ.le 0) (stronglyMeasurable_condExp.const_mul _) hE,
      integral_const_mul, setIntegral_condExp (ℱ.le 0) hA_int hE,
      setIntegral_indicator hA_meas]
    simp only [Pi.one_apply, integral_const, smul_eq_mul, mul_one, measureReal_def,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    rw [ENNReal.ofReal_mul ε.coe_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _),
      Measure.restrict_apply hA_meas, Set.inter_comm A E, ENNReal.coe_nnreal_eq]
  have hright_le : ENNReal.ofReal (∫ ω in A, Z n ω ∂(μ.restrict E)) ≤
      ENNReal.ofReal (∫ ω in E, μ[Z n | ℱ 0] ω ∂(μ.trim (ℱ.le 0))) := by
    rw [← setIntegral_trim (ℱ.le 0) stronglyMeasurable_condExp hE,
      setIntegral_condExp (ℱ.le 0) (hZ.integrable n) hE]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Measure.restrict_restrict hA_meas]
    exact setIntegral_mono_set (hZ.integrable n).integrableOn
      (ae_of_all (μ.restrict E) fun ω ↦ hnonneg n ω) Set.inter_subset_right.eventuallySubset
  have hnn_int : 0 ≤ ∫ ω in E, μ[Z n | ℱ 0] ω ∂(μ.trim (ℱ.le 0)) := by
    rw [← setIntegral_trim (ℱ.le 0) stronglyMeasurable_condExp hE,
      setIntegral_condExp (ℱ.le 0) (hZ.integrable n) hE]
    exact setIntegral_nonneg (ℱ.le 0 E hE) fun ω _ ↦ hnonneg n ω
  exact (ENNReal.ofReal_le_ofReal_iff hnn_int).mp (hleft_eq ▸ hmax.trans hright_le)

/-- **Conditional Doob `L²` maximal inequality** on `ℱ 0` for a square-integrable martingale. -/
theorem Martingale.ae_condExp_partialSups_sq_ge_le [IsFiniteMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (hLp : ∀ k, MemLp (M k) 2 μ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    μ[{ω' | r ≤ partialSups (fun k ω ↦ |M k ω|) n ω'}.indicator 1 | ℱ 0] ≤ᵐ[μ]
      fun ω ↦ μ[fun ω' ↦ M n ω' ^ 2 | ℱ 0] ω / r ^ 2 := by
  let Z : ℕ → Ω → ℝ := fun k ω ↦ M k ω ^ 2
  have hZ : Submartingale Z ℱ μ := Martingale.sq_submartingale hM hLp
  have hnn : 0 ≤ Z := fun k ω ↦ sq_nonneg (M k ω)
  let r0 : ℝ≥0 := ⟨r ^ 2, sq_nonneg r⟩
  have hdoob := Submartingale.ae_condExp_partialSups_ge_le hZ hnn r0 n
  have hset_eq : {ω' | r ≤ partialSups (fun k ω ↦ |M k ω|) n ω'} =
      {ω' | (r0 : ℝ) ≤ partialSups Z n ω'} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [Pi.partialSups_apply, Pi.partialSups_apply, partialSups_apply, partialSups_apply,
      Finset.le_sup'_iff, Finset.le_sup'_iff]
    constructor
    · rintro ⟨k, hk, hkr⟩
      refine ⟨k, hk, ?_⟩
      change r ^ 2 ≤ M k ω ^ 2
      have := pow_le_pow_left₀ hr.le hkr 2
      rwa [sq_abs] at this
    · rintro ⟨k, hk, hkr⟩
      refine ⟨k, hk, ?_⟩
      change r ^ 2 ≤ M k ω ^ 2 at hkr
      nlinarith [abs_nonneg (M k ω), sq_abs (M k ω)]
  rw [hset_eq]
  have hr2_pos : (0 : ℝ) < r ^ 2 := sq_pos_of_pos hr
  filter_upwards [hdoob] with ω hω
  exact (le_div_iff₀' hr2_pos).mpr hω

/-- Conditional second-moment bound for an `L²` martingale starting at `0` with bounded
conditional squared increments `μ[(M (k + 1) - M k)^2 | ℱ k] ≤ᵐ[μ] V`. -/
theorem Martingale.condExp_sq_le_mul_of_condExp_sub_sq_le [IsFiniteMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (hM0 : M 0 = 0) (hLp : ∀ k, MemLp (M k) 2 μ) {V : ℝ}
    (hinc : ∀ k, μ[fun ω ↦ (M (k + 1) ω - M k ω) ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ V) (n : ℕ) :
    μ[fun ω ↦ M n ω ^ 2 | ℱ 0] ≤ᵐ[μ] fun _ ↦ (n : ℝ) * V := by
  induction n with
  | zero =>
    have h0 : (fun ω ↦ M 0 ω ^ 2) = 0 := by ext ω; simp [hM0]
    rw [h0, condExp_zero]
    exact Eventually.of_forall fun _ ↦ by simp
  | succ n ih =>
    have htower : μ[fun ω ↦ M (n + 1) ω ^ 2 | ℱ 0] =ᵐ[μ]
        μ[μ[fun ω ↦ M (n + 1) ω ^ 2 | ℱ n] | ℱ 0] :=
      (Filtration.condExp_condExp (fun ω ↦ M (n + 1) ω ^ 2) ℱ (Nat.zero_le n)).symm
    have hstep := Martingale.condExp_sq_eq_add_condExp_sub_sq hM hLp (Nat.le_succ n)
    have hle_n : μ[fun ω ↦ M (n + 1) ω ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦ M n ω ^ 2 + V := by
      filter_upwards [hstep, hinc n] with ω heq hV
      change μ[fun ω' ↦ M (n + 1) ω' ^ 2 | ℱ n] ω ≤ M n ω ^ 2 + V
      linarith
    have hmono := condExp_mono integrable_condExp
      ((hLp n).integrable_sq.add (integrable_const V)) hle_n (m := ℱ 0)
    have hadd := condExp_add (hLp n).integrable_sq (integrable_const V) (ℱ 0)
    rw [condExp_const (ℱ.le 0)] at hadd
    filter_upwards [htower, hmono, hadd, ih] with ω ht hm ha hi
    rw [ht]
    calc μ[μ[fun ω' ↦ M (n + 1) ω' ^ 2 | ℱ n] | ℱ 0] ω
        ≤ μ[fun ω' ↦ M n ω' ^ 2 + V | ℱ 0] ω := hm
      _ = μ[fun ω' ↦ M n ω' ^ 2 | ℱ 0] ω + V := ha
      _ ≤ (n : ℝ) * V + V := add_le_add hi le_rfl
      _ = ((n + 1 : ℕ) : ℝ) * V := by push_cast; ring

end ConditionalDoob

end PaperLib.MeasureTheory

/-! ### Lai's (1998) Lorden delay lower bound -/

namespace PaperLib.ProbabilityTheory

open PaperLib.MeasureTheory

section LaiLowerBound

variable {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}

/-- Lorden's minimax worst-case conditional expected detection delay in `ℝ≥0∞`:
`sup_{ν ≥ 1} ess sup_{P_ν} E_{ν}[(T - ν + 1)^+ | ℱ_{ν - 1}]`, evaluated using conditional
Lebesgue expectation `condLExp` so infinite stopping times are never zero-totalized. -/
noncomputable def lordenDelay (ℱ : Filtration ℕ mΩ₀) (Pν : ℕ → Measure Ω)
    (T : Ω → WithTop ℕ) : ℝ≥0∞ :=
  ⨆ ν : ℕ, ⨆ (_ : 1 ≤ ν),
    essSup (Pν ν)⁻[fun ω ↦ ENat.toENNReal (T ω) - ((ν - 1 : ℕ) : ℝ≥0∞) | ℱ (ν - 1)] (Pν ν)

/-- Definitional formula for `lordenDelay`. -/
theorem lordenDelay_def (ℱ : Filtration ℕ mΩ₀) (Pν : ℕ → Measure Ω) (T : Ω → WithTop ℕ) :
    lordenDelay ℱ Pν T = ⨆ ν : ℕ, ⨆ (_ : 1 ≤ ν),
      essSup (Pν ν)⁻[fun ω ↦ ENat.toENNReal (T ω) - ((ν - 1 : ℕ) : ℝ≥0∞) | ℱ (ν - 1)]
        (Pν ν) := by
  unfold lordenDelay; rfl

/-- For each change point `ν ≥ 1`, the essential supremum of the conditional expected delay
given `ℱ (ν - 1)` is bounded above by `lordenDelay ℱ Pν T`. -/
theorem essSup_condLExp_le_lordenDelay (ℱ : Filtration ℕ mΩ₀) (Pν : ℕ → Measure Ω)
    (T : Ω → WithTop ℕ) {ν : ℕ} (hν : 1 ≤ ν) :
    essSup (Pν ν)⁻[fun ω ↦ ENat.toENNReal (T ω) - ((ν - 1 : ℕ) : ℝ≥0∞) | ℱ (ν - 1)] (Pν ν) ≤
      lordenDelay ℱ Pν T := by
  rw [lordenDelay_def]
  exact le_iSup_of_le ν (le_iSup_of_le hν le_rfl)

/-- `lordenDelay ℱ Pν T ≤ C` iff the conditional expected delay at every change point `ν ≥ 1`
is essentially bounded by `C`. -/
theorem lordenDelay_le_iff (ℱ : Filtration ℕ mΩ₀) (Pν : ℕ → Measure Ω)
    (T : Ω → WithTop ℕ) {C : ℝ≥0∞} :
    lordenDelay ℱ Pν T ≤ C ↔
      ∀ ν, 1 ≤ ν →
        essSup (Pν ν)⁻[fun ω ↦ ENat.toENNReal (T ω) - ((ν - 1 : ℕ) : ℝ≥0∞) | ℱ (ν - 1)]
          (Pν ν) ≤ C := by
  rw [lordenDelay_def]
  simp [iSup_le_iff]

/-- Monotonicity of `lordenDelay` in the stopping time `T`. -/
@[gcongr]
theorem lordenDelay_mono (ℱ : Filtration ℕ mΩ₀) (Pν : ℕ → Measure Ω)
    {T₁ T₂ : Ω → WithTop ℕ} (hT : ∀ ω, T₁ ω ≤ T₂ ω) :
    lordenDelay ℱ Pν T₁ ≤ lordenDelay ℱ Pν T₂ := by
  refine (lordenDelay_le_iff ℱ Pν T₁).mpr fun ν hν ↦ ?_
  refine (essSup_mono_ae (condLExp_mono (ae_of_all (Pν ν) fun ω ↦ ?_))).trans
    (essSup_condLExp_le_lordenDelay ℱ Pν T₂ hν)
  exact tsub_le_tsub_right (ENat.toENNReal_mono (hT ω)) _

/-- On any `ℱ (ν - 1)`-measurable event `E` (`ν ≥ 1`), the set Lebesgue integral of the
post-change delay `(T - (ν - 1))^+` under `Pν ν` is at most `lordenDelay ℱ Pν T * Pν ν E`. -/
theorem setLIntegral_sub_le_lordenDelay_mul (ℱ : Filtration ℕ mΩ₀) (Pν : ℕ → Measure Ω)
    (T : Ω → WithTop ℕ) {ν : ℕ} (hν : 1 ≤ ν)
    [SigmaFinite ((Pν ν).trim (ℱ.le (ν - 1)))]
    {E : Set Ω} (hE : MeasurableSet[ℱ (ν - 1)] E) :
    ∫⁻ ω in E, (ENat.toENNReal (T ω) - ((ν - 1 : ℕ) : ℝ≥0∞)) ∂(Pν ν) ≤
      lordenDelay ℱ Pν T * Pν ν E := by
  refine (le_essSup_condLExp (ℱ.le (ν - 1)) _ hE).trans ?_
  gcongr
  exact essSup_condLExp_le_lordenDelay ℱ Pν T hν

/-- `lordenDelay` vanishes when all post-change measures are `0`. -/
@[simp]
theorem lordenDelay_zero_measure (ℱ : Filtration ℕ mΩ₀) (T : Ω → WithTop ℕ) :
    lordenDelay ℱ (fun _ ↦ 0) T = 0 := by
  rw [lordenDelay_def]
  simp [essSup_measure_zero]

private lemma natCast_withTop_eq_some : ∀ m : ℕ, ((m : ℕ) : WithTop ℕ) = WithTop.some m
  | 0 => rfl
  | m + 1 => by rw [Nat.cast_succ, natCast_withTop_eq_some m]; rfl

private lemma enat_toENNReal_eq_tsum_indicator (t : WithTop ℕ) :
    ENat.toENNReal t = ∑' m : ℕ, if (m : WithTop ℕ) < t then (1 : ℝ≥0∞) else 0 := by
  cases t with
  | top =>
    have hlt : ∀ m : ℕ, (m : WithTop ℕ) < (⊤ : WithTop ℕ) := fun _ ↦ WithTop.coe_lt_top _
    simp only [hlt, ↓reduceIte]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe k =>
    have hcoe : ENat.toENNReal (WithTop.some k) = (k : ℝ≥0∞) := ENat.toENNReal_coe k
    rw [hcoe, tsum_eq_sum (s := Finset.range k)]
    · have hsum : ∑ m ∈ Finset.range k, (if (m : WithTop ℕ) < WithTop.some k then (1 : ℝ≥0∞)
          else 0) = ∑ _ ∈ Finset.range k, (1 : ℝ≥0∞) :=
        Finset.sum_congr rfl fun m hm ↦ by simp [Finset.mem_range.mp hm]
      rw [hsum]; simp
    · intro m hm
      simp [Nat.le_of_not_lt (Finset.mem_range.not.mp hm)]

private lemma lintegral_enat_toENNReal_eq_tsum {P : Measure Ω} {τ : Ω → WithTop ℕ}
    (hτ : Measurable τ) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂P = ∑' m : ℕ, P {ω | (m : WithTop ℕ) < τ ω} := by
  have hmeas (m : ℕ) : MeasurableSet {ω | (m : WithTop ℕ) < τ ω} :=
    measurableSet_lt measurable_const hτ
  have hpt : ∀ ω, ENat.toENNReal (τ ω) =
      ∑' m : ℕ, {x | (m : WithTop ℕ) < τ x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := fun ω ↦ by
    rw [enat_toENNReal_eq_tsum_indicator]
    congr 1 with m
    by_cases h : (m : WithTop ℕ) < τ ω <;> simp [h]
  simp_rw [hpt]
  rw [lintegral_tsum fun m ↦ (measurable_const.indicator (hmeas m)).aemeasurable]
  refine tsum_congr fun m ↦ ?_
  rw [lintegral_indicator (hmeas m), setLIntegral_const, one_mul]

private lemma tsum_measure_window_le (Pinf : Measure Ω) [IsProbabilityMeasure Pinf]
    {T : Ω → WithTop ℕ} (hT_meas : Measurable T) (n : ℕ) :
    (∑' ν : ℕ, Pinf {ω | ((ν + 1 : ℕ) : WithTop ℕ) ≤ T ω ∧
      T ω < ((ν + 1 + n : ℕ) : WithTop ℕ)}) ≤ (n : ℝ≥0∞) := by
  let B (ν : ℕ) : Set Ω := {ω | (ν : WithTop ℕ) ≤ T ω ∧ T ω < ((ν + n : ℕ) : WithTop ℕ)}
  have hB_meas (ν : ℕ) : MeasurableSet (B ν) :=
    (hT_meas measurableSet_Ici).inter (hT_meas measurableSet_Iio)
  have hpt : ∀ ω, (∑' ν : ℕ, (B (ν + 1)).indicator (1 : Ω → ℝ≥0∞) ω) ≤ n := fun ω ↦ by
    cases hτ : T ω with
    | top =>
      have h0 : ∀ ν, (B (ν + 1)).indicator (1 : Ω → ℝ≥0∞) ω = 0 := fun ν ↦ by
        simp [B, hτ]
      simp_rw [h0]
      simp
    | coe m =>
      have hsupp : ∀ ν ∉ Finset.range m,
          (B (ν + 1)).indicator (1 : Ω → ℝ≥0∞) ω = 0 := fun ν hν ↦ by
        have hmν : m ≤ ν := Nat.le_of_not_lt (Finset.mem_range.not.mp hν)
        apply Set.indicator_of_notMem
        simp only [B, Set.mem_ofPred_eq, hτ, not_and]
        intro hle _
        have hle' : ν + 1 ≤ m := WithTop.coe_le_coe.mp hle
        omega
      rw [tsum_eq_sum (s := Finset.range m) hsupp]
      have hsub : (Finset.range m).filter (fun ν ↦ ν + 1 ≤ m ∧ m < ν + 1 + n) ⊆
          Finset.Ico (m - n) m := by
        intro ν hν
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hν ⊢
        omega
      calc ∑ ν ∈ Finset.range m, (B (ν + 1)).indicator (1 : Ω → ℝ≥0∞) ω
          = ∑ _ ∈ (Finset.range m).filter (fun ν ↦ ν + 1 ≤ m ∧ m < ν + 1 + n),
              (1 : ℝ≥0∞) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun ν _ ↦ ?_
            by_cases hcond : ν + 1 ≤ m ∧ m < ν + 1 + n
            · have hmem : ω ∈ B (ν + 1) := by
                simp only [B, Set.mem_ofPred_eq, hτ]
                exact ⟨WithTop.coe_le_coe.mpr hcond.1, WithTop.coe_lt_coe.mpr hcond.2⟩
              rw [Set.indicator_apply, ite_eq_left_iff.mpr fun h ↦ absurd hmem h,
                ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
              rfl
            · have hmem : ω ∉ B (ν + 1) := by
                simp only [B, Set.mem_ofPred_eq, hτ, not_and]
                intro h1 h2
                exact hcond ⟨WithTop.coe_le_coe.mp h1, WithTop.coe_lt_coe.mp h2⟩
              rw [Set.indicator_of_notMem hmem]
              exact (ite_eq_right_iff.mpr fun h ↦ absurd h hcond).symm
        _ = (((Finset.range m).filter (fun ν ↦ ν + 1 ≤ m ∧ m < ν + 1 + n)).card : ℝ≥0∞) := by
            simp
        _ ≤ ((Finset.Ico (m - n) m).card : ℝ≥0∞) := Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ ≤ (n : ℝ≥0∞) := by
            rw [Nat.card_Ico]; exact Nat.cast_le.mpr (by omega)
  calc ∑' ν : ℕ, Pinf (B (ν + 1))
      = ∑' ν : ℕ, ∫⁻ ω, (B (ν + 1)).indicator (1 : Ω → ℝ≥0∞) ω ∂Pinf := by
        refine tsum_congr fun ν ↦ (lintegral_indicator_one (hB_meas (ν + 1))).symm
    _ = ∫⁻ ω, ∑' ν : ℕ, (B (ν + 1)).indicator (1 : Ω → ℝ≥0∞) ω ∂Pinf := by
        rw [← lintegral_tsum fun ν ↦ (measurable_one.indicator (hB_meas (ν + 1))).aemeasurable]
    _ ≤ ∫⁻ _ : Ω, (n : ℝ≥0∞) ∂Pinf := lintegral_mono fun ω ↦ hpt ω
    _ = n := by simp

private lemma exists_changePoint_le_prob_window (Pinf : Measure Ω) [IsProbabilityMeasure Pinf]
    {T : Ω → WithTop ℕ} (hT_meas : Measurable T) {γ : ℝ} (hγ : 0 < γ)
    (hARL : ENNReal.ofReal γ ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂Pinf) (n : ℕ) :
    ∃ ν : ℕ, 1 ≤ ν ∧
      0 < Pinf {ω | (ν : WithTop ℕ) ≤ T ω} ∧
      Pinf {ω | (ν : WithTop ℕ) ≤ T ω ∧ T ω < ((ν + n : ℕ) : WithTop ℕ)} ≤
        (n : ℝ≥0∞) / ENNReal.ofReal γ * Pinf {ω | (ν : WithTop ℕ) ≤ T ω} := by
  by_contra hcontra
  push Not at hcontra
  let A (ν : ℕ) : Set Ω := {ω | (ν : WithTop ℕ) ≤ T ω}
  let B (ν : ℕ) : Set Ω := {ω | (ν : WithTop ℕ) ≤ T ω ∧ T ω < ((ν + n : ℕ) : WithTop ℕ)}
  -- Step 1: Express `E[T]` as `∑ P(T ≥ k + 1)` and bound `∑ P(ν + 1 ≤ T < ν + 1 + n) ≤ n`.
  have hARL_eq : ∫⁻ ω, ENat.toENNReal (T ω) ∂Pinf = ∑' k : ℕ, Pinf (A (k + 1)) := by
    rw [lintegral_enat_toENNReal_eq_tsum hT_meas]
    refine tsum_congr fun k ↦ congrArg Pinf ?_
    ext ω
    simp only [A, Set.mem_ofPred_eq, natCast_withTop_eq_some]
    cases hτ : T ω with
    | top => simp
    | coe m =>
      simp only [WithTop.coe_lt_coe, WithTop.coe_le_coe]
      omega
  have hB_sum_le : (∑' ν : ℕ, Pinf (B (ν + 1))) ≤ (n : ℝ≥0∞) :=
    tsum_measure_window_le Pinf hT_meas n
  have hstrict : ∀ ν : ℕ, Pinf (A (ν + 1)) > 0 →
      (n : ℝ≥0∞) / ENNReal.ofReal γ * Pinf (A (ν + 1)) < Pinf (B (ν + 1)) := fun ν hpos ↦
    hcontra (ν + 1) (Nat.le_add_left 1 ν) hpos
  -- Step 2: Rule out `n = 0` using `0 < γ ≤ E[T]`.
  have hn0 : n ≠ 0 := by
    intro hn
    subst hn
    have h1_pos : 0 < Pinf (A 1) := by
      by_contra h0
      have hA1_zero : Pinf (A 1) = 0 := le_zero_iff.mp (not_lt.mp h0)
      have hAk_zero : ∀ k, Pinf (A (k + 1)) = 0 := fun k ↦
        measure_mono_null (fun ω (hω : _ ≤ _) ↦
          (WithTop.coe_le_coe.mpr (Nat.le_add_left 1 k)).trans hω) hA1_zero
      have h0_le : ENNReal.ofReal γ ≤ 0 := by
        calc ENNReal.ofReal γ ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂Pinf := hARL
          _ = ∑' k : ℕ, Pinf (A (k + 1)) := hARL_eq
          _ = 0 := by simp [hAk_zero]
      exact (ENNReal.ofReal_pos.mpr hγ).not_ge h0_le
    have hlt := hstrict 0 h1_pos
    have hB_empty : B 1 = ∅ := by
      ext ω
      simp only [B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      cases hτ : T ω with
      | top => rw [hτ] at h2; exact not_top_lt h2
      | coe m =>
        rw [hτ] at h1 h2
        have h1' := WithTop.coe_le_coe.mp h1
        have h2' := WithTop.coe_lt_coe.mp h2
        omega
    rw [hB_empty, measure_empty] at hlt
    exact not_lt_zero hlt
  -- Step 3: Derive a contradiction both when `E[T] = ⊤` and when `E[T] < ⊤`.
  have hle_all : ∀ ν : ℕ,
      (n : ℝ≥0∞) / ENNReal.ofReal γ * Pinf (A (ν + 1)) ≤ Pinf (B (ν + 1)) := fun ν ↦ by
    by_cases hpos : 0 < Pinf (A (ν + 1))
    · exact (hstrict ν hpos).le
    · have h0 : Pinf (A (ν + 1)) = 0 := le_zero_iff.mp (not_lt.mp hpos)
      simp [h0]
  rcases eq_or_lt_of_le (le_top : ∫⁻ ω, ENat.toENNReal (T ω) ∂Pinf ≤ ⊤) with htop | _
  · have hsum_top : ∑' k : ℕ, Pinf (A (k + 1)) = ⊤ := hARL_eq ▸ htop
    have hc_pos : (n : ℝ≥0∞) / ENNReal.ofReal γ ≠ 0 :=
      (ENNReal.div_pos (Nat.cast_ne_zero.mpr hn0) ENNReal.ofReal_ne_top).ne'
    have hmul_top : (n : ℝ≥0∞) / ENNReal.ofReal γ * ∑' ν : ℕ, Pinf (A (ν + 1)) = ⊤ := by
      rw [hsum_top, ENNReal.mul_top hc_pos]
    have hcontra_top : (⊤ : ℝ≥0∞) ≤ n := by
      calc (⊤ : ℝ≥0∞) = (n : ℝ≥0∞) / ENNReal.ofReal γ * ∑' ν : ℕ, Pinf (A (ν + 1)) := hmul_top.symm
        _ = ∑' ν : ℕ, ((n : ℝ≥0∞) / ENNReal.ofReal γ * Pinf (A (ν + 1))) :=
            ENNReal.tsum_mul_left.symm
        _ ≤ ∑' ν : ℕ, Pinf (B (ν + 1)) := ENNReal.tsum_le_tsum hle_all
        _ ≤ n := hB_sum_le
    exact not_le_of_gt (ENNReal.natCast_lt_top n) hcontra_top
  · have hpos_ex : ∃ ν : ℕ, 0 < Pinf (A (ν + 1)) := by
      by_contra hnone
      push Not at hnone
      have h0 : ∀ ν, Pinf (A (ν + 1)) = 0 := fun ν ↦ le_zero_iff.mp (hnone ν)
      have h0_le : ENNReal.ofReal γ ≤ 0 := by
        calc ENNReal.ofReal γ ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂Pinf := hARL
          _ = ∑' k : ℕ, Pinf (A (k + 1)) := hARL_eq
          _ = 0 := by simp [h0]
      exact (ENNReal.ofReal_pos.mpr hγ).not_ge h0_le
    obtain ⟨ν₀, hν₀⟩ := hpos_ex
    have hlt₀ := hstrict ν₀ hν₀
    let c : ℝ≥0∞ := (n : ℝ≥0∞) / ENNReal.ofReal γ
    have hc_mul_ARL : (n : ℝ≥0∞) ≤ ∑' ν : ℕ, c * Pinf (A (ν + 1)) := by
      rw [ENNReal.tsum_mul_left, ← hARL_eq]
      calc (n : ℝ≥0∞) = c * ENNReal.ofReal γ := by
            dsimp [c]
            rw [ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hγ).ne' ENNReal.ofReal_ne_top]
        _ ≤ c * ∫⁻ ω, ENat.toENNReal (T ω) ∂Pinf := by gcongr
    have hlt_sum : ∑' ν : ℕ, c * Pinf (A (ν + 1)) < ∑' ν : ℕ, Pinf (B (ν + 1)) := by
      rw [ENNReal.tsum_eq_add_tsum_ite ν₀, ENNReal.tsum_eq_add_tsum_ite (f := fun ν ↦ Pinf (B (ν + 1))) ν₀]
      refine ENNReal.add_lt_add_of_lt_of_le ?_ hlt₀ ?_
      · refine ne_of_lt (lt_of_le_of_lt ?_ (lt_of_le_of_lt hB_sum_le (ENNReal.natCast_lt_top n)))
        refine ENNReal.tsum_le_tsum fun ν ↦ ?_
        split_ifs
        · simp
        · exact hle_all ν
      · refine ENNReal.tsum_le_tsum fun ν ↦ ?_
        split_ifs <;> [exact le_rfl; exact hle_all ν]
    exact lt_irrefl (n : ℝ≥0∞) (lt_of_le_of_lt hc_mul_ARL (lt_of_lt_of_le hlt_sum hB_sum_le))

private lemma lordenDelay_window_lower_bound {ℱ : Filtration ℕ mΩ₀}
    {Pinf : Measure Ω} {Pν : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (Pν ν)]
    {Z : ℕ → ℕ → Ω → ℝ} {I δ p γ : ℝ} (hp_pos : 0 ≤ p) (hp1 : p ≤ 1) (hγ_pos : 0 < γ)
    (hZ_meas : ∀ ν t, 1 ≤ ν → Measurable[ℱ (ν + t)] (Z ν t))
    (hagree : ∀ ν, 1 ≤ ν → ∀ E, MeasurableSet[ℱ (ν - 1)] E → Pν ν E = Pinf E)
    (hrn : ∀ ν t, 1 ≤ ν → ∀ A, MeasurableSet[ℱ (ν + t)] A →
      Pν ν A ≤ ∫⁻ ω in A, ENNReal.ofReal (Real.exp (Z ν t ω)) ∂Pinf)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) {n ν : ℕ} (hν : 1 ≤ ν)
    (hPinf_pos : 0 < Pinf {ω | (ν : WithTop ℕ) ≤ T ω})
    (hPinf_win : Pinf {ω | (ν : WithTop ℕ) ≤ T ω ∧ T ω < ((ν + n : ℕ) : WithTop ℕ)} ≤
      (n : ℝ≥0∞) / ENNReal.ofReal γ * Pinf {ω | (ν : WithTop ℕ) ≤ T ω})
    (hexp_bound : Real.exp (I * (1 + δ) * n) * n / γ ≤ (1 - p) / 2)
    (htail_bound :
      essSup (Pν ν)⁻[{ω | ∃ t < n, I * (1 + δ) * n < Z ν t ω}.indicator 1 | ℱ (ν - 1)]
        (Pν ν) ≤ ENNReal.ofReal ((1 - p) / 2)) :
    ENNReal.ofReal (n * p) ≤ lordenDelay ℱ Pν T := by
  let E : Set Ω := {ω | (ν : WithTop ℕ) ≤ T ω}
  have hE_meas : MeasurableSet[ℱ (ν - 1)] E := by
    have hE_eq : E = ({ω | T ω ≤ ((ν - 1 : ℕ) : WithTop ℕ)})ᶜ := by
      ext ω
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, natCast_withTop_eq_some]
      cases hτ : T ω with
      | top => exact iff_of_true le_top (WithTop.coe_lt_top _)
      | coe m =>
        simp only [WithTop.coe_le_coe, WithTop.coe_lt_coe]
        omega
    rw [hE_eq]
    exact (hT (ν - 1)).compl
  have hPE_eq : Pν ν E = Pinf E := hagree ν hν E hE_meas
  have hPE_pos : 0 < Pν ν E := hPE_eq ▸ hPinf_pos
  have hPE_ne_top : Pν ν E ≠ ⊤ := measure_ne_top (Pν ν) E
  -- Part 1: Bound the low-LLR stopping event `B₁` via the Radon–Nikodym change of measure.
  let C : ℕ → Set Ω := fun t ↦
    {ω | T ω = ((ν + t : ℕ) : WithTop ℕ) ∧ Z ν t ω ≤ I * (1 + δ) * n}
  have hC_meas (t : ℕ) : MeasurableSet[ℱ (ν + t)] (C t) := by
    have hTeq : MeasurableSet[ℱ (ν + t)] {ω | T ω = ((ν + t : ℕ) : WithTop ℕ)} := by
      have h_eq : {ω | T ω = ((ν + t : ℕ) : WithTop ℕ)} =
          {ω | T ω ≤ ((ν + t : ℕ) : WithTop ℕ)} \
            {ω | T ω ≤ ((ν + t - 1 : ℕ) : WithTop ℕ)} := by
        ext ω
        simp only [Set.mem_sdiff, Set.mem_ofPred_eq, natCast_withTop_eq_some]
        cases hτ : T ω with
        | top =>
          exact ⟨fun h ↦ absurd h WithTop.top_ne_coe,
            fun h ↦ absurd (top_le_iff.mp h.1).symm WithTop.top_ne_coe⟩
        | coe m =>
          simp only [WithTop.coe_eq_coe, WithTop.coe_le_coe]
          omega
      rw [h_eq]
      exact (hT (ν + t)).diff (ℱ.mono (by omega) _ (hT (ν + t - 1)))
    have hZle : MeasurableSet[ℱ (ν + t)] {ω | Z ν t ω ≤ I * (1 + δ) * n} := by
      let _ : MeasurableSpace Ω := ℱ (ν + t)
      exact (hZ_meas ν t hν) measurableSet_Iic
    exact hTeq.inter hZle
  have hC_disj : Pairwise (Disjoint on C) := fun t₁ t₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    have h1' : T ω = ((ν + t₁ : ℕ) : WithTop ℕ) := h1.1
    have h2' : T ω = ((ν + t₂ : ℕ) : WithTop ℕ) := h2.1
    rw [h1'] at h2'
    have hnat : ν + t₁ = ν + t₂ := by exact_mod_cast h2'
    exact hne (Nat.add_left_cancel hnat)
  let B₁ : Set Ω := ⋃ t ∈ Finset.range n, C t
  have hB₁_le : Pν ν B₁ ≤ ENNReal.ofReal ((1 - p) / 2) * Pν ν E := by
    have hC_mΩ (t : ℕ) : MeasurableSet (C t) := ℱ.le (ν + t) _ (hC_meas t)
    have hB₁_sum : Pν ν B₁ = ∑ t ∈ Finset.range n, Pν ν (C t) :=
      measure_biUnion_finset (fun _ _ _ _ hne ↦ hC_disj hne) fun t _ ↦ hC_mΩ t
    have hC_bound (t : ℕ) : Pν ν (C t) ≤
        ENNReal.ofReal (Real.exp (I * (1 + δ) * n)) * Pinf (C t) := by
      calc Pν ν (C t) ≤ ∫⁻ ω in C t, ENNReal.ofReal (Real.exp (Z ν t ω)) ∂Pinf :=
            hrn ν t hν (C t) (hC_meas t)
        _ ≤ ∫⁻ _ in C t, ENNReal.ofReal (Real.exp (I * (1 + δ) * n)) ∂Pinf :=
            setLIntegral_mono_ae' (hC_mΩ t) (ae_of_all Pinf fun _ hω ↦
              ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hω.2))
        _ = ENNReal.ofReal (Real.exp (I * (1 + δ) * n)) * Pinf (C t) := setLIntegral_const _ _
    have hB₁_sub : B₁ ⊆ {ω | (ν : WithTop ℕ) ≤ T ω ∧ T ω < ((ν + n : ℕ) : WithTop ℕ)} := by
      intro ω hω
      simp only [B₁, Set.mem_iUnion, Finset.mem_range] at hω
      rcases hω with ⟨t, ht, hCt⟩
      simp only [Set.mem_ofPred_eq, hCt.1]
      exact ⟨by exact_mod_cast (Nat.le_add_right ν t), by exact_mod_cast (Nat.add_lt_add_left ht ν)⟩
    have hPinf_sum : ∑ t ∈ Finset.range n, Pinf (C t) = Pinf B₁ :=
      (measure_biUnion_finset (fun _ _ _ _ hne ↦ hC_disj hne) fun t _ ↦ hC_mΩ t).symm
    have hB₁_exp : Pν ν B₁ ≤ ENNReal.ofReal (Real.exp (I * (1 + δ) * n) * n / γ) * Pν ν E := by
      calc Pν ν B₁ = ∑ t ∈ Finset.range n, Pν ν (C t) := hB₁_sum
        _ ≤ ∑ t ∈ Finset.range n, ENNReal.ofReal (Real.exp (I * (1 + δ) * n)) * Pinf (C t) :=
            Finset.sum_le_sum fun t _ ↦ hC_bound t
        _ = ENNReal.ofReal (Real.exp (I * (1 + δ) * n)) * ∑ t ∈ Finset.range n, Pinf (C t) :=
            (Finset.mul_sum _ _ _).symm
        _ = ENNReal.ofReal (Real.exp (I * (1 + δ) * n)) * Pinf B₁ := by rw [hPinf_sum]
        _ ≤ ENNReal.ofReal (Real.exp (I * (1 + δ) * n)) *
              Pinf {ω | (ν : WithTop ℕ) ≤ T ω ∧ T ω < ((ν + n : ℕ) : WithTop ℕ)} := by gcongr
        _ ≤ ENNReal.ofReal (Real.exp (I * (1 + δ) * n)) *
              ((n : ℝ≥0∞) / ENNReal.ofReal γ * Pinf E) := by gcongr
        _ = ENNReal.ofReal (Real.exp (I * (1 + δ) * n) * n / γ) * Pν ν E := by
            rw [← hPE_eq, ← mul_assoc, ENNReal.ofReal_div_of_pos hγ_pos,
              ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_natCast, mul_div_assoc]
    refine hB₁_exp.trans ?_
    have := ENNReal.ofReal_le_ofReal hexp_bound
    gcongr
  -- Part 2: Bound the high-LLR tail event `E ∩ Tail`.
  let Tail : Set Ω := {ω | ∃ t < n, I * (1 + δ) * n < Z ν t ω}
  have hTail_meas : MeasurableSet Tail := by
    have h_eq : Tail = ⋃ t ∈ Finset.range n, {ω | I * (1 + δ) * n < Z ν t ω} := by
      ext ω; simp [Tail]
    rw [h_eq]
    refine Finset.measurableSet_biUnion (Finset.range n) fun t _ ↦ (ℱ.le (ν + t)) _ (by
      let _ : MeasurableSpace Ω := ℱ (ν + t)
      exact (hZ_meas ν t hν) measurableSet_Ioi)
  have hTail_le : Pν ν (E ∩ Tail) ≤ ENNReal.ofReal ((1 - p) / 2) * Pν ν E := by
    have h_int : Pν ν (E ∩ Tail) = ∫⁻ ω in E, Tail.indicator 1 ω ∂(Pν ν) := by
      rw [setLIntegral_indicator hTail_meas]
      simp only [Pi.one_apply, setLIntegral_const, one_mul, Set.inter_comm]
    rw [h_int]
    refine (le_essSup_condLExp (ℱ.le (ν - 1)) (Tail.indicator 1) hE_meas).trans ?_
    gcongr
  -- Part 3: Bound the late-stopping event `F = {T ≥ ν + n}` by `lordenDelay`.
  let F : Set Ω := {ω | ((ν + n : ℕ) : WithTop ℕ) ≤ T ω}
  have hF_le : (n : ℝ≥0∞) * Pν ν F ≤ lordenDelay ℱ Pν T * Pν ν E := by
    have hFE : F ⊆ E := fun ω (hω : _ ≤ _) ↦
      (WithTop.coe_le_coe.mpr (Nat.le_add_right ν n)).trans hω
    calc (n : ℝ≥0∞) * Pν ν F = ∫⁻ _ in F, (n : ℝ≥0∞) ∂(Pν ν) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ ω in F, (ENat.toENNReal (T ω) - ((ν - 1 : ℕ) : ℝ≥0∞)) ∂(Pν ν) := by
          refine setLIntegral_mono_ae' (hT.measurable' measurableSet_Ici)
            (ae_of_all (Pν ν) fun ω hω ↦ ?_)
          cases hτ : T ω with
          | top =>
            have htop : ENat.toENNReal (⊤ : WithTop ℕ) = ⊤ := ENat.toENNReal_top
            rw [htop, ENNReal.top_sub (ENNReal.natCast_ne_top (ν - 1))]
            exact le_top
          | coe m =>
            have hω' : ((ν + n : ℕ) : WithTop ℕ) ≤ (m : WithTop ℕ) := by
              simpa [F, hτ] using hω
            rw [natCast_withTop_eq_some] at hω'
            have hm : ν + n ≤ m := WithTop.coe_le_coe.mp hω'
            have hm_eq : ((m - (ν - 1) : ℕ) : ℝ≥0∞) + ((ν - 1 : ℕ) : ℝ≥0∞) = (m : ℝ≥0∞) := by
              exact_mod_cast (show m - (ν - 1) + (ν - 1) = m by omega)
            have hsub_eq : (m : ℝ≥0∞) - ((ν - 1 : ℕ) : ℝ≥0∞) = ((m - (ν - 1) : ℕ) : ℝ≥0∞) := by
              rw [← hm_eq, ENNReal.add_sub_cancel_right (ENNReal.natCast_ne_top (ν - 1))]
            have hcoe_m : ENat.toENNReal (WithTop.some m) = (m : ℝ≥0∞) := ENat.toENNReal_coe m
            rw [hcoe_m, hsub_eq]
            exact Nat.cast_le.mpr (by omega)
      _ ≤ ∫⁻ ω in E, (ENat.toENNReal (T ω) - ((ν - 1 : ℕ) : ℝ≥0∞)) ∂(Pν ν) :=
          lintegral_mono_set hFE
      _ ≤ lordenDelay ℱ Pν T * Pν ν E :=
          setLIntegral_sub_le_lordenDelay_mul ℱ Pν T hν hE_meas
  -- Part 4: Combine the union cover `E ⊆ B₁ ∪ (E ∩ Tail) ∪ F` and cancel `Pν ν E > 0`.
  have hE_cover : E ⊆ B₁ ∪ (E ∩ Tail) ∪ F := by
    intro ω hω
    by_cases hF : ω ∈ F
    · exact Or.inr hF
    · have hlt : T ω < ((ν + n : ℕ) : WithTop ℕ) := not_le.mp hF
      cases hτ : T ω with
      | top => rw [hτ] at hlt; exact absurd hlt (not_lt_of_ge le_top)
      | coe m =>
        have hω' : (ν : WithTop ℕ) ≤ (m : WithTop ℕ) := by simpa [E, hτ] using hω
        have hlt' : (m : WithTop ℕ) < ((ν + n : ℕ) : WithTop ℕ) := by simpa [hτ] using hlt
        have hm1 : ν ≤ m := by exact_mod_cast hω'
        have hm2 : m < ν + n := by exact_mod_cast hlt'
        set t : ℕ := m - ν
        have ht : t < n := by omega
        by_cases hZ : Z ν t ω ≤ I * (1 + δ) * n
        · refine Or.inl (Or.inl ?_)
          simp only [B₁, Set.mem_iUnion, Finset.mem_range]
          refine ⟨t, ht, ?_, hZ⟩
          have hm_eq : m = ν + t := by omega
          rw [hτ, ← hm_eq]
          rfl
        · refine Or.inl (Or.inr ⟨hω, t, ht, not_le.mp hZ⟩)
  have hE_sum : Pν ν E ≤ Pν ν B₁ + Pν ν (E ∩ Tail) + Pν ν F :=
    (measure_mono hE_cover).trans ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl))
  let a : ℝ≥0∞ := ENNReal.ofReal ((1 - p) / 2)
  have h_n_mul_E : (n : ℝ≥0∞) * Pν ν E ≤
      ((n : ℝ≥0∞) * a + (n : ℝ≥0∞) * a + lordenDelay ℱ Pν T) * Pν ν E := by
    calc (n : ℝ≥0∞) * Pν ν E
        ≤ (n : ℝ≥0∞) * (Pν ν B₁ + Pν ν (E ∩ Tail) + Pν ν F) := by gcongr
      _ = (n : ℝ≥0∞) * Pν ν B₁ + (n : ℝ≥0∞) * Pν ν (E ∩ Tail) + (n : ℝ≥0∞) * Pν ν F := by ring
      _ ≤ (n : ℝ≥0∞) * (a * Pν ν E) + (n : ℝ≥0∞) * (a * Pν ν E) +
            lordenDelay ℱ Pν T * Pν ν E := by gcongr
      _ = ((n : ℝ≥0∞) * a + (n : ℝ≥0∞) * a + lordenDelay ℱ Pν T) * Pν ν E := by ring
  have h_cancel : (n : ℝ≥0∞) ≤ (n : ℝ≥0∞) * a + (n : ℝ≥0∞) * a + lordenDelay ℱ Pν T :=
    (ENNReal.mul_le_mul_iff_left hPE_pos.ne' hPE_ne_top).mp h_n_mul_E
  have h_split : (n : ℝ≥0∞) =
      ((n : ℝ≥0∞) * a + (n : ℝ≥0∞) * a) + ENNReal.ofReal (n * p) := by
    have hreal : (n : ℝ) = ((n : ℝ) * ((1 - p) / 2) + (n : ℝ) * ((1 - p) / 2)) + n * p := by
      ring
    calc (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := (ENNReal.ofReal_natCast (n := n)).symm
      _ = ENNReal.ofReal (((n : ℝ) * ((1 - p) / 2) + (n : ℝ) * ((1 - p) / 2)) + n * p) := by
          rw [← hreal]
      _ = ENNReal.ofReal ((n : ℝ) * ((1 - p) / 2)) + ENNReal.ofReal ((n : ℝ) * ((1 - p) / 2)) +
            ENNReal.ofReal (n * p) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity)]
      _ = ((n : ℝ≥0∞) * a + (n : ℝ≥0∞) * a) + ENNReal.ofReal (n * p) := by
          simp [a, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  conv_lhs at h_cancel => rw [h_split]
  have hfin_left : (n : ℝ≥0∞) * a + (n : ℝ≥0∞) * a ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top⟩
  exact (ENNReal.add_le_add_iff_left hfin_left).mp h_cancel

/-- **Lai's (1998) minimax Lorden delay lower bound**.
Let `Pinf` be a pre-change probability measure and `(Pν ν)` (`ν ≥ 1`) post-change probability
measures agreeing with `Pinf` on `ℱ (ν - 1)` and having log-likelihood upper bound `Z ν t` on
`ℱ (ν + t)`. If for every `δ > 0` the conditional tail probability of
`max_{t < n} Z ν t > I * (1 + δ) * n` given `ℱ (ν - 1)` vanishes uniformly in `ν ≥ 1` as
`n → ∞`, then for every `ε > 0`, every stopping time `T` with `E_∞[T] ≥ γ` (for sufficiently
large `γ`) satisfies `(1 - ε) * (log γ / I) ≤ lordenDelay ℱ Pν T`. -/
theorem lai_lorden_delay_lower_bound {ℱ : Filtration ℕ mΩ₀}
    {Pinf : Measure Ω} [IsProbabilityMeasure Pinf]
    {Pν : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (Pν ν)]
    {Z : ℕ → ℕ → Ω → ℝ} {I : ℝ} (hI : 0 < I)
    (hZ_meas : ∀ ν t, 1 ≤ ν → Measurable[ℱ (ν + t)] (Z ν t))
    (hagree : ∀ ν, 1 ≤ ν → ∀ E, MeasurableSet[ℱ (ν - 1)] E → Pν ν E = Pinf E)
    (hrn : ∀ ν t, 1 ≤ ν → ∀ A, MeasurableSet[ℱ (ν + t)] A →
      Pν ν A ≤ ∫⁻ ω in A, ENNReal.ofReal (Real.exp (Z ν t ω)) ∂Pinf)
    (htail : ∀ δ > 0, Tendsto (fun n : ℕ ↦
        ⨆ ν : ℕ, ⨆ (_ : 1 ≤ ν),
          essSup (Pν ν)⁻[{ω | ∃ t < n, I * (1 + δ) * n < Z ν t ω}.indicator 1 | ℱ (ν - 1)]
            (Pν ν)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ₀ : ℝ, 1 < γ₀ ∧ ∀ γ ≥ γ₀, ∀ T : Ω → WithTop ℕ, IsStoppingTime ℱ T →
      ENNReal.ofReal γ ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂Pinf →
      ENNReal.ofReal ((1 - ε) * (Real.log γ / I)) ≤ lordenDelay ℱ Pν T := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨2, by norm_num, fun γ hγ T _ _ ↦ ?_⟩
    have hlog_nn : 0 ≤ Real.log γ / I :=
      div_nonneg (Real.log_nonneg (by linarith)) hI.le
    have hle0 : (1 - ε) * (Real.log γ / I) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hlog_nn
    rw [ENNReal.ofReal_eq_zero.mpr hle0]
    exact bot_le
  push Not at hε1
  -- Step 1: Choose auxiliary parameters `δ`, `r`, `s`, `p` in `(0, 1)`.
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := by positivity
  set r : ℝ := (1 - ε) * (1 + δ)
  have hr_pos : 0 < r := mul_pos (sub_pos.mpr hε1) (by positivity)
  have hr_lt1 : r < 1 := by dsimp [r, δ]; nlinarith [sq_nonneg ε]
  set s : ℝ := (1 + r) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hs_pos : 0 < s := by dsimp [s]; linarith
  set p : ℝ := (1 + r / s) / 2
  have hrs1 : r / s < 1 := (div_lt_one hs_pos).mpr hrs
  have hrsp : r / s < p := by dsimp [p]; linarith
  have hp1 : p < 1 := by dsimp [p]; linarith
  have hp_pos : 0 < p := by
    have : 0 < r / s := div_pos hr_pos hs_pos
    dsimp [p]; linarith
  have h1mp_pos : 0 < (1 - p) / 2 := by linarith
  -- Step 2: Fix thresholds `N₀`, `M₀`, and `γ₀ = exp X₀` so both the tail and exponential terms
  -- are bounded by `(1 - p) / 2`.
  have hev_tail : ∀ᶠ n : ℕ in atTop,
      (⨆ ν : ℕ, ⨆ (_ : 1 ≤ ν),
        essSup (Pν ν)⁻[{ω | ∃ t < n, I * (1 + δ) * n < Z ν t ω}.indicator 1 | ℱ (ν - 1)]
          (Pν ν)) < ENNReal.ofReal ((1 - p) / 2) :=
    (htail δ hδ).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr h1mp_pos))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_tail
  have h_exp_tendsto : Tendsto
      (fun x : ℝ ↦ s / (I * (1 + δ)) * (x * Real.exp (-(1 - s) * x)))
      atTop (𝓝 0) := by
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs1
    have hpow : Tendsto (fun x : ℝ ↦ (1 - s) * (x * Real.exp (-(1 - s) * x))) atTop (𝓝 0) := by
      refine ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop h1s_pos)).congr fun x ↦ ?_
      simp only [Function.comp_apply, id_eq, pow_one, mul_assoc, neg_mul]
    have hmul := (hpow.const_mul (s / (I * (1 + δ)) / (1 - s))).congr fun x ↦ by
      rw [← mul_assoc, div_mul_cancel₀ _ h1s_pos.ne']
    simpa using hmul
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp h_exp_tendsto ((1 - p) / 2) h1mp_pos
  set c_den : ℝ := I * (1 + δ)
  have hc_den_pos : 0 < c_den := by positivity
  have hdiff_pos : 0 < (p * s - r) / c_den := by
    have : 0 < p * s - r := by
      have : r = (r / s) * s := (div_mul_cancel₀ r hs_pos.ne').symm
      nlinarith
    exact div_pos this hc_den_pos
  set X₀ : ℝ := max (max M₀ ((N₀ + 1 : ℝ) * c_den / s))
    (max (p / ((p * s - r) / c_den)) 1)
  have hX₀_pos : 0 < X₀ :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨Real.exp X₀, Real.one_lt_exp_iff.mpr hX₀_pos, fun γ hγ T hT hARL ↦ ?_⟩
  -- Step 3: For `γ ≥ γ₀`, pick window length `n = ⌊s * log γ / (I * (1 + δ))⌋` and a favorable
  -- change point `ν ≥ 1` under `Pinf`.
  have hγ_pos : 0 < γ := lt_of_lt_of_le (Real.exp_pos X₀) hγ
  have hlog_ge : X₀ ≤ Real.log γ := (Real.le_log_iff_exp_le hγ_pos).mpr hγ
  have hM₀_le : M₀ ≤ Real.log γ := (le_max_left _ _).trans ((le_max_left _ _).trans hlog_ge)
  have hN₀_le : (N₀ + 1 : ℝ) * c_den / s ≤ Real.log γ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hlog_ge)
  have hp_le : p / ((p * s - r) / c_den) ≤ Real.log γ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hlog_ge)
  have h1_le : 1 ≤ Real.log γ := (le_max_right _ _).trans ((le_max_right _ _).trans hlog_ge)
  set n : ℕ := Nat.floor (s * Real.log γ / c_den)
  have hn_ge_N₀ : N₀ ≤ n := by
    have h1 : (N₀ : ℝ) + 1 ≤ s * Real.log γ / c_den := by
      rw [le_div_iff₀ hc_den_pos]
      have h2 := mul_le_mul_of_nonneg_left hN₀_le hs_pos.le
      rw [mul_div_cancel₀ _ hs_pos.ne'] at h2
      linarith
    have hlt : (N₀ : ℝ) < (n : ℝ) := lt_of_le_of_lt (by linarith) (Nat.sub_one_lt_floor _)
    exact_mod_cast hlt.le
  have hn_le_real : (n : ℝ) ≤ s * Real.log γ / c_den := Nat.floor_le (by positivity)
  have hn_ge_real : s * Real.log γ / c_den - 1 ≤ (n : ℝ) := (Nat.sub_one_lt_floor _).le
  have hexp_bound : Real.exp (I * (1 + δ) * n) * n / γ ≤ (1 - p) / 2 := by
    have h1 : I * (1 + δ) * n ≤ s * Real.log γ := by
      calc I * (1 + δ) * n = c_den * n := rfl
        _ ≤ c_den * (s * Real.log γ / c_den) := mul_le_mul_of_nonneg_left hn_le_real hc_den_pos.le
        _ = s * Real.log γ := mul_div_cancel₀ _ hc_den_pos.ne'
    have hγ_eq : γ = Real.exp (Real.log γ) := (Real.exp_log hγ_pos).symm
    have h3 : Real.exp (I * (1 + δ) * n) * n / γ ≤
        s / c_den * (Real.log γ * Real.exp (-(1 - s) * Real.log γ)) := by
      calc Real.exp (I * (1 + δ) * n) * n / γ
          ≤ Real.exp (s * Real.log γ) * (s * Real.log γ / c_den) / Real.exp (Real.log γ) := by
            conv_rhs => rw [← hγ_eq]
            gcongr
        _ = s / c_den * (Real.log γ * (Real.exp (s * Real.log γ) / Real.exp (Real.log γ))) := by
            ring
        _ = s / c_den * (Real.log γ * Real.exp (-(1 - s) * Real.log γ)) := by
            rw [← Real.exp_sub]; congr 3; ring
    have hdist := hM₀ (Real.log γ) hM₀_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact h3.trans hdist.le
  have htail_bound :
      (⨆ ν : ℕ, ⨆ (_ : 1 ≤ ν),
        essSup (Pν ν)⁻[{ω | ∃ t < n, I * (1 + δ) * n < Z ν t ω}.indicator 1 | ℱ (ν - 1)]
          (Pν ν)) ≤ ENNReal.ofReal ((1 - p) / 2) :=
    (hN₀ n hn_ge_N₀).le
  obtain ⟨ν, hν, hPinf_pos, hPinf_win⟩ :=
    exists_changePoint_le_prob_window Pinf hT.measurable' hγ_pos hARL n
  -- Step 4: Apply the window lower bound at `ν` and compare `n * p` with `(1 - ε) * (log γ / I)`.
  have htail_ν :
      essSup (Pν ν)⁻[{ω | ∃ t < n, I * (1 + δ) * n < Z ν t ω}.indicator 1 | ℱ (ν - 1)]
        (Pν ν) ≤ ENNReal.ofReal ((1 - p) / 2) := by
    refine le_trans ?_ htail_bound
    exact le_iSup_of_le ν (le_iSup_of_le hν le_rfl)
  have hnp_le_delay : ENNReal.ofReal (n * p) ≤ lordenDelay ℱ Pν T :=
    lordenDelay_window_lower_bound hp_pos.le hp1.le hγ_pos hZ_meas hagree hrn hT hν
      hPinf_pos hPinf_win hexp_bound htail_ν
  have htarget_le_np : (1 - ε) * (Real.log γ / I) ≤ (n : ℝ) * p := by
    have h1 : (1 - ε) * (Real.log γ / I) = r * Real.log γ / c_den := by
      dsimp [r, c_den]; field_simp
    have h2 : p ≤ (p * s - r) / c_den * Real.log γ := by
      have := mul_le_mul_of_nonneg_left hp_le hdiff_pos.le
      rwa [mul_div_cancel₀ _ hdiff_pos.ne'] at this
    have h3 : (p * s - r) / c_den * Real.log γ - p =
        (s * Real.log γ / c_den - 1) * p - r * Real.log γ / c_den := by
      ring
    calc (1 - ε) * (Real.log γ / I)
        = r * Real.log γ / c_den := h1
      _ ≤ (s * Real.log γ / c_den - 1) * p := by linarith
      _ ≤ (n : ℝ) * p := mul_le_mul_of_nonneg_right hn_ge_real hp_pos.le
  exact (ENNReal.ofReal_le_ofReal htarget_le_np).trans hnp_le_delay

/- Non-vacuity check on a nontrivial discrete probability space (`ℕ`). -/
example :
    lordenDelay (⊥ : Filtration ℕ (inferInstance : MeasurableSpace ℕ))
      (fun _ ↦ Measure.dirac 1) (fun _ ↦ (2 : WithTop ℕ)) = 2 := by
  classical
  have h2 : ENat.toENNReal (2 : WithTop ℕ) = 2 := by
    change ENat.toENNReal ((2 : ℕ) : ℕ∞) = 2
    rw [ENat.toENNReal_coe]
    norm_num
  refine le_antisymm ?_ ?_
  · refine (lordenDelay_le_iff _ _ _).mpr fun ν _ ↦ ?_
    refine (essSup_condLExp_le_iff (Filtration.le _ (ν - 1))).mpr fun s hs ↦ ?_
    simp_rw [h2]
    have hs0 : MeasurableSet s := (⊥ : Filtration ℕ _).le (ν - 1) s hs
    by_cases h1 : (1 : ℕ) ∈ s
    · rw [setLIntegral_dirac' measurable_const hs0, Measure.dirac_apply' _ hs0]
      simp [h1]
    · rw [setLIntegral_dirac' measurable_const hs0, Measure.dirac_apply' _ hs0]
      simp [h1]
  · refine le_trans ?_ (essSup_condLExp_le_lordenDelay _ _ _ (ν := 1) le_rfl)
    have hle := le_essSup_condLExp (P := Measure.dirac (1 : ℕ))
      (Filtration.le (⊥ : Filtration ℕ (inferInstance : MeasurableSpace ℕ)) 0)
      (fun _ ↦ ENat.toENNReal (2 : WithTop ℕ) - ((1 - 1 : ℕ) : ℝ≥0∞)) MeasurableSet.univ
    have hdirac_univ : Measure.dirac (1 : ℕ) Set.univ = 1 := measure_univ
    have hlint : ∫⁻ _ in Set.univ,
        (ENat.toENNReal (2 : WithTop ℕ) - ((1 - 1 : ℕ) : ℝ≥0∞)) ∂(Measure.dirac 1) = 2 := by
      rw [setLIntegral_univ, lintegral_dirac]
      simp [h2]
    rwa [hlint, hdirac_univ, mul_one] at hle

end LaiLowerBound

end PaperLib.ProbabilityTheory
