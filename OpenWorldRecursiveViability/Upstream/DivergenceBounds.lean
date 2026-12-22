/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/InformationTheory/KullbackLeibler/DivergenceBounds.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import OpenWorldRecursiveViability.Upstream.TauLogMulLog
import OpenWorldRecursiveViability.Upstream.TauKullbackLeiblerFinite
import OpenWorldRecursiveViability.Upstream.TauKullbackLeiblerPinsker

/-!
# Binary Relative Entropy, Hellinger Affinity, Bretagnolle–Huber, and Chi-Squared Bounds

This module develops scalar binary relative entropy on `unitInterval`, Hellinger affinity,
squared Hellinger distance, and Pearson `χ²`-divergence on general measurable spaces, together
with the non-asymptotic comparison hierarchy linking `InformationTheory.klDiv` to total variation,
Hellinger geometry, and `χ²`-divergence.

## Main declarations

* `InformationTheory.binaryKL`: binary Kullback–Leibler divergence between parameters in
  `unitInterval`, defined via `ProbabilityTheory.bernoulliMeasure` on `Bool`.
* `InformationTheory.binaryKL_symm`, `InformationTheory.binaryKL_zero_right`,
  `InformationTheory.binaryKL_one_right`, `InformationTheory.binaryKL_of_pos_of_lt_one`,
  `InformationTheory.ofReal_two_mul_sq_sub_le_binaryKL`: reflection symmetry, boundary and
  interior closed forms, and binary Pinsker bound.
* `InformationTheory.binaryKL_measureReal_le_klDiv`,
  `InformationTheory.ite_neg_log_measureReal_le_klDiv`,
  `InformationTheory.ofReal_neg_log_measureReal_le_klDiv`,
  `InformationTheory.measureReal_pos_and_neg_log_le_toReal_klDiv`: event data-processing
  contraction and high-probability event corollaries.
* `InformationTheory.hellingerAffinity`, `InformationTheory.hellingerSq`,
  `InformationTheory.chiSqDiv`: Hellinger affinity (Bhattacharyya coefficient), squared Hellinger
  distance, and Pearson `χ²`-divergence.
* `InformationTheory.hellingerAffinity_eq_integral_of_ac`,
  `InformationTheory.hellingerSq_eq_integral_of_ac`: dominating-measure invariance under any
  `σ`-finite dominating measure.
* `InformationTheory.hellingerSq_le_tvDist`,
  `InformationTheory.tvDist_sq_le_four_mul_one_sub_sq_hellingerAffinity`,
  `InformationTheory.tvDist_sq_le_hellingerSq_mul_four_sub`: Le Cam's Hellinger–total-variation
  inequalities.
* `InformationTheory.ofReal_hellingerSq_le_klDiv`, `InformationTheory.klDiv_le_chiSqDiv`:
  sandwiching `klDiv` between squared Hellinger distance and `chiSqDiv` for finite measures.
* `InformationTheory.hellingerAffinity_pos_of_klDiv_ne_top`,
  `InformationTheory.exp_neg_toReal_klDiv_le_sq_hellingerAffinity`,
  `InformationTheory.ofReal_neg_two_mul_log_hellingerAffinity_le_klDiv`: Bhattacharyya exponential
  and logarithmic bounds.
* `InformationTheory.tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv`,
  `InformationTheory.one_sub_sqrt_one_sub_exp_le_measureReal_compl_add`,
  `InformationTheory.half_mul_exp_neg_toReal_klDiv_le_measureReal_compl_add`,
  `InformationTheory.ofReal_neg_log_one_sub_tvDist_sq_div_four_le_klDiv`: Bretagnolle–Huber
  inequality and Le Cam two-point testing bounds.
* `InformationTheory.klDiv_le_ofReal_log_one_add_toReal_chiSqDiv`: logarithmic `χ²` upper bound on
  relative entropy for probability measures.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Binary Kullback–Leibler divergence and event contraction -/

section BinaryKL

/-- The binary Kullback–Leibler divergence between parameters `p, q : unitInterval`, defined as the
relative entropy between the Bernoulli probability measures on `Bool` assigning mass `p`
(respectively `q`) to `true` and `1 - p` (respectively `1 - q`) to `false`. -/
noncomputable def binaryKL (p q : unitInterval) : ℝ≥0∞ :=
  klDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q)

/-- Definitional unfolding of `binaryKL` in terms of `bernoulliMeasure` on `Bool`. -/
theorem binaryKL_def (p q : unitInterval) :
    binaryKL p q = klDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q) := by rfl

private lemma bernoulliMeasure_true_real_singleton (p : unitInterval) :
    (bernoulliMeasure true false p).real {true} = (p : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)

private lemma bernoulliMeasure_false_real_singleton (p : unitInterval) :
    (bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) :=
  bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl

private lemma bernoulliMeasure_true_singleton (p : unitInterval) :
    bernoulliMeasure true false p {true} = (unitInterval.toNNReal p : ℝ≥0∞) :=
  bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)

private lemma bernoulliMeasure_false_singleton (p : unitInterval) :
    bernoulliMeasure true false p {false} =
      (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) :=
  bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl

private lemma bernoulliMeasure_map_not (p : unitInterval) :
    (bernoulliMeasure true false p).map not =
      bernoulliMeasure true false (unitInterval.symm p) := by
  rw [map_bernoulliMeasure true false not p]
  simp only [Bool.not_true, Bool.not_false, bernoulliMeasure_def, unitInterval.symm_symm, add_comm]

/-- The binary Kullback–Leibler divergence from any parameter `p` to itself is zero. -/
@[simp, grind =]
theorem binaryKL_self (p : unitInterval) : binaryKL p p = 0 := by simp [binaryKL_def]

/-- Binary Kullback–Leibler divergence vanishes if and only if the two parameters are equal. -/
@[simp, grind =]
theorem binaryKL_eq_zero_iff {p q : unitInterval} : binaryKL p q = 0 ↔ p = q := by
  rw [binaryKL_def, klDiv_eq_zero_iff]
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ by rw [h]⟩
  have htrue := congrArg (fun μ : Measure Bool ↦ μ.real {true}) h
  simpa only [bernoulliMeasure_true_real_singleton] using htrue

/-- Reflection symmetry of binary Kullback–Leibler divergence under `p ↦ 1 - p`. -/
theorem binaryKL_symm (p q : unitInterval) :
    binaryKL (unitInterval.symm p) (unitInterval.symm q) = binaryKL p q := by
  have hnot : Measurable (not : Bool → Bool) := fun _ _ ↦ trivial
  have hle (a b : unitInterval) :
      binaryKL (unitInterval.symm a) (unitInterval.symm b) ≤ binaryKL a b := by
    rw [binaryKL_def, ← bernoulliMeasure_map_not a, ← bernoulliMeasure_map_not b]
    exact klDiv_map_le _ _ hnot
  refine le_antisymm (hle p q) ?_
  simpa only [unitInterval.symm_symm] using hle (unitInterval.symm p) (unitInterval.symm q)

/-- Boundary evaluation of `binaryKL p 0`: zero at `p = 0` and `∞` for `p ≠ 0`. -/
theorem binaryKL_zero_right (p : unitInterval) :
    binaryKL p 0 = if p = 0 then 0 else ∞ := by
  split_ifs with hp
  · subst hp; exact binaryKL_self 0
  · rw [binaryKL_def]
    refine klDiv_of_not_ac fun hac ↦ ?_
    have hp0 : bernoulliMeasure true false p {true} = 0 := hac (by simp)
    rw [bernoulliMeasure_true_singleton, ENNReal.coe_eq_zero] at hp0
    exact hp (Subtype.ext (congrArg NNReal.toReal hp0))

/-- Boundary evaluation of `binaryKL p 1`: zero at `p = 1` and `∞` for `p ≠ 1`. -/
theorem binaryKL_one_right (p : unitInterval) :
    binaryKL p 1 = if p = 1 then 0 else ∞ := by
  rw [← binaryKL_symm p 1, unitInterval.symm_one, binaryKL_zero_right]
  simp [unitInterval.symm_eq_zero]

/-- Closed-form real expression for `binaryKL p q` when `0 < q < 1`. -/
theorem binaryKL_of_pos_of_lt_one (p : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    binaryKL p q = ENNReal.ofReal
      ((p : ℝ) * Real.log ((p : ℝ) / q) +
        (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q))) := by
  have hν : ∀ x : Bool, bernoulliMeasure true false q {x} ≠ 0 := by
    rintro (_ | _)
    · rw [bernoulliMeasure_false_singleton, ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]
      change (1 - (q : ℝ)) ≠ 0; linarith
    · rw [bernoulliMeasure_true_singleton, ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]
      exact hq0.ne'
  rw [binaryKL_def, TauCeti.klDiv_eq_ofReal_sum_log_singleton hν, Fintype.sum_bool]
  simp only [bernoulliMeasure_true_real_singleton, bernoulliMeasure_false_real_singleton,
    probReal_univ]
  ring_nf

/-- Whenever `0 < q < 1`, the binary Kullback–Leibler divergence `binaryKL p q` is finite. -/
theorem binaryKL_ne_top_of_pos_of_lt_one (p : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) : binaryKL p q ≠ ∞ := by
  rw [binaryKL_of_pos_of_lt_one p hq0 hq1]; exact ENNReal.ofReal_ne_top

/-- Boundary evaluation of `binaryKL 0 q` for `q < 1`. -/
theorem binaryKL_zero_left {q : unitInterval} (hq1 : (q : ℝ) < 1) :
    binaryKL 0 q = ENNReal.ofReal (-Real.log (1 - q)) := by
  rcases (unitInterval.nonneg q).eq_or_lt with hq0 | hq0
  · rw [show q = 0 from Subtype.ext hq0.symm]; simp
  · rw [binaryKL_of_pos_of_lt_one 0 hq0 hq1]
    simp [Real.log_inv, div_eq_mul_inv]

/-- Boundary evaluation of `binaryKL 1 q` for `0 < q`. -/
theorem binaryKL_one_left {q : unitInterval} (hq0 : 0 < (q : ℝ)) :
    binaryKL 1 q = ENNReal.ofReal (-Real.log q) := by
  have hsymm : (unitInterval.symm q : ℝ) < 1 := by rw [unitInterval.coe_symm_eq]; linarith
  rw [← binaryKL_symm 1 q, unitInterval.symm_one, binaryKL_zero_left hsymm,
    unitInterval.coe_symm_eq, sub_sub_cancel]

/-- **Binary Pinsker's inequality**: `2 (p - q)^2 ≤ binaryKL p q` for all `p, q : unitInterval`. -/
theorem ofReal_two_mul_sq_sub_le_binaryKL (p q : unitInterval) :
    ENNReal.ofReal (2 * ((p : ℝ) - q) ^ 2) ≤ binaryKL p q := by
  simpa only [bernoulliMeasure_true_real_singleton, binaryKL_def] using
    TauCeti.two_mul_sq_measureReal_sub_le_klDiv
      (μ := bernoulliMeasure true false p) (ν := bernoulliMeasure true false q)
      (measurableSet_singleton true)

end BinaryKL

section EventContraction

variable {α : Type*} [MeasurableSpace α]

/-- **Event data-processing contraction**: for probability measures `μ, ν` and any measurable
event `s`, the binary relative entropy between `μ(s)` and `ν(s)` is at most `klDiv μ ν`. -/
theorem binaryKL_measureReal_le_klDiv (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s) :
    binaryKL ⟨μ.real s, by simp⟩ ⟨ν.real s, by simp⟩ ≤ klDiv μ ν := by
  let ind : α → ℕ := s.indicator (fun _ ↦ 1)
  let toBool : ℕ → Bool := (· == 1)
  have hind : Measurable ind := measurable_const.indicator hs
  have htoBool : Measurable toBool := fun _ _ ↦ trivial
  have hmap (P : Measure α) [IsProbabilityMeasure P] :
      P.map (toBool ∘ ind) = bernoulliMeasure true false ⟨P.real s, by simp⟩ := by
    rw [← Measure.map_map htoBool hind,
      (hasLaw_indicator_bernoulliMeasure (1 : ℕ) hs.nullMeasurableSet (P := P)).map_eq,
      map_bernoulliMeasure]
    rfl
  rw [binaryKL_def, ← hmap μ, ← hmap ν]
  exact klDiv_map_le μ ν (htoBool.comp hind)

/-- If a measurable event `s` has probability `1` under `μ` and `0` under `ν`, then
`klDiv μ ν = ∞`. -/
theorem klDiv_eq_top_of_measureReal_eq_one_of_measureReal_eq_zero
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) (hμs : μ.real s = 1) (hνs : ν.real s = 0) :
    klDiv μ ν = ∞ := by
  have hle := binaryKL_measureReal_le_klDiv μ ν hs
  rw [show (⟨μ.real s, by simp⟩ : unitInterval) = 1 from Subtype.ext hμs,
    show (⟨ν.real s, by simp⟩ : unitInterval) = 0 from Subtype.ext hνs,
    binaryKL_zero_right] at hle
  simpa using hle

/-- High-probability event lower bound on relative entropy: if `μ.real s = 1` and `0 < ν.real s`
for a measurable event `s`, then `ENNReal.ofReal (-Real.log (ν.real s)) ≤ klDiv μ ν`. -/
theorem ofReal_neg_log_measureReal_le_klDiv
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) (hμs : μ.real s = 1) (hνs : 0 < ν.real s) :
    ENNReal.ofReal (-Real.log (ν.real s)) ≤ klDiv μ ν := by
  have hle := binaryKL_measureReal_le_klDiv μ ν hs
  rwa [show (⟨μ.real s, by simp⟩ : unitInterval) = 1 from Subtype.ext hμs,
    binaryKL_one_left hνs] at hle

/-- Extended-nonnegative high-probability event bound: if `μ.real s = 1` for a measurable event
`s`, then `(if ν.real s = 0 then ∞ else ENNReal.ofReal (-Real.log (ν.real s))) ≤ klDiv μ ν`. -/
theorem ite_neg_log_measureReal_le_klDiv
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) (hμs : μ.real s = 1) :
    (if ν.real s = 0 then ∞ else ENNReal.ofReal (-Real.log (ν.real s))) ≤ klDiv μ ν := by
  split_ifs with hν0
  · rw [klDiv_eq_top_of_measureReal_eq_one_of_measureReal_eq_zero hs hμs hν0]
  · exact ofReal_neg_log_measureReal_le_klDiv hs hμs
      (lt_of_le_of_ne measureReal_nonneg (Ne.symm hν0))

/-- Finite-divergence high-probability event bound: if `klDiv μ ν ≠ ∞` and `μ.real s = 1` for a
measurable event `s`, then `0 < ν.real s` and `-Real.log (ν.real s) ≤ (klDiv μ ν).toReal`. -/
theorem measureReal_pos_and_neg_log_le_toReal_klDiv
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) (hfin : klDiv μ ν ≠ ∞) (hμs : μ.real s = 1) :
    0 < ν.real s ∧ -Real.log (ν.real s) ≤ (klDiv μ ν).toReal := by
  have hνs : 0 < ν.real s := lt_of_le_of_ne measureReal_nonneg fun h0 ↦
    hfin (klDiv_eq_top_of_measureReal_eq_one_of_measureReal_eq_zero hs hμs h0.symm)
  exact ⟨hνs,
    (ENNReal.ofReal_le_iff_le_toReal hfin).mp (ofReal_neg_log_measureReal_le_klDiv hs hμs hνs)⟩

end EventContraction

/-! ### Hellinger affinity, squared Hellinger distance, and Pearson chi-squared divergence -/

section Defs

variable {α : Type*} [MeasurableSpace α]

/-- The Hellinger affinity (or Bhattacharyya coefficient) between measures `μ` and `ν`, defined
with respect to their sum `μ + ν` as
`∫ x, √((μ.rnDeriv (μ + ν) x).toReal * (ν.rnDeriv (μ + ν) x).toReal) ∂(μ + ν)`. -/
noncomputable def hellingerAffinity (μ ν : Measure α) : ℝ :=
  ∫ x, √((μ.rnDeriv (μ + ν) x).toReal * (ν.rnDeriv (μ + ν) x).toReal) ∂(μ + ν)

/-- Definitional integral formula for `hellingerAffinity`. -/
theorem hellingerAffinity_def (μ ν : Measure α) :
    hellingerAffinity μ ν =
      ∫ x, √((μ.rnDeriv (μ + ν) x).toReal * (ν.rnDeriv (μ + ν) x).toReal) ∂(μ + ν) := by rfl

/-- The squared Hellinger distance between measures `μ` and `ν`, defined with respect to their sum
`μ + ν` as
`∫ x, (√((μ.rnDeriv (μ + ν) x).toReal) - √((ν.rnDeriv (μ + ν) x).toReal)) ^ 2 ∂(μ + ν)`. -/
noncomputable def hellingerSq (μ ν : Measure α) : ℝ :=
  ∫ x, (√((μ.rnDeriv (μ + ν) x).toReal) - √((ν.rnDeriv (μ + ν) x).toReal)) ^ 2 ∂(μ + ν)

/-- Definitional integral formula for `hellingerSq`. -/
theorem hellingerSq_def (μ ν : Measure α) :
    hellingerSq μ ν =
      ∫ x, (√((μ.rnDeriv (μ + ν) x).toReal) - √((ν.rnDeriv (μ + ν) x).toReal)) ^ 2
        ∂(μ + ν) := by rfl

/-- The Pearson `χ²`-divergence between measures `μ` and `ν`, valued in `ℝ≥0∞`: equal to
`∫⁻ x, ENNReal.ofReal (((μ.rnDeriv ν x).toReal - 1) ^ 2) ∂ν` when `μ ≪ ν`, and `∞` otherwise. -/
noncomputable def chiSqDiv (μ ν : Measure α) : ℝ≥0∞ := by
  classical
  exact if μ ≪ ν then ∫⁻ x, ENNReal.ofReal (((μ.rnDeriv ν x).toReal - 1) ^ 2) ∂ν else ∞

/-- Definitional formula for `chiSqDiv`. -/
theorem chiSqDiv_def (μ ν : Measure α) :
    chiSqDiv μ ν =
      (by classical exact
        if μ ≪ ν then ∫⁻ x, ENNReal.ofReal (((μ.rnDeriv ν x).toReal - 1) ^ 2) ∂ν else ∞) := by rfl

/-- When `μ ≪ ν`, `chiSqDiv μ ν` is the Lebesgue integral of `((μ.rnDeriv ν x).toReal - 1) ^ 2`
against `ν`. -/
theorem chiSqDiv_of_ac {μ ν : Measure α} (h : μ ≪ ν) :
    chiSqDiv μ ν = ∫⁻ x, ENNReal.ofReal (((μ.rnDeriv ν x).toReal - 1) ^ 2) ∂ν := by
  classical rw [chiSqDiv_def, ite_eq_left h]

/-- When `μ` is not absolutely continuous with respect to `ν`, `chiSqDiv μ ν = ∞`. -/
@[simp, grind =]
theorem chiSqDiv_of_not_ac {μ ν : Measure α} (h : ¬ μ ≪ ν) : chiSqDiv μ ν = ∞ := by
  classical rw [chiSqDiv_def, ite_eq_right h]

/-- The Pearson `χ²`-divergence from any `σ`-finite measure to itself is zero. -/
@[simp, grind =]
theorem chiSqDiv_self (μ : Measure α) [SigmaFinite μ] : chiSqDiv μ μ = 0 := by
  rw [chiSqDiv_of_ac Measure.AbsolutelyContinuous.rfl, lintegral_eq_zero_iff (by fun_prop)]
  filter_upwards [μ.rnDeriv_self] with x hx
  simp [hx]

/-- For `σ`-finite measures `μ` and `ν`, `chiSqDiv μ ν = 0` if and only if `μ = ν`. -/
@[simp, grind =]
theorem chiSqDiv_eq_zero_iff {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν] :
    chiSqDiv μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ chiSqDiv_self ν⟩
  have hμν : μ ≪ ν := by by_contra hnac; simp [chiSqDiv_of_not_ac hnac] at h
  rw [chiSqDiv_of_ac hμν, lintegral_eq_zero_iff (by fun_prop)] at h
  refine (Measure.rnDeriv_eq_one_iff_eq hμν).mp ?_
  filter_upwards [h] with x hx
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx
  have hsq : ((μ.rnDeriv ν x).toReal - 1) ^ 2 = 0 := le_antisymm hx (sq_nonneg _)
  exact (ENNReal.toReal_eq_one_iff _).mp (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Symmetry of Hellinger affinity. -/
theorem hellingerAffinity_comm (μ ν : Measure α) :
    hellingerAffinity μ ν = hellingerAffinity ν μ := by
  rw [hellingerAffinity_def, hellingerAffinity_def, add_comm μ ν]; congr with x; rw [mul_comm]

/-- Hellinger affinity is always nonnegative. -/
theorem hellingerAffinity_nonneg (μ ν : Measure α) : 0 ≤ hellingerAffinity μ ν :=
  integral_nonneg fun _ ↦ Real.sqrt_nonneg _

/-- The squared Hellinger distance from any measure to itself is zero. -/
@[simp, grind =]
theorem hellingerSq_self (μ : Measure α) : hellingerSq μ μ = 0 := by simp [hellingerSq_def]

/-- Symmetry of squared Hellinger distance. -/
theorem hellingerSq_comm (μ ν : Measure α) : hellingerSq μ ν = hellingerSq ν μ := by
  rw [hellingerSq_def, hellingerSq_def, add_comm μ ν]; congr with x; ring

/-- Squared Hellinger distance is always nonnegative. -/
theorem hellingerSq_nonneg (μ ν : Measure α) : 0 ≤ hellingerSq μ ν :=
  integral_nonneg fun _ ↦ sq_nonneg _

end Defs

/-! ### Dominating-measure invariance and Le Cam Hellinger–total-variation bounds -/

section HellingerHelpers

variable {α : Type*} [MeasurableSpace α]

private lemma sq_sqrt_sub_sqrt_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (√a - √b) ^ 2 = a + b - 2 * √(a * b) := by
  rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc, ← Real.sqrt_mul ha]; ring

private lemma sq_sqrt_add_sqrt_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (√a + √b) ^ 2 = a + b + 2 * √(a * b) := by
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc, ← Real.sqrt_mul ha]; ring

private lemma sqrt_mul_le_half_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a * b) ≤ (a + b) / 2 := by
  have hsq : 0 ≤ (√a - √b) ^ 2 := sq_nonneg _
  rw [sq_sqrt_sub_sqrt_eq ha hb] at hsq; linarith

private lemma sub_eq_sqrt_sub_mul_sqrt_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a - b = (√a - √b) * (√a + √b) := by
  conv_lhs => rw [← Real.sq_sqrt ha, ← Real.sq_sqrt hb]
  ring

private lemma integrable_sqrt_rnDeriv_mul (μ ν ξ : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun x ↦ √((μ.rnDeriv ξ x).toReal * (ν.rnDeriv ξ x).toReal)) ξ := by
  refine (((Measure.integrable_toReal_rnDeriv (μ := μ)).add
    (Measure.integrable_toReal_rnDeriv (μ := ν))).div_const 2).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact sqrt_mul_le_half_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma integrable_sq_sqrt_rnDeriv_sub (μ ν ξ : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun x ↦ (√((μ.rnDeriv ξ x).toReal) - √((ν.rnDeriv ξ x).toReal)) ^ 2) ξ := by
  refine (((Measure.integrable_toReal_rnDeriv (μ := μ)).add
    (Measure.integrable_toReal_rnDeriv (μ := ν))).sub
    ((integrable_sqrt_rnDeriv_mul μ ν ξ).const_mul 2)).congr ?_
  filter_upwards with x
  exact (sq_sqrt_sub_sqrt_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg).symm

private lemma integrable_sq_sqrt_rnDeriv_add (μ ν ξ : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun x ↦ (√((μ.rnDeriv ξ x).toReal) + √((ν.rnDeriv ξ x).toReal)) ^ 2) ξ := by
  refine (((Measure.integrable_toReal_rnDeriv (μ := μ)).add
    (Measure.integrable_toReal_rnDeriv (μ := ν))).add
    ((integrable_sqrt_rnDeriv_mul μ ν ξ).const_mul 2)).congr ?_
  filter_upwards with x
  exact (sq_sqrt_add_sqrt_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg).symm

private lemma integral_sq_sqrt_rnDeriv_add_sum (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∫ x, (√((μ.rnDeriv (μ + ν) x).toReal) + √((ν.rnDeriv (μ + ν) x).toReal)) ^ 2 ∂(μ + ν) =
      μ.real univ + ν.real univ + 2 * hellingerAffinity μ ν := by
  set ρ := μ + ν
  have hμ_int : Integrable (fun x ↦ (μ.rnDeriv ρ x).toReal) ρ := Measure.integrable_toReal_rnDeriv
  have hν_int : Integrable (fun x ↦ (ν.rnDeriv ρ x).toReal) ρ := Measure.integrable_toReal_rnDeriv
  have hcongr : (fun x ↦ (√((μ.rnDeriv ρ x).toReal) + √((ν.rnDeriv ρ x).toReal)) ^ 2) =
      fun x ↦ (μ.rnDeriv ρ x).toReal + (ν.rnDeriv ρ x).toReal +
        2 * √((μ.rnDeriv ρ x).toReal * (ν.rnDeriv ρ x).toReal) :=
    funext fun _ ↦ sq_sqrt_add_sqrt_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [hcongr, integral_add ?_ ((integrable_sqrt_rnDeriv_mul μ ν ρ).const_mul 2),
    integral_add hμ_int hν_int, integral_const_mul,
    Measure.integral_toReal_rnDeriv (Measure.AbsolutelyContinuous.rfl.add_right ν),
    Measure.integral_toReal_rnDeriv (Measure.AbsolutelyContinuous.rfl.add_right' μ),
    ← hellingerAffinity_def]
  exact hμ_int.add hν_int

end HellingerHelpers

section HellingerFinite

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- **Dominating-measure invariance of Hellinger affinity**: for any `σ`-finite measure `ξ`
dominating both finite measures `μ` and `ν`, `hellingerAffinity μ ν` equals
`∫ x, √((μ.rnDeriv ξ x).toReal * (ν.rnDeriv ξ x).toReal) ∂ξ`. -/
theorem hellingerAffinity_eq_integral_of_ac {ξ : Measure α} [SigmaFinite ξ]
    (hμ : μ ≪ ξ) (hν : ν ≪ ξ) :
    hellingerAffinity μ ν =
      ∫ x, √((μ.rnDeriv ξ x).toReal * (ν.rnDeriv ξ x).toReal) ∂ξ := by
  set ρ := μ + ν
  have hμρ : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνρ : ν ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' μ
  have hchain : ∀ᵐ x ∂ξ,
      √((μ.rnDeriv ξ x).toReal * (ν.rnDeriv ξ x).toReal) =
        (ρ.rnDeriv ξ x).toReal *
          √((μ.rnDeriv ρ x).toReal * (ν.rnDeriv ρ x).toReal) := by
    filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := ξ) hμρ,
      Measure.rnDeriv_mul_rnDeriv (κ := ξ) hνρ] with x hxμ hxν
    rw [show (μ.rnDeriv ξ x).toReal = (μ.rnDeriv ρ x).toReal * (ρ.rnDeriv ξ x).toReal by
        rw [← hxμ, Pi.mul_apply, ENNReal.toReal_mul],
      show (ν.rnDeriv ξ x).toReal = (ν.rnDeriv ρ x).toReal * (ρ.rnDeriv ξ x).toReal by
        rw [← hxν, Pi.mul_apply, ENNReal.toReal_mul]]
    calc √(((μ.rnDeriv ρ x).toReal * (ρ.rnDeriv ξ x).toReal) *
            ((ν.rnDeriv ρ x).toReal * (ρ.rnDeriv ξ x).toReal))
        = √(((μ.rnDeriv ρ x).toReal * (ν.rnDeriv ρ x).toReal) * (ρ.rnDeriv ξ x).toReal ^ 2) := by
            ring_nf
      _ = √((μ.rnDeriv ρ x).toReal * (ν.rnDeriv ρ x).toReal) * √((ρ.rnDeriv ξ x).toReal ^ 2) :=
            Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _
      _ = (ρ.rnDeriv ξ x).toReal * √((μ.rnDeriv ρ x).toReal * (ν.rnDeriv ρ x).toReal) := by
            rw [Real.sqrt_sq ENNReal.toReal_nonneg, mul_comm]
  rw [integral_congr_ae hchain, integral_toReal_rnDeriv_mul (hμ.add_left hν),
    ← hellingerAffinity_def]

/-- **Dominating-measure invariance of squared Hellinger distance**: for any `σ`-finite measure
`ξ` dominating both finite measures `μ` and `ν`, `hellingerSq μ ν` equals
`∫ x, (√((μ.rnDeriv ξ x).toReal) - √((ν.rnDeriv ξ x).toReal)) ^ 2 ∂ξ`. -/
theorem hellingerSq_eq_integral_of_ac {ξ : Measure α} [SigmaFinite ξ]
    (hμ : μ ≪ ξ) (hν : ν ≪ ξ) :
    hellingerSq μ ν =
      ∫ x, (√((μ.rnDeriv ξ x).toReal) - √((ν.rnDeriv ξ x).toReal)) ^ 2 ∂ξ := by
  set ρ := μ + ν
  have hμρ : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνρ : ν ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' μ
  have hchain : ∀ᵐ x ∂ξ,
      (√((μ.rnDeriv ξ x).toReal) - √((ν.rnDeriv ξ x).toReal)) ^ 2 =
        (ρ.rnDeriv ξ x).toReal *
          (√((μ.rnDeriv ρ x).toReal) - √((ν.rnDeriv ρ x).toReal)) ^ 2 := by
    filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := ξ) hμρ,
      Measure.rnDeriv_mul_rnDeriv (κ := ξ) hνρ] with x hxμ hxν
    rw [show (μ.rnDeriv ξ x).toReal = (μ.rnDeriv ρ x).toReal * (ρ.rnDeriv ξ x).toReal by
        rw [← hxμ, Pi.mul_apply, ENNReal.toReal_mul],
      show (ν.rnDeriv ξ x).toReal = (ν.rnDeriv ρ x).toReal * (ρ.rnDeriv ξ x).toReal by
        rw [← hxν, Pi.mul_apply, ENNReal.toReal_mul],
      Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg,
      ← sub_mul, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, mul_comm]
  rw [integral_congr_ae hchain, integral_toReal_rnDeriv_mul (hμ.add_left hν), ← hellingerSq_def]

variable (μ) in
/-- The Hellinger affinity of a finite measure with itself equals its total mass `μ.real univ`. -/
@[simp, grind =]
theorem hellingerAffinity_self : hellingerAffinity μ μ = μ.real univ := by
  rw [hellingerAffinity_eq_integral_of_ac Measure.AbsolutelyContinuous.rfl
    Measure.AbsolutelyContinuous.rfl]
  simp_rw [Real.sqrt_mul_self (ENNReal.toReal_nonneg (a := μ.rnDeriv μ _))]
  exact Measure.integral_toReal_rnDeriv Measure.AbsolutelyContinuous.rfl

variable (μ ν) in
/-- Algebraic relation between squared Hellinger distance and Hellinger affinity for finite
measures: `hellingerSq μ ν = μ.real univ + ν.real univ - 2 * hellingerAffinity μ ν`. -/
theorem hellingerSq_eq_add_sub_two_mul_hellingerAffinity :
    hellingerSq μ ν = μ.real univ + ν.real univ - 2 * hellingerAffinity μ ν := by
  set ρ := μ + ν
  have hμ_int : Integrable (fun x ↦ (μ.rnDeriv ρ x).toReal) ρ := Measure.integrable_toReal_rnDeriv
  have hν_int : Integrable (fun x ↦ (ν.rnDeriv ρ x).toReal) ρ := Measure.integrable_toReal_rnDeriv
  have hcongr : (fun x ↦ (√((μ.rnDeriv ρ x).toReal) - √((ν.rnDeriv ρ x).toReal)) ^ 2) =
      fun x ↦ (μ.rnDeriv ρ x).toReal + (ν.rnDeriv ρ x).toReal -
        2 * √((μ.rnDeriv ρ x).toReal * (ν.rnDeriv ρ x).toReal) :=
    funext fun _ ↦ sq_sqrt_sub_sqrt_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [hellingerSq_def, hcongr, integral_sub ?_ ((integrable_sqrt_rnDeriv_mul μ ν ρ).const_mul 2),
    integral_add hμ_int hν_int, integral_const_mul,
    Measure.integral_toReal_rnDeriv (Measure.AbsolutelyContinuous.rfl.add_right ν),
    Measure.integral_toReal_rnDeriv (Measure.AbsolutelyContinuous.rfl.add_right' μ),
    ← hellingerAffinity_def]
  exact hμ_int.add hν_int

/-- For finite measures `μ` and `ν`, `hellingerSq μ ν = 0` if and only if `μ = ν`. -/
@[simp, grind =]
theorem hellingerSq_eq_zero_iff : hellingerSq μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hellingerSq_self ν⟩
  set ρ := μ + ν
  rw [hellingerSq_def, integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    (integrable_sq_sqrt_rnDeriv_sub μ ν ρ)] at h
  have hrn : μ.rnDeriv ρ =ᵐ[ρ] ν.rnDeriv ρ := by
    filter_upwards [h, μ.rnDeriv_ne_top ρ, ν.rnDeriv_ne_top ρ] with x hx hμtop hνtop
    have hsqrt : √((μ.rnDeriv ρ x).toReal) = √((ν.rnDeriv ρ x).toReal) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    have hreal : (μ.rnDeriv ρ x).toReal = (ν.rnDeriv ρ x).toReal := by
      rw [← Real.sq_sqrt (ENNReal.toReal_nonneg (a := μ.rnDeriv ρ x)),
        ← Real.sq_sqrt (ENNReal.toReal_nonneg (a := ν.rnDeriv ρ x)), hsqrt]
    exact (ENNReal.toReal_eq_toReal_iff' hμtop hνtop).mp hreal
  rw [← Measure.withDensity_rnDeriv_eq μ ρ (Measure.AbsolutelyContinuous.rfl.add_right ν),
    ← Measure.withDensity_rnDeriv_eq ν ρ (Measure.AbsolutelyContinuous.rfl.add_right' μ)]
  exact withDensity_congr_ae hrn

private lemma tvDist_eq_integral_abs_sub_rnDeriv_of_ac {ξ : Measure α} [SigmaFinite ξ]
    (hμ : μ ≪ ξ) (hν : ν ≪ ξ) :
    tvDist μ ν = ∫ x, |(μ.rnDeriv ξ x).toReal - (ν.rnDeriv ξ x).toReal| ∂ξ := by
  set s := {x | μ.rnDeriv ξ x ≤ ν.rnDeriv ξ x}
  have hs : MeasurableSet s := measurableSet_le (μ.measurable_rnDeriv ξ) (ν.measurable_rnDeriv ξ)
  have h_hahn : IsHahnDecomposition μ ν s := by
    refine ⟨hs, Measure.le_iff.mpr fun t ht ↦ ?_, Measure.le_iff.mpr fun t ht ↦ ?_⟩
    · rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        ← Measure.setLIntegral_rnDeriv' hμ (ht.inter hs),
        ← Measure.setLIntegral_rnDeriv' hν (ht.inter hs)]
      exact setLIntegral_mono (ν.measurable_rnDeriv ξ) fun x hx ↦ hx.2
    · rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        ← Measure.setLIntegral_rnDeriv' hν (ht.inter hs.compl),
        ← Measure.setLIntegral_rnDeriv' hμ (ht.inter hs.compl)]
      exact setLIntegral_mono (μ.measurable_rnDeriv ξ) fun x hx ↦ le_of_not_ge hx.2
  have hμ_int : Integrable (fun x ↦ (μ.rnDeriv ξ x).toReal) ξ := Measure.integrable_toReal_rnDeriv
  have hν_int : Integrable (fun x ↦ (ν.rnDeriv ξ x).toReal) ξ := Measure.integrable_toReal_rnDeriv
  rw [h_hahn.tvDist_eq, ← Measure.setIntegral_toReal_rnDeriv hν s,
    ← Measure.setIntegral_toReal_rnDeriv hμ s, ← Measure.setIntegral_toReal_rnDeriv hμ sᶜ,
    ← Measure.setIntegral_toReal_rnDeriv hν sᶜ,
    ← integral_sub hν_int.integrableOn hμ_int.integrableOn,
    ← integral_sub hμ_int.integrableOn hν_int.integrableOn]
  have hs_eq : ∫ x in s, ((ν.rnDeriv ξ x).toReal - (μ.rnDeriv ξ x).toReal) ∂ξ =
      ∫ x in s, |(μ.rnDeriv ξ x).toReal - (ν.rnDeriv ξ x).toReal| ∂ξ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae (ν.rnDeriv_ne_top ξ)] with x hxs hνtop
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hνtop hxs))]
  have hsc_eq : ∫ x in sᶜ, ((μ.rnDeriv ξ x).toReal - (ν.rnDeriv ξ x).toReal) ∂ξ =
      ∫ x in sᶜ, |(μ.rnDeriv ξ x).toReal - (ν.rnDeriv ξ x).toReal| ∂ξ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hs.compl,
      ae_restrict_of_ae (μ.rnDeriv_ne_top ξ)] with x hxsc hμtop
    rw [abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hμtop (le_of_not_ge hxsc)))]
  rw [hs_eq, hsc_eq]
  exact integral_add_compl hs (hμ_int.sub hν_int).abs

variable (μ ν) in
/-- **Le Cam's lower total-variation bound**: for all finite measures `μ` and `ν`,
`hellingerSq μ ν ≤ tvDist μ ν`. -/
theorem hellingerSq_le_tvDist : hellingerSq μ ν ≤ tvDist μ ν := by
  set ρ := μ + ν
  rw [hellingerSq_def,
    tvDist_eq_integral_abs_sub_rnDeriv_of_ac (Measure.AbsolutelyContinuous.rfl.add_right ν)
      (Measure.AbsolutelyContinuous.rfl.add_right' μ)]
  refine integral_mono (integrable_sq_sqrt_rnDeriv_sub μ ν ρ)
    ((Measure.integrable_toReal_rnDeriv (μ := μ)).sub
      (Measure.integrable_toReal_rnDeriv (μ := ν))).abs fun x ↦ ?_
  set a := (μ.rnDeriv ρ x).toReal
  set b := (ν.rnDeriv ρ x).toReal
  have habs_le : |√a - √b| ≤ √a + √b :=
    abs_le.mpr ⟨by linarith [Real.sqrt_nonneg a], by linarith [Real.sqrt_nonneg b]⟩
  calc (√a - √b) ^ 2
      = |√a - √b| * |√a - √b| := by rw [← sq_abs, sq]
    _ ≤ |√a - √b| * (√a + √b) := mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)
    _ = |√a - √b| * |√a + √b| := by
        rw [abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
    _ = |a - b| := by
        rw [← abs_mul, ← sub_eq_sqrt_sub_mul_sqrt_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]

end HellingerFinite

section HellingerProbability

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν]

variable (μ ν) in
/-- For probability measures `μ` and `ν`, `hellingerSq μ ν = 2 * (1 - hellingerAffinity μ ν)`. -/
theorem hellingerSq_eq_two_mul_one_sub_hellingerAffinity :
    hellingerSq μ ν = 2 * (1 - hellingerAffinity μ ν) := by
  rw [hellingerSq_eq_add_sub_two_mul_hellingerAffinity, probReal_univ, probReal_univ]; ring

variable (μ ν) in
/-- For probability measures `μ` and `ν`, the Hellinger affinity satisfies
`hellingerAffinity μ ν ≤ 1`. -/
theorem hellingerAffinity_le_one : hellingerAffinity μ ν ≤ 1 := by
  have h0 := hellingerSq_nonneg μ ν
  rw [hellingerSq_eq_two_mul_one_sub_hellingerAffinity] at h0; linarith

variable (μ ν) in
/-- For probability measures `μ` and `ν`, the squared Hellinger distance satisfies
`hellingerSq μ ν ≤ 2`. -/
theorem hellingerSq_le_two : hellingerSq μ ν ≤ 2 := by
  linarith [hellingerAffinity_nonneg μ ν, hellingerSq_eq_two_mul_one_sub_hellingerAffinity μ ν]

private lemma sq_integral_mul_le_integral_sq_mul_integral_sq (ρ : Measure α) {f g : α → ℝ}
    (hf2 : Integrable (fun x ↦ f x ^ 2) ρ) (hg2 : Integrable (fun x ↦ g x ^ 2) ρ)
    (hfg : Integrable (fun x ↦ f x * g x) ρ) :
    (∫ x, f x * g x ∂ρ) ^ 2 ≤ (∫ x, f x ^ 2 ∂ρ) * (∫ x, g x ^ 2 ∂ρ) := by
  set A := ∫ x, f x ^ 2 ∂ρ; set B := ∫ x, g x ^ 2 ∂ρ; set C := ∫ x, f x * g x ∂ρ
  rcases (integral_nonneg (f := fun x ↦ g x ^ 2) fun _ ↦ sq_nonneg (g _)).eq_or_lt with hB_eq | hB_pos
  · have hg_ae : (fun x ↦ g x ^ 2) =ᵐ[ρ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hg2).mp hB_eq.symm
    have hfg_ae : (fun x ↦ f x * g x) =ᵐ[ρ] 0 :=
      hg_ae.mono fun x hx ↦ by simp [sq_eq_zero_iff.mp hx]
    have hC0 : C = 0 := by dsimp [C]; rw [integral_congr_ae hfg_ae]; simp
    dsimp [B]; rw [hC0, ← hB_eq]; simp
  · have hquad_nonneg : 0 ≤ B ^ 2 * A - 2 * B * C * C + C ^ 2 * B := by
      have hquad_eq : (fun x ↦ (B * f x - C * g x) ^ 2) =
          fun x ↦ B ^ 2 * f x ^ 2 - 2 * B * C * (f x * g x) + C ^ 2 * g x ^ 2 := by ext x; ring
      calc 0 ≤ ∫ x, (B * f x - C * g x) ^ 2 ∂ρ := integral_nonneg fun _ ↦ sq_nonneg _
        _ = B ^ 2 * A - 2 * B * C * C + C ^ 2 * B := by
          rw [hquad_eq, integral_add ?_ (hg2.const_mul (C ^ 2)),
            integral_sub (hf2.const_mul (B ^ 2)) (hfg.const_mul (2 * B * C)),
            integral_const_mul, integral_const_mul, integral_const_mul]
          exact (hf2.const_mul (B ^ 2)).sub (hfg.const_mul (2 * B * C))
    have hsub : 0 ≤ A * B - C ^ 2 := nonneg_of_mul_nonneg_right (by linarith) hB_pos
    linarith

variable (μ ν) in
/-- **Le Cam's upper total-variation bound** in terms of Hellinger affinity: for probability
measures `μ` and `ν`, `tvDist μ ν ^ 2 ≤ 4 * (1 - hellingerAffinity μ ν ^ 2)`. -/
theorem tvDist_sq_le_four_mul_one_sub_sq_hellingerAffinity :
    tvDist μ ν ^ 2 ≤ 4 * (1 - hellingerAffinity μ ν ^ 2) := by
  set ρ := μ + ν
  let f : α → ℝ := fun x ↦ |√((μ.rnDeriv ρ x).toReal) - √((ν.rnDeriv ρ x).toReal)|
  let g : α → ℝ := fun x ↦ √((μ.rnDeriv ρ x).toReal) + √((ν.rnDeriv ρ x).toReal)
  have hf2_eq : (fun x ↦ f x ^ 2) =
      fun x ↦ (√((μ.rnDeriv ρ x).toReal) - √((ν.rnDeriv ρ x).toReal)) ^ 2 := by
    ext x; exact sq_abs _
  have hfg_eq : (fun x ↦ f x * g x) =
      fun x ↦ |(μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal| := by
    ext x
    dsimp [f, g]
    rw [sub_eq_sqrt_sub_mul_sqrt_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, abs_mul,
      abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq ρ
    (hf2_eq ▸ integrable_sq_sqrt_rnDeriv_sub μ ν ρ) (integrable_sq_sqrt_rnDeriv_add μ ν ρ)
    (hfg_eq ▸ ((Measure.integrable_toReal_rnDeriv (μ := μ)).sub
      (Measure.integrable_toReal_rnDeriv (μ := ν))).abs)
  rw [hfg_eq,
    ← tvDist_eq_integral_abs_sub_rnDeriv_of_ac (Measure.AbsolutelyContinuous.rfl.add_right ν)
      (Measure.AbsolutelyContinuous.rfl.add_right' μ),
    hf2_eq, ← hellingerSq_def, hellingerSq_eq_two_mul_one_sub_hellingerAffinity] at hcs
  have hg2_val : ∫ x, g x ^ 2 ∂ρ = 2 * (1 + hellingerAffinity μ ν) := by
    dsimp [g, ρ]; rw [integral_sq_sqrt_rnDeriv_add_sum, probReal_univ, probReal_univ]; ring
  rw [hg2_val] at hcs
  linarith

variable (μ ν) in
/-- **Le Cam's upper total-variation bound** in terms of squared Hellinger distance: for
probability measures `μ` and `ν`, `tvDist μ ν ^ 2 ≤ hellingerSq μ ν * (4 - hellingerSq μ ν)`. -/
theorem tvDist_sq_le_hellingerSq_mul_four_sub :
    tvDist μ ν ^ 2 ≤ hellingerSq μ ν * (4 - hellingerSq μ ν) := by
  refine (tvDist_sq_le_four_mul_one_sub_sq_hellingerAffinity μ ν).trans_eq ?_
  rw [hellingerSq_eq_two_mul_one_sub_hellingerAffinity]; ring

end HellingerProbability

/-! ### Hellinger, Bhattacharyya, Bretagnolle–Huber, Le Cam testing, and chi-squared bounds -/

section DivergenceHierarchyFinite

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private lemma sq_sqrt_sub_one_le_klFun {u : ℝ} (hu : 0 ≤ u) : (√u - 1) ^ 2 ≤ klFun u := by
  have h := TauCeti.sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub zero_lt_one hu
  simp only [Real.sqrt_one, Real.log_one, mul_zero, sub_zero, zero_add, mul_one] at h
  rw [klFun_apply]; linarith

private lemma klFun_le_sq_sub_one {u : ℝ} (hu : 0 ≤ u) : klFun u ≤ (u - 1) ^ 2 := by
  have h := TauCeti.mul_log_sub_mul_log_sub_le_sq_div zero_lt_one hu
  simp only [Real.log_one, mul_zero, sub_zero, zero_add, mul_one, div_one] at h
  rw [klFun_apply]; linarith

variable (μ ν) in
/-- For all finite measures `μ` and `ν`, `ENNReal.ofReal (hellingerSq μ ν) ≤ klDiv μ ν`. -/
theorem ofReal_hellingerSq_le_klDiv : ENNReal.ofReal (hellingerSq μ ν) ≤ klDiv μ ν := by
  by_cases hμν : μ ≪ ν; swap; · simp [hμν]
  have hae : (fun x ↦ (√((μ.rnDeriv ν x).toReal) - √((ν.rnDeriv ν x).toReal)) ^ 2) =ᵐ[ν]
      fun x ↦ (√((μ.rnDeriv ν x).toReal) - 1) ^ 2 := by
    filter_upwards [ν.rnDeriv_self] with x hx
    simp [hx]
  have hint : Integrable (fun x ↦ (√((μ.rnDeriv ν x).toReal) - 1) ^ 2) ν :=
    (integrable_sq_sqrt_rnDeriv_sub μ ν ν).congr hae
  rw [hellingerSq_eq_integral_of_ac hμν Measure.AbsolutelyContinuous.rfl,
    integral_congr_ae hae,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _),
    klDiv_eq_lintegral_klFun_of_ac hμν]
  exact lintegral_mono fun x ↦
    ENNReal.ofReal_le_ofReal (sq_sqrt_sub_one_le_klFun ENNReal.toReal_nonneg)

variable (μ ν) in
/-- For all finite measures `μ` and `ν`, `klDiv μ ν ≤ chiSqDiv μ ν`. -/
theorem klDiv_le_chiSqDiv : klDiv μ ν ≤ chiSqDiv μ ν := by
  by_cases hμν : μ ≪ ν; swap; · rw [klDiv_of_not_ac hμν, chiSqDiv_of_not_ac hμν]
  rw [klDiv_eq_lintegral_klFun_of_ac hμν, chiSqDiv_of_ac hμν]
  exact lintegral_mono fun x ↦
    ENNReal.ofReal_le_ofReal (klFun_le_sq_sub_one ENNReal.toReal_nonneg)

end DivergenceHierarchyFinite

section DivergenceHierarchyProbability

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν]

private lemma mul_exp_neg_half_mul_log {r : ℝ} (hr : 0 ≤ r) :
    r * Real.exp (-(2⁻¹ * Real.log r)) = √r := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  · have hsqrt : 0 < √r := Real.sqrt_pos.mpr hr
    have hlog : Real.log r = 2 * Real.log (√r) := by
      conv_lhs => rw [← Real.sq_sqrt hr.le, Real.log_pow, Nat.cast_ofNat]
    calc r * Real.exp (-(2⁻¹ * Real.log r))
        = Real.exp (Real.log r) * Real.exp (-(2⁻¹ * Real.log r)) := by rw [Real.exp_log hr]
      _ = Real.exp (Real.log r + -(2⁻¹ * Real.log r)) := (Real.exp_add _ _).symm
      _ = Real.exp (Real.log (√r)) := by congr 1; rw [hlog]; ring
      _ = √r := Real.exp_log hsqrt

private lemma exp_integral_le_integral_exp (P : Measure α) [IsProbabilityMeasure P]
    {g : α → ℝ} (hg : Integrable g P) (heg : Integrable (fun x ↦ Real.exp (g x)) P) :
    Real.exp (∫ x, g x ∂P) ≤ ∫ x, Real.exp (g x) ∂P := by
  set m := ∫ x, g x ∂P
  have h1g : Integrable (fun x ↦ 1 + g x) P := (integrable_const 1).add hg
  have hlin : Integrable (fun x ↦ Real.exp m * (1 + g x - m)) P :=
    (h1g.sub (integrable_const m)).const_mul (Real.exp m)
  have hlhs : ∫ x, Real.exp m * (1 + g x - m) ∂P = Real.exp m := by
    rw [integral_const_mul, integral_sub h1g (integrable_const m),
      integral_add (integrable_const 1) hg, integral_const, integral_const, probReal_univ,
      smul_eq_mul, smul_eq_mul]
    change Real.exp m * (1 * 1 + m - 1 * m) = Real.exp m; ring
  rw [← hlhs]
  refine integral_mono hlin heg fun x ↦ ?_
  calc Real.exp m * (1 + g x - m)
      = Real.exp m * (g x - m + 1) := by ring
    _ ≤ Real.exp m * Real.exp (g x - m) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp (g x - m)) (Real.exp_pos m).le
    _ = Real.exp (g x) := by rw [← Real.exp_add]; ring_nf

private lemma exp_neg_half_mul_toReal_klDiv_le_hellingerAffinity (hfin : klDiv μ ν ≠ ∞) :
    Real.exp (-(2⁻¹ * (klDiv μ ν).toReal)) ≤ hellingerAffinity μ ν := by
  obtain ⟨hμν, hllr⟩ := klDiv_ne_top_iff.mp hfin
  have hae : (fun x ↦ √((μ.rnDeriv ν x).toReal * (ν.rnDeriv ν x).toReal)) =ᵐ[ν]
      fun x ↦ √((μ.rnDeriv ν x).toReal) := by
    filter_upwards [ν.rnDeriv_self] with x hx
    simp [hx]
  have hsqrt_int : Integrable (fun x ↦ √((μ.rnDeriv ν x).toReal)) ν :=
    (integrable_sqrt_rnDeriv_mul μ ν ν).congr hae
  have hprod_eq : (fun x ↦ (μ.rnDeriv ν x).toReal * Real.exp (-(2⁻¹ * llr μ ν x))) =
      fun x ↦ √((μ.rnDeriv ν x).toReal) :=
    funext fun _ ↦ mul_exp_neg_half_mul_log ENNReal.toReal_nonneg
  have hexp_int : Integrable (fun x ↦ Real.exp (-(2⁻¹ * llr μ ν x))) μ :=
    (integrable_toReal_rnDeriv_mul_iff hμν).mp (hprod_eq.symm ▸ hsqrt_int)
  have haff_eq : hellingerAffinity μ ν = ∫ x, Real.exp (-(2⁻¹ * llr μ ν x)) ∂μ := by
    rw [hellingerAffinity_eq_integral_of_ac hμν Measure.AbsolutelyContinuous.rfl,
      integral_congr_ae hae, ← hprod_eq, integral_toReal_rnDeriv_mul hμν]
  have hg_int : Integrable (fun x ↦ -(2⁻¹ * llr μ ν x)) μ := (hllr.const_mul 2⁻¹).neg
  have hg_mean : ∫ x, -(2⁻¹ * llr μ ν x) ∂μ = -(2⁻¹ * (klDiv μ ν).toReal) := by
    rw [integral_neg, integral_const_mul, ← toReal_klDiv_of_measure_eq hμν (by simp)]
  rw [haff_eq, ← hg_mean]
  exact exp_integral_le_integral_exp μ hg_int hexp_int

/-- Whenever `klDiv μ ν ≠ ∞` between probability measures `μ` and `ν`, their Hellinger affinity
is strictly positive. -/
theorem hellingerAffinity_pos_of_klDiv_ne_top (hfin : klDiv μ ν ≠ ∞) :
    0 < hellingerAffinity μ ν :=
  (Real.exp_pos _).trans_le (exp_neg_half_mul_toReal_klDiv_le_hellingerAffinity hfin)

/-- **Bhattacharyya exponential bound**: for probability measures `μ` and `ν` with
`klDiv μ ν ≠ ∞`, `Real.exp (-(klDiv μ ν).toReal) ≤ hellingerAffinity μ ν ^ 2`. -/
theorem exp_neg_toReal_klDiv_le_sq_hellingerAffinity (hfin : klDiv μ ν ≠ ∞) :
    Real.exp (-(klDiv μ ν).toReal) ≤ hellingerAffinity μ ν ^ 2 := by
  have hsq := pow_le_pow_left₀ (Real.exp_pos _).le
    (exp_neg_half_mul_toReal_klDiv_le_hellingerAffinity hfin) 2
  have hexp : Real.exp (-(2⁻¹ * (klDiv μ ν).toReal)) ^ 2 = Real.exp (-(klDiv μ ν).toReal) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rwa [hexp] at hsq

/-- Logarithmic Bhattacharyya bound in `ℝ` for probability measures with `klDiv μ ν ≠ ∞`. -/
theorem neg_two_mul_log_hellingerAffinity_le_toReal_klDiv (hfin : klDiv μ ν ≠ ∞) :
    -2 * Real.log (hellingerAffinity μ ν) ≤ (klDiv μ ν).toReal := by
  have hle := (Real.le_log_iff_exp_le (hellingerAffinity_pos_of_klDiv_ne_top hfin)).mpr
    (exp_neg_half_mul_toReal_klDiv_le_hellingerAffinity hfin)
  linarith

/-- **Bhattacharyya logarithmic bound**: for probability measures `μ` and `ν` with
`klDiv μ ν ≠ ∞`, `ENNReal.ofReal (-2 * Real.log (hellingerAffinity μ ν)) ≤ klDiv μ ν`. -/
theorem ofReal_neg_two_mul_log_hellingerAffinity_le_klDiv (hfin : klDiv μ ν ≠ ∞) :
    ENNReal.ofReal (-2 * Real.log (hellingerAffinity μ ν)) ≤ klDiv μ ν :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mpr
    (neg_two_mul_log_hellingerAffinity_le_toReal_klDiv hfin)

/-- **Bretagnolle–Huber inequality**: for probability measures `μ` and `ν` with `klDiv μ ν ≠ ∞`,
`tvDist μ ν ^ 2 ≤ 4 * (1 - Real.exp (-(klDiv μ ν).toReal))`. -/
theorem tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv (hfin : klDiv μ ν ≠ ∞) :
    tvDist μ ν ^ 2 ≤ 4 * (1 - Real.exp (-(klDiv μ ν).toReal)) := by
  linarith [tvDist_sq_le_four_mul_one_sub_sq_hellingerAffinity μ ν,
    exp_neg_toReal_klDiv_le_sq_hellingerAffinity hfin]

/-- **Sharp Bretagnolle–Huber two-point testing bound**: for probability measures `μ` and `ν`
with `klDiv μ ν ≠ ∞` and every measurable event `s`,
`1 - √(1 - Real.exp (-(klDiv μ ν).toReal)) ≤ μ.real sᶜ + ν.real s`. -/
theorem one_sub_sqrt_one_sub_exp_le_measureReal_compl_add {s : Set α}
    (hfin : klDiv μ ν ≠ ∞) (hs : MeasurableSet s) :
    1 - √(1 - Real.exp (-(klDiv μ ν).toReal)) ≤ μ.real sᶜ + ν.real s := by
  have htv_event : μ s ≤ ν s + etvDist μ ν / 2 := by
    refine (etvDist_le_two_mul_iff (μ := μ) (ν := ν) (by simp)).mp ?_ s hs
    rw [ENNReal.mul_div_cancel (by norm_num) (by simp)]
  have htv_real : μ.real s ≤ ν.real s + tvDist μ ν / 2 := by
    have hdiv_ne : etvDist μ ν / 2 ≠ ∞ := ENNReal.div_ne_top (etvDist_ne_top μ ν) (by norm_num)
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν s, hdiv_ne⟩) htv_event
    rwa [ENNReal.toReal_add (measure_ne_top ν s) hdiv_ne, ENNReal.toReal_div,
      ENNReal.toReal_ofNat] at hr
  have hsub_nonneg : 0 ≤ 1 - Real.exp (-(klDiv μ ν).toReal) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg))
  have hsq : tvDist μ ν ^ 2 ≤ (2 * √(1 - Real.exp (-(klDiv μ ν).toReal))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hsub_nonneg, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv hfin
  have htv_le : tvDist μ ν ≤ 2 * √(1 - Real.exp (-(klDiv μ ν).toReal)) :=
    le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  linarith [probReal_compl_eq_one_sub (μ := μ) hs]

/-- **Le Cam exponential two-point testing bound**: for probability measures `μ` and `ν` with
`klDiv μ ν ≠ ∞` and every measurable event `s`,
`2⁻¹ * Real.exp (-(klDiv μ ν).toReal) ≤ μ.real sᶜ + ν.real s`. -/
theorem half_mul_exp_neg_toReal_klDiv_le_measureReal_compl_add {s : Set α}
    (hfin : klDiv μ ν ≠ ∞) (hs : MeasurableSet s) :
    2⁻¹ * Real.exp (-(klDiv μ ν).toReal) ≤ μ.real sᶜ + ν.real s := by
  set z := Real.exp (-(klDiv μ ν).toReal)
  have hz_le : z ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
  have hsqrt_le : √(1 - z) ≤ 1 - 2⁻¹ * z := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - 2⁻¹ * z)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z])
  exact (by linarith : 2⁻¹ * z ≤ 1 - √(1 - z)).trans
    (one_sub_sqrt_one_sub_exp_le_measureReal_compl_add hfin hs)

/-- **Unconditional logarithmic Bretagnolle–Huber lower bound**: for probability measures `μ` and
`ν` satisfying `tvDist μ ν < 2`,
`ENNReal.ofReal (-Real.log (1 - tvDist μ ν ^ 2 / 4)) ≤ klDiv μ ν`. -/
theorem ofReal_neg_log_one_sub_tvDist_sq_div_four_le_klDiv (htv : tvDist μ ν < 2) :
    ENNReal.ofReal (-Real.log (1 - tvDist μ ν ^ 2 / 4)) ≤ klDiv μ ν := by
  have hpos : 0 < 1 - tvDist μ ν ^ 2 / 4 := by nlinarith [tvDist_nonneg (μ := μ) (ν := ν)]
  by_cases hfin : klDiv μ ν = ∞
  · simp [hfin]
  · have hexp : Real.exp (-(klDiv μ ν).toReal) ≤ 1 - tvDist μ ν ^ 2 / 4 := by
      linarith [tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv hfin]
    have hlog := (Real.le_log_iff_exp_le hpos).mpr hexp
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mpr (by linarith)

/-- **Logarithmic `χ²` upper bound on relative entropy**: for probability measures `μ` and `ν`
with `chiSqDiv μ ν ≠ ∞`,
`klDiv μ ν ≤ ENNReal.ofReal (Real.log (1 + (chiSqDiv μ ν).toReal))`. -/
theorem klDiv_le_ofReal_log_one_add_toReal_chiSqDiv (hχ : chiSqDiv μ ν ≠ ∞) :
    klDiv μ ν ≤ ENNReal.ofReal (Real.log (1 + (chiSqDiv μ ν).toReal)) := by
  have hμν : μ ≪ ν := by by_contra hnac; exact hχ (chiSqDiv_of_not_ac hnac)
  have hkl : klDiv μ ν ≠ ∞ := ne_top_of_le_ne_top hχ (klDiv_le_chiSqDiv μ ν)
  obtain ⟨-, hllr⟩ := klDiv_ne_top_iff.mp hkl
  set r : α → ℝ := fun x ↦ (μ.rnDeriv ν x).toReal
  have hr_int_ν : Integrable r ν := Measure.integrable_toReal_rnDeriv
  have hχ_eq : chiSqDiv μ ν = ∫⁻ x, ENNReal.ofReal ((r x - 1) ^ 2) ∂ν := chiSqDiv_of_ac hμν
  have hsq_int : Integrable (fun x ↦ (r x - 1) ^ 2) ν := by
    refine (lintegral_ofReal_ne_top_iff_integrable
      (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun _ ↦ sq_nonneg _)).mp ?_
    rwa [← hχ_eq]
  have hχ_real : (chiSqDiv μ ν).toReal = ∫ x, (r x - 1) ^ 2 ∂ν := by
    rw [hχ_eq, ← ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hr2_eq : (fun x ↦ r x ^ 2) = fun x ↦ (r x - 1) ^ 2 + 2 * r x - 1 := by ext x; ring
  have hr2_int : Integrable (fun x ↦ r x ^ 2) ν := by
    rw [hr2_eq]; exact (hsq_int.add (hr_int_ν.const_mul 2)).sub (integrable_const 1)
  have hr_int_μ : Integrable r μ := by
    refine (integrable_toReal_rnDeriv_mul_iff hμν).mp ?_
    simpa only [sq] using hr2_int
  have hr_mean_μ : ∫ x, r x ∂μ = 1 + (chiSqDiv μ ν).toReal := by
    calc ∫ x, r x ∂μ
        = ∫ x, r x * r x ∂ν := (integral_toReal_rnDeriv_mul hμν).symm
      _ = ∫ x, ((r x - 1) ^ 2 + 2 * r x - 1) ∂ν := by simp_rw [← sq]; rw [hr2_eq]
      _ = ∫ x, (r x - 1) ^ 2 ∂ν + 2 * ∫ x, r x ∂ν - ∫ _, (1 : ℝ) ∂ν := by
          rw [integral_sub ?_ (integrable_const 1), integral_add hsq_int (hr_int_ν.const_mul 2),
            integral_const_mul]
          exact hsq_int.add (hr_int_ν.const_mul 2)
      _ = 1 + (chiSqDiv μ ν).toReal := by
          rw [← hχ_real, show ∫ x, r x ∂ν = 1 by
            dsimp [r]; rw [Measure.integral_toReal_rnDeriv hμν, probReal_univ],
            integral_const, probReal_univ, smul_eq_mul]
          ring
  set M := 1 + (chiSqDiv μ ν).toReal
  have hM_pos : 0 < M := by linarith [ENNReal.toReal_nonneg (a := chiSqDiv μ ν)]
  have hdom_int : Integrable (fun x ↦ Real.log M + r x / M - 1) μ :=
    ((integrable_const (Real.log M)).add (hr_int_μ.div_const M)).sub (integrable_const 1)
  have hae_le : ∀ᵐ x ∂μ, llr μ ν x ≤ Real.log M + r x / M - 1 := by
    filter_upwards [Measure.rnDeriv_pos hμν, hμν.ae_le (μ.rnDeriv_lt_top ν)] with x hx_pos hx_top
    have hrx : 0 < r x := ENNReal.toReal_pos hx_pos.ne' hx_top.ne
    have hlog := Real.log_le_sub_one_of_pos (div_pos hrx hM_pos)
    rw [Real.log_div hrx.ne' hM_pos.ne'] at hlog
    rw [llr_def]
    change Real.log (r x) ≤ Real.log M + r x / M - 1
    linarith
  have hkl_le : (klDiv μ ν).toReal ≤ Real.log M := by
    rw [toReal_klDiv_of_measure_eq hμν (by simp)]
    calc ∫ x, llr μ ν x ∂μ
        ≤ ∫ x, (Real.log M + r x / M - 1) ∂μ := integral_mono_ae hllr hdom_int hae_le
      _ = Real.log M + (∫ x, r x ∂μ) / M - 1 := by
          rw [integral_sub ?_ (integrable_const 1),
            integral_add (integrable_const (Real.log M)) (hr_int_μ.div_const M),
            integral_div, integral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul]
          · ring
          · exact (integrable_const (Real.log M)).add (hr_int_μ.div_const M)
      _ = Real.log M := by rw [hr_mean_μ, div_self hM_pos.ne']; ring
  exact ENNReal.ofReal_toReal hkl ▸ ENNReal.ofReal_le_ofReal hkl_le

end DivergenceHierarchyProbability

/-! ### Non-vacuity witnesses on `Bool` -/

section Witnesses

/-- Explicit witness on `unitInterval` with strictly positive, finite binary relative entropy. -/
theorem exists_binaryKL_pos_and_lt_top :
    ∃ p q : unitInterval, 0 < binaryKL p q ∧ binaryKL p q < ∞ := by
  let q : unitInterval := ⟨2⁻¹, by norm_num, by norm_num⟩
  refine ⟨0, q, ?_,
    (binaryKL_ne_top_of_pos_of_lt_one 0 (q := q) (by norm_num [q]) (by norm_num [q])).lt_top⟩
  rw [pos_iff_ne_zero, ne_eq, binaryKL_eq_zero_iff]
  intro h0; have hval := congrArg Subtype.val h0; norm_num [q] at hval

/-- Explicit pair of distinct probability measures on the nontrivial carrier `Bool` simultaneously
satisfying `0 < hellingerSq μ ν`, `tvDist μ ν < 2`, `0 < klDiv μ ν`, `klDiv μ ν < ∞`, and
`chiSqDiv μ ν < ∞`. -/
theorem exists_probabilityMeasure_hellingerSq_pos_and_chiSqDiv_lt_top :
    ∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      0 < hellingerSq μ ν ∧ tvDist μ ν < 2 ∧ 0 < klDiv μ ν ∧ klDiv μ ν < ∞ ∧
      chiSqDiv μ ν < ∞ := by
  let q : unitInterval := ⟨2⁻¹, by norm_num, by norm_num⟩
  let μ : Measure Bool := bernoulliMeasure true false 0
  let ν : Measure Bool := bernoulliMeasure true false q
  refine ⟨μ, ν, inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · have hne : μ ≠ ν := fun heq ↦ by
      have hkl0 : binaryKL 0 q = 0 := by simp [binaryKL_def, μ, ν, heq]
      have hval := congrArg Subtype.val (binaryKL_eq_zero_iff.mp hkl0); norm_num [q] at hval
    exact lt_of_le_of_ne (hellingerSq_nonneg μ ν)
      (fun h0 ↦ hne (hellingerSq_eq_zero_iff.mp h0.symm))
  · rw [show μ = Measure.dirac false from bernoulliMeasure_zero true false, tvDist_dirac_left,
      show ν.real {false} = 1 - (2⁻¹ : ℝ) from bernoulliMeasure_false_real_singleton q]
    norm_num
  · rw [← binaryKL_def, pos_iff_ne_zero, ne_eq, binaryKL_eq_zero_iff]
    intro h0; have hval := congrArg Subtype.val h0; norm_num [q] at hval
  · exact binaryKL_def 0 q ▸
      (binaryKL_ne_top_of_pos_of_lt_one 0 (q := q) (by norm_num [q]) (by norm_num [q])).lt_top
  · have hν_pos : ∀ x : Bool, ν {x} ≠ 0 := by
      rintro (_ | _)
      · rw [bernoulliMeasure_false_singleton, ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]
        change (1 - (q : ℝ)) ≠ 0; norm_num [q]
      · rw [bernoulliMeasure_true_singleton, ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]
        norm_num [q]
    rw [chiSqDiv_of_ac (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hν_pos),
      lintegral_fintype]
    exact ENNReal.sum_lt_top.mpr fun x _ ↦
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν {x})

end Witnesses

end InformationTheory
