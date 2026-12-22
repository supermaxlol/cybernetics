/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Statistics/Sequential/EProcess.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import OpenWorldRecursiveViability.Upstream.MeasureVille
import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration
import OpenWorldRecursiveViability.Upstream.TauStoppedValue

/-!
# E-Variables, Test Supermartingales, and E-Processes

This module develops the measure-theoretic foundations of game-theoretic sequential testing on
filtered measure and probability spaces, building on Fatou optional stopping and Ville's maximal
inequality (`PaperLib.Statistics.Sequential.Ville`):

- **E-variables, test supermartingales, test martingales, and e-processes**: canonical predicates
  `IsEVariable`, `IsTestSupermartingale`, `IsTestMartingale`, and `IsEProcess` (guarding
  `stoppedValue` at `⊤` via `{ω | τ ω ≠ ⊤}.indicator`), together with projection, congruence,
  domination, deterministic-time evaluation, and stopped-process stability APIs.
- **Calculus and calibration of e-variables**: reciprocal Markov tail calibration
  `P.real {ω | 1 / α ≤ E ω} ≤ α` (and `P {ω | 1 / α ≤ E ω} ≤ ENNReal.ofReal α`), closure under
  subconvex and convex combinations under arbitrary dependence, closure under conditional
  expectation `P[E | m]`, and closure under independent products `E₁ * E₂` without auxiliary
  boundedness assumptions.
- **Domination characterization and time-uniform Ville bound**: Fatou optional stopping implies
  that every test supermartingale—and every adapted nonnegative process coordinatewise dominated by
  a test supermartingale—is an e-process, and every e-process satisfies the infinite-horizon Ville
  bound `P.real {ω | ∃ n, 1 / α ≤ E n ω} ≤ α` via first-hitting stopping times.
- **Nontrivial witnesses**: domain-authentic positive and negative witnesses on `Bool` exhibiting
  tightness of reciprocal calibration and strict separation across `IsTestMartingale`,
  `IsTestSupermartingale`, and `IsEProcess`.

Predictable betting wealth processes, sub-Gaussian exponential e-processes, and time-uniform
confidence sequences are developed in `PaperLib.Statistics.Sequential.ConfidenceSequence`.

## Main declarations

- `ProbabilityTheory.IsEVariable`, `ProbabilityTheory.IsTestSupermartingale`,
  `ProbabilityTheory.IsTestMartingale`, `ProbabilityTheory.IsEProcess`.
- `ProbabilityTheory.IsEVariable.measure_one_div_le`,
  `ProbabilityTheory.IsEVariable.measureReal_one_div_le`,
  `ProbabilityTheory.IsEVariable.sum_mul`,
  `ProbabilityTheory.IsEVariable.sum_mul_of_sum_eq_one`,
  `ProbabilityTheory.IsEVariable.condExp`,
  `ProbabilityTheory.IsEVariable.mul_of_indepFun`.
- `ProbabilityTheory.IsTestSupermartingale.isEProcess_of_le`,
  `ProbabilityTheory.IsTestSupermartingale.isEProcess`,
  `ProbabilityTheory.IsTestMartingale.isTestSupermartingale`,
  `ProbabilityTheory.IsTestMartingale.isEProcess`,
  `ProbabilityTheory.IsEProcess.isEVariable_apply`,
  `ProbabilityTheory.IsEProcess.measure_exists_one_div_le`,
  `ProbabilityTheory.IsEProcess.measureReal_exists_one_div_le`.
- `ProbabilityTheory.exists_nontrivial_isEVariable_and_not`,
  `ProbabilityTheory.exists_nontrivial_eProcess_hierarchy`.
-/


open Filter Function Set Topology MeasureTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### E-variables, test supermartingales, test martingales, and e-processes -/

section EVariableDefs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- An *e-variable* under a measure `P` is a `P`-integrable, `P`-almost everywhere nonnegative
real random variable whose `P`-integral is at most `1`. -/
def IsEVariable (E : Ω → ℝ) (P : Measure Ω) : Prop :=
  Integrable E P ∧ (0 ≤ᵐ[P] E) ∧ ∫ ω, E ω ∂P ≤ 1

/-- Definitional expansion of `IsEVariable`. -/
lemma isEVariable_def (E : Ω → ℝ) (P : Measure Ω) :
    IsEVariable E P = (Integrable E P ∧ (0 ≤ᵐ[P] E) ∧ ∫ ω, E ω ∂P ≤ 1) :=
  rfl

/-- Characterization of `IsEVariable` by integrability, almost-everywhere nonnegativity, and
expectation at most `1`. -/
lemma isEVariable_iff {E : Ω → ℝ} {P : Measure Ω} :
    IsEVariable E P ↔ Integrable E P ∧ (0 ≤ᵐ[P] E) ∧ ∫ ω, E ω ∂P ≤ 1 :=
  Iff.rfl

section WithMeasure

variable {P : Measure Ω}

/-- Every e-variable under `P` is `P`-integrable. -/
protected lemma IsEVariable.integrable {E : Ω → ℝ} (h : IsEVariable E P) : Integrable E P := h.1

/-- Every e-variable under `P` is `P`-almost everywhere nonnegative. -/
protected lemma IsEVariable.ae_nonneg {E : Ω → ℝ} (h : IsEVariable E P) : 0 ≤ᵐ[P] E := h.2.1

/-- Every e-variable under `P` has `P`-integral at most `1`. -/
protected lemma IsEVariable.integral_le_one {E : Ω → ℝ} (h : IsEVariable E P) :
    ∫ ω, E ω ∂P ≤ 1 :=
  h.2.2

/-- Every e-variable under `P` has nonnegative `P`-integral. -/
protected lemma IsEVariable.integral_nonneg {E : Ω → ℝ} (h : IsEVariable E P) :
    0 ≤ ∫ ω, E ω ∂P :=
  integral_nonneg_of_ae h.ae_nonneg

/-- `IsEVariable` is preserved under `P`-almost everywhere equality. -/
protected lemma IsEVariable.congr {E₁ E₂ : Ω → ℝ} (h : IsEVariable E₁ P) (heq : E₁ =ᵐ[P] E₂) :
    IsEVariable E₂ P :=
  ⟨h.integrable.congr heq, h.ae_nonneg.trans_eq heq, (integral_congr_ae heq).symm.trans_le h.2.2⟩

/-- Two `P`-almost everywhere equal random variables satisfy `IsEVariable` simultaneously. -/
lemma isEVariable_congr {E₁ E₂ : Ω → ℝ} (heq : E₁ =ᵐ[P] E₂) :
    IsEVariable E₁ P ↔ IsEVariable E₂ P :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Pointwise domination: any `P`-a.e. strongly measurable random variable satisfying
`0 ≤ E₁ ≤ E₂` `P`-a.e. for an e-variable `E₂` is itself an e-variable. -/
protected theorem IsEVariable.mono {E₁ E₂ : Ω → ℝ} (h : IsEVariable E₂ P)
    (hmeas : AEStronglyMeasurable E₁ P) (hnn : 0 ≤ᵐ[P] E₁) (hle : E₁ ≤ᵐ[P] E₂) :
    IsEVariable E₁ P := by
  have hint : Integrable E₁ P := h.integrable.mono' hmeas (by
    filter_upwards [hnn, hle] with ω h0 h1
    simpa only [Real.norm_eq_abs, abs_of_nonneg h0] using h1)
  exact ⟨hint, hnn, (integral_mono_ae hint h.integrable hle).trans h.integral_le_one⟩

/-- Restricting an e-variable by the indicator of a measurable set yields an e-variable. -/
protected theorem IsEVariable.indicator {E : Ω → ℝ} (h : IsEVariable E P) {s : Set Ω}
    (hs : MeasurableSet s) : IsEVariable (s.indicator E) P := by
  refine h.mono (h.integrable.aestronglyMeasurable.indicator hs) ?_ ?_
  · filter_upwards [h.ae_nonneg] with ω hω using Set.indicator_nonneg (fun _ _ ↦ hω) ω
  · filter_upwards [h.ae_nonneg] with ω hω
    by_cases hωs : ω ∈ s
    · simp [hωs]
    · simp only [Set.indicator_of_notMem hωs]
      exact hω

end WithMeasure

/-- The identically zero function is an e-variable under any measure `P`. -/
@[simp]
lemma isEVariable_zero (P : Measure Ω) : IsEVariable 0 P :=
  ⟨integrable_zero Ω ℝ P, Eventually.of_forall fun _ ↦ le_rfl, by simp⟩

/-- Every real function is an e-variable under the zero measure. -/
@[simp]
lemma isEVariable_zero_measure (E : Ω → ℝ) : IsEVariable E (0 : Measure Ω) :=
  ⟨integrable_zero_measure, by simp only [ae_zero]; exact Filter.eventually_bot, by simp⟩

/-- The constant function `1` is an e-variable under any probability measure `P`. -/
@[simp]
lemma isEVariable_one (P : Measure Ω) [IsProbabilityMeasure P] : IsEVariable 1 P :=
  ⟨integrable_const 1, Eventually.of_forall fun _ ↦ zero_le_one, by simp⟩

end EVariableDefs

section ProcessDefs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A *test supermartingale* on `(Ω, ℱ, P)` is a real-valued `ℱ`-supermartingale whose coordinates
are `P`-almost everywhere nonnegative and whose initial expectation is at most `1`. -/
def IsTestSupermartingale (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) : Prop :=
  Supermartingale M ℱ P ∧ (∀ n, 0 ≤ᵐ[P] M n) ∧ ∫ ω, M 0 ω ∂P ≤ 1

/-- Definitional expansion of `IsTestSupermartingale`. -/
lemma isTestSupermartingale_def (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) :
    IsTestSupermartingale M ℱ P =
      (Supermartingale M ℱ P ∧ (∀ n, 0 ≤ᵐ[P] M n) ∧ ∫ ω, M 0 ω ∂P ≤ 1) :=
  rfl

/-- Characterization of `IsTestSupermartingale`. -/
lemma isTestSupermartingale_iff {M : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} :
    IsTestSupermartingale M ℱ P ↔
      Supermartingale M ℱ P ∧ (∀ n, 0 ≤ᵐ[P] M n) ∧ ∫ ω, M 0 ω ∂P ≤ 1 :=
  Iff.rfl

/-- A *test martingale* on `(Ω, ℱ, P)` is a real-valued `ℱ`-martingale whose coordinates are
`P`-almost everywhere nonnegative and whose initial expectation equals `1`. -/
def IsTestMartingale (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) : Prop :=
  Martingale M ℱ P ∧ (∀ n, 0 ≤ᵐ[P] M n) ∧ ∫ ω, M 0 ω ∂P = 1

/-- Definitional expansion of `IsTestMartingale`. -/
lemma isTestMartingale_def (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) :
    IsTestMartingale M ℱ P = (Martingale M ℱ P ∧ (∀ n, 0 ≤ᵐ[P] M n) ∧ ∫ ω, M 0 ω ∂P = 1) :=
  rfl

/-- Characterization of `IsTestMartingale`. -/
lemma isTestMartingale_iff {M : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} :
    IsTestMartingale M ℱ P ↔ Martingale M ℱ P ∧ (∀ n, 0 ≤ᵐ[P] M n) ∧ ∫ ω, M 0 ω ∂P = 1 :=
  Iff.rfl

/-- An *e-process* on `(Ω, ℱ, P)` is a strongly `ℱ`-adapted, coordinatewise `P`-almost everywhere
nonnegative sequence `E : ℕ → Ω → ℝ` such that `{ω | τ ω ≠ ⊤}.indicator (stoppedValue E τ)` is an
e-variable under `P` for every `ℱ`-stopping time `τ : Ω → WithTop ℕ`. -/
def IsEProcess (E : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) : Prop :=
  StronglyAdapted ℱ E ∧ (∀ n, 0 ≤ᵐ[P] E n) ∧
    ∀ τ : Ω → WithTop ℕ, IsStoppingTime ℱ τ →
      IsEVariable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue E τ)) P

/-- Definitional expansion of `IsEProcess`. -/
lemma isEProcess_def (E : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) :
    IsEProcess E ℱ P =
      (StronglyAdapted ℱ E ∧ (∀ n, 0 ≤ᵐ[P] E n) ∧
        ∀ τ : Ω → WithTop ℕ, IsStoppingTime ℱ τ →
          IsEVariable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue E τ)) P) :=
  rfl

/-- Characterization of `IsEProcess`. -/
lemma isEProcess_iff {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} :
    IsEProcess E ℱ P ↔
      StronglyAdapted ℱ E ∧ (∀ n, 0 ≤ᵐ[P] E n) ∧
        ∀ τ : Ω → WithTop ℕ, IsStoppingTime ℱ τ →
          IsEVariable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue E τ)) P :=
  Iff.rfl

section Projections

variable {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {M E : ℕ → Ω → ℝ}

/-- Every test supermartingale is a supermartingale. -/
protected lemma IsTestSupermartingale.supermartingale (h : IsTestSupermartingale M ℱ P) :
    Supermartingale M ℱ P :=
  h.1

/-- Every test supermartingale is strongly adapted to the filtration `ℱ`. -/
protected lemma IsTestSupermartingale.stronglyAdapted (h : IsTestSupermartingale M ℱ P) :
    StronglyAdapted ℱ M :=
  h.1.stronglyAdapted

/-- Every coordinate of a test supermartingale is `P`-integrable. -/
protected lemma IsTestSupermartingale.integrable (h : IsTestSupermartingale M ℱ P) (n : ℕ) :
    Integrable (M n) P :=
  h.1.integrable n

/-- Every coordinate of a test supermartingale is `P`-almost everywhere nonnegative. -/
protected lemma IsTestSupermartingale.ae_nonneg (h : IsTestSupermartingale M ℱ P) (n : ℕ) :
    0 ≤ᵐ[P] M n :=
  h.2.1 n

/-- A test supermartingale has initial expectation at most `1`. -/
lemma IsTestSupermartingale.integral_zero_le_one (h : IsTestSupermartingale M ℱ P) :
    ∫ ω, M 0 ω ∂P ≤ 1 :=
  h.2.2

/-- Every coordinate of a test supermartingale on a σ-finite filtration has expectation `≤ 1`. -/
theorem IsTestSupermartingale.integral_le_one [SigmaFiniteFiltration P ℱ]
    (h : IsTestSupermartingale M ℱ P) (n : ℕ) : ∫ ω, M n ω ∂P ≤ 1 := by
  have hle : ∫ ω, M n ω ∂P ≤ ∫ ω, M 0 ω ∂P := by
    simpa only [stoppedValue_const] using
      h.supermartingale.expected_stoppedValue_le (isStoppingTime_const ℱ n) (fun _ ↦ le_rfl)
  exact hle.trans h.integral_zero_le_one

/-- Every coordinate of a test supermartingale on a σ-finite filtration is an e-variable. -/
protected theorem IsTestSupermartingale.isEVariable [SigmaFiniteFiltration P ℱ]
    (h : IsTestSupermartingale M ℱ P) (n : ℕ) : IsEVariable (M n) P :=
  ⟨h.integrable n, h.ae_nonneg n, h.integral_le_one n⟩

/-- Stopping a test supermartingale on a σ-finite filtration preserves `IsTestSupermartingale`. -/
protected theorem IsTestSupermartingale.stoppedProcess [SigmaFiniteFiltration P ℱ]
    (h : IsTestSupermartingale M ℱ P) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    IsTestSupermartingale (stoppedProcess M τ) ℱ P := by
  refine ⟨h.supermartingale.stoppedProcess hτ, fun _ ↦ ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 h.ae_nonneg] with ω hω using hω _
  · have h0 : stoppedProcess M τ 0 = M 0 := by ext ω; simp [MeasureTheory.stoppedProcess]
    simpa only [h0] using h.integral_zero_le_one

/-- Every test martingale is a martingale. -/
protected lemma IsTestMartingale.martingale (h : IsTestMartingale M ℱ P) :
    Martingale M ℱ P :=
  h.1

/-- Every test martingale is strongly adapted to the filtration `ℱ`. -/
protected lemma IsTestMartingale.stronglyAdapted (h : IsTestMartingale M ℱ P) :
    StronglyAdapted ℱ M :=
  h.1.stronglyAdapted

/-- Every coordinate of a test martingale is `P`-integrable. -/
protected lemma IsTestMartingale.integrable (h : IsTestMartingale M ℱ P) (n : ℕ) :
    Integrable (M n) P :=
  h.1.integrable n

/-- Every coordinate of a test martingale is `P`-almost everywhere nonnegative. -/
protected lemma IsTestMartingale.ae_nonneg (h : IsTestMartingale M ℱ P) (n : ℕ) :
    0 ≤ᵐ[P] M n :=
  h.2.1 n

/-- A test martingale has initial expectation equal to `1`. -/
lemma IsTestMartingale.integral_zero_eq_one (h : IsTestMartingale M ℱ P) :
    ∫ ω, M 0 ω ∂P = 1 :=
  h.2.2

/-- Every test martingale is a test supermartingale. -/
protected theorem IsTestMartingale.isTestSupermartingale (h : IsTestMartingale M ℱ P) :
    IsTestSupermartingale M ℱ P :=
  ⟨h.martingale.supermartingale, h.ae_nonneg, h.integral_zero_eq_one.le⟩

/-- Every coordinate of a test martingale on a σ-finite filtration has unit expectation. -/
theorem IsTestMartingale.integral_eq_one [SigmaFiniteFiltration P ℱ] (h : IsTestMartingale M ℱ P)
    (n : ℕ) : ∫ ω, M n ω ∂P = 1 := by
  have heq : ∫ ω, M n ω ∂P = ∫ ω, M 0 ω ∂P := by
    simpa only [stoppedValue_const] using
      h.martingale.expected_stoppedValue_eq_zero (isStoppingTime_const ℱ n) (fun _ ↦ le_rfl)
  exact heq.trans h.integral_zero_eq_one

/-- Every coordinate of a test martingale on a σ-finite filtration is an e-variable. -/
protected theorem IsTestMartingale.isEVariable [SigmaFiniteFiltration P ℱ]
    (h : IsTestMartingale M ℱ P) (n : ℕ) : IsEVariable (M n) P :=
  h.isTestSupermartingale.isEVariable n

/-- Stopping a test martingale on a σ-finite filtration preserves `IsTestMartingale`. -/
protected theorem IsTestMartingale.stoppedProcess [SigmaFiniteFiltration P ℱ]
    (h : IsTestMartingale M ℱ P) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    IsTestMartingale (stoppedProcess M τ) ℱ P := by
  refine ⟨h.martingale.stoppedProcess_nat hτ, fun _ ↦ ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 h.ae_nonneg] with ω hω using hω _
  · have h0 : stoppedProcess M τ 0 = M 0 := by ext ω; simp [MeasureTheory.stoppedProcess]
    simpa only [h0] using h.integral_zero_eq_one

/-- Every e-process is strongly adapted to the filtration `ℱ`. -/
protected lemma IsEProcess.stronglyAdapted (h : IsEProcess E ℱ P) : StronglyAdapted ℱ E := h.1

/-- Every coordinate of an e-process is `P`-almost everywhere nonnegative. -/
protected lemma IsEProcess.ae_nonneg (h : IsEProcess E ℱ P) (n : ℕ) : 0 ≤ᵐ[P] E n := h.2.1 n

/-- For every `ℱ`-stopping time `τ`, the finite-horizon stopped value of an e-process is an
e-variable under `P`. -/
lemma IsEProcess.isEVariable_stoppedValue_indicator (h : IsEProcess E ℱ P)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    IsEVariable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue E τ)) P :=
  h.2.2 τ hτ

/-- At an almost-everywhere finite stopping time `τ`, `stoppedValue E τ` is an e-variable. -/
theorem IsEProcess.isEVariable_stoppedValue_of_ae_ne_top (h : IsEProcess E ℱ P)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    IsEVariable (stoppedValue E τ) P :=
  (h.isEVariable_stoppedValue_indicator hτ).congr <| by
    filter_upwards [hfin] with ω hω using Set.indicator_of_mem hω _

/-- Evaluating an e-process at any deterministic time `n : ℕ` yields an e-variable. -/
theorem IsEProcess.isEVariable_apply (h : IsEProcess E ℱ P) (n : ℕ) : IsEVariable (E n) P := by
  simpa only [stoppedValue_const] using
    h.isEVariable_stoppedValue_of_ae_ne_top (isStoppingTime_const ℱ n)
      (Eventually.of_forall fun _ ↦ WithTop.coe_ne_top)

/-- Every coordinate of an e-process is `P`-integrable. -/
protected lemma IsEProcess.integrable (h : IsEProcess E ℱ P) (n : ℕ) : Integrable (E n) P :=
  (h.isEVariable_apply n).integrable

/-- Every coordinate of an e-process has `P`-integral at most `1`. -/
lemma IsEProcess.integral_le_one (h : IsEProcess E ℱ P) (n : ℕ) : ∫ ω, E n ω ∂P ≤ 1 :=
  (h.isEVariable_apply n).integral_le_one

end Projections

/-- The identically zero process is a test supermartingale under any measure `P`. -/
@[simp]
lemma isTestSupermartingale_zero (ℱ : Filtration ℕ mΩ) (P : Measure Ω) :
    IsTestSupermartingale 0 ℱ P :=
  ⟨(martingale_zero (E := ℝ) ℱ P).supermartingale,
    fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl, by simp⟩

/-- The constant process `1` is a test supermartingale under any probability measure `P`. -/
@[simp]
lemma isTestSupermartingale_one (ℱ : Filtration ℕ mΩ) (P : Measure Ω) [IsProbabilityMeasure P] :
    IsTestSupermartingale 1 ℱ P :=
  ⟨(martingale_const ℱ P (1 : ℝ)).supermartingale,
    fun _ ↦ Eventually.of_forall fun _ ↦ zero_le_one, by simp⟩

/-- The constant process `1` is a test martingale under any probability measure `P`. -/
@[simp]
lemma isTestMartingale_one (ℱ : Filtration ℕ mΩ) (P : Measure Ω) [IsProbabilityMeasure P] :
    IsTestMartingale 1 ℱ P :=
  ⟨martingale_const ℱ P (1 : ℝ), fun _ ↦ Eventually.of_forall fun _ ↦ zero_le_one, by simp⟩

/-- The identically zero process is never a test martingale. -/
@[simp]
lemma not_isTestMartingale_zero (ℱ : Filtration ℕ mΩ) (P : Measure Ω) :
    ¬ IsTestMartingale 0 ℱ P := by
  intro h
  have h0 := h.integral_zero_eq_one
  simp at h0

/-- The identically zero process is an e-process under any measure `P`. -/
@[simp]
lemma isEProcess_zero (ℱ : Filtration ℕ mΩ) (P : Measure Ω) : IsEProcess 0 ℱ P := by
  refine ⟨fun _ ↦ stronglyMeasurable_zero, fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl,
    fun τ _ ↦ ?_⟩
  have h0 : {ω | τ ω ≠ ⊤}.indicator (stoppedValue (0 : ℕ → Ω → ℝ) τ) = 0 := by
    ext ω; simp [stoppedValue]
  exact h0 ▸ isEVariable_zero P

/-- The constant process `1` is an e-process under any probability measure `P`. -/
@[simp]
lemma isEProcess_one (ℱ : Filtration ℕ mΩ) (P : Measure Ω) [IsProbabilityMeasure P] :
    IsEProcess 1 ℱ P :=
  ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ Eventually.of_forall fun _ ↦ zero_le_one,
    fun _ hτ ↦ (isEVariable_one P).indicator hτ.measurableSet_eq_top.compl⟩

end ProcessDefs

/-! ### Calculus and calibration of e-variables -/

section EVariableCalculus

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Markov inequality for an e-variable in `ℝ≥0∞` measure form: for `0 < c`,
`P {ω | c ≤ E ω} ≤ ENNReal.ofReal (1 / c)`. -/
theorem IsEVariable.measure_ge_le {E : Ω → ℝ} (h : IsEVariable E P) {c : ℝ} (hc : 0 < c) :
    P {ω | c ≤ E ω} ≤ ENNReal.ofReal (1 / c) := by
  have hset : {ω | c ≤ E ω} = {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (E ω)} := by
    ext ω; simp only [mem_ofPred_eq]
    refine ⟨ENNReal.ofReal_le_ofReal, fun hle ↦ ?_⟩
    exact (ENNReal.ofReal_le_ofReal_iff
      (ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hc).trans_le hle)).le).mp hle
  have hmarkov := mul_meas_ge_le_lintegral₀ h.integrable.aemeasurable.ennreal_ofReal
    (ENNReal.ofReal c)
  rw [← hset, ← ofReal_integral_eq_lintegral_ofReal h.integrable h.ae_nonneg] at hmarkov
  have hle1 : ENNReal.ofReal c * P {ω | c ≤ E ω} ≤ 1 :=
    hmarkov.trans ((ENNReal.ofReal_le_ofReal h.integral_le_one).trans_eq ENNReal.ofReal_one)
  calc P {ω | c ≤ E ω}
      = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * P {ω | c ≤ E ω}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne'
          ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal c)⁻¹ * 1 := by gcongr
    _ = ENNReal.ofReal (1 / c) := by rw [mul_one, one_div, ENNReal.ofReal_inv_of_pos hc]

/-- Markov inequality for an e-variable in real-measure form: for `0 < c`,
`P.real {ω | c ≤ E ω} ≤ 1 / c`. -/
theorem IsEVariable.measureReal_ge_le {E : Ω → ℝ} (h : IsEVariable E P) {c : ℝ} (hc : 0 < c) :
    P.real {ω | c ≤ E ω} ≤ 1 / c := by
  rw [measureReal_def, ← ENNReal.toReal_ofReal (one_div_nonneg.mpr hc.le)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.measure_ge_le hc)

/-- **Reciprocal Markov calibration (`ℝ≥0∞` form)**: for any e-variable `E` and `0 < α`,
`P {ω | 1 / α ≤ E ω} ≤ ENNReal.ofReal α`. -/
theorem IsEVariable.measure_one_div_le {E : Ω → ℝ} (h : IsEVariable E P) {α : ℝ} (hα : 0 < α) :
    P {ω | 1 / α ≤ E ω} ≤ ENNReal.ofReal α := by
  simpa only [one_div_one_div] using h.measure_ge_le (one_div_pos.mpr hα)

/-- **Reciprocal Markov calibration (real-measure form)**: for any e-variable `E` and `0 < α`,
`P.real {ω | 1 / α ≤ E ω} ≤ α`. -/
theorem IsEVariable.measureReal_one_div_le {E : Ω → ℝ} (h : IsEVariable E P) {α : ℝ}
    (hα : 0 < α) : P.real {ω | 1 / α ≤ E ω} ≤ α := by
  simpa only [one_div_one_div] using h.measureReal_ge_le (one_div_pos.mpr hα)

/-- **Subconvex combinations of e-variables under arbitrary dependence**: if `0 ≤ w j` for `j ∈ s`,
`∑ j ∈ s, w j ≤ 1`, and each `E j` (`j ∈ s`) is an e-variable under `P`, then
`fun ω ↦ ∑ j ∈ s, w j * E j ω` is an e-variable under `P`. -/
theorem IsEVariable.sum_mul {ι : Type*} {s : Finset ι} {w : ι → ℝ} {E : ι → Ω → ℝ}
    (hw_nn : ∀ j ∈ s, 0 ≤ w j) (hw_sum : ∑ j ∈ s, w j ≤ 1)
    (hE : ∀ j ∈ s, IsEVariable (E j) P) :
    IsEVariable (fun ω ↦ ∑ j ∈ s, w j * E j ω) P := by
  classical
  have haux : ∀ t : Finset ι, (∀ j ∈ t, 0 ≤ w j) → (∀ j ∈ t, IsEVariable (E j) P) →
      Integrable (fun ω ↦ ∑ j ∈ t, w j * E j ω) P ∧
        (0 ≤ᵐ[P] fun ω ↦ ∑ j ∈ t, w j * E j ω) ∧
        ∫ ω, (∑ j ∈ t, w j * E j ω) ∂P ≤ ∑ j ∈ t, w j := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => exact fun _ _ ↦ ⟨integrable_zero Ω ℝ P, Eventually.of_forall fun _ ↦ le_rfl, by simp⟩
    | insert a t ha ih =>
      intro hwn hEt
      have hwa : 0 ≤ w a := hwn a (Finset.mem_insert_self a t)
      have hEa : IsEVariable (E a) P := hEt a (Finset.mem_insert_self a t)
      obtain ⟨hint_t, hnn_t, hle_t⟩ := ih (fun j hj ↦ hwn j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hEt j (Finset.mem_insert_of_mem hj))
      have hint_a : Integrable (fun ω ↦ w a * E a ω) P := hEa.integrable.const_mul (w a)
      simp_rw [Finset.sum_insert ha]
      refine ⟨hint_a.add hint_t, ?_, ?_⟩
      · filter_upwards [hEa.ae_nonneg, hnn_t] with ω h1 h2 using add_nonneg (mul_nonneg hwa h1) h2
      · rw [integral_add hint_a hint_t, integral_const_mul]
        exact add_le_add (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hEa.integral_le_one hwa) hle_t
  obtain ⟨hint, hnn, hle⟩ := haux s hw_nn hE
  exact ⟨hint, hnn, hle.trans hw_sum⟩

/-- **Convex combinations of e-variables under arbitrary dependence** (`∑ j ∈ s, w j = 1`). -/
theorem IsEVariable.sum_mul_of_sum_eq_one {ι : Type*} {s : Finset ι} {w : ι → ℝ} {E : ι → Ω → ℝ}
    (hw_nn : ∀ j ∈ s, 0 ≤ w j) (hw_sum : ∑ j ∈ s, w j = 1)
    (hE : ∀ j ∈ s, IsEVariable (E j) P) : IsEVariable (fun ω ↦ ∑ j ∈ s, w j * E j ω) P :=
  IsEVariable.sum_mul hw_nn hw_sum.le hE

/-- **Conditional expectation closure of e-variables**: for `hm : m ≤ mΩ` with
`[SigmaFinite (P.trim hm)]` and `IsEVariable E P`, `P[E | m]` is an e-variable under `P`. -/
theorem IsEVariable.condExp {E : Ω → ℝ} {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    [SigmaFinite (P.trim hm)] (h : IsEVariable E P) : IsEVariable (P[E | m]) P :=
  ⟨integrable_condExp, condExp_nonneg h.ae_nonneg, (integral_condExp hm).trans_le h.integral_le_one⟩

/-- **Independent product closure of e-variables**: if `E₁` and `E₂` are `P`-independent
e-variables, then `E₁ * E₂` is an e-variable under `P`. -/
theorem IsEVariable.mul_of_indepFun {E₁ E₂ : Ω → ℝ} (hind : E₁ ⟂ᵢ[P] E₂)
    (h₁ : IsEVariable E₁ P) (h₂ : IsEVariable E₂ P) : IsEVariable (E₁ * E₂) P := by
  refine ⟨hind.integrable_mul h₁.integrable h₂.integrable, ?_, ?_⟩
  · filter_upwards [h₁.ae_nonneg, h₂.ae_nonneg] with ω hω₁ hω₂ using mul_nonneg hω₁ hω₂
  · rw [hind.integral_mul_eq_mul_integral h₁.integrable.aestronglyMeasurable
      h₂.integrable.aestronglyMeasurable]
    calc (∫ ω, E₁ ω ∂P) * ∫ ω, E₂ ω ∂P
        ≤ 1 * ∫ ω, E₂ ω ∂P := mul_le_mul_of_nonneg_right h₁.integral_le_one h₂.integral_nonneg
      _ ≤ 1 := by linarith [h₂.integral_le_one]

end EVariableCalculus

/-! ### Domination characterization and time-uniform Ville bound for e-processes -/

section EProcessCharacterizationVille

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}

/-- Domination closure for e-processes: any strongly `ℱ`-adapted nonnegative process coordinatewise
dominated `P`-a.e. by an e-process is an e-process. -/
protected theorem IsEProcess.mono {E₁ E₂ : ℕ → Ω → ℝ} (hE₂ : IsEProcess E₂ ℱ P)
    (hadp : StronglyAdapted ℱ E₁) (hnn : ∀ n, 0 ≤ᵐ[P] E₁ n) (hle : ∀ n, E₁ n ≤ᵐ[P] E₂ n) :
    IsEProcess E₁ ℱ P := by
  refine ⟨hadp, hnn, fun τ hτ ↦ ?_⟩
  have hm : Measurable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue E₁ τ)) :=
    (measurable_stoppedValue_of_countable
      (fun n ↦ (hadp n).measurable.mono (ℱ.le n) le_rfl) hτ.measurable').indicator
      hτ.measurableSet_eq_top.compl
  refine (hE₂.isEVariable_stoppedValue_indicator hτ).mono hm.stronglyMeasurable.aestronglyMeasurable
    (by filter_upwards [ae_all_iff.2 hnn] with ω hω using Set.indicator_nonneg (fun _ _ ↦ hω _) ω)
    ?_
  filter_upwards [ae_all_iff.2 hle] with ω hω
  by_cases htop : τ ω = ⊤
  · simp [htop]
  · have hmem : ω ∈ {x | τ x ≠ ⊤} := htop
    lift τ ω to ℕ using htop with k hk
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
      stoppedValue_of_eq hk.symm, stoppedValue_of_eq hk.symm]
    exact hω k

/-- By Fatou optional stopping, every test supermartingale stopped at an arbitrary stopping time `τ`
yields an e-variable on `{ω | τ ω ≠ ⊤}`. -/
theorem IsTestSupermartingale.isEVariable_stoppedValue_indicator [SigmaFiniteFiltration P ℱ]
    {M : ℕ → Ω → ℝ} (hM : IsTestSupermartingale M ℱ P) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) :
    IsEVariable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue M τ)) P := by
  refine ⟨hM.supermartingale.integrable_stoppedValue_indicator hM.ae_nonneg hτ, ?_,
    (hM.supermartingale.integral_stoppedValue_indicator_le hM.ae_nonneg hτ).trans
      hM.integral_zero_le_one⟩
  filter_upwards [ae_all_iff.2 hM.ae_nonneg] with ω hω using Set.indicator_nonneg (fun _ _ ↦ hω _) ω

/-- **Every test supermartingale is an e-process** on any σ-finite filtration. -/
protected theorem IsTestSupermartingale.isEProcess [SigmaFiniteFiltration P ℱ] {M : ℕ → Ω → ℝ}
    (hM : IsTestSupermartingale M ℱ P) : IsEProcess M ℱ P :=
  ⟨hM.stronglyAdapted, hM.ae_nonneg, fun _ hτ ↦ hM.isEVariable_stoppedValue_indicator hτ⟩

/-- **Domination sufficient condition for e-processes**: any strongly `ℱ`-adapted nonnegative
process coordinatewise dominated `P`-a.e. by a test supermartingale on a σ-finite filtration is an
e-process. -/
theorem IsTestSupermartingale.isEProcess_of_le [SigmaFiniteFiltration P ℱ] {M E : ℕ → Ω → ℝ}
    (hM : IsTestSupermartingale M ℱ P) (hadp : StronglyAdapted ℱ E) (hnn : ∀ n, 0 ≤ᵐ[P] E n)
    (hle : ∀ n, E n ≤ᵐ[P] M n) : IsEProcess E ℱ P :=
  hM.isEProcess.mono hadp hnn hle

/-- **Every test martingale is an e-process** on any σ-finite filtration. -/
protected theorem IsTestMartingale.isEProcess [SigmaFiniteFiltration P ℱ] {M : ℕ → Ω → ℝ}
    (hM : IsTestMartingale M ℱ P) : IsEProcess M ℱ P :=
  hM.isTestSupermartingale.isEProcess

/-- **Time-uniform Ville bound for e-processes (`ℝ≥0∞`, general threshold `0 < c`)**, proved
directly via the first-hitting stopping time
`τ ω = sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | c ≤ E n ω})`. -/
theorem IsEProcess.measure_exists_ge_le {E : ℕ → Ω → ℝ} (h : IsEProcess E ℱ P) {c : ℝ}
    (hc : 0 < c) : P {ω | ∃ n : ℕ, c ≤ E n ω} ≤ ENNReal.ofReal (1 / c) := by
  let τ : Ω → WithTop ℕ := fun ω ↦ sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | c ≤ E n ω})
  have hτ_eq : τ = hittingAfter E (Set.Ici c) 0 := by
    ext ω; simp only [hittingAfter_def]; split_ifs with hex
    · obtain ⟨j, _, hj⟩ := hex
      have heq_set : {i : ℕ | 0 ≤ i ∧ E i ω ∈ Set.Ici c} = {n : ℕ | c ≤ E n ω} := by ext i; simp
      exact heq_set ▸ (WithTop.coe_sInf' ⟨j, hj⟩ (OrderBot.bddBelow _)).symm
    · have hemp : {n : ℕ | c ≤ E n ω} = ∅ := by
        ext i; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun hi ↦ hex ⟨i, Nat.zero_le i, hi⟩
      simp [τ, hemp]
  have hτ : IsStoppingTime ℱ τ :=
    hτ_eq ▸ h.stronglyAdapted.adapted.isStoppingTime_hittingAfter measurableSet_Ici
  have hsub : {ω | ∃ n : ℕ, c ≤ E n ω} ⊆
      {ω | c ≤ {x | τ x ≠ ⊤}.indicator (stoppedValue E τ) ω} := by
    rintro ω ⟨n, hn⟩
    have hne_top : hittingAfter E (Set.Ici c) 0 ω ≠ ⊤ := by
      rw [ne_eq, hittingAfter_eq_top_iff]; push Not; exact ⟨n, Nat.zero_le n, hn⟩
    rw [mem_ofPred_eq, Set.indicator_of_mem (show ω ∈ {x | τ x ≠ ⊤} from hτ_eq ▸ hne_top), hτ_eq]
    exact hittingAfter_mem_set_of_ne_top hne_top
  exact (measure_mono hsub).trans ((h.isEVariable_stoppedValue_indicator hτ).measure_ge_le hc)

/-- **Time-uniform Ville bound for e-processes (real-measure, general threshold `0 < c`)**. -/
theorem IsEProcess.measureReal_exists_ge_le {E : ℕ → Ω → ℝ} (h : IsEProcess E ℱ P) {c : ℝ}
    (hc : 0 < c) : P.real {ω | ∃ n : ℕ, c ≤ E n ω} ≤ 1 / c := by
  rw [measureReal_def, ← ENNReal.toReal_ofReal (one_div_nonneg.mpr hc.le)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.measure_exists_ge_le hc)

/-- **Time-uniform Ville bound for e-processes (`ℝ≥0∞`, reciprocal level `1 / α`)**: for any
e-process `E` and `0 < α`, `P {ω | ∃ n : ℕ, 1 / α ≤ E n ω} ≤ ENNReal.ofReal α`. -/
theorem IsEProcess.measure_exists_one_div_le {E : ℕ → Ω → ℝ} (h : IsEProcess E ℱ P) {α : ℝ}
    (hα : 0 < α) : P {ω | ∃ n : ℕ, 1 / α ≤ E n ω} ≤ ENNReal.ofReal α := by
  simpa only [one_div_one_div] using h.measure_exists_ge_le (one_div_pos.mpr hα)

/-- **Time-uniform Ville bound for e-processes (real-measure, reciprocal level `1 / α`)**: for any
e-process `E` and `0 < α`, `P.real {ω | ∃ n : ℕ, 1 / α ≤ E n ω} ≤ α`. -/
theorem IsEProcess.measureReal_exists_one_div_le {E : ℕ → Ω → ℝ} (h : IsEProcess E ℱ P) {α : ℝ}
    (hα : 0 < α) : P.real {ω | ∃ n : ℕ, 1 / α ≤ E n ω} ≤ α := by
  simpa only [one_div_one_div] using h.measureReal_exists_ge_le (one_div_pos.mpr hα)

end EProcessCharacterizationVille

/-! ### Nontrivial positive and negative witnesses on `Bool` -/

section Witnesses

private noncomputable abbrev eProcessCoin : Measure Bool :=
  bernoulliMeasure true false ⟨2⁻¹, by constructor <;> norm_num⟩

private lemma integral_eProcessCoin (g : Bool → ℝ) :
    ∫ b, g b ∂eProcessCoin = 2⁻¹ * g true + 2⁻¹ * g false := by
  simp only [eProcessCoin, integral_bernoulliMeasure, smul_eq_mul]; ring

private def revealFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by
    cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; exact le_rfl]
  le' i := by cases i <;> [exact bot_le; exact le_rfl]

private def twoStepBoolProcess (c : ℝ) (g : Bool → ℝ) : ℕ → Bool → ℝ
  | 0, _ => c
  | _ + 1, b => g b

private lemma stronglyAdapted_twoStepBoolProcess (c : ℝ) (g : Bool → ℝ) :
    StronglyAdapted revealFiltration (twoStepBoolProcess c g) := fun n ↦ by
  cases n
  · exact stronglyMeasurable_const
  · exact Measurable.stronglyMeasurable fun _ _ ↦ trivial

private lemma supermartingale_twoStepBoolProcess {c : ℝ} {g : Bool → ℝ}
    (hle : 2⁻¹ * g true + 2⁻¹ * g false ≤ c) :
    Supermartingale (twoStepBoolProcess c g) revealFiltration eProcessCoin := by
  refine supermartingale_of_setIntegral_succ_le (stronglyAdapted_twoStepBoolProcess c g)
    (fun _ ↦ Integrable.of_finite) fun i s hs ↦ ?_
  cases i with
  | zero =>
    change MeasurableSet[⊥] s at hs
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
    · simp
    · simp only [setIntegral_univ, twoStepBoolProcess]
      rw [integral_eProcessCoin, integral_const, probReal_univ, one_smul]
      exact hle
  | succ _ => exact le_rfl

private lemma isTestMartingale_fairDoubling :
    IsTestMartingale (twoStepBoolProcess 1 (fun b ↦ if b then 2 else 0))
      revealFiltration eProcessCoin := by
  have hmart : Martingale (twoStepBoolProcess 1 (fun b ↦ if b then 2 else 0))
      revealFiltration eProcessCoin := by
    refine martingale_of_setIntegral_eq_succ (stronglyAdapted_twoStepBoolProcess _ _)
      (fun _ ↦ Integrable.of_finite) fun i s hs ↦ ?_
    cases i with
    | zero =>
      change MeasurableSet[⊥] s at hs
      rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
      · simp
      · simp only [setIntegral_univ, twoStepBoolProcess]
        rw [integral_const, integral_eProcessCoin, probReal_univ]
        norm_num
    | succ _ => rfl
  refine ⟨hmart, fun n ↦ Eventually.of_forall fun b ↦ ?_, ?_⟩
  · cases n <;> cases b <;> norm_num [twoStepBoolProcess]
  · rw [integral_eProcessCoin]; norm_num [twoStepBoolProcess]

/-- Nontrivial positive and negative witnesses for `IsEVariable` on `Bool`: a nonconstant
e-variable attaining exact reciprocal Markov calibration `P.real {b | 1 / (2⁻¹) ≤ E₁ b} = 2⁻¹`,
and a nonnegative integrable random variable failing `IsEVariable`. -/
theorem exists_nontrivial_isEVariable_and_not :
    Nontrivial Bool ∧ ∃ (P : Measure Bool) (E₁ E₂ : Bool → ℝ),
      IsProbabilityMeasure P ∧ E₁ true ≠ E₁ false ∧ IsEVariable E₁ P ∧
      P.real {b | 1 / (2⁻¹ : ℝ) ≤ E₁ b} = 2⁻¹ ∧
      (∀ b, 0 ≤ E₂ b) ∧ Integrable E₂ P ∧ ¬ IsEVariable E₂ P := by
  let E₁ : Bool → ℝ := fun b ↦ if b then 2 else 0
  let E₂ : Bool → ℝ := fun b ↦ if b then 3 else 0
  refine ⟨inferInstance, eProcessCoin, E₁, E₂, inferInstance, by norm_num [E₁], ?_, ?_,
    fun b ↦ by cases b <;> norm_num [E₂], Integrable.of_finite, ?_⟩
  · refine ⟨Integrable.of_finite, Eventually.of_forall fun b ↦ by cases b <;> norm_num [E₁], ?_⟩
    rw [integral_eProcessCoin]; norm_num [E₁]
  · have hset : {b : Bool | 1 / (2⁻¹ : ℝ) ≤ E₁ b} = {true} := by ext b; cases b <;> norm_num [E₁]
    rw [hset]; simp [eProcessCoin]
  · intro hE₂; have hle := hE₂.integral_le_one; rw [integral_eProcessCoin] at hle
    norm_num [E₂] at hle

/-- Nontrivial positive and negative witnesses separating `IsTestMartingale`,
`IsTestSupermartingale`, and `IsEProcess` on `Bool`: a nonconstant test martingale `M`, a test
supermartingale `S` that is not a test martingale, an e-process `E` that is not a test
supermartingale, and a strongly adapted nonnegative process `B` that is not an e-process. -/
theorem exists_nontrivial_eProcess_hierarchy :
    Nontrivial Bool ∧
      ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
        (M S E B : ℕ → Bool → ℝ),
        IsProbabilityMeasure P ∧ M 1 true ≠ M 1 false ∧ IsTestMartingale M ℱ P ∧
        IsTestSupermartingale S ℱ P ∧ ¬ IsTestMartingale S ℱ P ∧
        IsEProcess E ℱ P ∧ ¬ IsTestSupermartingale E ℱ P ∧
        StronglyAdapted ℱ B ∧ (∀ n, 0 ≤ᵐ[P] B n) ∧ ¬ IsEProcess B ℱ P := by
  let M := twoStepBoolProcess 1 (fun b ↦ if b then 2 else 0)
  let S := twoStepBoolProcess 1 (fun b ↦ if b then 1 else 0)
  let E := twoStepBoolProcess 0 (fun b ↦ if b then 2 else 0)
  let B := twoStepBoolProcess 2 (fun _ ↦ 2)
  have hM : IsTestMartingale M revealFiltration eProcessCoin := isTestMartingale_fairDoubling
  have hS : IsTestSupermartingale S revealFiltration eProcessCoin :=
    ⟨supermartingale_twoStepBoolProcess (by norm_num),
      fun n ↦ Eventually.of_forall fun b ↦ by
        cases n <;> cases b <;> norm_num [S, twoStepBoolProcess],
      by rw [integral_eProcessCoin]; norm_num [S, twoStepBoolProcess]⟩
  have hnot_mart_S : ¬ IsTestMartingale S revealFiltration eProcessCoin := fun hm ↦ by
    have h1 := hm.integral_eq_one 1; rw [integral_eProcessCoin] at h1
    norm_num [S, twoStepBoolProcess] at h1
  have hE : IsEProcess E revealFiltration eProcessCoin :=
    hM.isTestSupermartingale.isEProcess_of_le (stronglyAdapted_twoStepBoolProcess _ _)
      (fun n ↦ Eventually.of_forall fun b ↦ by
        cases n <;> cases b <;> norm_num [E, twoStepBoolProcess])
      (fun n ↦ Eventually.of_forall fun b ↦ by
        cases n <;> cases b <;> norm_num [E, M, twoStepBoolProcess])
  have hnot_sup_E : ¬ IsTestSupermartingale E revealFiltration eProcessCoin := fun hs ↦ by
    have hle : ∫ b, E 1 b ∂eProcessCoin ≤ ∫ b, E 0 b ∂eProcessCoin := by
      simpa only [stoppedValue_const] using
        hs.supermartingale.expected_stoppedValue_le (isStoppingTime_const revealFiltration 1)
          (fun _ ↦ le_rfl)
    rw [integral_eProcessCoin, integral_eProcessCoin] at hle
    norm_num [E, twoStepBoolProcess] at hle
  have hnot_ep_B : ¬ IsEProcess B revealFiltration eProcessCoin := fun hb ↦ by
    have hle := hb.integral_le_one 0; rw [integral_eProcessCoin] at hle
    norm_num [B, twoStepBoolProcess] at hle
  exact ⟨inferInstance, eProcessCoin, revealFiltration, M, S, E, B, inferInstance,
    by norm_num [M, twoStepBoolProcess], hM, hS, hnot_mart_S, hE, hnot_sup_E,
    stronglyAdapted_twoStepBoolProcess _ _, fun n ↦ Eventually.of_forall fun b ↦ by
      cases n <;> cases b <;> norm_num [B, twoStepBoolProcess], hnot_ep_B⟩

end Witnesses

end ProbabilityTheory
