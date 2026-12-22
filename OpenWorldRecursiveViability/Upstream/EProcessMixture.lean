/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Statistics/Sequential/EProcessMixture.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import OpenWorldRecursiveViability.Upstream.EProcess

import Mathlib.Probability.Distributions.Bernoulli

/-!
# Finite Mixtures of E-Processes and First-Decision Stopping Times

This module develops two general tools of sequential game-theoretic testing on filtered measure and
probability spaces, building on `PaperLib.Statistics.Sequential.EProcess`:

- **Finite subconvex mixtures of test supermartingales and e-processes**: for any finite index set
  `s : Finset ι`, nonnegative weights `w : ι → ℝ` satisfying `∑ j ∈ s, w j ≤ 1`, and family of
  processes `E : ι → ℕ → Ω → ℝ`, the weighted linear combination
  `finsetMixtureProcess s w E n ω = ∑ j ∈ s, w j * E j n ω` preserves strong adaptedness,
  almost-everywhere nonnegativity, integrability, stopped values, `IsTestSupermartingale`,
  `IsEProcess`, and the infinite-horizon Ville maximal bound under arbitrary dependence across
  components.
- **First-decision stopping times and anytime-valid Type-I error control**: for any family of
  decision events `D : ℕ → Ω → Prop`, the first positive decision time
  `firstDecisionTime D ω = sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | 1 ≤ t ∧ D t ω})`
  satisfies exact sublevel, finiteness, antitonicity, and attainment characterizations and is an
  `ℱ`-stopping time whenever each `{ω | D t ω}` (`1 ≤ t`) is `ℱ t`-measurable. Over any composite
  null hypothesis `ℋ₀ : Set (Measure Ω)`, anytime-valid Type-I error control
  `HasAnytimeTypeIControl ℋ₀ τ ε` is characterized via the supremum over `ℋ₀` and admits a
  three-event union bound.
- **Nontrivial witnesses**: positive and negative witnesses on `Bool` and `Fin 2` demonstrating
  nontrivial subconvex mixtures, failure of `IsEProcess` under super-unit weight sums, and an
  adapted first-decision stopping time taking both finite value `1` and `⊤`.

All results are proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.finsetMixtureProcess`,
  `ProbabilityTheory.finsetMixtureProcess_def`,
  `ProbabilityTheory.finsetMixtureProcess_apply`,
  `ProbabilityTheory.finsetMixtureProcess_empty`,
  `ProbabilityTheory.finsetMixtureProcess_nonneg`,
  `ProbabilityTheory.ae_nonneg_finsetMixtureProcess`,
  `ProbabilityTheory.stronglyAdapted_finsetMixtureProcess`,
  `ProbabilityTheory.integrable_finsetMixtureProcess`,
  `ProbabilityTheory.stoppedValue_finsetMixtureProcess`,
  `ProbabilityTheory.indicator_stoppedValue_finsetMixtureProcess`.
- `ProbabilityTheory.IsTestSupermartingale.finsetMixtureProcess`,
  `ProbabilityTheory.IsEProcess.finsetMixtureProcess`,
  `ProbabilityTheory.IsEProcess.measure_exists_one_div_le_finsetMixture`,
  `ProbabilityTheory.IsEProcess.measureReal_exists_one_div_le_finsetMixture`,
  `ProbabilityTheory.IsTestSupermartingale.measure_exists_one_div_le_finsetMixture`,
  `ProbabilityTheory.IsTestSupermartingale.measureReal_exists_one_div_le_finsetMixture`.
- `ProbabilityTheory.firstDecisionTime`,
  `ProbabilityTheory.firstDecisionTime_def`,
  `ProbabilityTheory.firstDecisionTime_apply`,
  `ProbabilityTheory.firstDecisionTime_le_iff`,
  `ProbabilityTheory.firstDecisionTime_ne_zero`,
  `ProbabilityTheory.firstDecisionTime_eq_top_iff`,
  `ProbabilityTheory.firstDecisionTime_ne_top_iff`,
  `ProbabilityTheory.firstDecisionTime_lt_top_iff`,
  `ProbabilityTheory.firstDecisionTime_anti`,
  `ProbabilityTheory.decision_of_firstDecisionTime_eq`,
  `ProbabilityTheory.isStoppingTime_firstDecisionTime`.
- `ProbabilityTheory.HasAnytimeTypeIControl`,
  `ProbabilityTheory.hasAnytimeTypeIControl_def`,
  `ProbabilityTheory.hasAnytimeTypeIControl_iff`,
  `ProbabilityTheory.hasAnytimeTypeIControl_iff_sSup_le`,
  `ProbabilityTheory.hasAnytimeTypeIControl_of_subset_union_three`,
  `ProbabilityTheory.IsEProcess.hasAnytimeTypeIControl_firstDecisionTime_finsetMixture`.
- `ProbabilityTheory.exists_nontrivial_finsetMixture_and_firstDecisionTime`.
-/


open Filter Function Set MeasureTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Finite subconvex mixtures of test supermartingales and e-processes -/

section FinsetMixture

/-- Finite weighted linear combination of a family of real-valued discrete-time processes
`E : ι → ℕ → Ω → ℝ` over a finite index set `s : Finset ι` with real weights `w : ι → ℝ`. -/
def finsetMixtureProcess {ι Ω : Type*} (s : Finset ι) (w : ι → ℝ) (E : ι → ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ s, w j * E j n ω

/-- Definitional expansion of `finsetMixtureProcess`. -/
lemma finsetMixtureProcess_def {ι Ω : Type*} (s : Finset ι) (w : ι → ℝ) (E : ι → ℕ → Ω → ℝ) :
    finsetMixtureProcess s w E = fun n ω ↦ ∑ j ∈ s, w j * E j n ω :=
  rfl

/-- Pointwise evaluation of a finite mixture process. -/
@[simp]
lemma finsetMixtureProcess_apply {ι Ω : Type*} (s : Finset ι) (w : ι → ℝ) (E : ι → ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    finsetMixtureProcess s w E n ω = ∑ j ∈ s, w j * E j n ω :=
  rfl

/-- The empty mixture is the identically zero process. -/
@[simp]
lemma finsetMixtureProcess_empty {ι Ω : Type*} (w : ι → ℝ) (E : ι → ℕ → Ω → ℝ) :
    finsetMixtureProcess (∅ : Finset ι) w E = 0 := by
  ext n ω
  simp

/-- Nonnegative weights and nonnegative component values yield a nonnegative mixture value. -/
lemma finsetMixtureProcess_nonneg {ι Ω : Type*} {s : Finset ι} {w : ι → ℝ} {E : ι → ℕ → Ω → ℝ}
    {n : ℕ} {ω : Ω} (hw : ∀ j ∈ s, 0 ≤ w j) (hE : ∀ j ∈ s, 0 ≤ E j n ω) :
    0 ≤ finsetMixtureProcess s w E n ω :=
  Finset.sum_nonneg fun j hj ↦ mul_nonneg (hw j hj) (hE j hj)

/-- Almost-everywhere nonnegativity of a finite mixture with nonnegative weights. -/
lemma ae_nonneg_finsetMixtureProcess {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {s : Finset ι} {w : ι → ℝ} {E : ι → ℕ → Ω → ℝ} {n : ℕ}
    (hw : ∀ j ∈ s, 0 ≤ w j) (hE : ∀ j ∈ s, 0 ≤ᵐ[P] E j n) :
    0 ≤ᵐ[P] finsetMixtureProcess s w E n := by
  have hall : ∀ᵐ ω ∂P, ∀ j ∈ s, 0 ≤ E j n ω := (ae_ball_iff s.countable_toSet).2 hE
  filter_upwards [hall] with ω hω using finsetMixtureProcess_nonneg hw hω

/-- A finite mixture of strongly `ℱ`-adapted processes is strongly `ℱ`-adapted. -/
lemma stronglyAdapted_finsetMixtureProcess {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {s : Finset ι} {w : ι → ℝ} {E : ι → ℕ → Ω → ℝ}
    (hE : ∀ j ∈ s, StronglyAdapted ℱ (E j)) :
    StronglyAdapted ℱ (finsetMixtureProcess s w E) := fun n ↦ by
  change StronglyMeasurable[ℱ n] fun ω ↦ ∑ j ∈ s, w j * E j n ω
  exact Finset.stronglyMeasurable_fun_sum s fun j hj ↦ (hE j hj n).const_mul (w j)

/-- Each time slice of a finite mixture of `P`-integrable processes is `P`-integrable. -/
lemma integrable_finsetMixtureProcess {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {s : Finset ι} {w : ι → ℝ} {E : ι → ℕ → Ω → ℝ} {n : ℕ}
    (hE : ∀ j ∈ s, Integrable (E j n) P) :
    Integrable (finsetMixtureProcess s w E n) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [finsetMixtureProcess_empty]
    exact integrable_zero _ _ _
  | insert a t ha ih =>
    have heq : finsetMixtureProcess (insert a t) w E n =
        (fun ω ↦ w a * E a n ω) + finsetMixtureProcess t w E n := by
      ext ω
      simp [Finset.sum_insert ha]
    rw [heq]
    exact ((hE a (Finset.mem_insert_self a t)).const_mul (w a)).add
      (ih fun j hj ↦ hE j (Finset.mem_insert_of_mem hj))

/-- Stopping a finite mixture process commutes with forming the weighted sum. -/
lemma stoppedValue_finsetMixtureProcess {ι Ω : Type*} (s : Finset ι) (w : ι → ℝ)
    (E : ι → ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ) (ω : Ω) :
    stoppedValue (finsetMixtureProcess s w E) τ ω = ∑ j ∈ s, w j * stoppedValue (E j) τ ω := by
  simp only [stoppedValue, finsetMixtureProcess_apply]

/-- The finite-horizon indicator of a stopped mixture equals the weighted sum of the finite-horizon
indicators of the stopped component processes. -/
lemma indicator_stoppedValue_finsetMixtureProcess {ι Ω : Type*} (s : Finset ι) (w : ι → ℝ)
    (E : ι → ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ) :
    {ω | τ ω ≠ ⊤}.indicator (stoppedValue (finsetMixtureProcess s w E) τ) =
      fun ω ↦ ∑ j ∈ s, w j * {ω | τ ω ≠ ⊤}.indicator (stoppedValue (E j) τ) ω := by
  ext ω
  by_cases hω : τ ω = ⊤
  · simp [hω]
  · have hmem : ω ∈ {x | τ x ≠ ⊤} := hω
    simp [Set.indicator_of_mem hmem, stoppedValue_finsetMixtureProcess]

private lemma supermartingale_finsetMixtureProcess {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {s : Finset ι} {w : ι → ℝ} {M : ι → ℕ → Ω → ℝ}
    (hw_nn : ∀ j ∈ s, 0 ≤ w j) (hM : ∀ j ∈ s, Supermartingale (M j) ℱ P) :
    Supermartingale (finsetMixtureProcess s w M) ℱ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [finsetMixtureProcess_empty]
    exact (martingale_zero (E := ℝ) ℱ P).supermartingale
  | insert a t ha ih =>
    have hwa : 0 ≤ w a := hw_nn a (Finset.mem_insert_self a t)
    have hMa : Supermartingale (M a) ℱ P := hM a (Finset.mem_insert_self a t)
    have hMt : Supermartingale (finsetMixtureProcess t w M) ℱ P :=
      ih (fun j hj ↦ hw_nn j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hM j (Finset.mem_insert_of_mem hj))
    have heq : finsetMixtureProcess (insert a t) w M =
        w a • M a + finsetMixtureProcess t w M := by
      ext n ω
      simp [Finset.sum_insert ha, smul_eq_mul]
    rw [heq]
    exact (hMa.smul_nonneg hwa).add hMt

private lemma integral_finsetMixtureProcess_eq {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {s : Finset ι} {w : ι → ℝ} {E : ι → ℕ → Ω → ℝ} {n : ℕ}
    (hE : ∀ j ∈ s, Integrable (E j n) P) :
    ∫ ω, finsetMixtureProcess s w E n ω ∂P = ∑ j ∈ s, w j * ∫ ω, E j n ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [finsetMixtureProcess_empty]
    simp
  | insert a t ha ih =>
    have ha_int : Integrable (fun ω ↦ w a * E a n ω) P :=
      (hE a (Finset.mem_insert_self a t)).const_mul (w a)
    have ht_int : Integrable (finsetMixtureProcess t w E n) P :=
      integrable_finsetMixtureProcess fun j hj ↦ hE j (Finset.mem_insert_of_mem hj)
    have heq : finsetMixtureProcess (insert a t) w E n =
        (fun ω ↦ w a * E a n ω) + finsetMixtureProcess t w E n := by
      ext ω
      simp [Finset.sum_insert ha]
    rw [heq, Pi.add_def, integral_add ha_int ht_int, integral_const_mul,
      ih fun j hj ↦ hE j (Finset.mem_insert_of_mem hj), Finset.sum_insert ha]

/-- **Finite subconvex mixtures of test supermartingales**: if `0 ≤ w j` for `j ∈ s`,
`∑ j ∈ s, w j ≤ 1`, and each `M j` (`j ∈ s`) is a test supermartingale on `(Ω, ℱ, P)`, then
`finsetMixtureProcess s w M` is a test supermartingale on `(Ω, ℱ, P)`. -/
theorem IsTestSupermartingale.finsetMixtureProcess {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {s : Finset ι} {w : ι → ℝ} {M : ι → ℕ → Ω → ℝ}
    (hw_nn : ∀ j ∈ s, 0 ≤ w j) (hw_sum : ∑ j ∈ s, w j ≤ 1)
    (hM : ∀ j ∈ s, IsTestSupermartingale (M j) ℱ P) :
    IsTestSupermartingale (ProbabilityTheory.finsetMixtureProcess s w M) ℱ P := by
  refine ⟨supermartingale_finsetMixtureProcess hw_nn fun j hj ↦ (hM j hj).supermartingale,
    fun n ↦ ae_nonneg_finsetMixtureProcess hw_nn fun j hj ↦ (hM j hj).ae_nonneg n, ?_⟩
  calc ∫ ω, ProbabilityTheory.finsetMixtureProcess s w M 0 ω ∂P
      = ∑ j ∈ s, w j * ∫ ω, M j 0 ω ∂P :=
        integral_finsetMixtureProcess_eq fun j hj ↦ (hM j hj).integrable 0
    _ ≤ ∑ j ∈ s, w j * 1 := by
        refine Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_left (hM j hj).integral_zero_le_one (hw_nn j hj)
    _ = ∑ j ∈ s, w j := by simp
    _ ≤ 1 := hw_sum

/-- **Finite subconvex mixtures of e-processes**: if `0 ≤ w j` for `j ∈ s`, `∑ j ∈ s, w j ≤ 1`,
and each `E j` (`j ∈ s`) is an e-process on `(Ω, ℱ, P)`, then `finsetMixtureProcess s w E` is an
e-process on `(Ω, ℱ, P)` under arbitrary dependence across components. -/
theorem IsEProcess.finsetMixtureProcess {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {s : Finset ι} {w : ι → ℝ} {E : ι → ℕ → Ω → ℝ}
    (hw_nn : ∀ j ∈ s, 0 ≤ w j) (hw_sum : ∑ j ∈ s, w j ≤ 1)
    (hE : ∀ j ∈ s, IsEProcess (E j) ℱ P) :
    IsEProcess (ProbabilityTheory.finsetMixtureProcess s w E) ℱ P := by
  refine ⟨stronglyAdapted_finsetMixtureProcess fun j hj ↦ (hE j hj).stronglyAdapted,
    fun n ↦ ae_nonneg_finsetMixtureProcess hw_nn fun j hj ↦ (hE j hj).ae_nonneg n,
    fun τ hτ ↦ ?_⟩
  rw [indicator_stoppedValue_finsetMixtureProcess]
  exact IsEVariable.sum_mul hw_nn hw_sum fun j hj ↦
    (hE j hj).isEVariable_stoppedValue_indicator hτ

/-- **Time-uniform Ville bound for finite subconvex mixtures of e-processes (`ℝ≥0∞` form)**:
for `0 < α`, `P {ω | ∃ n : ℕ, 1 / α ≤ finsetMixtureProcess s w E n ω} ≤ ENNReal.ofReal α`. -/
theorem IsEProcess.measure_exists_one_div_le_finsetMixture {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {s : Finset ι} {w : ι → ℝ} {E : ι → ℕ → Ω → ℝ}
    (hw_nn : ∀ j ∈ s, 0 ≤ w j) (hw_sum : ∑ j ∈ s, w j ≤ 1)
    (hE : ∀ j ∈ s, IsEProcess (E j) ℱ P) {α : ℝ} (hα : 0 < α) :
    P {ω | ∃ n : ℕ, 1 / α ≤ ProbabilityTheory.finsetMixtureProcess s w E n ω} ≤
      ENNReal.ofReal α :=
  (IsEProcess.finsetMixtureProcess hw_nn hw_sum hE).measure_exists_one_div_le hα

/-- **Time-uniform Ville bound for finite subconvex mixtures of e-processes (real-measure form)**:
for `0 < α`, `P.real {ω | ∃ n : ℕ, 1 / α ≤ finsetMixtureProcess s w E n ω} ≤ α`. -/
theorem IsEProcess.measureReal_exists_one_div_le_finsetMixture {ι Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {s : Finset ι} {w : ι → ℝ}
    {E : ι → ℕ → Ω → ℝ} (hw_nn : ∀ j ∈ s, 0 ≤ w j) (hw_sum : ∑ j ∈ s, w j ≤ 1)
    (hE : ∀ j ∈ s, IsEProcess (E j) ℱ P) {α : ℝ} (hα : 0 < α) :
    P.real {ω | ∃ n : ℕ, 1 / α ≤ ProbabilityTheory.finsetMixtureProcess s w E n ω} ≤ α :=
  (IsEProcess.finsetMixtureProcess hw_nn hw_sum hE).measureReal_exists_one_div_le hα

/-- **Time-uniform Ville bound for finite subconvex mixtures of test supermartingales (`ℝ≥0∞`
form)**: on a σ-finite filtration, for `0 < α`,
`P {ω | ∃ n : ℕ, 1 / α ≤ finsetMixtureProcess s w M n ω} ≤ ENNReal.ofReal α`. -/
theorem IsTestSupermartingale.measure_exists_one_div_le_finsetMixture {ι Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [SigmaFiniteFiltration P ℱ]
    {s : Finset ι} {w : ι → ℝ} {M : ι → ℕ → Ω → ℝ}
    (hw_nn : ∀ j ∈ s, 0 ≤ w j) (hw_sum : ∑ j ∈ s, w j ≤ 1)
    (hM : ∀ j ∈ s, IsTestSupermartingale (M j) ℱ P) {α : ℝ} (hα : 0 < α) :
    P {ω | ∃ n : ℕ, 1 / α ≤ ProbabilityTheory.finsetMixtureProcess s w M n ω} ≤
      ENNReal.ofReal α :=
  (IsTestSupermartingale.finsetMixtureProcess hw_nn hw_sum hM).isEProcess.measure_exists_one_div_le
    hα

/-- **Time-uniform Ville bound for finite subconvex mixtures of test supermartingales
(real-measure form)**: on a σ-finite filtration, for `0 < α`,
`P.real {ω | ∃ n : ℕ, 1 / α ≤ finsetMixtureProcess s w M n ω} ≤ α`. -/
theorem IsTestSupermartingale.measureReal_exists_one_div_le_finsetMixture {ι Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [SigmaFiniteFiltration P ℱ]
    {s : Finset ι} {w : ι → ℝ} {M : ι → ℕ → Ω → ℝ}
    (hw_nn : ∀ j ∈ s, 0 ≤ w j) (hw_sum : ∑ j ∈ s, w j ≤ 1)
    (hM : ∀ j ∈ s, IsTestSupermartingale (M j) ℱ P) {α : ℝ} (hα : 0 < α) :
    P.real {ω | ∃ n : ℕ, 1 / α ≤ ProbabilityTheory.finsetMixtureProcess s w M n ω} ≤ α := by
  have hE := (IsTestSupermartingale.finsetMixtureProcess hw_nn hw_sum hM).isEProcess
  exact hE.measureReal_exists_one_div_le hα

end FinsetMixture

/-! ### First-decision stopping times and anytime-valid Type-I error control -/

section FirstDecisionTime

/-- First positive time `t ≥ 1` at which a sequential decision predicate `D : ℕ → Ω → Prop` holds,
taking the value `⊤` if `D t ω` never holds for any `t ≥ 1`. -/
noncomputable def firstDecisionTime {Ω : Type*} (D : ℕ → Ω → Prop) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | 1 ≤ t ∧ D t ω})

/-- Definitional expansion of `firstDecisionTime`. -/
lemma firstDecisionTime_def {Ω : Type*} (D : ℕ → Ω → Prop) :
    firstDecisionTime D = fun ω ↦ sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | 1 ≤ t ∧ D t ω}) :=
  rfl

/-- Pointwise evaluation of `firstDecisionTime`. -/
lemma firstDecisionTime_apply {Ω : Type*} (D : ℕ → Ω → Prop) (ω : Ω) :
    firstDecisionTime D ω = sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | 1 ≤ t ∧ D t ω}) :=
  rfl

/-- Sublevel characterization of `firstDecisionTime`: stopping occurs by time `n` if and only if
some positive time `1 ≤ t ≤ n` satisfies `D t ω`. -/
lemma firstDecisionTime_le_iff {Ω : Type*} {D : ℕ → Ω → Prop} {ω : Ω} {n : ℕ} :
    firstDecisionTime D ω ≤ (n : WithTop ℕ) ↔ ∃ t : ℕ, 1 ≤ t ∧ t ≤ n ∧ D t ω := by
  set S : Set ℕ := {t : ℕ | 1 ≤ t ∧ D t ω}
  constructor
  · intro hle
    have hS : S.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have htop : firstDecisionTime D ω = ⊤ := by
        simp [firstDecisionTime_apply, S, hemp]
      rw [htop] at hle
      exact (WithTop.coe_ne_top (a := n)) (top_le_iff.mp hle)
    have hcast : firstDecisionTime D ω = ((sInf S : ℕ) : WithTop ℕ) :=
      (WithTop.coe_sInf' hS (OrderBot.bddBelow S)).symm
    rw [hcast, Nat.cast_le] at hle
    have hmem : sInf S ∈ S := Nat.sInf_mem hS
    exact ⟨sInf S, hmem.1, hle, hmem.2⟩
  · rintro ⟨t, ht1, htn, hDt⟩
    have hmem : (t : WithTop ℕ) ∈ (Nat.cast : ℕ → WithTop ℕ) '' S := ⟨t, ⟨ht1, hDt⟩, rfl⟩
    exact (sInf_le hmem).trans (Nat.cast_le.mpr htn)

/-- `firstDecisionTime` only considers positive times `t ≥ 1` and therefore never equals `0`. -/
@[simp]
lemma firstDecisionTime_ne_zero {Ω : Type*} (D : ℕ → Ω → Prop) (ω : Ω) :
    firstDecisionTime D ω ≠ 0 := by
  intro h0
  have hle : firstDecisionTime D ω ≤ ((0 : ℕ) : WithTop ℕ) := by simpa using h0.le
  obtain ⟨t, ht1, ht0, _⟩ := firstDecisionTime_le_iff.mp hle
  omega

/-- `firstDecisionTime D ω = ⊤` if and only if `D t ω` fails for every positive time `t ≥ 1`. -/
lemma firstDecisionTime_eq_top_iff {Ω : Type*} {D : ℕ → Ω → Prop} {ω : Ω} :
    firstDecisionTime D ω = ⊤ ↔ ∀ t : ℕ, 1 ≤ t → ¬ D t ω := by
  rw [firstDecisionTime_apply, sInf_eq_top]
  constructor
  · intro h t ht1 hDt
    exact WithTop.coe_ne_top (h (t : WithTop ℕ) ⟨t, ⟨ht1, hDt⟩, rfl⟩)
  · rintro h _ ⟨t, ⟨ht1, hDt⟩, rfl⟩
    exact (h t ht1 hDt).elim

/-- `firstDecisionTime D ω ≠ ⊤` if and only if `D t ω` holds at some positive time `t ≥ 1`. -/
lemma firstDecisionTime_ne_top_iff {Ω : Type*} {D : ℕ → Ω → Prop} {ω : Ω} :
    firstDecisionTime D ω ≠ ⊤ ↔ ∃ t : ℕ, 1 ≤ t ∧ D t ω := by
  rw [ne_eq, firstDecisionTime_eq_top_iff]
  push Not
  rfl

/-- `firstDecisionTime D ω < ⊤` if and only if `D t ω` holds at some positive time `t ≥ 1`. -/
lemma firstDecisionTime_lt_top_iff {Ω : Type*} {D : ℕ → Ω → Prop} {ω : Ω} :
    firstDecisionTime D ω < ⊤ ↔ ∃ t : ℕ, 1 ≤ t ∧ D t ω := by
  rw [lt_top_iff_ne_top, firstDecisionTime_ne_top_iff]

/-- Monotonicity (antitonicity) of `firstDecisionTime`: a weaker decision rule stops no later. -/
lemma firstDecisionTime_anti {Ω : Type*} {D₁ D₂ : ℕ → Ω → Prop} {ω : Ω}
    (h : ∀ t : ℕ, 1 ≤ t → D₁ t ω → D₂ t ω) :
    firstDecisionTime D₂ ω ≤ firstDecisionTime D₁ ω :=
  sInf_le_sInf (Set.image_mono fun t ht ↦ ⟨ht.1, h t ht.1 ht.2⟩)

/-- Whenever `firstDecisionTime D ω` attains a finite value `t : ℕ`, we have `1 ≤ t` and `D t ω`. -/
lemma decision_of_firstDecisionTime_eq {Ω : Type*} {D : ℕ → Ω → Prop} {ω : Ω} {t : ℕ}
    (h : firstDecisionTime D ω = (t : WithTop ℕ)) :
    1 ≤ t ∧ D t ω := by
  set S : Set ℕ := {k : ℕ | 1 ≤ k ∧ D k ω}
  have hne : firstDecisionTime D ω ≠ ⊤ := by
    rw [h]
    exact WithTop.coe_ne_top
  obtain ⟨k, hk1, hDk⟩ := firstDecisionTime_ne_top_iff.mp hne
  have hS : S.Nonempty := ⟨k, hk1, hDk⟩
  have hcast : firstDecisionTime D ω = ((sInf S : ℕ) : WithTop ℕ) :=
    (WithTop.coe_sInf' hS (OrderBot.bddBelow S)).symm
  have hsInf : sInf S = t := WithTop.coe_injective (hcast.symm.trans h)
  have hmem : sInf S ∈ S := Nat.sInf_mem hS
  rwa [hsInf] at hmem

/-- **Adaptedness yields a stopping time**: if `{ω | D t ω}` is `ℱ t`-measurable for every
`t ≥ 1`, then `firstDecisionTime D` is an `ℱ`-stopping time. -/
theorem isStoppingTime_firstDecisionTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {D : ℕ → Ω → Prop}
    (hD : ∀ t : ℕ, 1 ≤ t → MeasurableSet[ℱ t] {ω | D t ω}) :
    IsStoppingTime ℱ (firstDecisionTime D) := by
  intro n
  have hset : {ω | firstDecisionTime D ω ≤ (n : WithTop ℕ)} =
      ⋃ t ∈ Finset.Icc 1 n, {ω | D t ω} := by
    ext ω
    simp [firstDecisionTime_le_iff, and_assoc]
  change MeasurableSet[ℱ n] {ω | firstDecisionTime D ω ≤ (n : WithTop ℕ)}
  rw [hset]
  exact Finset.measurableSet_biUnion (Finset.Icc 1 n) fun t ht ↦
    ℱ.mono (Finset.mem_Icc.mp ht).2 _ (hD t (Finset.mem_Icc.mp ht).1)

end FirstDecisionTime

section AnytimeTypeIControl

/-- A stopping time `τ : Ω → WithTop ℕ` has *anytime-valid Type-I error control* at level `ε` over
a composite null hypothesis `ℋ₀ : Set (Measure Ω)` if the real `P`-measure of finite stopping
`{ω | τ ω ≠ ⊤}` is at most `ε` for every `P ∈ ℋ₀`. -/
def HasAnytimeTypeIControl {Ω : Type*} [MeasurableSpace Ω] (ℋ₀ : Set (Measure Ω))
    (τ : Ω → WithTop ℕ) (ε : ℝ) : Prop :=
  ∀ P ∈ ℋ₀, P.real {ω | τ ω ≠ ⊤} ≤ ε

/-- Definitional expansion of `HasAnytimeTypeIControl`. -/
lemma hasAnytimeTypeIControl_def {Ω : Type*} [MeasurableSpace Ω] (ℋ₀ : Set (Measure Ω))
    (τ : Ω → WithTop ℕ) (ε : ℝ) :
    HasAnytimeTypeIControl ℋ₀ τ ε = ∀ P ∈ ℋ₀, P.real {ω | τ ω ≠ ⊤} ≤ ε :=
  rfl

/-- Characterization of `HasAnytimeTypeIControl`. -/
lemma hasAnytimeTypeIControl_iff {Ω : Type*} [MeasurableSpace Ω] {ℋ₀ : Set (Measure Ω)}
    {τ : Ω → WithTop ℕ} {ε : ℝ} :
    HasAnytimeTypeIControl ℋ₀ τ ε ↔ ∀ P ∈ ℋ₀, P.real {ω | τ ω ≠ ⊤} ≤ ε :=
  Iff.rfl

/-- **Supremum characterization of anytime-valid Type-I error control**: for a nonempty family
`ℋ₀` of probability measures, `HasAnytimeTypeIControl ℋ₀ τ ε` holds if and only if
`sSup ((fun P : Measure Ω ↦ P.real {ω | τ ω ≠ ⊤}) '' ℋ₀) ≤ ε`. -/
theorem hasAnytimeTypeIControl_iff_sSup_le {Ω : Type*} [MeasurableSpace Ω]
    {ℋ₀ : Set (Measure Ω)} {τ : Ω → WithTop ℕ} {ε : ℝ}
    (hℋ₀ : ℋ₀.Nonempty) (hprob : ∀ P ∈ ℋ₀, IsProbabilityMeasure P) :
    HasAnytimeTypeIControl ℋ₀ τ ε ↔
      sSup ((fun P : Measure Ω ↦ P.real {ω | τ ω ≠ ⊤}) '' ℋ₀) ≤ ε := by
  have hbdd : BddAbove ((fun P : Measure Ω ↦ P.real {ω | τ ω ≠ ⊤}) '' ℋ₀) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure P := hprob P hP
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rw [csSup_le_iff hbdd (hℋ₀.image _)]
  simp [HasAnytimeTypeIControl]

/-- **Three-event union bound for anytime-valid Type-I error control**: if under every probability
measure `P ∈ ℋ₀`, the finite-stopping event `{ω | τ ω ≠ ⊤}` is contained in a union `A ∪ B ∪ C`
with `P.real A + P.real B + P.real C ≤ ε`, then `HasAnytimeTypeIControl ℋ₀ τ ε`. -/
theorem hasAnytimeTypeIControl_of_subset_union_three {Ω : Type*} [MeasurableSpace Ω]
    {ℋ₀ : Set (Measure Ω)} {τ : Ω → WithTop ℕ} {ε : ℝ}
    (hprob : ∀ P ∈ ℋ₀, IsProbabilityMeasure P)
    (hcov : ∀ P ∈ ℋ₀, ∃ A B C : Set Ω,
      {ω | τ ω ≠ ⊤} ⊆ A ∪ B ∪ C ∧ P.real A + P.real B + P.real C ≤ ε) :
    HasAnytimeTypeIControl ℋ₀ τ ε := by
  intro P hP
  have : IsProbabilityMeasure P := hprob P hP
  obtain ⟨A, B, C, hsub, hsum⟩ := hcov P hP
  calc P.real {ω | τ ω ≠ ⊤}
      ≤ P.real (A ∪ B ∪ C) := measureReal_mono hsub
    _ ≤ P.real (A ∪ B) + P.real C := measureReal_union_le (A ∪ B) C
    _ ≤ (P.real A + P.real B) + P.real C := by gcongr; exact measureReal_union_le A B
    _ ≤ ε := hsum

/-- **Anytime-valid Type-I error control for thresholded finite e-process mixtures**: if every
component `E j` (`j ∈ s`) is an e-process under every `P ∈ ℋ₀` and the weights are subconvex, then
the first positive time at which `finsetMixtureProcess s w E t ω ≥ 1 / α` satisfies
`HasAnytimeTypeIControl ℋ₀ _ α`. -/
theorem IsEProcess.hasAnytimeTypeIControl_firstDecisionTime_finsetMixture {ι Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {ℋ₀ : Set (Measure Ω)}
    {s : Finset ι} {w : ι → ℝ} {E : ι → ℕ → Ω → ℝ} {α : ℝ}
    (hα : 0 < α) (hw_nn : ∀ j ∈ s, 0 ≤ w j) (hw_sum : ∑ j ∈ s, w j ≤ 1)
    (hE : ∀ P ∈ ℋ₀, ∀ j ∈ s, IsEProcess (E j) ℱ P) :
    HasAnytimeTypeIControl ℋ₀
      (firstDecisionTime fun t ω ↦ 1 / α ≤ ProbabilityTheory.finsetMixtureProcess s w E t ω) α := by
  intro P hP
  have hsub :
      {ω | firstDecisionTime
        (fun t ω ↦ 1 / α ≤ ProbabilityTheory.finsetMixtureProcess s w E t ω) ω ≠ ⊤} ⊆
      {ω | ∃ n : ℕ, 1 / α ≤ ProbabilityTheory.finsetMixtureProcess s w E n ω} := by
    intro ω hω
    obtain ⟨t, _, ht⟩ := firstDecisionTime_ne_top_iff.mp hω
    exact ⟨t, ht⟩
  have hfin : P {ω | ∃ n : ℕ, 1 / α ≤ ProbabilityTheory.finsetMixtureProcess s w E n ω} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (IsEProcess.measure_exists_one_div_le_finsetMixture hw_nn hw_sum (hE P hP) hα)
  exact (measureReal_mono hsub hfin).trans
    (IsEProcess.measureReal_exists_one_div_le_finsetMixture hw_nn hw_sum (hE P hP) hα)

end AnytimeTypeIControl

/-! ### Nontrivial witnesses on `Bool` and `Fin 2` -/

section Witnesses

private noncomputable abbrev mixCoin : Measure Bool :=
  bernoulliMeasure true false ⟨2⁻¹, by constructor <;> norm_num⟩

private lemma integral_mixCoin (g : Bool → ℝ) :
    ∫ b, g b ∂mixCoin = 2⁻¹ * g true + 2⁻¹ * g false := by
  simp only [mixCoin, integral_bernoulliMeasure, smul_eq_mul]
  ring

private def mixFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ _ =>
      cases j with
      | zero => omega
      | succ _ => exact le_rfl
  le' i := by
    cases i with
    | zero => exact bot_le
    | succ _ => exact le_rfl

private def mixTwoStep (c : ℝ) (g : Bool → ℝ) : ℕ → Bool → ℝ
  | 0, _ => c
  | _ + 1, b => g b

private lemma stronglyAdapted_mixTwoStep (c : ℝ) (g : Bool → ℝ) :
    StronglyAdapted mixFiltration (mixTwoStep c g) := fun n ↦ by
  cases n
  · exact stronglyMeasurable_const
  · exact Measurable.stronglyMeasurable fun _ _ ↦ trivial

private lemma supermartingale_mixTwoStep {c : ℝ} {g : Bool → ℝ}
    (hle : 2⁻¹ * g true + 2⁻¹ * g false ≤ c) :
    Supermartingale (mixTwoStep c g) mixFiltration mixCoin := by
  refine supermartingale_of_setIntegral_succ_le (stronglyAdapted_mixTwoStep c g)
    (fun _ ↦ Integrable.of_finite) fun i s hs ↦ ?_
  cases i with
  | zero =>
    change MeasurableSet[⊥] s at hs
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
    · simp
    · simp only [setIntegral_univ, mixTwoStep]
      rw [integral_mixCoin, integral_const, probReal_univ, one_smul]
      exact hle
  | succ _ => exact le_rfl

/-- Nontrivial positive and negative witnesses on `Bool` and `Fin 2`:
1. A two-component strictly subconvex mixture of distinct test supermartingales is a test
   supermartingale and an e-process taking distinct values on `true` and `false`, whereas a
   super-unit weight sum fails `IsEProcess` even on constant `1` e-processes.
2. An adapted decision rule `D` yields an `ℱ`-stopping time `firstDecisionTime D` taking finite
   value `1` on `true` and `⊤` on `false`, with anytime-valid Type-I error control at level `2⁻¹`.
-/
theorem exists_nontrivial_finsetMixture_and_firstDecisionTime :
    Nontrivial Bool ∧
      ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
        (w wBad : Fin 2 → ℝ) (M C : Fin 2 → ℕ → Bool → ℝ) (D : ℕ → Bool → Prop),
        IsProbabilityMeasure P ∧
        (∀ j : Fin 2, 0 ≤ w j) ∧ (∑ j : Fin 2, w j ≤ 1) ∧
        (∀ j : Fin 2, IsTestSupermartingale (M j) ℱ P) ∧
        M 0 1 true ≠ M 1 1 true ∧
        IsTestSupermartingale (finsetMixtureProcess Finset.univ w M) ℱ P ∧
        IsEProcess (finsetMixtureProcess Finset.univ w M) ℱ P ∧
        finsetMixtureProcess Finset.univ w M 1 true ≠
          finsetMixtureProcess Finset.univ w M 1 false ∧
        (∀ j : Fin 2, 0 ≤ wBad j) ∧ (1 < ∑ j : Fin 2, wBad j) ∧
        (∀ j : Fin 2, IsEProcess (C j) ℱ P) ∧
        ¬ IsEProcess (finsetMixtureProcess Finset.univ wBad C) ℱ P ∧
        (∀ t : ℕ, 1 ≤ t → MeasurableSet[ℱ t] {b | D t b}) ∧
        IsStoppingTime ℱ (firstDecisionTime D) ∧
        firstDecisionTime D true = 1 ∧ firstDecisionTime D false = ⊤ ∧
        HasAnytimeTypeIControl {P} (firstDecisionTime D) (2⁻¹ : ℝ) := by
  let w : Fin 2 → ℝ := ![2⁻¹, 4⁻¹]
  let wBad : Fin 2 → ℝ := ![3 / 4, 3 / 4]
  let M : Fin 2 → ℕ → Bool → ℝ :=
    ![mixTwoStep 1 (fun b ↦ if b then 2 else 0), mixTwoStep 1 (fun b ↦ if b then 0 else 2)]
  let C : Fin 2 → ℕ → Bool → ℝ := fun _ ↦ 1
  let D : ℕ → Bool → Prop := fun _ b ↦ b = true
  have hw_nn : ∀ j : Fin 2, 0 ≤ w j := fun j ↦ by fin_cases j <;> norm_num [w]
  have hw_sum : ∑ j : Fin 2, w j ≤ 1 := by simp [w, Fin.sum_univ_two]; norm_num
  have hM : ∀ j : Fin 2, IsTestSupermartingale (M j) mixFiltration mixCoin := by
    intro j
    fin_cases j
    · refine ⟨supermartingale_mixTwoStep (by norm_num),
        fun n ↦ Eventually.of_forall fun b ↦ ?_, ?_⟩
      · cases n <;> cases b <;> norm_num [M, mixTwoStep]
      · rw [integral_mixCoin]; norm_num [M, mixTwoStep]
    · refine ⟨supermartingale_mixTwoStep (by norm_num),
        fun n ↦ Eventually.of_forall fun b ↦ ?_, ?_⟩
      · cases n <;> cases b <;> norm_num [M, mixTwoStep]
      · rw [integral_mixCoin]; norm_num [M, mixTwoStep]
  have hmix_tsm : IsTestSupermartingale (finsetMixtureProcess Finset.univ w M)
      mixFiltration mixCoin :=
    IsTestSupermartingale.finsetMixtureProcess (fun j _ ↦ hw_nn j) hw_sum (fun j _ ↦ hM j)
  have hmix_ep : IsEProcess (finsetMixtureProcess Finset.univ w M) mixFiltration mixCoin :=
    hmix_tsm.isEProcess
  have hnot_bad : ¬ IsEProcess (finsetMixtureProcess Finset.univ wBad C) mixFiltration mixCoin := by
    intro hbad
    have hle := hbad.integral_le_one 0
    rw [integral_mixCoin] at hle
    simp only [finsetMixtureProcess_apply, Fin.sum_univ_two, wBad, C, Pi.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    norm_num at hle
  have hD_meas : ∀ t : ℕ, 1 ≤ t → MeasurableSet[mixFiltration t] {b | D t b} := by
    intro t ht
    cases t with
    | zero => omega
    | succ _ => trivial
  have hstop : IsStoppingTime mixFiltration (firstDecisionTime D) :=
    isStoppingTime_firstDecisionTime hD_meas
  have htrue : firstDecisionTime D true = 1 := by
    apply le_antisymm
    · exact firstDecisionTime_le_iff.mpr ⟨1, le_rfl, le_rfl, rfl⟩
    · have hne : firstDecisionTime D true ≠ ⊤ :=
        firstDecisionTime_ne_top_iff.mpr ⟨1, le_rfl, rfl⟩
      lift firstDecisionTime D true to ℕ using hne with k hk
      have hk1 : 1 ≤ k := (decision_of_firstDecisionTime_eq hk.symm).1
      exact WithTop.coe_le_coe.mpr hk1
  have hfalse : firstDecisionTime D false = ⊤ :=
    firstDecisionTime_eq_top_iff.mpr fun _ _ h ↦ Bool.false_ne_true h
  have hctrl : HasAnytimeTypeIControl {mixCoin} (firstDecisionTime D) (2⁻¹ : ℝ) := by
    rintro P rfl
    have hset : {b : Bool | firstDecisionTime D b ≠ ⊤} = {true} := by
      ext b
      cases b <;> simp [htrue, hfalse]
    rw [hset]
    simp [mixCoin]
  refine ⟨inferInstance, mixCoin, mixFiltration, w, wBad, M, C, D, inferInstance,
    hw_nn, hw_sum, hM, by norm_num [M, mixTwoStep], hmix_tsm, hmix_ep, ?_,
    fun j ↦ by fin_cases j <;> norm_num [wBad], by simp [wBad, Fin.sum_univ_two]; norm_num,
    fun _ ↦ isEProcess_one mixFiltration mixCoin, hnot_bad, hD_meas, hstop, htrue, hfalse, hctrl⟩
  simp only [finsetMixtureProcess_apply, Fin.sum_univ_two, w, M, mixTwoStep,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end Witnesses

end ProbabilityTheory
