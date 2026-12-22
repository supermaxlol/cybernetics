/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Statistics/Sequential/EDetector.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import OpenWorldRecursiveViability.Upstream.ConfidenceSequence
import Mathlib.Probability.Process.HittingTime

import Mathlib.Probability.Distributions.Bernoulli
import OpenWorldRecursiveViability.Upstream.TauMarkovProperty
import OpenWorldRecursiveViability.Upstream.TauStoppedValue

/-!
# Conditional E-Processes, E-Detectors, and Average Run Length Control

This module develops discrete-time conditional e-processes, conditional confidence sequences,
e-detectors, and average run length (ARL) lower bounds on filtered measure and probability spaces,
following the e-detector framework of Shin, Ramdas, and Rinaldo:

- **Conditional e-processes and conditional confidence sequences**: `IsConditionalEProcess` and
  `IsConditionalConfidenceSequence`, their definitional and projection APIs, domination closure,
  reduction to `IsEProcess` under probability measures, stopped-set conditional Ville tail bounds,
  e-process inversion into conditional confidence sequences, conversion of conditional confidence
  sequences into conditional e-processes via `csEProcess`, and construction of conditional
  e-processes from restarted nonnegative supermartingales.
- **E-detectors and sums of conditional e-processes**: `IsEDetector` and the additive aggregation
  `sumEDetector E n ω = ∑ m ∈ Finset.range n, E m n ω`, together with the structural theorem
  `isEDetector_sumEDetector` showing that summing a sequence of `m`-conditional e-processes yields
  an e-detector on any measure space.
- **E-detector stopping times and ARL lower bounds**: `eDetectorStoppingTime M B`, its equivalence
  to `MeasureTheory.hittingAfter M (Set.Ici B) 0`, stopping-time measurability, and the universal
  ARL lower bound `ENNReal.ofReal B ≤ ∫⁻ ω, ENat.toENNReal (eDetectorStoppingTime M B ω) ∂P`
  (along with real-valued and stochastic-dominance corollaries).
- **Non-vacuity and sharpness witnesses**: an infinite-horizon Bernoulli witness on `ℕ → Bool`
  attaining exact finite ARL equality `2 = 1 / (1 / 2)` for a sum-of-conditional-e-processes
  e-detector, and a finite `Bool` sharpness witness showing that summing unconditional e-processes
  built from unconditional level-`(1 - 1 / 2)` confidence sequences need not form an e-detector and
  can achieve ARL `3 / 2 < 2`.

## Main declarations

- `ProbabilityTheory.IsConditionalEProcess`,
  `ProbabilityTheory.IsConditionalEProcess.isEProcess`,
  `ProbabilityTheory.IsConditionalEProcess.measure_inter_exists_ge_le`,
  `ProbabilityTheory.IsConditionalEProcess.measure_inter_exists_one_div_le`,
  `ProbabilityTheory.isConditionalEProcess_of_supermartingale`,
  `ProbabilityTheory.isConditionalEProcess_of_supermartingale_strict`.
- `ProbabilityTheory.IsConditionalConfidenceSequence`, `ProbabilityTheory.csEProcess`,
  `ProbabilityTheory.IsConditionalConfidenceSequence.isConditionalEProcess_csEProcess`,
  `ProbabilityTheory.isConditionalConfidenceSequence_eProcessConfidenceSeq`.
- `ProbabilityTheory.IsEDetector`, `ProbabilityTheory.sumEDetector`,
  `ProbabilityTheory.isEDetector_sumEDetector`,
  `ProbabilityTheory.isEDetector_sumEDetector_csEProcess`.
- `ProbabilityTheory.eDetectorStoppingTime`,
  `ProbabilityTheory.isStoppingTime_eDetectorStoppingTime`,
  `ProbabilityTheory.IsEDetector.ofReal_le_lintegral_eDetectorStoppingTime`,
  `ProbabilityTheory.IsEDetector.le_toReal_lintegral_eDetectorStoppingTime`,
  `ProbabilityTheory.IsEDetector.ofReal_le_lintegral_of_le`.
- `ProbabilityTheory.exists_nontrivial_eDetector_exact_arl`,
  `ProbabilityTheory.exists_nontrivial_sumEDetector_sharpness`.
-/


open Filter Function Set Topology MeasureTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Conditional e-processes and conditional confidence sequences -/

section ConditionalEProcess

variable {Ω Θ : Type*} {mΩ : MeasurableSpace Ω}

/-- An *`m`-conditional e-process* on `(Ω, ℱ, P)` is a strongly `ℱ`-adapted, coordinatewise
`P`-almost everywhere nonnegative process `E : ℕ → Ω → ℝ` such that for every `ℱ`-stopping time
`τ : Ω → WithTop ℕ` and every `ℱ m`-measurable event `A`,
`∫⁻ ω in A, ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator (stoppedValue E τ) ω) ∂P ≤ P A`. -/
def IsConditionalEProcess (E : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (m : ℕ) : Prop :=
  StronglyAdapted ℱ E ∧ (∀ n, 0 ≤ᵐ[P] E n) ∧
    ∀ (τ : Ω → WithTop ℕ), IsStoppingTime ℱ τ → ∀ A : Set Ω, MeasurableSet[ℱ m] A →
      ∫⁻ ω in A, ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator (stoppedValue E τ) ω) ∂P ≤ P A

/-- Definitional expansion of `IsConditionalEProcess`. -/
lemma isConditionalEProcess_def (E : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (m : ℕ) :
    IsConditionalEProcess E ℱ P m =
      (StronglyAdapted ℱ E ∧ (∀ n, 0 ≤ᵐ[P] E n) ∧
        ∀ (τ : Ω → WithTop ℕ), IsStoppingTime ℱ τ → ∀ A : Set Ω, MeasurableSet[ℱ m] A →
          ∫⁻ ω in A, ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator (stoppedValue E τ) ω) ∂P ≤ P A) :=
  rfl

/-- Characterization of `IsConditionalEProcess`. -/
lemma isConditionalEProcess_iff {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {m : ℕ} :
    IsConditionalEProcess E ℱ P m ↔
      StronglyAdapted ℱ E ∧ (∀ n, 0 ≤ᵐ[P] E n) ∧
        ∀ (τ : Ω → WithTop ℕ), IsStoppingTime ℱ τ → ∀ A : Set Ω, MeasurableSet[ℱ m] A →
          ∫⁻ ω in A, ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator (stoppedValue E τ) ω) ∂P ≤ P A :=
  Iff.rfl

section ConditionalEProcessAPI

variable {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {E : ℕ → Ω → ℝ} {m : ℕ}

/-- Every conditional e-process is strongly adapted to `ℱ`. -/
protected lemma IsConditionalEProcess.stronglyAdapted (h : IsConditionalEProcess E ℱ P m) :
    StronglyAdapted ℱ E :=
  h.1

/-- Every coordinate of a conditional e-process is `P`-almost everywhere nonnegative. -/
protected lemma IsConditionalEProcess.ae_nonneg (h : IsConditionalEProcess E ℱ P m) (n : ℕ) :
    0 ≤ᵐ[P] E n :=
  h.2.1 n

/-- For every `ℱ`-stopping time `τ` and every `ℱ m`-measurable event `A`, the restricted Lebesgue
integral of the stopped value of an `m`-conditional e-process on `A` is at most `P A`. -/
lemma IsConditionalEProcess.setLIntegral_stoppedValue_le (h : IsConditionalEProcess E ℱ P m)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {A : Set Ω} (hA : MeasurableSet[ℱ m] A) :
    ∫⁻ ω in A, ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator (stoppedValue E τ) ω) ∂P ≤ P A :=
  h.2.2 τ hτ A hA

/-- Domination closure for conditional e-processes: any strongly `ℱ`-adapted, coordinatewise
nonnegative process dominated `P`-a.e. by an `m`-conditional e-process is itself an
`m`-conditional e-process. -/
protected theorem IsConditionalEProcess.mono {E₁ E₂ : ℕ → Ω → ℝ}
    (hE₂ : IsConditionalEProcess E₂ ℱ P m) (hadp : StronglyAdapted ℱ E₁)
    (hnn : ∀ n, 0 ≤ᵐ[P] E₁ n) (hle : ∀ n, E₁ n ≤ᵐ[P] E₂ n) :
    IsConditionalEProcess E₁ ℱ P m := by
  refine ⟨hadp, hnn, fun τ hτ A hA ↦ ?_⟩
  refine (lintegral_mono_ae ?_).trans (hE₂.setLIntegral_stoppedValue_le hτ hA)
  filter_upwards [ae_restrict_of_ae (ae_all_iff.2 hle)] with ω hω
  by_cases htop : τ ω = ⊤
  · simp [htop]
  · have hmem : ω ∈ {x | τ x ≠ ⊤} := htop
    lift τ ω to ℕ using htop with k hk
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
      stoppedValue_of_eq hk.symm, stoppedValue_of_eq hk.symm]
    exact ENNReal.ofReal_le_ofReal (hω k)

/-- Every `m`-conditional e-process on a probability space is an unconditional e-process. -/
protected theorem IsConditionalEProcess.isEProcess [IsProbabilityMeasure P]
    (h : IsConditionalEProcess E ℱ P m) : IsEProcess E ℱ P := by
  refine ⟨h.stronglyAdapted, h.ae_nonneg, fun τ hτ ↦ ?_⟩
  let f : Ω → ℝ := {ω' | τ ω' ≠ ⊤}.indicator (stoppedValue E τ)
  have hf_meas : Measurable f :=
    (measurable_stoppedValue_of_countable
      (fun n ↦ (h.stronglyAdapted n).measurable.mono (ℱ.le n) le_rfl) hτ.measurable').indicator
      hτ.measurableSet_eq_top.compl
  have hf_nn : 0 ≤ᵐ[P] f := by
    filter_upwards [ae_all_iff.2 h.ae_nonneg] with ω hω
    exact Set.indicator_nonneg (fun _ _ ↦ hω _) ω
  have hlint : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ 1 := by
    simpa only [Measure.restrict_univ, measure_univ] using
      h.setLIntegral_stoppedValue_le hτ MeasurableSet.univ
  have hf_int : Integrable f P :=
    ⟨hf_meas.stronglyMeasurable.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hf_nn).mpr (hlint.trans_lt ENNReal.one_lt_top)⟩
  refine ⟨hf_int, hf_nn, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_one,
    ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
  exact hlint

/-- **Conditional Ville bound (`ℝ≥0∞`, general threshold `0 < c`)**: for an `m`-conditional
e-process `E` and any `ℱ m`-measurable event `A`,
`P (A ∩ {ω | ∃ n, m < n ∧ c ≤ E n ω}) ≤ ENNReal.ofReal (1 / c) * P A`. -/
theorem IsConditionalEProcess.measure_inter_exists_ge_le (h : IsConditionalEProcess E ℱ P m)
    {c : ℝ} (hc : 0 < c) {A : Set Ω} (hA : MeasurableSet[ℱ m] A) :
    P (A ∩ {ω | ∃ n : ℕ, m < n ∧ c ≤ E n ω}) ≤ ENNReal.ofReal (1 / c) * P A := by
  let τ : Ω → WithTop ℕ := hittingAfter E (Set.Ici c) (m + 1)
  have hτ : IsStoppingTime ℱ τ :=
    h.stronglyAdapted.adapted.isStoppingTime_hittingAfter measurableSet_Ici
  have hset : {ω | ∃ n : ℕ, m < n ∧ c ≤ E n ω} = {ω | τ ω ≠ ⊤} := by
    ext ω
    simp only [τ, mem_ofPred_eq, ne_eq, hittingAfter_eq_top_iff, not_forall, mem_Ici,
      Nat.succ_le_iff, not_not, exists_prop]
  have hmeas_ne : MeasurableSet {ω | τ ω ≠ ⊤} := hτ.measurableSet_eq_top.compl
  have hmul_le : ENNReal.ofReal c * P (A ∩ {ω | τ ω ≠ ⊤}) ≤ P A := by
    calc ENNReal.ofReal c * P (A ∩ {ω | τ ω ≠ ⊤})
        = ∫⁻ ω in A, {ω' | τ ω' ≠ ⊤}.indicator (fun _ ↦ ENNReal.ofReal c) ω ∂P := by
          rw [lintegral_indicator hmeas_ne, Measure.restrict_restrict hmeas_ne, setLIntegral_const,
            inter_comm]
      _ ≤ ∫⁻ ω in A, ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator (stoppedValue E τ) ω) ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          by_cases htop : τ ω = ⊤
          · simp [htop]
          · have hmem : ω ∈ {x | τ x ≠ ⊤} := htop
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
            exact ENNReal.ofReal_le_ofReal (hittingAfter_mem_set_of_ne_top htop)
      _ ≤ P A := h.setLIntegral_stoppedValue_le hτ hA
  rw [hset]
  calc P (A ∩ {ω | τ ω ≠ ⊤})
      = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * P (A ∩ {ω | τ ω ≠ ⊤})) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne'
          ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal c)⁻¹ * P A := by gcongr
    _ = ENNReal.ofReal (1 / c) * P A := by rw [one_div, ENNReal.ofReal_inv_of_pos hc]

/-- **Conditional Ville bound (`ℝ≥0∞`, reciprocal threshold `1 / α`)**: for an `m`-conditional
e-process `E`, `0 < α`, and any `ℱ m`-measurable event `A`,
`P (A ∩ {ω | ∃ n, m < n ∧ 1 / α ≤ E n ω}) ≤ ENNReal.ofReal α * P A`. -/
theorem IsConditionalEProcess.measure_inter_exists_one_div_le (h : IsConditionalEProcess E ℱ P m)
    {α : ℝ} (hα : 0 < α) {A : Set Ω} (hA : MeasurableSet[ℱ m] A) :
    P (A ∩ {ω | ∃ n : ℕ, m < n ∧ 1 / α ≤ E n ω}) ≤ ENNReal.ofReal α * P A := by
  simpa only [one_div_one_div] using h.measure_inter_exists_ge_le (one_div_pos.mpr hα) hA

end ConditionalEProcessAPI

/-- The identically zero process is an `m`-conditional e-process on any filtered measure space. -/
@[simp]
lemma isConditionalEProcess_zero (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (m : ℕ) :
    IsConditionalEProcess 0 ℱ P m := by
  refine ⟨fun _ ↦ stronglyMeasurable_zero, fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl,
    fun τ _ A _ ↦ ?_⟩
  have h0 : ∀ ω, ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator (stoppedValue (0 : ℕ → Ω → ℝ) τ) ω) =
      0 := fun ω ↦ by
    have hsv : stoppedValue (0 : ℕ → Ω → ℝ) τ = 0 := by ext x; simp [stoppedValue]
    simp [hsv]
  simp [h0]

/-- **Supermartingale-to-conditional-e-process**: if `M` is a coordinatewise nonnegative
`ℱ`-supermartingale on a σ-finite filtration satisfying `M m ≤ᵐ[P] 1`, then restarting `M` from
time `m` as `fun n ω ↦ if m ≤ n then M n ω else 0` yields an `m`-conditional e-process. -/
theorem isConditionalEProcess_of_supermartingale {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [SigmaFiniteFiltration P ℱ] {M : ℕ → Ω → ℝ} {m : ℕ} (hM : Supermartingale M ℱ P)
    (hnn : ∀ n, 0 ≤ᵐ[P] M n) (hm_le : M m ≤ᵐ[P] 1) :
    IsConditionalEProcess (fun n ω ↦ if m ≤ n then M n ω else 0) ℱ P m := by
  let E : ℕ → Ω → ℝ := fun n ω ↦ if m ≤ n then M n ω else 0
  have hadp : StronglyAdapted ℱ E := fun n ↦ by
    by_cases hmn : m ≤ n
    · simpa only [E, hmn, ↓reduceIte] using hM.stronglyAdapted n
    · simpa only [E, hmn, ↓reduceIte] using
        (@stronglyMeasurable_const _ _ (ℱ n) _ (0 : ℝ))
  have hE_nn : ∀ n, 0 ≤ᵐ[P] E n := fun n ↦ by
    by_cases hmn : m ≤ n
    · simpa only [E, hmn, ↓reduceIte] using hnn n
    · exact Eventually.of_forall fun _ ↦ by simp [E, hmn]
  refine ⟨hadp, hE_nn, fun τ hτ A hA ↦ ?_⟩
  classical
  let τ' : Ω → WithTop ℕ := fun ω ↦ max (τ ω) (m : WithTop ℕ)
  have hτ' : IsStoppingTime ℱ τ' := hτ.max (isStoppingTime_const ℱ m)
  let τ'N : ℕ → Ω → WithTop ℕ := fun N ω ↦ min (τ' ω) ((m + N : ℕ) : WithTop ℕ)
  have hτ'N (N : ℕ) : IsStoppingTime ℱ (τ'N N) := hτ'.min_const (m + N)
  have hm_le_τ'N (N : ℕ) (ω : Ω) : (m : WithTop ℕ) ≤ τ'N N ω :=
    le_min (le_max_right _ _) (WithTop.coe_le_coe.mpr (Nat.le_add_right m N))
  have hτ'N_le (N : ℕ) (ω : Ω) : τ'N N ω ≤ ((m + N : ℕ) : WithTop ℕ) := min_le_right _ _
  have hstep (N : ℕ) : ∫⁻ ω in A, ENNReal.ofReal (stoppedValue M (τ'N N) ω) ∂P ≤ P A := by
    let π : Ω → WithTop ℕ := A.piecewise (τ'N N) (fun _ ↦ (m : WithTop ℕ))
    have hπ : IsStoppingTime ℱ π := fun k ↦ by
      change MeasurableSet[ℱ k] {ω | π ω ≤ (k : WithTop ℕ)}
      by_cases hmk : m ≤ k
      · have hAk : MeasurableSet[ℱ k] A := ℱ.mono hmk A hA
        have heq : {ω | π ω ≤ (k : WithTop ℕ)} = (A ∩ {ω | τ'N N ω ≤ (k : WithTop ℕ)}) ∪ Aᶜ := by
          ext ω; by_cases hω : ω ∈ A
          · simp [π, hω]
          · simp [π, hω, hmk]
        exact heq ▸ (hAk.inter (hτ'N N k)).union hAk.compl
      · have hemp : {ω | π ω ≤ (k : WithTop ℕ)} = ∅ := by
          ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro hle
          have hm_le_π : (m : WithTop ℕ) ≤ π ω := by
            by_cases hω : ω ∈ A
            · simpa only [π, Set.piecewise_eq_of_mem _ _ _ hω] using hm_le_τ'N N ω
            · simp [π, hω]
          exact hmk (WithTop.coe_le_coe.mp (hm_le_π.trans hle))
        exact hemp ▸ @MeasurableSet.empty _ (ℱ k)
    have hm_le_π : (fun _ : Ω ↦ (m : WithTop ℕ)) ≤ π := fun ω ↦ by
      by_cases hω : ω ∈ A
      · simpa only [π, Set.piecewise_eq_of_mem _ _ _ hω] using hm_le_τ'N N ω
      · simp [π, hω]
    have hπ_le : ∀ ω, π ω ≤ ((m + N : ℕ) : WithTop ℕ) := fun ω ↦ by
      by_cases hω : ω ∈ A
      · simpa only [π, Set.piecewise_eq_of_mem _ _ _ hω] using hτ'N_le N ω
      · simp only [π, Set.piecewise_eq_of_notMem _ _ _ hω]
        exact WithTop.coe_le_coe.mpr (Nat.le_add_right m N)
    have hopt := hM.expected_stoppedValue_antitone (isStoppingTime_const ℱ m) hπ hm_le_π hπ_le
    have hπ_val : stoppedValue M π = A.piecewise (stoppedValue M (τ'N N)) (M m) := by
      ext ω; by_cases hω : ω ∈ A
      · simp [π, stoppedValue, hω]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hω]
        exact stoppedValue_of_eq (Set.piecewise_eq_of_notMem _ _ _ hω)
    have hτ'N_int : Integrable (stoppedValue M (τ'N N)) P :=
      hM.integrable_stoppedValue (hτ'N N) (hτ'N_le N)
    have hMm_int : Integrable (M m) P := hM.integrable m
    rw [hπ_val, stoppedValue_const,
      integral_piecewise (ℱ.le m A hA) hτ'N_int.integrableOn hMm_int.integrableOn,
      ← integral_add_compl (ℱ.le m A hA) hMm_int] at hopt
    have hset_le : ∫ ω in A, stoppedValue M (τ'N N) ω ∂P ≤ ∫ ω in A, M m ω ∂P := by linarith
    have hτ'N_nn : 0 ≤ᵐ[P.restrict A] stoppedValue M (τ'N N) := by
      filter_upwards [ae_restrict_of_ae (ae_all_iff.2 hnn)] with ω hω using hω _
    rw [← ofReal_integral_eq_lintegral_ofReal hτ'N_int.integrableOn hτ'N_nn]
    calc ENNReal.ofReal (∫ ω in A, stoppedValue M (τ'N N) ω ∂P)
        ≤ ENNReal.ofReal (∫ ω in A, M m ω ∂P) := ENNReal.ofReal_le_ofReal hset_le
      _ = ∫⁻ ω in A, ENNReal.ofReal (M m ω) ∂P :=
          ofReal_integral_eq_lintegral_ofReal hMm_int.integrableOn (ae_restrict_of_ae (hnn m))
      _ ≤ ∫⁻ _ in A, (1 : ℝ≥0∞) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae hm_le] with ω hω
          exact (ENNReal.ofReal_le_ofReal hω).trans_eq ENNReal.ofReal_one
      _ = P A := by simp
  have hlim : ∀ ω, ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator (stoppedValue E τ) ω) ≤
      Filter.liminf (fun N : ℕ ↦ ENNReal.ofReal (stoppedValue M (τ'N N) ω)) atTop := fun ω ↦ by
    by_cases htop : τ ω = ⊤
    · simp [htop]
    · have hmem : ω ∈ {x | τ x ≠ ⊤} := htop
      lift τ ω to ℕ using htop with k hk
      rw [Set.indicator_of_mem hmem, stoppedValue_of_eq hk.symm]
      by_cases hmk : m ≤ k
      · simp only [E, hmk, ↓reduceIte]
        have hev : ∀ᶠ N : ℕ in atTop,
            ENNReal.ofReal (stoppedValue M (τ'N N) ω) = ENNReal.ofReal (M k ω) := by
          filter_upwards [eventually_ge_atTop (k - m)] with N hN
          have hτ'N_eq : τ'N N ω = WithTop.some k := by
            have hτ'_eq : τ' ω = WithTop.some k := by
              change max (τ ω) (WithTop.some m) = WithTop.some k
              rw [← hk]
              exact max_eq_left (WithTop.coe_le_coe.mpr hmk)
            have hk_le : WithTop.some k ≤ WithTop.some (m + N) :=
              WithTop.coe_le_coe.mpr (by omega)
            change min (τ' ω) (WithTop.some (m + N)) = WithTop.some k
            rw [hτ'_eq]
            exact min_eq_left hk_le
          rw [stoppedValue_of_eq hτ'N_eq]
        rw [Filter.liminf_congr hev, Filter.liminf_const]
      · simp [E, hmk]
  calc ∫⁻ ω in A, ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator (stoppedValue E τ) ω) ∂P
      ≤ ∫⁻ ω in A, Filter.liminf (fun N : ℕ ↦ ENNReal.ofReal (stoppedValue M (τ'N N) ω))
          atTop ∂P := lintegral_mono hlim
    _ ≤ Filter.liminf (fun N : ℕ ↦ ∫⁻ ω in A, ENNReal.ofReal (stoppedValue M (τ'N N) ω) ∂P)
          atTop :=
        lintegral_liminf_le' fun N ↦
          (hM.integrable_stoppedValue (hτ'N N)
            (hτ'N_le N)).integrableOn.aemeasurable.ennreal_ofReal
    _ ≤ Filter.liminf (fun _ : ℕ ↦ P A) atTop :=
        Filter.liminf_le_liminf (Eventually.of_forall hstep)
    _ = P A := Filter.liminf_const _

/-- Strict-start variant of `isConditionalEProcess_of_supermartingale`: restarting a coordinatewise
nonnegative `ℱ`-supermartingale `M` with `M m ≤ᵐ[P] 1` via `fun n ω ↦ if m < n then M n ω else 0`
yields an `m`-conditional e-process. -/
theorem isConditionalEProcess_of_supermartingale_strict {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [SigmaFiniteFiltration P ℱ] {M : ℕ → Ω → ℝ} {m : ℕ} (hM : Supermartingale M ℱ P)
    (hnn : ∀ n, 0 ≤ᵐ[P] M n) (hm_le : M m ≤ᵐ[P] 1) :
    IsConditionalEProcess (fun n ω ↦ if m < n then M n ω else 0) ℱ P m := by
  refine (isConditionalEProcess_of_supermartingale hM hnn hm_le).mono (fun n ↦ ?_) (fun n ↦ ?_)
    (fun n ↦ ?_)
  · by_cases hmn : m < n
    · simpa only [hmn, ↓reduceIte] using hM.stronglyAdapted n
    · simpa only [hmn, ↓reduceIte] using (@stronglyMeasurable_const _ _ (ℱ n) _ (0 : ℝ))
  · by_cases hmn : m < n
    · simpa only [hmn, ↓reduceIte] using hnn n
    · exact Eventually.of_forall fun _ ↦ by simp [hmn]
  · filter_upwards [hnn n] with ω hω
    by_cases hlt : m < n
    · simp [hlt, hlt.le]
    · by_cases hle : m ≤ n
      · simp only [hlt, hle, ↓reduceIte]; exact hω
      · simp [hlt, hle]

/-- A sequence of random parameter sets `C : ℕ → Ω → Set Θ` is an *`m`-conditional
`(1 - α)`-confidence sequence* for `θ₀ : Θ` on `(Ω, ℱ, P)` if each coverage event
`{ω | θ₀ ∈ C n ω}` is `ℱ n`-measurable and for every `ℱ m`-measurable event `A`,
`P (A ∩ {ω | ∃ n, m < n ∧ θ₀ ∉ C n ω}) ≤ ENNReal.ofReal α * P A`. -/
def IsConditionalConfidenceSequence (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (C : ℕ → Ω → Set Θ) (θ₀ : Θ) (m : ℕ) (α : ℝ) : Prop :=
  (∀ n, MeasurableSet[ℱ n] {ω | θ₀ ∈ C n ω}) ∧
    ∀ A : Set Ω, MeasurableSet[ℱ m] A →
      P (A ∩ {ω | ∃ n : ℕ, m < n ∧ θ₀ ∉ C n ω}) ≤ ENNReal.ofReal α * P A

/-- Definitional expansion of `IsConditionalConfidenceSequence`. -/
lemma isConditionalConfidenceSequence_def (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (C : ℕ → Ω → Set Θ) (θ₀ : Θ) (m : ℕ) (α : ℝ) :
    IsConditionalConfidenceSequence ℱ P C θ₀ m α =
      ((∀ n, MeasurableSet[ℱ n] {ω | θ₀ ∈ C n ω}) ∧
        ∀ A : Set Ω, MeasurableSet[ℱ m] A →
          P (A ∩ {ω | ∃ n : ℕ, m < n ∧ θ₀ ∉ C n ω}) ≤ ENNReal.ofReal α * P A) :=
  rfl

/-- Characterization of `IsConditionalConfidenceSequence`. -/
lemma isConditionalConfidenceSequence_iff {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {C : ℕ → Ω → Set Θ} {θ₀ : Θ} {m : ℕ} {α : ℝ} :
    IsConditionalConfidenceSequence ℱ P C θ₀ m α ↔
      (∀ n, MeasurableSet[ℱ n] {ω | θ₀ ∈ C n ω}) ∧
        ∀ A : Set Ω, MeasurableSet[ℱ m] A →
          P (A ∩ {ω | ∃ n : ℕ, m < n ∧ θ₀ ∉ C n ω}) ≤ ENNReal.ofReal α * P A :=
  Iff.rfl

section ConditionalCSAPI

variable {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {C : ℕ → Ω → Set Θ} {θ₀ : Θ} {m : ℕ} {α : ℝ}

/-- For a conditional confidence sequence `C`, `{ω | θ₀ ∈ C n ω}` is `ℱ n`-measurable. -/
lemma IsConditionalConfidenceSequence.measurableSet_mem
    (h : IsConditionalConfidenceSequence ℱ P C θ₀ m α) (n : ℕ) :
    MeasurableSet[ℱ n] {ω | θ₀ ∈ C n ω} :=
  h.1 n

/-- For a conditional confidence sequence `C`, `{ω | θ₀ ∉ C n ω}` is `ℱ n`-measurable. -/
lemma IsConditionalConfidenceSequence.measurableSet_notMem
    (h : IsConditionalConfidenceSequence ℱ P C θ₀ m α) (n : ℕ) :
    MeasurableSet[ℱ n] {ω | θ₀ ∉ C n ω} :=
  (h.measurableSet_mem n).compl

/-- Conditional miscoverage bound on any `ℱ m`-measurable event `A`. -/
lemma IsConditionalConfidenceSequence.measure_inter_exists_notMem_le
    (h : IsConditionalConfidenceSequence ℱ P C θ₀ m α) {A : Set Ω} (hA : MeasurableSet[ℱ m] A) :
    P (A ∩ {ω | ∃ n : ℕ, m < n ∧ θ₀ ∉ C n ω}) ≤ ENNReal.ofReal α * P A :=
  h.2 A hA

end ConditionalCSAPI

/-- **Conditional confidence sequence by conditional e-process inversion**: if `E θ₀` is an
`m`-conditional e-process under `P` and `0 < α`, then `eProcessConfidenceSeq E α` is an
`m`-conditional `(1 - α)`-confidence sequence for `θ₀`. -/
theorem isConditionalConfidenceSequence_eProcessConfidenceSeq {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} {E : Θ → ℕ → Ω → ℝ} {θ₀ : Θ} {m : ℕ} {α : ℝ} (hα : 0 < α)
    (hE : IsConditionalEProcess (E θ₀) ℱ P m) :
    IsConditionalConfidenceSequence ℱ P (eProcessConfidenceSeq E α) θ₀ m α := by
  refine ⟨fun n ↦ measurableSet_lt (hE.stronglyAdapted n).measurable measurable_const,
    fun A hA ↦ ?_⟩
  have hset : {ω | ∃ n : ℕ, m < n ∧ θ₀ ∉ eProcessConfidenceSeq E α n ω} =
      {ω | ∃ n : ℕ, m < n ∧ 1 / α ≤ E θ₀ n ω} := by
    ext ω; simp [not_lt]
  exact hset ▸ hE.measure_inter_exists_one_div_le hα hA

/-- The all-or-nothing e-process constructed from a confidence sequence `C` started after time `m`
at significance level `α`: it equals `1 / α` when `m < n` and `θ₀ ∉ C n ω`, and `0` otherwise. -/
noncomputable def csEProcess (C : ℕ → Ω → Set Θ) (θ₀ : Θ) (m : ℕ) (α : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  by classical exact if m < n ∧ θ₀ ∉ C n ω then 1 / α else 0

/-- Definitional formula for `csEProcess`. -/
lemma csEProcess_def (C : ℕ → Ω → Set Θ) (θ₀ : Θ) (m : ℕ) (α : ℝ) (n : ℕ) (ω : Ω) :
    csEProcess C θ₀ m α n ω =
      (by classical exact if m < n ∧ θ₀ ∉ C n ω then 1 / α else 0) :=
  rfl

/-- `csEProcess` vanishes at all times `n ≤ m`. -/
@[simp]
lemma csEProcess_of_le {C : ℕ → Ω → Set Θ} {θ₀ : Θ} {m : ℕ} {α : ℝ} {n : ℕ} {ω : Ω}
    (h : n ≤ m) : csEProcess C θ₀ m α n ω = 0 := by
  classical simp [csEProcess, not_lt.mpr h]

/-- `csEProcess` vanishes whenever `θ₀ ∈ C n ω`. -/
@[simp]
lemma csEProcess_of_mem {C : ℕ → Ω → Set Θ} {θ₀ : Θ} {m : ℕ} {α : ℝ} {n : ℕ} {ω : Ω}
    (h : θ₀ ∈ C n ω) : csEProcess C θ₀ m α n ω = 0 := by
  classical simp [csEProcess, h]

/-- `csEProcess` equals `1 / α` whenever `m < n` and `θ₀ ∉ C n ω`. -/
@[simp]
lemma csEProcess_of_lt_notMem {C : ℕ → Ω → Set Θ} {θ₀ : Θ} {m : ℕ} {α : ℝ} {n : ℕ} {ω : Ω}
    (hlt : m < n) (hnot : θ₀ ∉ C n ω) : csEProcess C θ₀ m α n ω = 1 / α := by
  classical simp [csEProcess, hlt, hnot]

/-- `csEProcess` is everywhere nonnegative whenever `0 ≤ α`. -/
lemma csEProcess_nonneg {C : ℕ → Ω → Set Θ} {θ₀ : Θ} {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (n : ℕ) (ω : Ω) : 0 ≤ csEProcess C θ₀ m α n ω := by
  classical
  simp only [csEProcess]
  split_ifs
  · exact one_div_nonneg.mpr hα
  · exact le_rfl

/-- `csEProcess` is strongly adapted to `ℱ` whenever `{ω | θ₀ ∈ C n ω}` is `ℱ n`-measurable for
each `n`. -/
theorem stronglyAdapted_csEProcess {ℱ : Filtration ℕ mΩ} {C : ℕ → Ω → Set Θ} {θ₀ : Θ}
    {m : ℕ} {α : ℝ} (hC : ∀ n, MeasurableSet[ℱ n] {ω | θ₀ ∈ C n ω}) :
    StronglyAdapted ℱ (csEProcess C θ₀ m α) := fun n ↦ by
  classical
  by_cases hmn : m < n
  · have heq : csEProcess C θ₀ m α n = {ω | θ₀ ∉ C n ω}.indicator (fun _ ↦ 1 / α) := by
      ext ω; by_cases hmem : θ₀ ∈ C n ω <;> simp [csEProcess, hmn, hmem]
    rw [heq]
    exact (@stronglyMeasurable_const _ _ (ℱ n) _ (1 / α)).indicator (hC n).compl
  · have heq : csEProcess C θ₀ m α n = fun _ ↦ 0 := by
      ext ω; simp [csEProcess, hmn]
    rw [heq]
    exact @stronglyMeasurable_const _ _ (ℱ n) _ (0 : ℝ)

/-- **Conditional confidence sequence to conditional e-process**: for `0 < α`, the all-or-nothing
process `csEProcess C θ₀ m α` built from an `m`-conditional `(1 - α)`-confidence sequence `C` is an
`m`-conditional e-process. -/
theorem IsConditionalConfidenceSequence.isConditionalEProcess_csEProcess {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} {C : ℕ → Ω → Set Θ} {θ₀ : Θ} {m : ℕ} {α : ℝ}
    (h : IsConditionalConfidenceSequence ℱ P C θ₀ m α) (hα : 0 < α) :
    IsConditionalEProcess (csEProcess C θ₀ m α) ℱ P m := by
  refine ⟨stronglyAdapted_csEProcess h.measurableSet_mem,
    fun n ↦ Eventually.of_forall fun ω ↦ csEProcess_nonneg hα.le n ω, fun τ _ A hA ↦ ?_⟩
  let B : Set Ω := {ω | ∃ n : ℕ, m < n ∧ θ₀ ∉ C n ω}
  have hB_meas : MeasurableSet B := by
    have heq : B = ⋃ n ∈ Set.Ioi m, {ω | θ₀ ∉ C n ω} := by
      ext ω; simp [B]
    exact heq ▸ MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦
      ℱ.le n _ (h.measurableSet_notMem n)
  have hdom : ∀ ω, ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator
      (stoppedValue (csEProcess C θ₀ m α) τ) ω) ≤
      B.indicator (fun _ ↦ ENNReal.ofReal (1 / α)) ω := fun ω ↦ by
    by_cases htop : τ ω = ⊤
    · simp [htop]
    · have hmem_ne : ω ∈ {x | τ x ≠ ⊤} := htop
      lift τ ω to ℕ using htop with k hk
      rw [Set.indicator_of_mem hmem_ne, stoppedValue_of_eq hk.symm]
      by_cases hcond : m < k ∧ θ₀ ∉ C k ω
      · have hωB : ω ∈ B := ⟨k, hcond⟩
        rw [csEProcess_of_lt_notMem hcond.1 hcond.2, Set.indicator_of_mem hωB]
      · have hval : csEProcess C θ₀ m α k ω = 0 := by
          classical simp [csEProcess, hcond]
        rw [hval, ENNReal.ofReal_zero]; exact bot_le
  calc ∫⁻ ω in A, ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator
          (stoppedValue (csEProcess C θ₀ m α) τ) ω) ∂P
      ≤ ∫⁻ ω in A, B.indicator (fun _ ↦ ENNReal.ofReal (1 / α)) ω ∂P := lintegral_mono hdom
    _ = ENNReal.ofReal (1 / α) * P (A ∩ B) := by
        rw [lintegral_indicator hB_meas, Measure.restrict_restrict hB_meas, setLIntegral_const,
          inter_comm]
    _ ≤ ENNReal.ofReal (1 / α) * (ENNReal.ofReal α * P A) :=
        mul_le_mul_right (h.measure_inter_exists_notMem_le hA) _
    _ = (ENNReal.ofReal (1 / α) * ENNReal.ofReal α) * P A := (mul_assoc _ _ _).symm
    _ = P A := by
        rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr hα.le), one_div_mul_cancel hα.ne',
          ENNReal.ofReal_one, one_mul]

end ConditionalEProcess

/-! ### E-detectors and sums of conditional e-processes -/

section EDetector

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- An *e-detector* on `(Ω, ℱ, P)` is a strongly `ℱ`-adapted, coordinatewise `P`-almost everywhere
nonnegative process `M : ℕ → Ω → ℝ` such that for every `ℱ`-stopping time `τ : Ω → WithTop ℕ`,
`∫⁻ ω, ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator (stoppedValue M τ) ω) ∂P` is at most
`∫⁻ ω, ENat.toENNReal (τ ω) ∂P`. -/
def IsEDetector (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) : Prop :=
  StronglyAdapted ℱ M ∧ (∀ n, 0 ≤ᵐ[P] M n) ∧
    ∀ τ : Ω → WithTop ℕ, IsStoppingTime ℱ τ →
      ∫⁻ ω, ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator (stoppedValue M τ) ω) ∂P ≤
        ∫⁻ ω, ENat.toENNReal (τ ω) ∂P

/-- Definitional expansion of `IsEDetector`. -/
lemma isEDetector_def (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) :
    IsEDetector M ℱ P =
      (StronglyAdapted ℱ M ∧ (∀ n, 0 ≤ᵐ[P] M n) ∧
        ∀ τ : Ω → WithTop ℕ, IsStoppingTime ℱ τ →
          ∫⁻ ω, ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator (stoppedValue M τ) ω) ∂P ≤
            ∫⁻ ω, ENat.toENNReal (τ ω) ∂P) :=
  rfl

/-- Characterization of `IsEDetector`. -/
lemma isEDetector_iff {M : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} :
    IsEDetector M ℱ P ↔
      StronglyAdapted ℱ M ∧ (∀ n, 0 ≤ᵐ[P] M n) ∧
        ∀ τ : Ω → WithTop ℕ, IsStoppingTime ℱ τ →
          ∫⁻ ω, ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator (stoppedValue M τ) ω) ∂P ≤
            ∫⁻ ω, ENat.toENNReal (τ ω) ∂P :=
  Iff.rfl

section EDetectorAPI

variable {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {M : ℕ → Ω → ℝ}

/-- Every e-detector is strongly adapted to `ℱ`. -/
protected lemma IsEDetector.stronglyAdapted (h : IsEDetector M ℱ P) : StronglyAdapted ℱ M := h.1

/-- Every coordinate of an e-detector is `P`-almost everywhere nonnegative. -/
protected lemma IsEDetector.ae_nonneg (h : IsEDetector M ℱ P) (n : ℕ) : 0 ≤ᵐ[P] M n := h.2.1 n

/-- For every `ℱ`-stopping time `τ`, the Lebesgue integral of the stopped value of an e-detector is
bounded by the expected stopping time `∫⁻ ω, ENat.toENNReal (τ ω) ∂P`. -/
lemma IsEDetector.lintegral_stoppedValue_le (h : IsEDetector M ℱ P) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) :
    ∫⁻ ω, ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator (stoppedValue M τ) ω) ∂P ≤
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂P :=
  h.2.2 τ hτ

/-- Domination closure for e-detectors: any strongly `ℱ`-adapted, coordinatewise nonnegative process
dominated `P`-a.e. by an e-detector is an e-detector. -/
protected theorem IsEDetector.mono {M₁ M₂ : ℕ → Ω → ℝ} (hM₂ : IsEDetector M₂ ℱ P)
    (hadp : StronglyAdapted ℱ M₁) (hnn : ∀ n, 0 ≤ᵐ[P] M₁ n) (hle : ∀ n, M₁ n ≤ᵐ[P] M₂ n) :
    IsEDetector M₁ ℱ P := by
  refine ⟨hadp, hnn, fun τ hτ ↦ ?_⟩
  refine (lintegral_mono_ae ?_).trans (hM₂.lintegral_stoppedValue_le hτ)
  filter_upwards [ae_all_iff.2 hle] with ω hω
  by_cases htop : τ ω = ⊤
  · simp [htop]
  · have hmem : ω ∈ {x | τ x ≠ ⊤} := htop
    lift τ ω to ℕ using htop with k hk
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
      stoppedValue_of_eq hk.symm, stoppedValue_of_eq hk.symm]
    exact ENNReal.ofReal_le_ofReal (hω k)

end EDetectorAPI

/-- The identically zero process is an e-detector on any filtered measure space. -/
@[simp]
lemma isEDetector_zero (ℱ : Filtration ℕ mΩ) (P : Measure Ω) : IsEDetector 0 ℱ P := by
  refine ⟨fun _ ↦ stronglyMeasurable_zero, fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl,
    fun τ _ ↦ ?_⟩
  have h0 : ∀ ω, ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator (stoppedValue (0 : ℕ → Ω → ℝ) τ) ω) =
      0 := fun ω ↦ by
    have hsv : stoppedValue (0 : ℕ → Ω → ℝ) τ = 0 := by ext x; simp [stoppedValue]
    simp [hsv]
  simp [h0]

/-- Additive aggregation of a family `E : ℕ → ℕ → Ω → ℝ` of sequential processes into a candidate
e-detector: `sumEDetector E n ω = ∑ m ∈ Finset.range n, E m n ω`. -/
def sumEDetector (E : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ m ∈ Finset.range n, E m n ω

/-- Definitional formula for `sumEDetector`. -/
lemma sumEDetector_def (E : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sumEDetector E n ω = ∑ m ∈ Finset.range n, E m n ω :=
  rfl

/-- At time `0`, `sumEDetector E 0 ω` equals `0`. -/
@[simp, grind =]
lemma sumEDetector_zero (E : ℕ → ℕ → Ω → ℝ) (ω : Ω) : sumEDetector E 0 ω = 0 := by
  simp [sumEDetector]

/-- `sumEDetector` is strongly adapted to `ℱ` when every component process `E m` is strongly
adapted to `ℱ`. -/
theorem stronglyAdapted_sumEDetector {ℱ : Filtration ℕ mΩ} {E : ℕ → ℕ → Ω → ℝ}
    (hE : ∀ m, StronglyAdapted ℱ (E m)) : StronglyAdapted ℱ (sumEDetector E) := fun n ↦ by
  have heq : sumEDetector E n = ∑ m ∈ Finset.range n, E m n := by
    ext ω; simp [sumEDetector]
  rw [heq]
  let _ : MeasurableSpace Ω := ℱ n
  exact Finset.stronglyMeasurable_sum (Finset.range n) fun m _ ↦ hE m n

/-- `sumEDetector` is pointwise nonnegative when every `E m n ω` is nonnegative. -/
lemma sumEDetector_nonneg {E : ℕ → ℕ → Ω → ℝ} {ω : Ω} (hE : ∀ m n, 0 ≤ E m n ω) (n : ℕ) :
    0 ≤ sumEDetector E n ω :=
  Finset.sum_nonneg fun m _ ↦ hE m n

/-- `sumEDetector` is coordinatewise `P`-almost everywhere nonnegative when every `E m n` is
`P`-almost everywhere nonnegative. -/
theorem ae_nonneg_sumEDetector {P : Measure Ω} {E : ℕ → ℕ → Ω → ℝ}
    (hE : ∀ m n, 0 ≤ᵐ[P] E m n) (n : ℕ) : 0 ≤ᵐ[P] sumEDetector E n := by
  filter_upwards [ae_all_iff.2 fun m ↦ hE m n] with ω hω
  exact Finset.sum_nonneg fun m _ ↦ hω m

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
        Finset.sum_congr rfl fun m hm ↦ by
          simp [Finset.mem_range.mp hm]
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
  congr 1 with m
  rw [lintegral_indicator (hmeas m), setLIntegral_const, one_mul]

/-- **Sum of conditional e-processes forms an e-detector**: if `E m` is an `m`-conditional
e-process on `(Ω, ℱ, P)` for every `m : ℕ`, then `sumEDetector E` is an e-detector on `(Ω, ℱ, P)`.
-/
theorem isEDetector_sumEDetector {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {E : ℕ → ℕ → Ω → ℝ}
    (hE : ∀ m, IsConditionalEProcess (E m) ℱ P m) : IsEDetector (sumEDetector E) ℱ P := by
  refine ⟨stronglyAdapted_sumEDetector fun m ↦ (hE m).stronglyAdapted,
    ae_nonneg_sumEDetector fun m n ↦ (hE m).ae_nonneg n, fun τ hτ ↦ ?_⟩
  let A : ℕ → Set Ω := fun m ↦ {ω | (m : WithTop ℕ) < τ ω}
  have hA_meas_Fm (m : ℕ) : MeasurableSet[ℱ m] (A m) := by
    have heq : A m = {ω | τ ω ≤ (m : WithTop ℕ)}ᶜ := by
      ext ω; simp [A, not_le]
    exact heq ▸ (hτ m).compl
  have hA_meas (m : ℕ) : MeasurableSet (A m) := ℱ.le m _ (hA_meas_Fm m)
  have hf_meas (m : ℕ) : Measurable fun ω ↦
      (A m).indicator (fun x ↦ ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator
        (stoppedValue (E m) τ) x)) ω :=
    (((measurable_stoppedValue_of_countable
      (fun n ↦ ((hE m).stronglyAdapted n).measurable.mono (ℱ.le n) le_rfl) hτ.measurable').indicator
      hτ.measurableSet_eq_top.compl).ennreal_ofReal).indicator (hA_meas m)
  have hae_eq : (fun ω ↦ ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator
      (stoppedValue (sumEDetector E) τ) ω)) =ᵐ[P]
      fun ω ↦ ∑' m : ℕ, (A m).indicator (fun x ↦ ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator
        (stoppedValue (E m) τ) x)) ω := by
    filter_upwards [ae_all_iff.2 fun m ↦ ae_all_iff.2 fun n ↦ (hE m).ae_nonneg n] with ω hω
    by_cases htop : τ ω = ⊤
    · simp only [htop, ne_eq, not_true_eq_false, mem_ofPred_eq, not_false_eq_true,
        Set.indicator_of_notMem, ENNReal.ofReal_zero]
      symm
      refine ENNReal.tsum_eq_zero.mpr fun m ↦ ?_
      by_cases hmem : ω ∈ A m
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem (by simp [htop]),
          ENNReal.ofReal_zero]
      · exact Set.indicator_of_notMem hmem _
    · have hmem_ne : ω ∈ {x | τ x ≠ ⊤} := htop
      lift τ ω to ℕ using htop with k hk
      rw [Set.indicator_of_mem hmem_ne, stoppedValue_of_eq hk.symm, sumEDetector_def,
        ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hω m k]
      symm
      rw [tsum_eq_sum (s := Finset.range k)]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hωA : ω ∈ A m := by
          change (m : WithTop ℕ) < τ ω
          rw [← hk]
          exact WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hm)
        rw [Set.indicator_of_mem hωA, Set.indicator_of_mem hmem_ne, stoppedValue_of_eq hk.symm]
      · intro m hm
        have hnotA : ω ∉ A m := by
          change ¬ (m : WithTop ℕ) < τ ω
          rw [← hk, not_lt]
          exact WithTop.coe_le_coe.mpr (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))
        exact Set.indicator_of_notMem hnotA _
  calc ∫⁻ ω, ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator (stoppedValue (sumEDetector E) τ) ω) ∂P
      = ∫⁻ ω, ∑' m : ℕ, (A m).indicator (fun x ↦ ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator
          (stoppedValue (E m) τ) x)) ω ∂P := lintegral_congr_ae hae_eq
    _ = ∑' m : ℕ, ∫⁻ ω in A m, ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator
          (stoppedValue (E m) τ) ω) ∂P := by
        rw [lintegral_tsum fun m ↦ (hf_meas m).aemeasurable]
        congr 1 with m
        exact lintegral_indicator (hA_meas m) _
    _ ≤ ∑' m : ℕ, P (A m) :=
        ENNReal.tsum_le_tsum fun m ↦ (hE m).setLIntegral_stoppedValue_le hτ (hA_meas_Fm m)
    _ = ∫⁻ ω, ENat.toENNReal (τ ω) ∂P := (lintegral_enat_toENNReal_eq_tsum hτ.measurable').symm

/-- Summing the all-or-nothing e-processes `csEProcess (C m) θ₀ m α` built from a sequence of
`m`-conditional `(1 - α)`-confidence sequences (`0 < α`) yields an e-detector. -/
theorem isEDetector_sumEDetector_csEProcess {Θ : Type*} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {C : ℕ → ℕ → Ω → Set Θ} {θ₀ : Θ} {α : ℝ} (hα : 0 < α)
    (hC : ∀ m, IsConditionalConfidenceSequence ℱ P (C m) θ₀ m α) :
    IsEDetector (sumEDetector fun m ↦ csEProcess (C m) θ₀ m α) ℱ P :=
  isEDetector_sumEDetector fun m ↦ (hC m).isConditionalEProcess_csEProcess hα

end EDetector

/-! ### E-detector stopping times and average run length control -/

section EDetectorARL

variable {Ω : Type*}

private lemma natCast_eq_some : ∀ m : ℕ, (m : WithTop ℕ) = WithTop.some m
  | 0 => rfl
  | m + 1 => by rw [Nat.cast_succ, natCast_eq_some m]; rfl

/-- First threshold-crossing time of a detector `M` at level `B`:
`eDetectorStoppingTime M B ω = sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | B ≤ M n ω})`. -/
noncomputable def eDetectorStoppingTime (M : ℕ → Ω → ℝ) (B : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | B ≤ M n ω})

/-- Definitional formula for `eDetectorStoppingTime`. -/
lemma eDetectorStoppingTime_def (M : ℕ → Ω → ℝ) (B : ℝ) (ω : Ω) :
    eDetectorStoppingTime M B ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | B ≤ M n ω}) :=
  rfl

/-- `eDetectorStoppingTime M B` coincides with `MeasureTheory.hittingAfter M (Set.Ici B) 0`. -/
theorem eDetectorStoppingTime_eq_hittingAfter (M : ℕ → Ω → ℝ) (B : ℝ) :
    eDetectorStoppingTime M B = hittingAfter M (Set.Ici B) 0 := by
  ext ω
  classical
  rw [eDetectorStoppingTime_def, hittingAfter_def]
  simp only [Nat.zero_le, true_and, mem_Ici]
  split_ifs with h
  · refine le_antisymm (natCast_eq_some _ ▸
      sInf_le (Set.mem_image_of_mem (Nat.cast : ℕ → WithTop ℕ) (Nat.sInf_mem h))) (le_sInf ?_)
    rintro _ ⟨k, hk, rfl⟩
    exact natCast_eq_some k ▸ WithTop.coe_le_coe.mpr (Nat.sInf_le hk)
  · have hemp : {n : ℕ | B ≤ M n ω} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦ h ⟨n, hn⟩
    simp [hemp]

/-- `eDetectorStoppingTime M B ω ≤ n` iff `M` reaches threshold `B` at some time `k ≤ n`. -/
theorem eDetectorStoppingTime_le_iff {M : ℕ → Ω → ℝ} {B : ℝ} {n : ℕ} {ω : Ω} :
    eDetectorStoppingTime M B ω ≤ (n : WithTop ℕ) ↔ ∃ k ≤ n, B ≤ M k ω := by
  rw [eDetectorStoppingTime_eq_hittingAfter, natCast_eq_some, hittingAfter_le_iff]
  simp

/-- `eDetectorStoppingTime M B ω = ⊤` iff `M n ω < B` for all `n : ℕ`. -/
theorem eDetectorStoppingTime_eq_top_iff {M : ℕ → Ω → ℝ} {B : ℝ} {ω : Ω} :
    eDetectorStoppingTime M B ω = ⊤ ↔ ∀ n : ℕ, M n ω < B := by
  rw [eDetectorStoppingTime_eq_hittingAfter, hittingAfter_eq_top_iff]
  simp

/-- `eDetectorStoppingTime M B` is an `ℱ`-stopping time whenever `M` is strongly `ℱ`-adapted. -/
theorem isStoppingTime_eDetectorStoppingTime {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M) (B : ℝ) :
    IsStoppingTime ℱ (eDetectorStoppingTime M B) :=
  eDetectorStoppingTime_eq_hittingAfter M B ▸
    hM.adapted.isStoppingTime_hittingAfter measurableSet_Ici

/-- Whenever `eDetectorStoppingTime M B ω ≠ ⊤`, the stopped detector value is at least `B`. -/
theorem stoppedValue_ge_of_ne_top {M : ℕ → Ω → ℝ} {B : ℝ} {ω : Ω}
    (hne : eDetectorStoppingTime M B ω ≠ ⊤) :
    B ≤ stoppedValue M (eDetectorStoppingTime M B) ω := by
  rw [eDetectorStoppingTime_eq_hittingAfter] at hne ⊢
  exact hittingAfter_mem_set_of_ne_top hne

/-- Strictly before `eDetectorStoppingTime M B ω`, the detector stays strictly below `B`. -/
theorem lt_of_lt_eDetectorStoppingTime {M : ℕ → Ω → ℝ} {B : ℝ} {k : ℕ} {ω : Ω}
    (hk : (k : WithTop ℕ) < eDetectorStoppingTime M B ω) : M k ω < B := by
  rw [eDetectorStoppingTime_eq_hittingAfter, natCast_eq_some] at hk
  exact not_le.mp (notMem_of_lt_hittingAfter hk (Nat.zero_le k))

/-- If `M 0 ω < B`, then `1 ≤ eDetectorStoppingTime M B ω`. -/
theorem one_le_eDetectorStoppingTime_of_zero_lt {M : ℕ → Ω → ℝ} {B : ℝ} {ω : Ω}
    (h0 : M 0 ω < B) : (1 : WithTop ℕ) ≤ eDetectorStoppingTime M B ω := by
  cases hτ : eDetectorStoppingTime M B ω with
  | top => exact le_top
  | coe k =>
    obtain _ | k := k
    · have hle0 : eDetectorStoppingTime M B ω ≤ ((0 : ℕ) : WithTop ℕ) := by rw [hτ]; rfl
      obtain ⟨j, hj0, hge⟩ := eDetectorStoppingTime_le_iff.mp hle0
      obtain rfl : j = 0 := Nat.le_zero.mp hj0
      exact absurd hge h0.not_ge
    · exact WithTop.coe_le_coe.mpr (Nat.succ_pos k)

section ARLControl

variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {M : ℕ → Ω → ℝ}

/-- **Universal ARL lower bound for e-detectors (`ℝ≥0∞` form)**: for any e-detector `M` under a
probability measure `P` and any threshold `B : ℝ`,
`ENNReal.ofReal B ≤ ∫⁻ ω, ENat.toENNReal (eDetectorStoppingTime M B ω) ∂P`. -/
theorem IsEDetector.ofReal_le_lintegral_eDetectorStoppingTime [IsProbabilityMeasure P]
    (h : IsEDetector M ℱ P) (B : ℝ) :
    ENNReal.ofReal B ≤ ∫⁻ ω, ENat.toENNReal (eDetectorStoppingTime M B ω) ∂P := by
  let τ : Ω → WithTop ℕ := eDetectorStoppingTime M B
  by_cases htop : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P = ⊤
  · simp [τ, htop]
  · have hτ : IsStoppingTime ℱ τ := isStoppingTime_eDetectorStoppingTime h.stronglyAdapted B
    have hmeas_toENN : Measurable fun ω ↦ ENat.toENNReal (τ ω) :=
      (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hτ.measurable'
    have hae_ne : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := by
      filter_upwards [ae_lt_top hmeas_toENN htop] with ω hω hτtop
      exact hω.ne ((congrArg ENat.toENNReal hτtop).trans ENat.toENNReal_top)
    have hae_le : ∀ᵐ ω ∂P, ENNReal.ofReal B ≤
        ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator (stoppedValue M τ) ω) := by
      filter_upwards [hae_ne] with ω hω
      rw [Set.indicator_of_mem (show ω ∈ {x | τ x ≠ ⊤} from hω)]
      exact ENNReal.ofReal_le_ofReal (stoppedValue_ge_of_ne_top hω)
    calc ENNReal.ofReal B
        = ∫⁻ _, ENNReal.ofReal B ∂P := by simp
      _ ≤ ∫⁻ ω, ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator (stoppedValue M τ) ω) ∂P :=
          lintegral_mono_ae hae_le
      _ ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P := h.lintegral_stoppedValue_le hτ

/-- **Real-valued ARL lower bound for e-detectors**: when the expected stopping time is finite,
`B ≤ (∫⁻ ω, ENat.toENNReal (eDetectorStoppingTime M B ω) ∂P).toReal`. -/
theorem IsEDetector.le_toReal_lintegral_eDetectorStoppingTime [IsProbabilityMeasure P]
    (h : IsEDetector M ℱ P) (B : ℝ)
    (hfin : ∫⁻ ω, ENat.toENNReal (eDetectorStoppingTime M B ω) ∂P ≠ ⊤) :
    B ≤ (∫⁻ ω, ENat.toENNReal (eDetectorStoppingTime M B ω) ∂P).toReal := by
  by_cases hB : 0 ≤ B
  · simpa only [ENNReal.toReal_ofReal hB] using
      ENNReal.toReal_mono hfin (h.ofReal_le_lintegral_eDetectorStoppingTime B)
  · exact (le_of_not_ge hB).trans ENNReal.toReal_nonneg

/-- **Stochastic-dominance ARL lower bound for e-detectors**: any random time `τ : Ω → WithTop ℕ`
dominating `eDetectorStoppingTime M B` pointwise satisfies
`ENNReal.ofReal B ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P`. -/
theorem IsEDetector.ofReal_le_lintegral_of_le [IsProbabilityMeasure P]
    (h : IsEDetector M ℱ P) (B : ℝ) {τ : Ω → WithTop ℕ}
    (hle : eDetectorStoppingTime M B ≤ τ) :
    ENNReal.ofReal B ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P :=
  (h.ofReal_le_lintegral_eDetectorStoppingTime B).trans
    (lintegral_mono fun ω ↦ ENat.toENNReal_mono (hle ω))

end ARLControl

end EDetectorARL

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable abbrev fairCoinEDetector : Measure Bool :=
  bernoulliMeasure true false ⟨2⁻¹, by constructor <;> norm_num⟩

private lemma integral_fairCoinEDetector (g : Bool → ℝ) :
    ∫ b, g b ∂fairCoinEDetector = 2⁻¹ * g true + 2⁻¹ * g false := by
  simp only [fairCoinEDetector, integral_bernoulliMeasure, smul_eq_mul]; ring

private lemma condExp_next_coord_fairBool (g : Bool → ℝ) (n : ℕ) :
    (TauCeti.Probability.markovChainLaw fairCoinEDetector
        (Kernel.const Bool fairCoinEDetector))[fun ω : ℕ → Bool ↦ g (ω (n + 1)) |
        Filtration.piLE n] =ᵐ[TauCeti.Probability.markovChainLaw fairCoinEDetector
          (Kernel.const Bool fairCoinEDetector)]
      fun _ ↦ ∫ b, g b ∂fairCoinEDetector := by
  let ν := fairCoinEDetector
  let κ := Kernel.const Bool ν
  let f (y : ℕ → Bool) : ℝ := g (y 1)
  have hf_meas : Measurable f := (measurable_of_countable g).comp (measurable_pi_apply 1)
  have hf_int (μ : Measure (ℕ → Bool)) [IsFiniteMeasure μ] : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable (max ‖g true‖ ‖g false‖)
      (Eventually.of_forall fun y ↦ by cases h : y 1 <;> simp [f, h])
  have _ : IsFiniteMeasure (TauCeti.Probability.markovChainLaw (ν.bind ⇑(κ ^ n)) κ) := by
    rw [← Measure.markovChainLaw_map_shift_iterate]; infer_instance
  have hshift_fn : (fun ω : ℕ → Bool ↦ g (ω (n + 1))) =
      fun ω ↦ f ((TauCeti.Probability.shift Bool)^[n] ω) := by
    ext ω; simp only [f, TauCeti.Probability.shift_iterate_apply, Nat.add_comm 1 n]
  have heval (b : Bool) : ∫ y, f y
      ∂TauCeti.Probability.markovChainLaw (Measure.dirac b) κ = ∫ a, g a ∂ν := by
    have hmap : Measure.map (fun y : ℕ → Bool ↦ y 1)
        (TauCeti.Probability.markovChainLaw (Measure.dirac b) κ) = ν := by
      rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind κ.measurable]; simp [κ]
    exact (integral_map (measurable_pi_apply 1).aemeasurable
      (measurable_of_countable g).stronglyMeasurable.aestronglyMeasurable).symm.trans (by rw [hmap])
  rw [hshift_fn]
  filter_upwards [Measure.condExp_shift_iterate_markovChainLaw ν κ n (hf_int _)] with ω hω
  rw [hω, heval]

private lemma measure_inter_next_coord_fairBool (b : Bool) (m : ℕ) {A : Set (ℕ → Bool)}
    (hA : MeasurableSet[Filtration.piLE m] A) :
    TauCeti.Probability.markovChainLaw fairCoinEDetector (Kernel.const Bool fairCoinEDetector)
        (A ∩ {ω : ℕ → Bool | ω (m + 1) = b}) =
      ENNReal.ofReal (2⁻¹ : ℝ) *
        TauCeti.Probability.markovChainLaw fairCoinEDetector (Kernel.const Bool fairCoinEDetector)
          A := by
  let P := TauCeti.Probability.markovChainLaw fairCoinEDetector
    (Kernel.const Bool fairCoinEDetector)
  let g (x : Bool) : ℝ := if x = b then 1 else 0
  have hg_int : Integrable (fun ω : ℕ → Bool ↦ g (ω (m + 1))) P :=
    Integrable.of_bound
      ((measurable_of_countable g).comp (measurable_pi_apply (m + 1))).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by cases ω (m + 1) <;> cases b <;> norm_num [g])
  have hS_meas : MeasurableSet {ω : ℕ → Bool | ω (m + 1) = b} :=
    measurableSet_eq_fun (measurable_pi_apply (m + 1)) measurable_const
  have hA_meas : MeasurableSet A := (Filtration.piLE (X := fun _ : ℕ ↦ Bool)).le m A hA
  have hg_ind : (fun ω : ℕ → Bool ↦ g (ω (m + 1))) =
      {ω : ℕ → Bool | ω (m + 1) = b}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases h : ω (m + 1) = b <;> simp [g, h]
  have hreal : P.real (A ∩ {ω : ℕ → Bool | ω (m + 1) = b}) = 2⁻¹ * P.real A := by
    have h1 : ∫ ω in A, g (ω (m + 1)) ∂P = P.real (A ∩ {ω : ℕ → Bool | ω (m + 1) = b}) := by
      rw [hg_ind, setIntegral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one]
    have h2 : ∫ ω in A, g (ω (m + 1)) ∂P = 2⁻¹ * P.real A := by
      rw [← setIntegral_condExp ((Filtration.piLE (X := fun _ : ℕ ↦ Bool)).le m) hg_int hA]
      rw [setIntegral_congr_ae hA_meas
        ((condExp_next_coord_fairBool g m).mono fun _ h _ ↦ h)]
      rw [setIntegral_const, integral_fairCoinEDetector, smul_eq_mul, mul_comm]
      cases b <;> simp [g, P]
    linarith
  have hmeas_eq (S : Set (ℕ → Bool)) : P S = ENNReal.ofReal (P.real S) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P S)]
  change P (A ∩ {ω : ℕ → Bool | ω (m + 1) = b}) = ENNReal.ofReal (2⁻¹ : ℝ) * P A
  rw [hmeas_eq, hmeas_eq A, hreal, ENNReal.ofReal_mul (by norm_num)]

/-- **Positive infinite-horizon witness with exact finite ARL**: on `ℕ → Bool` under i.i.d. fair
Bernoulli `(1 / 2)` observations and the natural prefix filtration `Filtration.piLE`, the
one-step conditional confidence sequences `C m` yield `m`-conditional e-processes `E m` whose sum
`M = sumEDetector E` is an e-detector whose stopping time `τ = eDetectorStoppingTime M 2` is
nonconstant (taking values `1` and `2`) and attains exact finite ARL `2 = 1 / (1 / 2)`. -/
theorem exists_nontrivial_eDetector_exact_arl :
    Nontrivial (ℕ → Bool) ∧
      ∃ (P : Measure (ℕ → Bool))
        (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
        (C : ℕ → ℕ → (ℕ → Bool) → Set Unit),
        IsProbabilityMeasure P ∧
        (∀ m, IsConditionalConfidenceSequence ℱ P (C m) () m (2⁻¹ : ℝ)) ∧
        IsEDetector (sumEDetector fun m ↦ csEProcess (C m) () m (2⁻¹ : ℝ)) ℱ P ∧
        (∃ ω₁ ω₂,
          eDetectorStoppingTime (sumEDetector fun m ↦ csEProcess (C m) () m (2⁻¹ : ℝ)) 2 ω₁ = 1 ∧
          eDetectorStoppingTime (sumEDetector fun m ↦ csEProcess (C m) () m (2⁻¹ : ℝ)) 2 ω₂ = 2) ∧
        ∫⁻ ω, ENat.toENNReal
          (eDetectorStoppingTime (sumEDetector fun m ↦ csEProcess (C m) () m (2⁻¹ : ℝ)) 2 ω) ∂P =
          ENNReal.ofReal (1 / (2⁻¹ : ℝ)) := by
  let P := TauCeti.Probability.markovChainLaw fairCoinEDetector
    (Kernel.const Bool fairCoinEDetector)
  let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ Bool)
  let C (m n : ℕ) (ω : ℕ → Bool) : Set Unit :=
    if n = m + 1 ∧ ω (m + 1) = true then ∅ else {()}
  let E (m : ℕ) := csEProcess (C m) () m (2⁻¹ : ℝ)
  let M := sumEDetector E
  let τ := eDetectorStoppingTime M 2
  have hC : ∀ m, IsConditionalConfidenceSequence ℱ P (C m) () m (2⁻¹ : ℝ) := fun m ↦ by
    refine ⟨fun n ↦ ?_, fun A hA ↦ ?_⟩
    · by_cases hnm : n = m + 1
      · subst hnm
        have heq : {ω : ℕ → Bool | () ∈ C m (m + 1) ω} = {ω : ℕ → Bool | ω (m + 1) = false} := by
          ext ω; cases h : ω (m + 1) <;> simp [C, h]
        rw [heq]
        exact (Filtration.adapted_piLE (X := fun _ : ℕ ↦ Bool) (m + 1))
          (measurableSet_singleton false)
      · have heq : {ω : ℕ → Bool | () ∈ C m n ω} = Set.univ := by
          ext ω; simp [C, hnm]
        exact heq ▸ MeasurableSet.univ
    · have heq : {ω : ℕ → Bool | ∃ n : ℕ, m < n ∧ () ∉ C m n ω} =
          {ω : ℕ → Bool | ω (m + 1) = true} := by
        ext ω; simp only [mem_ofPred_eq, C]
        refine ⟨?_, fun h ↦ ⟨m + 1, Nat.lt_succ_self m, by simp [h]⟩⟩
        rintro ⟨n, _, hn⟩
        by_cases hnm : n = m + 1
        · subst hnm; by_contra hne
          simp [hne] at hn
        · simp [hnm] at hn
      rw [heq, measure_inter_next_coord_fairBool true m hA]
  have hM : IsEDetector M ℱ P := isEDetector_sumEDetector_csEProcess (by norm_num) hC
  have hM_succ (k : ℕ) (ω : ℕ → Bool) : M (k + 1) ω = if ω (k + 1) = true then 2 else 0 := by
    have hsingle : ∀ m ∈ Finset.range (k + 1), m ≠ k → E m (k + 1) ω = 0 := fun m _ hne ↦ by
      have hmem : () ∈ C m (k + 1) ω := by
        simp [C, show k ≠ m from hne.symm]
      exact csEProcess_of_mem hmem
    rw [show M (k + 1) ω = ∑ m ∈ Finset.range (k + 1), E m (k + 1) ω from rfl,
      Finset.sum_eq_single k hsingle (by simp)]
    cases h : ω (k + 1)
    · have hmem : () ∈ C k (k + 1) ω := by simp [C, h]
      simp [E, csEProcess_of_mem hmem]
    · have hnot : () ∉ C k (k + 1) ω := by simp [C, h]
      simp [E, csEProcess_of_lt_notMem (Nat.lt_succ_self k) hnot]
  have hτ_gt_eq (m : ℕ) : {ω : ℕ → Bool | (m : WithTop ℕ) < τ ω} =
      {ω : ℕ → Bool | ∀ j, 1 ≤ j → j ≤ m → ω j = false} := by
    ext ω
    change (m : WithTop ℕ) < eDetectorStoppingTime M 2 ω ↔
      ∀ j, 1 ≤ j → j ≤ m → ω j = false
    rw [← not_le, eDetectorStoppingTime_le_iff]
    push Not
    refine ⟨fun h j hj1 hjm ↦ ?_, fun h k hkm ↦ ?_⟩
    · have hlt := h j hjm
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [hM_succ] at hlt
      cases hval : ω (r + 1) with
      | false => rfl
      | true => simp [hval] at hlt
    · cases k with
      | zero => simp [M]
      | succ r =>
        rw [hM_succ, h (r + 1) (Nat.succ_pos r) hkm]
        norm_num
  have htail (m : ℕ) :
      P {ω : ℕ → Bool | (m : WithTop ℕ) < τ ω} = (ENNReal.ofReal (2⁻¹ : ℝ)) ^ m := by
    induction m with
    | zero =>
      have huniv : {ω : ℕ → Bool | ((0 : ℕ) : WithTop ℕ) < τ ω} = Set.univ := by
        rw [hτ_gt_eq]; ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
        intro j hj1 hj0; omega
      rw [huniv, measure_univ, pow_zero]
    | succ m ih =>
      have hSm_meas : MeasurableSet[ℱ m] {ω : ℕ → Bool | (m : WithTop ℕ) < τ ω} := by
        have heq : {ω : ℕ → Bool | (m : WithTop ℕ) < τ ω} =
            {ω : ℕ → Bool | τ ω ≤ (m : WithTop ℕ)}ᶜ := by ext ω; simp [not_le]
        exact heq ▸ (isStoppingTime_eDetectorStoppingTime hM.stronglyAdapted 2 m).compl
      have hstep_set : {ω : ℕ → Bool | ((m + 1 : ℕ) : WithTop ℕ) < τ ω} =
          {ω : ℕ → Bool | (m : WithTop ℕ) < τ ω} ∩ {ω : ℕ → Bool | ω (m + 1) = false} := by
        rw [hτ_gt_eq, hτ_gt_eq]
        ext ω; simp only [mem_ofPred_eq, mem_inter_iff]
        refine ⟨fun h ↦ ⟨fun j hj1 hjm ↦ h j hj1 (hjm.trans m.le_succ),
            h (m + 1) (Nat.succ_pos m) le_rfl⟩, fun ⟨h1, h2⟩ j hj1 hjm ↦ ?_⟩
        rcases Nat.of_le_succ hjm with hle | rfl
        · exact h1 j hj1 hle
        · exact h2
      rw [hstep_set, measure_inter_next_coord_fairBool false m hSm_meas, ih, pow_succ']
  have harl : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P = ENNReal.ofReal (1 / (2⁻¹ : ℝ)) := by
    rw [lintegral_enat_toENNReal_eq_tsum
      (isStoppingTime_eDetectorStoppingTime hM.stronglyAdapted 2).measurable']
    have htsum_eq : ∑' m : ℕ, P {ω : ℕ → Bool | (m : WithTop ℕ) < τ ω} =
        ∑' m : ℕ, (ENNReal.ofReal (2⁻¹ : ℝ)) ^ m := tsum_congr htail
    rw [htsum_eq, ENNReal.tsum_geometric]
    have hhalf : ENNReal.ofReal (2⁻¹ : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have hone_sub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr two_ne_zero)]
      have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
      have h2top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
      rw [← two_mul, ENNReal.mul_inv_cancel h2 h2top]
    rw [hhalf, hone_sub, inv_inv]
    norm_num
  have hwit : ∃ ω₁ ω₂ : ℕ → Bool, τ ω₁ = 1 ∧ τ ω₂ = 2 := by
    refine ⟨fun _ ↦ true, fun k ↦ decide (k = 2), ?_, ?_⟩
    · refine le_antisymm
        (eDetectorStoppingTime_le_iff.mpr ⟨1, le_rfl, by rw [hM_succ]; simp⟩)
        (one_le_eDetectorStoppingTime_of_zero_lt (by simp [M]))
    · refine le_antisymm
        (eDetectorStoppingTime_le_iff.mpr ⟨2, le_rfl, by rw [hM_succ]; simp⟩) (le_sInf ?_)
      rintro _ ⟨k, hk, rfl⟩
      refine Nat.cast_le.mpr ?_
      by_contra hlt; push Not at hlt
      interval_cases k
      · simp only [mem_ofPred_eq, M, sumEDetector_zero] at hk; norm_num at hk
      · rw [mem_ofPred_eq, hM_succ] at hk; norm_num at hk
  exact ⟨⟨⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ by simpa using congrFun h 0⟩⟩,
    P, ℱ, C, inferInstance, hC, hM, hwit, harl⟩

private def revealFiltrationEDetector : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by
    cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; exact le_rfl]
  le' i := by cases i <;> [exact bot_le; exact le_rfl]

/-- **Sharpness witness (unconditional e-processes need not sum to an e-detector)**: on `Bool`
under the fair Bernoulli `(1 / 2)` measure `P` with filtration revealing the coin at time `1`,
there exists a sequence of confidence sequences `C m` (`m : ℕ`) such that every `C m` is an
unconditional level-`(1 - 1 / 2)` confidence sequence and each `E m = csEProcess (C m) () m (1 / 2)`
is an unconditional e-process, yet `E 1` fails to be a `1`-conditional e-process, `sumEDetector E`
fails to be an e-detector, and its threshold-`2` stopping time has expected run length
`3 / 2 < 2 = 1 / (1 / 2)`. -/
theorem exists_nontrivial_sumEDetector_sharpness :
    Nontrivial Bool ∧
      ∃ (P : Measure Bool)
        (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
        (C : ℕ → ℕ → Bool → Set Unit),
        IsProbabilityMeasure P ∧
        (∀ m, IsConfidenceSequence ℱ (fun _ : Unit ↦ P) (C m) (2⁻¹ : ℝ)) ∧
        (∀ m, IsEProcess (csEProcess (C m) () m (2⁻¹ : ℝ)) ℱ P) ∧
        IsConditionalEProcess (csEProcess (C 0) () 0 (2⁻¹ : ℝ)) ℱ P 0 ∧
        ¬ IsConditionalEProcess (csEProcess (C 1) () 1 (2⁻¹ : ℝ)) ℱ P 1 ∧
        ¬ IsEDetector (sumEDetector fun m ↦ csEProcess (C m) () m (2⁻¹ : ℝ)) ℱ P ∧
        ∫⁻ b, ENat.toENNReal
          (eDetectorStoppingTime (sumEDetector fun m ↦ csEProcess (C m) () m (2⁻¹ : ℝ)) 2 b) ∂P =
          ENNReal.ofReal (3 / 2 : ℝ) ∧
        ENNReal.ofReal (3 / 2 : ℝ) < ENNReal.ofReal (1 / (2⁻¹ : ℝ)) := by
  let P : Measure Bool := fairCoinEDetector
  let ℱ := revealFiltrationEDetector
  let X : ℕ → Bool → Bool
    | 0, b => b == true
    | 1, b => b == false
    | _ + 2, _ => false
  let C (m n : ℕ) (b : Bool) : Set Unit := if m < n ∧ X m b then ∅ else {()}
  let E (m : ℕ) := csEProcess (C m) () m (2⁻¹ : ℝ)
  let M := sumEDetector E
  let τ := eDetectorStoppingTime M 2
  have hC_meas (m n : ℕ) : MeasurableSet[ℱ n] {b : Bool | () ∈ C m n b} := by
    cases n with
    | zero =>
      have huniv : {b : Bool | () ∈ C m 0 b} = Set.univ := by ext b; simp [C]
      exact huniv ▸ MeasurableSet.univ
    | succ _ => trivial
  have hC_cs : ∀ m, IsConfidenceSequence ℱ (fun _ : Unit ↦ P) (C m) (2⁻¹ : ℝ) := fun m ↦ by
    refine ⟨fun _ n ↦ hC_meas m n, fun _ ↦ ?_⟩
    cases m with
    | zero =>
      have hset : {b : Bool | ∃ n : ℕ, () ∉ C 0 n b} = {true} := by
        ext b; cases b with
        | false => simp [C, X]
        | true =>
          simp only [mem_ofPred_eq, mem_singleton_iff, iff_true]
          exact ⟨1, by simp [C, X]⟩
      rw [hset]; simp [P, fairCoinEDetector]
    | succ m =>
      cases m with
      | zero =>
        have hset : {b : Bool | ∃ n : ℕ, () ∉ C 1 n b} = {false} := by
          ext b; cases b with
          | true => simp [C, X]
          | false =>
            simp only [mem_ofPred_eq, mem_singleton_iff, iff_true]
            exact ⟨2, by simp [C, X]⟩
        rw [hset]; simp [P, fairCoinEDetector]; norm_num
      | succ k =>
        have hset : {b : Bool | ∃ n : ℕ, () ∉ C (k + 2) n b} = ∅ := by
          ext b; simp [C, X]
        rw [hset]; norm_num
  have hE_ep : ∀ m, IsEProcess (E m) ℱ P := fun m ↦ by
    refine ⟨stronglyAdapted_csEProcess (hC_meas m),
      fun n ↦ Eventually.of_forall fun b ↦ csEProcess_nonneg (by norm_num) n b, fun σ _ ↦ ?_⟩
    refine ⟨Integrable.of_finite, Eventually.of_forall fun b ↦ Set.indicator_nonneg
      (fun _ _ ↦ csEProcess_nonneg (by norm_num) _ b) b, ?_⟩
    have hle_b (b : Bool) : {x | σ x ≠ ⊤}.indicator (stoppedValue (E m) σ) b ≤
        if X m b then 2 else 0 := by
      by_cases htop : σ b = ⊤
      · rw [Set.indicator_of_notMem (by simp [htop])]
        split_ifs <;> norm_num
      · have hmem_ne : b ∈ {x | σ x ≠ ⊤} := htop
        lift σ b to ℕ using htop with k hk
        rw [Set.indicator_of_mem hmem_ne, stoppedValue_of_eq hk.symm]
        by_cases hX : X m b = true
        · simp only [hX, ↓reduceIte, E]
          by_cases hmk : m < k
          · have hnot : () ∉ C m k b := by simp [C, hmk, hX]
            rw [csEProcess_of_lt_notMem hmk hnot]; norm_num
          · rw [csEProcess_of_le (not_lt.mp hmk)]; norm_num
        · have hmem : () ∈ C m k b := by simp [C, hX]
          simp [E, csEProcess_of_mem hmem, hX]
    refine (integral_mono Integrable.of_finite Integrable.of_finite hle_b).trans ?_
    rw [integral_fairCoinEDetector]
    cases m with
    | zero => norm_num [X]
    | succ m =>
      cases m with
      | zero => norm_num [X]
      | succ k => norm_num [X]
  have hE0_cond : IsConditionalEProcess (E 0) ℱ P 0 := by
    refine ⟨stronglyAdapted_csEProcess (hC_meas 0),
      fun n ↦ Eventually.of_forall fun b ↦ csEProcess_nonneg (by norm_num) n b,
      fun σ hσ A hA ↦ ?_⟩
    change MeasurableSet[⊥] A at hA
    rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
    · simp
    · have hev := (hE_ep 0).isEVariable_stoppedValue_indicator hσ
      rw [Measure.restrict_univ, measure_univ,
        ← ofReal_integral_eq_lintegral_ofReal hev.integrable hev.ae_nonneg]
      exact (ENNReal.ofReal_le_ofReal hev.integral_le_one).trans_eq ENNReal.ofReal_one
  have hE1_not_cond : ¬ IsConditionalEProcess (E 1) ℱ P 1 := fun h1 ↦ by
    have hle := h1.setLIntegral_stoppedValue_le (isStoppingTime_const ℱ 2)
      (A := {false}) trivial
    have hval : E 1 2 false = 2 := by
      have hnot : () ∉ C 1 2 false := by simp [C, X]
      dsimp only [E]
      rw [csEProcess_of_lt_notMem (by norm_num) hnot]; norm_num
    rw [lintegral_singleton' (measurable_of_countable _)] at hle
    have hsv : stoppedValue (E 1) (fun _ : Bool ↦ WithTop.some 2) false = 2 := by
      rw [stoppedValue_const, hval]
    change ENNReal.ofReal ({ω' : Bool | WithTop.some 2 ≠ ⊤}.indicator
        (stoppedValue (E 1) (fun _ : Bool ↦ WithTop.some 2)) false) * P {false} ≤ P {false} at hle
    rw [Set.indicator_of_mem (by simp : false ∈ {ω' : Bool | WithTop.some 2 ≠ ⊤}), hsv] at hle
    have hPf : P {false} = ENNReal.ofReal (2⁻¹ : ℝ) := by
      have hreal : P.real {false} = 2⁻¹ := by simp [P, fairCoinEDetector]; norm_num
      rw [← ENNReal.ofReal_toReal (measure_ne_top P {false}), ← measureReal_def, hreal]
    rw [hPf, ← ENNReal.ofReal_mul (by norm_num)] at hle
    have hnum : (2 : ℝ) * 2⁻¹ ≤ 2⁻¹ :=
      (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle
    norm_num at hnum
  have hM1_true : M 1 true = 2 := by
    have hnot : () ∉ C 0 1 true := by simp [C, X]
    simp only [M, sumEDetector_def, Finset.range_one, Finset.sum_singleton, E,
      csEProcess_of_lt_notMem Nat.zero_lt_one hnot]
    norm_num
  have hM1_false : M 1 false = 0 := by
    have hmem : () ∈ C 0 1 false := by simp [C, X]
    simp [M, sumEDetector_def, E, csEProcess_of_mem hmem]
  have hM2_false : M 2 false = 2 := by
    have hmem0 : () ∈ C 0 2 false := by simp [C, X]
    have hnot1 : () ∉ C 1 2 false := by simp [C, X]
    simp only [M, sumEDetector_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      E, csEProcess_of_mem hmem0, csEProcess_of_lt_notMem (by norm_num : 1 < 2) hnot1]
    norm_num
  have hτ_true : τ true = 1 :=
    le_antisymm (eDetectorStoppingTime_le_iff.mpr ⟨1, le_rfl, by rw [hM1_true]⟩)
      (one_le_eDetectorStoppingTime_of_zero_lt (by simp [M]))
  have hτ_false : τ false = 2 := by
    refine le_antisymm
      (eDetectorStoppingTime_le_iff.mpr ⟨2, le_rfl, by rw [hM2_false]⟩) (le_sInf ?_)
    rintro _ ⟨k, hk, rfl⟩
    refine Nat.cast_le.mpr ?_
    by_contra hlt; push Not at hlt
    interval_cases k
    · simp only [mem_ofPred_eq, M, sumEDetector_zero] at hk; norm_num at hk
    · rw [mem_ofPred_eq, hM1_false] at hk; norm_num at hk
  have harl : ∫⁻ b, ENat.toENNReal (τ b) ∂P = ENNReal.ofReal (3 / 2 : ℝ) := by
    have hpt : (fun b ↦ ENat.toENNReal (τ b)) =
        fun b ↦ ENNReal.ofReal (if b then (1 : ℝ) else 2) := by
      ext b; cases b
      · rw [hτ_false]
        exact (ENat.toENNReal_coe 2).trans (by norm_num)
      · rw [hτ_true]
        exact (ENat.toENNReal_coe 1).trans (by norm_num)
    rw [hpt, ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (Eventually.of_forall fun b ↦ by cases b <;> norm_num), integral_fairCoinEDetector]
    norm_num
  have hlt : ENNReal.ofReal (3 / 2 : ℝ) < ENNReal.ofReal (1 / (2⁻¹ : ℝ)) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hnot_edet : ¬ IsEDetector M ℱ P := fun hdet ↦ by
    have hge := hdet.ofReal_le_lintegral_eDetectorStoppingTime 2
    rw [show eDetectorStoppingTime M 2 = τ from rfl, harl] at hge
    have hnum : (2 : ℝ) ≤ 3 / 2 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hge
    norm_num at hnum
  exact ⟨inferInstance, P, ℱ, C, inferInstance, hC_cs, hE_ep, hE0_cond, hE1_not_cond,
    hnot_edet, harl, hlt⟩

end Witnesses

end ProbabilityTheory
