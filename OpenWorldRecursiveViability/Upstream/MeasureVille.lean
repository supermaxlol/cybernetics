/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Statistics/Sequential/Ville.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import Mathlib.Probability.Martingale.OptionalStopping
import OpenWorldRecursiveViability.Upstream.TauMartingaleWithDensity

import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Martingale.OptionalSampling
import OpenWorldRecursiveViability.Upstream.TauStoppedValue

/-!
# Stopped Supermartingales, Fatou Optional Stopping, and Ville's Maximal Inequality

This module develops discrete-time optional stopping, Fatou optional stopping at unbounded
stopping times, Ville's finite- and infinite-horizon maximal inequalities for nonnegative
supermartingales, and the conditional Radon–Nikodym density martingale linking change of measure
to anytime-valid sequential inference:

- **Bounded optional stopping and stopped processes**: integrability of `stoppedValue` at bounded
  stopping times for Banach-space-valued supermartingales and martingales, antitonicity of
  expectations for ordered-Banach-valued supermartingales, invariance of expectations for
  Banach-valued martingales, and preservation of `Supermartingale` and `Martingale` under
  `stoppedProcess` at arbitrary stopping times `τ : Ω → WithTop ℕ`.
- **Fatou optional stopping at unbounded stopping times**: for any nonnegative real
  supermartingale `f` on a σ-finite filtration and any stopping time `τ : Ω → WithTop ℕ`, the
  finite-horizon indicator `{ω | τ ω ≠ ⊤}.indicator (stoppedValue f τ)` is integrable and
  satisfies `∫ ω in {ω | τ ω ≠ ⊤}, stoppedValue f τ ω ∂μ ≤ ∫ ω, f 0 ω ∂μ`, avoiding Mathlib's
  totalized arbitrary index value of `stoppedValue` at `⊤`.
- **Ville's maximal inequality**: closed-threshold, finite-horizon, strict-threshold, running
  `ℝ≥0∞`-supremum, real-measure division, and level-`1 / α` anytime-valid maximal bounds for
  nonnegative supermartingales.
- **Conditional Radon–Nikodym density martingale**: `condRNProcess ν μ ℱ`, its martingale and
  nonnegativity laws, singular Lebesgue defect inequality `≤ ν.real A` (with full `iff`
  characterization `∫ ω, condRNProcess ν μ ℱ n ω ∂μ = ν.real Set.univ ↔ ν ≪ μ`), stopped
  integrability and set-integral domination on `E ∩ {ω | τ ω ≠ ⊤}` for `ℱ_τ`-measurable events
  `E`, change-of-measure bridge to `TauCeti.Probability.Martingale.WithDensity`, and nontrivial
  tightness and singular-defect witnesses on `Bool`.

## Main declarations

- `MeasureTheory.Supermartingale.integrable_stoppedValue`,
  `MeasureTheory.Supermartingale.expected_stoppedValue_antitone`,
  `MeasureTheory.Supermartingale.expected_stoppedValue_le`,
  `MeasureTheory.Supermartingale.stoppedProcess`: bounded optional stopping and stopped-process
  stability for supermartingales.
- `MeasureTheory.Martingale.integrable_stoppedValue`,
  `MeasureTheory.Martingale.expected_stoppedValue_eq`,
  `MeasureTheory.Martingale.expected_stoppedValue_eq_zero`,
  `MeasureTheory.Martingale.stoppedProcess_nat`: bounded optional stopping and discrete-time
  stopped-process stability for Banach-valued martingales.
- `MeasureTheory.Supermartingale.lintegral_ofReal_stoppedValue_indicator_le`,
  `MeasureTheory.Supermartingale.integrable_stoppedValue_indicator`,
  `MeasureTheory.Supermartingale.integral_stoppedValue_indicator_le`,
  `MeasureTheory.Supermartingale.setIntegral_stoppedValue_ne_top_le`,
  `MeasureTheory.Supermartingale.integrable_stoppedValue_of_ae_ne_top`,
  `MeasureTheory.Supermartingale.integral_stoppedValue_le_of_ae_ne_top`: Fatou optional stopping
  for nonnegative supermartingales at unbounded stopping times.
- `MeasureTheory.Supermartingale.mul_measure_exists_ge_le`,
  `MeasureTheory.Supermartingale.mul_measure_exists_le_ge_le`,
  `MeasureTheory.Supermartingale.mul_measure_exists_gt_le`,
  `MeasureTheory.Supermartingale.mul_measure_le_iSup_le`,
  `MeasureTheory.Supermartingale.mul_measure_le_iSup_ennreal_le`,
  `MeasureTheory.Supermartingale.measureReal_exists_ge_le_div`,
  `MeasureTheory.Supermartingale.measureReal_exists_one_div_le_le`: Ville's maximal inequalities.
- `MeasureTheory.condRNProcess`, `MeasureTheory.martingale_condRNProcess`,
  `MeasureTheory.integral_condRNProcess_eq_iff_absolutelyContinuous`,
  `MeasureTheory.setIntegral_condRNProcess_le`,
  `MeasureTheory.setIntegral_condRNProcess_eq_of_ac`,
  `MeasureTheory.integrable_stoppedValue_condRNProcess_indicator`,
  `MeasureTheory.setIntegral_stoppedValue_condRNProcess_le`,
  `MeasureTheory.setIntegral_stoppedValue_condRNProcess_eq_of_ac`,
  `MeasureTheory.StronglyAdapted.martingale_withDensity_iff_condRNProcess`: conditional
  Radon–Nikodym density martingale and change-of-measure stopped set-integral bounds.
- `ProbabilityTheory.exists_nontrivial_ville_tight`,
  `ProbabilityTheory.exists_nontrivial_condRNProcess_strict_lt`: nontrivial witnesses on `Bool`
  exhibiting equality in Ville's inequality and strict singular defect when `¬ (ν ≪ μ)`.
-/


open Filter Function Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### Bounded optional stopping and stopped processes -/

section BoundedOptionalStopping

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}
  {τ π : Ω → WithTop ℕ}

/-- A Banach-space-valued supermartingale evaluated at a bounded stopping time is integrable. -/
protected theorem Supermartingale.integrable_stoppedValue {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [LE E] {f : ℕ → Ω → E} (hf : Supermartingale f 𝒢 μ)
    (hτ : IsStoppingTime 𝒢 τ) {N : ℕ} (hbdd : ∀ ω, τ ω ≤ N) :
    Integrable (stoppedValue f τ) μ :=
  MeasureTheory.integrable_stoppedValue ℕ hτ hf.integrable hbdd

/-- Bounded optional stopping for an ordered-Banach-space-valued supermartingale: if `τ ≤ π` and
`π` is uniformly bounded by `N : ℕ`, then `μ[stoppedValue f π] ≤ μ[stoppedValue f τ]`. -/
theorem Supermartingale.expected_stoppedValue_antitone {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [PartialOrder E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] [ClosedIciTopology E] [SigmaFiniteFiltration μ 𝒢] {f : ℕ → Ω → E}
    (hf : Supermartingale f 𝒢 μ) (hτ : IsStoppingTime 𝒢 τ) (hπ : IsStoppingTime 𝒢 π)
    (hle : τ ≤ π) {N : ℕ} (hbdd : ∀ ω, π ω ≤ N) :
    μ[stoppedValue f π] ≤ μ[stoppedValue f τ] := by
  simpa only [stoppedValue_neg, integral_neg, Pi.neg_apply, neg_le_neg_iff] using
    hf.neg.expected_stoppedValue_mono hτ hπ hle hbdd

/-- For an ordered-Banach-space-valued supermartingale and a stopping time `τ` bounded by `N : ℕ`,
the stopped expectation is at most the initial expectation `∫ ω, f 0 ω ∂μ`. -/
theorem Supermartingale.expected_stoppedValue_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [PartialOrder E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] [ClosedIciTopology E] [SigmaFiniteFiltration μ 𝒢] {f : ℕ → Ω → E}
    (hf : Supermartingale f 𝒢 μ) (hτ : IsStoppingTime 𝒢 τ) {N : ℕ} (hbdd : ∀ ω, τ ω ≤ N) :
    ∫ ω, stoppedValue f τ ω ∂μ ≤ ∫ ω, f 0 ω ∂μ := by
  simpa only [stoppedValue_const] using
    hf.expected_stoppedValue_antitone (isStoppingTime_const 𝒢 0) hτ (fun _ ↦ bot_le) hbdd

/-- Stopping a discrete-time real supermartingale at an arbitrary stopping time preserves the
supermartingale property. -/
protected theorem Supermartingale.stoppedProcess [SigmaFiniteFiltration μ 𝒢] {f : ℕ → Ω → ℝ}
    (hf : Supermartingale f 𝒢 μ) (hτ : IsStoppingTime 𝒢 τ) :
    Supermartingale (stoppedProcess f τ) 𝒢 μ := by
  simpa only [stoppedProcess_neg, neg_neg] using (hf.neg.stoppedProcess hτ).neg

/-- A Banach-space-valued martingale evaluated at a bounded stopping time is integrable. -/
protected theorem Martingale.integrable_stoppedValue {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℕ → Ω → E} (hf : Martingale f 𝒢 μ)
    (hτ : IsStoppingTime 𝒢 τ) {N : ℕ} (hbdd : ∀ ω, τ ω ≤ N) :
    Integrable (stoppedValue f τ) μ :=
  MeasureTheory.integrable_stoppedValue ℕ hτ hf.integrable hbdd

/-- Bounded optional stopping for a Banach-space-valued martingale: if `τ ≤ π` and `π` is bounded
by `N : ℕ`, then `stoppedValue f τ` and `stoppedValue f π` have equal Bochner integrals. -/
theorem Martingale.expected_stoppedValue_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SigmaFiniteFiltration μ 𝒢] {f : ℕ → Ω → E}
    (hf : Martingale f 𝒢 μ) (hτ : IsStoppingTime 𝒢 τ) (hπ : IsStoppingTime 𝒢 π)
    (hle : τ ≤ π) {N : ℕ} (hbdd : ∀ ω, π ω ≤ N) :
    ∫ ω, stoppedValue f τ ω ∂μ = ∫ ω, stoppedValue f π ω ∂μ := by
  rw [integral_congr_ae (hf.stoppedValue_ae_eq_condExp_of_le hπ hτ hle hbdd), integral_condExp]

/-- Bounded optional stopping at time `0` for a Banach-space-valued martingale: if `τ` is bounded
by `N : ℕ`, then `∫ ω, stoppedValue f τ ω ∂μ = ∫ ω, f 0 ω ∂μ`. -/
theorem Martingale.expected_stoppedValue_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SigmaFiniteFiltration μ 𝒢] {f : ℕ → Ω → E}
    (hf : Martingale f 𝒢 μ) (hτ : IsStoppingTime 𝒢 τ) {N : ℕ} (hbdd : ∀ ω, τ ω ≤ N) :
    ∫ ω, stoppedValue f τ ω ∂μ = ∫ ω, f 0 ω ∂μ :=
  (hf.expected_stoppedValue_eq (isStoppingTime_const 𝒢 0) hτ (fun _ ↦ bot_le) hbdd).symm

/-- Stopping a discrete-time Banach-space-valued martingale on a σ-finite filtration at an
arbitrary stopping time preserves the martingale property. -/
theorem Martingale.stoppedProcess_nat {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SigmaFiniteFiltration μ 𝒢] {f : ℕ → Ω → E}
    (hf : Martingale f 𝒢 μ) (hτ : IsStoppingTime 𝒢 τ) :
    Martingale (stoppedProcess f τ) 𝒢 μ := by
  have hadp := hf.stronglyAdapted.stoppedProcess_of_discrete hτ
  have hint (n : ℕ) : Integrable (stoppedProcess f τ n) μ :=
    integrable_stoppedProcess hτ hf.integrable n
  rw [hadp.martingale_iff_setIntegral_eq hint]
  intro s t hst A hA
  classical
  let π₁ : Ω → WithTop ℕ :=
    A.piecewise (fun ω ↦ min (s : WithTop ℕ) (τ ω)) (fun ω ↦ min (t : WithTop ℕ) (τ ω))
  let π₂ : Ω → WithTop ℕ := fun ω ↦ min (t : WithTop ℕ) (τ ω)
  have hπ₁ : IsStoppingTime 𝒢 π₁ := by
    intro k
    have hk : {ω | π₁ ω ≤ k} = (A ∩ {ω | min (s : WithTop ℕ) (τ ω) ≤ k}) ∪
        (Aᶜ ∩ {ω | min (t : WithTop ℕ) (τ ω) ≤ k}) := by
      ext ω; by_cases hω : ω ∈ A <;> simp [π₁, hω]
    change MeasurableSet[𝒢 k] {ω | π₁ ω ≤ k}
    rw [hk]
    by_cases hsk : s ≤ k
    · have hAk : MeasurableSet[𝒢 k] A := 𝒢.mono hsk _ hA
      exact (hAk.inter (((isStoppingTime_const 𝒢 s).min hτ) k)).union
        (hAk.compl.inter (((isStoppingTime_const 𝒢 t).min hτ) k))
    · have htk : ¬ (t : WithTop ℕ) ≤ (k : WithTop ℕ) :=
        fun h ↦ hsk (hst.trans (WithTop.coe_le_coe.1 h))
      have hsk' : ¬ (s : WithTop ℕ) ≤ (k : WithTop ℕ) := fun h ↦ hsk (WithTop.coe_le_coe.1 h)
      have heq : (A ∩ {ω | min (s : WithTop ℕ) (τ ω) ≤ k}) ∪
          (Aᶜ ∩ {ω | min (t : WithTop ℕ) (τ ω) ≤ k}) = {ω | τ ω ≤ k} := by
        ext ω; by_cases hω : ω ∈ A <;> simp [hω, hsk', htk]
      exact heq ▸ hτ k
  have hπ₂ : IsStoppingTime 𝒢 π₂ := (isStoppingTime_const 𝒢 t).min hτ
  have hle : π₁ ≤ π₂ := fun ω ↦ by
    by_cases hω : ω ∈ A
    · simp only [π₁, π₂, Set.piecewise_eq_of_mem _ _ _ hω]
      exact min_le_min_right _ (WithTop.coe_le_coe.2 hst)
    · simp [π₁, π₂, hω]
  have h_eq := hf.expected_stoppedValue_eq hπ₁ hπ₂ hle (fun _ ↦ min_le_left _ _)
  have h_val₁ : stoppedValue f π₁ = A.piecewise (stoppedProcess f τ s) (stoppedProcess f τ t) := by
    ext ω; by_cases hω : ω ∈ A <;> simp [π₁, stoppedValue, hω, stoppedProcess]
  rw [h_val₁, show stoppedValue f π₂ = stoppedProcess f τ t from rfl,
    integral_piecewise (𝒢.le s A hA) (hint s).integrableOn (hint t).integrableOn,
    ← integral_add_compl (𝒢.le s A hA) (hint t), add_left_inj] at h_eq
  exact h_eq

end BoundedOptionalStopping

/-! ### Fatou optional stopping for nonnegative supermartingales -/

section FatouOptionalStopping

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}
  [SigmaFiniteFiltration μ 𝒢] {f : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ}

private lemma ae_nonneg_stoppedValue {f : ℕ → Ω → ℝ} (hnonneg : ∀ n, 0 ≤ᵐ[μ] f n)
    (σ : Ω → WithTop ℕ) :
    0 ≤ᵐ[μ] stoppedValue f σ := by
  filter_upwards [ae_all_iff.2 hnonneg] with ω hω using hω _

private lemma ae_nonneg_indicator_stoppedValue {f : ℕ → Ω → ℝ} (hnonneg : ∀ n, 0 ≤ᵐ[μ] f n)
    (σ : Ω → WithTop ℕ) (s : Set Ω) :
    0 ≤ᵐ[μ] s.indicator (stoppedValue f σ) := by
  filter_upwards [ae_nonneg_stoppedValue hnonneg σ] with ω hω
  exact Set.indicator_nonneg (fun _ _ ↦ hω) ω

private lemma measurable_stoppedValue_nat (hf : StronglyAdapted 𝒢 f) (hτ : IsStoppingTime 𝒢 τ) :
    Measurable (stoppedValue f τ) :=
  measurable_stoppedValue_of_countable
    (fun n ↦ (hf n).measurable.mono (𝒢.le n) le_rfl) hτ.measurable'

/-- **Fatou optional stopping (lower-integral form)**: for a nonnegative discrete-time
supermartingale `f` on a σ-finite filtration and an arbitrary stopping time `τ : Ω → WithTop ℕ`,
the Lebesgue integral of `{ω | τ ω ≠ ⊤}.indicator (stoppedValue f τ)` is bounded by
`ENNReal.ofReal (∫ ω, f 0 ω ∂μ)`. -/
theorem Supermartingale.lintegral_ofReal_stoppedValue_indicator_le
    (hf : Supermartingale f 𝒢 μ) (hnonneg : ∀ n, 0 ≤ᵐ[μ] f n) (hτ : IsStoppingTime 𝒢 τ) :
    ∫⁻ ω, ENNReal.ofReal ({ω | τ ω ≠ ⊤}.indicator (stoppedValue f τ) ω) ∂μ ≤
      ENNReal.ofReal (∫ ω, f 0 ω ∂μ) := by
  let τn : ℕ → Ω → WithTop ℕ := fun n ω ↦ min (τ ω) n
  have hτn (n : ℕ) : IsStoppingTime 𝒢 (τn n) := hτ.min_const n
  have hint_n (n : ℕ) : Integrable (stoppedValue f (τn n)) μ :=
    hf.integrable_stoppedValue (hτn n) (fun _ ↦ min_le_right _ _)
  have hlim : ∀ ω, ENNReal.ofReal ({ω | τ ω ≠ ⊤}.indicator (stoppedValue f τ) ω) ≤
      Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (stoppedValue f (τn n) ω)) atTop := by
    intro ω
    by_cases hω : τ ω = ⊤
    · simp [hω]
    · rw [Set.indicator_of_mem (show ω ∈ {x | τ x ≠ ⊤} from hω)]
      lift τ ω to ℕ using hω with k hk
      have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (stoppedValue f (τn n) ω) =
          ENNReal.ofReal (stoppedValue f τ ω) := by
        filter_upwards [eventually_ge_atTop k] with n hn
        have hmin : min (τ ω) (n : WithTop ℕ) = τ ω :=
          hk ▸ min_eq_left (WithTop.coe_le_coe.2 hn)
        simp [τn, stoppedValue, hmin]
      rw [Filter.liminf_congr hev, Filter.liminf_const]
  calc ∫⁻ ω, ENNReal.ofReal ({ω | τ ω ≠ ⊤}.indicator (stoppedValue f τ) ω) ∂μ
      ≤ ∫⁻ ω, Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (stoppedValue f (τn n) ω)) atTop ∂μ :=
        lintegral_mono hlim
    _ ≤ Filter.liminf (fun n : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (stoppedValue f (τn n) ω) ∂μ) atTop :=
        lintegral_liminf_le' (fun n ↦ (hint_n n).aemeasurable.ennreal_ofReal)
    _ ≤ Filter.liminf (fun _ : ℕ ↦ ENNReal.ofReal (∫ ω, f 0 ω ∂μ)) atTop := by
        refine Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal (hint_n n) (ae_nonneg_stoppedValue hnonneg _)]
        exact ENNReal.ofReal_le_ofReal
          (hf.expected_stoppedValue_le (hτn n) (fun _ ↦ min_le_right _ _))
    _ = ENNReal.ofReal (∫ ω, f 0 ω ∂μ) := Filter.liminf_const _

/-- For a nonnegative supermartingale `f` and an arbitrary stopping time `τ : Ω → WithTop ℕ`,
the finite-horizon stopped value `{ω | τ ω ≠ ⊤}.indicator (stoppedValue f τ)` is integrable. -/
theorem Supermartingale.integrable_stoppedValue_indicator
    (hf : Supermartingale f 𝒢 μ) (hnonneg : ∀ n, 0 ≤ᵐ[μ] f n) (hτ : IsStoppingTime 𝒢 τ) :
    Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue f τ)) μ := by
  have hm := (measurable_stoppedValue_nat hf.stronglyAdapted hτ).indicator
    hτ.measurableSet_eq_top.compl
  have hnn := ae_nonneg_indicator_stoppedValue hnonneg τ {ω | τ ω ≠ ⊤}
  refine ⟨hm.stronglyMeasurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn]
  exact (hf.lintegral_ofReal_stoppedValue_indicator_le hnonneg hτ).trans_lt ENNReal.ofReal_lt_top

/-- **Fatou optional stopping (indicator integral form)**: for a nonnegative supermartingale `f`
and any stopping time `τ : Ω → WithTop ℕ`,
`∫ ω, {ω | τ ω ≠ ⊤}.indicator (stoppedValue f τ) ω ∂μ ≤ ∫ ω, f 0 ω ∂μ`. -/
theorem Supermartingale.integral_stoppedValue_indicator_le
    (hf : Supermartingale f 𝒢 μ) (hnonneg : ∀ n, 0 ≤ᵐ[μ] f n) (hτ : IsStoppingTime 𝒢 τ) :
    ∫ ω, {ω | τ ω ≠ ⊤}.indicator (stoppedValue f τ) ω ∂μ ≤ ∫ ω, f 0 ω ∂μ := by
  have hint := hf.integrable_stoppedValue_indicator hnonneg hτ
  have hnn := ae_nonneg_indicator_stoppedValue hnonneg τ {ω | τ ω ≠ ⊤}
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae (hnonneg 0)),
    ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact hf.lintegral_ofReal_stoppedValue_indicator_le hnonneg hτ

/-- **Fatou optional stopping (set-integral form)**: for a nonnegative supermartingale `f` and
any stopping time `τ : Ω → WithTop ℕ`,
`∫ ω in {ω | τ ω ≠ ⊤}, stoppedValue f τ ω ∂μ ≤ ∫ ω, f 0 ω ∂μ`. -/
theorem Supermartingale.setIntegral_stoppedValue_ne_top_le
    (hf : Supermartingale f 𝒢 μ) (hnonneg : ∀ n, 0 ≤ᵐ[μ] f n) (hτ : IsStoppingTime 𝒢 τ) :
    ∫ ω in {ω | τ ω ≠ ⊤}, stoppedValue f τ ω ∂μ ≤ ∫ ω, f 0 ω ∂μ := by
  have hm : MeasurableSet {ω | τ ω ≠ ⊤} := hτ.measurableSet_eq_top.compl
  rw [← integral_indicator hm]
  exact hf.integral_stoppedValue_indicator_le hnonneg hτ

/-- If `f` is a nonnegative supermartingale and `τ` is almost surely finite (`∀ᵐ ω ∂μ, τ ω ≠ ⊤`),
then `stoppedValue f τ` is integrable. -/
theorem Supermartingale.integrable_stoppedValue_of_ae_ne_top
    (hf : Supermartingale f 𝒢 μ) (hnonneg : ∀ n, 0 ≤ᵐ[μ] f n) (hτ : IsStoppingTime 𝒢 τ)
    (hfin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) :
    Integrable (stoppedValue f τ) μ := by
  refine (hf.integrable_stoppedValue_indicator hnonneg hτ).congr ?_
  filter_upwards [hfin] with ω hω using Set.indicator_of_mem hω _

/-- If `f` is a nonnegative supermartingale and `τ` is almost surely finite (`∀ᵐ ω ∂μ, τ ω ≠ ⊤`),
then `∫ ω, stoppedValue f τ ω ∂μ ≤ ∫ ω, f 0 ω ∂μ`. -/
theorem Supermartingale.integral_stoppedValue_le_of_ae_ne_top
    (hf : Supermartingale f 𝒢 μ) (hnonneg : ∀ n, 0 ≤ᵐ[μ] f n) (hτ : IsStoppingTime 𝒢 τ)
    (hfin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) :
    ∫ ω, stoppedValue f τ ω ∂μ ≤ ∫ ω, f 0 ω ∂μ := by
  have heq : {ω | τ ω ≠ ⊤}.indicator (stoppedValue f τ) =ᵐ[μ] stoppedValue f τ := by
    filter_upwards [hfin] with ω hω using Set.indicator_of_mem hω _
  rw [← integral_congr_ae heq]
  exact hf.integral_stoppedValue_indicator_le hnonneg hτ

end FatouOptionalStopping

/-! ### Ville's maximal inequality on finite and infinite horizons -/

section VilleMaximalInequality

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}
  [SigmaFiniteFiltration μ 𝒢] {f : ℕ → Ω → ℝ}

/-- **Ville's maximal inequality (infinite horizon, closed threshold)**: for a nonnegative
supermartingale `f` on a σ-finite filtration and any `ε : ℝ≥0`,
`ε * μ {ω | ∃ n : ℕ, (ε : ℝ) ≤ f n ω} ≤ ENNReal.ofReal (∫ ω, f 0 ω ∂μ)`. -/
theorem Supermartingale.mul_measure_exists_ge_le
    (hf : Supermartingale f 𝒢 μ) (hnonneg : ∀ n, 0 ≤ᵐ[μ] f n) (ε : ℝ≥0) :
    ε * μ {ω | ∃ n : ℕ, (ε : ℝ) ≤ f n ω} ≤ ENNReal.ofReal (∫ ω, f 0 ω ∂μ) := by
  let τ : Ω → WithTop ℕ := hittingAfter f (Set.Ici (ε : ℝ)) 0
  have hτ : IsStoppingTime 𝒢 τ :=
    hf.stronglyAdapted.adapted.isStoppingTime_hittingAfter measurableSet_Ici
  have hset : {ω | ∃ n : ℕ, (ε : ℝ) ≤ f n ω} = {ω | τ ω ≠ ⊤} := by
    ext ω; simp [τ, hittingAfter_eq_top_iff]
  have hmeas : MeasurableSet {ω | τ ω ≠ ⊤} := hτ.measurableSet_eq_top.compl
  rw [hset]
  calc (ε : ℝ≥0∞) * μ {ω | τ ω ≠ ⊤}
      = ∫⁻ ω, {ω | τ ω ≠ ⊤}.indicator (fun _ ↦ (ε : ℝ≥0∞)) ω ∂μ := by
        rw [lintegral_indicator hmeas, setLIntegral_const]
    _ ≤ ∫⁻ ω, ENNReal.ofReal ({ω | τ ω ≠ ⊤}.indicator (stoppedValue f τ) ω) ∂μ := by
        refine lintegral_mono fun ω ↦ ?_
        by_cases hω : τ ω = ⊤
        · simp [hω]
        · have hmem : ω ∈ {x | τ x ≠ ⊤} := hω
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (hittingAfter_mem_set_of_ne_top hω)
    _ ≤ ENNReal.ofReal (∫ ω, f 0 ω ∂μ) :=
        hf.lintegral_ofReal_stoppedValue_indicator_le hnonneg hτ

/-- **Ville's maximal inequality (finite horizon)**: for a nonnegative supermartingale `f`,
horizon `N : ℕ`, and threshold `ε : ℝ≥0`,
`ε * μ {ω | ∃ k ≤ N, (ε : ℝ) ≤ f k ω} ≤ ENNReal.ofReal (∫ ω, f 0 ω ∂μ)`. -/
theorem Supermartingale.mul_measure_exists_le_ge_le
    (hf : Supermartingale f 𝒢 μ) (hnonneg : ∀ n, 0 ≤ᵐ[μ] f n) (N : ℕ) (ε : ℝ≥0) :
    ε * μ {ω | ∃ k ≤ N, (ε : ℝ) ≤ f k ω} ≤ ENNReal.ofReal (∫ ω, f 0 ω ∂μ) := by
  have hsub : {ω | ∃ k ≤ N, (ε : ℝ) ≤ f k ω} ⊆ {ω | ∃ n : ℕ, (ε : ℝ) ≤ f n ω} :=
    fun _ ⟨k, _, hk⟩ ↦ ⟨k, hk⟩
  exact (mul_le_mul_right (measure_mono hsub) _).trans (hf.mul_measure_exists_ge_le hnonneg ε)

/-- **Ville's maximal inequality (strict threshold)**: for a nonnegative supermartingale `f` and
any `ε : ℝ≥0`, `ε * μ {ω | ∃ n : ℕ, (ε : ℝ) < f n ω} ≤ ENNReal.ofReal (∫ ω, f 0 ω ∂μ)`. -/
theorem Supermartingale.mul_measure_exists_gt_le
    (hf : Supermartingale f 𝒢 μ) (hnonneg : ∀ n, 0 ≤ᵐ[μ] f n) (ε : ℝ≥0) :
    ε * μ {ω | ∃ n : ℕ, (ε : ℝ) < f n ω} ≤ ENNReal.ofReal (∫ ω, f 0 ω ∂μ) := by
  have hsub : {ω | ∃ n : ℕ, (ε : ℝ) < f n ω} ⊆ {ω | ∃ n : ℕ, (ε : ℝ) ≤ f n ω} :=
    fun _ ⟨n, hn⟩ ↦ ⟨n, hn.le⟩
  exact (mul_le_mul_right (measure_mono hsub) _).trans (hf.mul_measure_exists_ge_le hnonneg ε)

/-- **Ville's maximal inequality for the running `ℝ≥0∞` supremum**: for a nonnegative
supermartingale `f` and `ε : ℝ≥0`,
`ε * μ {ω | (ε : ℝ≥0∞) ≤ ⨆ n : ℕ, ENNReal.ofReal (f n ω)} ≤ ENNReal.ofReal (∫ ω, f 0 ω ∂μ)`.
Unlike the existential event `{∃ n, ε ≤ f n ω}`, this event also includes unattained suprema. -/
theorem Supermartingale.mul_measure_le_iSup_le
    (hf : Supermartingale f 𝒢 μ) (hnonneg : ∀ n, 0 ≤ᵐ[μ] f n) (ε : ℝ≥0) :
    ε * μ {ω | (ε : ℝ≥0∞) ≤ ⨆ n : ℕ, ENNReal.ofReal (f n ω)} ≤
      ENNReal.ofReal (∫ ω, f 0 ω ∂μ) := by
  by_cases hε : ε = 0
  · simp [hε]
  obtain ⟨δ, hδmono, hδmem, hδlim⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.2 hε)
  let Y : Ω → ℝ≥0∞ := fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (f n ω)
  let A : ℕ → Set Ω := fun k ↦ {ω | (δ k : ℝ≥0∞) < Y ω}
  have hY : Measurable Y := Measurable.iSup fun n ↦
    ((hf.stronglyMeasurable n).measurable.mono (𝒢.le n) le_rfl).ennreal_ofReal
  have hA (k : ℕ) : NullMeasurableSet (A k) μ :=
    (measurableSet_lt measurable_const hY).nullMeasurableSet
  have hanti : Antitone A := by
    intro i j hij ω h
    have hij' : (δ i : ℝ≥0∞) ≤ δ j := by exact_mod_cast hδmono.monotone hij
    exact hij'.trans_lt h
  have hbound (k : ℕ) : δ k * μ (A k) ≤ ENNReal.ofReal (∫ ω, f 0 ω ∂μ) := by
    have hset : A k = {ω | ∃ n : ℕ, (δ k : ℝ) < f n ω} := by
      ext ω; simp [A, Y, lt_iSup_iff, ENNReal.coe_lt_ofReal]
    exact hset ▸ hf.mul_measure_exists_gt_le hnonneg (δ k)
  have hA0_ne_top : μ (A 0) ≠ ⊤ := fun htop ↦ by
    have hb0 := hbound 0
    rw [htop, ENNReal.mul_top (by exact_mod_cast (hδmem 0).1.ne')] at hb0
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hb0)
  have hmeasure := tendsto_measure_iInter_atTop hA hanti ⟨0, hA0_ne_top⟩
  have hδlim' : Tendsto (fun k ↦ (δ k : ℝ≥0∞)) atTop (𝓝 (ε : ℝ≥0∞)) :=
    ENNReal.continuous_coe.tendsto ε |>.comp hδlim
  have hInter : (⋂ k, A k) = {ω | (ε : ℝ≥0∞) ≤ Y ω} := by
    ext ω; simp only [mem_iInter, mem_ofPred_eq, A]
    exact ⟨fun h ↦ le_of_tendsto' hδlim' (fun k ↦ (h k).le),
      fun h k ↦ lt_of_lt_of_le (by exact_mod_cast (hδmem k).2) h⟩
  have hlim_lhs := ENNReal.Tendsto.mul hδlim'
    (Or.inr (ne_top_of_le_ne_top hA0_ne_top (measure_mono (iInter_subset A 0)))) hmeasure
    (Or.inr ENNReal.coe_ne_top)
  simpa only [hInter] using le_of_tendsto_of_tendsto' hlim_lhs tendsto_const_nhds hbound

/-- Extended `ℝ≥0∞`-threshold Ville maximal inequality: for any `ε : ℝ≥0∞` (including `ε = ⊤`,
where the infinite-supremum event has measure zero),
`ε * μ {ω | ε ≤ ⨆ n : ℕ, ENNReal.ofReal (f n ω)} ≤ ENNReal.ofReal (∫ ω, f 0 ω ∂μ)`. -/
theorem Supermartingale.mul_measure_le_iSup_ennreal_le
    (hf : Supermartingale f 𝒢 μ) (hnonneg : ∀ n, 0 ≤ᵐ[μ] f n) (ε : ℝ≥0∞) :
    ε * μ {ω | ε ≤ ⨆ n : ℕ, ENNReal.ofReal (f n ω)} ≤
      ENNReal.ofReal (∫ ω, f 0 ω ∂μ) := by
  by_cases htop : ε = ⊤
  · subst htop
    let S : Set Ω := {ω | ⊤ ≤ ⨆ n : ℕ, ENNReal.ofReal (f n ω)}
    have hμ0 : μ S = 0 := by
      by_contra hne
      have hle (k : ℝ≥0) : (k : ℝ≥0∞) * μ S ≤ ENNReal.ofReal (∫ ω, f 0 ω ∂μ) := by
        have hsub : S ⊆ {ω | ∃ n : ℕ, (k : ℝ) < f n ω} := by
          intro ω hω
          have hYtop : (⨆ n : ℕ, ENNReal.ofReal (f n ω)) = ⊤ := top_le_iff.mp hω
          have hlt : (k : ℝ≥0∞) < ⨆ n : ℕ, ENNReal.ofReal (f n ω) :=
            hYtop ▸ ENNReal.coe_lt_top
          obtain ⟨n, hn⟩ := lt_iSup_iff.mp hlt
          exact ⟨n, ENNReal.coe_lt_ofReal.mp hn⟩
        exact (mul_le_mul_right (measure_mono hsub) _).trans
          (hf.mul_measure_exists_gt_le hnonneg k)
      by_cases hS_top : μ S = ⊤
      · have h1 := hle 1
        rw [ENNReal.coe_one, one_mul, hS_top] at h1
        exact ENNReal.ofReal_ne_top (top_le_iff.mp h1)
      · lift μ S to ℝ≥0 using hS_top with m
        have hm_pos : 0 < m := by exact_mod_cast pos_iff_ne_zero.2 hne
        let c : ℝ≥0 := Real.toNNReal (∫ ω, f 0 ω ∂μ)
        have hk := hle ((c + 1) / m)
        rw [show ENNReal.ofReal (∫ ω, f 0 ω ∂μ) = c from rfl, ← ENNReal.coe_mul,
          ENNReal.coe_le_coe, div_mul_cancel₀ _ hm_pos.ne'] at hk
        exact (lt_add_one c).not_ge hk
    change ⊤ * μ S ≤ ENNReal.ofReal (∫ ω, f 0 ω ∂μ)
    simp [hμ0]
  · lift ε to ℝ≥0 using htop with ε₀
    exact hf.mul_measure_le_iSup_le hnonneg ε₀

/-- Real-measure division form of Ville's maximal inequality on a finite measure space: for any
positive real threshold `0 < c`,
`μ.real {ω | ∃ n : ℕ, c ≤ f n ω} ≤ (∫ ω, f 0 ω ∂μ) / c`. -/
theorem Supermartingale.measureReal_exists_ge_le_div [IsFiniteMeasure μ]
    (hf : Supermartingale f 𝒢 μ) (hnonneg : ∀ n, 0 ≤ᵐ[μ] f n) {c : ℝ} (hc : 0 < c) :
    μ.real {ω | ∃ n : ℕ, c ≤ f n ω} ≤ (∫ ω, f 0 ω ∂μ) / c := by
  let ε : ℝ≥0 := ⟨c, hc.le⟩
  have hville := hf.mul_measure_exists_ge_le hnonneg ε
  have h_lhs_ne_top : (ε : ℝ≥0∞) * μ {ω | ∃ n : ℕ, (ε : ℝ) ≤ f n ω} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  have h_real := (ENNReal.toReal_le_toReal h_lhs_ne_top ENNReal.ofReal_ne_top).mpr hville
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, show (ε : ℝ) = c from rfl, ← measureReal_def,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (hnonneg 0)), mul_comm] at h_real
  exact (le_div_iff₀ hc).mpr h_real

/-- Anytime-valid level-`α` maximal bound: if `f` is a nonnegative supermartingale on a finite
measure space with `∫ ω, f 0 ω ∂μ ≤ 1`, then for every `0 < α`,
`μ.real {ω | ∃ n : ℕ, 1 / α ≤ f n ω} ≤ α`. -/
theorem Supermartingale.measureReal_exists_one_div_le_le [IsFiniteMeasure μ]
    (hf : Supermartingale f 𝒢 μ) (hnonneg : ∀ n, 0 ≤ᵐ[μ] f n)
    (hinit : ∫ ω, f 0 ω ∂μ ≤ 1) {α : ℝ} (hα : 0 < α) :
    μ.real {ω | ∃ n : ℕ, 1 / α ≤ f n ω} ≤ α := by
  have hc : 0 < 1 / α := one_div_pos.mpr hα
  exact (hf.measureReal_exists_ge_le_div hnonneg hc).trans
    ((div_le_div_of_nonneg_right hinit hc.le).trans_eq (one_div_one_div α))

end VilleMaximalInequality

/-! ### Conditional Radon–Nikodym density martingale -/

section CondRNProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The conditional Radon–Nikodym density process of `ν` with respect to `μ` along a discrete
filtration `ℱ : Filtration ℕ mΩ`, defined at time `n` by
`condRNProcess ν μ ℱ n = μ[fun ω ↦ (ν.rnDeriv μ ω).toReal | ℱ n]`. -/
noncomputable def condRNProcess (ν μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (n : ℕ) : Ω → ℝ :=
  μ[fun ω ↦ (ν.rnDeriv μ ω).toReal | ℱ n]

/-- Definitional equality for `condRNProcess`. -/
lemma condRNProcess_def (ν μ : Measure Ω) (ℱ : Filtration ℕ mΩ) :
    condRNProcess ν μ ℱ = fun n ↦ μ[fun ω ↦ (ν.rnDeriv μ ω).toReal | ℱ n] :=
  rfl

/-- Pointwise evaluation of `condRNProcess`. -/
@[grind =]
lemma condRNProcess_apply (ν μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (n : ℕ) (ω : Ω) :
    condRNProcess ν μ ℱ n ω = μ[fun x ↦ (ν.rnDeriv μ x).toReal | ℱ n] ω :=
  rfl

/-- At `ν = 0`, `condRNProcess 0 μ ℱ n` vanishes `μ`-almost everywhere. -/
lemma condRNProcess_zero_left (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (n : ℕ) :
    condRNProcess 0 μ ℱ n =ᵐ[μ] 0 := by
  have h0 : (fun ω ↦ ((0 : Measure Ω).rnDeriv μ ω).toReal) =ᵐ[μ] 0 := by
    filter_upwards [Measure.rnDeriv_zero μ] with ω hω using by simp [hω]
  exact (condExp_congr_ae h0).trans (by simp)

/-- At `ν = 0`, every set integral of `condRNProcess 0 μ ℱ n` vanishes. -/
@[simp, grind =]
lemma setIntegral_condRNProcess_zero_left (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (n : ℕ)
    (s : Set Ω) :
    ∫ ω in s, condRNProcess 0 μ ℱ n ω ∂μ = 0 := by
  rw [integral_congr_ae (ae_restrict_of_ae (condRNProcess_zero_left μ ℱ n))]
  simp

/-- At `ν = 0`, the integral of `condRNProcess 0 μ ℱ n` vanishes. -/
@[simp, grind =]
lemma integral_condRNProcess_zero_left (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (n : ℕ) :
    ∫ ω, condRNProcess 0 μ ℱ n ω ∂μ = 0 := by
  rw [integral_congr_ae (condRNProcess_zero_left μ ℱ n)]
  simp

/-- The conditional Radon–Nikodym density process `condRNProcess ν μ ℱ` is a `μ`-martingale on
any σ-finite filtration `[SigmaFiniteFiltration μ ℱ]`. -/
theorem martingale_condRNProcess (ν μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    [SigmaFiniteFiltration μ ℱ] :
    Martingale (condRNProcess ν μ ℱ) ℱ μ :=
  martingale_condExp (fun ω ↦ (ν.rnDeriv μ ω).toReal) ℱ μ

/-- The conditional Radon–Nikodym density process is a `μ`-supermartingale on any σ-finite
filtration. -/
theorem supermartingale_condRNProcess (ν μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    [SigmaFiniteFiltration μ ℱ] :
    Supermartingale (condRNProcess ν μ ℱ) ℱ μ :=
  (martingale_condRNProcess ν μ ℱ).supermartingale

/-- Every coordinate of `condRNProcess ν μ ℱ` is `μ`-almost everywhere nonnegative. -/
theorem ae_nonneg_condRNProcess (ν μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (n : ℕ) :
    0 ≤ᵐ[μ] condRNProcess ν μ ℱ n :=
  condExp_nonneg (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)

/-- For any stopping time `τ : Ω → WithTop ℕ` and any `ℱ_τ`-measurable event `E`, the indicator
`(E ∩ {ω | τ ω ≠ ⊤}).indicator (stoppedValue (condRNProcess ν μ ℱ) τ)` is `μ`-integrable. -/
theorem integrable_stoppedValue_condRNProcess_indicator {ν μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ] {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) {E : Set Ω} (hE : MeasurableSet[hτ.measurableSpace] E) :
    Integrable ((E ∩ {ω | τ ω ≠ ⊤}).indicator (stoppedValue (condRNProcess ν μ ℱ) τ)) μ := by
  have hint_fin : Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue (condRNProcess ν μ ℱ) τ)) μ :=
    (supermartingale_condRNProcess ν μ ℱ).integrable_stoppedValue_indicator
      (ae_nonneg_condRNProcess ν μ ℱ) hτ
  rw [← Set.indicator_indicator]
  exact hint_fin.indicator (hτ.measurableSpace_le E hE)

/-- `stoppedValue (condRNProcess ν μ ℱ) τ` is `μ`-integrable on `E ∩ {ω | τ ω ≠ ⊤}` for every
stopping time `τ` and `ℱ_τ`-measurable event `E`. -/
theorem integrableOn_stoppedValue_condRNProcess {ν μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ] {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) {E : Set Ω} (hE : MeasurableSet[hτ.measurableSpace] E) :
    IntegrableOn (stoppedValue (condRNProcess ν μ ℱ) τ) (E ∩ {ω | τ ω ≠ ⊤}) μ :=
  (integrable_indicator_iff
    ((hτ.measurableSpace_le E hE).inter hτ.measurableSet_eq_top.compl)).mp
    (integrable_stoppedValue_condRNProcess_indicator hτ hE)

section FiniteTargetMeasure

variable {ν μ : Measure Ω} [IsFiniteMeasure ν] {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]

private lemma ae_rnDeriv_lt_top_of_isFiniteMeasure :
    ∀ᵐ ω ∂μ, ν.rnDeriv μ ω < ⊤ :=
  ae_lt_top (Measure.measurable_rnDeriv ν μ)
    ((Measure.lintegral_rnDeriv_le).trans_lt (measure_lt_top ν Set.univ)).ne

private lemma integrable_toReal_rnDeriv_of_isFiniteMeasure :
    Integrable (fun ω ↦ (ν.rnDeriv μ ω).toReal) μ :=
  integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv ν μ).aemeasurable
    ((Measure.lintegral_rnDeriv_le).trans_lt (measure_lt_top ν Set.univ)).ne

/-- On an `ℱ n`-measurable event `A`, the `μ`-integral of `condRNProcess ν μ ℱ n` equals the
absolutely continuous component `(μ.withDensity (ν.rnDeriv μ)).real A`. -/
theorem setIntegral_condRNProcess_eq_withDensity {n : ℕ} {A : Set Ω}
    (hA : MeasurableSet[ℱ n] A) :
    ∫ ω in A, condRNProcess ν μ ℱ n ω ∂μ = (μ.withDensity (ν.rnDeriv μ)).real A := by
  rw [condRNProcess_def, setIntegral_condExp (ℱ.le n) integrable_toReal_rnDeriv_of_isFiniteMeasure
    hA, integral_toReal (Measure.measurable_rnDeriv ν μ).aemeasurable
    (ae_restrict_of_ae ae_rnDeriv_lt_top_of_isFiniteMeasure),
    ← withDensity_apply _ (ℱ.le n A hA), measureReal_def]

/-- **Lebesgue singular-defect domination**: on any `ℱ n`-measurable event `A`,
`∫ ω in A, condRNProcess ν μ ℱ n ω ∂μ ≤ ν.real A`, with the gap accounting for the singular part
`ν.singularPart μ`. -/
theorem setIntegral_condRNProcess_le {n : ℕ} {A : Set Ω} (hA : MeasurableSet[ℱ n] A) :
    ∫ ω in A, condRNProcess ν μ ℱ n ω ∂μ ≤ ν.real A := by
  rw [setIntegral_condRNProcess_eq_withDensity hA, measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top ν A) (Measure.withDensity_rnDeriv_le ν μ A)

/-- Under `ν ≪ μ` (with `[ν.HaveLebesgueDecomposition μ]`), the `μ`-integral of
`condRNProcess ν μ ℱ n` on any `ℱ n`-measurable event `A` equals `ν.real A`. -/
theorem setIntegral_condRNProcess_eq_of_ac [ν.HaveLebesgueDecomposition μ] (hνμ : ν ≪ μ)
    {n : ℕ} {A : Set Ω} (hA : MeasurableSet[ℱ n] A) :
    ∫ ω in A, condRNProcess ν μ ℱ n ω ∂μ = ν.real A := by
  rw [setIntegral_condRNProcess_eq_withDensity hA, Measure.withDensity_rnDeriv_eq ν μ hνμ]

/-- The full `μ`-expectation of `condRNProcess ν μ ℱ n` is at most `ν.real Set.univ`. -/
theorem integral_condRNProcess_le (n : ℕ) :
    ∫ ω, condRNProcess ν μ ℱ n ω ∂μ ≤ ν.real Set.univ := by
  simpa only [setIntegral_univ] using
    setIntegral_condRNProcess_le (ν := ν) (ℱ := ℱ) (n := n) MeasurableSet.univ

/-- **Exact absolute-continuity characterization of total mass**: for a finite measure `ν` with
Lebesgue decomposition relative to `μ`, `∫ ω, condRNProcess ν μ ℱ n ω ∂μ = ν.real Set.univ` holds
if and only if `ν ≪ μ`. -/
theorem integral_condRNProcess_eq_iff_absolutelyContinuous [ν.HaveLebesgueDecomposition μ]
    (n : ℕ) :
    ∫ ω, condRNProcess ν μ ℱ n ω ∂μ = ν.real Set.univ ↔ ν ≪ μ := by
  have hwd_ne_top : (μ.withDensity (ν.rnDeriv μ)) Set.univ ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top ν Set.univ) (Measure.withDensity_rnDeriv_le ν μ Set.univ)
  rw [← setIntegral_univ, setIntegral_condRNProcess_eq_withDensity MeasurableSet.univ,
    measureReal_def, measureReal_def,
    ENNReal.toReal_eq_toReal_iff' hwd_ne_top (measure_ne_top ν Set.univ)]
  refine ⟨fun heq ↦ ?_, fun hac ↦ by rw [Measure.withDensity_rnDeriv_eq ν μ hac]⟩
  have hdec := Measure.haveLebesgueDecomposition_add ν μ
  have hadd : ν Set.univ =
      (ν.singularPart μ) Set.univ + (μ.withDensity (ν.rnDeriv μ)) Set.univ := by
    conv_lhs => rw [hdec]
    rfl
  rw [← heq] at hadd
  have h0 : (0 : ℝ≥0∞) + (μ.withDensity (ν.rnDeriv μ)) Set.univ =
      (ν.singularPart μ) Set.univ + (μ.withDensity (ν.rnDeriv μ)) Set.univ := by
    simpa only [zero_add] using hadd
  have hsing_univ : (ν.singularPart μ) Set.univ = 0 :=
    (ENNReal.add_left_inj hwd_ne_top).mp h0.symm
  exact (Measure.singularPart_eq_zero ν μ).mp (Measure.measure_univ_eq_zero.mp hsing_univ)

/-- Under `ν ≪ μ` (with `[ν.HaveLebesgueDecomposition μ]`), the full `μ`-expectation of
`condRNProcess ν μ ℱ n` equals `ν.real Set.univ`. -/
theorem integral_condRNProcess_eq_of_ac [ν.HaveLebesgueDecomposition μ] (hνμ : ν ≪ μ) (n : ℕ) :
    ∫ ω, condRNProcess ν μ ℱ n ω ∂μ = ν.real Set.univ :=
  (integral_condRNProcess_eq_iff_absolutelyContinuous (ℱ := ℱ) n).mpr hνμ

/-- **Stopped set-integral identity against the absolutely continuous part**: for any stopping
time `τ : Ω → WithTop ℕ` and any `ℱ_τ`-measurable event `E`, the `μ`-integral of
`stoppedValue (condRNProcess ν μ ℱ) τ` on `E ∩ {ω | τ ω ≠ ⊤}` equals
`(μ.withDensity (ν.rnDeriv μ)).real (E ∩ {ω | τ ω ≠ ⊤})`. -/
theorem setIntegral_stoppedValue_condRNProcess_eq_withDensity
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {E : Set Ω}
    (hE : MeasurableSet[hτ.measurableSpace] E) :
    ∫ ω in E ∩ {ω | τ ω ≠ ⊤}, stoppedValue (condRNProcess ν μ ℱ) τ ω ∂μ =
      (μ.withDensity (ν.rnDeriv μ)).real (E ∩ {ω | τ ω ≠ ⊤}) := by
  have hint_rn := integrable_toReal_rnDeriv_of_isFiniteMeasure (ν := ν) (μ := μ)
  let S : ℕ → Set Ω := fun k ↦ E ∩ {ω | τ ω = k}
  have hS_meas_k (k : ℕ) : MeasurableSet[ℱ k] (S k) :=
    (hτ.measurableSet_inter_eq_iff E k).mp (hE.inter (hτ.measurableSet_eq' k))
  have hS_meas (k : ℕ) : MeasurableSet (S k) := ℱ.le k _ (hS_meas_k k)
  have hS_disj : Pairwise (Disjoint on S) := fun _ _ hij ↦
    Set.disjoint_left.2 fun _ hi hj ↦ hij (WithTop.coe_injective (hi.2.symm.trans hj.2))
  have hUnion : (⋃ k : ℕ, S k) = E ∩ {ω | τ ω ≠ ⊤} := by
    ext ω; simp only [S, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨k, hEω, hτk⟩ ↦ ⟨hEω, by simp [hτk]⟩, fun ⟨hEω, hτtop⟩ ↦ ?_⟩
    lift τ ω to ℕ using hτtop with k
    exact ⟨k, hEω, rfl⟩
  have hnn_cond := ae_nonneg_condRNProcess ν μ ℱ
  have h_mart := martingale_condRNProcess ν μ ℱ
  have h_l_eq : ∫⁻ ω in (⋃ k, S k), ENNReal.ofReal (stoppedValue (condRNProcess ν μ ℱ) τ ω) ∂μ =
      ∫⁻ ω in (⋃ k, S k), ENNReal.ofReal ((ν.rnDeriv μ ω).toReal) ∂μ := by
    rw [lintegral_iUnion hS_meas hS_disj, lintegral_iUnion hS_meas hS_disj]
    congr 1 with k
    have hcongr : EqOn (fun ω ↦ ENNReal.ofReal (stoppedValue (condRNProcess ν μ ℱ) τ ω))
        (fun ω ↦ ENNReal.ofReal (condRNProcess ν μ ℱ k ω)) (S k) :=
      fun _ hω ↦ congrArg ENNReal.ofReal (stoppedValue_of_eq hω.2)
    rw [setLIntegral_congr_fun (hS_meas k) hcongr,
      ← ofReal_integral_eq_lintegral_ofReal (h_mart.integrable k).integrableOn
        (ae_restrict_of_ae (hnn_cond k)),
      ← ofReal_integral_eq_lintegral_ofReal hint_rn.integrableOn
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    exact congrArg ENNReal.ofReal (setIntegral_condExp (ℱ.le k) hint_rn (hS_meas_k k))
  rw [hUnion] at h_l_eq
  have hmEF : MeasurableSet (E ∩ {ω | τ ω ≠ ⊤}) :=
    (hτ.measurableSpace_le E hE).inter hτ.measurableSet_eq_top.compl
  have haesm_sv : AEStronglyMeasurable (stoppedValue (condRNProcess ν μ ℱ) τ)
      (μ.restrict (E ∩ {ω | τ ω ≠ ⊤})) :=
    (measurable_stoppedValue_nat h_mart.stronglyAdapted hτ).stronglyMeasurable.aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae (ae_nonneg_stoppedValue hnn_cond τ))
      haesm_sv, h_l_eq,
    ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      hint_rn.aestronglyMeasurable.restrict,
    integral_toReal (Measure.measurable_rnDeriv ν μ).aemeasurable
      (ae_restrict_of_ae ae_rnDeriv_lt_top_of_isFiniteMeasure),
    ← withDensity_apply _ hmEF, measureReal_def]

/-- **Stopped set-integral domination**: for any stopping time `τ : Ω → WithTop ℕ` and any
`ℱ_τ`-measurable event `E`,
`∫ ω in E ∩ {ω | τ ω ≠ ⊤}, stoppedValue (condRNProcess ν μ ℱ) τ ω ∂μ ≤ ν.real (E ∩ {ω | τ ω ≠ ⊤})`.
-/
theorem setIntegral_stoppedValue_condRNProcess_le
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {E : Set Ω}
    (hE : MeasurableSet[hτ.measurableSpace] E) :
    ∫ ω in E ∩ {ω | τ ω ≠ ⊤}, stoppedValue (condRNProcess ν μ ℱ) τ ω ∂μ ≤
      ν.real (E ∩ {ω | τ ω ≠ ⊤}) := by
  rw [setIntegral_stoppedValue_condRNProcess_eq_withDensity hτ hE, measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top ν _) (Measure.withDensity_rnDeriv_le ν μ _)

/-- **Stopped set-integral identity under absolute continuity**: when `ν ≪ μ` (with
`[ν.HaveLebesgueDecomposition μ]`), for any stopping time `τ : Ω → WithTop ℕ` and any
`ℱ_τ`-measurable event `E`,
`∫ ω in E ∩ {ω | τ ω ≠ ⊤}, stoppedValue (condRNProcess ν μ ℱ) τ ω ∂μ = ν.real (E ∩ {ω | τ ω ≠ ⊤})`.
-/
theorem setIntegral_stoppedValue_condRNProcess_eq_of_ac [ν.HaveLebesgueDecomposition μ]
    (hνμ : ν ≪ μ) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {E : Set Ω}
    (hE : MeasurableSet[hτ.measurableSpace] E) :
    ∫ ω in E ∩ {ω | τ ω ≠ ⊤}, stoppedValue (condRNProcess ν μ ℱ) τ ω ∂μ =
      ν.real (E ∩ {ω | τ ω ≠ ⊤}) := by
  rw [setIntegral_stoppedValue_condRNProcess_eq_withDensity hτ hE,
    Measure.withDensity_rnDeriv_eq ν μ hνμ]

/-- Change-of-measure characterization via `condRNProcess` for the absolutely continuous part
`μ.withDensity (ν.rnDeriv μ)`, bridging to `TauCeti.Probability.Martingale.WithDensity`. -/
theorem StronglyAdapted.martingale_withDensity_rnDeriv_iff_condRNProcess
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : ℕ → Ω → E} (hX : StronglyAdapted ℱ X)
    (hint : ∀ n, Integrable (X n) (μ.withDensity (ν.rnDeriv μ))) :
    Martingale X ℱ (μ.withDensity (ν.rnDeriv μ)) ↔
      Martingale (fun n ω ↦ condRNProcess ν μ ℱ n ω • X n ω) ℱ μ := by
  have hfin : IsFiniteMeasure (μ.withDensity (ν.rnDeriv μ)) :=
    isFiniteMeasure_of_le ν (Measure.withDensity_rnDeriv_le ν μ)
  exact hX.martingale_withDensity_iff (Measure.measurable_rnDeriv ν μ).aemeasurable hint

/-- Change-of-measure characterization via `condRNProcess` under `ν ≪ μ`: a strongly adapted
`ν`-integrable process `X` is a `ν`-martingale if and only if `condRNProcess ν μ ℱ • X` is a
`μ`-martingale. -/
theorem StronglyAdapted.martingale_withDensity_iff_condRNProcess
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [ν.HaveLebesgueDecomposition μ] {X : ℕ → Ω → E} (hX : StronglyAdapted ℱ X) (hνμ : ν ≪ μ)
    (hint : ∀ n, Integrable (X n) ν) :
    Martingale X ℱ ν ↔
      Martingale (fun n ω ↦ condRNProcess ν μ ℱ n ω • X n ω) ℱ μ := by
  have hwd : μ.withDensity (ν.rnDeriv μ) = ν := Measure.withDensity_rnDeriv_eq ν μ hνμ
  have hint' : ∀ n, Integrable (X n) (μ.withDensity (ν.rnDeriv μ)) := by rwa [hwd]
  simpa only [hwd] using hX.martingale_withDensity_rnDeriv_iff_condRNProcess (ℱ := ℱ) hint'

end FiniteTargetMeasure

end CondRNProcess

end MeasureTheory

/-! ### Nontrivial witnesses on `Bool` -/

namespace ProbabilityTheory

open MeasureTheory

section Witnesses

private noncomputable abbrev villeCoin : Measure Bool :=
  bernoulliMeasure true false ⟨2⁻¹, by constructor <;> norm_num⟩

private def revealFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by
    cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; exact le_rfl]
  le' i := by cases i <;> [exact bot_le; exact le_rfl]

private def villeTightProcess : ℕ → Bool → ℝ
  | 0, _ => 1
  | _ + 1, b => if b then 2 else 0

private lemma martingale_villeTightProcess :
    Martingale villeTightProcess revealFiltration villeCoin := by
  have hadp : StronglyAdapted revealFiltration villeTightProcess := fun n ↦ by
    cases n with
    | zero => exact stronglyMeasurable_const
    | succ _ => exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
  refine martingale_of_setIntegral_eq_succ hadp (fun _ ↦ Integrable.of_finite) fun i s hs ↦ ?_
  cases i with
  | zero =>
    change MeasurableSet[⊥] s at hs
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
    · simp
    · simp only [setIntegral_univ, villeTightProcess]
      rw [integral_const, probReal_univ, one_smul]
      simp only [villeCoin, integral_bernoulliMeasure, smul_eq_mul]
      norm_num
  | succ _ => rfl

/-- Nontrivial sharpness witness for Ville's maximal inequality on `Bool`: there exist a
probability measure `μ` on `Bool`, a filtration `ℱ`, and a nonconstant nonnegative martingale `f`
starting at `1` that attains exact equality `μ.real {b | ∃ n, 2 ≤ f n b} = (∫ b, f 0 b ∂μ) / 2`
at threshold `2`. -/
theorem exists_nontrivial_ville_tight :
    Nontrivial Bool ∧
      ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
        (f : ℕ → Bool → ℝ),
        IsProbabilityMeasure μ ∧
        Supermartingale f ℱ μ ∧
        (∀ n, 0 ≤ᵐ[μ] f n) ∧
        (∫ b, f 0 b ∂μ = 1) ∧
        μ.real {b | ∃ n : ℕ, (2 : ℝ) ≤ f n b} = (∫ b, f 0 b ∂μ) / 2 := by
  have h0 : ∫ b, villeTightProcess 0 b ∂villeCoin = 1 := by simp [villeCoin, villeTightProcess]
  refine ⟨inferInstance, villeCoin, revealFiltration, villeTightProcess, inferInstance,
    martingale_villeTightProcess.supermartingale, ?_, h0, ?_⟩
  · exact fun n ↦ Eventually.of_forall fun b ↦ by
      cases n <;> cases b <;> norm_num [villeTightProcess]
  · have hset : {b : Bool | ∃ n : ℕ, (2 : ℝ) ≤ villeTightProcess n b} = {true} := by
      ext b; cases b
      · simp only [mem_ofPred_eq, mem_singleton_iff, Bool.false_eq_true, iff_false, not_exists]
        intro n; cases n <;> norm_num [villeTightProcess]
      · exact iff_of_true ⟨1, by norm_num [villeTightProcess]⟩ rfl
    have hμ_true : villeCoin.real {true} = 2⁻¹ := by simp [villeCoin]
    rw [hset, hμ_true, h0]; norm_num

/-- Nontrivial singular-defect witness on `Bool`: there exist probability measures `ν` and `μ`
on `Bool` with `¬ (ν ≪ μ)` and a filtration `ℱ` such that `condRNProcess ν μ ℱ 1` is strictly
positive in `μ`-expectation yet strictly below `ν.real Set.univ` due to the singular part
`ν.singularPart μ`. -/
theorem exists_nontrivial_condRNProcess_strict_lt :
    Nontrivial Bool ∧
      ∃ (ν μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)),
        IsProbabilityMeasure ν ∧
        IsProbabilityMeasure μ ∧
        ¬ (ν ≪ μ) ∧
        0 < ∫ b, condRNProcess ν μ ℱ 1 b ∂μ ∧
        ∫ b, condRNProcess ν μ ℱ 1 b ∂μ < ν.real Set.univ := by
  let μ : Measure Bool := Measure.dirac false
  let ν : Measure Bool := villeCoin
  have hν_true_real : ν.real {true} = 2⁻¹ := by
    simp [ν, villeCoin]
  have hnot_ac : ¬ (ν ≪ μ) := fun hac ↦ by
    have hν0 : ν {true} = 0 := hac (by simp [μ])
    have h0 : ν.real {true} = 0 := by simp [measureReal_def, hν0]
    linarith
  have hsing_real : (ν.singularPart μ).real Set.univ = 2⁻¹ := by
    have hdec := Measure.haveLebesgueDecomposition_add ν μ
    have hwd_true : (μ.withDensity (ν.rnDeriv μ)) {true} = 0 :=
      withDensity_absolutelyContinuous μ (ν.rnDeriv μ) (by simp [μ])
    have hsing_false : (ν.singularPart μ) {false} = 0 := by
      obtain ⟨t, _, hst, hμt⟩ := Measure.mutuallySingular_singularPart ν μ
      by_cases hft : false ∈ t
      · exact measure_mono_null (Set.singleton_subset_iff.mpr hft) hst
      · have hμ1 : (1 : ℝ≥0∞) ≤ μ tᶜ := by simp [μ, hft]
        rw [hμt] at hμ1; norm_num at hμ1
    have huniv_eq : (Set.univ : Set Bool) = {true} ∪ {false} := by ext b; cases b <;> simp
    have hν_true : ν {true} = (ν.singularPart μ) {true} + (μ.withDensity (ν.rnDeriv μ)) {true} := by
      conv_lhs => rw [hdec]
      rfl
    rw [hwd_true, add_zero] at hν_true
    have hsing_univ : (ν.singularPart μ) Set.univ = ν {true} := by
      rw [huniv_eq, measure_union (by simp) (measurableSet_singleton false), hsing_false, add_zero,
        ← hν_true]
    rw [measureReal_def, hsing_univ, ← measureReal_def, hν_true_real]
  have hint_eq : ∫ b, condRNProcess ν μ revealFiltration 1 b ∂μ = 2⁻¹ := by
    rw [condRNProcess_def, integral_condExp (revealFiltration.le 1),
      Measure.integral_toReal_rnDeriv', probReal_univ, hsing_real]
    norm_num
  have hν_univ : ν.real Set.univ = 1 := probReal_univ
  exact ⟨inferInstance, ν, μ, revealFiltration, inferInstance, inferInstance, hnot_ac,
    by rw [hint_eq]; norm_num, by rw [hint_eq, hν_univ]; norm_num⟩

end Witnesses

end ProbabilityTheory
