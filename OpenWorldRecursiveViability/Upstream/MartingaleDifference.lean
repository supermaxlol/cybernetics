/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Probability/StochasticApproximation/MartingaleDifference.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import OpenWorldRecursiveViability.Upstream.MartingaleTransformBasic
import OpenWorldRecursiveViability.Upstream.MartingaleTransformIsometry

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.NumberTheory.ZetaValues

/-!
# Martingale-Difference Sequences and Hilbert Pythagorean Identities

Martingale-difference sequences, cumulative martingale sums, and weighted noise partial sums in
real Banach and Hilbert spaces, together with discrete martingale-transform representations,
conditional and unconditional Hilbert-space Pythagorean identities, and nontrivial sharpness
witnesses on the fair-coin probability space over `Bool`.

## Main declarations

* `MeasureTheory.IsMartingaleDifference`, `MeasureTheory.martingaleSum`,
  `MeasureTheory.weightedNoiseSum`, `MeasureTheory.memLp_weightedNoiseSum`: martingale-difference
  sequences, cumulative martingale sums, weighted noise partial sums, and their `L^p` closure.
* `MeasureTheory.IsMartingaleDifference.martingale_martingaleSum`,
  `MeasureTheory.IsMartingaleDifference.smul_adapted`,
  `MeasureTheory.IsMartingaleDifference.smul_adapted_of_bdd`,
  `MeasureTheory.IsMartingaleDifference.smul_deterministic`,
  `MeasureTheory.IsMartingaleDifference.martingale_weightedNoiseSum`,
  `MeasureTheory.weightedNoiseSum_eq_martingaleTransform`: Banach-space martingale properties and
  martingale-transform representation.
* `MeasureTheory.IsMartingaleDifference.integrable_inner_left`,
  `MeasureTheory.IsMartingaleDifference.integrable_inner_right`,
  `MeasureTheory.IsMartingaleDifference.condExp_inner_left_ae_eq_zero`,
  `MeasureTheory.IsMartingaleDifference.condExp_inner_right_ae_eq_zero`,
  `MeasureTheory.IsMartingaleDifference.integral_inner_left_eq_zero`,
  `MeasureTheory.IsMartingaleDifference.integral_inner_right_eq_zero`,
  `MeasureTheory.IsMartingaleDifference.condExp_norm_weightedNoiseSum_succ_sq_ae_eq`,
  `MeasureTheory.IsMartingaleDifference.integral_norm_weightedNoiseSum_sub_sq_eq`,
  `MeasureTheory.IsMartingaleDifference.integral_norm_weightedNoiseSum_sq_eq`,
  `MeasureTheory.IsMartingaleDifference.integral_norm_martingaleSum_sq_eq`: Hilbert-space
  orthogonality and conditional/unconditional Pythagorean identities.
* `MeasureTheory.exists_nontrivial_isMartingaleDifference_bool`,
  `MeasureTheory.exists_not_isMartingaleDifference_harmonic_diverge_bool`,
  `MeasureTheory.exists_isMartingaleDifference_and_not_isMartingaleDifference`: non-vacuity and
  sharpness witnesses on `Bool`.
-/

public section

open Filter Finset Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace MeasureTheory

/-! ### Martingale-difference sequences, cumulative sums, and weighted noise partial sums -/

section Defs

/-- A discrete-time sequence `d : ℕ → Ω → E` in a real normed space `E` is a *martingale-difference
sequence* with respect to `(ℱ, μ)` if each `d n` is strongly `ℱ (n + 1)`-measurable,
`μ`-integrable, and satisfies `μ[d n | ℱ n] =ᵐ[μ] 0`. -/
def IsMartingaleDifference {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ → Ω → E) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) : Prop :=
  (∀ n, StronglyMeasurable[ℱ (n + 1)] (d n)) ∧ (∀ n, Integrable (d n) μ) ∧
    ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0

/-- Characterization of `MeasureTheory.IsMartingaleDifference` as strong `ℱ (n + 1)`-measurability,
`μ`-integrability, and zero conditional expectation given `ℱ n` `μ`-almost everywhere for every
`n : ℕ`. -/
@[simp, grind =] theorem isMartingaleDifference_iff {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} :
    IsMartingaleDifference d ℱ μ ↔
      (∀ n, StronglyMeasurable[ℱ (n + 1)] (d n)) ∧ (∀ n, Integrable (d n) μ) ∧
        ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0 := by rfl

/-- Each term `d n` of a martingale-difference sequence is strongly `ℱ (n + 1)`-measurable. -/
theorem IsMartingaleDifference.stronglyMeasurable_succ {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    (hd : IsMartingaleDifference d ℱ μ) (n : ℕ) : StronglyMeasurable[ℱ (n + 1)] (d n) := hd.1 n

/-- Each term `d n` of a martingale-difference sequence is `μ`-integrable. -/
theorem IsMartingaleDifference.integrable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    (hd : IsMartingaleDifference d ℱ μ) (n : ℕ) : Integrable (d n) μ := hd.2.1 n

/-- Each term `d n` has zero conditional expectation given `ℱ n` almost everywhere. -/
theorem IsMartingaleDifference.condExp_ae_eq_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    (hd : IsMartingaleDifference d ℱ μ) (n : ℕ) : μ[d n | ℱ n] =ᵐ[μ] 0 := hd.2.2 n

/-- The identically zero process is a martingale-difference sequence. -/
theorem isMartingaleDifference_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) :
    IsMartingaleDifference (0 : ℕ → Ω → E) ℱ μ :=
  ⟨fun _ ↦ stronglyMeasurable_zero, fun _ ↦ integrable_zero _ _ _, fun _ ↦ by
    change μ[(0 : Ω → E) | ℱ _] =ᵐ[μ] 0; rw [condExp_zero]⟩

/-- Martingale-difference sequences in a Banach space are closed under pointwise addition. -/
theorem IsMartingaleDifference.add {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {d₁ d₂ : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    (hd₁ : IsMartingaleDifference d₁ ℱ μ) (hd₂ : IsMartingaleDifference d₂ ℱ μ) :
    IsMartingaleDifference (fun n ω ↦ d₁ n ω + d₂ n ω) ℱ μ := by
  refine ⟨fun n ↦ (hd₁.stronglyMeasurable_succ n).add (hd₂.stronglyMeasurable_succ n),
    fun n ↦ (hd₁.integrable n).add (hd₂.integrable n), fun n ↦ ?_⟩
  change μ[d₁ n + d₂ n | ℱ n] =ᵐ[μ] 0
  filter_upwards [condExp_add (hd₁.integrable n) (hd₂.integrable n) (ℱ n),
    hd₁.condExp_ae_eq_zero n, hd₂.condExp_ae_eq_zero n] with ω hadd h1 h2
  simp only [Pi.add_apply, Pi.zero_apply] at hadd h1 h2 ⊢; rw [hadd, h1, h2, add_zero]

/-- Martingale-difference sequences in a Banach space are closed under pointwise negation. -/
theorem IsMartingaleDifference.neg {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {d : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} (hd : IsMartingaleDifference d ℱ μ) :
    IsMartingaleDifference (fun n ω ↦ -d n ω) ℱ μ := by
  refine ⟨fun n ↦ (hd.stronglyMeasurable_succ n).neg, fun n ↦ (hd.integrable n).neg, fun n ↦ ?_⟩
  change μ[-d n | ℱ n] =ᵐ[μ] 0
  filter_upwards [condExp_neg (d n) (ℱ n), hd.condExp_ae_eq_zero n] with ω hneg h0
  simp only [Pi.neg_apply, Pi.zero_apply] at hneg h0 ⊢; rw [hneg, h0, neg_zero]

/-- Martingale-difference sequences in a Banach space are closed under constant real scalar
multiplication. -/
theorem IsMartingaleDifference.const_smul {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {d : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    (hd : IsMartingaleDifference d ℱ μ) (c : ℝ) :
    IsMartingaleDifference (fun n ω ↦ c • d n ω) ℱ μ := by
  refine ⟨fun n ↦ (hd.stronglyMeasurable_succ n).const_smul c,
    fun n ↦ (hd.integrable n).smul c, fun n ↦ ?_⟩
  change μ[c • d n | ℱ n] =ᵐ[μ] 0
  filter_upwards [condExp_smul c (d n) (ℱ n), hd.condExp_ae_eq_zero n] with ω hsm h0
  simp only [Pi.smul_apply, Pi.zero_apply] at hsm h0 ⊢; rw [hsm, h0, smul_zero]

/-- The one-step increments `M (n + 1) - M n` of any Banach-valued martingale `M` on a `σ`-finite
filtration form a martingale-difference sequence. -/
theorem Martingale.isMartingaleDifference_sub {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {M : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [SigmaFiniteFiltration μ ℱ]
    (hM : Martingale M ℱ μ) : IsMartingaleDifference (fun n ω ↦ M (n + 1) ω - M n ω) ℱ μ := by
  refine ⟨fun n ↦ (hM.stronglyMeasurable (n + 1)).sub
      ((hM.stronglyMeasurable n).mono (ℱ.mono (Nat.le_succ n))),
    fun n ↦ (hM.integrable (n + 1)).sub (hM.integrable n), fun n ↦ ?_⟩
  change μ[M (n + 1) - M n | ℱ n] =ᵐ[μ] 0
  filter_upwards [condExp_sub (hM.integrable (n + 1)) (hM.integrable n) (ℱ n),
    hM.condExp_ae_eq (Nat.le_succ n),
    (condExp_of_stronglyMeasurable (ℱ.le n) (hM.stronglyMeasurable n)
      (hM.integrable n)).eventuallyEq] with ω hsub h1 h2
  simp only [Pi.sub_apply, Pi.zero_apply] at hsub h1 h2 ⊢; rw [hsub, h1, h2, sub_self]

/-- The cumulative martingale sum `M^d_n(ω) = ∑ k ∈ Finset.range n, d k ω` of `d : ℕ → Ω → E`. -/
def martingaleSum {Ω E : Type*} [AddCommMonoid E] (d : ℕ → Ω → E) (n : ℕ) (ω : Ω) : E :=
  ∑ k ∈ Finset.range n, d k ω

/-- Definitional expansion of `MeasureTheory.martingaleSum` as the finite sum over
`Finset.range n`. -/
theorem martingaleSum_def {Ω E : Type*} [AddCommMonoid E] (d : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    martingaleSum d n ω = ∑ k ∈ Finset.range n, d k ω := by rfl

/-- At index `0`, the cumulative martingale sum `MeasureTheory.martingaleSum` is `0`. -/
@[simp, grind =] theorem martingaleSum_zero {Ω E : Type*} [AddCommMonoid E]
    (d : ℕ → Ω → E) (ω : Ω) : martingaleSum d 0 ω = 0 := by simp [martingaleSum_def]

/-- One-step recurrence for `MeasureTheory.martingaleSum`:
`martingaleSum d (n + 1) ω = martingaleSum d n ω + d n ω`. -/
@[simp, grind =] theorem martingaleSum_succ {Ω E : Type*} [AddCommMonoid E]
    (d : ℕ → Ω → E) (n : ℕ) (ω : Ω) : martingaleSum d (n + 1) ω = martingaleSum d n ω + d n ω := by
  rw [martingaleSum_def, Finset.sum_range_succ, ← martingaleSum_def]

/-- Increment decomposition of `MeasureTheory.martingaleSum` over `[m, n)`. -/
theorem martingaleSum_sub_of_le {Ω E : Type*} [AddCommGroup E] (d : ℕ → Ω → E)
    {m n : ℕ} (hmn : m ≤ n) (ω : Ω) :
    martingaleSum d n ω - martingaleSum d m ω = ∑ k ∈ Finset.Ico m n, d k ω := by
  rw [martingaleSum_def, martingaleSum_def, ← Finset.sum_range_add_sum_Ico (fun k ↦ d k ω) hmn,
    add_sub_cancel_left]

/-- The weighted noise partial sum `S^{w, d}_n(ω) = ∑ k ∈ Finset.range n, w k ω • d k ω`. -/
def weightedNoiseSum {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (w : ℕ → Ω → ℝ) (d : ℕ → Ω → E) (n : ℕ) (ω : Ω) : E := ∑ k ∈ Finset.range n, w k ω • d k ω

/-- Definitional expansion of `MeasureTheory.weightedNoiseSum` as the weighted finite sum over
`Finset.range n`. -/
theorem weightedNoiseSum_def {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (w : ℕ → Ω → ℝ) (d : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    weightedNoiseSum w d n ω = ∑ k ∈ Finset.range n, w k ω • d k ω := by rfl

/-- At index `0`, the weighted noise partial sum `MeasureTheory.weightedNoiseSum` is `0`. -/
@[simp, grind =] theorem weightedNoiseSum_zero {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (w : ℕ → Ω → ℝ) (d : ℕ → Ω → E) (ω : Ω) : weightedNoiseSum w d 0 ω = 0 := by
  simp [weightedNoiseSum_def]

/-- One-step recurrence for `MeasureTheory.weightedNoiseSum`:
`weightedNoiseSum w d (n + 1) ω = weightedNoiseSum w d n ω + w n ω • d n ω`. -/
@[simp, grind =] theorem weightedNoiseSum_succ {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (w : ℕ → Ω → ℝ) (d : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    weightedNoiseSum w d (n + 1) ω = weightedNoiseSum w d n ω + w n ω • d n ω := by
  rw [weightedNoiseSum_def, Finset.sum_range_succ, ← weightedNoiseSum_def]

/-- Increment decomposition of `MeasureTheory.weightedNoiseSum` over `[m, n)`. -/
theorem weightedNoiseSum_sub_of_le {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : ℕ → Ω → ℝ) (d : ℕ → Ω → E) {m n : ℕ} (hmn : m ≤ n) (ω : Ω) :
    weightedNoiseSum w d n ω - weightedNoiseSum w d m ω =
      ∑ k ∈ Finset.Ico m n, w k ω • d k ω := by
  rw [weightedNoiseSum_def, weightedNoiseSum_def,
    ← Finset.sum_range_add_sum_Ico (fun k ↦ w k ω • d k ω) hmn, add_sub_cancel_left]

/-- With unit weights `fun _ _ ↦ (1 : ℝ)`, `MeasureTheory.weightedNoiseSum` reduces to
`MeasureTheory.martingaleSum`. -/
@[simp, grind =] theorem weightedNoiseSum_const_one {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (d : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    weightedNoiseSum (fun _ _ ↦ (1 : ℝ)) d n ω = martingaleSum d n ω := by
  simp [weightedNoiseSum_def, martingaleSum_def]

/-- Exact pathwise identification of `MeasureTheory.weightedNoiseSum` with the discrete martingale
transform of `MeasureTheory.martingaleSum` by the shifted multiplier `H_0 = 0`, `H_{k+1} = w_k`. -/
theorem weightedNoiseSum_eq_martingaleTransform {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : ℕ → Ω → ℝ) (d : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    weightedNoiseSum w d n ω =
      martingaleTransform (Nat.rec 0 fun k _ ↦ w k) (martingaleSum d) n ω := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [weightedNoiseSum_succ, martingaleTransform_succ, ih, martingaleSum_succ,
      add_sub_cancel_left]

/-- If every weighted increment `ω ↦ w k ω • d k ω` belongs to `L^p(μ; E)`, then every partial sum
`weightedNoiseSum w d n` belongs to `L^p(μ; E)`. -/
theorem memLp_weightedNoiseSum {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {p : ℝ≥0∞}
    {w : ℕ → Ω → ℝ} {d : ℕ → Ω → E}
    (hw_Lp : ∀ k, MemLp (fun ω ↦ w k ω • d k ω) p μ) (n : ℕ) :
    MemLp (weightedNoiseSum w d n) p μ :=
  memLp_finsetSum (Finset.range n) fun k _ ↦ hw_Lp k

end Defs

/-! ### Banach-space martingale structure and Hilbert Pythagorean identities -/

section BanachMartingaleHelpers

private lemma martingaleSum_eq_sum_fn {Ω E : Type*} [AddCommMonoid E] (d : ℕ → Ω → E) (n : ℕ) :
    martingaleSum d n = ∑ k ∈ Finset.range n, d k := by
  ext ω; simp only [martingaleSum_def, Finset.sum_apply]

private lemma weightedNoiseSum_eq_martingaleSum {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (w : ℕ → Ω → ℝ) (d : ℕ → Ω → E) :
    weightedNoiseSum w d = martingaleSum (fun k ω ↦ w k ω • d k ω) := by ext n ω; rfl

end BanachMartingaleHelpers

section BanachMartingale

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}

/-- The cumulative sum `MeasureTheory.martingaleSum d` of a Banach-valued martingale-difference
sequence `d` on a `σ`-finite filtration is a martingale. -/
theorem IsMartingaleDifference.martingale_martingaleSum [SigmaFiniteFiltration μ ℱ]
    {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ) : Martingale (martingaleSum d) ℱ μ := by
  have hadp : StronglyAdapted ℱ (martingaleSum d) := fun n ↦ by
    rw [martingaleSum_eq_sum_fn]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      (hd.stronglyMeasurable_succ k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
  have hint : ∀ n, Integrable (martingaleSum d n) μ := fun n ↦ by
    rw [martingaleSum_eq_sum_fn]; exact integrable_finsetSum' _ fun k _ ↦ hd.integrable k
  refine ⟨hadp, fun s t hst ↦ ?_⟩
  induction t, hst using Nat.le_induction with
  | base => exact (condExp_of_stronglyMeasurable (ℱ.le s) (hadp s) (hint s)).eventuallyEq
  | succ k hsk ih =>
    have hfn : martingaleSum d (k + 1) = martingaleSum d k + d k := funext (martingaleSum_succ d k)
    rw [hfn]
    have htower : μ[d k | ℱ s] =ᵐ[μ] 0 :=
      (ℱ.condExp_condExp (d k) hsk).symm.trans
        ((condExp_congr_ae (hd.condExp_ae_eq_zero k)).trans (by simp only [condExp_zero]; rfl))
    filter_upwards [condExp_add (hint k) (hd.integrable k) (ℱ s), ih, htower] with ω ha h1 h2
    simp only [Pi.add_apply, Pi.zero_apply] at ha h1 h2 ⊢; rw [ha, h1, h2, add_zero]

/-- Multiplying a Banach-valued martingale-difference sequence `d` by a strongly adapted scalar
weight process `w` with integrable `w_k • d_k` preserves `MeasureTheory.IsMartingaleDifference`. -/
theorem IsMartingaleDifference.smul_adapted
    {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ) {w : ℕ → Ω → ℝ} (hw : StronglyAdapted ℱ w)
    (hint : ∀ k, Integrable (fun ω ↦ w k ω • d k ω) μ) :
    IsMartingaleDifference (fun k ω ↦ w k ω • d k ω) ℱ μ := by
  refine ⟨fun k ↦ ((hw k).mono (ℱ.mono (Nat.le_succ k))).smul (hd.stronglyMeasurable_succ k),
    hint, fun k ↦ ?_⟩
  have hpull : μ[fun ω ↦ w k ω • d k ω | ℱ k] =ᵐ[μ] w k • μ[d k | ℱ k] :=
    condExp_smul_of_aestronglyMeasurable_left (hw k).aestronglyMeasurable (hint k) (hd.integrable k)
  filter_upwards [hpull, hd.condExp_ae_eq_zero k] with ω hp hz
  rw [Pi.zero_apply, hp, Pi.smul_apply', hz, Pi.zero_apply, smul_zero]

/-- Specialization of `MeasureTheory.IsMartingaleDifference.smul_adapted` to pointwise bounded
strongly adapted weights: if `∀ k, ∃ C, ∀ ω, |w k ω| ≤ C`, no separate integrability hypothesis is
needed. -/
theorem IsMartingaleDifference.smul_adapted_of_bdd
    {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ) {w : ℕ → Ω → ℝ} (hw : StronglyAdapted ℱ w)
    (hbdd : ∀ k, ∃ C : ℝ, ∀ ω, |w k ω| ≤ C) :
    IsMartingaleDifference (fun k ω ↦ w k ω • d k ω) ℱ μ := by
  refine hd.smul_adapted hw fun k ↦ ?_
  obtain ⟨C, hC⟩ := hbdd k
  exact (hd.integrable k).bdd_smul C ((hw k).mono (ℱ.le k)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hC ω)

/-- Multiplying a Banach-valued martingale-difference sequence `d` by any deterministic real weight
sequence `w : ℕ → ℝ` preserves `MeasureTheory.IsMartingaleDifference`. -/
theorem IsMartingaleDifference.smul_deterministic
    {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ) (w : ℕ → ℝ) :
    IsMartingaleDifference (fun k ω ↦ w k • d k ω) ℱ μ := by
  refine ⟨fun k ↦ (hd.stronglyMeasurable_succ k).const_smul (w k),
    fun k ↦ (hd.integrable k).smul (w k), fun k ↦ ?_⟩
  change μ[w k • d k | ℱ k] =ᵐ[μ] 0
  filter_upwards [condExp_smul (w k) (d k) (ℱ k), hd.condExp_ae_eq_zero k] with ω hsm h0
  simp only [Pi.smul_apply, Pi.zero_apply] at hsm h0 ⊢; rw [hsm, h0, smul_zero]

/-- When `d` is a Banach-valued martingale-difference sequence on a `σ`-finite filtration and `w`
is strongly adapted with integrable weighted terms `w_k • d_k`, `MeasureTheory.weightedNoiseSum w d`
is a martingale. -/
theorem IsMartingaleDifference.martingale_weightedNoiseSum [SigmaFiniteFiltration μ ℱ]
    {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ) {w : ℕ → Ω → ℝ} (hw : StronglyAdapted ℱ w)
    (hint : ∀ k, Integrable (fun ω ↦ w k ω • d k ω) μ) : Martingale (weightedNoiseSum w d) ℱ μ := by
  rw [weightedNoiseSum_eq_martingaleSum]; exact (hd.smul_adapted hw hint).martingale_martingaleSum

end BanachMartingale

section HilbertPythagoreanHelpers

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}

/-- Cauchy–Schwarz integrability of `ω ↦ ⟪X ω, d n ω⟫_ℝ` for `X, d n ∈ L^2(μ; E)`. -/
theorem IsMartingaleDifference.integrable_inner_left
    {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ)
    {X : Ω → E} {n : ℕ} (hX_L2 : MemLp X 2 μ) (hd_L2 : MemLp (d n) 2 μ) :
    Integrable (fun ω ↦ ⟪X ω, d n ω⟫_ℝ) μ := by
  have hd_eq := (hd.integrable n).aestronglyMeasurable.ae_eq_mk
  exact memLp_one_iff_integrable.mp
    ((innerSL ℝ).memLp_of_bilin 1 hX_L2 ((hd_L2.ae_eq hd_eq).ae_eq hd_eq.symm))

/-- Cauchy–Schwarz integrability of `ω ↦ ⟪d n ω, X ω⟫_ℝ` for `d n, X ∈ L^2(μ; E)`. -/
theorem IsMartingaleDifference.integrable_inner_right
    {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ)
    {X : Ω → E} {n : ℕ} (hd_L2 : MemLp (d n) 2 μ) (hX_L2 : MemLp X 2 μ) :
    Integrable (fun ω ↦ ⟪d n ω, X ω⟫_ℝ) μ := by
  simpa only [real_inner_comm] using hd.integrable_inner_left hX_L2 hd_L2

private lemma stronglyMeasurable_weightedNoiseSum {d : ℕ → Ω → E}
    (hd : IsMartingaleDifference d ℱ μ) {w : ℕ → Ω → ℝ} (hw : StronglyAdapted ℱ w) (n : ℕ) :
    StronglyMeasurable[ℱ n] (weightedNoiseSum w d n) := by
  rw [show weightedNoiseSum w d n = ∑ k ∈ Finset.range n, fun ω ↦ w k ω • d k ω by
    ext ω; simp only [weightedNoiseSum_def, Finset.sum_apply]]
  refine Finset.stronglyMeasurable_sum _ fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  exact ((hw k).mono (ℱ.mono hk.le)).smul
    ((hd.stronglyMeasurable_succ k).mono (ℱ.mono (Nat.succ_le_of_lt hk)))

end HilbertPythagoreanHelpers

section HilbertPythagorean

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}

/-- Conditional orthogonality of an `ℱ n`-measurable `L^2` random vector `X` against a
square-integrable martingale difference `d n`: `μ[⟪X, d n⟫_ℝ | ℱ n] =ᵐ[μ] 0`. -/
theorem IsMartingaleDifference.condExp_inner_left_ae_eq_zero
    {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ) {X : Ω → E} {n : ℕ}
    (hX_meas : StronglyMeasurable[ℱ n] X) (hX_L2 : MemLp X 2 μ) (hd_L2 : MemLp (d n) 2 μ) :
    μ[fun ω ↦ ⟪X ω, d n ω⟫_ℝ | ℱ n] =ᵐ[μ] 0 := by
  have hpull : μ[fun ω ↦ ⟪X ω, d n ω⟫_ℝ | ℱ n] =ᵐ[μ] fun ω ↦ ⟪X ω, μ[d n | ℱ n] ω⟫_ℝ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hX_meas
      (hd.integrable_inner_left hX_L2 hd_L2) (hd.integrable n)
  filter_upwards [hpull, hd.condExp_ae_eq_zero n] with ω hp hz
  rw [Pi.zero_apply, hp, hz, Pi.zero_apply, inner_zero_right]

/-- Symmetric conditional orthogonality `μ[⟪d n, X⟫_ℝ | ℱ n] =ᵐ[μ] 0` for strongly
`ℱ n`-measurable `X ∈ L^2(μ; E)`. -/
theorem IsMartingaleDifference.condExp_inner_right_ae_eq_zero
    {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ) {X : Ω → E} {n : ℕ}
    (hX_meas : StronglyMeasurable[ℱ n] X) (hd_L2 : MemLp (d n) 2 μ) (hX_L2 : MemLp X 2 μ) :
    μ[fun ω ↦ ⟪d n ω, X ω⟫_ℝ | ℱ n] =ᵐ[μ] 0 := by
  rw [show (fun ω ↦ ⟪d n ω, X ω⟫_ℝ) = fun ω ↦ ⟪X ω, d n ω⟫_ℝ from
    funext fun ω ↦ real_inner_comm (X ω) (d n ω)]
  exact hd.condExp_inner_left_ae_eq_zero hX_meas hX_L2 hd_L2

/-- Unconditional $L^2$ orthogonality `∫ ω, ⟪X ω, d n ω⟫_ℝ ∂μ = 0` for strongly `ℱ n`-measurable
`X ∈ L^2(μ; E)` and martingale difference `d n ∈ L^2(μ; E)`. -/
theorem IsMartingaleDifference.integral_inner_left_eq_zero [SigmaFiniteFiltration μ ℱ]
    {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ) {X : Ω → E} {n : ℕ}
    (hX_meas : StronglyMeasurable[ℱ n] X) (hX_L2 : MemLp X 2 μ) (hd_L2 : MemLp (d n) 2 μ) :
    ∫ ω, ⟪X ω, d n ω⟫_ℝ ∂μ = 0 := by
  rw [← integral_condExp (ℱ.le n),
    integral_congr_ae (hd.condExp_inner_left_ae_eq_zero hX_meas hX_L2 hd_L2)]
  simp only [Pi.zero_apply, integral_zero]

/-- Symmetric unconditional $L^2$ orthogonality `∫ ω, ⟪d n ω, X ω⟫_ℝ ∂μ = 0` for strongly
`ℱ n`-measurable `X ∈ L^2(μ; E)`. -/
theorem IsMartingaleDifference.integral_inner_right_eq_zero [SigmaFiniteFiltration μ ℱ]
    {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ) {X : Ω → E} {n : ℕ}
    (hX_meas : StronglyMeasurable[ℱ n] X) (hd_L2 : MemLp (d n) 2 μ) (hX_L2 : MemLp X 2 μ) :
    ∫ ω, ⟪d n ω, X ω⟫_ℝ ∂μ = 0 := by
  simpa only [real_inner_comm] using hd.integral_inner_left_eq_zero hX_meas hX_L2 hd_L2

private lemma condExp_inner_weighted_ae_eq_zero [SigmaFiniteFiltration μ ℱ]
    {w : ℕ → Ω → ℝ} {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ) (hw : StronglyAdapted ℱ w)
    (hw_L2 : ∀ k, MemLp (fun ω ↦ w k ω • d k ω) 2 μ)
    {U : Ω → E} {k : ℕ} (hU_meas : StronglyMeasurable[ℱ k] U) (hU_L2 : MemLp U 2 μ) :
    μ[fun ω ↦ ⟪U ω, w k ω • d k ω⟫_ℝ | ℱ k] =ᵐ[μ] 0 := by
  obtain ⟨sets, sets_prop, h_univ⟩ := (hw k).exists_spanning_measurableSet_norm_le (ℱ.le k) μ
  simp_rw [forall_and] at sets_prop
  obtain ⟨h_meas, h_finite, _⟩ := sets_prop
  have hfg : Integrable (fun ω ↦ ⟪U ω, w k ω • d k ω⟫_ℝ) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hU_L2 (hw_L2 k))
  suffices ∀ m, ∀ᵐ ω ∂μ, ω ∈ sets m →
      μ[fun ω' ↦ ⟪U ω', w k ω' • d k ω'⟫_ℝ | ℱ k] ω = 0 by
    filter_upwards [ae_all_iff.mpr this] with ω hω
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (h_univ.symm ▸ Set.mem_univ ω)
    exact hω m hm
  intro m
  refine ae_imp_of_ae_restrict ?_
  have : IsFiniteMeasure (μ.restrict (sets m)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact h_finite m⟩
  have hwL1_m : Integrable (fun ω ↦ w k ω • d k ω) (μ.restrict (sets m)) :=
    ((hw_L2 k).restrict (sets m)).integrable one_le_two
  filter_upwards [condExp_restrict_ae_eq_restrict (ℱ.le k) (h_meas m) hfg,
    condExp_bilin_of_stronglyMeasurable_left (μ := μ.restrict (sets m)) (m := ℱ k) (innerSL ℝ)
      hU_meas hfg.integrableOn hwL1_m,
    condExp_smul_of_aestronglyMeasurable_left (μ := μ.restrict (sets m)) (m := ℱ k)
      (hw k).aestronglyMeasurable hwL1_m (hd.integrable k).integrableOn,
    condExp_restrict_ae_eq_restrict (ℱ.le k) (h_meas m) (hd.integrable k),
    ae_restrict_of_ae (hd.condExp_ae_eq_zero k)] with ω hrf hp1 hp2 hri hz
  rw [← hrf]
  change (μ.restrict (sets m))[fun ω' ↦ (innerSL ℝ) (U ω') (w k ω' • d k ω') | ℱ k] ω = 0
  rw [hp1]
  change ((innerSL ℝ) (U ω)) ((μ.restrict (sets m))[w k • d k | ℱ k] ω) = 0
  rw [hp2, Pi.smul_apply', hri, hz, Pi.zero_apply, smul_zero]; exact inner_zero_right (U ω)

/-- Conditional Pythagorean identity for weighted martingale-difference partial sums in a complete
real inner product space on a `σ`-finite filtration:
`μ[‖S^{w, d}_{n+1}‖^2 | ℱ n] =ᵐ[μ] ‖S^{w, d}_n‖^2 + w_n^2 * μ[‖d_n‖^2 | ℱ n]`. -/
theorem IsMartingaleDifference.condExp_norm_weightedNoiseSum_succ_sq_ae_eq
    [SigmaFiniteFiltration μ ℱ] {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ)
    (hd_L2 : ∀ k, MemLp (d k) 2 μ) {w : ℕ → Ω → ℝ} (hw : StronglyAdapted ℱ w)
    (hw_L2 : ∀ k, MemLp (fun ω ↦ w k ω • d k ω) 2 μ) (n : ℕ) :
    μ[fun ω ↦ ‖weightedNoiseSum w d (n + 1) ω‖ ^ 2 | ℱ n] =ᵐ[μ]
      fun ω ↦ ‖weightedNoiseSum w d n ω‖ ^ 2 +
        w n ω ^ 2 * μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω := by
  have hSn_meas := stronglyMeasurable_weightedNoiseSum hd hw n
  have hSn_L2 := memLp_weightedNoiseSum hw_L2 n
  have hSn_sq : Integrable (fun ω ↦ ‖weightedNoiseSum w d n ω‖ ^ 2) μ :=
    hSn_L2.integrable_norm_pow (by norm_num)
  have hwn_sq : Integrable (fun ω ↦ ‖w n ω • d n ω‖ ^ 2) μ :=
    (hw_L2 n).integrable_norm_pow (by norm_num)
  have h2inner : Integrable (fun ω ↦ 2 * ⟪weightedNoiseSum w d n ω, w n ω • d n ω⟫_ℝ) μ :=
    (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hSn_L2 (hw_L2 n))).const_mul 2
  have hcond_sum : μ[fun ω ↦ ‖weightedNoiseSum w d (n + 1) ω‖ ^ 2 | ℱ n] =ᵐ[μ]
      (μ[fun ω ↦ ‖weightedNoiseSum w d n ω‖ ^ 2 | ℱ n] +
        μ[fun ω ↦ 2 * ⟪weightedNoiseSum w d n ω, w n ω • d n ω⟫_ℝ | ℱ n]) +
        μ[fun ω ↦ ‖w n ω • d n ω‖ ^ 2 | ℱ n] := by
    rw [show (fun ω ↦ ‖weightedNoiseSum w d (n + 1) ω‖ ^ 2) =
      ((fun ω ↦ ‖weightedNoiseSum w d n ω‖ ^ 2) +
        fun ω ↦ 2 * ⟪weightedNoiseSum w d n ω, w n ω • d n ω⟫_ℝ) +
        fun ω ↦ ‖w n ω • d n ω‖ ^ 2 by ext; simp [weightedNoiseSum_succ, norm_add_sq_real]]
    exact (condExp_add (hSn_sq.add h2inner) hwn_sq (ℱ n)).trans
      ((condExp_add hSn_sq h2inner (ℱ n)).add EventuallyEq.rfl)
  have hcond_Sn : μ[fun ω ↦ ‖weightedNoiseSum w d n ω‖ ^ 2 | ℱ n] =
      fun ω ↦ ‖weightedNoiseSum w d n ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le n) (hSn_meas.norm.pow 2) hSn_sq
  have hcond_cross :
      μ[fun ω ↦ 2 * ⟪weightedNoiseSum w d n ω, w n ω • d n ω⟫_ℝ | ℱ n] =ᵐ[μ] 0 := by
    rw [show (fun ω ↦ 2 * ⟪weightedNoiseSum w d n ω, w n ω • d n ω⟫_ℝ) =
      (2 : ℝ) • fun ω ↦ ⟪weightedNoiseSum w d n ω, w n ω • d n ω⟫_ℝ by ext; simp [smul_eq_mul]]
    filter_upwards [condExp_smul (2 : ℝ)
        (fun ω ↦ ⟪weightedNoiseSum w d n ω, w n ω • d n ω⟫_ℝ) (ℱ n),
      condExp_inner_weighted_ae_eq_zero hd hw hw_L2 hSn_meas hSn_L2] with ω h1 h2
    simp only [Pi.smul_apply, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, smul_zero]
  have hnorm_pt : (fun ω ↦ ‖w n ω • d n ω‖ ^ 2) = (fun ω ↦ w n ω ^ 2) * fun ω ↦ ‖d n ω‖ ^ 2 := by
    ext ω; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Pi.mul_apply]
  have hcond_inc : μ[fun ω ↦ ‖w n ω • d n ω‖ ^ 2 | ℱ n] =ᵐ[μ]
      (fun ω ↦ w n ω ^ 2) * μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] := by
    have hprod_int : Integrable ((fun ω ↦ w n ω ^ 2) * fun ω ↦ ‖d n ω‖ ^ 2) μ := hnorm_pt ▸ hwn_sq
    rw [hnorm_pt]
    exact condExp_mul_of_stronglyMeasurable_left ((hw n).pow 2) hprod_int
      ((hd_L2 n).integrable_norm_pow (by norm_num))
  filter_upwards [hcond_sum, hcond_cross, hcond_inc] with ω hs hc hi
  rw [hcond_Sn] at hs; simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply] at hs hc hi; linarith

/-- Unconditional Hilbert-space Pythagorean identity for increments of
`MeasureTheory.weightedNoiseSum` over `m ≤ n`:
`∫ ω, ‖S^{w, d}_n ω - S^{w, d}_m ω‖^2 ∂μ = ∑ k ∈ Finset.Ico m n, ∫ ω, w_k(ω)^2 * ‖d_k(ω)‖^2 ∂μ`. -/
theorem IsMartingaleDifference.integral_norm_weightedNoiseSum_sub_sq_eq
    [SigmaFiniteFiltration μ ℱ] {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ)
    {w : ℕ → Ω → ℝ} (hw : StronglyAdapted ℱ w)
    (hw_L2 : ∀ k, MemLp (fun ω ↦ w k ω • d k ω) 2 μ) {m n : ℕ} (hmn : m ≤ n) :
    ∫ ω, ‖weightedNoiseSum w d n ω - weightedNoiseSum w d m ω‖ ^ 2 ∂μ =
      ∑ k ∈ Finset.Ico m n, ∫ ω, w k ω ^ 2 * ‖d k ω‖ ^ 2 ∂μ := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    let D : Ω → E := fun ω ↦ weightedNoiseSum w d k ω - weightedNoiseSum w d m ω
    have hD_meas : StronglyMeasurable[ℱ k] D :=
      (stronglyMeasurable_weightedNoiseSum hd hw k).sub
        ((stronglyMeasurable_weightedNoiseSum hd hw m).mono (ℱ.mono hmk))
    have hD_L2 := (memLp_weightedNoiseSum hw_L2 k).sub (memLp_weightedNoiseSum hw_L2 m)
    have hD_sq : Integrable (fun ω ↦ ‖D ω‖ ^ 2) μ := hD_L2.integrable_norm_pow (by norm_num)
    have hwk_sq : Integrable (fun ω ↦ ‖w k ω • d k ω‖ ^ 2) μ :=
      (hw_L2 k).integrable_norm_pow (by norm_num)
    have h2inner : Integrable (fun ω ↦ 2 * ⟪D ω, w k ω • d k ω⟫_ℝ) μ :=
      (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hD_L2 (hw_L2 k))).const_mul 2
    have hcross : ∫ ω, ⟪D ω, w k ω • d k ω⟫_ℝ ∂μ = 0 := by
      rw [← integral_condExp (ℱ.le k),
        integral_congr_ae (condExp_inner_weighted_ae_eq_zero hd hw hw_L2 hD_meas hD_L2)]
      simp only [Pi.zero_apply, integral_zero]
    have hpt : ∀ ω, ‖weightedNoiseSum w d (k + 1) ω - weightedNoiseSum w d m ω‖ ^ 2 =
        (‖D ω‖ ^ 2 + 2 * ⟪D ω, w k ω • d k ω⟫_ℝ) + ‖w k ω • d k ω‖ ^ 2 := fun ω ↦ by
      have hsplit : weightedNoiseSum w d (k + 1) ω - weightedNoiseSum w d m ω =
          D ω + w k ω • d k ω := by dsimp only [D]; rw [weightedNoiseSum_succ]; abel
      rw [hsplit, norm_add_sq_real]
    simp_rw [hpt]
    rw [integral_add (f := fun ω ↦ ‖D ω‖ ^ 2 + 2 * ⟪D ω, w k ω • d k ω⟫_ℝ)
        (hD_sq.add h2inner) hwk_sq,
      integral_add (f := fun ω ↦ ‖D ω‖ ^ 2) hD_sq h2inner,
      integral_const_mul, hcross, mul_zero, add_zero, ih, Finset.sum_Ico_succ_top hmk]
    simp_rw [show ∀ ω, ‖w k ω • d k ω‖ ^ 2 = w k ω ^ 2 * ‖d k ω‖ ^ 2 from fun ω ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]]

/-- Unconditional Hilbert-space Pythagorean identity for `MeasureTheory.weightedNoiseSum` from
`m = 0`: `∫ ω, ‖S^{w, d}_n ω‖^2 ∂μ = ∑ k ∈ Finset.range n, ∫ ω, w_k(ω)^2 * ‖d_k(ω)‖^2 ∂μ`. -/
theorem IsMartingaleDifference.integral_norm_weightedNoiseSum_sq_eq
    [SigmaFiniteFiltration μ ℱ] {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ)
    {w : ℕ → Ω → ℝ} (hw : StronglyAdapted ℱ w)
    (hw_L2 : ∀ k, MemLp (fun ω ↦ w k ω • d k ω) 2 μ) (n : ℕ) :
    ∫ ω, ‖weightedNoiseSum w d n ω‖ ^ 2 ∂μ =
      ∑ k ∈ Finset.range n, ∫ ω, w k ω ^ 2 * ‖d k ω‖ ^ 2 ∂μ := by
  simpa only [weightedNoiseSum_zero, sub_zero, Nat.Ico_zero_eq_range] using
    hd.integral_norm_weightedNoiseSum_sub_sq_eq hw hw_L2 (Nat.zero_le n)

/-- Unconditional Hilbert-space Pythagorean identity for `MeasureTheory.martingaleSum d`:
`∫ ω, ‖M^d_n ω‖^2 ∂μ = ∑ k ∈ Finset.range n, ∫ ω, ‖d_k(ω)‖^2 ∂μ`. -/
theorem IsMartingaleDifference.integral_norm_martingaleSum_sq_eq
    [SigmaFiniteFiltration μ ℱ] {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ)
    (hd_L2 : ∀ k, MemLp (d k) 2 μ) (n : ℕ) :
    ∫ ω, ‖martingaleSum d n ω‖ ^ 2 ∂μ = ∑ k ∈ Finset.range n, ∫ ω, ‖d k ω‖ ^ 2 ∂μ := by
  have hw_L2 : ∀ k, MemLp (fun ω ↦ (1 : ℝ) • d k ω) 2 μ :=
    fun k ↦ by simpa only [one_smul] using hd_L2 k
  simpa only [weightedNoiseSum_const_one, one_pow, one_mul] using
    hd.integral_norm_weightedNoiseSum_sq_eq (fun _ ↦ stronglyMeasurable_const) hw_L2 n

end HilbertPythagorean

/-! ### Nontrivial witnesses and counterexamples on the fair-coin space over `Bool` -/

section Witnesses

private noncomputable def saFairCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private noncomputable def saFairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_saFairCoinMeasure : IsProbabilityMeasure saFairCoinMeasure where
  measure_univ := by
    simp only [saFairCoinMeasure, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_saFairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂saFairCoinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [saFairCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]

private def rademacherDiff : ℕ → Bool → ℝ
  | 0, false => -1
  | 0, true => 1
  | _ + 1, _ => 0

private lemma isMartingaleDifference_rademacherDiff :
    IsMartingaleDifference rademacherDiff saFairCoinFiltration saFairCoinMeasure := by
  let : IsProbabilityMeasure saFairCoinMeasure := isProbabilityMeasure_saFairCoinMeasure
  refine ⟨fun _ ↦ (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable,
    fun _ ↦ Integrable.of_finite, fun n ↦ ?_⟩
  · cases n with
    | zero =>
      change saFairCoinMeasure[rademacherDiff 0 | ⊥] =ᵐ[saFairCoinMeasure] 0
      rw [condExp_bot]
      exact ae_of_all _ fun _ ↦ by
        rw [integral_saFairCoinMeasure]; simp only [rademacherDiff, Pi.zero_apply]; norm_num
    | succ k => rw [show rademacherDiff (k + 1) = 0 by ext; rfl, condExp_zero]

private lemma not_isMartingaleDifference_const_one :
    ¬ IsMartingaleDifference (fun _ _ ↦ (1 : ℝ)) saFairCoinFiltration saFairCoinMeasure := by
  let : IsProbabilityMeasure saFairCoinMeasure := isProbabilityMeasure_saFairCoinMeasure
  intro hmd
  have h0 := hmd.condExp_ae_eq_zero 0
  rw [condExp_const (saFairCoinFiltration.le 0) (1 : ℝ)] at h0
  have hint1 : ∫ _b, (1 : ℝ) ∂saFairCoinMeasure = ∫ _b, (0 : ℝ) ∂saFairCoinMeasure :=
    integral_congr_ae h0
  rw [integral_saFairCoinMeasure, integral_zero] at hint1; norm_num at hint1

/-- Non-vacuity witness on the nontrivial fair-coin probability space over `Bool`: the Rademacher
step `d_0(false) = -1`, `d_0(true) = 1`, `d_{n+1} = 0` forms a real martingale-difference sequence
satisfying `∫ ω, |martingaleSum d 1 ω| ^ 2 ∂μ = 1`. -/
theorem exists_nontrivial_isMartingaleDifference_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (d : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ IsMartingaleDifference d ℱ μ ∧
      d 0 false = -1 ∧ d 0 true = 1 ∧ (∀ n b, d (n + 1) b = 0) ∧
      ∫ ω, |martingaleSum d 1 ω| ^ 2 ∂μ = 1 := by
  refine ⟨saFairCoinMeasure, saFairCoinFiltration, rademacherDiff,
    isProbabilityMeasure_saFairCoinMeasure, isMartingaleDifference_rademacherDiff,
    rfl, rfl, fun _ _ ↦ rfl, ?_⟩
  have hval : ∀ b, |martingaleSum rademacherDiff 1 b| ^ 2 = 1 := by
    rintro (_ | _) <;>
      simp only [martingaleSum_succ, martingaleSum_zero, zero_add, rademacherDiff] <;> norm_num
  simp_rw [hval]; rw [integral_saFairCoinMeasure]; norm_num

/-- Sharpness witness on the nontrivial fair-coin probability space over `Bool`: the adapted
integrable constant sequence `d̃_n ≡ 1` fails `MeasureTheory.IsMartingaleDifference`, satisfies
`∑' k, ((k : ℝ) + 1)⁻¹ ^ 2 * μ[|d̃_k|^2 | ℱ_k] ω = Real.pi ^ 2 / 6` everywhere, yet its harmonic
weighted partial sums diverge to `+∞` everywhere. -/
theorem exists_not_isMartingaleDifference_harmonic_diverge_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (dTilde : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ StronglyAdapted ℱ dTilde ∧ (∀ n, Integrable (dTilde n) μ) ∧
      ¬ IsMartingaleDifference dTilde ℱ μ ∧
      (∀ ω, Summable (fun k : ℕ ↦
        ((k : ℝ) + 1)⁻¹ ^ 2 * μ[fun ω' ↦ |dTilde k ω'| ^ 2 | ℱ k] ω)) ∧
      (∀ ω, (∑' k : ℕ,
        ((k : ℝ) + 1)⁻¹ ^ 2 * μ[fun ω' ↦ |dTilde k ω'| ^ 2 | ℱ k] ω) = Real.pi ^ 2 / 6) ∧
      ∀ ω, Tendsto (fun n ↦ weightedNoiseSum (fun k _ ↦ ((k : ℝ) + 1)⁻¹) dTilde n ω)
        atTop atTop := by
  let : IsProbabilityMeasure saFairCoinMeasure := isProbabilityMeasure_saFairCoinMeasure
  let dTilde : ℕ → Bool → ℝ := fun _ _ ↦ 1
  have hcond_one : ∀ k ω,
      saFairCoinMeasure[fun ω' ↦ |dTilde k ω'| ^ 2 | saFairCoinFiltration k] ω = 1 := fun k ω ↦ by
    rw [show (fun ω' : Bool ↦ |dTilde k ω'| ^ 2) = fun _ ↦ (1 : ℝ) by ext; simp [dTilde],
      condExp_const (saFairCoinFiltration.le k)]
  have hzeta_shift : HasSum (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ ^ 2) (Real.pi ^ 2 / 6) := by
    have hz1 := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, sub_zero] at hz1
    exact hz1.congr_fun fun k ↦ by push_cast; rw [inv_pow, one_div]
  refine ⟨saFairCoinMeasure, saFairCoinFiltration, dTilde,
    isProbabilityMeasure_saFairCoinMeasure, fun _ ↦ stronglyMeasurable_const,
    fun _ ↦ Integrable.of_finite, not_isMartingaleDifference_const_one,
    fun ω ↦ hzeta_shift.summable.congr fun k ↦ by rw [hcond_one k ω, mul_one],
    fun ω ↦ (hzeta_shift.congr_fun fun k ↦ by rw [hcond_one k ω, mul_one]).tsum_eq,
    fun ω ↦ Real.tendsto_sum_range_one_div_nat_succ_atTop.congr fun n ↦ by
      simp only [weightedNoiseSum_def, dTilde, smul_eq_mul, mul_one, one_div]⟩

/-- Both martingale-difference and non-martingale-difference real processes exist on `Bool`. -/
theorem exists_isMartingaleDifference_and_not_isMartingaleDifference :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)),
      IsProbabilityMeasure μ ∧
      (∃ d : ℕ → Bool → ℝ, IsMartingaleDifference d ℱ μ ∧ d ≠ 0) ∧
      ∃ d' : ℕ → Bool → ℝ, ¬ IsMartingaleDifference d' ℱ μ := by
  refine ⟨saFairCoinMeasure, saFairCoinFiltration, isProbabilityMeasure_saFairCoinMeasure,
    ⟨rademacherDiff, isMartingaleDifference_rademacherDiff, fun h0 ↦ ?_⟩,
    ⟨fun _ _ ↦ 1, not_isMartingaleDifference_const_one⟩⟩
  have h1 : rademacherDiff 0 true = 0 := by rw [h0]; rfl
  norm_num [rademacherDiff] at h1

end Witnesses

end MeasureTheory
