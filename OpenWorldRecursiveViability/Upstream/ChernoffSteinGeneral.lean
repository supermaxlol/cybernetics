/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/InformationTheory/KullbackLeibler/ChernoffStein.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

import OpenWorldRecursiveViability.Upstream.BinaryJeffreys
import OpenWorldRecursiveViability.Upstream.DivergenceBounds
import OpenWorldRecursiveViability.Upstream.Gaussian
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import OpenWorldRecursiveViability.Upstream.TauLogMulLog

/-!
# The Chernoff–Stein Lemma for Asymptotic Binary Hypothesis Testing

This module formalizes the finite-sample data-processing lower bound and both directions of the
Chernoff–Stein lemma identifying `(klDiv μ ν).toReal` as the optimal exponential decay rate of
Type-II error in binary hypothesis testing between probability measures `μ` and `ν`, under
standard Lean axioms:

1. **Finite-sample Stein lower bound**: when `klDiv μ ν ≠ ∞` and `μ.real sᶜ ≤ ε` for `ε ∈ (0, 1)`,
   `0 < ν.real s` and `(1 - ε) * (-Real.log (ν.real s)) - Real.log 2 ≤ (klDiv μ ν).toReal`, giving
   `(1 - ε) * (-Real.log ((Measure.pi fun _ : Fin n ↦ ν).real R)) - Real.log 2 ≤
   (n : ℝ) * (klDiv μ ν).toReal` on `Fin n → α`.
2. **Converse & super-KL impossibility**: eventual Type-I error `≤ ε` (`ε ∈ (0, 1)`) and Type-II
   error `≤ C * exp (-n * ζ)` (`0 < C`) force `(1 - ε) * ζ ≤ (klDiv μ ν).toReal`; no rate
   `ζ > (klDiv μ ν).toReal` is achievable across `ε ∈ (0, 1 / 2)`.
3. **Achievability**: `llrAcceptanceRegion μ ν γ n` obeys
   `(Measure.pi fun _ : Fin n ↦ ν).real (llrAcceptanceRegion μ ν γ n) ≤ Real.exp (-(n : ℝ) * γ)`
   for all `n` and `(Measure.pi fun _ : Fin n ↦ μ).real (llrAcceptanceRegion μ ν γ n)ᶜ → 0` for
   `γ < (klDiv μ ν).toReal` when `klDiv μ ν ≠ ∞`.
4. **Gaussian sharpness**: for `m ≠ 0`, `gaussianReal m 1` vs. `gaussianReal 0 1` has positive
   relative entropy `m ^ 2 / 2`, achieving every rate `< m ^ 2 / 2` and none `> m ^ 2 / 2`.

## Main declarations

* Finite-sample Stein bounds: `InformationTheory.measureReal_pos_of_measureReal_compl_lt_one`,
  `InformationTheory.neg_log_measureReal_le_of_measureReal_compl_le`,
  `InformationTheory.neg_log_measureReal_pi_le_of_measureReal_compl_le`.
* Converse & super-KL impossibility: `InformationTheory.chernoff_stein_converse`,
  `InformationTheory.not_exists_exp_decay_gt_klDiv`,
  `InformationTheory.le_toReal_klDiv_of_tendsto_compl_zero_of_exp_decay`.
* Likelihood-ratio acceptance region & achievability: `InformationTheory.llrAcceptanceRegion`,
  `InformationTheory.llrAcceptanceRegion_def`, `InformationTheory.mem_llrAcceptanceRegion_iff`,
  `InformationTheory.mem_llrAcceptanceRegion_iff_exp_le_prod`,
  `InformationTheory.measurableSet_llrAcceptanceRegion`,
  `InformationTheory.llrAcceptanceRegion_subset_sum_llr_ge`,
  `InformationTheory.llrAcceptanceRegion_ae_eq_of_ac_left`,
  `InformationTheory.llrAcceptanceRegion_ae_eq_of_ac_right`,
  `InformationTheory.measureReal_pi_llrAcceptanceRegion_le_exp`,
  `InformationTheory.tendsto_measureReal_pi_llrAcceptanceRegion_compl`,
  `InformationTheory.chernoff_stein_achievability`.
* Gaussian sharpness witness: `InformationTheory.gaussianReal_chernoff_stein_sharpness`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Finite-sample Stein / data-processing lower bounds -/

section GeneralSpace

private lemma neg_log_two_le_mul_log_add_one_sub_mul_log {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    -Real.log 2 ≤ p * Real.log p + (1 - p) * Real.log (1 - p) := by
  have h1 := Real.mul_log_sub_mul_log_ge (a := 1 / 2) (u := p) (by norm_num) hp0
  have h2 := Real.mul_log_sub_mul_log_ge (a := 1 / 2) (u := 1 - p) (by norm_num) (by linarith)
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hsum : (p - 1 / 2) * (Real.log (1 / 2) + 1) +
      (1 - p - 1 / 2) * (Real.log (1 / 2) + 1) = 0 := by ring
  linarith

private lemma binary_kl_lower_bound {p q ε : ℝ} (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hε1 : ε < 1) (hpε : 1 - ε ≤ p) :
    (1 - ε) * (-Real.log q) - Real.log 2 ≤
      p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  have hp0 : 0 < p := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hterm1 : p * Real.log (p / q) = p * Real.log p + p * (-Real.log q) := by
    rw [Real.log_div hp0.ne' hq0.ne']; ring
  have hterm2 : (1 - p) * Real.log ((1 - p) / (1 - q)) =
      (1 - p) * Real.log (1 - p) + (1 - p) * (-Real.log (1 - q)) := by
    rcases eq_or_lt_of_le hp1 with rfl | hp1'
    · simp
    · rw [Real.log_div (by linarith) h1q.ne']; ring
  have hent := neg_log_two_le_mul_log_add_one_sub_mul_log hp0.le hp1
  have hpq : (1 - ε) * (-Real.log q) ≤ p * (-Real.log q) :=
    mul_le_mul_of_nonneg_right hpε (neg_nonneg.mpr (Real.log_nonpos hq0.le hq1.le))
  have h1pq : 0 ≤ (1 - p) * (-Real.log (1 - q)) :=
    mul_nonneg (by linarith) (neg_nonneg.mpr (Real.log_nonpos h1q.le (by linarith)))
  linarith

variable {α : Type*} [MeasurableSpace α]

/-- If `klDiv μ ν ≠ ∞` for probability measures `μ` and `ν`, then any measurable event `s` with
`μ.real sᶜ < 1` satisfies `0 < ν.real s`. -/
theorem measureReal_pos_of_measureReal_compl_lt_one {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞)
    {s : Set α} (hs : MeasurableSet s) (hμ : μ.real sᶜ < 1) :
    0 < ν.real s := by
  have hp_pos : 0 < μ.real s := by linarith [probReal_compl_eq_one_sub (μ := μ) hs]
  refine lt_of_le_of_ne measureReal_nonneg fun hq0 ↦ hfin ?_
  have hle := binaryKL_measureReal_le_klDiv μ ν hs
  have hp_ne : (⟨μ.real s, by simp⟩ : unitInterval) ≠ 0 :=
    fun h0 ↦ hp_pos.ne' (congrArg Subtype.val h0)
  rw [show (⟨ν.real s, by simp⟩ : unitInterval) = 0 from Subtype.ext hq0.symm,
    binaryKL_zero_right, ite_eq_right hp_ne] at hle
  exact top_unique hle

/-- **Single-sample Stein / data-processing lower bound**: for probability measures `μ` and `ν`
with `klDiv μ ν ≠ ∞`, any measurable event `s` with `μ.real sᶜ ≤ ε` for `ε ∈ (0, 1)` satisfies
`0 < ν.real s` and `(1 - ε) * (-Real.log (ν.real s)) - Real.log 2 ≤ (klDiv μ ν).toReal`. -/
theorem neg_log_measureReal_le_of_measureReal_compl_le {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞)
    {s : Set α} (hs : MeasurableSet s) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hμ : μ.real sᶜ ≤ ε) :
    0 < ν.real s ∧ (1 - ε) * (-Real.log (ν.real s)) - Real.log 2 ≤ (klDiv μ ν).toReal := by
  have hν_pos := measureReal_pos_of_measureReal_compl_lt_one hfin hs (hμ.trans_lt hε.2)
  refine ⟨hν_pos, ?_⟩
  rcases eq_or_lt_of_le (by simp : ν.real s ≤ 1) with hν1 | hν_lt_one
  · rw [hν1, Real.log_one, neg_zero, mul_zero, zero_sub]
    exact (neg_nonpos.mpr (Real.log_nonneg one_le_two)).trans ENNReal.toReal_nonneg
  · have hp_ge : 1 - ε ≤ μ.real s := by linarith [probReal_compl_eq_one_sub (μ := μ) hs]
    have hdp := binaryKL_measureReal_le_klDiv μ ν hs
    rw [binaryKL_of_pos_of_lt_one ⟨μ.real s, by simp⟩ hν_pos hν_lt_one] at hdp
    exact (binary_kl_lower_bound (by simp) hν_pos hν_lt_one hε.2 hp_ge).trans
      ((ENNReal.ofReal_le_iff_le_toReal hfin).mp hdp)

/-- **Finite-sample product Stein lower bound**: for probability measures `μ` and `ν` with
`klDiv μ ν ≠ ∞`, `n : ℕ`, `ε ∈ (0, 1)`, and measurable `R : Set (Fin n → α)` with
`(Measure.pi fun _ : Fin n ↦ μ).real Rᶜ ≤ ε`, one has `0 < (Measure.pi fun _ : Fin n ↦ ν).real R`
and `(1 - ε) * (-Real.log ((Measure.pi fun _ : Fin n ↦ ν).real R)) - Real.log 2 ≤
  (n : ℝ) * (klDiv μ ν).toReal`. -/
theorem neg_log_measureReal_pi_le_of_measureReal_compl_le {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞)
    {n : ℕ} {R : Set (Fin n → α)} (hR : MeasurableSet R)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hμ : (Measure.pi fun _ : Fin n ↦ μ).real Rᶜ ≤ ε) :
    0 < (Measure.pi fun _ : Fin n ↦ ν).real R ∧
      (1 - ε) * (-Real.log ((Measure.pi fun _ : Fin n ↦ ν).real R)) - Real.log 2 ≤
        (n : ℝ) * (klDiv μ ν).toReal := by
  have hpi_eq : klDiv (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν) =
      (n : ℝ≥0∞) * klDiv μ ν := by
    rw [klDiv_pi_const (ι := Fin n) μ ν, Fintype.card_fin]
  have hpi_fin : klDiv (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν) ≠ ∞ :=
    hpi_eq ▸ ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hfin
  have hbound := neg_log_measureReal_le_of_measureReal_compl_le hpi_fin hR hε hμ
  rwa [hpi_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hbound

/-! ### Chernoff–Stein converse and impossibility of super-KL exponential decay -/

/-- **Chernoff–Stein converse**: if probability measures `μ` and `ν` satisfy `klDiv μ ν ≠ ∞` and
measurable acceptance regions `R n ⊆ Fin n → α` eventually achieve Type-I error at most
`ε ∈ (0, 1)` and Type-II error at most `C * exp (-n * ζ)` for `C > 0`, then
`(1 - ε) * ζ ≤ (klDiv μ ν).toReal`. -/
theorem chernoff_stein_converse {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞)
    {R : (n : ℕ) → Set (Fin n → α)} (hR : ∀ n, MeasurableSet (R n))
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {C : ℝ} (hC : 0 < C) {ζ : ℝ}
    (hμ : ∀ᶠ n in Filter.atTop, (Measure.pi fun _ : Fin n ↦ μ).real (R n)ᶜ ≤ ε)
    (hν : ∀ᶠ n in Filter.atTop,
      (Measure.pi fun _ : Fin n ↦ ν).real (R n) ≤ C * Real.exp (-(n : ℝ) * ζ)) :
    (1 - ε) * ζ ≤ (klDiv μ ν).toReal := by
  by_contra hlt
  push Not at hlt
  set δ : ℝ := (1 - ε) * ζ - (klDiv μ ν).toReal
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) * δ ≤ (1 - ε) * Real.log C + Real.log 2 := by
    filter_upwards [hμ, hν] with n hμn hνn
    rcases neg_log_measureReal_pi_le_of_measureReal_compl_le hfin (hR n) hε hμn with
      ⟨hβ_pos, hstein⟩
    have hlog := Real.log_le_log hβ_pos hνn
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul : (1 - ε) * ((n : ℝ) * ζ - Real.log C) ≤
        (1 - ε) * (-Real.log ((Measure.pi fun _ : Fin n ↦ ν).real (R n))) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_pos.mpr hε.2).le
    have hexpand : (n : ℝ) * δ = (1 - ε) * ((n : ℝ) * ζ) - (n : ℝ) * (klDiv μ ν).toReal := by
      simp only [δ]; ring
    linarith
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (((1 - ε) * Real.log C + Real.log 2) / δ)
  have hmN := hN (max N k) (le_max_left N k)
  have hmk : (((1 - ε) * Real.log C + Real.log 2) / δ) < (max N k : ℕ) :=
    hk.trans_le (Nat.cast_le.mpr (le_max_right N k))
  linarith [(div_lt_iff₀ hδ).mp hmk]

/-- **Impossibility of super-KL exponential decay**: for probability measures `μ` and `ν` with
`klDiv μ ν ≠ ∞` and any exponent `ζ > (klDiv μ ν).toReal`, one cannot achieve eventual Type-II
exponential decay `C * exp (-n * ζ)` across all Type-I error thresholds `ε ∈ (0, 1 / 2)`. -/
theorem not_exists_exp_decay_gt_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞)
    {ζ : ℝ} (hζ : (klDiv μ ν).toReal < ζ) :
    ¬ (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∃ (C : ℝ) (R : (n : ℕ) → Set (Fin n → α)),
        0 < C ∧ (∀ n, MeasurableSet (R n)) ∧
        (∀ᶠ n in Filter.atTop, (Measure.pi fun _ : Fin n ↦ μ).real (R n)ᶜ ≤ ε) ∧
        (∀ᶠ n in Filter.atTop,
          (Measure.pi fun _ : Fin n ↦ ν).real (R n) ≤ C * Real.exp (-(n : ℝ) * ζ))) := by
  intro hall
  have hζ0 : 0 < ζ := ENNReal.toReal_nonneg.trans_lt hζ
  let ε : ℝ := min (1 / 4) ((ζ - (klDiv μ ν).toReal) / (2 * ζ))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hζ) (by positivity))
  have hε_half : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  rcases hall ε ⟨hε0, hε_half⟩ with ⟨C, R, hC, hR, hμ, hν⟩
  have hconv := chernoff_stein_converse hfin hR ⟨hε0, hε_half.trans (by norm_num)⟩ hC hμ hν
  have hmul : ε * (2 * ζ) ≤ ζ - (klDiv μ ν).toReal :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  linarith [mul_pos hε0 hζ0]

/-- Vanishing-Type-I-error specialization of `chernoff_stein_converse`: if measurable acceptance
regions `R n ⊆ Fin n → α` satisfy `(Measure.pi fun _ : Fin n ↦ μ).real (R n)ᶜ → 0` and
`(Measure.pi fun _ : Fin n ↦ ν).real (R n) ≤ C * exp (-n * ζ)` eventually with `C > 0`, then
`ζ ≤ (klDiv μ ν).toReal`. -/
theorem le_toReal_klDiv_of_tendsto_compl_zero_of_exp_decay {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞)
    {R : (n : ℕ) → Set (Fin n → α)} (hR : ∀ n, MeasurableSet (R n))
    {C : ℝ} (hC : 0 < C) {ζ : ℝ}
    (hμ : Filter.Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ μ).real (R n)ᶜ)
      Filter.atTop (nhds 0))
    (hν : ∀ᶠ n in Filter.atTop,
      (Measure.pi fun _ : Fin n ↦ ν).real (R n) ≤ C * Real.exp (-(n : ℝ) * ζ)) :
    ζ ≤ (klDiv μ ν).toReal := by
  by_contra hlt
  push Not at hlt
  exact not_exists_exp_decay_gt_klDiv hfin hlt fun ε hε ↦
    ⟨C, R, hC, hR, (hμ.eventually (Iio_mem_nhds hε.1)).mono fun _ hn ↦ hn.le, hν⟩

/-! ### Likelihood-ratio acceptance regions and Chernoff–Stein achievability -/

/-- The **likelihood-ratio acceptance region** at per-sample log-threshold `γ : ℝ` and sample
size `n : ℕ` for testing `μ` against `ν`: samples `x : Fin n → α` where every coordinate density
`(μ.rnDeriv ν (x i)).toReal` is strictly positive and `(n : ℝ) * γ ≤ ∑ i : Fin n, llr μ ν (x i)`
(equivalently `exp (n * γ) ≤ ∏ i : Fin n, (μ.rnDeriv ν (x i)).toReal`, guarding `Real.log 0 = 0`
on zero-density coordinates). -/
noncomputable def llrAcceptanceRegion (μ ν : Measure α) (γ : ℝ) (n : ℕ) : Set (Fin n → α) :=
  {x | (∀ i : Fin n, 0 < (μ.rnDeriv ν (x i)).toReal) ∧
    (n : ℝ) * γ ≤ ∑ i : Fin n, llr μ ν (x i)}

/-- Definitional unfolding of `llrAcceptanceRegion`. -/
theorem llrAcceptanceRegion_def (μ ν : Measure α) (γ : ℝ) (n : ℕ) :
    llrAcceptanceRegion μ ν γ n =
      {x | (∀ i : Fin n, 0 < (μ.rnDeriv ν (x i)).toReal) ∧
        (n : ℝ) * γ ≤ ∑ i : Fin n, llr μ ν (x i)} := by
  rfl

/-- Membership characterization for `llrAcceptanceRegion`. -/
@[simp, grind =]
theorem mem_llrAcceptanceRegion_iff {μ ν : Measure α} {γ : ℝ} {n : ℕ} {x : Fin n → α} :
    x ∈ llrAcceptanceRegion μ ν γ n ↔
      (∀ i : Fin n, 0 < (μ.rnDeriv ν (x i)).toReal) ∧
        (n : ℝ) * γ ≤ ∑ i : Fin n, llr μ ν (x i) := by
  rfl

/-- Equivalent product-density characterization of `llrAcceptanceRegion`: `x` belongs to
`llrAcceptanceRegion μ ν γ n` iff `Real.exp ((n : ℝ) * γ) ≤ ∏ i, (μ.rnDeriv ν (x i)).toReal`. -/
theorem mem_llrAcceptanceRegion_iff_exp_le_prod {μ ν : Measure α} {γ : ℝ} {n : ℕ}
    {x : Fin n → α} :
    x ∈ llrAcceptanceRegion μ ν γ n ↔
      Real.exp ((n : ℝ) * γ) ≤ ∏ i : Fin n, (μ.rnDeriv ν (x i)).toReal := by
  rw [mem_llrAcceptanceRegion_iff]
  refine ⟨fun ⟨hpos, hsum⟩ ↦ ?_, fun hprod ↦ ?_⟩
  · calc Real.exp ((n : ℝ) * γ)
        ≤ Real.exp (∑ i : Fin n, llr μ ν (x i)) := Real.exp_le_exp.mpr hsum
      _ = ∏ i : Fin n, Real.exp (llr μ ν (x i)) := Real.exp_sum Finset.univ _
      _ = ∏ i : Fin n, (μ.rnDeriv ν (x i)).toReal :=
          Finset.prod_congr rfl fun i _ ↦ by rw [llr]; exact Real.exp_log (hpos i)
  · have hpos : ∀ i : Fin n, 0 < (μ.rnDeriv ν (x i)).toReal := fun i ↦
      lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦ by
        have hp0 : ∏ j : Fin n, (μ.rnDeriv ν (x j)).toReal = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
        linarith [Real.exp_pos ((n : ℝ) * γ)]
    refine ⟨hpos, Real.exp_le_exp.mp ?_⟩
    have hexp_eq : Real.exp (∑ i : Fin n, llr μ ν (x i)) =
        ∏ i : Fin n, (μ.rnDeriv ν (x i)).toReal := by
      rw [Real.exp_sum Finset.univ _]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [llr]; exact Real.exp_log (hpos i)
    rwa [hexp_eq]

/-- Every likelihood-ratio acceptance region `llrAcceptanceRegion μ ν γ n` is measurable. -/
theorem measurableSet_llrAcceptanceRegion (μ ν : Measure α) (γ : ℝ) (n : ℕ) :
    MeasurableSet (llrAcceptanceRegion μ ν γ n) := by
  rw [llrAcceptanceRegion_def]
  have h1 : MeasurableSet {x : Fin n → α | ∀ i : Fin n, 0 < (μ.rnDeriv ν (x i)).toReal} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i : Fin n ↦
      measurableSet_lt measurable_const
        (((Measure.measurable_rnDeriv μ ν).comp (measurable_pi_apply i)).ennreal_toReal)
  have h2 : MeasurableSet {x : Fin n → α | (n : ℝ) * γ ≤ ∑ i : Fin n, llr μ ν (x i)} :=
    measurableSet_le measurable_const
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_llr μ ν).comp (measurable_pi_apply i))
  exact h1.inter h2

/-- Every point of `llrAcceptanceRegion μ ν γ n` satisfies `(n : ℝ) * γ ≤ ∑ i, llr μ ν (x i)`. -/
theorem llrAcceptanceRegion_subset_sum_llr_ge (μ ν : Measure α) (γ : ℝ) (n : ℕ) :
    llrAcceptanceRegion μ ν γ n ⊆ {x | (n : ℝ) * γ ≤ ∑ i : Fin n, llr μ ν (x i)} :=
  fun _ hx ↦ (mem_llrAcceptanceRegion_iff.mp hx).2

private lemma ae_toReal_rnDeriv_pos_of_ac {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    ∀ᵐ a ∂μ, 0 < (μ.rnDeriv ν a).toReal := by
  filter_upwards [Measure.rnDeriv_pos hμν,
    hμν.ae_le (Measure.rnDeriv_lt_top μ ν)] with a ha0 hat
  exact ENNReal.toReal_pos ha0.ne' hat.ne

private lemma llrAcceptanceRegion_ae_eq_of_ae_pos {μ ν ρ : Measure α} [IsProbabilityMeasure ρ]
    (hpos : ∀ᵐ a ∂ρ, 0 < (μ.rnDeriv ν a).toReal) (γ : ℝ) (n : ℕ) :
    llrAcceptanceRegion μ ν γ n =ᵐ[Measure.pi fun _ : Fin n ↦ ρ]
      {x | (n : ℝ) * γ ≤ ∑ i : Fin n, llr μ ν (x i)} := by
  have hpi : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ ρ),
      ∀ i : Fin n, 0 < (μ.rnDeriv ν (x i)).toReal :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ ρ) i).quasiMeasurePreserving.ae hpos
  filter_upwards [hpi] with x hx
  exact propext ((mem_llrAcceptanceRegion_iff (x := x)).trans (and_iff_right hx))

/-- When `μ ≪ ν`, `llrAcceptanceRegion μ ν γ n` agrees `(Measure.pi fun _ : Fin n ↦ μ)`-almost
everywhere with `{x | (n : ℝ) * γ ≤ ∑ i : Fin n, llr μ ν (x i)}`. -/
theorem llrAcceptanceRegion_ae_eq_of_ac_left {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) (γ : ℝ) (n : ℕ) :
    llrAcceptanceRegion μ ν γ n =ᵐ[Measure.pi fun _ : Fin n ↦ μ]
      {x | (n : ℝ) * γ ≤ ∑ i : Fin n, llr μ ν (x i)} :=
  llrAcceptanceRegion_ae_eq_of_ae_pos (ae_toReal_rnDeriv_pos_of_ac hμν) γ n

/-- When `ν ≪ μ`, `llrAcceptanceRegion μ ν γ n` agrees `(Measure.pi fun _ : Fin n ↦ ν)`-almost
everywhere with `{x | (n : ℝ) * γ ≤ ∑ i : Fin n, llr μ ν (x i)}`. -/
theorem llrAcceptanceRegion_ae_eq_of_ac_right {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) (γ : ℝ) (n : ℕ) :
    llrAcceptanceRegion μ ν γ n =ᵐ[Measure.pi fun _ : Fin n ↦ ν]
      {x | (n : ℝ) * γ ≤ ∑ i : Fin n, llr μ ν (x i)} := by
  refine llrAcceptanceRegion_ae_eq_of_ae_pos ?_ γ n
  filter_upwards [Measure.rnDeriv_pos' hνμ, Measure.rnDeriv_lt_top μ ν] with a ha0 hat
  exact ENNReal.toReal_pos ha0.ne' hat.ne

/-- **Non-asymptotic Type-II error bound for likelihood-ratio tests**: for any probability
measures `μ` and `ν`, any threshold `γ : ℝ`, and every sample size `n : ℕ`,
`(Measure.pi fun _ : Fin n ↦ ν).real (llrAcceptanceRegion μ ν γ n) ≤ Real.exp (-(n : ℝ) * γ)`. -/
theorem measureReal_pi_llrAcceptanceRegion_le_exp (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (γ : ℝ) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ ν).real (llrAcceptanceRegion μ ν γ n) ≤
      Real.exp (-(n : ℝ) * γ) := by
  let νn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ ν
  let g : α → ℝ := fun a ↦ (μ.rnDeriv ν a).toReal
  let F : (Fin n → α) → ℝ := fun x ↦ ∏ i : Fin n, g (x i)
  have hg_int : Integrable g ν :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top μ Set.univ))
  have hF_int : Integrable F νn := Integrable.fintype_prod fun _ ↦ hg_int
  have hg_le_one : ∫ a, g a ∂ν ≤ 1 := by
    rw [Measure.integral_toReal_rnDeriv', probReal_univ]
    linarith [@measureReal_nonneg _ _ (μ.singularPart ν) Set.univ]
  have hF_le : ∫ x, F x ∂νn ≤ 1 := by
    have hpow := integral_fintype_prod_eq_pow (ι := Fin n) g (μ := ν)
    rw [Fintype.card_fin] at hpow
    exact hpow ▸ pow_le_one₀ (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg) hg_le_one
  have hA := measurableSet_llrAcceptanceRegion μ ν γ n
  have hprod_le_one : Real.exp ((n : ℝ) * γ) * νn.real (llrAcceptanceRegion μ ν γ n) ≤ 1 := by
    refine (?_ : _ ≤ ∫ x, F x ∂νn).trans hF_le
    calc Real.exp ((n : ℝ) * γ) * νn.real (llrAcceptanceRegion μ ν γ n)
        = ∫ _ in llrAcceptanceRegion μ ν γ n, Real.exp ((n : ℝ) * γ) ∂νn := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in llrAcceptanceRegion μ ν γ n, F x ∂νn :=
            setIntegral_mono_on (integrable_const _) hF_int.integrableOn hA fun _ hx ↦
              mem_llrAcceptanceRegion_iff_exp_le_prod.mp hx
      _ ≤ ∫ x, F x ∂νn := setIntegral_le_integral hF_int <|
            Filter.Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  calc νn.real (llrAcceptanceRegion μ ν γ n)
      = Real.exp (-(n : ℝ) * γ) *
          (Real.exp ((n : ℝ) * γ) * νn.real (llrAcceptanceRegion μ ν γ n)) := by
          rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(n : ℝ) * γ) * 1 :=
          mul_le_mul_of_nonneg_left hprod_le_one (Real.exp_pos _).le
    _ = Real.exp (-(n : ℝ) * γ) := mul_one _

private lemma map_infinitePi_finPrefix (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun (ω : ℕ → α) (i : Fin n) ↦ ω i) =
      Measure.pi fun _ : Fin n ↦ μ := by
  let proj : (ℕ → α) → (Fin n → α) := fun ω i ↦ ω i
  have hproj : Measurable proj := Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply (i : ℕ)
  refine (Measure.pi_eq fun t ht ↦ ?_).symm
  rw [Measure.map_apply hproj (MeasurableSet.univ_pi ht)]
  let t' : ℕ → Set α := fun k ↦ if hk : k < n then t ⟨k, hk⟩ else Set.univ
  have hpre : proj ⁻¹' Set.univ.pi t = (Finset.range n : Set ℕ).pi t' := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Finset.mem_coe,
      Finset.mem_range, proj, t']
    exact ⟨fun h k hk ↦ by rw [dite_eq_left hk]; exact h ⟨k, hk⟩,
      fun h ⟨k, hk⟩ ↦ by simpa only [dite_eq_left hk] using h k hk⟩
  rw [hpre, Measure.infinitePi_pi _ fun k hk ↦ by
    simp only [Finset.mem_range] at hk
    simpa only [t', dite_eq_left hk] using ht ⟨k, hk⟩, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [t', i.isLt]

private lemma map_infinitePi_eval_nat (μ : Measure α) [IsProbabilityMeasure μ] (k : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun ω : ℕ → α ↦ ω k) = μ := by
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply k) hs]
  have hpre : (fun ω : ℕ → α ↦ ω k) ⁻¹' s = (({k} : Finset ℕ) : Set ℕ).pi (fun _ ↦ s) := by
    ext ω; simp
  rw [hpre, Measure.infinitePi_pi _ fun _ _ ↦ hs, Finset.prod_singleton]

/-- **Type-I error convergence for likelihood-ratio tests**: if `klDiv μ ν ≠ ∞` for probability
measures `μ` and `ν`, then for every threshold `γ < (klDiv μ ν).toReal` the Type-I error
`(Measure.pi fun _ : Fin n ↦ μ).real (llrAcceptanceRegion μ ν γ n)ᶜ` converges to `0`. -/
theorem tendsto_measureReal_pi_llrAcceptanceRegion_compl {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞)
    {γ : ℝ} (hγ : γ < (klDiv μ ν).toReal) :
    Filter.Tendsto
      (fun n ↦ (Measure.pi fun _ : Fin n ↦ μ).real (llrAcceptanceRegion μ ν γ n)ᶜ)
      Filter.atTop (nhds 0) := by
  have hμν : μ ≪ ν := (klDiv_ne_top_iff.mp hfin).1
  have hint_llr : Integrable (llr μ ν) μ := (klDiv_ne_top_iff.mp hfin).2
  let P : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hmp (k : ℕ) : MeasurePreserving (fun ω : ℕ → α ↦ ω k) P μ :=
    ⟨measurable_pi_apply k, map_infinitePi_eval_nat μ k⟩
  have hpos_all : ∀ᵐ ω ∂P, ∀ k : ℕ, 0 < (μ.rnDeriv ν (ω k)).toReal :=
    ae_all_iff.mpr fun k ↦ (hmp k).quasiMeasurePreserving.ae (ae_toReal_rnDeriv_pos_of_ac hμν)
  let X : ℕ → (ℕ → α) → ℝ := fun k ω ↦ llr μ ν (ω k)
  have hX0_int : Integrable (X 0) P := (hmp 0).integrable_comp_of_integrable hint_llr
  have hX_indep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) X) :=
    fun _ _ hij ↦ (iIndepFun_infinitePi fun _ ↦ measurable_llr μ ν).indepFun hij
  have hX_ident : ∀ k, IdentDistrib (X k) (X 0) P P := fun k ↦
    { aemeasurable_fst := ((measurable_llr μ ν).comp (measurable_pi_apply k)).aemeasurable
      aemeasurable_snd := ((measurable_llr μ ν).comp (measurable_pi_apply 0)).aemeasurable
      map_eq := by
        change Measure.map (llr μ ν ∘ fun ω ↦ ω k) P = Measure.map (llr μ ν ∘ fun ω ↦ ω 0) P
        rw [← Measure.map_map (measurable_llr μ ν) (measurable_pi_apply k),
          ← Measure.map_map (measurable_llr μ ν) (measurable_pi_apply 0),
          (hmp k).map_eq, (hmp 0).map_eq] }
  have hX0_mean : ∫ ω, X 0 ω ∂P = (klDiv μ ν).toReal := by
    have hmap := integral_map (μ := P) (measurable_pi_apply 0).aemeasurable
      ((hmp 0).map_eq.symm ▸ hint_llr.aestronglyMeasurable)
    rw [(hmp 0).map_eq] at hmap
    exact hmap.symm.trans (toReal_klDiv_of_measure_eq hμν (by simp)).symm
  have hslln := ProbabilityTheory.strong_law_ae X hX0_int hX_indep hX_ident
  rw [hX0_mean] at hslln
  let proj (n : ℕ) : (ℕ → α) → (Fin n → α) := fun ω i ↦ ω i
  have hproj_meas (n : ℕ) : Measurable (proj n) :=
    Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply (i : ℕ)
  let E (n : ℕ) : Set (ℕ → α) := proj n ⁻¹' (llrAcceptanceRegion μ ν γ n)ᶜ
  have hE_meas (n : ℕ) : MeasurableSet (E n) :=
    (measurableSet_llrAcceptanceRegion μ ν γ n).compl.preimage (hproj_meas n)
  have hprob_eq (n : ℕ) :
      (Measure.pi fun _ : Fin n ↦ μ).real (llrAcceptanceRegion μ ν γ n)ᶜ =
        ∫ ω, (E n).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
    rw [← map_infinitePi_finPrefix μ n,
      map_measureReal_apply (hproj_meas n) (measurableSet_llrAcceptanceRegion μ ν γ n).compl,
      integral_indicator_const _ (hE_meas n), smul_eq_mul, mul_one]
  simp_rw [hprob_eq]
  have hae_zero : ∀ᵐ ω ∂P,
      Filter.Tendsto (fun n ↦ (E n).indicator (fun _ ↦ (1 : ℝ)) ω) Filter.atTop (nhds 0) := by
    filter_upwards [hpos_all, hslln] with ω hω_pos hω_lim
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω_lim.eventually (Ioi_mem_nhds hγ),
      Filter.eventually_gt_atTop 0] with n hn hn0
    simp only [smul_eq_mul] at hn
    have hsum_gt : (n : ℝ) * γ < ∑ i : Fin n, llr μ ν (ω i) := by
      have hmul := (lt_inv_mul_iff₀ (Nat.cast_pos.mpr hn0)).mp hn
      rwa [Fin.sum_univ_eq_sum_range (fun k ↦ llr μ ν (ω k)) n]
    have hnotMem : ω ∉ E n := by
      simp only [E, Set.mem_preimage, Set.mem_compl_iff, mem_llrAcceptanceRegion_iff, proj,
        not_not]
      exact ⟨fun i ↦ hω_pos i, hsum_gt.le⟩
    exact (Set.indicator_of_notMem hnotMem _).symm
  have hdom := tendsto_integral_of_dominated_convergence (fun _ : ℕ → α ↦ (1 : ℝ))
    (fun n ↦ (measurable_const.indicator (hE_meas n)).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ E n <;> simp [hω])
    hae_zero
  rwa [integral_zero] at hdom

/-- **Chernoff–Stein achievability**: if `klDiv μ ν ≠ ∞` for probability measures `μ` and `ν`,
then for every rate `γ < (klDiv μ ν).toReal` the likelihood-ratio acceptance regions
`llrAcceptanceRegion μ ν γ n` satisfy
`(Measure.pi fun _ : Fin n ↦ ν).real (llrAcceptanceRegion μ ν γ n) ≤ Real.exp (-(n : ℝ) * γ)` for
all `n : ℕ` and `(Measure.pi fun _ : Fin n ↦ μ).real (llrAcceptanceRegion μ ν γ n)ᶜ → 0`. -/
theorem chernoff_stein_achievability {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞)
    {γ : ℝ} (hγ : γ < (klDiv μ ν).toReal) :
    (∀ n : ℕ, (Measure.pi fun _ : Fin n ↦ ν).real (llrAcceptanceRegion μ ν γ n) ≤
        Real.exp (-(n : ℝ) * γ)) ∧
      Filter.Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ μ).real
        (llrAcceptanceRegion μ ν γ n)ᶜ) Filter.atTop (nhds 0) :=
  ⟨measureReal_pi_llrAcceptanceRegion_le_exp μ ν γ,
    tendsto_measureReal_pi_llrAcceptanceRegion_compl hfin hγ⟩

end GeneralSpace

/-! ### Gaussian shift sharpness witness -/

/-- **Gaussian Chernoff–Stein sharpness**: for `m ≠ 0`, testing `gaussianReal m 1` against
`gaussianReal 0 1` has positive relative entropy `m ^ 2 / 2`, achieves exponential Type-II decay
`exp (-n * γ)` with vanishing Type-I error via `llrAcceptanceRegion` for every `γ < m ^ 2 / 2`,
and admits no exponential Type-II decay `C * exp (-n * ζ)` across `ε ∈ (0, 1 / 2)` for any
`ζ > m ^ 2 / 2`. -/
theorem gaussianReal_chernoff_stein_sharpness {m : ℝ} (hm : m ≠ 0) :
    (klDiv (gaussianReal m 1) (gaussianReal 0 1)).toReal = m ^ 2 / 2 ∧
      0 < (klDiv (gaussianReal m 1) (gaussianReal 0 1)).toReal ∧
      (∀ γ < m ^ 2 / 2,
        (∀ n : ℕ, (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real
          (llrAcceptanceRegion (gaussianReal m 1) (gaussianReal 0 1) γ n) ≤
            Real.exp (-(n : ℝ) * γ)) ∧
        Filter.Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ gaussianReal m 1).real
          (llrAcceptanceRegion (gaussianReal m 1) (gaussianReal 0 1) γ n)ᶜ)
          Filter.atTop (nhds 0)) ∧
      (∀ ζ > m ^ 2 / 2, ¬ (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
        ∃ (C : ℝ) (R : (n : ℕ) → Set (Fin n → ℝ)),
          0 < C ∧ (∀ n, MeasurableSet (R n)) ∧
          (∀ᶠ n in Filter.atTop, (Measure.pi fun _ : Fin n ↦ gaussianReal m 1).real (R n)ᶜ ≤ ε) ∧
          (∀ᶠ n in Filter.atTop, (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real (R n) ≤
            C * Real.exp (-(n : ℝ) * ζ)))) := by
  have hfin : klDiv (gaussianReal m 1) (gaussianReal 0 1) ≠ ∞ :=
    klDiv_gaussianReal_ne_top one_ne_zero one_ne_zero
  have hkl : (klDiv (gaussianReal m 1) (gaussianReal 0 1)).toReal = m ^ 2 / 2 := by
    rw [toReal_klDiv_gaussianReal_same_var m 0 (v := 1) one_ne_zero]; simp
  exact ⟨hkl, hkl ▸ div_pos (sq_pos_of_ne_zero hm) zero_lt_two,
    fun _ hγ ↦ chernoff_stein_achievability hfin (hkl ▸ hγ),
    fun _ hζ ↦ not_exists_exp_decay_gt_klDiv hfin (hkl ▸ hζ)⟩

end InformationTheory
