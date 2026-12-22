/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/InformationTheory/KullbackLeibler/Gaussian.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import OpenWorldRecursiveViability.Upstream.JointConvexity
import Mathlib.Probability.Distributions.Gaussian.Real

import OpenWorldRecursiveViability.Upstream.MutualInformation
import OpenWorldRecursiveViability.Upstream.TauKullbackLeiblerConvex
import OpenWorldRecursiveViability.Upstream.TauGaussianMoments

/-!
# Relative Entropy of Gaussian Measures and Moment-Projection Optimality

This module develops the Kullback–Leibler divergence theory of univariate and finite-product real
Gaussian Borel probability measures (`ProbabilityTheory.gaussianReal`), covering:

1. **Quadratic log-likelihood ratio and second-moment decomposition**: mutual absolute continuity
   of nondegenerate univariate Gaussian laws with respect to Lebesgue measure and each other, the
   quadratic log-likelihood ratio formula for `llr (gaussianReal m₁ v₁) (gaussianReal m₂ v₂)`, and
   the second-moment bias–variance identity
   `∫ x, (x - c) ^ 2 ∂P = Var[id; P] + ((∫ x, x ∂P) - c) ^ 2` for square-integrable probability
   measures on `ℝ`.
2. **Closed-form relative entropy, symmetric sum, boundary behavior, and product laws**: exact
   extended-nonnegative and real formulas for `klDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂)`,
   its symmetric Jeffreys sum, the equal-variance specialization, complete degenerate-variance
   evaluations and finiteness characterization across all `(v₁, v₂) ∈ ℝ≥0 × ℝ≥0`, and coordinate
   sum formulas for finite products `Measure.pi fun i ↦ gaussianReal (m₁ i) (v₁ i)`.
3. **Gaussian Pythagorean identity and moment-projection optimality**: Csiszár's Pythagorean
   identity `klDiv P (gaussianReal m₀ v₀) = klDiv P (gaussianReal m v) +
   klDiv (gaussianReal m v) (gaussianReal m₀ v₀)` for any square-integrable probability measure `P`
   on `ℝ` with mean `m` and positive variance `v`, together with minimum-relative-entropy
   optimality and unique attainment at `P = gaussianReal m v` whenever
   `klDiv P (gaussianReal m₀ v₀) ≠ ∞`.
4. **Domain-authentic non-vacuity witnesses**: the two-component symmetric Gaussian mixture
   `symmetricGaussianMixture = (2⁻¹ : ℝ≥0) • gaussianReal (-1) 1 + (2⁻¹ : ℝ≥0) • gaussianReal 1 1`,
   which is non-Gaussian with mean `0`, variance `2`, and finite relative entropy against
   `gaussianReal 0 1`, witnessing strict inequality in the minimum-relative-entropy bound alongside
   attainment at `gaussianReal 0 2`.

## Main declarations

* `InformationTheory.gaussianReal_absolutelyContinuous_gaussianReal`,
  `InformationTheory.llr_gaussianReal_ae_volume`, `InformationTheory.llr_gaussianReal_ae`:
  mutual absolute continuity and quadratic log-likelihood ratio of nondegenerate real Gaussians.
* `InformationTheory.integrable_sub_sq_of_memLp_two`,
  `InformationTheory.integral_sub_sq_eq_variance_add_sq`: integrability and bias–variance identity
  for shifted squares under square-integrable Borel probability measures on `ℝ`.
* `InformationTheory.integrable_llr_gaussianReal`, `InformationTheory.klDiv_gaussianReal_ne_top`,
  `InformationTheory.klDiv_gaussianReal`, `InformationTheory.toReal_klDiv_gaussianReal`:
  closed-form relative entropy of univariate nondegenerate Gaussian laws.
* `InformationTheory.klDiv_gaussianReal_add_symm`,
  `InformationTheory.toReal_klDiv_gaussianReal_add_symm`,
  `InformationTheory.jeffreysDiv_gaussianReal_ne_top`,
  `InformationTheory.jeffreysDiv_gaussianReal`,
  `InformationTheory.toReal_jeffreysDiv_gaussianReal`,
  `InformationTheory.klDiv_gaussianReal_same_var`,
  `InformationTheory.toReal_klDiv_gaussianReal_same_var`: symmetric (Jeffreys) divergence closed
  forms and equal-variance specializations.
* `InformationTheory.klDiv_gaussianReal_zero_left`,
  `InformationTheory.klDiv_gaussianReal_zero_right`,
  `InformationTheory.klDiv_gaussianReal_zero_zero`,
  `InformationTheory.klDiv_gaussianReal_ne_top_iff`: degenerate-variance boundary evaluations and
  exact finiteness characterization.
* `InformationTheory.klDiv_pi_gaussianReal_ne_top`, `InformationTheory.klDiv_pi_gaussianReal`,
  `InformationTheory.toReal_klDiv_pi_gaussianReal`: closed-form relative entropy for finite
  products of independent univariate Gaussian laws.
* `InformationTheory.klDiv_eq_klDiv_gaussianReal_add`,
  `InformationTheory.klDiv_eq_klDiv_gaussianReal_variance_add`,
  `InformationTheory.klDiv_gaussianReal_le_klDiv`,
  `InformationTheory.klDiv_gaussianReal_variance_le_klDiv`,
  `InformationTheory.klDiv_eq_klDiv_gaussianReal_iff`,
  `InformationTheory.klDiv_eq_klDiv_gaussianReal_variance_iff`: Gaussian Pythagorean identity and
  minimum-relative-entropy characterization under prescribed mean and variance.
* `InformationTheory.symmetricGaussianMixture`,
  `InformationTheory.exists_nonGaussian_klDiv_gaussianReal_lt`: non-Gaussian bimodal witness
  exercising both branches of the finite-entropy optimality characterization.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Quadratic log-likelihood ratio and second-moment identity -/

section LlrAndSecondMoments

/-- Two univariate Gaussian measures on `ℝ` with nonzero variances are mutually absolutely
continuous (each is absolutely continuous with respect to the other). -/
theorem gaussianReal_absolutelyContinuous_gaussianReal (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    gaussianReal m₁ v₁ ≪ gaussianReal m₂ v₂ :=
  (gaussianReal_absolutelyContinuous m₁ hv₁).trans (gaussianReal_absolutelyContinuous' m₂ hv₂)

/-- For nonzero variances `v₁` and `v₂`, the log-likelihood ratio between `gaussianReal m₁ v₁` and
`gaussianReal m₂ v₂` agrees Lebesgue-almost everywhere with the quadratic polynomial
`x ↦ 2⁻¹ * log (v₂ / v₁) - (x - m₁) ^ 2 / (2 * v₁) + (x - m₂) ^ 2 / (2 * v₂)`. -/
theorem llr_gaussianReal_ae_volume (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    llr (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =ᵐ[volume]
      fun x ↦ 2⁻¹ * Real.log ((v₂ : ℝ) / v₁) - (x - m₁) ^ 2 / (2 * v₁) +
        (x - m₂) ^ 2 / (2 * v₂) := by
  have hac₂ : volume ≪ gaussianReal m₂ v₂ := gaussianReal_absolutelyContinuous' m₂ hv₂
  have hdiv : (gaussianReal m₁ v₁).rnDeriv (gaussianReal m₂ v₂) =ᵐ[volume]
      fun x ↦ (gaussianReal m₁ v₁).rnDeriv volume x / (gaussianReal m₂ v₂).rnDeriv volume x :=
    hac₂.ae_le (Measure.rnDeriv_eq_div (gaussianReal_absolutelyContinuous m₁ hv₁)
      (gaussianReal_absolutelyContinuous m₂ hv₂))
  filter_upwards [hdiv, rnDeriv_gaussianReal m₁ v₁, rnDeriv_gaussianReal m₂ v₂] with x hx h₁ h₂
  have hp₁ : 0 < gaussianPDFReal m₁ v₁ x := gaussianPDFReal_pos m₁ v₁ x hv₁
  have hp₂ : 0 < gaussianPDFReal m₂ v₂ x := gaussianPDFReal_pos m₂ v₂ x hv₂
  have hv₁' : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂' : (0 : ℝ) < v₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  rw [llr, hx, h₁, h₂, ENNReal.toReal_div, toReal_gaussianPDF, toReal_gaussianPDF,
    Real.log_div hp₁.ne' hp₂.ne', gaussianPDFReal, gaussianPDFReal,
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_inv, Real.log_inv,
    Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) hv₁'.ne', Real.log_mul (by positivity) hv₂'.ne',
    Real.log_div hv₂'.ne' hv₁'.ne']
  ring

/-- For nonzero variances `v₁` and `v₂`, the log-likelihood ratio between `gaussianReal m₁ v₁` and
`gaussianReal m₂ v₂` agrees `gaussianReal m₁ v₁`-almost everywhere with the quadratic polynomial
`x ↦ 2⁻¹ * log (v₂ / v₁) - (x - m₁) ^ 2 / (2 * v₁) + (x - m₂) ^ 2 / (2 * v₂)`. -/
theorem llr_gaussianReal_ae (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    llr (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =ᵐ[gaussianReal m₁ v₁]
      fun x ↦ 2⁻¹ * Real.log ((v₂ : ℝ) / v₁) - (x - m₁) ^ 2 / (2 * v₁) +
        (x - m₂) ^ 2 / (2 * v₂) :=
  (gaussianReal_absolutelyContinuous m₁ hv₁).ae_le (llr_gaussianReal_ae_volume m₁ m₂ hv₁ hv₂)

/-- Under any Borel probability measure `P` on `ℝ` for which `id` belongs to `L²(P)`, every shifted
square `x ↦ (x - c) ^ 2` is integrable against `P`. -/
theorem integrable_sub_sq_of_memLp_two {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (c : ℝ) :
    Integrable (fun x ↦ (x - c) ^ 2) P :=
  (hP.sub (memLp_const c)).integrable_sq

/-- **Second-moment bias–variance identity**: for any Borel probability measure `P` on `ℝ` under
which `id` belongs to `L²(P)` and every center `c : ℝ`, the shifted second moment decomposes as
`∫ x, (x - c) ^ 2 ∂P = Var[id; P] + ((∫ x, x ∂P) - c) ^ 2`. -/
theorem integral_sub_sq_eq_variance_add_sq {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (c : ℝ) :
    ∫ x, (x - c) ^ 2 ∂P = Var[id; P] + ((∫ x, x ∂P) - c) ^ 2 := by
  have hint_x : Integrable (fun x : ℝ ↦ x) P := hP.integrable one_le_two
  have hint1 : Integrable (fun x : ℝ ↦ x ^ 2) P := hP.integrable_sq
  have hint2 : Integrable (fun x : ℝ ↦ 2 * c * x) P := hint_x.const_mul (2 * c)
  have hvar := variance_eq_sub hP
  simp only [id_eq, Pi.pow_apply] at hvar
  have hexp : ∀ x : ℝ, (x - c) ^ 2 = (x ^ 2 - 2 * c * x) + c ^ 2 := fun x ↦ by ring
  simp_rw [hexp]
  rw [integral_add (f := fun x ↦ x ^ 2 - 2 * c * x) (hint1.sub hint2) (integrable_const (c ^ 2)),
    integral_sub (f := fun x ↦ x ^ 2) (g := fun x ↦ 2 * c * x) hint1 hint2,
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith

private lemma integrable_quadratic_of_memLp_two {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    Integrable (fun x ↦ 2⁻¹ * Real.log ((v₂ : ℝ) / v₁) - (x - m₁) ^ 2 / (2 * v₁) +
      (x - m₂) ^ 2 / (2 * v₂)) P :=
  (((integrable_const _).sub ((integrable_sub_sq_of_memLp_two hP m₁).div_const _)).add
    ((integrable_sub_sq_of_memLp_two hP m₂).div_const _))

private lemma integral_quadratic_of_memLp_two {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    ∫ x, (2⁻¹ * Real.log ((v₂ : ℝ) / v₁) - (x - m₁) ^ 2 / (2 * v₁) +
        (x - m₂) ^ 2 / (2 * v₂)) ∂P =
      2⁻¹ * Real.log ((v₂ : ℝ) / v₁) -
        (Var[id; P] + ((∫ x, x ∂P) - m₁) ^ 2) / (2 * v₁) +
        (Var[id; P] + ((∫ x, x ∂P) - m₂) ^ 2) / (2 * v₂) := by
  have h1 := integrable_sub_sq_of_memLp_two hP m₁
  have h2 := integrable_sub_sq_of_memLp_two hP m₂
  rw [integral_add (f := fun x ↦ 2⁻¹ * Real.log ((v₂ : ℝ) / v₁) - (x - m₁) ^ 2 / (2 * v₁))
      ((integrable_const _).sub (h1.div_const _)) (h2.div_const _),
    integral_sub (integrable_const _) (h1.div_const _), integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_div, integral_div,
    integral_sub_sq_eq_variance_add_sq hP m₁, integral_sub_sq_eq_variance_add_sq hP m₂]

end LlrAndSecondMoments

/-! ### Closed-form relative entropy, boundary evaluations, and product Gaussians -/

section ClosedForm

/-- For nonzero variances `v₁` and `v₂`, the log-likelihood ratio
`llr (gaussianReal m₁ v₁) (gaussianReal m₂ v₂)` is integrable under `gaussianReal m₁ v₁`. -/
theorem integrable_llr_gaussianReal (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    Integrable (llr (gaussianReal m₁ v₁) (gaussianReal m₂ v₂)) (gaussianReal m₁ v₁) :=
  (integrable_congr (llr_gaussianReal_ae m₁ m₂ hv₁ hv₂)).mpr
    (integrable_quadratic_of_memLp_two (memLp_id_gaussianReal 2) m₁ m₂ v₁ v₂)

/-- Relative entropy between two nondegenerate univariate Gaussian measures on `ℝ` is finite. -/
theorem klDiv_gaussianReal_ne_top {m₁ m₂ : ℝ} {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    klDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) ≠ ∞ :=
  klDiv_ne_top (gaussianReal_absolutelyContinuous_gaussianReal m₁ m₂ hv₁ hv₂)
    (integrable_llr_gaussianReal m₁ m₂ hv₁ hv₂)

/-- Real-valued closed form for the Kullback–Leibler divergence between two nondegenerate
univariate Gaussian measures on `ℝ`:
`(klDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂)).toReal =
  2⁻¹ * (log (v₂ / v₁) + (v₁ + (m₁ - m₂) ^ 2) / v₂ - 1)`. -/
theorem toReal_klDiv_gaussianReal (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    (klDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂)).toReal =
      2⁻¹ * (Real.log ((v₂ : ℝ) / v₁) + ((v₁ : ℝ) + (m₁ - m₂) ^ 2) / v₂ - 1) := by
  have hac := gaussianReal_absolutelyContinuous_gaussianReal m₁ m₂ hv₁ hv₂
  have hv₁' : (v₁ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv₁
  have hv₂' : (v₂ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv₂
  rw [toReal_klDiv_of_measure_eq hac (by simp),
    integral_congr_ae (llr_gaussianReal_ae m₁ m₂ hv₁ hv₂),
    integral_quadratic_of_memLp_two (memLp_id_gaussianReal 2) m₁ m₂ v₁ v₂,
    variance_id_gaussianReal, integral_id_gaussianReal]
  field_simp [hv₁', hv₂']
  ring

/-- Extended-nonnegative closed form for the Kullback–Leibler divergence between two nondegenerate
univariate Gaussian measures on `ℝ`. -/
theorem klDiv_gaussianReal (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    klDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =
      ENNReal.ofReal (2⁻¹ * (Real.log ((v₂ : ℝ) / v₁) + ((v₁ : ℝ) + (m₁ - m₂) ^ 2) / v₂ - 1)) := by
  rw [← ENNReal.ofReal_toReal (klDiv_gaussianReal_ne_top hv₁ hv₂),
    toReal_klDiv_gaussianReal m₁ m₂ hv₁ hv₂]

/-- Real-valued closed form for the symmetric (Jeffreys) divergence sum of two nondegenerate
univariate Gaussian measures on `ℝ`:
`(klDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) +
  klDiv (gaussianReal m₂ v₂) (gaussianReal m₁ v₁)).toReal =
  ((v₁ - v₂) ^ 2 + (v₁ + v₂) * (m₁ - m₂) ^ 2) / (2 * v₁ * v₂)`. -/
theorem toReal_klDiv_gaussianReal_add_symm (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    (klDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) +
        klDiv (gaussianReal m₂ v₂) (gaussianReal m₁ v₁)).toReal =
      (((v₁ : ℝ) - v₂) ^ 2 + ((v₁ : ℝ) + v₂) * (m₁ - m₂) ^ 2) / (2 * v₁ * v₂) := by
  have hv₁' : (v₁ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv₁
  have hv₂' : (v₂ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv₂
  rw [ENNReal.toReal_add (klDiv_gaussianReal_ne_top hv₁ hv₂) (klDiv_gaussianReal_ne_top hv₂ hv₁),
    toReal_klDiv_gaussianReal m₁ m₂ hv₁ hv₂, toReal_klDiv_gaussianReal m₂ m₁ hv₂ hv₁,
    Real.log_div hv₂' hv₁', Real.log_div hv₁' hv₂']
  field_simp [hv₁', hv₂']
  ring

/-- Extended-nonnegative closed form for the symmetric (Jeffreys) divergence sum of two
nondegenerate univariate Gaussian measures on `ℝ`. -/
theorem klDiv_gaussianReal_add_symm (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    klDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) +
        klDiv (gaussianReal m₂ v₂) (gaussianReal m₁ v₁) =
      ENNReal.ofReal
        ((((v₁ : ℝ) - v₂) ^ 2 + ((v₁ : ℝ) + v₂) * (m₁ - m₂) ^ 2) / (2 * v₁ * v₂)) := by
  have hne : klDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) +
      klDiv (gaussianReal m₂ v₂) (gaussianReal m₁ v₁) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨klDiv_gaussianReal_ne_top hv₁ hv₂, klDiv_gaussianReal_ne_top hv₂ hv₁⟩
  rw [← ENNReal.ofReal_toReal hne, toReal_klDiv_gaussianReal_add_symm m₁ m₂ hv₁ hv₂]

/-- Jeffreys divergence between two nondegenerate univariate Gaussian measures on `ℝ` is finite. -/
theorem jeffreysDiv_gaussianReal_ne_top {m₁ m₂ : ℝ} {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    jeffreysDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) ≠ ∞ :=
  jeffreysDiv_ne_top (gaussianReal_absolutelyContinuous_gaussianReal m₁ m₂ hv₁ hv₂)
    (gaussianReal_absolutelyContinuous_gaussianReal m₂ m₁ hv₂ hv₁)
    (integrable_llr_gaussianReal m₁ m₂ hv₁ hv₂)
    (integrable_llr_gaussianReal m₂ m₁ hv₂ hv₁)

/-- Closed-form Jeffreys divergence between two nondegenerate univariate Gaussian measures on `ℝ`:
`jeffreysDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =
  ENNReal.ofReal (((v₁ - v₂) ^ 2 + (v₁ + v₂) * (m₁ - m₂) ^ 2) / (2 * v₁ * v₂))`. -/
theorem jeffreysDiv_gaussianReal (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    jeffreysDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =
      ENNReal.ofReal
        ((((v₁ : ℝ) - v₂) ^ 2 + ((v₁ : ℝ) + v₂) * (m₁ - m₂) ^ 2) / (2 * v₁ * v₂)) := by
  rw [jeffreysDiv_def, klDiv_gaussianReal_add_symm m₁ m₂ hv₁ hv₂]

/-- Real-valued closed-form Jeffreys divergence between two nondegenerate univariate Gaussian
measures on `ℝ`. -/
theorem toReal_jeffreysDiv_gaussianReal (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    (jeffreysDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂)).toReal =
      (((v₁ : ℝ) - v₂) ^ 2 + ((v₁ : ℝ) + v₂) * (m₁ - m₂) ^ 2) / (2 * v₁ * v₂) := by
  rw [jeffreysDiv_def, toReal_klDiv_gaussianReal_add_symm m₁ m₂ hv₁ hv₂]

/-- Real-valued equal-variance specialization: for common variance `v ≠ 0`,
`(klDiv (gaussianReal m₁ v) (gaussianReal m₂ v)).toReal = (m₁ - m₂) ^ 2 / (2 * v)`. -/
theorem toReal_klDiv_gaussianReal_same_var (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (klDiv (gaussianReal m₁ v) (gaussianReal m₂ v)).toReal = (m₁ - m₂) ^ 2 / (2 * v) := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  rw [toReal_klDiv_gaussianReal m₁ m₂ hv hv, div_self hv', Real.log_one, zero_add]
  field_simp [hv']
  ring

/-- Extended-nonnegative equal-variance specialization: for common variance `v ≠ 0`,
`klDiv (gaussianReal m₁ v) (gaussianReal m₂ v) = ENNReal.ofReal ((m₁ - m₂) ^ 2 / (2 * v))`. -/
theorem klDiv_gaussianReal_same_var (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    klDiv (gaussianReal m₁ v) (gaussianReal m₂ v) =
      ENNReal.ofReal ((m₁ - m₂) ^ 2 / (2 * v)) := by
  rw [← ENNReal.ofReal_toReal (klDiv_gaussianReal_ne_top hv hv),
    toReal_klDiv_gaussianReal_same_var m₁ m₂ hv]

/-- Degenerate-left boundary evaluation: a point mass `gaussianReal m₁ 0` has infinite relative
entropy against any nondegenerate Gaussian `gaussianReal m₂ v₂` (`v₂ ≠ 0`). -/
theorem klDiv_gaussianReal_zero_left (m₁ m₂ : ℝ) {v₂ : ℝ≥0} (hv₂ : v₂ ≠ 0) :
    klDiv (gaussianReal m₁ 0) (gaussianReal m₂ v₂) = ∞ := by
  apply klDiv_of_not_ac
  intro hac
  have h0 : gaussianReal m₂ v₂ {m₁} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := m₂) hv₂
    exact measure_singleton m₁
  have h1 : gaussianReal m₁ 0 {m₁} = 1 := by simp
  exact one_ne_zero (h1.symm.trans (hac h0))

/-- Degenerate-right boundary evaluation: any nondegenerate Gaussian `gaussianReal m₁ v₁`
(`v₁ ≠ 0`) has infinite relative entropy against a point mass `gaussianReal m₂ 0`. -/
theorem klDiv_gaussianReal_zero_right (m₁ m₂ : ℝ) {v₁ : ℝ≥0} (hv₁ : v₁ ≠ 0) :
    klDiv (gaussianReal m₁ v₁) (gaussianReal m₂ 0) = ∞ := by
  apply klDiv_of_not_ac
  intro hac
  have h0 : gaussianReal m₂ 0 ({m₂}ᶜ) = 0 := by simp
  have h1 : gaussianReal m₁ v₁ ({m₂}ᶜ) = 1 := by
    have := nullSingletonClass_gaussianReal (μ := m₁) hv₁
    rw [prob_compl_eq_one_sub (measurableSet_singleton m₂), measure_singleton, tsub_zero]
  exact one_ne_zero (h1.symm.trans (hac h0))

/-- Doubly degenerate boundary evaluation: between two zero-variance Gaussians (Dirac masses),
the relative entropy is `0` when the means coincide and `∞` otherwise. -/
theorem klDiv_gaussianReal_zero_zero (m₁ m₂ : ℝ) :
    klDiv (gaussianReal m₁ 0) (gaussianReal m₂ 0) = if m₁ = m₂ then 0 else ∞ := by
  split_ifs with h
  · subst h
    exact klDiv_self _
  · apply klDiv_of_not_ac
    intro hac
    have h0 : gaussianReal m₂ 0 {m₁} = 0 := by simp [h]
    have h1 : gaussianReal m₁ 0 {m₁} = 1 := by simp
    exact one_ne_zero (h1.symm.trans (hac h0))

/-- Exact characterization of finiteness of `klDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂)`
across all mean and variance parameters: the divergence is finite if and only if either both
variances are nonzero or both variances vanish and the means coincide. -/
theorem klDiv_gaussianReal_ne_top_iff {m₁ m₂ : ℝ} {v₁ v₂ : ℝ≥0} :
    klDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) ≠ ∞ ↔
      (v₁ ≠ 0 ∧ v₂ ≠ 0) ∨ (v₁ = 0 ∧ v₂ = 0 ∧ m₁ = m₂) := by
  rcases eq_or_ne v₁ 0 with rfl | hv₁
  · rcases eq_or_ne v₂ 0 with rfl | hv₂
    · rw [klDiv_gaussianReal_zero_zero]
      by_cases hm : m₁ = m₂ <;> simp [hm]
    · rw [klDiv_gaussianReal_zero_left m₁ m₂ hv₂]
      simp [hv₂]
  · rcases eq_or_ne v₂ 0 with rfl | hv₂
    · rw [klDiv_gaussianReal_zero_right m₁ m₂ hv₁]
      simp [hv₁]
    · simp [klDiv_gaussianReal_ne_top hv₁ hv₂, hv₁, hv₂]

/-- Closed-form Kullback–Leibler divergence between two finite product Gaussian measures
`Measure.pi fun i ↦ gaussianReal (m₁ i) (v₁ i)` and
`Measure.pi fun i ↦ gaussianReal (m₂ i) (v₂ i)` with coordinatewise nonzero variances. -/
theorem klDiv_pi_gaussianReal {ι : Type*} [Fintype ι] (m₁ m₂ : ι → ℝ) {v₁ v₂ : ι → ℝ≥0}
    (hv₁ : ∀ i, v₁ i ≠ 0) (hv₂ : ∀ i, v₂ i ≠ 0) :
    klDiv (Measure.pi fun i ↦ gaussianReal (m₁ i) (v₁ i))
        (Measure.pi fun i ↦ gaussianReal (m₂ i) (v₂ i)) =
      ENNReal.ofReal (2⁻¹ * ∑ i, (Real.log ((v₂ i : ℝ) / v₁ i) +
        ((v₁ i : ℝ) + (m₁ i - m₂ i) ^ 2) / v₂ i - 1)) := by
  rw [klDiv_pi_eq_multiInfo_add_sum, multiInfo_pi, zero_add]
  have hcoord : ∀ i : ι,
      klDiv ((Measure.pi fun j ↦ gaussianReal (m₁ j) (v₁ j)).map (Function.eval i))
          (gaussianReal (m₂ i) (v₂ i)) =
        ENNReal.ofReal (2⁻¹ * (Real.log ((v₂ i : ℝ) / v₁ i) +
          ((v₁ i : ℝ) + (m₁ i - m₂ i) ^ 2) / v₂ i - 1)) := fun i ↦ by
    rw [(measurePreserving_eval (fun j ↦ gaussianReal (m₁ j) (v₁ j)) i).map_eq,
      klDiv_gaussianReal (m₁ i) (m₂ i) (hv₁ i) (hv₂ i)]
  have hnn : ∀ i ∈ (Finset.univ : Finset ι),
      0 ≤ 2⁻¹ * (Real.log ((v₂ i : ℝ) / v₁ i) +
        ((v₁ i : ℝ) + (m₁ i - m₂ i) ^ 2) / v₂ i - 1) := fun i _ ↦ by
    rw [← toReal_klDiv_gaussianReal (m₁ i) (m₂ i) (hv₁ i) (hv₂ i)]
    exact ENNReal.toReal_nonneg
  simp_rw [hcoord]
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg hnn]

/-- Finite product Gaussian measures with coordinatewise nonzero variances have finite relative
entropy. -/
theorem klDiv_pi_gaussianReal_ne_top {ι : Type*} [Fintype ι] (m₁ m₂ : ι → ℝ) {v₁ v₂ : ι → ℝ≥0}
    (hv₁ : ∀ i, v₁ i ≠ 0) (hv₂ : ∀ i, v₂ i ≠ 0) :
    klDiv (Measure.pi fun i ↦ gaussianReal (m₁ i) (v₁ i))
        (Measure.pi fun i ↦ gaussianReal (m₂ i) (v₂ i)) ≠ ∞ := by
  rw [klDiv_pi_gaussianReal m₁ m₂ hv₁ hv₂]
  exact ENNReal.ofReal_ne_top

/-- Real-valued closed-form Kullback–Leibler divergence between two finite product Gaussian
measures with coordinatewise nonzero variances. -/
theorem toReal_klDiv_pi_gaussianReal {ι : Type*} [Fintype ι] (m₁ m₂ : ι → ℝ) {v₁ v₂ : ι → ℝ≥0}
    (hv₁ : ∀ i, v₁ i ≠ 0) (hv₂ : ∀ i, v₂ i ≠ 0) :
    (klDiv (Measure.pi fun i ↦ gaussianReal (m₁ i) (v₁ i))
        (Measure.pi fun i ↦ gaussianReal (m₂ i) (v₂ i))).toReal =
      2⁻¹ * ∑ i, (Real.log ((v₂ i : ℝ) / v₁ i) +
        ((v₁ i : ℝ) + (m₁ i - m₂ i) ^ 2) / v₂ i - 1) := by
  have hnn : 0 ≤ 2⁻¹ * ∑ i, (Real.log ((v₂ i : ℝ) / v₁ i) +
      ((v₁ i : ℝ) + (m₁ i - m₂ i) ^ 2) / v₂ i - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [← toReal_klDiv_gaussianReal (m₁ i) (m₂ i) (hv₁ i) (hv₂ i)]
    exact ENNReal.toReal_nonneg
  rw [klDiv_pi_gaussianReal m₁ m₂ hv₁ hv₂, ENNReal.toReal_ofReal hnn]

end ClosedForm

/-! ### Gaussian Pythagorean identity and moment-projection optimality -/

section PythagoreanMinimization

/-- **Gaussian Pythagorean identity** (parameterized form): for any Borel probability measure `P`
on `ℝ` with `MemLp id 2 P`, mean `m = ∫ x, x ∂P`, and nonzero variance `v` (`Var[id; P] = v`), and
every nondegenerate reference Gaussian `gaussianReal m₀ v₀` (`v₀ ≠ 0`),
`klDiv P (gaussianReal m₀ v₀) =
  klDiv P (gaussianReal m v) + klDiv (gaussianReal m v) (gaussianReal m₀ v₀)`. -/
theorem klDiv_eq_klDiv_gaussianReal_add {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hm : ∫ x, x ∂P = m) (hvar : Var[id; P] = v)
    (m₀ : ℝ) {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) :
    klDiv P (gaussianReal m₀ v₀) =
      klDiv P (gaussianReal m v) + klDiv (gaussianReal m v) (gaussianReal m₀ v₀) := by
  by_cases hac : P ≪ gaussianReal m v
  · have hac₀ := gaussianReal_absolutelyContinuous_gaussianReal m m₀ hv hv₀
    have hllr_ae := llr_gaussianReal_ae m m₀ hv hv₀
    have hllr_P : llr (gaussianReal m v) (gaussianReal m₀ v₀) =ᵐ[P]
        fun x ↦ 2⁻¹ * Real.log ((v₀ : ℝ) / v) - (x - m) ^ 2 / (2 * v) +
          (x - m₀) ^ 2 / (2 * v₀) := hac.ae_le hllr_ae
    have hint_P : Integrable (llr (gaussianReal m v) (gaussianReal m₀ v₀)) P :=
      (integrable_congr hllr_P).mpr (integrable_quadratic_of_memLp_two hP m m₀ v v₀)
    have hint_N : Integrable (llr (gaussianReal m v) (gaussianReal m₀ v₀)) (gaussianReal m v) :=
      integrable_llr_gaussianReal m m₀ hv hv₀
    refine TauCeti.klDiv_eq_klDiv_add_klDiv hac hac₀ hint_P hint_N ?_
    rw [integral_congr_ae hllr_P, integral_congr_ae hllr_ae,
      integral_quadratic_of_memLp_two hP m m₀ v v₀,
      integral_quadratic_of_memLp_two (memLp_id_gaussianReal 2) m m₀ v v₀,
      hm, hvar, integral_id_gaussianReal, variance_id_gaussianReal]
  · have hac' : ¬ P ≪ gaussianReal m₀ v₀ := fun h ↦
      hac (h.trans (gaussianReal_absolutelyContinuous_gaussianReal m₀ m hv₀ hv))
    rw [klDiv_of_not_ac hac', klDiv_of_not_ac hac, top_add]

/-- **Gaussian Pythagorean identity** (direct moment form): for any Borel probability measure `P`
on `ℝ` with `MemLp id 2 P` and strictly positive variance `0 < Var[id; P]`, and every
nondegenerate reference Gaussian `gaussianReal m₀ v₀` (`v₀ ≠ 0`),
`klDiv P (gaussianReal m₀ v₀)` decomposes into `klDiv P` against the moment-matched Gaussian
`gaussianReal (∫ x, x ∂P) (Real.toNNReal Var[id; P])` plus the divergence between the two
Gaussians. -/
theorem klDiv_eq_klDiv_gaussianReal_variance_add {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (hvar : 0 < Var[id; P]) (m₀ : ℝ) {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) :
    klDiv P (gaussianReal m₀ v₀) =
      klDiv P (gaussianReal (∫ x, x ∂P) (Real.toNNReal Var[id; P])) +
        klDiv (gaussianReal (∫ x, x ∂P) (Real.toNNReal Var[id; P])) (gaussianReal m₀ v₀) :=
  klDiv_eq_klDiv_gaussianReal_add hP (Real.toNNReal_pos.mpr hvar).ne' rfl
    (Real.coe_toNNReal _ hvar.le).symm m₀ hv₀

/-- **Minimum-relative-entropy optimality of Gaussian laws** (parameterized form): among all Borel
probability measures `P` on `ℝ` with `MemLp id 2 P`, mean `m`, and nonzero variance `v`, the
Gaussian law `gaussianReal m v` minimizes `klDiv · (gaussianReal m₀ v₀)` for every nondegenerate
reference Gaussian `gaussianReal m₀ v₀`. -/
theorem klDiv_gaussianReal_le_klDiv {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hm : ∫ x, x ∂P = m) (hvar : Var[id; P] = v)
    (m₀ : ℝ) {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) :
    klDiv (gaussianReal m v) (gaussianReal m₀ v₀) ≤ klDiv P (gaussianReal m₀ v₀) := by
  rw [klDiv_eq_klDiv_gaussianReal_add hP hv hm hvar m₀ hv₀]
  exact le_add_self

/-- **Minimum-relative-entropy optimality of Gaussian laws** (direct moment form): for any Borel
probability measure `P` on `ℝ` with `MemLp id 2 P` and `0 < Var[id; P]`, the moment-matched
Gaussian `gaussianReal (∫ x, x ∂P) (Real.toNNReal Var[id; P])` has no larger relative entropy
against `gaussianReal m₀ v₀` (`v₀ ≠ 0`) than `P`. -/
theorem klDiv_gaussianReal_variance_le_klDiv {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (hvar : 0 < Var[id; P]) (m₀ : ℝ) {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) :
    klDiv (gaussianReal (∫ x, x ∂P) (Real.toNNReal Var[id; P])) (gaussianReal m₀ v₀) ≤
      klDiv P (gaussianReal m₀ v₀) :=
  klDiv_gaussianReal_le_klDiv hP (Real.toNNReal_pos.mpr hvar).ne' rfl
    (Real.coe_toNNReal _ hvar.le).symm m₀ hv₀

/-- **Unique attainment in Gaussian minimum-relative-entropy projection** (parameterized form):
when `klDiv P (gaussianReal m₀ v₀) ≠ ∞`, a square-integrable probability measure `P` with mean `m`
and nonzero variance `v` attains the Gaussian lower bound
`klDiv (gaussianReal m v) (gaussianReal m₀ v₀)` if and only if `P = gaussianReal m v`. -/
theorem klDiv_eq_klDiv_gaussianReal_iff {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hm : ∫ x, x ∂P = m) (hvar : Var[id; P] = v)
    {m₀ : ℝ} {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) (hfin : klDiv P (gaussianReal m₀ v₀) ≠ ∞) :
    klDiv P (gaussianReal m₀ v₀) = klDiv (gaussianReal m v) (gaussianReal m₀ v₀) ↔
      P = gaussianReal m v := by
  refine ⟨fun heq ↦ ?_, fun hP_eq ↦ by rw [hP_eq]⟩
  have hne : klDiv (gaussianReal m v) (gaussianReal m₀ v₀) ≠ ∞ := by
    rw [← heq]
    exact hfin
  rw [klDiv_eq_klDiv_gaussianReal_add hP hv hm hvar m₀ hv₀] at heq
  nth_rw 2 [← zero_add (klDiv (gaussianReal m v) (gaussianReal m₀ v₀))] at heq
  exact klDiv_eq_zero_iff.mp ((ENNReal.add_left_inj hne).mp heq)

/-- **Unique attainment in Gaussian minimum-relative-entropy projection** (direct moment form):
when `klDiv P (gaussianReal m₀ v₀) ≠ ∞` and `0 < Var[id; P]`, equality in the Gaussian lower bound
holds if and only if `P = gaussianReal (∫ x, x ∂P) (Real.toNNReal Var[id; P])`. -/
theorem klDiv_eq_klDiv_gaussianReal_variance_iff {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (hvar : 0 < Var[id; P]) {m₀ : ℝ} {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0)
    (hfin : klDiv P (gaussianReal m₀ v₀) ≠ ∞) :
    klDiv P (gaussianReal m₀ v₀) =
        klDiv (gaussianReal (∫ x, x ∂P) (Real.toNNReal Var[id; P])) (gaussianReal m₀ v₀) ↔
      P = gaussianReal (∫ x, x ∂P) (Real.toNNReal Var[id; P]) :=
  klDiv_eq_klDiv_gaussianReal_iff hP (Real.toNNReal_pos.mpr hvar).ne' rfl
    (Real.coe_toNNReal _ hvar.le).symm hv₀ hfin

end PythagoreanMinimization

/-! ### Domain-authentic non-vacuity witnesses -/

section Witnesses

/-- Symmetric two-component Gaussian mixture
`(2⁻¹ : ℝ≥0) • gaussianReal (-1) 1 + (2⁻¹ : ℝ≥0) • gaussianReal 1 1` on `ℝ`, a bimodal
non-Gaussian Borel probability measure with mean `0`, variance `2`, and finite relative entropy
against `gaussianReal 0 1`. -/
noncomputable def symmetricGaussianMixture : Measure ℝ :=
  (2⁻¹ : ℝ≥0) • gaussianReal (-1) 1 + (2⁻¹ : ℝ≥0) • gaussianReal 1 1

/-- Definitional unfolding of `symmetricGaussianMixture`. -/
theorem symmetricGaussianMixture_def :
    symmetricGaussianMixture =
      (2⁻¹ : ℝ≥0) • gaussianReal (-1) 1 + (2⁻¹ : ℝ≥0) • gaussianReal 1 1 :=
  (rfl)

/-- `symmetricGaussianMixture` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureSymmetricGaussianMixture :
    IsProbabilityMeasure symmetricGaussianMixture where
  measure_univ := by
    have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by norm_num
    rw [symmetricGaussianMixture_def, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      measure_univ, measure_univ, ← add_smul, hhalf, one_smul]

/-- The identity map is square-integrable under `symmetricGaussianMixture`. -/
theorem memLp_id_symmetricGaussianMixture :
    MemLp id 2 symmetricGaussianMixture := by
  have h1 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal (-1) 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 1 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id, symmetricGaussianMixture_def]
  exact h1.smul_measure_nnreal.add_measure h2.smul_measure_nnreal

/-- `symmetricGaussianMixture` is centered (`∫ x, x ∂symmetricGaussianMixture = 0`). -/
@[simp, grind =]
theorem integral_id_symmetricGaussianMixture :
    ∫ x, x ∂symmetricGaussianMixture = 0 := by
  have h1 : Integrable (fun x : ℝ ↦ x) (gaussianReal (-1) 1) :=
    (memLp_id_gaussianReal 2).integrable one_le_two
  have h2 : Integrable (fun x : ℝ ↦ x) (gaussianReal 1 1) :=
    (memLp_id_gaussianReal 2).integrable one_le_two
  rw [symmetricGaussianMixture_def,
    integral_add_measure h1.smul_measure_nnreal h2.smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_id_gaussianReal, integral_id_gaussianReal]
  simp [NNReal.smul_def]

/-- `symmetricGaussianMixture` has variance `2` (`1` within-component variance plus `1`
between-component variance). -/
@[simp, grind =]
theorem variance_id_symmetricGaussianMixture :
    Var[id; symmetricGaussianMixture] = 2 := by
  have h1 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal (-1) 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 1 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [variance_eq_sub memLp_id_symmetricGaussianMixture]
  simp only [id_eq, Pi.pow_apply, integral_id_symmetricGaussianMixture]
  rw [symmetricGaussianMixture_def,
    integral_add_measure h1.smul_measure_nnreal h2.smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    TauCeti.Probability.integral_sq_gaussianReal,
    TauCeti.Probability.integral_sq_gaussianReal]
  norm_num [NNReal.smul_def]

/-- `symmetricGaussianMixture` is genuinely non-Gaussian: it does not equal its moment-matched
Gaussian law `gaussianReal 0 2`. -/
theorem symmetricGaussianMixture_ne_gaussianReal :
    symmetricGaussianMixture ≠ gaussianReal 0 2 := by
  intro heq
  have hmgf := congrFun (congrArg (mgf id) heq) 2
  have hexp1 : Integrable (fun x : ℝ ↦ Real.exp (2 * x)) (gaussianReal (-1) 1) :=
    integrable_exp_mul_gaussianReal 2
  have hexp2 : Integrable (fun x : ℝ ↦ Real.exp (2 * x)) (gaussianReal 1 1) :=
    integrable_exp_mul_gaussianReal 2
  rw [mgf_id_gaussianReal] at hmgf
  change ∫ x, Real.exp (2 * x) ∂symmetricGaussianMixture =
    Real.exp (0 * 2 + (2 : ℝ≥0) * 2 ^ 2 / 2) at hmgf
  rw [symmetricGaussianMixture_def,
    integral_add_measure hexp1.smul_measure_nnreal hexp2.smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure] at hmgf
  have hm1 := congrFun (mgf_id_gaussianReal (μ := -1) (v := 1)) 2
  have hm2 := congrFun (mgf_id_gaussianReal (μ := 1) (v := 1)) 2
  change ∫ x, Real.exp (2 * x) ∂gaussianReal (-1) 1 = _ at hm1
  change ∫ x, Real.exp (2 * x) ∂gaussianReal 1 1 = _ at hm2
  rw [hm1, hm2] at hmgf
  simp only [NNReal.smul_def, NNReal.coe_inv, NNReal.coe_ofNat, NNReal.coe_one, smul_eq_mul] at hmgf
  have h0 : (-1 : ℝ) * 2 + 1 * 2 ^ 2 / 2 = 0 := by norm_num
  have h4 : (1 : ℝ) * 2 + 1 * 2 ^ 2 / 2 = 4 := by norm_num
  have h4' : (0 : ℝ) * 2 + 2 * 2 ^ 2 / 2 = 4 := by norm_num
  rw [h0, h4, h4', Real.exp_zero] at hmgf
  have hexp4 : 1 < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num)
  linarith

/-- `symmetricGaussianMixture` has finite relative entropy against `gaussianReal 0 1`. -/
theorem klDiv_symmetricGaussianMixture_ne_top :
    klDiv symmetricGaussianMixture (gaussianReal 0 1) ≠ ∞ := by
  have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by norm_num
  have hle := TauCeti.klDiv_smul_add_smul_le (μ := gaussianReal (-1) 1) (ν := gaussianReal 1 1)
    (ρ := gaussianReal 0 1) hhalf
  rw [← symmetricGaussianMixture_def] at hle
  refine ne_top_of_le_ne_top ?_ hle
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (klDiv_gaussianReal_ne_top one_ne_zero one_ne_zero),
      ENNReal.mul_ne_top ENNReal.coe_ne_top (klDiv_gaussianReal_ne_top one_ne_zero one_ne_zero)⟩

/-- Domain-authentic non-vacuity witness on `ℝ` exercising both directions of the finite-KL
optimality characterization: there exist both a non-Gaussian Borel probability measure `P` with
`MemLp id 2 P`, mean `0`, variance `2`, finite KL divergence `klDiv P (gaussianReal 0 1) < ∞`,
and strict excess `klDiv (gaussianReal 0 2) (gaussianReal 0 1) < klDiv P (gaussianReal 0 1)`, and
a Borel probability measure `Q` with the same mean and variance attaining equality. -/
theorem exists_nonGaussian_klDiv_gaussianReal_lt :
    (∃ P : Measure ℝ, IsProbabilityMeasure P ∧ MemLp id 2 P ∧
      (∫ x, x ∂P = 0) ∧ Var[id; P] = 2 ∧ P ≠ gaussianReal 0 2 ∧
      0 < klDiv P (gaussianReal 0 2) ∧
      klDiv (gaussianReal 0 2) (gaussianReal 0 1) < klDiv P (gaussianReal 0 1) ∧
      klDiv P (gaussianReal 0 1) < ∞) ∧
    (∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ MemLp id 2 Q ∧
      (∫ x, x ∂Q = 0) ∧ Var[id; Q] = 2 ∧
      klDiv Q (gaussianReal 0 1) = klDiv (gaussianReal 0 2) (gaussianReal 0 1) ∧
      klDiv Q (gaussianReal 0 1) < ∞) := by
  have hv2 : (2 : ℝ≥0) ≠ 0 := two_ne_zero
  refine ⟨⟨symmetricGaussianMixture, inferInstance, memLp_id_symmetricGaussianMixture,
    integral_id_symmetricGaussianMixture, variance_id_symmetricGaussianMixture,
    symmetricGaussianMixture_ne_gaussianReal, ?_, ?_,
    klDiv_symmetricGaussianMixture_ne_top.lt_top⟩,
    ⟨gaussianReal 0 2, inferInstance, memLp_id_gaussianReal 2, integral_id_gaussianReal,
      by simp, rfl, (klDiv_gaussianReal_ne_top hv2 one_ne_zero).lt_top⟩⟩
  · rw [pos_iff_ne_zero, ne_eq, klDiv_eq_zero_iff]
    exact symmetricGaussianMixture_ne_gaussianReal
  · refine lt_of_le_of_ne
      (klDiv_gaussianReal_le_klDiv memLp_id_symmetricGaussianMixture hv2
        integral_id_symmetricGaussianMixture variance_id_symmetricGaussianMixture 0 one_ne_zero)
      fun heq ↦ symmetricGaussianMixture_ne_gaussianReal ?_
    exact (klDiv_eq_klDiv_gaussianReal_iff memLp_id_symmetricGaussianMixture hv2
      integral_id_symmetricGaussianMixture variance_id_symmetricGaussianMixture one_ne_zero
      klDiv_symmetricGaussianMixture_ne_top).mp heq.symm

end Witnesses

end InformationTheory
