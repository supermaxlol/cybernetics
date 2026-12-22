/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/InformationTheory/KullbackLeibler/BinaryJeffreys.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import OpenWorldRecursiveViability.Upstream.LambertW
import OpenWorldRecursiveViability.Upstream.DivergenceBounds
import OpenWorldRecursiveViability.Upstream.JointConvexity
import Mathlib.Probability.ProductMeasure

import OpenWorldRecursiveViability.Upstream.MutualInformation
import OpenWorldRecursiveViability.Upstream.TauKullbackLeiblerChainRule

/-!
# Binary Jeffreys Divergence, Two-Regime Sandwiches, Lambert-W Inversion, and Product Tensorization

This module develops the scalar binary Jeffreys (symmetrized Kullback–Leibler) divergence on
`unitInterval`, its interior closed form, monotonicity, continuity, and intermediate-value
solvability, its directional asymmetry and two-regime analytic sandwiches on `(0, 1/2]`, a
Lambert-$W$ inversion bridge for $x \log x = z$, and exact finite and infinite product
tensorization of `InformationTheory.klDiv` and `InformationTheory.jeffreysDiv`.

## Main declarations

* Core API & boundaries: `InformationTheory.binaryJeffreys`, `binaryJeffreys_def`,
  `binaryJeffreys_eq_add`, `binaryJeffreys_self`, `binaryJeffreys_comm`, `binaryJeffreys_symm`,
  `binaryJeffreys_eq_zero_iff`, `binaryJeffreys_zero_right`, `binaryJeffreys_one_right`,
  `binaryJeffreys_zero_left`, `binaryJeffreys_one_left`, `binaryJeffreys_of_mem_Ioo`,
  `binaryJeffreys_ne_top_of_mem_Ioo`, `toReal_binaryJeffreys_of_mem_Ioo`,
  `ofReal_four_mul_sq_sub_le_binaryJeffreys`.
* Monotonicity, continuity & IVT: `strictMonoOn_toReal_binaryJeffreys`,
  `strictAntiOn_toReal_binaryJeffreys`, `continuousOn_toReal_binaryJeffreys`,
  `exists_toReal_binaryJeffreys_eq`.
* Asymmetry & quadratic/sparse-log sandwiches: `binaryKL_le_binaryKL_swap_of_le_half`,
  `sq_sub_mul_inv_add_inv_le_toReal_binaryJeffreys`,
  `toReal_binaryJeffreys_le_sq_sub_mul_inv_add_inv`, `sq_sub_div_le_toReal_binaryJeffreys`,
  `toReal_binaryJeffreys_le_two_mul_sq_sub_div`, `mul_log_div_le_toReal_binaryJeffreys`,
  `half_mul_log_div_le_toReal_binaryJeffreys`, `toReal_binaryJeffreys_le_two_mul_log_div`,
  `toReal_binaryJeffreys_le_four_mul_log_div`.
* Lambert-$W$ inversion: `exp_lambertW_le_of_le_mul_log`, `div_log_le_of_le_mul_log`,
  `div_log_le_of_mul_log_eq`.
* Product tensorization & non-vacuity: `klDiv_pi_eq_sum`, `klDiv_pi_const`,
  `klDiv_infinitePi_eq_sum_of_eq_notMem`, `jeffreysDiv_infinitePi_eq_sum_of_eq_notMem`,
  `klDiv_infinitePi_eq_sum_of_eq_ge`, `exists_binaryJeffreys_pos_lt_top`,
  `binaryJeffreys_zero_one`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal unitInterval

namespace InformationTheory

/-! ### Binary Jeffreys divergence on `unitInterval` -/

section BinaryJeffreys

/-- The **binary Jeffreys divergence** between `p, q : unitInterval`, defined as the symmetrized
Kullback–Leibler divergence between the corresponding Bernoulli measures on `Bool`. -/
noncomputable def binaryJeffreys (p q : unitInterval) : ℝ≥0∞ :=
  jeffreysDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q)

/-- Definitional unfolding of `binaryJeffreys` in terms of `jeffreysDiv` and `bernoulliMeasure`. -/
theorem binaryJeffreys_def (p q : unitInterval) :
    binaryJeffreys p q =
      jeffreysDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q) := by rfl

/-- Decomposition of binary Jeffreys divergence as `binaryKL p q + binaryKL q p`. -/
theorem binaryJeffreys_eq_add (p q : unitInterval) :
    binaryJeffreys p q = binaryKL p q + binaryKL q p := by
  rw [binaryJeffreys_def, jeffreysDiv_def, binaryKL_def, binaryKL_def]

/-- The binary Jeffreys divergence from any parameter `p` to itself vanishes. -/
@[simp, grind =]
theorem binaryJeffreys_self (p : unitInterval) : binaryJeffreys p p = 0 := by
  simp [binaryJeffreys_eq_add]

/-- Symmetry of binary Jeffreys divergence: $d_{\mathrm{J}}(p, q) = d_{\mathrm{J}}(q, p)$. -/
theorem binaryJeffreys_comm (p q : unitInterval) : binaryJeffreys p q = binaryJeffreys q p := by
  rw [binaryJeffreys_eq_add, binaryJeffreys_eq_add, add_comm]

/-- Reflection symmetry of binary Jeffreys divergence under `p ↦ 1 - p`. -/
theorem binaryJeffreys_symm (p q : unitInterval) :
    binaryJeffreys (unitInterval.symm p) (unitInterval.symm q) = binaryJeffreys p q := by
  rw [binaryJeffreys_eq_add, binaryJeffreys_eq_add, binaryKL_symm, binaryKL_symm]

/-- Binary Jeffreys divergence vanishes if and only if the two parameters coincide. -/
@[simp, grind =]
theorem binaryJeffreys_eq_zero_iff {p q : unitInterval} : binaryJeffreys p q = 0 ↔ p = q := by
  rw [binaryJeffreys_eq_add, add_eq_zero, binaryKL_eq_zero_iff, binaryKL_eq_zero_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm⟩⟩

/-- Boundary evaluation of `binaryJeffreys p 0`: zero at `p = 0` and `∞` for `p ≠ 0`. -/
theorem binaryJeffreys_zero_right (p : unitInterval) :
    binaryJeffreys p 0 = if p = 0 then 0 else ∞ := by
  split_ifs with hp
  · subst hp; exact binaryJeffreys_self 0
  · rw [binaryJeffreys_eq_add, binaryKL_zero_right, ite_eq_right_iff.mpr fun h ↦ (hp h).elim,
      top_add]

/-- Boundary evaluation of `binaryJeffreys p 1`: zero at `p = 1` and `∞` for `p ≠ 1`. -/
theorem binaryJeffreys_one_right (p : unitInterval) :
    binaryJeffreys p 1 = if p = 1 then 0 else ∞ := by
  rw [← binaryJeffreys_symm p 1, unitInterval.symm_one, binaryJeffreys_zero_right]
  simp [unitInterval.symm_eq_zero]

/-- Boundary evaluation of `binaryJeffreys 0 q`: zero at `q = 0` and `∞` for `q ≠ 0`. -/
theorem binaryJeffreys_zero_left (q : unitInterval) :
    binaryJeffreys 0 q = if q = 0 then 0 else ∞ :=
  (binaryJeffreys_comm 0 q).trans (binaryJeffreys_zero_right q)

/-- Boundary evaluation of `binaryJeffreys 1 q`: zero at `q = 1` and `∞` for `q ≠ 1`. -/
theorem binaryJeffreys_one_left (q : unitInterval) :
    binaryJeffreys 1 q = if q = 1 then 0 else ∞ :=
  (binaryJeffreys_comm 1 q).trans (binaryJeffreys_one_right q)

private lemma log_div_swap (a b : ℝ) : log (b / a) = -log (a / b) := by rw [← log_inv, inv_div]

private lemma log_odds_split {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    log ((a * (1 - b)) / (b * (1 - a))) = log (a / b) + log ((1 - b) / (1 - a)) := by
  have ha1 : 0 < 1 - a := sub_pos.mpr ha.2
  rw [show (a * (1 - b)) / (b * (1 - a)) = (a / b) * ((1 - b) / (1 - a)) by
      field_simp [hb.1.ne', ha1.ne'],
    log_mul (div_pos ha.1 hb.1).ne' (div_pos (sub_pos.mpr hb.2) ha1).ne']

private lemma binaryKL_real_nonneg {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    0 ≤ a * log (a / b) + (1 - a) * log ((1 - a) / (1 - b)) := by
  have ha1 : 0 < 1 - a := sub_pos.mpr ha.2
  have h1 : a * log (b / a) ≤ b - a := by
    simpa [mul_sub, mul_div_cancel₀ _ ha.1.ne'] using
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb.1 ha.1)) ha.1.le
  have h2 : (1 - a) * log ((1 - b) / (1 - a)) ≤ (1 - b) - (1 - a) := by
    simpa [mul_sub, mul_div_cancel₀ _ ha1.ne'] using
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (sub_pos.mpr hb.2) ha1)) ha1.le
  rw [log_div_swap b a, log_div_swap (1 - b) (1 - a)]; linarith

private lemma binaryJeffreys_real_eq {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) :
    (a * log (a / b) + (1 - a) * log ((1 - a) / (1 - b))) +
        (b * log (b / a) + (1 - b) * log ((1 - b) / (1 - a))) =
      (a - b) * log ((a * (1 - b)) / (b * (1 - a))) := by
  rw [log_div_swap a b, log_div_swap (1 - a) (1 - b), log_odds_split ha hb,
    log_div_swap (1 - a) (1 - b)]; ring

private lemma binaryJeffreys_real_swap (a b : ℝ) :
    (a - b) * log ((a * (1 - b)) / (b * (1 - a))) =
      (b - a) * log ((b * (1 - a)) / (a * (1 - b))) := by
  rw [log_div_swap (b * (1 - a)) (a * (1 - b))]; ring

/-- Interior closed-form expression for `binaryJeffreys p q` when `p, q ∈ (0, 1)`. -/
theorem binaryJeffreys_of_mem_Ioo {p q : unitInterval} (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1) :
    binaryJeffreys p q =
      ENNReal.ofReal (((p : ℝ) - q) * log (((p : ℝ) * (1 - q)) / ((q : ℝ) * (1 - p)))) := by
  rw [binaryJeffreys_eq_add, binaryKL_of_pos_of_lt_one p hq.1 hq.2,
    binaryKL_of_pos_of_lt_one q hp.1 hp.2,
    ← ENNReal.ofReal_add (binaryKL_real_nonneg hp hq) (binaryKL_real_nonneg hq hp),
    binaryJeffreys_real_eq hp hq]

/-- Whenever `p, q ∈ (0, 1)`, the binary Jeffreys divergence `binaryJeffreys p q` is finite. -/
theorem binaryJeffreys_ne_top_of_mem_Ioo {p q : unitInterval} (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1) : binaryJeffreys p q ≠ ∞ := by
  rw [binaryJeffreys_of_mem_Ioo hp hq]; exact ENNReal.ofReal_ne_top

/-- Real-valued interior closed form for `(binaryJeffreys p q).toReal` when `p, q ∈ (0, 1)`. -/
theorem toReal_binaryJeffreys_of_mem_Ioo {p q : unitInterval} (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1) :
    (binaryJeffreys p q).toReal =
      ((p : ℝ) - q) * log (((p : ℝ) * (1 - q)) / ((q : ℝ) * (1 - p))) := by
  have hnn : 0 ≤ ((p : ℝ) - q) * log (((p : ℝ) * (1 - q)) / ((q : ℝ) * (1 - p))) := by
    rw [← binaryJeffreys_real_eq hp hq]
    exact add_nonneg (binaryKL_real_nonneg hp hq) (binaryKL_real_nonneg hq hp)
  rw [binaryJeffreys_of_mem_Ioo hp hq, ENNReal.toReal_ofReal hnn]

/-- **Binary Jeffreys Pinsker bound**: `4 (p - q)^2 ≤ binaryJeffreys p q` on `unitInterval`. -/
theorem ofReal_four_mul_sq_sub_le_binaryJeffreys (p q : unitInterval) :
    ENNReal.ofReal (4 * ((p : ℝ) - q) ^ 2) ≤ binaryJeffreys p q := by
  rw [show (4 : ℝ) * ((p : ℝ) - q) ^ 2 = 2 * ((p : ℝ) - q) ^ 2 + 2 * ((q : ℝ) - p) ^ 2 by ring,
    ENNReal.ofReal_add (by positivity) (by positivity), binaryJeffreys_eq_add]
  exact add_le_add (ofReal_two_mul_sq_sub_le_binaryKL p q) (ofReal_two_mul_sq_sub_le_binaryKL q p)

end BinaryJeffreys

/-! ### Monotonicity, continuity, and intermediate-value solvability -/

section MonotonicityAndIVT

/-- For fixed `q ∈ (0, 1)`, `r ↦ (binaryJeffreys q r).toReal` is strictly increasing on `[q, 1)`. -/
theorem strictMonoOn_toReal_binaryJeffreys {q : unitInterval} (hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun r : unitInterval ↦ (binaryJeffreys q r).toReal) (Ico q 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have h1 : (r₁ : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hq.1.trans_le hr₁.1, hr₁.2⟩
  have h2 : (r₂ : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hq.1.trans_le hr₂.1, hr₂.2⟩
  dsimp only
  rw [toReal_binaryJeffreys_of_mem_Ioo hq h1, binaryJeffreys_real_swap (q : ℝ) (r₁ : ℝ),
    toReal_binaryJeffreys_of_mem_Ioo hq h2, binaryJeffreys_real_swap (q : ℝ) (r₂ : ℝ)]
  have hq1 : 0 < 1 - (q : ℝ) := sub_pos.mpr hq.2
  have hr1 : 0 < 1 - (r₁ : ℝ) := sub_pos.mpr h1.2
  have hratio_lt : ((r₁ : ℝ) * (1 - q)) / ((q : ℝ) * (1 - r₁)) <
      ((r₂ : ℝ) * (1 - q)) / ((q : ℝ) * (1 - r₂)) := by
    rw [div_lt_div_iff₀ (mul_pos hq.1 hr1) (mul_pos hq.1 (sub_pos.mpr h2.2))]
    have hmul : (r₁ : ℝ) * (1 - r₂) < (r₂ : ℝ) * (1 - r₁) := by
      have : (r₁ : ℝ) < r₂ := hlt; nlinarith
    have hpos : 0 < (q : ℝ) * (1 - q) := mul_pos hq.1 hq1; nlinarith
  have hlog_lt := log_lt_log (div_pos (mul_pos h1.1 hq1) (mul_pos hq.1 hr1)) hratio_lt
  have hge1 : 1 ≤ ((r₁ : ℝ) * (1 - q)) / ((q : ℝ) * (1 - r₁)) := by
    rw [one_le_div (mul_pos hq.1 hr1)]; have : (q : ℝ) ≤ r₁ := hr₁.1; nlinarith
  exact (mul_le_mul_of_nonneg_left hlog_lt.le (sub_nonneg.mpr hr₁.1)).trans_lt <|
    mul_lt_mul_of_pos_right (sub_lt_sub_right (show (r₁ : ℝ) < r₂ from hlt) (q : ℝ))
      ((log_nonneg hge1).trans_lt hlog_lt)

/-- For fixed `q ∈ (0, 1)`, `r ↦ (binaryJeffreys q r).toReal` is strictly decreasing on `(0, q]`. -/
theorem strictAntiOn_toReal_binaryJeffreys {q : unitInterval} (hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1) :
    StrictAntiOn (fun r : unitInterval ↦ (binaryJeffreys q r).toReal) (Ioc 0 q) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hsq : (unitInterval.symm q : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    rw [unitInterval.coe_symm_eq]; exact ⟨sub_pos.mpr hq.2, by linarith [hq.1]⟩
  have hmem : ∀ {r : unitInterval}, r ∈ Ioc 0 q →
      unitInterval.symm r ∈ Ico (unitInterval.symm q) 1 := fun {r} hr ↦
    ⟨show (1 : ℝ) - (q : ℝ) ≤ 1 - (r : ℝ) by linarith [show (r : ℝ) ≤ q from hr.2],
      show (1 : ℝ) - (r : ℝ) < 1 by linarith [show (0 : ℝ) < r from hr.1]⟩
  simpa only [binaryJeffreys_symm] using strictMonoOn_toReal_binaryJeffreys hsq (hmem hr₂)
    (hmem hr₁) (show (1 : ℝ) - (r₂ : ℝ) < 1 - (r₁ : ℝ) by linarith [show (r₁ : ℝ) < r₂ from hlt])

private lemma continuousOn_binaryJeffreysFun {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun t : ℝ ↦ (t - q) * log ((t * (1 - q)) / (q * (1 - t)))) (Ioo 0 1) :=
  (continuous_id.sub continuous_const).continuousOn.mul (.log
    ((continuous_id.mul continuous_const).continuousOn.div
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
      fun _ ht ↦ (mul_pos hq.1 (sub_pos.mpr ht.2)).ne')
    fun _ ht ↦ (div_pos (mul_pos ht.1 (sub_pos.mpr hq.2))
      (mul_pos hq.1 (sub_pos.mpr ht.2))).ne')

/-- For fixed `q ∈ (0, 1)`, `r ↦ (binaryJeffreys q r).toReal` is continuous on `(0, 1)`. -/
theorem continuousOn_toReal_binaryJeffreys {q : unitInterval} (hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun r : unitInterval ↦ (binaryJeffreys q r).toReal) (Ioo 0 1) := by
  refine ((continuousOn_binaryJeffreysFun hq).comp continuous_subtype_val.continuousOn
    fun (r : unitInterval) (hr : r ∈ Ioo (0 : unitInterval) 1) ↦ ⟨hr.1, hr.2⟩).congr fun r hr ↦ ?_
  rw [toReal_binaryJeffreys_of_mem_Ioo hq ⟨hr.1, hr.2⟩, binaryJeffreys_real_swap (q : ℝ) (r : ℝ)]
  rfl

/-- **Intermediate-value attainment for binary Jeffreys divergence**: given `0 < q ≤ r < 1` and
`0 ≤ δ ≤ (binaryJeffreys q r).toReal`, there exists `q' ∈ [q, r]` with
`(binaryJeffreys q q').toReal = δ`. -/
theorem exists_toReal_binaryJeffreys_eq {q r : unitInterval} (hq : 0 < (q : ℝ))
    (hqr : (q : ℝ) ≤ r) (hr : (r : ℝ) < 1) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ (binaryJeffreys q r).toReal) :
    ∃ q' : unitInterval, (q : ℝ) ≤ q' ∧ (q' : ℝ) ≤ r ∧ (binaryJeffreys q q').toReal = δ := by
  have hq_mem : (q : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hq, hqr.trans_lt hr⟩
  have hsub : Icc (q : ℝ) (r : ℝ) ⊆ Ioo (0 : ℝ) 1 := fun _ ht ↦ ⟨hq.trans_le ht.1, ht.2.trans_lt hr⟩
  have hFr : ((r : ℝ) - q) * log (((r : ℝ) * (1 - q)) / ((q : ℝ) * (1 - r))) =
      (binaryJeffreys q r).toReal := by
    rw [toReal_binaryJeffreys_of_mem_Ioo hq_mem ⟨hq.trans_le hqr, hr⟩,
      binaryJeffreys_real_swap (q : ℝ) (r : ℝ)]
  obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc hqr
    ((continuousOn_binaryJeffreysFun hq_mem).mono hsub) ⟨by simpa using hδ0, hFr ▸ hδ⟩
  refine ⟨⟨t, (hsub ht).1.le, (hsub ht).2.le⟩, ht.1, ht.2, ?_⟩
  rw [toReal_binaryJeffreys_of_mem_Ioo hq_mem (hsub ht), binaryJeffreys_real_swap (q : ℝ) t]
  exact hFt

end MonotonicityAndIVT

/-! ### Asymmetry and two-regime analytic sandwiches -/

section AsymmetryAndSandwiches

private lemma hasDerivAt_log_div_const {c t : ℝ} (hc : c ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ log (x / c)) (1 / t) t :=
  (((hasDerivAt_id' t).div_const c).log (div_ne_zero ht hc)).congr_deriv (by field_simp [ht, hc])

private lemma hasDerivAt_log_one_sub_div {c t : ℝ} (hc : c ≠ 0) (ht : 1 - t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ log ((1 - x) / c)) (-(1 / (1 - t))) t :=
  ((((hasDerivAt_id' t).const_sub 1).div_const c).log (div_ne_zero ht hc)).congr_deriv
    (by field_simp [ht, hc])

private lemma monotoneOn_Icc_of_hasDerivAt_nonneg {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ Icc a b, 0 ≤ f' x) :
    MonotoneOn f (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by rw [(hf x (interior_subset hx)).deriv]; exact hnn x (interior_subset hx)

/-- **Directional asymmetry of binary KL divergence on `[0, 1/2]`**: whenever
$0 \le q \le q' \le 1/2$, we have
$d_{\mathrm{bin}}(q \Vert q') \le d_{\mathrm{bin}}(q' \Vert q)$. -/
theorem binaryKL_le_binaryKL_swap_of_le_half {q q' : unitInterval}
    (hqq' : (q : ℝ) ≤ q') (hq' : (q' : ℝ) ≤ 1 / 2) :
    binaryKL q q' ≤ binaryKL q' q := by
  rcases eq_or_lt_of_le q.2.1 with hq0 | hq0
  · have hqz : q = 0 := Subtype.ext hq0.symm
    subst hqz
    by_cases hq'z : q' = 0
    · subst hq'z; exact le_rfl
    · rw [binaryKL_zero_right]; simp [hq'z]
  · have hq1 : (q : ℝ) < 1 := by linarith
    have hq1_ne : 1 - (q : ℝ) ≠ 0 := (sub_pos.mpr hq1).ne'
    rw [binaryKL_of_pos_of_lt_one q (hq0.trans_le hqq') (by linarith),
      binaryKL_of_pos_of_lt_one q' hq0 hq1]
    refine ENNReal.ofReal_le_ofReal ?_
    let g : ℝ → ℝ := fun x ↦ (x + q) * log (x / q) + (2 - x - q) * log ((1 - x) / (1 - q))
    let g' : ℝ → ℝ := fun x ↦ log (x / q) - log ((1 - x) / (1 - q)) + q / x - (1 - q) / (1 - x)
    have hsub : Icc (q : ℝ) (1 / 2 : ℝ) ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦
      ⟨hq0.trans_le hx.1, hx.2.trans_lt (by norm_num)⟩
    have hdiff_g' : ∀ x ∈ Icc (q : ℝ) (1 / 2 : ℝ),
        HasDerivAt g' ((x - q) * (1 / x ^ 2 - 1 / (1 - x) ^ 2)) x := fun x hx ↦ by
      have hx0 : x ≠ 0 := (hsub hx).1.ne'
      have hx1 : 1 - x ≠ 0 := (sub_pos.mpr (hsub hx).2).ne'
      have hqdiv : HasDerivAt (fun y : ℝ ↦ (q : ℝ) / y) (-(q : ℝ) / x ^ 2) x := by
        simpa [div_eq_mul_inv] using (hasDerivAt_inv hx0).const_mul (q : ℝ)
      have h1qdiv : HasDerivAt (fun y : ℝ ↦ (1 - q) / (1 - y)) ((1 - q) / (1 - x) ^ 2) x := by
        simpa [div_eq_mul_inv] using
          ((((hasDerivAt_id' x).const_sub 1).inv hx1).const_mul (1 - (q : ℝ))).congr_deriv
            (by field_simp [hx1])
      exact (((hasDerivAt_log_div_const hq0.ne' hx0).sub
        (hasDerivAt_log_one_sub_div hq1_ne hx1)).add hqdiv).sub h1qdiv |>.congr_deriv
        (by field_simp [hx0, hx1]; ring)
    have hmono_g' : MonotoneOn g' (Icc (q : ℝ) (1 / 2 : ℝ)) :=
      monotoneOn_Icc_of_hasDerivAt_nonneg hdiff_g' fun x hx ↦
        mul_nonneg (sub_nonneg.mpr hx.1) <| sub_nonneg.mpr <|
          one_div_le_one_div_of_le (sq_pos_of_pos (hsub hx).1) (by nlinarith [hx.2])
    have hmono_g : MonotoneOn g (Icc (q : ℝ) (1 / 2 : ℝ)) :=
      monotoneOn_Icc_of_hasDerivAt_nonneg (f' := g') (fun x hx ↦ by
        have hx0 : x ≠ 0 := (hsub hx).1.ne'
        have hx1 : 1 - x ≠ 0 := (sub_pos.mpr (hsub hx).2).ne'
        exact (((hasDerivAt_id' x).add_const (q : ℝ)).mul
          (hasDerivAt_log_div_const hq0.ne' hx0)).add
          ((((hasDerivAt_id' x).const_sub 2).sub_const (q : ℝ)).mul
            (hasDerivAt_log_one_sub_div hq1_ne hx1)) |>.congr_deriv
          (by dsimp only [g']; field_simp [hx0, hx1]; ring))
        fun x hx ↦ by
          have hgq' : g' q = 0 := by
            simp only [g', div_self hq0.ne', div_self hq1_ne, log_one]; ring
          exact hgq' ▸ hmono_g' ⟨le_rfl, hqq'.trans hq'⟩ hx hx.1
    have hgq : g q = 0 := by
      simp only [g, div_self hq0.ne', div_self hq1_ne, log_one, mul_zero, add_zero]
    have hge0 : 0 ≤ g q' := hgq ▸ hmono_g ⟨le_rfl, hqq'.trans hq'⟩ ⟨hqq', hq'⟩ hqq'
    have hdiff : g q' =
        ((q' : ℝ) * log ((q' : ℝ) / q) + (1 - q') * log ((1 - (q' : ℝ)) / (1 - q))) -
          ((q : ℝ) * log ((q : ℝ) / q') + (1 - q) * log ((1 - (q : ℝ)) / (1 - q'))) := by
      simp only [g, log_div_swap (q' : ℝ) (q : ℝ), log_div_swap (1 - (q' : ℝ)) (1 - (q : ℝ))]; ring
    linarith

/-- Sharp two-term quadratic lower bound on binary Jeffreys divergence for `0 < q ≤ q' < 1`. -/
theorem sq_sub_mul_inv_add_inv_le_toReal_binaryJeffreys {q q' : unitInterval} (hq0 : 0 < (q : ℝ))
    (hqq' : (q : ℝ) ≤ q') (hq'1 : (q' : ℝ) < 1) :
    ((q' : ℝ) - q) ^ 2 * (1 / q' + 1 / (1 - q)) ≤ (binaryJeffreys q q').toReal := by
  have hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hq0, hqq'.trans_lt hq'1⟩
  have hq' : (q' : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hq0.trans_le hqq', hq'1⟩
  have h1q : 0 < 1 - (q : ℝ) := sub_pos.mpr hq.2
  rw [toReal_binaryJeffreys_of_mem_Ioo hq hq', binaryJeffreys_real_swap (q : ℝ) (q' : ℝ),
    log_odds_split hq' hq]
  have h1 := one_sub_inv_le_log_of_pos (div_pos hq'.1 hq0)
  have h2 := one_sub_inv_le_log_of_pos (div_pos h1q (sub_pos.mpr hq'1))
  rw [inv_div] at h1 h2
  have ha : ((q' : ℝ) - q) / q' = 1 - (q : ℝ) / q' := by field_simp [hq'.1.ne']
  have hb : ((q' : ℝ) - q) / (1 - q) = 1 - (1 - (q' : ℝ)) / (1 - q) := by field_simp [h1q.ne']; ring
  have hsum : ((q' : ℝ) - q) * (1 / q' + 1 / (1 - q)) ≤
      log ((q' : ℝ) / q) + log ((1 - (q : ℝ)) / (1 - q')) := by
    linarith [show ((q' : ℝ) - q) * (1 / q' + 1 / (1 - q)) =
      ((q' : ℝ) - q) / q' + ((q' : ℝ) - q) / (1 - q) by ring]
  linarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hqq'),
    show ((q' : ℝ) - q) ^ 2 * (1 / q' + 1 / (1 - q)) =
      ((q' : ℝ) - q) * (((q' : ℝ) - q) * (1 / q' + 1 / (1 - q))) by ring]

/-- Sharp two-term quadratic upper bound on binary Jeffreys divergence for `0 < q ≤ q' < 1`. -/
theorem toReal_binaryJeffreys_le_sq_sub_mul_inv_add_inv {q q' : unitInterval} (hq0 : 0 < (q : ℝ))
    (hqq' : (q : ℝ) ≤ q') (hq'1 : (q' : ℝ) < 1) :
    (binaryJeffreys q q').toReal ≤ ((q' : ℝ) - q) ^ 2 * (1 / q + 1 / (1 - q')) := by
  have hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hq0, hqq'.trans_lt hq'1⟩
  have hq' : (q' : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hq0.trans_le hqq', hq'1⟩
  have h1q' : 0 < 1 - (q' : ℝ) := sub_pos.mpr hq'1
  rw [toReal_binaryJeffreys_of_mem_Ioo hq hq', binaryJeffreys_real_swap (q : ℝ) (q' : ℝ),
    log_odds_split hq' hq]
  have h1 := log_le_sub_one_of_pos (div_pos hq'.1 hq0)
  have h2 := log_le_sub_one_of_pos (div_pos (sub_pos.mpr hq.2) h1q')
  have ha : ((q' : ℝ) - q) / q = (q' : ℝ) / q - 1 := by field_simp [hq0.ne']
  have hb : ((q' : ℝ) - q) / (1 - q') = (1 - (q : ℝ)) / (1 - q') - 1 := by
    field_simp [h1q'.ne']; ring
  have hsum : log ((q' : ℝ) / q) + log ((1 - (q : ℝ)) / (1 - q')) ≤
      ((q' : ℝ) - q) * (1 / q + 1 / (1 - q')) := by
    linarith [show ((q' : ℝ) - q) * (1 / q + 1 / (1 - q')) =
      ((q' : ℝ) - q) / q + ((q' : ℝ) - q) / (1 - q') by ring]
  linarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hqq'),
    show ((q' : ℝ) - q) ^ 2 * (1 / q + 1 / (1 - q')) =
      ((q' : ℝ) - q) * (((q' : ℝ) - q) * (1 / q + 1 / (1 - q'))) by ring]

/-- **Quadratic lower sandwich**: `(q' - q)^2 / q' ≤ d_J(q, q')` for `0 < q ≤ q' < 1`. -/
theorem sq_sub_div_le_toReal_binaryJeffreys {q q' : unitInterval} (hq0 : 0 < (q : ℝ))
    (hqq' : (q : ℝ) ≤ q') (hq'1 : (q' : ℝ) < 1) :
    ((q' : ℝ) - q) ^ 2 / q' ≤ (binaryJeffreys q q').toReal := by
  have h1q : 0 < 1 - (q : ℝ) := sub_pos.mpr (hqq'.trans_lt hq'1)
  have hnn : 0 ≤ ((q' : ℝ) - q) ^ 2 * (1 / (1 - q)) := by positivity
  linarith [sq_sub_mul_inv_add_inv_le_toReal_binaryJeffreys hq0 hqq' hq'1,
    show ((q' : ℝ) - q) ^ 2 * (1 / q' + 1 / (1 - q)) =
      ((q' : ℝ) - q) ^ 2 / q' + ((q' : ℝ) - q) ^ 2 * (1 / (1 - q)) by ring]

/-- **Quadratic upper sandwich**: `d_J(q, q') ≤ 2 (q' - q)^2 / q` for `0 < q ≤ q' ≤ 1/2`. -/
theorem toReal_binaryJeffreys_le_two_mul_sq_sub_div {q q' : unitInterval} (hq0 : 0 < (q : ℝ))
    (hqq' : (q : ℝ) ≤ q') (hq' : (q' : ℝ) ≤ 1 / 2) :
    (binaryJeffreys q q').toReal ≤ 2 * ((q' : ℝ) - q) ^ 2 / q := by
  have hinv : 1 / (1 - (q' : ℝ)) ≤ 1 / q := one_div_le_one_div_of_le hq0 (by linarith)
  have hsum : 1 / (q : ℝ) + 1 / (1 - q') ≤ 1 / q + 1 / q := by linarith
  linarith [toReal_binaryJeffreys_le_sq_sub_mul_inv_add_inv hq0 hqq' (by linarith),
    mul_le_mul_of_nonneg_left hsum (sq_nonneg ((q' : ℝ) - q)),
    show ((q' : ℝ) - q) ^ 2 * (1 / q + 1 / q) = 2 * ((q' : ℝ) - q) ^ 2 / q by ring]

/-- **Sparse-log lower sandwich**: `(q' - q) log((q' - q) / q) ≤ d_J` for `0 < q ≤ q' < 1`. -/
theorem mul_log_div_le_toReal_binaryJeffreys {q q' : unitInterval} (hq0 : 0 < (q : ℝ))
    (hqq' : (q : ℝ) ≤ q') (hq'1 : (q' : ℝ) < 1) :
    ((q' : ℝ) - q) * log (((q' : ℝ) - q) / q) ≤ (binaryJeffreys q q').toReal := by
  rcases hqq'.eq_or_lt with heq | hlt
  · have hqp : q' = q := Subtype.ext heq.symm; subst hqp; simp
  have h1q' : 0 < 1 - (q' : ℝ) := sub_pos.mpr hq'1
  rw [toReal_binaryJeffreys_of_mem_Ioo ⟨hq0, hlt.trans hq'1⟩ ⟨hq0.trans hlt, hq'1⟩,
    binaryJeffreys_real_swap (q : ℝ) (q' : ℝ)]
  have harg : ((q' : ℝ) - q) / q ≤ ((q' : ℝ) * (1 - q)) / ((q : ℝ) * (1 - q')) := by
    have h1 : ((q' : ℝ) - q) / q ≤ (q' : ℝ) / q := by gcongr; linarith
    have h2 : ((q' : ℝ) / q) * 1 ≤ ((q' : ℝ) / q) * ((1 - (q : ℝ)) / (1 - q')) :=
      mul_le_mul_of_nonneg_left ((one_le_div h1q').mpr (by linarith))
        (div_nonneg (hq0.trans hlt).le hq0.le)
    rw [mul_one, show ((q' : ℝ) / q) * ((1 - (q : ℝ)) / (1 - q')) =
      ((q' : ℝ) * (1 - q)) / ((q : ℝ) * (1 - q')) by field_simp [hq0.ne', h1q'.ne']] at h2
    exact h1.trans h2
  exact mul_le_mul_of_nonneg_left (log_le_log (div_pos (sub_pos.mpr hlt) hq0) harg)
    (sub_nonneg.mpr hlt.le)

/-- **Half-factor sparse-log lower sandwich** for `0 < q`, `2 q ≤ q' < 1`. -/
theorem half_mul_log_div_le_toReal_binaryJeffreys {q q' : unitInterval} (hq0 : 0 < (q : ℝ))
    (h2q : 2 * (q : ℝ) ≤ q') (hq'1 : (q' : ℝ) < 1) :
    1 / 2 * ((q' : ℝ) - q) * log (((q' : ℝ) - q) / q) ≤ (binaryJeffreys q q').toReal := by
  have hnn : 0 ≤ ((q' : ℝ) - q) * log (((q' : ℝ) - q) / q) :=
    mul_nonneg (by linarith) (log_nonneg ((one_le_div hq0).mpr (by linarith)))
  linarith [mul_log_div_le_toReal_binaryJeffreys hq0 (by linarith) hq'1]

private lemma toReal_binaryJeffreys_le_mul_log_pow {q q' : unitInterval} (k : ℕ) (hq0 : 0 < (q : ℝ))
    (hqq' : (q : ℝ) ≤ q') (hq' : (q' : ℝ) ≤ 1 / 2)
    (hpow : 2 * (((q' : ℝ) - q) / q + 1) ≤ (((q' : ℝ) - q) / q) ^ k) :
    (binaryJeffreys q q').toReal ≤ (k : ℝ) * ((q' : ℝ) - q) * log (((q' : ℝ) - q) / q) := by
  have h1q' : 0 < 1 - (q' : ℝ) := by linarith
  rw [toReal_binaryJeffreys_of_mem_Ioo ⟨hq0, by linarith⟩ ⟨by linarith, by linarith⟩,
    binaryJeffreys_real_swap (q : ℝ) (q' : ℝ)]
  have hodds : ((q' : ℝ) * (1 - q)) / ((q : ℝ) * (1 - q')) ≤ 2 * (((q' : ℝ) - q) / q + 1) := by
    rw [show ((q' : ℝ) - q) / q + 1 = (q' : ℝ) / q by field_simp [hq0.ne']; ring,
      show ((q' : ℝ) * (1 - q)) / ((q : ℝ) * (1 - q')) =
        ((q' : ℝ) / q) * ((1 - (q : ℝ)) / (1 - q')) by field_simp [hq0.ne', h1q'.ne']]
    linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ h1q').mpr (by linarith) :
      (1 - (q : ℝ)) / (1 - q') ≤ 2) (div_nonneg (hq0.trans_le hqq').le hq0.le)]
  have hpos : 0 < ((q' : ℝ) * (1 - q)) / ((q : ℝ) * (1 - q')) :=
    div_pos (mul_pos (hq0.trans_le hqq') (by linarith)) (mul_pos hq0 h1q')
  have hlog := (log_le_log hpos (hodds.trans hpow)).trans_eq (log_pow _ k)
  linarith [mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hqq')]

/-- **Sparse-log upper sandwich (factor 2)** for `0 < q`, `4 q ≤ q' ≤ 1/2`. -/
theorem toReal_binaryJeffreys_le_two_mul_log_div {q q' : unitInterval} (hq0 : 0 < (q : ℝ))
    (h4q : 4 * (q : ℝ) ≤ q') (hq' : (q' : ℝ) ≤ 1 / 2) :
    (binaryJeffreys q q').toReal ≤ 2 * ((q' : ℝ) - q) * log (((q' : ℝ) - q) / q) := by
  have hr : 3 ≤ ((q' : ℝ) - q) / q := (le_div_iff₀ hq0).mpr (by linarith)
  simpa using toReal_binaryJeffreys_le_mul_log_pow 2 hq0 (by linarith) hq' (by nlinarith)

/-- **Sparse-log upper sandwich (factor 4)** for `0 < q`, `3 q ≤ q' ≤ 1/2`. -/
theorem toReal_binaryJeffreys_le_four_mul_log_div {q q' : unitInterval} (hq0 : 0 < (q : ℝ))
    (h3q : 3 * (q : ℝ) ≤ q') (hq' : (q' : ℝ) ≤ 1 / 2) :
    (binaryJeffreys q q').toReal ≤ 4 * ((q' : ℝ) - q) * log (((q' : ℝ) - q) / q) := by
  have hr : 2 ≤ ((q' : ℝ) - q) / q := (le_div_iff₀ hq0).mpr (by linarith)
  have hr2 : 4 ≤ (((q' : ℝ) - q) / q) ^ 2 := by nlinarith
  simpa using toReal_binaryJeffreys_le_mul_log_pow 4 hq0 (by linarith) hq' (by nlinarith)

end AsymmetryAndSandwiches

/-! ### Lambert-$W$ inversion bridge -/

section LambertWInversion

/-- Sharp Lambert-$W$ bound: for `z > 0`, `x > 0`, `z ≤ x log x` implies `exp (W_0(z)) ≤ x`. -/
theorem exp_lambertW_le_of_le_mul_log {z x : ℝ} (hz : 0 < z) (hx : 0 < x)
    (hle : z ≤ x * log x) : exp (lambertW z) ≤ x := by
  have hlog_pos : 0 < log x := by
    by_contra h; push Not at h; linarith [mul_nonpos_of_nonneg_of_nonpos hx.le h]
  have hz_ge : -exp (-1) ≤ z := (neg_lt_zero.mpr (exp_pos (-1))).le.trans hz.le
  have hW : lambertW z ≤ log x :=
    (lambertW_le_iff hz_ge (by linarith)).2 (by rwa [exp_log hx, mul_comm])
  exact (exp_le_exp.mpr hW).trans_eq (exp_log hx)

/-- **Lambert-$W$ inversion bridge**: for `z ≥ e`, `x > 0`, `z ≤ x log x` gives `z / log z ≤ x`. -/
theorem div_log_le_of_le_mul_log {z x : ℝ} (hz : exp 1 ≤ z) (hx : 0 < x)
    (hle : z ≤ x * log x) : z / log z ≤ x := by
  have hz0 : 0 < z := (exp_pos 1).trans_le hz
  have hz_ge : -exp (-1) ≤ z := (neg_lt_zero.mpr (exp_pos (-1))).le.trans hz0.le
  have hWpos : 0 < lambertW z := lambertW_pos hz0
  exact ((div_le_div_of_nonneg_left hz0.le hWpos (lambertW_le_log hz)).trans_eq
    (exp_lambertW hz_ge hWpos.ne').symm).trans (exp_lambertW_le_of_le_mul_log hz0 hx hle)

/-- Specialization of `div_log_le_of_le_mul_log` to exact solutions of `x * log x = z`. -/
theorem div_log_le_of_mul_log_eq {z x : ℝ} (hz : exp 1 ≤ z) (hx : 0 < x)
    (heq : x * log x = z) : z / log z ≤ x :=
  div_log_le_of_le_mul_log hz hx heq.symm.le

end LambertWInversion

/-! ### Finite and infinite product `klDiv` tensorization -/

section ProductTensorization

/-- **Finite product tensorization of relative entropy**. -/
theorem klDiv_pi_eq_sum {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ ν : (i : ι) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i : ι, klDiv (μ i) (ν i) := by
  rw [klDiv_pi_eq_multiInfo_add_sum (Measure.pi μ) ν, multiInfo_pi, zero_add]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [(measurePreserving_eval μ i).map_eq]

/-- **Constant finite product tensorization**: `klDiv (μ^{⊗ι}) (ν^{⊗ι}) = |ι| * klDiv μ ν`. -/
theorem klDiv_pi_const {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv (Measure.pi fun _ : ι ↦ μ) (Measure.pi fun _ : ι ↦ ν) =
      (Fintype.card ι : ℝ≥0∞) * klDiv μ ν := by
  rw [klDiv_pi_eq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

section InfiniteProductTensorization

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

private noncomputable def piSplitFinset (X : ι → Type*) [∀ i, MeasurableSpace (X i)]
    (s : Finset ι) : (Π i : ι, X i) ≃ᵐ (Π i : s, X i) × (Π i : {i : ι // i ∉ s}, X i) := by
  classical
  exact
    { toFun := fun x ↦ (fun i ↦ x i.1, fun i ↦ x i.1)
      invFun := fun p i ↦ if hi : i ∈ s then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
      left_inv := fun x ↦ by funext i; by_cases hi : i ∈ s <;> simp [hi]
      right_inv := fun p ↦ by ext i <;> simp [i.2]
      measurable_toFun :=
        (Measurable.of_eval fun i : s ↦ measurable_pi_apply i.1).prodMk
          (Measurable.of_eval fun i : {i : ι // i ∉ s} ↦ measurable_pi_apply i.1)
      measurable_invFun := Measurable.of_eval fun i ↦ by
        by_cases hi : i ∈ s
        · convert (measurable_pi_apply (⟨i, hi⟩ : s)).comp measurable_fst using 1
          funext p; exact dite_eq_left hi
        · convert (measurable_pi_apply (⟨i, hi⟩ : {j : ι // j ∉ s})).comp measurable_snd using 1
          funext p; exact dite_eq_right hi }

private lemma map_infinitePi_piSplitFinset (ρ : (i : ι) → Measure (X i))
    [∀ i, IsProbabilityMeasure (ρ i)] (s : Finset ι) :
    (Measure.infinitePi ρ).map (piSplitFinset X s) =
      (Measure.pi fun i : s ↦ ρ i.1).prod
        (Measure.infinitePi fun i : {i : ι // i ∉ s} ↦ ρ i.1) := by
  classical
  let e := piSplitFinset X s
  rw [MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq]
  refine (Measure.eq_infinitePi (μ := ρ) fun t E hE ↦ ?_).symm
  rw [Measure.map_apply e.symm.measurable
    (MeasurableSet.pi (Finset.countable_toSet t) fun i _ ↦ hE i)]
  let E₁ : (i : s) → Set (X i) := fun i ↦ if i.1 ∈ t then E i.1 else Set.univ
  let emb : ↥(t \ s) ↪ {i : ι // i ∉ s} :=
    ⟨fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩,
      fun _ _ hxy ↦ Subtype.ext (by simpa using congrArg (fun z : {i : ι // i ∉ s} ↦ z.1) hxy)⟩
  let t₂ : Finset {i : ι // i ∉ s} := (t \ s).attach.map emb
  have hpre : e.symm ⁻¹' ((t : Set ι).pi E) =
      ((Set.univ : Set s).pi E₁) ×ˢ ((t₂ : Set {i : ι // i ∉ s}).pi fun i ↦ E i.1) := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
      forall_true_left, E₁, t₂, emb, Finset.mem_map, Finset.mem_attach, true_and]
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun j ⟨⟨k, hk⟩, hkj⟩ ↦ ?_⟩, fun ⟨ha, hb⟩ i hit ↦ ?_⟩
    · split_ifs with hit
      · simpa [e, piSplitFinset, i.2] using h i.1 hit
      · exact Set.mem_univ _
    · rcases Finset.mem_sdiff.mp hk with ⟨hkt, hks⟩
      have hkj' : j = ⟨k, hks⟩ := hkj.symm; subst hkj'
      simpa [e, piSplitFinset, hks] using h k hkt
    · by_cases his : i ∈ s
      · simpa [e, piSplitFinset, his, hit] using ha ⟨i, his⟩
      · simpa [e, piSplitFinset, his] using
          hb ⟨i, his⟩ ⟨⟨i, Finset.mem_sdiff.mpr ⟨hit, his⟩⟩, rfl⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.infinitePi_pi _ fun i _ ↦ hE i.1]
  have hμs : ∏ i : s, ρ i.1 (E₁ i) = ∏ i ∈ t ∩ s, ρ i (E i) := by
    have h1 : ∏ i : s, ρ i.1 (E₁ i) = ∏ i ∈ s, if i ∈ t then ρ i (E i) else 1 := by
      rw [← Finset.prod_coe_sort s]
      refine Finset.prod_congr rfl fun i _ ↦ by dsimp only [E₁]; split_ifs <;> simp [measure_univ]
    rw [h1, Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1; ext i; simp [Finset.mem_inter, and_comm]
  have hμc : ∏ i ∈ t₂, ρ i.1 (E i.1) = ∏ i ∈ t \ s, ρ i (E i) := by
    simp only [t₂, emb, Finset.prod_map]; exact Finset.prod_attach (t \ s) fun i ↦ ρ i (E i)
  rw [hμs, hμc, Finset.prod_inter_mul_prod_sdiff]

/-- **Infinite product tensorization of relative entropy**: when coordinate probability laws
agree outside `s : Finset ι`, `klDiv (infinitePi μ) (infinitePi ν) = ∑ i ∈ s, klDiv (μ i) (ν i)`. -/
theorem klDiv_infinitePi_eq_sum_of_eq_notMem {μ ν : (i : ι) → Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {s : Finset ι} (h : ∀ i ∉ s, μ i = ν i) :
    klDiv (Measure.infinitePi μ) (Measure.infinitePi ν) = ∑ i ∈ s, klDiv (μ i) (ν i) := by
  have htail : (fun i : {i : ι // i ∉ s} ↦ μ i.1) = fun i : {i : ι // i ∉ s} ↦ ν i.1 :=
    funext fun i ↦ h i.1 i.2
  rw [← klDiv_map_measurableEquiv _ _ (piSplitFinset X s), map_infinitePi_piSplitFinset μ s,
    map_infinitePi_piSplitFinset ν s, TauCeti.klDiv_prod_prod, klDiv_pi_eq_sum, htail,
    klDiv_self, add_zero, Finset.sum_coe_sort s fun i ↦ klDiv (μ i) (ν i)]

/-- **Infinite product tensorization of Jeffreys divergence** when coordinate probability laws
agree outside `s : Finset ι`. -/
theorem jeffreysDiv_infinitePi_eq_sum_of_eq_notMem {μ ν : (i : ι) → Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {s : Finset ι} (h : ∀ i ∉ s, μ i = ν i) :
    jeffreysDiv (Measure.infinitePi μ) (Measure.infinitePi ν) =
      ∑ i ∈ s, jeffreysDiv (μ i) (ν i) := by
  rw [jeffreysDiv_def, klDiv_infinitePi_eq_sum_of_eq_notMem h,
    klDiv_infinitePi_eq_sum_of_eq_notMem fun i hi ↦ (h i hi).symm, ← Finset.sum_add_distrib]
  simp only [jeffreysDiv_def]

end InfiniteProductTensorization

/-- **Countable prefix tensorization of relative entropy**: for sequences on `ℕ` agreeing from
index `m` onward, `klDiv (infinitePi μ) (infinitePi ν) = ∑ j ∈ range m, klDiv (μ j) (ν j)`. -/
theorem klDiv_infinitePi_eq_sum_of_eq_ge {X : ℕ → Type*} [∀ j, MeasurableSpace (X j)]
    {μ ν : (j : ℕ) → Measure (X j)} [∀ j, IsProbabilityMeasure (μ j)]
    [∀ j, IsProbabilityMeasure (ν j)] {m : ℕ} (h : ∀ j ≥ m, μ j = ν j) :
    klDiv (Measure.infinitePi μ) (Measure.infinitePi ν) =
      ∑ j ∈ Finset.range m, klDiv (μ j) (ν j) :=
  klDiv_infinitePi_eq_sum_of_eq_notMem fun j hj ↦ h j (by simpa [Finset.mem_range] using hj)

end ProductTensorization

/-! ### Non-vacuity witnesses -/

section NonVacuity

/-- Positive finite interior non-vacuity witness: `0 < binaryJeffreys p q < ∞`. -/
theorem exists_binaryJeffreys_pos_lt_top :
    ∃ p q : unitInterval, 0 < binaryJeffreys p q ∧ binaryJeffreys p q < ∞ :=
  ⟨⟨1 / 4, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩,
    pos_iff_ne_zero.mpr fun h0 ↦ by
      have : (1 / 4 : ℝ) = 1 / 2 := congrArg Subtype.val (binaryJeffreys_eq_zero_iff.mp h0)
      norm_num at this,
    lt_top_iff_ne_top.mpr <| binaryJeffreys_ne_top_of_mem_Ioo (by norm_num) (by norm_num)⟩

/-- Boundary non-vacuity witness: `binaryJeffreys 0 1 = ∞`. -/
theorem binaryJeffreys_zero_one : binaryJeffreys 0 1 = ∞ := by
  have h01 : (0 : unitInterval) ≠ 1 := fun h ↦ by
    have : (0 : ℝ) = 1 := congrArg Subtype.val h; norm_num at this
  simp [binaryJeffreys_one_right, h01]

end NonVacuity

end InformationTheory
