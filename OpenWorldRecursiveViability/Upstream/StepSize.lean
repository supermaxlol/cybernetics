/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Probability/StochasticApproximation/StepSize.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Step-Size Schedules, Contraction Perturbations, and Chung's Rate Lemma

This module develops deterministic step-size schedules, exponential product damping, perturbed
contraction recurrences, and Chung's polynomial convergence-rate lemmas for iterative stochastic
approximation schemes:

1. **Algorithmic clock, Robbins–Monro schedules, and polynomial schedules**
   (`ProbabilityTheory.stepClock`, `ProbabilityTheory.IsRobbinsMonroStepSize`,
   `ProbabilityTheory.polyStepSize`): cumulative algorithmic time `t_n = ∑_{k=0}^{n-1} a_k`,
   nonnegative non-summable square-summable step-size sequences, and polynomial schedules
   `c / (n + γ) ^ p`.
2. **Clock divergence, closure, exponential damping, and exponent window**
   (`ProbabilityTheory.tfae_not_summable_of_nonneg`,
   `ProbabilityTheory.tendsto_stepClock_atTop_iff_not_summable`,
   `ProbabilityTheory.IsRobbinsMonroStepSize.tendsto_stepClock_atTop`,
   `ProbabilityTheory.IsRobbinsMonroStepSize.tendsto_zero`,
   `ProbabilityTheory.IsRobbinsMonroStepSize.const_mul`,
   `ProbabilityTheory.IsRobbinsMonroStepSize.shift`,
   `ProbabilityTheory.prod_one_sub_mul_nonneg`,
   `ProbabilityTheory.prod_one_sub_mul_le_exp_neg_stepClock_sub`,
   `ProbabilityTheory.tendsto_prod_one_sub_mul_zero`,
   `ProbabilityTheory.summable_polyStepSize_iff`,
   `ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_iff`): equivalence between
   non-summability, divergence of `stepClock`, and infinite `ℝ≥0∞` sum; vanishing and closure
   under positive scaling and index shifts; product bound
   `∏ (1 - c * a_k) ≤ exp(-c * (t_n - t_m))`
   and vanishing for non-summable schedules; sharp Robbins–Monro exponent window `p ∈ (1/2, 1]`
   with harmonic, constant, square-root, and quadratic schedule witnesses.
3. **Deterministic contraction-perturbation lemma**
   (`ProbabilityTheory.tendsto_zero_of_contraction_perturbation`): convergence `u_n → 0` for
   nonnegative sequences satisfying `u_{n+1} ≤ (1 - α_n) u_n + α_n β_n + γ_n` eventually with
   non-summable `α_n ≤ 1`, `β_n → 0`, and summable `γ_n ≥ 0`.
4. **Chung's rate lemma for harmonic and subharmonic contractions**
   (`ProbabilityTheory.chung_rate_harmonic_bigO`,
   `ProbabilityTheory.chung_rate_harmonic_littleO`,
   `ProbabilityTheory.chung_rate_subharmonic_bigO`): `O((n + γ)^{-q})` and `o((n + γ)^{-q})`
   bounds for harmonic contractions with `0 < q < μ`, and `O(a_n)` bounds for subharmonic
   polynomial schedules `a_n = c / (n + γ)^p` with `p ∈ (0, 1)`.

## Main declarations

* `ProbabilityTheory.stepClock`: cumulative algorithmic clock `∑ k ∈ Finset.range n, a k`.
* `ProbabilityTheory.IsRobbinsMonroStepSize`: Robbins–Monro step-size predicate
  `(∀ n, 0 ≤ a n) ∧ ¬ Summable a ∧ Summable (fun n ↦ a n ^ 2)`.
* `ProbabilityTheory.polyStepSize`: polynomial step-size schedule `c / (n + γ) ^ p`.
* `ProbabilityTheory.tfae_not_summable_of_nonneg`: equivalence of `¬ Summable a`,
  `Tendsto (stepClock a) atTop atTop`, and `∑' n, ENNReal.ofReal (a n) = ⊤` for `0 ≤ a`.
* `ProbabilityTheory.prod_one_sub_mul_le_exp_neg_stepClock_sub`,
  `ProbabilityTheory.tendsto_prod_one_sub_mul_zero`: exponential product damping bounds and decay.
* `ProbabilityTheory.summable_polyStepSize_iff`,
  `ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_iff`: summability and Robbins–Monro
  exponent criteria for `polyStepSize c γ p`.
* `ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ`,
  `ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_one`,
  `ProbabilityTheory.not_isRobbinsMonroStepSize_const_one`,
  `ProbabilityTheory.not_isRobbinsMonroStepSize_one_div_sqrt_succ`,
  `ProbabilityTheory.not_isRobbinsMonroStepSize_one_div_sq_succ`,
  `ProbabilityTheory.exists_isRobbinsMonroStepSize_and_not_isRobbinsMonroStepSize`: concrete
  positive and negative Robbins–Monro step-size witnesses.
* `ProbabilityTheory.tendsto_zero_of_contraction_perturbation`: deterministic
  contraction-perturbation convergence lemma.
* `ProbabilityTheory.chung_rate_harmonic_bigO`, `ProbabilityTheory.chung_rate_harmonic_littleO`,
  `ProbabilityTheory.chung_rate_subharmonic_bigO`: Chung's polynomial convergence-rate bounds.
-/

public section

open Filter Finset
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Algorithmic clock, Robbins–Monro schedules, and polynomial schedules -/

/-- Cumulative algorithmic clock `t_n = ∑_{k=0}^{n-1} a_k` associated with a scalar step-size
sequence `a : ℕ → ℝ`. -/
def stepClock (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, a k

/-- Definitional expansion of `ProbabilityTheory.stepClock` as a finite sum over
`Finset.range n`. -/
lemma stepClock_def (a : ℕ → ℝ) (n : ℕ) :
    stepClock a n = ∑ k ∈ Finset.range n, a k := by
  rfl

/-- At index `0`, the cumulative algorithmic clock `ProbabilityTheory.stepClock` vanishes. -/
@[simp, grind =]
lemma stepClock_zero (a : ℕ → ℝ) : stepClock a 0 = 0 := by
  simp [stepClock]

/-- One-step recurrence for `ProbabilityTheory.stepClock`:
`stepClock a (n + 1) = stepClock a n + a n`. -/
@[simp, grind =]
lemma stepClock_succ (a : ℕ → ℝ) (n : ℕ) :
    stepClock a (n + 1) = stepClock a n + a n := by
  simp [stepClock, Finset.sum_range_succ]

/-- At index `1`, the cumulative algorithmic clock `ProbabilityTheory.stepClock` equals `a 0`. -/
lemma stepClock_one (a : ℕ → ℝ) : stepClock a 1 = a 0 := by
  simp

/-- An increment of `stepClock` over `m ≤ n` equals the sum of step sizes on `Finset.Ico m n`. -/
lemma stepClock_sub_of_le {a : ℕ → ℝ} {m n : ℕ} (hmn : m ≤ n) :
    stepClock a n - stepClock a m = ∑ k ∈ Finset.Ico m n, a k := by
  rw [stepClock_def, stepClock_def, ← Finset.sum_Ico_eq_sub _ hmn]

/-- If `a` is nonnegative, its cumulative algorithmic clock `stepClock a` is nonnegative. -/
lemma stepClock_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (n : ℕ) :
    0 ≤ stepClock a n :=
  Finset.sum_nonneg fun k _ ↦ ha k

/-- If `a` is nonnegative, `stepClock a` is monotone nondecreasing. -/
lemma stepClock_mono {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    Monotone (stepClock a) := by
  intro m n hmn
  rw [← sub_nonneg, stepClock_sub_of_le hmn]
  exact Finset.sum_nonneg fun k _ ↦ ha k

/-- If `a` is strictly positive, `stepClock a` is strictly increasing. -/
lemma stepClock_strictMono {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) :
    StrictMono (stepClock a) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [stepClock_succ]
    linarith [ha n]

/-- `stepClock` is additive in the step-size sequence. -/
lemma stepClock_add (a b : ℕ → ℝ) (n : ℕ) :
    stepClock (fun k ↦ a k + b k) n = stepClock a n + stepClock b n := by
  simp [stepClock, Finset.sum_add_distrib]

/-- `stepClock` commutes with scalar multiplication. -/
lemma stepClock_const_mul (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    stepClock (fun k ↦ c * a k) n = c * stepClock a n := by
  simp [stepClock, Finset.mul_sum]

/-- Robbins–Monro step-size condition on `a : ℕ → ℝ`: nonnegativity `0 ≤ a n`, divergence
`¬ Summable a`, and square-summability `Summable (fun n ↦ a n ^ 2)`. -/
def IsRobbinsMonroStepSize (a : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ a n) ∧ ¬ Summable a ∧ Summable (fun n ↦ a n ^ 2)

/-- Characterization of `ProbabilityTheory.IsRobbinsMonroStepSize` as pointwise nonnegativity,
non-summability in `ℝ`, and square-summability in `ℝ`. -/
@[simp, grind =]
lemma isRobbinsMonroStepSize_iff {a : ℕ → ℝ} :
    IsRobbinsMonroStepSize a ↔
      (∀ n, 0 ≤ a n) ∧ ¬ Summable a ∧ Summable (fun n ↦ a n ^ 2) := by
  rfl

/-- Every Robbins–Monro step-size sequence is pointwise nonnegative. -/
lemma IsRobbinsMonroStepSize.nonneg {a : ℕ → ℝ} (ha : IsRobbinsMonroStepSize a) (n : ℕ) :
    0 ≤ a n :=
  ha.1 n

/-- A Robbins–Monro step-size sequence is not summable in `ℝ`. -/
lemma IsRobbinsMonroStepSize.not_summable {a : ℕ → ℝ} (ha : IsRobbinsMonroStepSize a) :
    ¬ Summable a :=
  ha.2.1

/-- The squares of a Robbins–Monro step-size sequence are summable in `ℝ`. -/
lemma IsRobbinsMonroStepSize.summable_sq {a : ℕ → ℝ} (ha : IsRobbinsMonroStepSize a) :
    Summable (fun n ↦ a n ^ 2) :=
  ha.2.2

/-- Polynomial step-size schedule `a_n = c / (n + γ) ^ p` for real parameters `c`, `γ`, `p`. -/
noncomputable def polyStepSize (c γ p : ℝ) (n : ℕ) : ℝ :=
  c / (n + γ) ^ p

/-- Evaluation formula `polyStepSize c γ p n = c / (n + γ) ^ p` for the polynomial step-size
schedule. -/
@[simp, grind =]
lemma polyStepSize_apply (c γ p : ℝ) (n : ℕ) :
    polyStepSize c γ p n = c / (n + γ) ^ p := by
  rfl

/-- For `c > 0` and `γ > 0`, every term of `polyStepSize c γ p` is strictly positive. -/
lemma polyStepSize_pos {c γ p : ℝ} (hc : 0 < c) (hγ : 0 < γ) (n : ℕ) :
    0 < polyStepSize c γ p n := by
  rw [polyStepSize_apply]
  have hbase : 0 < (n : ℝ) + γ := by positivity
  exact div_pos hc (Real.rpow_pos_of_pos hbase p)

/-- For `c ≥ 0` and `γ > 0`, every term of `polyStepSize c γ p` is nonnegative. -/
lemma polyStepSize_nonneg {c γ p : ℝ} (hc : 0 ≤ c) (hγ : 0 < γ) (n : ℕ) :
    0 ≤ polyStepSize c γ p n := by
  rw [polyStepSize_apply]
  have hbase : 0 < (n : ℝ) + γ := by positivity
  exact div_nonneg hc (Real.rpow_nonneg hbase.le p)

/-- For `c ≥ 0`, `γ > 0`, and `p ≥ 0`, `polyStepSize c γ p` is antitone (nonincreasing). -/
lemma polyStepSize_antitone {c γ p : ℝ} (hc : 0 ≤ c) (hγ : 0 < γ) (hp : 0 ≤ p) :
    Antitone (polyStepSize c γ p) := fun _ _ hmn ↦ by
  rw [polyStepSize_apply, polyStepSize_apply]
  exact div_le_div_of_nonneg_left hc (Real.rpow_pos_of_pos (by positivity) p)
    (Real.rpow_le_rpow (by positivity) (by gcongr) hp)

/-! ### Clock divergence, closure, exponential damping, and polynomial schedules -/

/-- For a nonnegative sequence `a : ℕ → ℝ`, `stepClock a` tends to `+∞` if and only if `a`
is not summable in `ℝ`. -/
theorem tendsto_stepClock_atTop_iff_not_summable {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    Tendsto (stepClock a) atTop atTop ↔ ¬ Summable a := by
  have heq : stepClock a = fun n : ℕ ↦ ∑ i ∈ Finset.range n, a i := by
    ext n
    exact stepClock_def a n
  rw [heq]
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg ha).symm

/-- For a nonnegative sequence `a : ℕ → ℝ`, non-summability in `ℝ`, divergence of
`stepClock a` to `+∞`, and `∑' n, ENNReal.ofReal (a n) = ⊤` are equivalent. -/
theorem tfae_not_summable_of_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    List.TFAE [¬ Summable a, Tendsto (stepClock a) atTop atTop,
      ∑' n, ENNReal.ofReal (a n) = ⊤] := by
  have h13 : ¬ Summable a ↔ ∑' n, ENNReal.ofReal (a n) = ⊤ := by
    constructor
    · intro hns
      by_contra hne
      apply hns
      exact (ENNReal.summable_toReal hne).congr fun n ↦ ENNReal.toReal_ofReal (ha n)
    · intro htop hs
      exact hs.tsum_ofReal_ne_top htop
  tfae_have 1 ↔ 2 := (tendsto_stepClock_atTop_iff_not_summable ha).symm
  tfae_have 1 ↔ 3 := h13
  tfae_finish

/-- The cumulative algorithmic clock of a Robbins–Monro step-size sequence diverges to `+∞`. -/
theorem IsRobbinsMonroStepSize.tendsto_stepClock_atTop {a : ℕ → ℝ}
    (ha : IsRobbinsMonroStepSize a) :
    Tendsto (stepClock a) atTop atTop :=
  (tendsto_stepClock_atTop_iff_not_summable ha.nonneg).mpr ha.not_summable

/-- Every Robbins–Monro step-size sequence converges to `0`. -/
theorem IsRobbinsMonroStepSize.tendsto_zero {a : ℕ → ℝ} (ha : IsRobbinsMonroStepSize a) :
    Tendsto a atTop (𝓝 0) := by
  have hsq : Tendsto (fun n ↦ a n ^ 2) atTop (𝓝 0) := ha.summable_sq.tendsto_atTop_zero
  have hsqrt : Tendsto (fun n ↦ √(a n ^ 2)) atTop (𝓝 √0) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (ha.nonneg n)

/-- Scaling a Robbins–Monro step-size sequence by a positive constant preserves the
Robbins–Monro property. -/
theorem IsRobbinsMonroStepSize.const_mul {a : ℕ → ℝ} (ha : IsRobbinsMonroStepSize a) {c : ℝ}
    (hc : 0 < c) :
    IsRobbinsMonroStepSize (fun n ↦ c * a n) := by
  refine ⟨fun n ↦ mul_nonneg hc.le (ha.nonneg n), ?_, ?_⟩
  · intro hs
    apply ha.not_summable
    exact (hs.mul_left c⁻¹).congr fun n ↦ inv_mul_cancel_left₀ hc.ne' (a n)
  · exact (ha.summable_sq.mul_left (c ^ 2)).congr fun n ↦ (mul_pow c (a n) 2).symm

/-- Shifting a Robbins–Monro step-size sequence by `k : ℕ` indices preserves the Robbins–Monro
property. -/
theorem IsRobbinsMonroStepSize.shift {a : ℕ → ℝ} (ha : IsRobbinsMonroStepSize a) (k : ℕ) :
    IsRobbinsMonroStepSize (fun n ↦ a (n + k)) := by
  refine ⟨fun n ↦ ha.nonneg (n + k), ?_, ?_⟩
  · exact mt (summable_nat_add_iff k).mp ha.not_summable
  · exact (summable_nat_add_iff (f := fun n ↦ a n ^ 2) k).mpr ha.summable_sq

/-- Whenever `c * a k ≤ 1` for `k ∈ Finset.Ico m n`, the damping product
`∏ k ∈ Finset.Ico m n, (1 - c * a k)` is nonnegative. -/
theorem prod_one_sub_mul_nonneg {a : ℕ → ℝ} {c : ℝ} {m n : ℕ}
    (hca : ∀ k ∈ Finset.Ico m n, c * a k ≤ 1) :
    0 ≤ ∏ k ∈ Finset.Ico m n, (1 - c * a k) :=
  Finset.prod_nonneg fun k hk ↦ sub_nonneg.mpr (hca k hk)

/-- Exponential product damping bound: if `m ≤ n` and `c * a k ≤ 1` on `Finset.Ico m n`, then
`∏ k ∈ Finset.Ico m n, (1 - c * a k) ≤ Real.exp (-c * (stepClock a n - stepClock a m))`. -/
theorem prod_one_sub_mul_le_exp_neg_stepClock_sub {a : ℕ → ℝ} {c : ℝ} {m n : ℕ}
    (hmn : m ≤ n) (hca : ∀ k ∈ Finset.Ico m n, c * a k ≤ 1) :
    ∏ k ∈ Finset.Ico m n, (1 - c * a k) ≤
      Real.exp (-c * (stepClock a n - stepClock a m)) := by
  calc
    ∏ k ∈ Finset.Ico m n, (1 - c * a k)
      ≤ ∏ k ∈ Finset.Ico m n, Real.exp (-(c * a k)) :=
        Finset.prod_le_prod₀ (fun k hk ↦ sub_nonneg.mpr (hca k hk)) fun k _ ↦
          Real.one_sub_le_exp_neg (c * a k)
    _ = Real.exp (∑ k ∈ Finset.Ico m n, -(c * a k)) := (Real.exp_sum _ _).symm
    _ = Real.exp (-c * (stepClock a n - stepClock a m)) := by
        congr 1
        rw [stepClock_sub_of_le hmn, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]

/-- If `a` is nonnegative and non-summable, `c > 0`, and `c * a k ≤ 1` for all `k ≥ m`, then the
damping product `∏ k ∈ Finset.Ico m n, (1 - c * a k)` converges to `0` as `n → ∞`. -/
theorem tendsto_prod_one_sub_mul_zero {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hns : ¬ Summable a) {c : ℝ} (hc : 0 < c) {m : ℕ} (hca : ∀ k ≥ m, c * a k ≤ 1) :
    Tendsto (fun n ↦ ∏ k ∈ Finset.Ico m n, (1 - c * a k)) atTop (𝓝 0) := by
  have ht : Tendsto (stepClock a) atTop atTop :=
    (tendsto_stepClock_atTop_iff_not_summable ha).mpr hns
  have hsub : Tendsto (fun n ↦ stepClock a n - stepClock a m) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-stepClock a m) ht
  have hmul : Tendsto (fun n ↦ c * (stepClock a n - stepClock a m)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc hsub
  have hexp : Tendsto (fun n ↦ Real.exp (-c * (stepClock a n - stepClock a m))) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul).congr fun _ ↦ by simp [neg_mul]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
  · filter_upwards [eventually_ge_atTop m] with n _
    exact prod_one_sub_mul_nonneg fun k hk ↦ hca k (Finset.mem_Ico.mp hk).1
  · filter_upwards [eventually_ge_atTop m] with n hn
    exact prod_one_sub_mul_le_exp_neg_stepClock_sub hn fun k hk ↦ hca k (Finset.mem_Ico.mp hk).1

/-- For `c > 0` and `γ > 0`, `polyStepSize c γ p` is summable in `ℝ` if and only if `1 < p`. -/
theorem summable_polyStepSize_iff {c γ p : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    Summable (polyStepSize c γ p) ↔ 1 < p := by
  have heq : polyStepSize c γ p = fun n : ℕ ↦ c * (1 / |(n : ℝ) + γ| ^ p) := by
    ext n
    have hpos : 0 < (n : ℝ) + γ := by positivity
    rw [polyStepSize_apply, abs_of_pos hpos, mul_one_div]
  rw [heq, summable_mul_left_iff hc.ne', Real.summable_one_div_nat_add_rpow]

/-- Sharp Robbins–Monro exponent window for polynomial step-size schedules: for `c > 0` and
`γ > 0`, `polyStepSize c γ p` is a Robbins–Monro step-size schedule if and only if
`1 / 2 < p ∧ p ≤ 1`. -/
theorem isRobbinsMonroStepSize_polyStepSize_iff {c γ p : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    IsRobbinsMonroStepSize (polyStepSize c γ p) ↔ 1 / 2 < p ∧ p ≤ 1 := by
  have hsq : (fun n ↦ polyStepSize c γ p n ^ 2) = polyStepSize (c ^ 2) γ (2 * p) := by
    ext n
    have hpos : 0 ≤ (n : ℝ) + γ := by positivity
    rw [polyStepSize_apply, polyStepSize_apply, div_pow, mul_comm 2 p,
      Real.rpow_mul hpos p 2, Real.rpow_two]
  rw [isRobbinsMonroStepSize_iff, hsq, summable_polyStepSize_iff hc hγ,
    summable_polyStepSize_iff (sq_pos_of_pos hc) hγ]
  constructor
  · rintro ⟨_, hnp, h2p⟩
    exact ⟨by linarith, not_lt.mp hnp⟩
  · rintro ⟨hp1, hp2⟩
    exact ⟨polyStepSize_nonneg hc.le hγ, not_lt.mpr hp2, by linarith⟩

/-- For `c > 0` and `γ > 0`, the harmonic schedule `polyStepSize c γ 1` is a Robbins–Monro
step-size schedule. -/
theorem isRobbinsMonroStepSize_polyStepSize_one {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    IsRobbinsMonroStepSize (polyStepSize c γ 1) :=
  (isRobbinsMonroStepSize_polyStepSize_iff hc hγ).mpr ⟨by norm_num, le_rfl⟩

/-- The canonical harmonic step-size schedule `n ↦ 1 / (n + 1)` is a Robbins–Monro step-size
schedule. -/
theorem isRobbinsMonroStepSize_one_div_succ :
    IsRobbinsMonroStepSize (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
  have heq : (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) = polyStepSize 1 1 1 := by
    ext n
    simp [polyStepSize]
  rw [heq]
  exact isRobbinsMonroStepSize_polyStepSize_one one_pos one_pos

/-- The constant schedule `n ↦ 1` is not a Robbins–Monro step-size schedule. -/
theorem not_isRobbinsMonroStepSize_const_one :
    ¬ IsRobbinsMonroStepSize (fun _ : ℕ ↦ (1 : ℝ)) := by
  have heq : (fun _ : ℕ ↦ (1 : ℝ)) = polyStepSize 1 1 0 := by
    ext n
    simp [polyStepSize]
  rw [heq, isRobbinsMonroStepSize_polyStepSize_iff one_pos one_pos]
  norm_num

/-- The critical square-root schedule `n ↦ 1 / √(n + 1)` is not a Robbins–Monro step-size
schedule. -/
theorem not_isRobbinsMonroStepSize_one_div_sqrt_succ :
    ¬ IsRobbinsMonroStepSize (fun n : ℕ ↦ 1 / √((n : ℝ) + 1)) := by
  have heq : (fun n : ℕ ↦ 1 / √((n : ℝ) + 1)) = polyStepSize 1 1 (1 / 2) := by
    ext n
    rw [polyStepSize_apply, Real.sqrt_eq_rpow]
  rw [heq, isRobbinsMonroStepSize_polyStepSize_iff one_pos one_pos]
  norm_num

/-- The quadratic schedule `n ↦ 1 / (n + 1) ^ 2` is not a Robbins–Monro step-size schedule. -/
theorem not_isRobbinsMonroStepSize_one_div_sq_succ :
    ¬ IsRobbinsMonroStepSize (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
  have heq : (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) = polyStepSize 1 1 2 := by
    ext n
    rw [polyStepSize_apply, Real.rpow_two]
  rw [heq, isRobbinsMonroStepSize_polyStepSize_iff one_pos one_pos]
  norm_num

/-- Non-vacuity and non-triviality witness: there exist both a Robbins–Monro step-size schedule
and a nonnegative sequence that is not a Robbins–Monro step-size schedule. -/
theorem exists_isRobbinsMonroStepSize_and_not_isRobbinsMonroStepSize :
    (∃ a : ℕ → ℝ, IsRobbinsMonroStepSize a) ∧
      (∃ b : ℕ → ℝ, ¬ IsRobbinsMonroStepSize b) :=
  ⟨⟨fun n ↦ 1 / ((n : ℝ) + 1), isRobbinsMonroStepSize_one_div_succ⟩,
    ⟨fun _ ↦ 1, not_isRobbinsMonroStepSize_const_one⟩⟩

/-! ### Deterministic contraction-perturbation lemma -/

/-- Deterministic contraction-perturbation lemma: if `u`, `α`, and `γ` are nonnegative real
sequences such that `α` is not summable, `α n ≤ 1` eventually, `β n → 0`, `γ` is summable,
and `u (n + 1) ≤ (1 - α n) * u n + α n * β n + γ n` eventually, then `u n → 0`. -/
theorem tendsto_zero_of_contraction_perturbation {u α β γ : ℕ → ℝ}
    (hu : ∀ n, 0 ≤ u n) (hα : ∀ n, 0 ≤ α n) (hγ : ∀ n, 0 ≤ γ n)
    (hα_ns : ¬ Summable α) (hα_le : ∀ᶠ n in atTop, α n ≤ 1)
    (hβ : Tendsto β atTop (𝓝 0)) (hγ_sum : Summable γ)
    (hrec : ∀ᶠ n in atTop, u (n + 1) ≤ (1 - α n) * u n + α n * β n + γ n) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  have hβ_ev : ∀ᶠ n in atTop, β n ≤ ε / 3 := by
    have hio := hβ.eventually (gt_mem_nhds hε3)
    filter_upwards [hio] with n hn using hn.le
  have htail_tendsto : Tendsto (fun N ↦ ∑' k, γ (k + N)) atTop (𝓝 0) :=
    tendsto_sum_nat_add γ
  have hγ_ev : ∀ᶠ N in atTop, ∑' k, γ (k + N) ≤ ε / 3 := by
    filter_upwards [htail_tendsto.eventually (gt_mem_nhds hε3)] with N hN using hN.le
  obtain ⟨N, hN_all⟩ := (hα_le.and (hβ_ev.and (hrec.and hγ_ev))).exists_forall_of_atTop
  have hN_α : ∀ n ≥ N, α n ≤ 1 := fun n hn ↦ (hN_all n hn).1
  have hN_β : ∀ n ≥ N, β n ≤ ε / 3 := fun n hn ↦ (hN_all n hn).2.1
  have hN_rec : ∀ n ≥ N, u (n + 1) ≤ (1 - α n) * u n + α n * β n + γ n :=
    fun n hn ↦ (hN_all n hn).2.2.1
  have hN_γ : ∑' k, γ (k + N) ≤ ε / 3 := (hN_all N le_rfl).2.2.2
  let w : ℕ → ℝ := fun n ↦ max (u n - ε / 3) 0
  have hw_nonneg : ∀ n, 0 ≤ w n := fun n ↦ le_max_right _ _
  have hw_rec : ∀ n ≥ N, w (n + 1) ≤ (1 - α n) * w n + γ n := by
    intro n hn
    have h1α : 0 ≤ 1 - α n := sub_nonneg.mpr (hN_α n hn)
    have hstep : u (n + 1) - ε / 3 ≤ (1 - α n) * w n + γ n := by
      calc
        u (n + 1) - ε / 3
          ≤ (1 - α n) * u n + α n * β n + γ n - ε / 3 := by linarith [hN_rec n hn]
        _ ≤ (1 - α n) * u n + α n * (ε / 3) + γ n - ε / 3 := by
            gcongr
            · exact hα n
            · exact hN_β n hn
        _ = (1 - α n) * (u n - ε / 3) + γ n := by ring
        _ ≤ (1 - α n) * w n + γ n := by
            gcongr
            exact le_max_left _ _
    exact max_le hstep (add_nonneg (mul_nonneg h1α (hw_nonneg n)) (hγ n))
  have hprod_zero : Tendsto (fun n ↦ ∏ j ∈ Finset.Ico N n, (1 - α j)) atTop (𝓝 0) := by
    have h := tendsto_prod_one_sub_mul_zero hα hα_ns one_pos (m := N) (fun k hk ↦ by
      simpa only [one_mul] using hN_α k hk)
    simpa only [one_mul] using h
  have hprod_ev : ∀ᶠ n in atTop, w N * ∏ j ∈ Finset.Ico N n, (1 - α j) < ε / 3 := by
    have hmul0 : Tendsto (fun n ↦ w N * ∏ j ∈ Finset.Ico N n, (1 - α j)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hprod_zero.const_mul (w N)
    exact hmul0.eventually (gt_mem_nhds hε3)
  obtain ⟨N₁, hN₁⟩ := (eventually_ge_atTop N |>.and hprod_ev).exists_forall_of_atTop
  refine ⟨N₁, fun n hn₁ ↦ ?_⟩
  have hnN : N ≤ n := (hN₁ n hn₁).1
  have hwN_lt : w N * ∏ j ∈ Finset.Ico N n, (1 - α j) < ε / 3 := (hN₁ n hn₁).2
  have hgron := discrete_gronwall_prod_general hw_rec
    (fun k hk ↦ sub_nonneg.mpr (hN_α k hk)) hnN
  have hsum_le :
      ∑ k ∈ Finset.Ico N n, γ k * ∏ i ∈ Finset.Ico (k + 1) n, (1 - α i) ≤ ε / 3 := by
    calc
      ∑ k ∈ Finset.Ico N n, γ k * ∏ i ∈ Finset.Ico (k + 1) n, (1 - α i)
        ≤ ∑ k ∈ Finset.Ico N n, γ k * 1 := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (hγ k)
          refine Finset.prod_le_one₀ (fun i hi ↦ ?_) (fun i _ ↦ ?_)
          · exact sub_nonneg.mpr (hN_α i ((Finset.mem_Ico.mp hk).1.trans
              (Nat.le_succ k |>.trans (Finset.mem_Ico.mp hi).1)))
          · linarith [hα i]
      _ = ∑ k ∈ Finset.range (n - N), γ (k + N) := by
          simp only [mul_one, Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [add_comm]
      _ ≤ ∑' k, γ (k + N) := by
          exact ((summable_nat_add_iff N).mpr hγ_sum).sum_le_tsum _ fun k _ ↦ hγ (k + N)
      _ ≤ ε / 3 := hN_γ
  have hw_lt : w n < 2 * ε / 3 := by linarith
  have hu_lt : u n < ε := by
    have hle : u n - ε / 3 ≤ w n := le_max_left _ _
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu n)]
  exact hu_lt

/-! ### Chung's rate lemma for harmonic and subharmonic contractions -/

/-- Convex-combination boundedness helper: if `0 ≤ α n ≤ 1` and
`v (n + 1) ≤ (1 - α n) * v n + α n * C` for all `n ≥ N`, then `v` is uniformly bounded above
on `ℕ` by a nonnegative constant. -/
private lemma exists_nonneg_bound_of_convex_rec {v α : ℕ → ℝ} {C : ℝ} {N : ℕ}
    (hC : 0 ≤ C) (hα0 : ∀ n ≥ N, 0 ≤ α n) (hα1 : ∀ n ≥ N, α n ≤ 1)
    (hrec : ∀ n ≥ N, v (n + 1) ≤ (1 - α n) * v n + α n * C) :
    ∃ M ≥ 0, ∀ n : ℕ, v n ≤ M := by
  let S : Finset ℝ := (Finset.range (N + 1)).image v ∪ {C}
  have hC_mem : C ∈ S := Finset.mem_union_right _ (Finset.mem_singleton_self C)
  let M : ℝ := S.max' ⟨C, hC_mem⟩
  have hCM : C ≤ M := Finset.le_max' S C hC_mem
  have hM0 : 0 ≤ M := hC.trans hCM
  have hinit : ∀ k ≤ N, v k ≤ M := by
    intro k hk
    refine Finset.le_max' S (v k) (Finset.mem_union_left _ ?_)
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
  have hge : ∀ n ≥ N, v n ≤ M := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hinit N le_rfl
    | succ k hk ih =>
      have h1 : (1 - α k) * v k ≤ (1 - α k) * M :=
        mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hα1 k hk))
      have h2 : α k * C ≤ α k * M :=
        mul_le_mul_of_nonneg_left hCM (hα0 k hk)
      linarith [hrec k hk]
  refine ⟨M, hM0, fun n ↦ ?_⟩
  by_cases hn : n ≤ N
  · exact hinit n hn
  · exact hge n (Nat.le_of_not_le hn)

/-- Local first-order bound for `(1 + t) ^ q * (1 - μ * t)` near `t = 0^+` when `0 < q < μ`. -/
private lemma eventually_nhdsGT_rpow_one_add_mul_one_sub {q μ : ℝ} (hq : 0 < q) (hμ : q < μ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < 1 - μ * t ∧ (1 + t) ^ q ≤ 2 ∧ ((μ - q) / 2) * t ≤ 1 ∧
        (1 + t) ^ q * (1 - μ * t) ≤ 1 - ((μ - q) / 2) * t := by
  have hμ_pos : 0 < μ := hq.trans hμ
  have hderiv1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ q) q 0 := by
    have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have hr := hadd.rpow_const (p := q) (Or.inl (by norm_num))
    convert hr using 1
    simp
  have hderiv2 : HasDerivAt (fun t : ℝ ↦ 1 - μ * t) (-μ) 0 := by
    have hmul : HasDerivAt (fun t : ℝ ↦ μ * t) (μ * 1) 0 := (hasDerivAt_id 0).const_mul μ
    simpa using hmul.const_sub 1
  have hderivφ : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ q * (1 - μ * t)) (q - μ) 0 := by
    convert hderiv1.fun_mul hderiv2 using 1
    simp
    ring
  have hslope := hderivφ.tendsto_slope_zero_right
  have hlt : q - μ < -((μ - q) / 2) := by linarith [hμ_pos]
  have hev_slope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ • (((1 + (0 + t)) ^ q * (1 - μ * (0 + t))) -
        ((1 + 0) ^ q * (1 - μ * 0))) < -((μ - q) / 2) :=
    hslope.eventually (gt_mem_nhds hlt)
  have hcont1 : Tendsto (fun t : ℝ ↦ 1 - μ * t) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ ↦ 1 - μ * t) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcont2 : Tendsto (fun t : ℝ ↦ (1 + t) ^ q) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun t : ℝ ↦ (1 + t) ^ q) 0 := by
      refine ContinuousAt.rpow ?_ continuousAt_const (Or.inl (by norm_num))
      exact continuousAt_const.add continuousAt_id
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hcont3 : Tendsto (fun t : ℝ ↦ ((μ - q) / 2) * t) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ ((μ - q) / 2) * t) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hev_slope,
    hcont1.eventually (lt_mem_nhds zero_lt_one),
    hcont2.eventually (gt_mem_nhds one_lt_two),
    hcont3.eventually (gt_mem_nhds zero_lt_one)] with t ht hst h1 h2 h3
  have ht_pos : 0 < t := ht
  refine ⟨h1, h2.le, h3.le, ?_⟩
  simp only [zero_add, add_zero, Real.one_rpow, mul_zero, sub_zero, mul_one,
    smul_eq_mul] at hst
  have hmul_lt := mul_lt_mul_of_pos_left hst ht_pos
  rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul_lt
  linarith

/-- Chung's harmonic big-O rate lemma: if `0 ≤ u n`, `0 < γ`, `0 < q < μ`, `0 ≤ K`, and
`u (n + 1) ≤ (1 - μ / (n + γ)) * u n + K / (n + γ) ^ (1 + q)` for all `n ≥ n₀`, then there
exists `M ≥ 0` such that `(n + γ) ^ q * u n ≤ M` for all `n : ℕ`. -/
theorem chung_rate_harmonic_bigO {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) {γ q μ K : ℝ}
    (hγ : 0 < γ) (hq : 0 < q) (hμ : q < μ) (hK : 0 ≤ K) {n₀ : ℕ}
    (hrec : ∀ n ≥ n₀, u (n + 1) ≤ (1 - μ / (n + γ)) * u n + K / (n + γ) ^ (1 + q)) :
    ∃ M ≥ 0, ∀ n : ℕ, (n + γ) ^ q * u n ≤ M := by
  let δ : ℝ := (μ - q) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let s : ℕ → ℝ := fun n ↦ ((n : ℝ) + γ)⁻¹
  have hs_pos : ∀ n, 0 < s n := fun n ↦ inv_pos.mpr (by positivity)
  have hs_tendsto : Tendsto s atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hs_pos⟩
    have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) + γ) atTop atTop :=
      tendsto_atTop_add_const_right atTop γ tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp htop
  have hev := hs_tendsto.eventually (eventually_nhdsGT_rpow_one_add_mul_one_sub hq hμ)
  obtain ⟨N₁, hN₁⟩ := (eventually_ge_atTop n₀ |>.and hev).exists_forall_of_atTop
  let v : ℕ → ℝ := fun n ↦ ((n : ℝ) + γ) ^ q * u n
  refine exists_nonneg_bound_of_convex_rec (v := v) (α := fun n ↦ δ * s n) (C := 2 * K / δ)
    (N := N₁) (div_nonneg (mul_nonneg (by positivity) hK) hδ.le)
    (fun n _ ↦ mul_nonneg hδ.le (hs_pos n).le)
    (fun n hn ↦ (hN₁ n hn).2.2.2.1) ?_
  intro n hn
  obtain ⟨hn₀, _, h1s2, _, hφ⟩ := hN₁ n hn
  have hng_pos : 0 < (n : ℝ) + γ := by positivity
  have hn1g_pos : 0 < ((n + 1 : ℕ) : ℝ) + γ := by positivity
  have hratio : (((n + 1 : ℕ) : ℝ) + γ) ^ q = ((n : ℝ) + γ) ^ q * (1 + s n) ^ q := by
    have hsplit : ((n + 1 : ℕ) : ℝ) + γ = ((n : ℝ) + γ) * (1 + s n) := by
      dsimp [s]
      push_cast
      field_simp [hng_pos.ne']
      ring
    rw [hsplit, Real.mul_rpow hng_pos.le (by positivity)]
  have hstep := mul_le_mul_of_nonneg_left (hrec n hn₀) (Real.rpow_nonneg hn1g_pos.le q)
  have hterm1 : (((n + 1 : ℕ) : ℝ) + γ) ^ q * ((1 - μ / ((n : ℝ) + γ)) * u n) =
      ((1 + s n) ^ q * (1 - μ * s n)) * v n := by
    rw [hratio]
    dsimp [v, s]
    rw [div_eq_mul_inv]
    ring
  have hterm2 : (((n + 1 : ℕ) : ℝ) + γ) ^ q * (K / ((n : ℝ) + γ) ^ (1 + q)) =
      (1 + s n) ^ q * K * s n := by
    rw [hratio, add_comm 1 q, Real.rpow_add hng_pos, Real.rpow_one]
    dsimp [s]
    field_simp [(Real.rpow_pos_of_pos hng_pos q).ne', hng_pos.ne']
  calc
    v (n + 1)
      ≤ (((n + 1 : ℕ) : ℝ) + γ) ^ q * ((1 - μ / ((n : ℝ) + γ)) * u n +
          K / ((n : ℝ) + γ) ^ (1 + q)) := hstep
    _ = ((1 + s n) ^ q * (1 - μ * s n)) * v n + (1 + s n) ^ q * K * s n := by
        rw [mul_add, hterm1, hterm2]
    _ ≤ (1 - δ * s n) * v n + 2 * K * s n := by
        have hv_nn : 0 ≤ v n := mul_nonneg (Real.rpow_nonneg hng_pos.le q) (hu n)
        have hks_nn : 0 ≤ K * s n := mul_nonneg hK (hs_pos n).le
        have h1 : ((1 + s n) ^ q * (1 - μ * s n)) * v n ≤ (1 - δ * s n) * v n :=
          mul_le_mul_of_nonneg_right hφ hv_nn
        have h2 : (1 + s n) ^ q * K * s n ≤ 2 * K * s n := by
          calc
            (1 + s n) ^ q * K * s n = (1 + s n) ^ q * (K * s n) := by ring
            _ ≤ 2 * (K * s n) := mul_le_mul_of_nonneg_right h1s2 hks_nn
            _ = 2 * K * s n := by ring
        linarith
    _ = (1 - δ * s n) * v n + (δ * s n) * (2 * K / δ) := by
        field_simp [hδ.ne']

/-- Chung's harmonic little-o rate lemma: if `0 ≤ u n`, `0 < γ`, `0 < q < μ`, `β n → 0`, and
`u (n + 1) ≤ (1 - μ / (n + γ)) * u n + β n / (n + γ) ^ (1 + q)` eventually, then
`(n + γ) ^ q * u n → 0` as `n → ∞`. -/
theorem chung_rate_harmonic_littleO {u β : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) {γ q μ : ℝ}
    (hγ : 0 < γ) (hq : 0 < q) (hμ : q < μ) (hβ : Tendsto β atTop (𝓝 0))
    (hrec : ∀ᶠ n in atTop,
      u (n + 1) ≤ (1 - μ / (n + γ)) * u n + β n / (n + γ) ^ (1 + q)) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + γ) ^ q * u n) atTop (𝓝 0) := by
  let δ : ℝ := (μ - q) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let s : ℕ → ℝ := fun n ↦ ((n : ℝ) + γ)⁻¹
  have hs_pos : ∀ n, 0 < s n := fun n ↦ inv_pos.mpr (by positivity)
  have hs_tendsto : Tendsto s atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hs_pos⟩
    have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) + γ) atTop atTop :=
      tendsto_atTop_add_const_right atTop γ tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp htop
  have hev := hs_tendsto.eventually (eventually_nhdsGT_rpow_one_add_mul_one_sub hq hμ)
  let v : ℕ → ℝ := fun n ↦ ((n : ℝ) + γ) ^ q * u n
  have hv_nn : ∀ n, 0 ≤ v n := fun n ↦
    mul_nonneg (Real.rpow_nonneg (by positivity) q) (hu n)
  have hα_eq : (fun n ↦ δ * s n) = polyStepSize δ γ 1 := by
    ext n
    rw [polyStepSize_apply, Real.rpow_one, div_eq_mul_inv]
  have hα_ns : ¬ Summable (fun n ↦ δ * s n) := by
    rw [hα_eq]
    exact (isRobbinsMonroStepSize_polyStepSize_one hδ hγ).not_summable
  have hα_le : ∀ᶠ n in atTop, δ * s n ≤ 1 := by
    filter_upwards [hev] with n hn using hn.2.2.1
  have hβ'_tendsto : Tendsto (fun n ↦ 2 * |β n| / δ) atTop (𝓝 0) := by
    have habs : Tendsto (fun n ↦ |β n|) atTop (𝓝 0) := by
      simpa using hβ.abs
    have hmul := (habs.const_mul 2).div_const δ
    simpa using hmul
  refine tendsto_zero_of_contraction_perturbation hv_nn
    (fun n ↦ mul_nonneg hδ.le (hs_pos n).le) (fun _ ↦ le_rfl)
    hα_ns hα_le hβ'_tendsto summable_zero ?_
  filter_upwards [hrec, hev] with n hn_rec ⟨_, h1s2, _, hφ⟩
  have hng_pos : 0 < (n : ℝ) + γ := by positivity
  have hn1g_pos : 0 < ((n + 1 : ℕ) : ℝ) + γ := by positivity
  have hratio : (((n + 1 : ℕ) : ℝ) + γ) ^ q = ((n : ℝ) + γ) ^ q * (1 + s n) ^ q := by
    have hsplit : ((n + 1 : ℕ) : ℝ) + γ = ((n : ℝ) + γ) * (1 + s n) := by
      dsimp [s]
      push_cast
      field_simp [hng_pos.ne']
      ring
    rw [hsplit, Real.mul_rpow hng_pos.le (by positivity)]
  have hrec_abs :
      u (n + 1) ≤ (1 - μ / ((n : ℝ) + γ)) * u n + |β n| / ((n : ℝ) + γ) ^ (1 + q) := by
    have hdiv_le : β n / ((n : ℝ) + γ) ^ (1 + q) ≤ |β n| / ((n : ℝ) + γ) ^ (1 + q) :=
      div_le_div_of_nonneg_right (le_abs_self (β n))
        (Real.rpow_nonneg hng_pos.le (1 + q))
    linarith [hn_rec]
  have hstep := mul_le_mul_of_nonneg_left hrec_abs (Real.rpow_nonneg hn1g_pos.le q)
  have hterm1 : (((n + 1 : ℕ) : ℝ) + γ) ^ q * ((1 - μ / ((n : ℝ) + γ)) * u n) =
      ((1 + s n) ^ q * (1 - μ * s n)) * v n := by
    rw [hratio]
    dsimp [v, s]
    rw [div_eq_mul_inv]
    ring
  have hterm2 : (((n + 1 : ℕ) : ℝ) + γ) ^ q * (|β n| / ((n : ℝ) + γ) ^ (1 + q)) =
      (1 + s n) ^ q * |β n| * s n := by
    rw [hratio, add_comm 1 q, Real.rpow_add hng_pos, Real.rpow_one]
    dsimp [s]
    field_simp [(Real.rpow_pos_of_pos hng_pos q).ne', hng_pos.ne']
  calc
    v (n + 1)
      ≤ ((1 + s n) ^ q * (1 - μ * s n)) * v n + (1 + s n) ^ q * |β n| * s n := by
        simpa only [mul_add, hterm1, hterm2] using hstep
    _ ≤ (1 - δ * s n) * v n + 2 * |β n| * s n := by
        have hks_nn : 0 ≤ |β n| * s n := mul_nonneg (abs_nonneg _) (hs_pos n).le
        have h1 : ((1 + s n) ^ q * (1 - μ * s n)) * v n ≤ (1 - δ * s n) * v n :=
          mul_le_mul_of_nonneg_right hφ (hv_nn n)
        have h2 : (1 + s n) ^ q * |β n| * s n ≤ 2 * |β n| * s n := by
          calc
            (1 + s n) ^ q * |β n| * s n = (1 + s n) ^ q * (|β n| * s n) := by ring
            _ ≤ 2 * (|β n| * s n) := mul_le_mul_of_nonneg_right h1s2 hks_nn
            _ = 2 * |β n| * s n := by ring
        linarith
    _ = (1 - δ * s n) * v n + (δ * s n) * (2 * |β n| / δ) + 0 := by
        field_simp [hδ.ne']
        ring

/-- Chung's subharmonic polynomial big-O rate lemma: for `a = polyStepSize c γ p` with `c > 0`,
`γ > 0`, and `0 < p < 1`, if `0 ≤ u n`, `0 < μ`, `0 ≤ K`, and
`u (n + 1) ≤ (1 - μ * a n) * u n + K * a n ^ 2` for all `n ≥ n₀`, then there exists `M ≥ 0`
such that `u n ≤ M * a n` for all `n : ℕ`. -/
theorem chung_rate_subharmonic_bigO {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) {c γ p μ K : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (hp0 : 0 < p) (hp1 : p < 1)
    (hμ : 0 < μ) (hK : 0 ≤ K) {n₀ : ℕ}
    (hrec : ∀ n ≥ n₀,
      u (n + 1) ≤ (1 - μ * polyStepSize c γ p n) * u n + K * polyStepSize c γ p n ^ 2) :
    ∃ M ≥ 0, ∀ n : ℕ, u n ≤ M * polyStepSize c γ p n := by
  let a : ℕ → ℝ := polyStepSize c γ p
  have ha_pos : ∀ n, 0 < a n := polyStepSize_pos hc hγ
  let s : ℕ → ℝ := fun n ↦ ((n : ℝ) + γ)⁻¹
  have hs_pos : ∀ n, 0 < s n := fun n ↦ inv_pos.mpr (by positivity)
  have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) + γ) atTop atTop :=
    tendsto_atTop_add_const_right atTop γ tendsto_natCast_atTop_atTop
  have hs_tendsto : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp htop, Eventually.of_forall hs_pos⟩
  have ha_zero : Tendsto a atTop (𝓝 0) := by
    have hrpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + γ) ^ (-p)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hp0).comp htop
    have hmul : Tendsto (fun n : ℕ ↦ c * ((n : ℝ) + γ) ^ (-p)) atTop (𝓝 0) := by
      simpa using hrpow.const_mul c
    refine hmul.congr fun n ↦ ?_
    have hng : 0 < (n : ℝ) + γ := by positivity
    dsimp [a]
    rw [polyStepSize_apply, Real.rpow_neg hng.le, div_eq_mul_inv]
  have hratio_eq : ∀ n, a n / a (n + 1) = (1 + s n) ^ p := by
    intro n
    have hng : 0 < (n : ℝ) + γ := by positivity
    have hsplit : ((n + 1 : ℕ) : ℝ) + γ = ((n : ℝ) + γ) * (1 + s n) := by
      dsimp [s]
      push_cast
      field_simp [hng.ne']
      ring
    dsimp [a]
    rw [polyStepSize_apply, polyStepSize_apply, hsplit,
      Real.mul_rpow hng.le (by positivity)]
    field_simp [hc.ne', (Real.rpow_pos_of_pos hng p).ne',
      (Real.rpow_pos_of_pos (by positivity : 0 < 1 + s n) p).ne']
  have hderiv : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ p) p 0 := by
    have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have hr := hadd.rpow_const (p := p) (Or.inl (by norm_num))
    convert hr using 1
    simp
  have hslope_s : Tendsto (fun n ↦ ((1 + s n) ^ p - 1) / s n) atTop (𝓝 p) := by
    have hcomp := hderiv.tendsto_slope_zero_right.comp hs_tendsto
    refine hcomp.congr fun n ↦ ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  have hsa_zero : Tendsto (fun n ↦ s n / a n) atTop (𝓝 0) := by
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have hrpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + γ) ^ (-(1 - p))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop h1p).comp htop
    have hmul :
        Tendsto (fun n : ℕ ↦ c⁻¹ * ((n : ℝ) + γ) ^ (-(1 - p))) atTop (𝓝 0) := by
      simpa using hrpow.const_mul c⁻¹
    refine hmul.congr fun n ↦ ?_
    have hng : 0 < (n : ℝ) + γ := by positivity
    have hexp : -(1 - p) = p - 1 := by ring
    rw [hexp, Real.rpow_sub hng, Real.rpow_one]
    dsimp [s, a]
    rw [polyStepSize_apply]
    field_simp [hc.ne', hng.ne', (Real.rpow_pos_of_pos hng p).ne']
  have hq_zero : Tendsto (fun n ↦ (a n / a (n + 1) - 1) / a n) atTop (𝓝 0) := by
    have hprod :
        Tendsto (fun n ↦ (((1 + s n) ^ p - 1) / s n) * (s n / a n)) atTop (𝓝 (p * 0)) :=
      hslope_s.mul hsa_zero
    rw [mul_zero] at hprod
    refine hprod.congr fun n ↦ ?_
    rw [hratio_eq n]
    field_simp [(hs_pos n).ne', (ha_pos n).ne']
  have hratio_one : Tendsto (fun n ↦ a n / a (n + 1)) atTop (𝓝 1) := by
    have hc_rpow : ContinuousAt (fun t : ℝ ↦ (1 + t) ^ p) 0 := by
      refine ContinuousAt.rpow ?_ continuousAt_const (Or.inl (by norm_num))
      exact continuousAt_const.add continuousAt_id
    have ht0 : Tendsto (fun t : ℝ ↦ (1 + t) ^ p) (𝓝[>] 0) (𝓝 1) := by
      simpa using hc_rpow.tendsto.mono_left nhdsWithin_le_nhds
    have ht : Tendsto (fun n ↦ (1 + s n) ^ p) atTop (𝓝 1) :=
      (ht0.comp hs_tendsto).congr fun _ ↦ rfl
    exact ht.congr fun n ↦ (hratio_eq n).symm
  have hlim_μ :
      Tendsto (fun n ↦ (1 - (a n / a (n + 1)) * (1 - μ * a n)) / a n) atTop (𝓝 μ) := by
    have hcomb : Tendsto (fun n ↦ μ * (a n / a (n + 1)) - (a n / a (n + 1) - 1) / a n)
        atTop (𝓝 (μ * 1 - 0)) :=
      (hratio_one.const_mul μ).sub hq_zero
    rw [mul_one, sub_zero] at hcomb
    refine hcomb.congr fun n ↦ ?_
    field_simp [(ha_pos n).ne']
    ring
  have hμ2 : 0 < μ / 2 := half_pos hμ
  have hev_μ : ∀ᶠ n in atTop, μ / 2 < (1 - (a n / a (n + 1)) * (1 - μ * a n)) / a n :=
    hlim_μ.eventually (lt_mem_nhds (half_lt_self hμ))
  have hev_r2 : ∀ᶠ n in atTop, a n / a (n + 1) < 2 :=
    hratio_one.eventually (gt_mem_nhds one_lt_two)
  have hev_a : ∀ᶠ n in atTop, μ * a n < 1 := by
    have hμa : Tendsto (fun n ↦ μ * a n) atTop (𝓝 0) := by
      simpa using ha_zero.const_mul μ
    exact hμa.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨N₂, hN₂⟩ :=
    (eventually_ge_atTop n₀ |>.and (hev_μ.and (hev_r2.and hev_a))).exists_forall_of_atTop
  let w : ℕ → ℝ := fun n ↦ u n / a n
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_bound_of_convex_rec
    (v := w) (α := fun n ↦ (μ / 2) * a n) (C := 4 * K / μ) (N := N₂)
    (by positivity)
    (fun n _ ↦ mul_nonneg hμ2.le (ha_pos n).le)
    (fun n hn ↦ by linarith [(hN₂ n hn).2.2.2])
    (fun n hn ↦ by
      obtain ⟨hn₀, hμ_lt, hr_lt, _⟩ := hN₂ n hn
      have han : 0 < a n := ha_pos n
      have han1 : 0 < a (n + 1) := ha_pos (n + 1)
      have hcoeff : (a n / a (n + 1)) * (1 - μ * a n) ≤ 1 - (μ / 2) * a n := by
        have hm := mul_lt_mul_of_pos_right hμ_lt han
        rw [div_mul_cancel₀ _ han.ne'] at hm
        linarith
      have hdiv := div_le_div_of_nonneg_right (hrec n hn₀) han1.le
      have hw_nn : 0 ≤ w n := div_nonneg (hu n) han.le
      calc
        w (n + 1)
          ≤ ((1 - μ * a n) * u n + K * a n ^ 2) / a (n + 1) := hdiv
        _ = ((a n / a (n + 1)) * (1 - μ * a n)) * w n + K * (a n / a (n + 1)) * a n := by
            dsimp [w]
            field_simp [han.ne', han1.ne']
        _ ≤ (1 - (μ / 2) * a n) * w n + K * 2 * a n := by
            have h1 : ((a n / a (n + 1)) * (1 - μ * a n)) * w n ≤ (1 - (μ / 2) * a n) * w n :=
              mul_le_mul_of_nonneg_right hcoeff hw_nn
            have h2 : K * (a n / a (n + 1)) * a n ≤ K * 2 * a n := by
              have hKa : 0 ≤ K * a n := mul_nonneg hK han.le
              calc
                K * (a n / a (n + 1)) * a n = (a n / a (n + 1)) * (K * a n) := by ring
                _ ≤ 2 * (K * a n) := mul_le_mul_of_nonneg_right hr_lt.le hKa
                _ = K * 2 * a n := by ring
            linarith
        _ = (1 - (μ / 2) * a n) * w n + ((μ / 2) * a n) * (4 * K / μ) := by
            field_simp [hμ.ne']
            ring)
  exact ⟨M, hM0, fun n ↦ (div_le_iff₀ (ha_pos n)).mp (hM n)⟩

end ProbabilityTheory
