/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Probability/Martingale/Transform/Basic.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import Mathlib.Probability.Martingale.Basic

/-!
# Discrete Martingale Transforms, Quadratic Variations, and Stopping Preservation

This module develops the foundational Banach- and real-valued theory of discrete-time martingale
transforms, pathwise optional and predictable quadratic variations, previsible stopping
representations, and preservation of martingales, submartingales, and supermartingales under
predictable multipliers:

1. Discrete martingale transforms `MeasureTheory.martingaleTransform`, pathwise optional quadratic
   variation `MeasureTheory.quadraticVariation`, and predictable quadratic variation (angle-bracket
   process) `MeasureTheory.predictableQuadVariation`, together with recurrence, bilinearity,
   adaptedness, predictability, integrability, and monotonicity APIs.
2. Previsible stopping indicators `MeasureTheory.stoppingIndicator`, exact pathwise stopped-process
   recovery `MeasureTheory.stoppedProcess_eq_add_martingaleTransform`, and preservation of
   Banach-valued martingales as well as real-valued submartingales and supermartingales under
   general integrable predictable multipliers on $\sigma$-finite filtrations.

## Main declarations

* `MeasureTheory.martingaleTransform`: discrete martingale transform
  $(H \bullet X)_n(\omega) = \sum_{k=0}^{n-1} H_{k+1}(\omega) (X_{k+1}(\omega) - X_k(\omega))$.
* `MeasureTheory.quadraticVariation`: optional (pathwise) quadratic variation
  $[X]_n(\omega) = \sum_{k=0}^{n-1} \|X_{k+1}(\omega) - X_k(\omega)\|^2$.
* `MeasureTheory.predictableQuadVariation`: predictable quadratic variation (angle-bracket process)
  $\langle X \rangle_n(\omega) = \sum_{k=0}^{n-1}
  \mathbb{E}_\mu[\|X_{k+1} - X_k\|^2 \mid \mathcal{F}_k](\omega)$.
* `MeasureTheory.stoppingIndicator`, `MeasureTheory.stoppedProcess_eq_add_martingaleTransform`:
  previsible indicator $H^\tau_{k+1} = \mathbf{1}_{\{k < \tau\}}$ and stopped-process identity
  $X^\tau_n = X_0 + (H^\tau \bullet X)_n$.
* `MeasureTheory.StronglyAdapted.martingaleTransform`,
  `MeasureTheory.Martingale.martingaleTransform`,
  `MeasureTheory.Martingale.integral_martingaleTransform_eq_zero`,
  `MeasureTheory.Martingale.martingaleTransform_of_bdd`,
  `MeasureTheory.Submartingale.martingaleTransform`,
  `MeasureTheory.Supermartingale.martingaleTransform`: adaptedness and preservation of martingales,
  submartingales, and supermartingales under predictable multipliers.
-/

public section

open Filter Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### Discrete martingale transform -/

section MartingaleTransform

variable {Ω E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The discrete martingale transform $(H \bullet X)_n(\omega) = \sum_{k=0}^{n-1} H_{k+1}(\omega)
\cdot (X_{k+1}(\omega) - X_k(\omega))$ of a discrete-time process $X : \mathbb{N} \to \Omega \to E$
by a real-valued multiplier process $H : \mathbb{N} \to \Omega \to \mathbb{R}$. -/
def martingaleTransform (H : ℕ → Ω → ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) : E :=
  ∑ k ∈ Finset.range n, H (k + 1) ω • (X (k + 1) ω - X k ω)

/-- Definitional equation for the discrete martingale transform `martingaleTransform`. -/
theorem martingaleTransform_def (H : ℕ → Ω → ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    martingaleTransform H X n ω = ∑ k ∈ Finset.range n, H (k + 1) ω • (X (k + 1) ω - X k ω) :=
  (rfl)

/-- At time `0`, any discrete martingale transform vanishes identically. -/
@[simp, grind =]
theorem martingaleTransform_zero (H : ℕ → Ω → ℝ) (X : ℕ → Ω → E) (ω : Ω) :
    martingaleTransform H X 0 ω = 0 := by
  simp [martingaleTransform_def]

/-- One-step recurrence for a discrete martingale transform at time `n + 1`. -/
@[simp, grind =]
theorem martingaleTransform_succ (H : ℕ → Ω → ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    martingaleTransform H X (n + 1) ω =
      martingaleTransform H X n ω + H (n + 1) ω • (X (n + 1) ω - X n ω) := by
  rw [martingaleTransform_def, Finset.sum_range_succ, ← martingaleTransform_def]

/-- One-step increment recovery for a discrete martingale transform:
$(H \bullet X)_{n+1}(\omega) - (H \bullet X)_n(\omega) = H_{n+1}(\omega) \cdot (X_{n+1}(\omega) -
X_n(\omega))$. -/
theorem martingaleTransform_sub_prev (H : ℕ → Ω → ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    martingaleTransform H X (n + 1) ω - martingaleTransform H X n ω =
      H (n + 1) ω • (X (n + 1) ω - X n ω) := by
  rw [martingaleTransform_succ, add_sub_cancel_left]

/-- Additivity of the discrete martingale transform in the multiplier process. -/
theorem martingaleTransform_add_left (H K : ℕ → Ω → ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    martingaleTransform (H + K) X n ω =
      martingaleTransform H X n ω + martingaleTransform K X n ω := by
  simp only [martingaleTransform_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Additivity of the discrete martingale transform in the integrator process. -/
theorem martingaleTransform_add_right (H : ℕ → Ω → ℝ) (X Y : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    martingaleTransform H (X + Y) n ω =
      martingaleTransform H X n ω + martingaleTransform H Y n ω := by
  simp only [martingaleTransform_def, Pi.add_apply, add_sub_add_comm, smul_add,
    Finset.sum_add_distrib]

/-- The discrete martingale transform with zero multiplier process vanishes identically. -/
@[simp]
theorem martingaleTransform_zero_left (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    martingaleTransform 0 X n ω = 0 := by
  simp [martingaleTransform_def]

/-- The discrete martingale transform of the identically zero process vanishes identically. -/
@[simp]
theorem martingaleTransform_zero_right (H : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    martingaleTransform H (0 : ℕ → Ω → E) n ω = 0 := by
  simp [martingaleTransform_def]

/-- Negating the multiplier process negates the discrete martingale transform. -/
@[simp]
theorem martingaleTransform_neg_left (H : ℕ → Ω → ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    martingaleTransform (-H) X n ω = -martingaleTransform H X n ω := by
  simp [martingaleTransform_def, Finset.sum_neg_distrib]

/-- Negating the integrator process negates the discrete martingale transform. -/
@[simp]
theorem martingaleTransform_neg_right (H : ℕ → Ω → ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    martingaleTransform H (-X) n ω = -martingaleTransform H X n ω := by
  rw [martingaleTransform_def, martingaleTransform_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.neg_apply, ← smul_neg, neg_sub]
  congr 1
  abel

/-- Subtraction linearity of the discrete martingale transform in the multiplier process. -/
theorem martingaleTransform_sub_left (H K : ℕ → Ω → ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    martingaleTransform (H - K) X n ω =
      martingaleTransform H X n ω - martingaleTransform K X n ω := by
  rw [sub_eq_add_neg, martingaleTransform_add_left, martingaleTransform_neg_left, ← sub_eq_add_neg]

/-- Subtraction linearity of the discrete martingale transform in the integrator process. -/
theorem martingaleTransform_sub_right (H : ℕ → Ω → ℝ) (X Y : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    martingaleTransform H (X - Y) n ω =
      martingaleTransform H X n ω - martingaleTransform H Y n ω := by
  rw [sub_eq_add_neg, martingaleTransform_add_right, martingaleTransform_neg_right,
    ← sub_eq_add_neg]

/-- Scalar homogeneity of the discrete martingale transform in the multiplier process. -/
theorem martingaleTransform_smul_left (c : ℝ) (H : ℕ → Ω → ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    martingaleTransform (c • H) X n ω = c • martingaleTransform H X n ω := by
  simp only [martingaleTransform_def, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- Scalar homogeneity of the discrete martingale transform in the integrator process. -/
theorem martingaleTransform_smul_right (c : ℝ) (H : ℕ → Ω → ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    martingaleTransform H (c • X) n ω = c • martingaleTransform H X n ω := by
  simp only [martingaleTransform_def, Pi.smul_apply, ← smul_sub, smul_comm _ c, Finset.smul_sum]

/-- The discrete martingale transform of a time-constant integrator process vanishes identically. -/
@[simp]
theorem martingaleTransform_const_right (H : ℕ → Ω → ℝ) (x : Ω → E) (n : ℕ) (ω : Ω) :
    martingaleTransform H (fun _ ↦ x) n ω = 0 := by
  simp [martingaleTransform_def]

/-- Transforming any discrete-time process by the constant unit multiplier $H \equiv 1$ recovers
the total increment $X_n(\omega) - X_0(\omega)$. -/
@[simp]
theorem martingaleTransform_const_one (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    martingaleTransform (fun _ _ ↦ 1) X n ω = X n ω - X 0 ω := by
  induction n with
  | zero => simp
  | succ k ih => rw [martingaleTransform_succ, ih, one_smul, sub_add_sub_cancel']

end MartingaleTransform

/-! ### Optional and predictable quadratic variations -/

section QuadraticVariation

variable {Ω E : Type*} [SeminormedAddCommGroup E]

/-- The optional (pathwise) quadratic variation $[X]_n(\omega) = \sum_{k=0}^{n-1}
\|X_{k+1}(\omega) - X_k(\omega)\|^2$ of a discrete-time process $X : \mathbb{N} \to \Omega \to E$.
-/
def quadraticVariation (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, ‖X (k + 1) ω - X k ω‖ ^ 2

/-- Definitional equation for the optional quadratic variation `quadraticVariation`. -/
theorem quadraticVariation_def (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    quadraticVariation X n ω = ∑ k ∈ Finset.range n, ‖X (k + 1) ω - X k ω‖ ^ 2 :=
  (rfl)

/-- At time `0`, the optional quadratic variation vanishes identically. -/
@[simp, grind =]
theorem quadraticVariation_zero (X : ℕ → Ω → E) (ω : Ω) :
    quadraticVariation X 0 ω = 0 := by
  simp [quadraticVariation_def]

/-- One-step recurrence for the optional quadratic variation at time `n + 1`. -/
@[simp, grind =]
theorem quadraticVariation_succ (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    quadraticVariation X (n + 1) ω = quadraticVariation X n ω + ‖X (n + 1) ω - X n ω‖ ^ 2 := by
  rw [quadraticVariation_def, Finset.sum_range_succ, ← quadraticVariation_def]

/-- Pointwise nonnegativity of the optional quadratic variation `[X]_n(ω)`. -/
theorem quadraticVariation_nonneg (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    0 ≤ quadraticVariation X n ω :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Pathwise monotonicity in time of the optional quadratic variation `n ↦ [X]_n(ω)`. -/
theorem monotone_quadraticVariation (X : ℕ → Ω → E) (ω : Ω) :
    Monotone (fun n ↦ quadraticVariation X n ω) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [quadraticVariation_succ]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- Negating a process leaves its optional quadratic variation unchanged. -/
@[simp]
theorem quadraticVariation_neg (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    quadraticVariation (-X) n ω = quadraticVariation X n ω := by
  simp only [quadraticVariation_def, Pi.neg_apply, neg_sub_neg, norm_sub_rev]

/-- Quadratic homogeneity of the optional quadratic variation under real scalar multiplication. -/
theorem quadraticVariation_smul [NormedSpace ℝ E] (c : ℝ) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    quadraticVariation (c • X) n ω = c ^ 2 * quadraticVariation X n ω := by
  simp only [quadraticVariation_def, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, Finset.mul_sum]

private lemma quadraticVariation_eq_sum_fn (X : ℕ → Ω → E) (n : ℕ) :
    quadraticVariation X n = ∑ k ∈ Finset.range n, fun ω ↦ ‖X (k + 1) ω - X k ω‖ ^ 2 := by
  ext ω
  simp only [quadraticVariation_def, Finset.sum_apply]

/-- The optional quadratic variation of a strongly adapted process is strongly adapted. -/
theorem StronglyAdapted.quadraticVariation {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → E} (hX : StronglyAdapted ℱ X) :
    StronglyAdapted ℱ (MeasureTheory.quadraticVariation X) := by
  intro n
  rw [quadraticVariation_eq_sum_fn]
  refine Finset.stronglyMeasurable_sum _ fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  exact (((hX (k + 1)).mono (ℱ.mono (Nat.succ_le_of_lt hk))).sub
    ((hX k).mono (ℱ.mono hk.le))).norm.pow 2

/-- The predictable quadratic variation (angle-bracket process)
$\langle X \rangle_n(\omega) = \sum_{k=0}^{n-1} \mathbb{E}_\mu[\|X_{k+1} - X_k\|^2 \mid
\mathcal{F}_k](\omega)$ of a discrete-time process $X$ with respect to $(\mathcal{F}_\bullet, \mu)$.
-/
noncomputable def predictableQuadVariation {m0 : MeasurableSpace Ω} (X : ℕ → Ω → E)
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, μ[fun ω' ↦ ‖X (k + 1) ω' - X k ω'‖ ^ 2 | ℱ k] ω

/-- Definitional equation for the predictable quadratic variation `predictableQuadVariation`. -/
theorem predictableQuadVariation_def {m0 : MeasurableSpace Ω} (X : ℕ → Ω → E)
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (n : ℕ) (ω : Ω) :
    predictableQuadVariation X ℱ μ n ω =
      ∑ k ∈ Finset.range n, μ[fun ω' ↦ ‖X (k + 1) ω' - X k ω'‖ ^ 2 | ℱ k] ω :=
  (rfl)

/-- At time `0`, the predictable quadratic variation vanishes identically. -/
@[simp, grind =]
theorem predictableQuadVariation_zero {m0 : MeasurableSpace Ω} (X : ℕ → Ω → E)
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (ω : Ω) :
    predictableQuadVariation X ℱ μ 0 ω = 0 := by
  simp [predictableQuadVariation_def]

/-- One-step recurrence for the predictable quadratic variation at time `n + 1`. -/
@[simp, grind =]
theorem predictableQuadVariation_succ {m0 : MeasurableSpace Ω} (X : ℕ → Ω → E)
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (n : ℕ) (ω : Ω) :
    predictableQuadVariation X ℱ μ (n + 1) ω =
      predictableQuadVariation X ℱ μ n ω + μ[fun ω' ↦ ‖X (n + 1) ω' - X n ω'‖ ^ 2 | ℱ n] ω := by
  rw [predictableQuadVariation_def, Finset.sum_range_succ, ← predictableQuadVariation_def]

/-- Negating a process leaves its predictable quadratic variation unchanged. -/
@[simp]
theorem predictableQuadVariation_neg {m0 : MeasurableSpace Ω} (X : ℕ → Ω → E)
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (n : ℕ) (ω : Ω) :
    predictableQuadVariation (-X) ℱ μ n ω = predictableQuadVariation X ℱ μ n ω := by
  simp only [predictableQuadVariation_def, Pi.neg_apply, neg_sub_neg, norm_sub_rev]

/-- Almost-everywhere quadratic homogeneity of the predictable quadratic variation under real
scalar multiplication. -/
theorem predictableQuadVariation_smul_ae_eq [NormedSpace ℝ E] {m0 : MeasurableSpace Ω}
    (c : ℝ) (X : ℕ → Ω → E) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (n : ℕ) :
    predictableQuadVariation (c • X) ℱ μ n =ᵐ[μ]
      fun ω ↦ c ^ 2 * predictableQuadVariation X ℱ μ n ω := by
  have hsum : ∀ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖(c • X) (k + 1) ω' - (c • X) k ω'‖ ^ 2 | ℱ k] =ᵐ[μ]
        c ^ 2 • μ[fun ω' ↦ ‖X (k + 1) ω' - X k ω'‖ ^ 2 | ℱ k] := by
    intro k _
    have hpt : (fun ω' ↦ ‖(c • X) (k + 1) ω' - (c • X) k ω'‖ ^ 2) =
        c ^ 2 • fun ω' ↦ ‖X (k + 1) ω' - X k ω'‖ ^ 2 := by
      ext ω'
      simp only [Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        smul_eq_mul]
    rw [hpt]
    exact condExp_smul (c ^ 2) _ (ℱ k)
  filter_upwards [eventuallyEq_sum hsum] with ω hω
  simp only [predictableQuadVariation_def, Finset.mul_sum]
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hω

private lemma predictableQuadVariation_eq_sum_fn {m0 : MeasurableSpace Ω}
    (X : ℕ → Ω → E) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (n : ℕ) :
    predictableQuadVariation X ℱ μ n =
      ∑ k ∈ Finset.range n, μ[fun ω' ↦ ‖X (k + 1) ω' - X k ω'‖ ^ 2 | ℱ k] := by
  ext ω
  simp only [predictableQuadVariation_def, Finset.sum_apply]

/-- One-step shifted adaptedness of the predictable quadratic variation:
$\langle X \rangle_{n+1}$ is strongly $\mathcal{F}_n$-measurable for every $n \in \mathbb{N}$. -/
theorem stronglyAdapted_predictableQuadVariation_add_one {m0 : MeasurableSpace Ω}
    (X : ℕ → Ω → E) (ℱ : Filtration ℕ m0) (μ : Measure Ω) :
    StronglyAdapted ℱ (fun n ↦ predictableQuadVariation X ℱ μ (n + 1)) := fun n ↦ by
  change StronglyMeasurable[ℱ n] (predictableQuadVariation X ℱ μ (n + 1))
  rw [predictableQuadVariation_eq_sum_fn]
  exact Finset.stronglyMeasurable_sum _ fun _ hk ↦
    stronglyMeasurable_condExp.mono (ℱ.mono (Finset.mem_range_succ_iff.mp hk))

/-- The predictable quadratic variation $\langle X \rangle$ is strongly predictable with respect to
any discrete-time filtration $\mathcal{F}_\bullet$. -/
theorem isStronglyPredictable_predictableQuadVariation {m0 : MeasurableSpace Ω}
    (X : ℕ → Ω → E) (ℱ : Filtration ℕ m0) (μ : Measure Ω) :
    IsStronglyPredictable ℱ (predictableQuadVariation X ℱ μ) := by
  refine IsStronglyPredictable.of_measurable_add_one ?_
    (stronglyAdapted_predictableQuadVariation_add_one X ℱ μ)
  rw [predictableQuadVariation_eq_sum_fn, Finset.range_zero, Finset.sum_empty]
  exact stronglyMeasurable_zero

/-- The predictable quadratic variation $\langle X \rangle$ is strongly adapted. -/
theorem stronglyAdapted_predictableQuadVariation {m0 : MeasurableSpace Ω}
    (X : ℕ → Ω → E) (ℱ : Filtration ℕ m0) (μ : Measure Ω) :
    StronglyAdapted ℱ (predictableQuadVariation X ℱ μ) :=
  (isStronglyPredictable_predictableQuadVariation X ℱ μ).stronglyAdapted

/-- The predictable quadratic variation $\langle X \rangle_n$ is integrable at every time $n$. -/
theorem integrable_predictableQuadVariation {m0 : MeasurableSpace Ω}
    (X : ℕ → Ω → E) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (n : ℕ) :
    Integrable (predictableQuadVariation X ℱ μ n) μ := by
  rw [predictableQuadVariation_eq_sum_fn]
  exact integrable_finsetSum' _ fun _ _ ↦ integrable_condExp

/-- Almost-sure pathwise monotonicity of the predictable quadratic variation $\langle X \rangle$. -/
theorem ae_monotone_predictableQuadVariation {m0 : MeasurableSpace Ω}
    (X : ℕ → Ω → E) (ℱ : Filtration ℕ m0) (μ : Measure Ω) :
    ∀ᵐ ω ∂μ, Monotone (fun n ↦ predictableQuadVariation X ℱ μ n ω) := by
  have hstep : ∀ k : ℕ, 0 ≤ᵐ[μ] μ[fun ω' ↦ ‖X (k + 1) ω' - X k ω'‖ ^ 2 | ℱ k] :=
    fun _ ↦ condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
  filter_upwards [ae_all_iff.mpr hstep] with ω hω
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [predictableQuadVariation_succ]
  exact le_add_of_nonneg_right (hω n)

/-- Almost-sure simultaneous nonnegativity of the predictable quadratic variation
$\langle X \rangle$. -/
theorem ae_nonneg_predictableQuadVariation {m0 : MeasurableSpace Ω}
    (X : ℕ → Ω → E) (ℱ : Filtration ℕ m0) (μ : Measure Ω) :
    ∀ᵐ ω ∂μ, ∀ n, 0 ≤ predictableQuadVariation X ℱ μ n ω := by
  filter_upwards [ae_monotone_predictableQuadVariation X ℱ μ] with ω hω n
  simpa using hω (Nat.zero_le n)

end QuadraticVariation

/-! ### Previsible stopping indicators and predictable multiplier preservation -/

section StoppingAndPreservation

/-- The previsible indicator process $H^\tau$ associated with a random time
$\tau : \Omega \to \mathbb{N} \cup \{\infty\}$, defined by $H^\tau_0(\omega) = 0$ and
$H^\tau_{k+1}(\omega) = \mathbf{1}_{\{k < \tau(\omega)\}}$. -/
noncomputable def stoppingIndicator {Ω : Type*} (τ : Ω → WithTop ℕ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | k + 1, ω => {ω' | (k : WithTop ℕ) < τ ω'}.indicator 1 ω

/-- Definitional equation for the previsible stopping indicator `stoppingIndicator`. -/
theorem stoppingIndicator_def {Ω : Type*} (τ : Ω → WithTop ℕ) (n : ℕ) (ω : Ω) :
    stoppingIndicator τ n ω =
      match n with
      | 0 => 0
      | k + 1 => {ω' | (k : WithTop ℕ) < τ ω'}.indicator 1 ω := by
  cases n <;> rfl

/-- At time `0`, the previsible stopping indicator vanishes identically. -/
@[simp, grind =]
theorem stoppingIndicator_zero {Ω : Type*} (τ : Ω → WithTop ℕ) (ω : Ω) :
    stoppingIndicator τ 0 ω = 0 :=
  (rfl)

/-- At time `k + 1`, the previsible stopping indicator evaluates `1` on `{k < τ}` and `0`
elsewhere. -/
@[simp, grind =]
theorem stoppingIndicator_succ {Ω : Type*} (τ : Ω → WithTop ℕ) (k : ℕ) (ω : Ω) :
    stoppingIndicator τ (k + 1) ω = {ω' | (k : WithTop ℕ) < τ ω'}.indicator 1 ω :=
  (rfl)

/-- Pointwise nonnegativity of the previsible stopping indicator `H^τ_n(ω)`. -/
theorem stoppingIndicator_nonneg {Ω : Type*} (τ : Ω → WithTop ℕ) (n : ℕ) (ω : Ω) :
    0 ≤ stoppingIndicator τ n ω := by
  cases n with
  | zero => exact le_rfl
  | succ k => exact Set.indicator_apply_nonneg fun _ ↦ zero_le_one

/-- Pointwise upper bound `H^τ_n(ω) ≤ 1` for the previsible stopping indicator. -/
theorem stoppingIndicator_le_one {Ω : Type*} (τ : Ω → WithTop ℕ) (n : ℕ) (ω : Ω) :
    stoppingIndicator τ n ω ≤ 1 := by
  cases n with
  | zero => exact zero_le_one
  | succ k =>
    rw [stoppingIndicator_succ]
    by_cases h : (k : WithTop ℕ) < τ ω <;> simp [h]

/-- Pointwise norm bound `‖H^τ_n(ω)‖ ≤ 1` for the previsible stopping indicator. -/
theorem norm_stoppingIndicator_le_one {Ω : Type*} (τ : Ω → WithTop ℕ) (n : ℕ) (ω : Ω) :
    ‖stoppingIndicator τ n ω‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (stoppingIndicator_nonneg τ n ω)]
  exact stoppingIndicator_le_one τ n ω

/-- For a stopping time $\tau$, each shifted indicator $H^\tau_{k+1} = \mathbf{1}_{\{k < \tau\}}$
is strongly $\mathcal{F}_k$-measurable. -/
theorem IsStoppingTime.stronglyMeasurable_stoppingIndicator_succ {Ω : Type*}
    {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) (k : ℕ) :
    StronglyMeasurable[ℱ k] (stoppingIndicator τ (k + 1)) :=
  stronglyMeasurable_const.indicator (hτ.measurableSet_gt k)

/-- For a stopping time $\tau$, the stopping indicator $H^\tau$ is strongly predictable with
respect to $\mathcal{F}_\bullet$. -/
theorem IsStoppingTime.isStronglyPredictable_stoppingIndicator {Ω : Type*}
    {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) :
    IsStronglyPredictable ℱ (stoppingIndicator τ) :=
  IsStronglyPredictable.of_measurable_add_one stronglyMeasurable_zero
    hτ.stronglyMeasurable_stoppingIndicator_succ

/-- Exact pathwise representation of any stopped process as initial value plus the martingale
transform by the previsible stopping indicator:
$X^\tau_n(\omega) = X_0(\omega) + (H^\tau \bullet X)_n(\omega)$. -/
theorem stoppedProcess_eq_add_martingaleTransform {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : ℕ → Ω → E) (τ : Ω → WithTop ℕ) (n : ℕ) (ω : Ω) :
    stoppedProcess X τ n ω = X 0 ω + martingaleTransform (stoppingIndicator τ) X n ω := by
  induction n with
  | zero =>
    rw [stoppedProcess_eq_of_le (u := X) (i := 0) bot_le, martingaleTransform_zero, add_zero]
  | succ k ih =>
    rw [martingaleTransform_succ, ← add_assoc, ← ih, stoppingIndicator_succ]
    by_cases hk : (k : WithTop ℕ) < τ ω
    · have hk1 : ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω := by
        cases hτω : τ ω with
        | top => exact le_top
        | coe m =>
          exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp (hτω ▸ hk)))
      rw [stoppedProcess_eq_of_le (u := X) (i := k + 1) hk1,
        stoppedProcess_eq_of_le (u := X) (i := k) hk.le,
        Set.indicator_of_mem (s := {ω' | (k : WithTop ℕ) < τ ω'}) (a := ω) hk,
        Pi.one_apply, one_smul, add_sub_cancel]
    · have hle : τ ω ≤ (k : WithTop ℕ) := not_lt.mp hk
      rw [stoppedProcess_eq_of_ge (u := X) (i := k + 1)
          (hle.trans (WithTop.coe_le_coe.mpr (Nat.le_succ k))),
        stoppedProcess_eq_of_ge (u := X) (i := k) hle,
        Set.indicator_of_notMem (s := {ω' | (k : WithTop ℕ) < τ ω'}) (a := ω) hk,
        zero_smul, add_zero]

private lemma martingaleTransform_eq_sum_fn {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (H : ℕ → Ω → ℝ) (X : ℕ → Ω → E) (n : ℕ) :
    martingaleTransform H X n =
      ∑ k ∈ Finset.range n, fun ω ↦ H (k + 1) ω • (X (k + 1) ω - X k ω) := by
  ext ω
  simp only [martingaleTransform_def, Finset.sum_apply]

/-- The discrete martingale transform of a strongly adapted process by a predictable multiplier
process is strongly adapted. -/
theorem StronglyAdapted.martingaleTransform {Ω E : Type*}
    {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℕ → Ω → ℝ} {X : ℕ → Ω → E}
    (hX : StronglyAdapted ℱ X) (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1))) :
    StronglyAdapted ℱ (MeasureTheory.martingaleTransform H X) := by
  intro n
  rw [martingaleTransform_eq_sum_fn]
  refine Finset.stronglyMeasurable_sum _ fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  exact ((hH k).mono (ℱ.mono hk.le)).smul
    (((hX (k + 1)).mono (ℱ.mono (Nat.succ_le_of_lt hk))).sub ((hX k).mono (ℱ.mono hk.le)))

private lemma integrable_martingaleTransform_of_integrable {Ω E : Type*}
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E] [Module ℝ E]
    {H : ℕ → Ω → ℝ} {X : ℕ → Ω → E}
    (hint : ∀ k, Integrable (fun ω ↦ H (k + 1) ω • (X (k + 1) ω - X k ω)) μ) (n : ℕ) :
    Integrable (martingaleTransform H X n) μ := by
  rw [martingaleTransform_eq_sum_fn]
  exact integrable_finsetSum' _ fun k _ ↦ hint k

private lemma condExp_increment_eq_zero {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ m0} [SigmaFiniteFiltration μ ℱ]
    {X : ℕ → Ω → E} (hX : Martingale X ℱ μ) {s t : ℕ} (hst : s ≤ t) :
    μ[X t - X s | ℱ s] =ᵐ[μ] 0 := by
  refine (condExp_sub (hX.integrable t) (hX.integrable s) (ℱ s)).trans ?_
  filter_upwards [hX.condExp_ae_eq hst,
    (condExp_of_stronglyMeasurable (ℱ.le s) (hX.stronglyMeasurable s)
      (hX.integrable s)).eventuallyEq] with ω h1 h2
  simp only [Pi.sub_apply, Pi.zero_apply, h1, h2, sub_self]

/-- Discrete martingale preservation under general integrable predictable multipliers on a
$\sigma$-finite filtration: if $X$ is a Banach-valued martingale, each $H_{k+1}$ is strongly
$\mathcal{F}_k$-measurable, and each weighted increment $H_{k+1} \cdot (X_{k+1} - X_k)$ is
$\mu$-integrable, then $H \bullet X$ is a martingale. -/
theorem Martingale.martingaleTransform {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ m0} [SigmaFiniteFiltration μ ℱ]
    {X : ℕ → Ω → E} (hX : Martingale X ℱ μ) {H : ℕ → Ω → ℝ}
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)))
    (hint : ∀ k, Integrable (fun ω ↦ H (k + 1) ω • (X (k + 1) ω - X k ω)) μ) :
    Martingale (MeasureTheory.martingaleTransform H X) ℱ μ := by
  have hadp := hX.stronglyAdapted.martingaleTransform hH
  have hint_tf := integrable_martingaleTransform_of_integrable hint
  have hstep : ∀ k, μ[fun ω ↦ H (k + 1) ω • (X (k + 1) ω - X k ω) | ℱ k] =ᵐ[μ] 0 := fun k ↦ by
    have hpull : μ[fun ω ↦ H (k + 1) ω • (X (k + 1) ω - X k ω) | ℱ k] =ᵐ[μ]
        H (k + 1) • μ[X (k + 1) - X k | ℱ k] :=
      condExp_smul_of_aestronglyMeasurable_left (hH k).aestronglyMeasurable (hint k)
        ((hX.integrable (k + 1)).sub (hX.integrable k))
    filter_upwards [hpull, condExp_increment_eq_zero hX (Nat.le_succ k)] with ω hp hi
    rw [Pi.zero_apply, hp, Pi.smul_apply', hi, Pi.zero_apply, smul_zero]
  refine ⟨hadp, fun s t hst ↦ ?_⟩
  induction t, hst using Nat.le_induction with
  | base => exact (condExp_of_stronglyMeasurable (ℱ.le s) (hadp s) (hint_tf s)).eventuallyEq
  | succ k hsk ih =>
    have hfn : MeasureTheory.martingaleTransform H X (k + 1) =
        MeasureTheory.martingaleTransform H X k +
          fun ω ↦ H (k + 1) ω • (X (k + 1) ω - X k ω) := by
      ext ω; exact martingaleTransform_succ H X k ω
    rw [hfn]
    have htower : μ[fun ω ↦ H (k + 1) ω • (X (k + 1) ω - X k ω) | ℱ s] =ᵐ[μ] 0 :=
      (ℱ.condExp_condExp _ hsk).symm.trans
        ((condExp_congr_ae (hstep k)).trans (by simp only [condExp_zero]; rfl))
    filter_upwards [condExp_add (hint_tf k) (hint k) (ℱ s), ih, htower] with ω ha h1 h2
    simp only [Pi.add_apply, Pi.zero_apply] at ha h1 h2 ⊢
    rw [ha, h1, h2, add_zero]

/-- Every integrable predictable transform of a Banach-valued martingale has zero expectation at
all times $n \in \mathbb{N}$. -/
theorem Martingale.integral_martingaleTransform_eq_zero {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ m0} [SigmaFiniteFiltration μ ℱ]
    {X : ℕ → Ω → E} (hX : Martingale X ℱ μ) {H : ℕ → Ω → ℝ}
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)))
    (hint : ∀ k, Integrable (fun ω ↦ H (k + 1) ω • (X (k + 1) ω - X k ω)) μ) (n : ℕ) :
    ∫ ω, MeasureTheory.martingaleTransform H X n ω ∂μ = 0 := by
  rw [← integral_condExp (ℱ.le 0),
    integral_congr_ae ((hX.martingaleTransform hH hint).condExp_ae_eq (Nat.zero_le n))]
  simp only [martingaleTransform_zero, integral_zero]

/-- Specialization of `MeasureTheory.Martingale.martingaleTransform` to essentially bounded
predictable multipliers: if $|H_{k+1}| \le R_k$ $\mu$-almost everywhere for each $k \in \mathbb{N}$,
then $H \bullet X$ is a martingale without any extra integrability hypothesis. -/
theorem Martingale.martingaleTransform_of_bdd {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ m0} [SigmaFiniteFiltration μ ℱ]
    {X : ℕ → Ω → E} (hX : Martingale X ℱ μ) {H : ℕ → Ω → ℝ} {R : ℕ → ℝ}
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)))
    (hbdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ R k) :
    Martingale (MeasureTheory.martingaleTransform H X) ℱ μ := by
  refine hX.martingaleTransform hH fun k ↦
    ((hX.integrable (k + 1)).sub (hX.integrable k)).bdd_smul (R k)
      ((hH k).mono (ℱ.le k)).aestronglyMeasurable ?_
  filter_upwards [hbdd k] with _ hω
  simpa only [Real.norm_eq_abs] using hω

/-- Preservation of real-valued submartingales under nonnegative integrable predictable multipliers
on a $\sigma$-finite filtration. -/
theorem Submartingale.martingaleTransform {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ m0} [SigmaFiniteFiltration μ ℱ]
    {Y : ℕ → Ω → ℝ} (hY : Submartingale Y ℱ μ) {H : ℕ → Ω → ℝ}
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)))
    (hnonneg : ∀ k, 0 ≤ᵐ[μ] H (k + 1))
    (hint : ∀ k, Integrable (fun ω ↦ H (k + 1) ω * (Y (k + 1) ω - Y k ω)) μ) :
    Submartingale (MeasureTheory.martingaleTransform H Y) ℱ μ := by
  have hadp := hY.stronglyAdapted.martingaleTransform hH
  have hint_smul : ∀ k, Integrable (fun ω ↦ H (k + 1) ω • (Y (k + 1) ω - Y k ω)) μ := by
    simpa only [smul_eq_mul] using hint
  have hint_tf := integrable_martingaleTransform_of_integrable hint_smul
  have hstep : ∀ k, 0 ≤ᵐ[μ] μ[fun ω ↦ H (k + 1) ω * (Y (k + 1) ω - Y k ω) | ℱ k] := fun k ↦ by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hH k) (hint k)
      ((hY.integrable (k + 1)).sub (hY.integrable k)),
      hnonneg k, hY.condExp_sub_nonneg (Nat.le_succ k)] with ω hp hHω hYω
    simp only [Pi.mul_apply, Pi.zero_apply] at hp hHω hYω ⊢
    exact hp.symm ▸ mul_nonneg hHω hYω
  refine submartingale_of_condExp_sub_nonneg hadp hint_tf fun s t hst ↦ ?_
  induction t, hst using Nat.le_induction with
  | base =>
    simp only [sub_self, condExp_zero]
    exact Filter.EventuallyLE.rfl
  | succ k hsk ih =>
    have hsplit : MeasureTheory.martingaleTransform H Y (k + 1) -
        MeasureTheory.martingaleTransform H Y s =
          (MeasureTheory.martingaleTransform H Y k - MeasureTheory.martingaleTransform H Y s) +
            fun ω ↦ H (k + 1) ω * (Y (k + 1) ω - Y k ω) := by
      ext ω; simp only [Pi.sub_apply, Pi.add_apply, martingaleTransform_succ, smul_eq_mul]; ring
    rw [hsplit]
    have htower : 0 ≤ᵐ[μ] μ[fun ω ↦ H (k + 1) ω * (Y (k + 1) ω - Y k ω) | ℱ s] := by
      filter_upwards [condExp_nonneg (m := ℱ s) (hstep k),
        ℱ.condExp_condExp (fun ω ↦ H (k + 1) ω * (Y (k + 1) ω - Y k ω)) hsk] with _ h1 h2
      simpa only [Pi.zero_apply, h2] using h1
    filter_upwards [ih, htower,
      condExp_add ((hint_tf k).sub (hint_tf s)) (hint k) (ℱ s)] with ω h1 h2 hadd
    simp only [Pi.zero_apply, Pi.add_apply] at h1 h2 hadd ⊢
    exact hadd.symm ▸ add_nonneg h1 h2

/-- Preservation of real-valued supermartingales under nonnegative integrable predictable
multipliers on a $\sigma$-finite filtration. -/
theorem Supermartingale.martingaleTransform {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ m0} [SigmaFiniteFiltration μ ℱ]
    {Y : ℕ → Ω → ℝ} (hY : Supermartingale Y ℱ μ) {H : ℕ → Ω → ℝ}
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)))
    (hnonneg : ∀ k, 0 ≤ᵐ[μ] H (k + 1))
    (hint : ∀ k, Integrable (fun ω ↦ H (k + 1) ω * (Y (k + 1) ω - Y k ω)) μ) :
    Supermartingale (MeasureTheory.martingaleTransform H Y) ℱ μ := by
  have hint_neg : ∀ k, Integrable (fun ω ↦ H (k + 1) ω * ((-Y) (k + 1) ω - (-Y) k ω)) μ := by
    intro k
    have hpt : (fun ω ↦ H (k + 1) ω * ((-Y) (k + 1) ω - (-Y) k ω)) =
        -(fun ω ↦ H (k + 1) ω * (Y (k + 1) ω - Y k ω)) := by
      ext ω; simp only [Pi.neg_apply]; ring
    exact hpt ▸ (hint k).neg
  have hneg_eq : -MeasureTheory.martingaleTransform H (-Y) =
      MeasureTheory.martingaleTransform H Y := by ext n ω; simp
  exact hneg_eq ▸ (hY.neg.martingaleTransform hH hnonneg hint_neg).neg

end StoppingAndPreservation

end MeasureTheory
