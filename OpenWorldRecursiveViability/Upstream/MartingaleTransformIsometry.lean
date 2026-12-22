/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Probability/Martingale/Transform/Isometry.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import OpenWorldRecursiveViability.Upstream.MartingaleTransformBasic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Martingale.Centering

import Mathlib.MeasureTheory.Function.Holder
import OpenWorldRecursiveViability.Upstream.TauMartingaleBasic

/-!
# Hilbert-Space Martingale Orthogonality, Doob Compensators, and the $L^2$ Itô Isometry

This module develops the Hilbert-space $L^2$ theory of discrete-time martingales and their
predictable transforms, together with canonical fair-coin sharpness witnesses:

1. Increment orthogonality, conditional and global Pythagorean identities, Doob predictable-part
   identification for $\|M_n\|^2$, the compensator martingales $\|M_n\|^2 - \langle M \rangle_n$
   and $[M]_n - \langle M \rangle_n$, and the $L^2$ Itô transform isometry for Hilbert-space
   martingales.
2. Non-vacuity and non-tautology witnesses on the fair-coin probability space over `Bool`,
   exhibiting both an active predictable transform with positive $L^2$ norm and an anticipating
   multiplier whose transform fails the martingale property.

## Main declarations

* `MeasureTheory.Martingale.condExp_inner_increment_eq_zero`,
  `MeasureTheory.Martingale.integral_inner_increment_eq_zero`,
  `MeasureTheory.Martingale.integral_inner_zero_increment_eq_zero`,
  `MeasureTheory.Martingale.condExp_norm_sub_sq_ae_eq`,
  `MeasureTheory.Martingale.condExp_quadraticVariation_sub_ae_eq`,
  `MeasureTheory.Martingale.integral_norm_sq_eq_add_quadraticVariation`,
  `MeasureTheory.Martingale.integral_norm_sq_eq_add_predictableQuadVariation`: Hilbert-space
  increment orthogonality and conditional/global Pythagorean identities.
* `MeasureTheory.Martingale.predictablePart_norm_sq_ae_eq`,
  `MeasureTheory.Martingale.martingale_norm_sq_sub_predictableQuadVariation`,
  `MeasureTheory.Martingale.martingale_quadraticVariation_sub_predictableQuadVariation`:
  identification of $\langle M \rangle$ as the Doob predictable compensator of $\|M\|^2$ and $[M]$.
* `MeasureTheory.quadraticVariation_martingaleTransform`,
  `MeasureTheory.Martingale.predictableQuadVariation_martingaleTransform_ae_eq`,
  `MeasureTheory.Martingale.memLp_two_martingaleTransform`,
  `MeasureTheory.Martingale.integral_norm_martingaleTransform_sq_eq`: quadratic-variation scaling
  and $L^2$ Itô isometry for predictable transforms of Hilbert-space martingales.
* `MeasureTheory.fairCoinFiltration`, `MeasureTheory.fairCoinWalk`,
  `MeasureTheory.martingale_fairCoinWalk`: canonical one-step fair-coin filtration and walk
  martingale on `Bool` under `ProbabilityTheory.bernoulliMeasure` with parameter $1/2$.
* `MeasureTheory.exists_nontrivial_martingaleTransform_pos_l2`,
  `MeasureTheory.exists_anticipating_not_martingale_martingaleTransform`: non-vacuity and
  non-tautology witnesses on `Bool`.
-/

public section

open Filter Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### Hilbert-space increment orthogonality, Doob compensator, and $L^2$ Itô isometry -/

section HilbertOrthogonalityAndIsometry

variable {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ℱ : Filtration ℕ m0}

private lemma integrable_inner_of_memLp_two {f g : Ω → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ inner ℝ (f ω) (g ω)) μ :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hf hg)

private lemma integrable_quadraticVariation_of_memLp_two {G : Type*} [NormedAddCommGroup G]
    {X : ℕ → Ω → G} (hL2 : ∀ n, MemLp (X n) 2 μ) (n : ℕ) :
    Integrable (quadraticVariation X n) μ := by
  have hsum : quadraticVariation X n =
      ∑ k ∈ Finset.range n, fun ω ↦ ‖X (k + 1) ω - X k ω‖ ^ 2 := by
    ext ω
    simp only [quadraticVariation_def, Finset.sum_apply]
  rw [hsum]
  exact integrable_finsetSum' _ fun k _ ↦
    ((hL2 (k + 1)).sub (hL2 k)).integrable_norm_pow (by norm_num)

section CompleteSpace

variable [CompleteSpace E]

private lemma condExp_increment_eq_zero [SigmaFiniteFiltration μ ℱ]
    {X : ℕ → Ω → E} (hX : Martingale X ℱ μ) {s t : ℕ} (hst : s ≤ t) :
    μ[X t - X s | ℱ s] =ᵐ[μ] 0 := by
  refine (condExp_sub (hX.integrable t) (hX.integrable s) (ℱ s)).trans ?_
  filter_upwards [hX.condExp_ae_eq hst,
    (condExp_of_stronglyMeasurable (ℱ.le s) (hX.stronglyMeasurable s)
      (hX.integrable s)).eventuallyEq] with ω h1 h2
  simp only [Pi.sub_apply, Pi.zero_apply, h1, h2, sub_self]

private lemma condExp_inner_zero_of_condExp_sub_eq_zero [SigmaFiniteFiltration μ ℱ]
    {U : Ω → E} {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) {s t : ℕ} (hst : s ≤ t)
    (hU_meas : StronglyMeasurable[ℱ s] U) (hU_L2 : MemLp U 2 μ)
    (hMs_L2 : MemLp (M s) 2 μ) (hMt_L2 : MemLp (M t) 2 μ) :
    μ[fun ω ↦ inner ℝ (U ω) (M t ω - M s ω) | ℱ s] =ᵐ[μ] 0 := by
  have hfg_int : Integrable (fun ω ↦ (innerSL ℝ) (U ω) (M t ω - M s ω)) μ :=
    integrable_inner_of_memLp_two hU_L2 (hMt_L2.sub hMs_L2)
  have hpull : μ[fun ω ↦ inner ℝ (U ω) (M t ω - M s ω) | ℱ s] =ᵐ[μ]
      fun ω ↦ inner ℝ (U ω) (μ[M t - M s | ℱ s] ω) :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hU_meas hfg_int
      ((hM.integrable t).sub (hM.integrable s))
  filter_upwards [hpull, condExp_increment_eq_zero hM hst] with ω hp hz
  rw [Pi.zero_apply, hp, hz, Pi.zero_apply, inner_zero_right]

/-- Conditional orthogonality of martingale increments in a real Hilbert space: for $j < k$,
$\mathbb{E}_\mu[\langle M_{j+1} - M_j, M_{k+1} - M_k \rangle_E \mid \mathcal{F}_k] = 0$
$\mu$-almost everywhere. -/
theorem Martingale.condExp_inner_increment_eq_zero [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ)
    {j k : ℕ} (hjk : j < k) :
    μ[fun ω ↦ inner ℝ (M (j + 1) ω - M j ω) (M (k + 1) ω - M k ω) | ℱ k] =ᵐ[μ] 0 :=
  condExp_inner_zero_of_condExp_sub_eq_zero hM (Nat.le_succ k)
    (((hM.stronglyMeasurable (j + 1)).mono (ℱ.mono (Nat.succ_le_of_lt hjk))).sub
      ((hM.stronglyMeasurable j).mono (ℱ.mono hjk.le)))
    ((hL2 (j + 1)).sub (hL2 j)) (hL2 k) (hL2 (k + 1))

/-- $L^2$ orthogonality of distinct martingale increments in a real Hilbert space: for $j < k$,
$\int_\Omega \langle M_{j+1}(\omega) - M_j(\omega), M_{k+1}(\omega) - M_k(\omega) \rangle_E \,
d\mu(\omega) = 0$. -/
theorem Martingale.integral_inner_increment_eq_zero [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ)
    {j k : ℕ} (hjk : j < k) :
    ∫ ω, inner ℝ (M (j + 1) ω - M j ω) (M (k + 1) ω - M k ω) ∂μ = 0 := by
  rw [← integral_condExp (ℱ.le k), integral_congr_ae (hM.condExp_inner_increment_eq_zero hL2 hjk)]
  simp only [Pi.zero_apply, integral_zero]

/-- $L^2$ orthogonality of the initial state $M_0$ and every martingale increment
$M_{k+1} - M_k$ in a real Hilbert space. -/
theorem Martingale.integral_inner_zero_increment_eq_zero [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ) (k : ℕ) :
    ∫ ω, inner ℝ (M 0 ω) (M (k + 1) ω - M k ω) ∂μ = 0 := by
  rw [← integral_condExp (ℱ.le k), integral_congr_ae
    (condExp_inner_zero_of_condExp_sub_eq_zero hM (Nat.le_succ k)
      ((hM.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le k)))
      (hL2 0) (hL2 k) (hL2 (k + 1)))]
  simp only [Pi.zero_apply, integral_zero]

/-- Conditional Pythagorean identity for a square-integrable Hilbert-space martingale: for
$s \le t$, $\mathbb{E}_\mu[\|M_t - M_s\|^2 \mid \mathcal{F}_s] =
\mathbb{E}_\mu[\|M_t\|^2 \mid \mathcal{F}_s] - \|M_s\|^2$ $\mu$-almost everywhere. -/
theorem Martingale.condExp_norm_sub_sq_ae_eq [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ)
    {s t : ℕ} (hst : s ≤ t) :
    μ[fun ω ↦ ‖M t ω - M s ω‖ ^ 2 | ℱ s] =ᵐ[μ]
      fun ω ↦ μ[fun ω' ↦ ‖M t ω'‖ ^ 2 | ℱ s] ω - ‖M s ω‖ ^ 2 := by
  have hMs_sq_int : Integrable (fun ω ↦ ‖M s ω‖ ^ 2) μ :=
    (hL2 s).integrable_norm_pow (by norm_num)
  have hinc_sq_int : Integrable (fun ω ↦ ‖M t ω - M s ω‖ ^ 2) μ :=
    ((hL2 t).sub (hL2 s)).integrable_norm_pow (by norm_num)
  have h2inner_int : Integrable (fun ω ↦ 2 * inner ℝ (M s ω) (M t ω - M s ω)) μ :=
    (integrable_inner_of_memLp_two (hL2 s) ((hL2 t).sub (hL2 s))).const_mul 2
  have hpt : (fun ω ↦ ‖M t ω‖ ^ 2) =
      ((fun ω ↦ ‖M s ω‖ ^ 2) + fun ω ↦ 2 * inner ℝ (M s ω) (M t ω - M s ω)) +
        fun ω ↦ ‖M t ω - M s ω‖ ^ 2 := by
    ext ω; simp only [Pi.add_apply]
    have h1 := norm_add_sq_real (M s ω) (M t ω - M s ω)
    rwa [add_sub_cancel] at h1
  have hcond_Mt : μ[fun ω ↦ ‖M t ω‖ ^ 2 | ℱ s] =ᵐ[μ]
      (μ[fun ω ↦ ‖M s ω‖ ^ 2 | ℱ s] +
        μ[fun ω ↦ 2 * inner ℝ (M s ω) (M t ω - M s ω) | ℱ s]) +
        μ[fun ω ↦ ‖M t ω - M s ω‖ ^ 2 | ℱ s] := by
    rw [hpt]
    exact (condExp_add (hMs_sq_int.add h2inner_int) hinc_sq_int (ℱ s)).trans
      ((condExp_add hMs_sq_int h2inner_int (ℱ s)).add EventuallyEq.rfl)
  have hcond_Ms : μ[fun ω ↦ ‖M s ω‖ ^ 2 | ℱ s] = fun ω ↦ ‖M s ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le s) ((hM.stronglyMeasurable s).norm.pow 2) hMs_sq_int
  have hcond_cross : μ[fun ω ↦ 2 * inner ℝ (M s ω) (M t ω - M s ω) | ℱ s] =ᵐ[μ] 0 := by
    have hsmul : (fun ω ↦ 2 * inner ℝ (M s ω) (M t ω - M s ω)) =
        (2 : ℝ) • fun ω ↦ inner ℝ (M s ω) (M t ω - M s ω) := by ext ω; simp [smul_eq_mul]
    rw [hsmul]
    refine (condExp_smul (2 : ℝ) _ (ℱ s)).trans ?_
    filter_upwards [condExp_inner_zero_of_condExp_sub_eq_zero hM hst (hM.stronglyMeasurable s)
      (hL2 s) (hL2 s) (hL2 t)] with ω hω
    simp only [Pi.smul_apply, Pi.zero_apply] at hω ⊢
    rw [hω, smul_zero]
  filter_upwards [hcond_Mt, hcond_cross] with ω h1 h2
  rw [hcond_Ms] at h1
  simp only [Pi.add_apply, Pi.zero_apply] at h1 h2
  linarith

/-- Conditional quadratic-variation increment identity for a square-integrable Hilbert-space
martingale: for $s \le t$, $\mathbb{E}_\mu[[M]_t - [M]_s \mid \mathcal{F}_s] =
\mathbb{E}_\mu[\|M_t - M_s\|^2 \mid \mathcal{F}_s]$ $\mu$-almost everywhere. -/
theorem Martingale.condExp_quadraticVariation_sub_ae_eq [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ)
    {s t : ℕ} (hst : s ≤ t) :
    μ[fun ω ↦ quadraticVariation M t ω - quadraticVariation M s ω | ℱ s] =ᵐ[μ]
      μ[fun ω ↦ ‖M t ω - M s ω‖ ^ 2 | ℱ s] := by
  have hqv_int := integrable_quadraticVariation_of_memLp_two hL2
  have hnorm_int : ∀ n, Integrable (fun ω ↦ ‖M n ω‖ ^ 2) μ :=
    fun n ↦ (hL2 n).integrable_norm_pow (by norm_num)
  suffices hdiff : μ[fun ω ↦ quadraticVariation M t ω - quadraticVariation M s ω | ℱ s] =ᵐ[μ]
      fun ω ↦ μ[fun ω' ↦ ‖M t ω'‖ ^ 2 | ℱ s] ω - ‖M s ω‖ ^ 2 by
    exact hdiff.trans (hM.condExp_norm_sub_sq_ae_eq hL2 hst).symm
  induction t, hst using Nat.le_induction with
  | base =>
    have hMs : μ[fun ω' ↦ ‖M s ω'‖ ^ 2 | ℱ s] = fun ω' ↦ ‖M s ω'‖ ^ 2 :=
      condExp_of_stronglyMeasurable (ℱ.le s) ((hM.stronglyMeasurable s).norm.pow 2) (hnorm_int s)
    have h0 : (fun ω ↦ quadraticVariation M s ω - quadraticVariation M s ω) = (0 : Ω → ℝ) := by
      ext ω; simp
    rw [h0, condExp_zero]
    exact ae_of_all _ fun ω ↦ by simp only [hMs, Pi.zero_apply, sub_self]
  | succ k hsk ih =>
    have hinc_int : Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2) μ :=
      ((hL2 (k + 1)).sub (hL2 k)).integrable_norm_pow (by norm_num)
    have hsplit : (fun ω ↦ quadraticVariation M (k + 1) ω - quadraticVariation M s ω) =
        (fun ω ↦ quadraticVariation M k ω - quadraticVariation M s ω) +
          fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2 := by
      ext ω; simp only [Pi.add_apply, quadraticVariation_succ]; ring
    rw [hsplit]
    have hstep_k : μ[fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2 | ℱ k] =ᵐ[μ]
        μ[fun ω ↦ ‖M (k + 1) ω‖ ^ 2 - ‖M k ω‖ ^ 2 | ℱ k] := by
      refine (hM.condExp_norm_sub_sq_ae_eq hL2 (Nat.le_succ k)).trans ?_
      have hMk : μ[fun ω ↦ ‖M k ω‖ ^ 2 | ℱ k] = fun ω ↦ ‖M k ω‖ ^ 2 :=
        condExp_of_stronglyMeasurable (ℱ.le k) ((hM.stronglyMeasurable k).norm.pow 2) (hnorm_int k)
      filter_upwards [condExp_sub (hnorm_int (k + 1)) (hnorm_int k) (ℱ k)] with ω hsub
      rw [Pi.sub_apply, hMk] at hsub
      exact hsub.symm
    have htower : μ[fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2 | ℱ s] =ᵐ[μ]
        μ[fun ω ↦ ‖M (k + 1) ω‖ ^ 2 | ℱ s] - μ[fun ω ↦ ‖M k ω‖ ^ 2 | ℱ s] :=
      (ℱ.condExp_condExp _ hsk).symm.trans <| (condExp_congr_ae hstep_k).trans <|
        (ℱ.condExp_condExp _ hsk).trans (condExp_sub (hnorm_int (k + 1)) (hnorm_int k) (ℱ s))
    filter_upwards [condExp_add (f := fun ω ↦ quadraticVariation M k ω - quadraticVariation M s ω)
      ((hqv_int k).sub (hqv_int s)) hinc_int (ℱ s), ih, htower] with ω hadd hih htw
    simp only [Pi.add_apply, Pi.sub_apply] at hadd hih htw
    linarith

/-- Global increment Pythagorean identity for a square-integrable Hilbert-space martingale:
$\int_\Omega \|M_n(\omega) - M_0(\omega)\|^2 \, d\mu(\omega) =
\int_\Omega [M]_n(\omega) \, d\mu(\omega)$. -/
theorem Martingale.integral_norm_sub_zero_sq_eq_quadraticVariation [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ) (n : ℕ) :
    ∫ ω, ‖M n ω - M 0 ω‖ ^ 2 ∂μ = ∫ ω, quadraticVariation M n ω ∂μ := by
  rw [← integral_condExp (ℱ.le 0),
    integral_congr_ae (hM.condExp_quadraticVariation_sub_ae_eq hL2 (Nat.zero_le n)).symm,
    integral_condExp (ℱ.le 0)]
  simp only [quadraticVariation_zero, sub_zero]

/-- Global Pythagorean identity for a square-integrable Hilbert-space martingale in terms of the
optional quadratic variation $[M]_n$:
$\int_\Omega \|M_n(\omega)\|^2 \, d\mu(\omega) = \int_\Omega \|M_0(\omega)\|^2 \, d\mu(\omega) +
\int_\Omega [M]_n(\omega) \, d\mu(\omega)$. -/
theorem Martingale.integral_norm_sq_eq_add_quadraticVariation [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ) (n : ℕ) :
    ∫ ω, ‖M n ω‖ ^ 2 ∂μ = ∫ ω, ‖M 0 ω‖ ^ 2 ∂μ + ∫ ω, quadraticVariation M n ω ∂μ := by
  rw [← hM.integral_norm_sub_zero_sq_eq_quadraticVariation hL2 n]
  have hM0_int : Integrable (fun ω ↦ ‖M 0 ω‖ ^ 2) μ := (hL2 0).integrable_norm_pow (by norm_num)
  have hint_eq : ∫ ω, ‖M n ω - M 0 ω‖ ^ 2 ∂μ =
      ∫ ω, ‖M n ω‖ ^ 2 ∂μ - ∫ ω, ‖M 0 ω‖ ^ 2 ∂μ := by
    rw [← integral_condExp (ℱ.le 0),
      integral_congr_ae (hM.condExp_norm_sub_sq_ae_eq hL2 (Nat.zero_le n)),
      integral_sub integrable_condExp hM0_int, integral_condExp (ℱ.le 0)]
  linarith

/-- Identification of the predictable quadratic variation $\langle M \rangle$ with the Doob
predictable part of the squared-norm process $(\|M_n\|^2)_{n \in \mathbb{N}}$. -/
theorem Martingale.predictablePart_norm_sq_ae_eq [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ) (n : ℕ) :
    predictablePart (fun k ω ↦ ‖M k ω‖ ^ 2) ℱ μ n =ᵐ[μ] predictableQuadVariation M ℱ μ n := by
  have hnorm_int : ∀ k, Integrable (fun ω ↦ ‖M k ω‖ ^ 2) μ :=
    fun k ↦ (hL2 k).integrable_norm_pow (by norm_num)
  induction n with
  | zero =>
    exact ae_of_all _ fun ω ↦ by
      rw [predictablePart_zero, Pi.zero_apply, predictableQuadVariation_zero]
  | succ k ih =>
    have hstep : μ[(fun ω ↦ ‖M (k + 1) ω‖ ^ 2) - (fun ω ↦ ‖M k ω‖ ^ 2) | ℱ k] =ᵐ[μ]
        μ[fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2 | ℱ k] := by
      have hMk : μ[fun ω ↦ ‖M k ω‖ ^ 2 | ℱ k] = fun ω ↦ ‖M k ω‖ ^ 2 :=
        condExp_of_stronglyMeasurable (ℱ.le k) ((hM.stronglyMeasurable k).norm.pow 2) (hnorm_int k)
      refine (condExp_sub (hnorm_int (k + 1)) (hnorm_int k) (ℱ k)).trans ?_
      filter_upwards [hM.condExp_norm_sub_sq_ae_eq hL2 (Nat.le_succ k)] with ω hpyth
      rw [Pi.sub_apply, hMk, hpyth]
    filter_upwards [ih, hstep] with ω hih hst
    rw [predictablePart_add_one, Pi.add_apply, predictableQuadVariation_succ, hih, hst]

/-- For a square-integrable Hilbert-space martingale $M$, the compensated squared-norm process
$(\|M_n\|^2 - \langle M \rangle_n)_{n \in \mathbb{N}}$ is a real-valued martingale. -/
theorem Martingale.martingale_norm_sq_sub_predictableQuadVariation [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ) :
    Martingale (fun n ω ↦ ‖M n ω‖ ^ 2 - predictableQuadVariation M ℱ μ n ω) ℱ μ := by
  have hadp_sq : StronglyAdapted ℱ (fun n ω ↦ ‖M n ω‖ ^ 2) :=
    fun n ↦ (hM.stronglyMeasurable n).norm.pow 2
  have hint_sq : ∀ n, Integrable (fun ω ↦ ‖M n ω‖ ^ 2) μ :=
    fun n ↦ (hL2 n).integrable_norm_pow (by norm_num)
  refine (martingale_martingalePart hadp_sq hint_sq).congr
    (hadp_sq.sub (stronglyAdapted_predictableQuadVariation M ℱ μ)) fun n ↦ ?_
  have hsum := martingalePart_add_predictablePart ℱ μ (fun k ω ↦ ‖M k ω‖ ^ 2)
  filter_upwards [hM.predictablePart_norm_sq_ae_eq hL2 n] with ω hω
  have hpt := congr_fun (congr_fun hsum n) ω
  simp only [Pi.add_apply] at hpt
  linarith

end CompleteSpace

/-- For a square-integrable normed-space martingale $M$, the compensated quadratic-variation
process $([M]_n - \langle M \rangle_n)_{n \in \mathbb{N}}$ is a real-valued martingale. -/
theorem Martingale.martingale_quadraticVariation_sub_predictableQuadVariation
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → G} (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ) :
    Martingale (fun n ω ↦ quadraticVariation M n ω - predictableQuadVariation M ℱ μ n ω) ℱ μ := by
  have hadp : StronglyAdapted ℱ
      (fun n ω ↦ quadraticVariation M n ω - predictableQuadVariation M ℱ μ n ω) :=
    hM.stronglyAdapted.quadraticVariation.sub (stronglyAdapted_predictableQuadVariation M ℱ μ)
  have hint : ∀ n,
      Integrable (fun ω ↦ quadraticVariation M n ω - predictableQuadVariation M ℱ μ n ω) μ :=
    fun n ↦ (integrable_quadraticVariation_of_memLp_two hL2 n).sub
      (integrable_predictableQuadVariation M ℱ μ n)
  refine ⟨hadp, fun s t hst ↦ ?_⟩
  induction t, hst using Nat.le_induction with
  | base => exact (condExp_of_stronglyMeasurable (ℱ.le s) (hadp s) (hint s)).eventuallyEq
  | succ k hsk ih =>
    have hinc_int : Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2) μ :=
      ((hL2 (k + 1)).sub (hL2 k)).integrable_norm_pow (by norm_num)
    let D : Ω → ℝ := fun ω ↦
      ‖M (k + 1) ω - M k ω‖ ^ 2 - μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω
    have hstep_k : μ[D | ℱ k] =ᵐ[μ] 0 := by
      refine (condExp_sub hinc_int integrable_condExp (ℱ k)).trans ?_
      have hce : μ[μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] | ℱ k] =
          μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] :=
        condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp integrable_condExp
      exact ae_of_all _ fun ω ↦ by rw [Pi.sub_apply, hce, sub_self, Pi.zero_apply]
    have htower : μ[D | ℱ s] =ᵐ[μ] 0 :=
      (ℱ.condExp_condExp D hsk).symm.trans
        ((condExp_congr_ae hstep_k).trans (by simp only [condExp_zero]; rfl))
    have hfn : (fun ω ↦ quadraticVariation M (k + 1) ω - predictableQuadVariation M ℱ μ (k + 1) ω) =
        (fun ω ↦ quadraticVariation M k ω - predictableQuadVariation M ℱ μ k ω) + D := by
      ext ω
      simp only [D, Pi.add_apply, quadraticVariation_succ, predictableQuadVariation_succ]
      ring
    change μ[(fun ω ↦ quadraticVariation M (k + 1) ω -
        predictableQuadVariation M ℱ μ (k + 1) ω) | ℱ s] =ᵐ[μ]
      fun ω ↦ quadraticVariation M s ω - predictableQuadVariation M ℱ μ s ω
    rw [hfn]
    have hD_int : Integrable D μ := hinc_int.sub integrable_condExp
    filter_upwards [condExp_add (hint k) hD_int (ℱ s), ih, htower] with ω hadd hih htw
    simp only [Pi.add_apply, Pi.zero_apply] at hadd hih htw
    rw [hadd, hih, htw, add_zero]

/-- Equality of total expectations of the optional and predictable quadratic variations for a
square-integrable normed-space martingale. -/
theorem Martingale.integral_quadraticVariation_eq_predictableQuadVariation
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → G} (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) (n : ℕ) :
    ∫ ω, quadraticVariation M n ω ∂μ = ∫ ω, predictableQuadVariation M ℱ μ n ω ∂μ := by
  have h0 := (hM.martingale_quadraticVariation_sub_predictableQuadVariation hL2).condExp_ae_eq
    (Nat.zero_le n)
  have hint0 : ∫ ω, (quadraticVariation M n ω - predictableQuadVariation M ℱ μ n ω) ∂μ = 0 := by
    rw [← integral_condExp (ℱ.le 0), integral_congr_ae h0]
    simp only [quadraticVariation_zero, predictableQuadVariation_zero, sub_self, integral_zero]
  rw [integral_sub (integrable_quadraticVariation_of_memLp_two hL2 n)
    (integrable_predictableQuadVariation M ℱ μ n)] at hint0
  linarith

/-- Global Pythagorean identity for a square-integrable Hilbert-space martingale in terms of the
predictable quadratic variation $\langle M \rangle_n$:
$\int_\Omega \|M_n(\omega)\|^2 \, d\mu(\omega) = \int_\Omega \|M_0(\omega)\|^2 \, d\mu(\omega) +
\int_\Omega \langle M \rangle_n(\omega) \, d\mu(\omega)$. -/
theorem Martingale.integral_norm_sq_eq_add_predictableQuadVariation
    [CompleteSpace E] [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ) (n : ℕ) :
    ∫ ω, ‖M n ω‖ ^ 2 ∂μ = ∫ ω, ‖M 0 ω‖ ^ 2 ∂μ + ∫ ω, predictableQuadVariation M ℱ μ n ω ∂μ := by
  rw [hM.integral_norm_sq_eq_add_quadraticVariation hL2 n,
    hM.integral_quadraticVariation_eq_predictableQuadVariation hL2 n]

/-- Exact pathwise quadratic variation of a discrete martingale transform:
$[H \bullet X]_n(\omega) =
\sum_{k=0}^{n-1} H_{k+1}(\omega)^2 \, \|X_{k+1}(\omega) - X_k(\omega)\|^2$. -/
theorem quadraticVariation_martingaleTransform {G : Type*} [SeminormedAddCommGroup G]
    [NormedSpace ℝ G] (H : ℕ → Ω → ℝ) (X : ℕ → Ω → G) (n : ℕ) (ω : Ω) :
    quadraticVariation (martingaleTransform H X) n ω =
      ∑ k ∈ Finset.range n, H (k + 1) ω ^ 2 * ‖X (k + 1) ω - X k ω‖ ^ 2 := by
  rw [quadraticVariation_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [martingaleTransform_sub_prev, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- $L^2$-integrability of a discrete martingale transform whose weighted increments belong to
$L^2(\mu; G)$. -/
theorem Martingale.memLp_two_martingaleTransform {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {M : ℕ → Ω → G} {H : ℕ → Ω → ℝ}
    (hHL2 : ∀ k, MemLp (fun ω ↦ H (k + 1) ω • (M (k + 1) ω - M k ω)) 2 μ) (n : ℕ) :
    MemLp (MeasureTheory.martingaleTransform H M n) 2 μ := by
  induction n with
  | zero =>
    have h0 : MeasureTheory.martingaleTransform H M 0 = 0 := by ext ω; simp
    exact h0 ▸ MemLp.zero
  | succ k ih =>
    have hfn : MeasureTheory.martingaleTransform H M (k + 1) =
        MeasureTheory.martingaleTransform H M k +
          fun ω ↦ H (k + 1) ω • (M (k + 1) ω - M k ω) := by
      ext ω; exact martingaleTransform_succ H M k ω
    exact hfn ▸ ih.add (hHL2 k)

/-- Predictable quadratic variation of a predictable martingale transform: if each $M_n$ belongs
to $L^2(\mu; G)$, each $H_{k+1}$ is strongly $\mathcal{F}_k$-measurable, and each weighted
increment $H_{k+1} \cdot (M_{k+1} - M_k)$ belongs to $L^2(\mu; G)$, then
$\langle H \bullet M \rangle_n = \sum_{k=0}^{n-1} H_{k+1}^2 \, \mathbb{E}_\mu[\|M_{k+1} - M_k\|^2
\mid \mathcal{F}_k]$ $\mu$-almost everywhere. -/
theorem Martingale.predictableQuadVariation_martingaleTransform_ae_eq
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M : ℕ → Ω → G} (hL2 : ∀ n, MemLp (M n) 2 μ)
    {H : ℕ → Ω → ℝ} (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)))
    (hHL2 : ∀ k, MemLp (fun ω ↦ H (k + 1) ω • (M (k + 1) ω - M k ω)) 2 μ) (n : ℕ) :
    predictableQuadVariation (MeasureTheory.martingaleTransform H M) ℱ μ n =ᵐ[μ]
      fun ω ↦ ∑ k ∈ Finset.range n,
        H (k + 1) ω ^ 2 * μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω := by
  have hterm : ∀ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖MeasureTheory.martingaleTransform H M (k + 1) ω' -
          MeasureTheory.martingaleTransform H M k ω'‖ ^ 2 | ℱ k] =ᵐ[μ]
        (fun ω ↦ H (k + 1) ω ^ 2) * μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] := by
    intro k _
    have hpt : (fun ω' ↦ ‖MeasureTheory.martingaleTransform H M (k + 1) ω' -
          MeasureTheory.martingaleTransform H M k ω'‖ ^ 2) =
        (fun ω' ↦ H (k + 1) ω' ^ 2) * fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 := by
      ext ω'
      rw [martingaleTransform_sub_prev, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Pi.mul_apply]
    have hprod_int : Integrable
        ((fun ω' ↦ H (k + 1) ω' ^ 2) * fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2) μ := by
      rw [← hpt]
      simpa only [martingaleTransform_sub_prev] using (hHL2 k).integrable_norm_pow (by norm_num)
    rw [hpt]
    exact condExp_mul_of_stronglyMeasurable_left ((hH k).pow 2) hprod_int
      (((hL2 (k + 1)).sub (hL2 k)).integrable_norm_pow (by norm_num))
  filter_upwards [eventuallyEq_sum hterm] with ω hω
  rw [predictableQuadVariation_def]
  simpa only [Finset.sum_apply, Pi.mul_apply] using hω

section CompleteIsometry

variable [CompleteSpace E] [SigmaFiniteFiltration μ ℱ]

private lemma condExp_inner_weighted_increment_eq_zero
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ)
    {H : ℕ → Ω → ℝ} (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)))
    (hHL2 : ∀ k, MemLp (fun ω ↦ H (k + 1) ω • (M (k + 1) ω - M k ω)) 2 μ)
    {U : Ω → E} {k : ℕ} (hU_meas : StronglyMeasurable[ℱ k] U) (hU_L2 : MemLp U 2 μ) :
    μ[fun ω ↦ inner ℝ (U ω) (H (k + 1) ω • (M (k + 1) ω - M k ω)) | ℱ k] =ᵐ[μ] 0 := by
  obtain ⟨sets, sets_prop, h_univ⟩ := (hH k).exists_spanning_measurableSet_norm_le (ℱ.le k) μ
  simp_rw [forall_and] at sets_prop
  obtain ⟨h_meas, h_finite, _⟩ := sets_prop
  have hfg : Integrable (fun ω ↦ inner ℝ (U ω) (H (k + 1) ω • (M (k + 1) ω - M k ω))) μ :=
    integrable_inner_of_memLp_two hU_L2 (hHL2 k)
  suffices ∀ m, ∀ᵐ ω ∂μ, ω ∈ sets m →
      μ[fun ω' ↦ inner ℝ (U ω') (H (k + 1) ω' • (M (k + 1) ω' - M k ω')) | ℱ k] ω = 0 by
    rw [← ae_all_iff] at this
    filter_upwards [this] with ω hω
    have hmem : ω ∈ ⋃ m, sets m := h_univ.symm ▸ Set.mem_univ ω
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hmem
    exact hω m hm
  intro m
  refine ae_imp_of_ae_restrict ?_
  have : IsFiniteMeasure (μ.restrict (sets m)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact h_finite m⟩
  have hHL1_m : Integrable (H (k + 1) • (M (k + 1) - M k)) (μ.restrict (sets m)) :=
    ((hHL2 k).restrict (sets m)).integrable one_le_two
  have hinc_int : Integrable (M (k + 1) - M k) μ :=
    (hM.integrable (k + 1)).sub (hM.integrable k)
  have hpull1 := condExp_bilin_of_stronglyMeasurable_left (μ := μ.restrict (sets m))
    (m := ℱ k) (innerSL ℝ) hU_meas hfg.integrableOn hHL1_m
  have hpull2 := condExp_smul_of_aestronglyMeasurable_left (μ := μ.restrict (sets m))
    (m := ℱ k) (hH k).aestronglyMeasurable hHL1_m hinc_int.integrableOn
  filter_upwards [condExp_restrict_ae_eq_restrict (ℱ.le k) (h_meas m) hfg, hpull1, hpull2,
    condExp_restrict_ae_eq_restrict (ℱ.le k) (h_meas m) hinc_int,
    ae_restrict_of_ae (condExp_increment_eq_zero hM (Nat.le_succ k))] with ω hrf hp1 hp2 hri hz
  rw [← hrf]
  change (μ.restrict (sets m))[fun ω' ↦ (innerSL ℝ) (U ω')
    (H (k + 1) ω' • (M (k + 1) ω' - M k ω')) | ℱ k] ω = 0
  rw [hp1]
  change ((innerSL ℝ) (U ω))
    ((μ.restrict (sets m))[H (k + 1) • (M (k + 1) - M k) | ℱ k] ω) = 0
  rw [hp2, Pi.smul_apply', hri, hz, Pi.zero_apply, smul_zero]
  exact inner_zero_right (U ω)

/-- The $L^2$ Itô isometry for discrete martingale transforms in a real Hilbert space: if $M$ is a
martingale, each $H_{k+1}$ is strongly $\mathcal{F}_k$-measurable, and each
$H_{k+1} \cdot (M_{k+1} - M_k) \in L^2(\mu; E)$, then
$\int_\Omega \|(H \bullet M)_n(\omega)\|^2 \, d\mu(\omega) = \sum_{k=0}^{n-1} \int_\Omega
H_{k+1}(\omega)^2 \, \|M_{k+1}(\omega) - M_k(\omega)\|^2 \, d\mu(\omega) =
\int_\Omega \langle H \bullet M \rangle_n(\omega) \, d\mu(\omega)$. -/
theorem Martingale.integral_norm_martingaleTransform_sq_eq
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ)
    {H : ℕ → Ω → ℝ} (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)))
    (hHL2 : ∀ k, MemLp (fun ω ↦ H (k + 1) ω • (M (k + 1) ω - M k ω)) 2 μ) (n : ℕ) :
    ∫ ω, ‖MeasureTheory.martingaleTransform H M n ω‖ ^ 2 ∂μ =
        (∑ k ∈ Finset.range n, ∫ ω, H (k + 1) ω ^ 2 * ‖M (k + 1) ω - M k ω‖ ^ 2 ∂μ) ∧
      ∫ ω, ‖MeasureTheory.martingaleTransform H M n ω‖ ^ 2 ∂μ =
        ∫ ω, predictableQuadVariation (MeasureTheory.martingaleTransform H M) ℱ μ n ω ∂μ := by
  have hsum_eq : ∫ ω, ‖MeasureTheory.martingaleTransform H M n ω‖ ^ 2 ∂μ =
      ∑ k ∈ Finset.range n, ∫ ω, H (k + 1) ω ^ 2 * ‖M (k + 1) ω - M k ω‖ ^ 2 ∂μ := by
    induction n with
    | zero =>
      simp only [martingaleTransform_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, integral_zero, Finset.range_zero, Finset.sum_empty]
    | succ k ih =>
      have hNk_meas : StronglyMeasurable[ℱ k] (MeasureTheory.martingaleTransform H M k) :=
        hM.stronglyAdapted.martingaleTransform hH k
      have hNk_L2 : MemLp (MeasureTheory.martingaleTransform H M k) 2 μ :=
        Martingale.memLp_two_martingaleTransform hHL2 k
      have hNk_sq : Integrable (fun ω ↦ ‖MeasureTheory.martingaleTransform H M k ω‖ ^ 2) μ :=
        hNk_L2.integrable_norm_pow (by norm_num)
      have hinc_sq : Integrable
          (fun ω ↦ ‖H (k + 1) ω • (M (k + 1) ω - M k ω)‖ ^ 2) μ :=
        (hHL2 k).integrable_norm_pow (by norm_num)
      have h2inner_int : Integrable (fun ω ↦
          2 * inner ℝ (MeasureTheory.martingaleTransform H M k ω)
            (H (k + 1) ω • (M (k + 1) ω - M k ω))) μ :=
        (integrable_inner_of_memLp_two hNk_L2 (hHL2 k)).const_mul 2
      have hcross_zero : ∫ ω,
          inner ℝ (MeasureTheory.martingaleTransform H M k ω)
            (H (k + 1) ω • (M (k + 1) ω - M k ω)) ∂μ = 0 := by
        rw [← integral_condExp (ℱ.le k),
          integral_congr_ae (condExp_inner_weighted_increment_eq_zero hM hH hHL2 hNk_meas hNk_L2)]
        simp only [Pi.zero_apply, integral_zero]
      have hpt : ∀ ω, ‖MeasureTheory.martingaleTransform H M (k + 1) ω‖ ^ 2 =
          (‖MeasureTheory.martingaleTransform H M k ω‖ ^ 2 +
            2 * inner ℝ (MeasureTheory.martingaleTransform H M k ω)
              (H (k + 1) ω • (M (k + 1) ω - M k ω))) +
            ‖H (k + 1) ω • (M (k + 1) ω - M k ω)‖ ^ 2 := fun ω ↦ by
        rw [martingaleTransform_succ, norm_add_sq_real]
      have hnorm_smul : ∀ ω, ‖H (k + 1) ω • (M (k + 1) ω - M k ω)‖ ^ 2 =
          H (k + 1) ω ^ 2 * ‖M (k + 1) ω - M k ω‖ ^ 2 := fun ω ↦ by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      simp_rw [hpt]
      rw [integral_add (f := fun ω ↦ ‖MeasureTheory.martingaleTransform H M k ω‖ ^ 2 +
            2 * inner ℝ (MeasureTheory.martingaleTransform H M k ω)
              (H (k + 1) ω • (M (k + 1) ω - M k ω))) (hNk_sq.add h2inner_int) hinc_sq,
        integral_add (f := fun ω ↦ ‖MeasureTheory.martingaleTransform H M k ω‖ ^ 2)
          hNk_sq h2inner_int,
        integral_const_mul, hcross_zero, mul_zero, add_zero, ih, Finset.sum_range_succ]
      simp_rw [hnorm_smul]
  refine ⟨hsum_eq, ?_⟩
  rw [hsum_eq]
  simp_rw [predictableQuadVariation_def]
  rw [integral_finsetSum _ (fun _ _ ↦ integrable_condExp)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_condExp (ℱ.le k)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [martingaleTransform_sub_prev, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

end CompleteIsometry

end HilbertOrthogonalityAndIsometry

/-! ### Non-vacuity and non-tautology witnesses on a nontrivial probability space -/

section Witnesses

/-- The canonical one-step filtration on `Bool` that is trivial (`⊥`) at time `0` and equals the
full discrete $\sigma$-algebra (`⊤`) at all positive times `n + 1`. -/
def fairCoinFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq := fun n ↦ if n = 0 then ⊥ else ⊤
  mono' := by
    intro i j hij
    dsimp only
    split_ifs with hi hj
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  le' := fun _ _ _ ↦ trivial

/-- Definitional equation for the sequence of σ-algebras in `fairCoinFiltration`. -/
lemma fairCoinFiltration_def :
    fairCoinFiltration.seq = fun n ↦ if n = 0 then ⊥ else ⊤ :=
  (rfl)

/-- Evaluation of `fairCoinFiltration` at time `n`. -/
lemma fairCoinFiltration_apply (n : ℕ) :
    fairCoinFiltration n = if n = 0 then ⊥ else ⊤ :=
  (rfl)

/-- At time `0`, `fairCoinFiltration` is the trivial σ-algebra `⊥`. -/
@[simp, grind =]
lemma fairCoinFiltration_zero : fairCoinFiltration 0 = ⊥ :=
  (rfl)

/-- At every positive time `n + 1`, `fairCoinFiltration` is the discrete σ-algebra `⊤`. -/
@[simp, grind =]
lemma fairCoinFiltration_succ (n : ℕ) : fairCoinFiltration (n + 1) = ⊤ :=
  (rfl)

/-- The canonical one-step fair-coin walk on `Bool`, taking value `0` at time `0` and freezing at
`+1` on `true` and `-1` on `false` for all positive times `n + 1`. -/
def fairCoinWalk : ℕ → Bool → ℝ :=
  fun n b ↦ if n = 0 then 0 else if b then 1 else -1

/-- Definitional equation for `fairCoinWalk`. -/
lemma fairCoinWalk_def :
    fairCoinWalk = fun n b ↦ if n = 0 then 0 else if b then 1 else -1 :=
  (rfl)

/-- Pointwise evaluation of `fairCoinWalk` at time `n` and sample `b`. -/
lemma fairCoinWalk_apply (n : ℕ) (b : Bool) :
    fairCoinWalk n b = if n = 0 then 0 else if b then 1 else -1 :=
  (rfl)

/-- At time `0`, `fairCoinWalk` vanishes identically. -/
@[simp, grind =]
lemma fairCoinWalk_zero (b : Bool) : fairCoinWalk 0 b = 0 :=
  (rfl)

/-- At every positive time `n + 1`, `fairCoinWalk` equals `1` on `true` and `-1` on `false`. -/
@[simp, grind =]
lemma fairCoinWalk_succ (n : ℕ) (b : Bool) :
    fairCoinWalk (n + 1) b = if b then 1 else -1 :=
  (rfl)

/-- Under the fair Bernoulli measure `Ber(true, false, 1 / 2)` on `Bool`, the one-step walk
`fairCoinWalk` is a martingale with respect to `fairCoinFiltration`. -/
theorem martingale_fairCoinWalk :
    Martingale fairCoinWalk fairCoinFiltration
      (ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩) := by
  have hadp : StronglyAdapted fairCoinFiltration fairCoinWalk := fun n ↦ by
    cases n with
    | zero =>
      rw [fairCoinFiltration_zero]
      exact stronglyMeasurable_const
    | succ n =>
      rw [fairCoinFiltration_succ]
      let : MeasurableSpace Bool := ⊤
      exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
  rw [hadp.martingale_iff_setIntegral_eq fun _ ↦
    ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _]
  intro s t hst A hA
  cases s with
  | zero =>
    rw [fairCoinFiltration_zero] at hA
    rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
    · simp
    · simp only [Measure.restrict_univ]
      cases t with
      | zero => rfl
      | succ t =>
        simp only [fairCoinWalk_zero, integral_zero, fairCoinWalk_succ,
          ProbabilityTheory.integral_bernoulliMeasure]
        norm_num
  | succ s =>
    cases t with
    | zero => omega
    | succ t => rfl

/-- Non-vacuity witness on the nontrivial fair-coin probability space over `Bool`: there exist a
real-valued martingale $M$ and a strongly predictable multiplier $H$ whose transform $H \bullet M$
is a nonzero martingale with strictly positive $L^2$ norm. -/
theorem exists_nontrivial_martingaleTransform_pos_l2 :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M H : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      Martingale M ℱ μ ∧
      IsStronglyPredictable ℱ H ∧
      Martingale (martingaleTransform H M) ℱ μ ∧
      0 < ∫ ω, ‖martingaleTransform H M 1 ω‖ ^ 2 ∂μ := by
  refine ⟨ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩,
    fairCoinFiltration, fairCoinWalk, fun _ _ ↦ 2, inferInstance, martingale_fairCoinWalk,
    IsStronglyPredictable.of_measurable_add_one stronglyMeasurable_const
      (fun _ ↦ stronglyMeasurable_const),
    martingale_fairCoinWalk.martingaleTransform_of_bdd (R := fun _ ↦ 2)
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ ae_of_all _ fun _ ↦ by norm_num), ?_⟩
  have hval : ∀ b, ‖martingaleTransform (fun _ _ ↦ (2 : ℝ)) fairCoinWalk 1 b‖ ^ 2 = 4 := by
    rintro (_ | _) <;>
      simp only [martingaleTransform_succ, martingaleTransform_zero, fairCoinWalk_succ,
        fairCoinWalk_zero] <;>
      norm_num
  simp_rw [hval]
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  norm_num

/-- Non-tautology witness on the nontrivial fair-coin probability space over `Bool`: without
predictability of the multiplier $H$, transforming a martingale $M$ by an adapted (anticipating)
multiplier $H$ need not produce a martingale. -/
theorem exists_anticipating_not_martingale_martingaleTransform :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M H : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      Martingale M ℱ μ ∧
      StronglyAdapted ℱ H ∧
      ¬ IsStronglyPredictable ℱ H ∧
      ¬ Martingale (martingaleTransform H M) ℱ μ := by
  refine ⟨ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩,
    fairCoinFiltration, fairCoinWalk, fairCoinWalk, inferInstance, martingale_fairCoinWalk,
    martingale_fairCoinWalk.stronglyAdapted, ?_, ?_⟩
  · intro hpred
    have hset : MeasurableSet[(⊥ : MeasurableSpace Bool)]
        ((fairCoinWalk 1) ⁻¹' ({1} : Set ℝ)) :=
      (hpred.measurable_add_one 0).measurable (measurableSet_singleton 1)
    have hpre : (fairCoinWalk 1) ⁻¹' ({1} : Set ℝ) = {true} := by
      ext b
      cases b with
      | false => simp only [Set.mem_preimage, Set.mem_singleton_iff, fairCoinWalk_succ]; norm_num
      | true => simp
    rw [hpre, MeasurableSpace.measurableSet_bot_iff] at hset
    rcases hset with h_empty | h_univ
    · exact Set.singleton_ne_empty true h_empty
    · exact Bool.false_ne_true (Set.mem_singleton_iff.mp (h_univ.symm ▸ Set.mem_univ false))
  · intro hmg
    have heq := hmg.setIntegral_eq (Nat.zero_le 1) (s := Set.univ) MeasurableSet.univ
    simp only [Measure.restrict_univ, martingaleTransform_zero, integral_zero] at heq
    have hval : ∀ b, martingaleTransform fairCoinWalk fairCoinWalk 1 b = 1 := by
      rintro (_ | _) <;>
        simp only [martingaleTransform_succ, martingaleTransform_zero, fairCoinWalk_succ,
          fairCoinWalk_zero] <;>
        norm_num
    simp_rw [hval] at heq
    rw [ProbabilityTheory.integral_bernoulliMeasure] at heq
    norm_num at heq

end Witnesses

end MeasureTheory
