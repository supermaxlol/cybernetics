/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Probability/StochasticApproximation/MartingaleNoise.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import OpenWorldRecursiveViability.Upstream.MartingaleDifference

import OpenWorldRecursiveViability.Upstream.StolzCesaro
import OpenWorldRecursiveViability.Upstream.RobbinsSiegmund
import Mathlib.Analysis.PSeries
import OpenWorldRecursiveViability.Upstream.TauMaximalInequalityL2

/-!
# Convergence of Hilbert-Space Martingale-Difference Noise Series and Strong Laws

Global $L^2$ and almost-everywhere convergence and eventwise conditional-variance convergence of
predictable weighted martingale-difference series in arbitrary complete real inner product spaces
via Doob's $L^2$ maximal inequality, together with the Hilbert-space martingale strong law of large
numbers via Kronecker's lemma.

## Main declarations

* `MeasureTheory.IsMartingaleDifference.exists_memLp_two_and_ae_tendsto_weightedNoiseSum`,
  `MeasureTheory.IsMartingaleDifference.ae_exists_tendsto_weightedNoiseSum_on_event`,
  `MeasureTheory.IsMartingaleDifference.ae_exists_tendsto_deterministic_weightedNoiseSum_on_event`:
  global $L^2$ and almost-everywhere convergence and eventwise conditional-variance convergence of
  weighted martingale-difference series in arbitrary complete real inner product spaces.
* `MeasureTheory.IsMartingaleDifference.ae_tendsto_inv_smul_martingaleSum_zero_on_event`,
  `MeasureTheory.IsMartingaleDifference.ae_tendsto_rpow_neg_smul_martingaleSum_zero`,
  `MeasureTheory.IsMartingaleDifference.ae_tendsto_inv_succ_smul_martingaleSum_zero`:
  Hilbert-space martingale strong laws of large numbers.
-/

public section

open Filter Finset Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace MeasureTheory

/-! ### Convergence of Hilbert-space martingale-difference noise series -/

section NoiseConvergenceHelpers

private lemma sum_Ico_le_tsum_nat_add {σ : ℕ → ℝ} (hσ_nn : ∀ k, 0 ≤ σ k)
    (hσ_sum : Summable σ) {m n : ℕ} :
    ∑ k ∈ Finset.Ico m n, σ k ≤ ∑' j, σ (j + m) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simpa only [add_comm m] using
    ((summable_nat_add_iff m).mpr hσ_sum).sum_le_tsum (Finset.range (n - m)) fun _ _ ↦ hσ_nn _

private lemma cauchySeq_of_iInf_four_mul_iSup_eq_zero {F : Type*} [SeminormedAddCommGroup F]
    {u : ℕ → F}
    (h0 : (⨅ N : ℕ, 4 * ⨆ k : ℕ, ENNReal.ofReal (‖u (N + k) - u N‖ ^ 2)) = 0) :
    CauchySeq u := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let Z : ℕ → ℝ≥0∞ := fun N ↦ ⨆ k : ℕ, ENNReal.ofReal (‖u (N + k) - u N‖ ^ 2)
  obtain ⟨N, hN⟩ := iInf_lt_iff.mp (show ⨅ N : ℕ, 4 * Z N < ENNReal.ofReal (ε ^ 2) by
    rw [h0]; exact ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε))
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [dist_eq_norm]
  obtain ⟨km, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨kn, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hkm : ENNReal.ofReal (‖u (N + km) - u N‖ ^ 2) ≤ Z N :=
    le_iSup (fun k ↦ ENNReal.ofReal (‖u (N + k) - u N‖ ^ 2)) km
  have hkn : ENNReal.ofReal (‖u (N + kn) - u N‖ ^ 2) ≤ Z N :=
    le_iSup (fun k ↦ ENNReal.ofReal (‖u (N + k) - u N‖ ^ 2)) kn
  have htri : ‖u (N + km) - u (N + kn)‖ ^ 2 ≤
      2 * ‖u (N + km) - u N‖ ^ 2 + 2 * ‖u (N + kn) - u N‖ ^ 2 := by
    have hle : ‖u (N + km) - u (N + kn)‖ ≤ ‖u (N + km) - u N‖ + ‖u (N + kn) - u N‖ := by
      have hsub : u (N + km) - u (N + kn) = (u (N + km) - u N) - (u (N + kn) - u N) := by abel
      exact hsub ▸ norm_sub_le _ _
    nlinarith [norm_nonneg (u (N + km) - u (N + kn)),
      sq_nonneg (‖u (N + km) - u N‖ - ‖u (N + kn) - u N‖)]
  have hlt_enn : ENNReal.ofReal (‖u (N + km) - u (N + kn)‖ ^ 2) < ENNReal.ofReal (ε ^ 2) := by
    refine (ENNReal.ofReal_le_ofReal htri).trans_lt ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
    calc 2 * ENNReal.ofReal (‖u (N + km) - u N‖ ^ 2) + 2 * ENNReal.ofReal (‖u (N + kn) - u N‖ ^ 2)
        ≤ 2 * Z N + 2 * Z N := by gcongr
      _ = 4 * Z N := by rw [← add_mul]; norm_num
      _ < ENNReal.ofReal (ε ^ 2) := hN
  nlinarith [(ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).mp hlt_enn,
    norm_nonneg (u (N + km) - u (N + kn))]

private lemma lintegral_stopped_weight_norm_sq_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsFiniteMeasure μ] {d : ℕ → Ω → E}
    (hd_L2 : ∀ n, MemLp (d n) 2 μ) {w v : ℕ → Ω → ℝ}
    (hw : StronglyAdapted ℱ w) (hv_nn : ∀ k ω, 0 ≤ v k ω)
    (hv_ae : ∀ k, v k =ᵐ[μ] μ[fun ω' ↦ ‖d k ω'‖ ^ 2 | ℱ k])
    {A : Set Ω} {k : ℕ} (hA_meas : MeasurableSet[ℱ k] A)
    (hg_int : Integrable (A.indicator fun ω' ↦ w k ω' ^ 2 * v k ω') μ) :
    ∫⁻ ω, ENNReal.ofReal ((A.indicator (w k) ω) ^ 2 * ‖d k ω‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (∫ ω, A.indicator (fun ω' ↦ w k ω' ^ 2 * v k ω') ω ∂μ) := by
  let wA : Ω → ℝ := A.indicator (w k)
  have hwA_meas : StronglyMeasurable[ℱ k] wA := (hw k).indicator hA_meas
  let wTrunc : ℕ → Ω → ℝ := fun M ↦ {ω | ‖wA ω‖ ≤ (M : ℝ)}.indicator wA
  have hwTrunc_meas : ∀ M, StronglyMeasurable[ℱ k] (wTrunc M) := fun M ↦
    hwA_meas.indicator (hwA_meas.norm.measurableSet_le stronglyMeasurable_const)
  have hwTrunc_sq_le : ∀ M ω, wTrunc M ω ^ 2 ≤ wA ω ^ 2 := fun M ω ↦ by
    dsimp only [wTrunc]; rw [Set.indicator_apply]; split_ifs
    · exact le_rfl
    · rw [zero_pow two_ne_zero]; exact sq_nonneg _
  have hwTrunc_sq_mono : ∀ ω, Monotone (fun M : ℕ ↦ wTrunc M ω ^ 2) := fun ω M₁ M₂ h12 ↦ by
    dsimp only [wTrunc]; rw [Set.indicator_apply, Set.indicator_apply]; split_ifs with h₁ h₂
    · exact le_rfl
    · exact (h₂ (Set.mem_ofPred.mpr ((Set.mem_ofPred.mp h₁).trans (Nat.cast_le.mpr h12)))).elim
    · rw [zero_pow two_ne_zero]; exact sq_nonneg _
    · exact le_rfl
  let fM : ℕ → Ω → ℝ≥0∞ := fun M ω ↦ ENNReal.ofReal (wTrunc M ω ^ 2 * ‖d k ω‖ ^ 2)
  have hfM_meas : ∀ M, AEMeasurable (fM M) μ := fun M ↦
    ((((hwTrunc_meas M).mono (ℱ.le k)).pow 2).aemeasurable.mul
      ((hd_L2 k).aestronglyMeasurable.norm.aemeasurable.pow_const 2)).ennreal_ofReal
  have hfM_sup : ∀ ω, (⨆ M : ℕ, fM M ω) = ENNReal.ofReal (wA ω ^ 2 * ‖d k ω‖ ^ 2) :=
    fun ω ↦ le_antisymm
      (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hwTrunc_sq_le M ω) (sq_nonneg _)))
      (by
        obtain ⟨M₀, hM₀⟩ := exists_nat_ge ‖wA ω‖
        have heq : wTrunc M₀ ω = wA ω := by
          dsimp only [wTrunc]
          exact Set.indicator_of_mem (s := {ω | ‖wA ω‖ ≤ (M₀ : ℝ)}) (a := ω) hM₀ wA
        simpa only [fM, heq] using le_iSup (fun M ↦ fM M ω) M₀)
  rw [← funext hfM_sup, lintegral_iSup' hfM_meas (ae_of_all _ fun ω _ _ h12 ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hwTrunc_sq_mono ω h12) (sq_nonneg _)))]
  refine iSup_le fun M ↦ ?_
  have hwM_L2 : MemLp (fun ω ↦ wTrunc M ω • d k ω) 2 μ :=
    (hd_L2 k).of_le_mul (c := (M : ℝ))
      (((hwTrunc_meas M).mono (ℱ.le k)).aestronglyMeasurable.smul (hd_L2 k).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [norm_smul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        dsimp only [wTrunc]; rw [Set.indicator_apply]; split_ifs with h
        · exact h
        · rw [norm_zero]; exact Nat.cast_nonneg M)
  have hprod_int : Integrable (fun ω ↦ wTrunc M ω ^ 2 * ‖d k ω‖ ^ 2) μ :=
    (show (fun ω ↦ wTrunc M ω ^ 2 * ‖d k ω‖ ^ 2) = fun ω ↦ ‖wTrunc M ω • d k ω‖ ^ 2 by
      ext ω; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]) ▸
      hwM_L2.integrable_norm_pow (by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal hprod_int
    (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcond_pull := condExp_mul_of_stronglyMeasurable_left ((hwTrunc_meas M).pow 2) hprod_int
    ((hd_L2 k).integrable_norm_pow (by norm_num))
  have hint_eq : ∫ ω, wTrunc M ω ^ 2 * ‖d k ω‖ ^ 2 ∂μ =
      ∫ ω, wTrunc M ω ^ 2 * μ[fun ω' ↦ ‖d k ω'‖ ^ 2 | ℱ k] ω ∂μ := by
    change ∫ ω, (wTrunc M ^ 2 * fun ω' ↦ ‖d k ω'‖ ^ 2) ω ∂μ =
      ∫ ω, (wTrunc M ^ 2 * μ[fun ω' ↦ ‖d k ω'‖ ^ 2 | ℱ k]) ω ∂μ
    rw [← integral_condExp (ℱ.le k), integral_congr_ae hcond_pull]
  rw [hint_eq]
  refine integral_mono_ae (integrable_condExp.congr hcond_pull) hg_int ?_
  filter_upwards [hv_ae k] with ω hvω
  rw [← hvω]
  refine (mul_le_mul_of_nonneg_right (hwTrunc_sq_le M ω) (hv_nn k ω)).trans_eq ?_
  dsimp only [wA]; by_cases hω : ω ∈ A <;> simp [hω]

end NoiseConvergenceHelpers

section NoiseConvergence

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]

private noncomputable def shiftFiltration (ℱ : Filtration ℕ mΩ) (N : ℕ) : Filtration ℕ mΩ where
  seq k := ℱ (N + k)
  mono' _ _ hij := ℱ.mono (Nat.add_le_add_left hij N)
  le' k := ℱ.le (N + k)

private lemma martingale_shifted_weightedNoiseSum {d : ℕ → Ω → E}
    (hd : IsMartingaleDifference d ℱ μ) {w : ℕ → Ω → ℝ} (hw : StronglyAdapted ℱ w)
    (hint : ∀ k, Integrable (fun ω ↦ w k ω • d k ω) μ) (N : ℕ) :
    Martingale (fun k ω ↦ weightedNoiseSum w d (N + k) ω - weightedNoiseSum w d N ω)
      (shiftFiltration ℱ N) μ := by
  have hM := hd.martingale_weightedNoiseSum hw hint
  refine ⟨fun k ↦ (hM.stronglyMeasurable (N + k)).sub
      ((hM.stronglyMeasurable N).mono (ℱ.mono (Nat.le_add_right N k))), fun s t hst ↦ ?_⟩
  change μ[weightedNoiseSum w d (N + t) - weightedNoiseSum w d N | ℱ (N + s)] =ᵐ[μ]
    weightedNoiseSum w d (N + s) - weightedNoiseSum w d N
  have hNs := condExp_of_stronglyMeasurable (ℱ.le (N + s))
    ((hM.stronglyMeasurable N).mono (ℱ.mono (Nat.le_add_right N s))) (hM.integrable N)
  filter_upwards [condExp_sub (hM.integrable (N + t)) (hM.integrable N) (ℱ (N + s)),
    hM.condExp_ae_eq (Nat.add_le_add_left hst N)] with ω hsub hcond
  simp only [Pi.sub_apply] at hsub hcond ⊢; rw [hsub, hcond, hNs]

private lemma lintegral_iSup_shifted_norm_sq_le {d : ℕ → Ω → E}
    (hd : IsMartingaleDifference d ℱ μ) {w : ℕ → Ω → ℝ} (hw : StronglyAdapted ℱ w)
    (hw_L2 : ∀ n, MemLp (fun ω ↦ w n ω • d n ω) 2 μ)
    {σ : ℕ → ℝ} (hσ_eq : ∀ k, σ k = ∫ ω, w k ω ^ 2 * ‖d k ω‖ ^ 2 ∂μ)
    (hσ_nn : ∀ k, 0 ≤ σ k) (hsum : Summable σ) (N : ℕ) :
    ∫⁻ ω, (⨆ k : ℕ, ENNReal.ofReal
      (‖weightedNoiseSum w d (N + k) ω - weightedNoiseSum w d N ω‖ ^ 2)) ∂μ ≤
      ENNReal.ofReal (4 * ∑' j, σ (j + N)) := by
  have hSn_L2 : ∀ n, MemLp (weightedNoiseSum w d n) 2 μ := memLp_weightedNoiseSum hw_L2
  let X_N : ℕ → Ω → E := fun k ω ↦ weightedNoiseSum w d (N + k) ω - weightedNoiseSum w d N ω
  have hM_N := martingale_shifted_weightedNoiseSum hd hw
    (fun k ↦ (hw_L2 k).integrable one_le_two) N
  let f_N : ℕ → Ω → ℝ≥0∞ := fun K ω ↦
    ENNReal.ofReal ((partialSups (fun k ω' ↦ ‖X_N k ω'‖) K ω) ^ 2)
  have hf_mono : ∀ ω, Monotone (fun K ↦ f_N K ω) := fun ω i j hij ↦
    ENNReal.ofReal_le_ofReal <| by
      have h0i := (norm_nonneg (X_N 0 ω)).trans
        (le_partialSups_of_le (fun k ω' ↦ ‖X_N k ω'‖) (Nat.zero_le i) ω)
      have hlej := (partialSups (fun k ω' ↦ ‖X_N k ω'‖)).mono hij ω
      nlinarith
  have hf_meas : ∀ K, AEMeasurable (f_N K) μ := fun K ↦ by
    have hsm : StronglyMeasurable (partialSups (fun k ω' ↦ ‖X_N k ω'‖) K) := by
      rw [partialSups_apply]
      exact Finset.sup'_induction _ _ (fun _ h1 _ h2 ↦ h1.sup h2)
        fun j _ ↦ ((hM_N.stronglyMeasurable j).mono ((shiftFiltration ℱ N).le j)).norm
    exact (hsm.pow 2).aemeasurable.ennreal_ofReal
  calc ∫⁻ ω, (⨆ k : ℕ, ENNReal.ofReal (‖X_N k ω‖ ^ 2)) ∂μ
      ≤ ∫⁻ ω, (⨆ K : ℕ, f_N K ω) ∂μ := lintegral_mono fun ω ↦ iSup_mono fun k ↦
        ENNReal.ofReal_le_ofReal <| by
          nlinarith [norm_nonneg (X_N k ω), le_partialSups (fun j ω' ↦ ‖X_N j ω'‖) k ω]
    _ = ⨆ K : ℕ, ∫⁻ ω, f_N K ω ∂μ := lintegral_iSup' hf_meas (ae_of_all _ hf_mono)
    _ ≤ ENNReal.ofReal (4 * ∑' j, σ (j + N)) := iSup_le fun K ↦ by
      have hM_L2 : MemLp (partialSups (fun k ω' ↦ ‖X_N k ω'‖) K) 2 μ := by
        rw [partialSups_apply]
        exact Finset.sup'_induction _ _ (p := fun u ↦ MemLp u 2 μ)
          (fun _ h1 _ h2 ↦ h1.sup h2) fun j _ ↦ ((hSn_L2 (N + j)).sub (hSn_L2 N)).norm
      rw [← ofReal_integral_eq_lintegral_ofReal hM_L2.integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal
        ((hM_N.integral_sq_partialSups_norm_le K ((hSn_L2 (N + K)).sub (hSn_L2 N))).trans ?_)
      have hpyth := hd.integral_norm_weightedNoiseSum_sub_sq_eq hw hw_L2 (Nat.le_add_right N K)
      simp_rw [← hσ_eq] at hpyth
      exact mul_le_mul_of_nonneg_left
        (hpyth.le.trans (sum_Ico_le_tsum_nat_add hσ_nn hsum)) (by positivity)

private lemma exists_memLp_two_tendsto_weightedNoiseSum {d : ℕ → Ω → E}
    (hd : IsMartingaleDifference d ℱ μ)
    {w : ℕ → Ω → ℝ} (hw : StronglyAdapted ℱ w)
    (hw_L2 : ∀ n, MemLp (fun ω ↦ w n ω • d n ω) 2 μ)
    (hsum : Summable (fun n ↦ ∫ ω, w n ω ^ 2 * ‖d n ω‖ ^ 2 ∂μ)) :
    ∃ g : Lp E 2 μ,
      Tendsto (fun n ↦ (memLp_weightedNoiseSum hw_L2 n).toLp (weightedNoiseSum w d n))
        atTop (𝓝 g) := by
  let σ : ℕ → ℝ := fun k ↦ ∫ ω, w k ω ^ 2 * ‖d k ω‖ ^ 2 ∂μ
  have hσ_nn : ∀ k, 0 ≤ σ k := fun _ ↦
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have htail_zero : Tendsto (fun N ↦ ∑' j, σ (j + N)) atTop (𝓝 0) := tendsto_sum_nat_add σ
  have hSn_L2 : ∀ n, MemLp (weightedNoiseSum w d n) 2 μ := memLp_weightedNoiseSum hw_L2
  refine cauchySeq_tendsto_of_complete ?_
  rw [Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
  have hdist_le : ∀ p : ℕ × ℕ,
      eLpNorm (⇑((hSn_L2 p.1).toLp (weightedNoiseSum w d p.1)) -
        ⇑((hSn_L2 p.2).toLp (weightedNoiseSum w d p.2))) 2 μ ≤
        ENNReal.ofReal (Real.sqrt (∑' j, σ (j + min p.1 p.2))) := by
    rintro ⟨n, m⟩
    rw [eLpNorm_congr_ae ((hSn_L2 n).coeFn_toLp.sub (hSn_L2 m).coeFn_toLp),
      ((hSn_L2 n).sub (hSn_L2 m)).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    rcases le_total m n with hmn | hnm
    · rw [min_eq_right hmn]
      exact (hd.integral_norm_weightedNoiseSum_sub_sq_eq hw hw_L2 hmn).le.trans
        (sum_Ico_le_tsum_nat_add hσ_nn hsum)
    · have hsymm : (∫ ω, ‖(weightedNoiseSum w d n - weightedNoiseSum w d m) ω‖ ^ 2 ∂μ) =
          ∫ ω, ‖weightedNoiseSum w d m ω - weightedNoiseSum w d n ω‖ ^ 2 ∂μ :=
        integral_congr_ae (ae_of_all _ fun ω ↦ by simp only [Pi.sub_apply, norm_sub_rev])
      rw [min_eq_left hnm, hsymm, hd.integral_norm_weightedNoiseSum_sub_sq_eq hw hw_L2 hnm]
      exact sum_Ico_le_tsum_nat_add hσ_nn hsum
  have hmin : Tendsto (fun p : ℕ × ℕ ↦ min p.1 p.2) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨(b, b), fun ⟨_, _⟩ h ↦ le_min h.1 h.2⟩
  have hsq : Tendsto (fun p : ℕ × ℕ ↦ Real.sqrt (∑' j, σ (j + min p.1 p.2))) atTop (𝓝 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp (htail_zero.comp hmin)
    rwa [Real.sqrt_zero] at hcomp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hsq)
    (fun _ ↦ bot_le) hdist_le

private lemma ae_cauchySeq_weightedNoiseSum {d : ℕ → Ω → E}
    (hd : IsMartingaleDifference d ℱ μ)
    {w : ℕ → Ω → ℝ} (hw : StronglyAdapted ℱ w) (hw_L2 : ∀ n, MemLp (fun ω ↦ w n ω • d n ω) 2 μ)
    (hsum : Summable (fun n ↦ ∫ ω, w n ω ^ 2 * ‖d n ω‖ ^ 2 ∂μ)) :
    ∀ᵐ ω ∂μ, CauchySeq (fun n ↦ weightedNoiseSum w d n ω) := by
  let σ : ℕ → ℝ := fun k ↦ ∫ ω, w k ω ^ 2 * ‖d k ω‖ ^ 2 ∂μ
  have hσ_nn : ∀ k, 0 ≤ σ k := fun _ ↦
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have htail_zero : Tendsto (fun N ↦ ∑' j, σ (j + N)) atTop (𝓝 0) := tendsto_sum_nat_add σ
  have hSn_L2 : ∀ n, MemLp (weightedNoiseSum w d n) 2 μ := memLp_weightedNoiseSum hw_L2
  let Z : ℕ → Ω → ℝ≥0∞ := fun N ω ↦
    ⨆ k : ℕ, ENNReal.ofReal (‖weightedNoiseSum w d (N + k) ω - weightedNoiseSum w d N ω‖ ^ 2)
  let R : Ω → ℝ≥0∞ := fun ω ↦ ⨅ N : ℕ, 4 * Z N ω
  have hR_meas : AEMeasurable R μ := AEMeasurable.iInf fun N ↦
    (AEMeasurable.iSup fun k ↦
      ((((hSn_L2 (N + k)).sub (hSn_L2 N)).aestronglyMeasurable.norm).aemeasurable.pow_const
        2).ennreal_ofReal).const_mul 4
  have hR_lint_zero : ∫⁻ ω, R ω ∂μ = 0 := by
    refine le_antisymm ?_ bot_le
    have h1 : Tendsto (fun N ↦ ENNReal.ofReal (4 * ∑' j, σ (j + N))) atTop (𝓝 0) := by
      simpa only [mul_zero, ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (htail_zero.const_mul 4)
    have hlim0 : Tendsto (fun N ↦ 4 * ENNReal.ofReal (4 * ∑' j, σ (j + N))) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := (4 : ℝ≥0∞)) h1 (Or.inr (by simp))
    refine ge_of_tendsto hlim0 (Eventually.of_forall fun N ↦ ?_)
    calc ∫⁻ ω, R ω ∂μ ≤ ∫⁻ ω, 4 * Z N ω ∂μ := lintegral_mono fun ω ↦ iInf_le _ N
      _ = 4 * ∫⁻ ω, Z N ω ∂μ := lintegral_const_mul' 4 _ (by simp)
      _ ≤ 4 * ENNReal.ofReal (4 * ∑' j, σ (j + N)) := by
        gcongr
        exact lintegral_iSup_shifted_norm_sq_le hd hw hw_L2 (fun _ ↦ rfl) hσ_nn hsum N
  filter_upwards [(lintegral_eq_zero_iff' hR_meas).mp hR_lint_zero] with ω hRω
  exact cauchySeq_of_iInf_four_mul_iSup_eq_zero hRω

/-- **Convergence of Hilbert-space martingale-difference noise series (global $L^2$ and a.e.
form).** On a finite measure space, in any complete real inner product space `E` (with no
separability or finite-dimensionality hypothesis), if `d` is a martingale-difference
sequence, `w` is strongly adapted with `w_n • d_n ∈ L^2(μ; E)`, and
`∑' n, ∫ ω, w n ω ^ 2 * ‖d n ω‖ ^ 2 ∂μ < ∞`, then `MeasureTheory.weightedNoiseSum w d` converges
both in `L^2(μ; E)` and `μ`-almost everywhere to a common limit `S_lim ∈ L^2(μ; E)`. -/
theorem IsMartingaleDifference.exists_memLp_two_and_ae_tendsto_weightedNoiseSum
    {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ)
    {w : ℕ → Ω → ℝ} (hw : StronglyAdapted ℱ w) (hw_L2 : ∀ n, MemLp (fun ω ↦ w n ω • d n ω) 2 μ)
    (hsum : Summable (fun n ↦ ∫ ω, w n ω ^ 2 * ‖d n ω‖ ^ 2 ∂μ)) :
    ∃ S_lim : Ω → E, MemLp S_lim 2 μ ∧
      Tendsto (fun n ↦ eLpNorm (weightedNoiseSum w d n - S_lim) 2 μ) atTop (𝓝 0) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ weightedNoiseSum w d n ω) atTop (𝓝 (S_lim ω)) := by
  have hSn_L2 : ∀ n, MemLp (weightedNoiseSum w d n) 2 μ := memLp_weightedNoiseSum hw_L2
  obtain ⟨g, hg⟩ := exists_memLp_two_tendsto_weightedNoiseSum hd hw hw_L2 hsum
  let S_lim : Ω → E := g
  have hS_L2 : MemLp S_lim 2 μ := Lp.memLp g
  have hL2_lim : Tendsto (fun n ↦ eLpNorm (weightedNoiseSum w d n - S_lim) 2 μ) atTop (𝓝 0) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hSn_L2 S_lim hS_L2).mp ?_
    rwa [show hS_L2.toLp S_lim = g from Lp.ext hS_L2.coeFn_toLp]
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  refine ⟨S_lim, hS_L2, hL2_lim, ?_⟩
  filter_upwards [ae_cauchySeq_weightedNoiseSum hd hw hw_L2 hsum, hns_ae,
    ae_all_iff.mpr fun i ↦ (hSn_L2 (ns i)).coeFn_toLp] with ω hcauchy hsub hcoe
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hy_eq : y = S_lim ω := tendsto_nhds_unique (hy.comp hns_mono.tendsto_atTop) (hsub.congr hcoe)
  exact hy_eq ▸ hy

/-- **Convergence of Hilbert-space martingale-difference noise series (eventwise conditional
variance form).** On a finite measure space, in any complete real inner product space `E` and
without assuming `w_n • d_n ∈ L^2(μ; E)`, if `d` is an $L^2$ martingale-difference sequence and
`w` is strongly adapted, then for `μ`-almost every `ω`, summability of the conditional variance
series `∑' n, w_n(ω)^2 * μ[‖d_n‖^2 | ℱ n](ω)` implies norm convergence of
`MeasureTheory.weightedNoiseSum w d · ω` in `E`. -/
theorem IsMartingaleDifference.ae_exists_tendsto_weightedNoiseSum_on_event
    {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ)
    (hd_L2 : ∀ n, MemLp (d n) 2 μ) {w : ℕ → Ω → ℝ} (hw : StronglyAdapted ℱ w) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ w n ω ^ 2 * μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω) →
      ∃ s : E, Tendsto (fun n ↦ weightedNoiseSum w d n ω) atTop (𝓝 s) := by
  let v : ℕ → Ω → ℝ := fun k ω ↦ max (μ[fun ω' ↦ ‖d k ω'‖ ^ 2 | ℱ k] ω) 0
  have hv_meas : ∀ k, StronglyMeasurable[ℱ k] (v k) := fun k ↦ by
    let : MeasurableSpace Ω := ℱ k
    exact (@stronglyMeasurable_condExp Ω ℝ (ℱ k) mΩ μ _ _ _).sup stronglyMeasurable_const
  have hv_nn : ∀ k ω, 0 ≤ v k ω := fun _ _ ↦ le_max_right _ _
  have hv_ae : ∀ k, v k =ᵐ[μ] μ[fun ω' ↦ ‖d k ω'‖ ^ 2 | ℱ k] := fun k ↦
    (condExp_nonneg (m := ℱ k) (ae_of_all _ fun ω' ↦ sq_nonneg ‖d k ω'‖)).mono
      fun _ hω ↦ max_eq_left hω
  let csum : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ Finset.range (k + 1), w j ω ^ 2 * v j ω
  have hcsum_meas : ∀ k, StronglyMeasurable[ℱ k] (csum k) := fun k ↦ by
    rw [show csum k = ∑ j ∈ Finset.range (k + 1), fun ω ↦ w j ω ^ 2 * v j ω by
      ext ω; simp only [csum, Finset.sum_apply]]
    refine Finset.stronglyMeasurable_sum _ fun j hj ↦ ?_
    have hjk := Finset.mem_range_succ_iff.mp hj
    exact (((hw j).pow 2).mono (ℱ.mono hjk)).mul ((hv_meas j).mono (ℱ.mono hjk))
  let F : ℕ → ℕ → Set Ω := fun K k ↦ {ω | csum k ω ≤ (K : ℝ)}
  have hF_meas : ∀ K k, MeasurableSet[ℱ k] (F K k) :=
    fun K k ↦ (hcsum_meas k).measurableSet_le stronglyMeasurable_const
  let wTilde : ℕ → ℕ → Ω → ℝ := fun K k ω ↦ (F K k).indicator (w k) ω
  have hwTilde_adp : ∀ K, StronglyAdapted ℱ (wTilde K) :=
    fun K k ↦ (hw k).indicator (hF_meas K k)
  have hK_conv : ∀ K : ℕ, ∀ᵐ ω ∂μ,
      ∃ s : E, Tendsto (fun n ↦ weightedNoiseSum (wTilde K) d n ω) atTop (𝓝 s) := fun K ↦ by
    let g : ℕ → Ω → ℝ := fun k ω ↦ (F K k).indicator (fun ω' ↦ w k ω' ^ 2 * v k ω') ω
    have hg_nn : ∀ k ω, 0 ≤ g k ω :=
      fun k ω ↦ Set.indicator_apply_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (hv_nn k ω)
    have hg_meas : ∀ k, StronglyMeasurable (g k) := fun k ↦
      ((((hw k).pow 2).mul (hv_meas k)).indicator (hF_meas K k)).mono (ℱ.le k)
    have hg_sum_le : ∀ N ω, ∑ k ∈ Finset.range N, g k ω ≤ (K : ℝ) := fun N ω ↦ by
      classical
      let S : Finset ℕ := (Finset.range N).filter fun k ↦ ω ∈ F K k
      rw [show ∑ k ∈ Finset.range N, g k ω = ∑ k ∈ S, w k ω ^ 2 * v k ω by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun k ↦ ω ∈ F K k),
          Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (Finset.mem_filter.mp hk).2 _,
          add_zero]
        exact Finset.sum_congr rfl fun k hk ↦ Set.indicator_of_mem (Finset.mem_filter.mp hk).2 _]
      rcases S.eq_empty_or_nonempty with hS0 | hSne
      · rw [hS0, Finset.sum_empty]; positivity
      · exact (Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_range_succ_iff.mpr (S.le_max' k hk))
          fun j _ _ ↦ mul_nonneg (sq_nonneg _) (hv_nn j ω)).trans
          (Finset.mem_filter.mp (S.max'_mem hSne)).2
    have hg_int : ∀ k, Integrable (g k) μ := fun k ↦
      Integrable.mono' (integrable_const (K : ℝ)) (hg_meas k).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn k ω)]
          exact (Finset.single_le_sum (fun j _ ↦ hg_nn j ω)
            (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (hg_sum_le (k + 1) ω))
    have h_lint_step : ∀ k,
        ∫⁻ ω, ENNReal.ofReal (wTilde K k ω ^ 2 * ‖d k ω‖ ^ 2) ∂μ ≤
          ENNReal.ofReal (∫ ω, g k ω ∂μ) := fun k ↦
      lintegral_stopped_weight_norm_sq_le hd_L2 hw hv_nn hv_ae (hF_meas K k) (hg_int k)
    have hwTilde_L2 : ∀ k, MemLp (fun ω ↦ wTilde K k ω • d k ω) 2 μ := fun k ↦ by
      have hmeas_wd : AEStronglyMeasurable (fun ω ↦ wTilde K k ω • d k ω) μ :=
        ((hwTilde_adp K k).mono (ℱ.le k)).aestronglyMeasurable.smul (hd_L2 k).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hmeas_wd]
      rw [show (fun ω ↦ ‖wTilde K k ω • d k ω‖ ^ 2) = fun ω ↦ wTilde K k ω ^ 2 * ‖d k ω‖ ^ 2 by
        ext ω; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]]
      refine ⟨(((hwTilde_adp K k).mono (ℱ.le k)).pow 2).aestronglyMeasurable.mul
        ((hd_L2 k).aestronglyMeasurable.norm.pow 2), ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact (h_lint_step k).trans_lt ENNReal.ofReal_lt_top
    have hσ_le : ∀ k, ∫ ω, wTilde K k ω ^ 2 * ‖d k ω‖ ^ 2 ∂μ ≤ ∫ ω, g k ω ∂μ := fun k ↦ by
      have hint_wk : Integrable (fun ω ↦ wTilde K k ω ^ 2 * ‖d k ω‖ ^ 2) μ :=
        (show (fun ω ↦ wTilde K k ω ^ 2 * ‖d k ω‖ ^ 2) = fun ω ↦ ‖wTilde K k ω • d k ω‖ ^ 2 by
          ext ω; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]) ▸
          (hwTilde_L2 k).integrable_norm_pow (by norm_num)
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (hg_nn k))).mp
        ((ofReal_integral_eq_lintegral_ofReal hint_wk
          (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_le (h_lint_step k))
    have hsum_g : Summable (fun k ↦ ∫ ω, g k ω ∂μ) := by
      refine summable_of_sum_range_le (c := (K : ℝ) * μ.real Set.univ)
        (fun k ↦ integral_nonneg (hg_nn k)) fun N ↦ ?_
      rw [← integral_finsetSum _ fun k _ ↦ hg_int k]
      exact (integral_mono (integrable_finsetSum _ fun k _ ↦ hg_int k) (integrable_const _)
        (hg_sum_le N)).trans_eq (by rw [integral_const, smul_eq_mul, mul_comm])
    have hsum_wk := Summable.of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) hσ_le hsum_g
    obtain ⟨S_K, _, _, hae_K⟩ :=
      hd.exists_memLp_two_and_ae_tendsto_weightedNoiseSum (hwTilde_adp K) hwTilde_L2 hsum_wk
    exact hae_K.mono fun ω hω ↦ ⟨S_K ω, hω⟩
  filter_upwards [ae_all_iff.mpr hK_conv, ae_all_iff.mpr hv_ae] with ω hω_conv hω_v hsum_ω
  have hsum_v : Summable (fun n ↦ w n ω ^ 2 * v n ω) := hsum_ω.congr fun n ↦ by rw [hω_v n]
  obtain ⟨K, hK⟩ := exists_nat_ge (∑' n, w n ω ^ 2 * v n ω)
  obtain ⟨s, hs⟩ := hω_conv K
  refine ⟨s, hs.congr fun n ↦ ?_⟩
  simp only [weightedNoiseSum_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    have hmem : ω ∈ F K k := (hsum_v.sum_le_tsum (Finset.range (k + 1))
      fun j _ ↦ mul_nonneg (sq_nonneg _) (hv_nn j ω)).trans hK
    simp only [wTilde, Set.indicator_of_mem hmem]

/-- Deterministic-weight specialization of
`MeasureTheory.IsMartingaleDifference.ae_exists_tendsto_weightedNoiseSum_on_event`: for any
deterministic sequence `a : ℕ → ℝ`, almost everywhere on
`Summable (fun n ↦ a n ^ 2 * μ[‖d n‖^2 | ℱ n] ω)`, `weightedNoiseSum (fun k _ ↦ a k) d · ω`
converges in `E`. -/
theorem IsMartingaleDifference.ae_exists_tendsto_deterministic_weightedNoiseSum_on_event
    {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ)
    (hd_L2 : ∀ n, MemLp (d n) 2 μ) (a : ℕ → ℝ) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ a n ^ 2 * μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω) →
      ∃ s : E, Tendsto (fun n ↦ weightedNoiseSum (fun k _ ↦ a k) d n ω) atTop (𝓝 s) :=
  hd.ae_exists_tendsto_weightedNoiseSum_on_event hd_L2 (fun _ ↦ stronglyMeasurable_const)

end NoiseConvergence

/-! ### Hilbert-space martingale strong law of large numbers -/

section StrongLaw

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- **Hilbert-space martingale strong law of large numbers (eventwise conditional-variance
form).** On a finite measure space, in any complete real inner product space `E`, if `d` is an
$L^2$ martingale-difference sequence and `b : ℕ → ℝ` is positive, nondecreasing, and diverges to
`+∞`, then almost everywhere on `Summable (fun n ↦ (1 / b n ^ 2) * μ[‖d n‖^2 | ℱ n] ω)`, one has
`(b n)⁻¹ • martingaleSum d n ω → 0` in `E`. -/
theorem IsMartingaleDifference.ae_tendsto_inv_smul_martingaleSum_zero_on_event
    {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ)
    (hd_L2 : ∀ n, MemLp (d n) 2 μ) {b : ℕ → ℝ}
    (hb_pos : ∀ n, 0 < b n) (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ (1 / b n ^ 2) * μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω) →
      Tendsto (fun n ↦ (b n)⁻¹ • martingaleSum d n ω) atTop (𝓝 0) := by
  filter_upwards [hd.ae_exists_tendsto_deterministic_weightedNoiseSum_on_event hd_L2
    (fun k ↦ (b k)⁻¹)] with ω hω hsum_ω
  obtain ⟨s, hs⟩ := hω (hsum_ω.congr fun n ↦ by rw [inv_pow, one_div])
  refine (Filter.tendsto_inv_smul_sum_kronecker (a := fun k ↦ (b k)⁻¹ • d k ω)
    hb_pos hb_mono hb_top (by simpa only [weightedNoiseSum_def] using hs)).congr fun n ↦ ?_
  rw [martingaleSum_def]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ smul_inv_smul₀ (hb_pos k).ne' (d k ω)

/-- **Hilbert-space martingale strong law of large numbers (polynomial `p > 1 / 2` scale).** Under
a uniform $L^2$ bound `∃ C, ∀ n, ∫ ω, ‖d n ω‖ ^ 2 ∂μ ≤ C`, for every `p > 1 / 2`,
`((n : ℝ) + 1) ^ (-p) • martingaleSum d n ω → 0` for `μ`-almost every `ω`. -/
theorem IsMartingaleDifference.ae_tendsto_rpow_neg_smul_martingaleSum_zero
    {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ n, MemLp (d n) 2 μ)
    (hbdd : ∃ C : ℝ, ∀ n, ∫ ω, ‖d n ω‖ ^ 2 ∂μ ≤ C) {p : ℝ} (hp : 1 / 2 < p) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) ^ (-p)) • martingaleSum d n ω) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbdd
  have hp_pos : 0 < p := by linarith
  have h2p : (1 : ℝ) < 2 * p := by linarith
  let b : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ p
  have hb_pos : ∀ n, 0 < b n := fun _ ↦ Real.rpow_pos_of_pos (by positivity) p
  have hb_mono : Monotone b := fun m n hmn ↦
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1) hp_pos.le
  have hb_top : Tendsto b atTop atTop :=
    (tendsto_rpow_atTop hp_pos).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hp_sum : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ (2 * p)) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr h2p)).congr
      fun _ ↦ by push_cast; rfl
  have hb_sq : ∀ n : ℕ, 1 / b n ^ 2 = 1 / ((n : ℝ) + 1) ^ (2 * p) := fun n ↦ by
    dsimp only [b]
    rw [← Real.rpow_natCast (((n : ℝ) + 1) ^ p) 2,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), mul_comm p]; norm_num
  let g : ℕ → Ω → ℝ := fun n ω ↦ (1 / b n ^ 2) * μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω
  have hg_int : ∀ n, Integrable (g n) μ := fun n ↦ integrable_condExp.const_mul (1 / b n ^ 2)
  have hg_nn : ∀ n, 0 ≤ᵐ[μ] g n := fun n ↦
    (condExp_nonneg (m := ℱ n) (ae_of_all _ fun ω' ↦ sq_nonneg ‖d n ω'‖)).mono
      fun _ hω ↦ mul_nonneg (by positivity) hω
  have hsum_int : Summable (fun n ↦ ∫ ω, g n ω ∂μ) :=
    Summable.of_nonneg_of_le (fun n ↦ integral_nonneg_of_ae (hg_nn n))
      (fun n ↦ by
        dsimp only [g]
        rw [integral_const_mul, integral_condExp (ℱ.le n), hb_sq n, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hC n) (by positivity))
      (hp_sum.mul_left C)
  filter_upwards [hd.ae_tendsto_inv_smul_martingaleSum_zero_on_event hd_L2 hb_pos hb_mono hb_top,
    ae_summable_of_nonneg_of_summable_integral hg_int hg_nn hsum_int] with ω hkr hsum_ω
  exact (hkr hsum_ω).congr fun n ↦ by dsimp only [b]; rw [Real.rpow_neg (by positivity)]

/-- Classical `(n + 1)⁻¹` Hilbert-space martingale strong law of large numbers (`p = 1`) under a
uniform second-moment bound `∃ C, ∀ n, ∫ ω, ‖d n ω‖ ^ 2 ∂μ ≤ C`. -/
theorem IsMartingaleDifference.ae_tendsto_inv_succ_smul_martingaleSum_zero
    {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ n, MemLp (d n) 2 μ)
    (hbdd : ∃ C : ℝ, ∀ n, ∫ ω, ‖d n ω‖ ^ 2 ∂μ ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • martingaleSum d n ω) atTop (𝓝 0) := by
  filter_upwards [hd.ae_tendsto_rpow_neg_smul_martingaleSum_zero hd_L2 hbdd
    (by norm_num : (1 / 2 : ℝ) < 1)] with ω hω
  exact hω.congr fun n ↦ by rw [Real.rpow_neg_one]

end StrongLaw

end MeasureTheory
