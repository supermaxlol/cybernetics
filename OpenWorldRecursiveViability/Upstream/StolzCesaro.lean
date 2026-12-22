/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Analysis/SpecificLimits/StolzCesaro.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Silverman–Toeplitz Summability, Stolz–Cesàro Theorems, and Multiplicative Limits

Triangular matrix summability transforms on real modules and real seminormed spaces, the
Silverman–Toeplitz characterization of regular summability matrices via uniform row `ℓ¹`-bounds,
weighted Riesz means, Kronecker's summation-by-parts lemma, vector-valued and order-theoretic
Stolz–Cesàro theorems in divergent-denominator (`· / ∞`) and vanishing-denominator (`0 / 0`)
regimes, Cauchy's multiplicative root-ratio and geometric-mean limit theorems, and sharpness
witnesses.

## Main declarations

* `Filter.toeplitzTransform`, `Filter.IsRegularMatrix`: triangular Toeplitz transform and Toeplitz
  regularity of `W : ℕ → ℕ → ℝ`.
* `Filter.tendsto_toeplitzTransform_zero_of_row_l1_le`,
  `Filter.IsRegularMatrix.tendsto_toeplitzTransform`, `Filter.isRegularMatrix_iff_forall_tendsto`:
  the Silverman–Toeplitz theorem and its necessary and sufficient characterization.
* `Filter.rieszKernel`, `Filter.rieszMean`, `Filter.isRegularMatrix_rieszKernel`,
  `Filter.Tendsto.rieszMean`, `Filter.tendsto_inv_smul_sum_kronecker`: weighted Riesz summability
  means and Kronecker's lemma in real seminormed spaces.
* `Filter.tendsto_stolz_cesaro_atTop`, `Filter.stolz_cesaro_liminf_limsup_bounds`,
  `Filter.tendsto_stolz_cesaro_zero`: vector-valued Stolz–Cesàro theorems and `liminf`/`limsup`
  oscillation bounds.
* `Real.tendsto_rpow_inv_of_tendsto_div`, `Real.tendsto_rpow_inv_atTop_of_tendsto_div_atTop`,
  `Real.tendsto_geomMean_of_tendsto`: Cauchy's root-ratio and geometric Cesàro mean theorems.
* `Filter.cesaroKernel`, `Filter.isRegularMatrix_cesaroKernel`, `Filter.not_isRegularMatrix_zero`,
  `Filter.exists_isRegularMatrix_and_not_isRegularMatrix`,
  `Filter.exists_not_tendsto_and_tendsto_cesaroKernel`,
  `Real.exists_tendsto_rpow_inv_and_not_tendsto_div`: non-vacuity and converse-sharpness witnesses.
-/

public section

open Filter Finset Topology
open scoped BoundedContinuousFunction

namespace Filter

/-! ### Triangular Toeplitz transforms and regular summability kernels -/

section ToeplitzMonoid

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The triangular Toeplitz transform `(T_W u)_n = ∑ k ∈ Finset.range n, W n k • u k` associated
to a real weight kernel `W : ℕ → ℕ → ℝ` and a sequence `u : ℕ → E` in a real module `E`. -/
def toeplitzTransform (W : ℕ → ℕ → ℝ) (u : ℕ → E) (n : ℕ) : E := ∑ k ∈ Finset.range n, W n k • u k

/-- Explicit formula for `Filter.toeplitzTransform` at index `n`. -/
theorem toeplitzTransform_def (W : ℕ → ℕ → ℝ) (u : ℕ → E) (n : ℕ) :
    toeplitzTransform W u n = ∑ k ∈ Finset.range n, W n k • u k := by rfl

/-- At `n = 0`, the triangular Toeplitz transform vanishes. -/
@[simp, grind =] theorem toeplitzTransform_zero (W : ℕ → ℕ → ℝ) (u : ℕ → E) :
    toeplitzTransform W u 0 = 0 := by simp [toeplitzTransform]

/-- The identically zero kernel produces the zero Toeplitz transform. -/
@[simp, grind =] theorem zero_toeplitzTransform (u : ℕ → E) (n : ℕ) :
    toeplitzTransform 0 u n = 0 := by simp [toeplitzTransform]

/-- The Toeplitz transform of the zero sequence vanishes identically. -/
@[simp, grind =] theorem toeplitzTransform_zero_right (W : ℕ → ℕ → ℝ) (n : ℕ) :
    toeplitzTransform W (0 : ℕ → E) n = 0 := by simp [toeplitzTransform]

/-- Step decomposition of `Filter.toeplitzTransform` at index `n + 1`. -/
theorem toeplitzTransform_succ (W : ℕ → ℕ → ℝ) (u : ℕ → E) (n : ℕ) :
    toeplitzTransform W u (n + 1) =
      ∑ k ∈ Finset.range n, W (n + 1) k • u k + W (n + 1) n • u n :=
  sum_range_succ (fun k ↦ W (n + 1) k • u k) n

/-- Additivity of `Filter.toeplitzTransform` in the sequence argument. -/
theorem toeplitzTransform_add (W : ℕ → ℕ → ℝ) (u v : ℕ → E) (n : ℕ) :
    toeplitzTransform W (u + v) n = toeplitzTransform W u n + toeplitzTransform W v n := by
  simp [toeplitzTransform, smul_add, sum_add_distrib]

/-- Real scalar homogeneity of `Filter.toeplitzTransform` in the sequence argument. -/
theorem toeplitzTransform_smul (W : ℕ → ℕ → ℝ) (c : ℝ) (u : ℕ → E) (n : ℕ) :
    toeplitzTransform W (c • u) n = c • toeplitzTransform W u n := by
  simp only [toeplitzTransform, Pi.smul_apply, smul_sum]
  exact sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- On a constant sequence, `Filter.toeplitzTransform` scales by the `n`-th row sum of `W`. -/
theorem toeplitzTransform_const (W : ℕ → ℕ → ℝ) (x : E) (n : ℕ) :
    toeplitzTransform W (fun _ ↦ x) n = (∑ k ∈ Finset.range n, W n k) • x :=
  (sum_smul (s := Finset.range n) (f := W n) (x := x)).symm

end ToeplitzMonoid

section ToeplitzGroup

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Subtraction compatibility of `Filter.toeplitzTransform` in a real module with negation. -/
theorem toeplitzTransform_sub (W : ℕ → ℕ → ℝ) (u v : ℕ → E) (n : ℕ) :
    toeplitzTransform W (u - v) n = toeplitzTransform W u n - toeplitzTransform W v n := by
  simp [toeplitzTransform, smul_sub, sum_sub_distrib]

end ToeplitzGroup

/-- A real triangular weight kernel `W : ℕ → ℕ → ℝ` is *Toeplitz regular* if its finite row
`ℓ¹`-norms `∑ k ∈ Finset.range n, |W n k|` are uniformly bounded, each column `n ↦ W n k` tends to
`0`, and the row sums `∑ k ∈ Finset.range n, W n k` tend to `1` as `n → ∞`. -/
class IsRegularMatrix (W : ℕ → ℕ → ℝ) : Prop where
  /-- Uniform boundedness of finite row `ℓ¹`-norms across all `n : ℕ`. -/
  exists_row_l1_le : ∃ M : ℝ, ∀ n : ℕ, ∑ k ∈ Finset.range n, |W n k| ≤ M
  /-- Each fixed column `n ↦ W n k` converges to `0` as `n → ∞`. -/
  tendsto_col_zero : ∀ k : ℕ, Tendsto (fun n ↦ W n k) atTop (𝓝 0)
  /-- The `n`-th triangular row sum converges to `1` as `n → ∞`. -/
  tendsto_row_sum_one : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, W n k) atTop (𝓝 1)

/-- Simp characterization of `Filter.IsRegularMatrix` in terms of its three defining conditions. -/
@[simp, grind =] theorem isRegularMatrix_iff {W : ℕ → ℕ → ℝ} :
    IsRegularMatrix W ↔
      (∃ M : ℝ, ∀ n : ℕ, ∑ k ∈ Finset.range n, |W n k| ≤ M) ∧
        (∀ k : ℕ, Tendsto (fun n ↦ W n k) atTop (𝓝 0)) ∧
          Tendsto (fun n ↦ ∑ k ∈ Finset.range n, W n k) atTop (𝓝 1) :=
  ⟨fun h ↦ ⟨h.exists_row_l1_le, h.tendsto_col_zero, h.tendsto_row_sum_one⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-! ### The Silverman–Toeplitz theorem -/

section SilvermanToeplitzVector

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Silverman–Toeplitz theorem (null preservation).** If the finite row `ℓ¹`-norms of
`W : ℕ → ℕ → ℝ` are uniformly bounded and every column of `W` tends to `0`, then
`Filter.toeplitzTransform W` maps every null sequence in a real seminormed space `E` to a null
sequence. -/
theorem tendsto_toeplitzTransform_zero_of_row_l1_le {W : ℕ → ℕ → ℝ} {u : ℕ → E}
    (hrow : ∃ M : ℝ, ∀ n : ℕ, ∑ k ∈ Finset.range n, |W n k| ≤ M)
    (hcol : ∀ k : ℕ, Tendsto (fun n ↦ W n k) atTop (𝓝 0))
    (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (toeplitzTransform W u) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hrow
  have hM_nonneg : 0 ≤ M := by simpa using hM 0
  set M' : ℝ := M + 1
  have hM'_pos : 0 < M' := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hu (ε / (2 * M')) (by positivity)
  have hhead : Tendsto (fun n ↦ ∑ k ∈ Finset.range K, |W n k| * ‖u k‖) atTop (𝓝 0) := by
    have hs := tendsto_finsetSum (Finset.range K) fun k (_ : k ∈ Finset.range K) ↦
      (hcol k).abs.mul_const ‖u k‖
    simpa only [abs_zero, zero_mul, sum_const_zero] using hs
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hhead (ε / 2) (half_pos hε)
  refine ⟨max N₁ K, fun n hn ↦ ?_⟩
  have hnK : K ≤ n := le_of_max_le_right hn
  have hhead_lt : ∑ k ∈ Finset.range K, |W n k| * ‖u k‖ < ε / 2 := by
    have hnn : 0 ≤ ∑ k ∈ Finset.range K, |W n k| * ‖u k‖ :=
      sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hN₁ n (le_of_max_le_left hn)
  have htail_le : ∑ k ∈ Finset.Ico K n, |W n k| * ‖u k‖ ≤ ε / 2 := by
    calc ∑ k ∈ Finset.Ico K n, |W n k| * ‖u k‖
        ≤ ∑ k ∈ Finset.Ico K n, |W n k| * (ε / (2 * M')) :=
          sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
            ((lt_of_eq_of_lt (dist_zero_right (u k)).symm (hK k (mem_Ico.mp hk).1)).le)
            (abs_nonneg _)
      _ = (∑ k ∈ Finset.Ico K n, |W n k|) * (ε / (2 * M')) := (sum_mul _ _ _).symm
      _ ≤ (∑ k ∈ Finset.range n, |W n k|) * (ε / (2 * M')) :=
          mul_le_mul_of_nonneg_right
            (sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ mem_range.mpr (mem_Ico.mp hk).2) fun _ _ _ ↦ abs_nonneg _)
            (by positivity)
      _ ≤ M' * (ε / (2 * M')) :=
          mul_le_mul_of_nonneg_right ((hM n).trans (by dsimp only [M']; linarith)) (by positivity)
      _ = ε / 2 := by field_simp [hM'_pos.ne']
  rw [dist_zero_right]
  calc ‖toeplitzTransform W u n‖
      ≤ ∑ k ∈ Finset.range n, ‖W n k • u k‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range n, |W n k| * ‖u k‖ :=
        sum_congr rfl fun _ _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ = ∑ k ∈ Finset.range K, |W n k| * ‖u k‖ + ∑ k ∈ Finset.Ico K n, |W n k| * ‖u k‖ :=
        (sum_range_add_sum_Ico (fun k ↦ |W n k| * ‖u k‖) hnK).symm
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hhead_lt htail_le
    _ = ε := add_halves ε

/-- **Silverman–Toeplitz theorem (vector-valued sufficiency).** If `W : ℕ → ℕ → ℝ` is Toeplitz
regular, then `Filter.toeplitzTransform W` preserves convergence and limits for all convergent
sequences in any real seminormed space `E`. -/
theorem IsRegularMatrix.tendsto_toeplitzTransform {W : ℕ → ℕ → ℝ} [hW : IsRegularMatrix W]
    {u : ℕ → E} {l : E} (hu : Tendsto u atTop (𝓝 l)) :
    Tendsto (toeplitzTransform W u) atTop (𝓝 l) := by
  have hu0 : Tendsto (fun k ↦ u k - l) atTop (𝓝 0) := by
    have hsub := hu.sub (tendsto_const_nhds (x := l))
    rwa [sub_self] at hsub
  have hnull : Tendsto (toeplitzTransform W (u - fun _ ↦ l)) atTop (𝓝 0) :=
    tendsto_toeplitzTransform_zero_of_row_l1_le hW.exists_row_l1_le hW.tendsto_col_zero hu0
  have hconst : Tendsto (toeplitzTransform W (fun _ ↦ l)) atTop (𝓝 l) := by
    have hsmul : Tendsto (fun n ↦ (∑ k ∈ Finset.range n, W n k) • l) atTop (𝓝 l) := by
      simpa [one_smul] using hW.tendsto_row_sum_one.smul_const l
    exact hsmul.congr fun n ↦ (toeplitzTransform_const W l n).symm
  have hsum := hnull.add hconst
  rw [zero_add] at hsum
  exact hsum.congr fun n ↦ by rw [toeplitzTransform_sub, sub_add_cancel]

end SilvermanToeplitzVector

/-- Uniform row `ℓ¹`-boundedness of a kernel preserving null real sequences, deduced via the Baire
category theorem on the complete metric space `c₀(ℕ, ℝ) ⊆ ℕ →ᵇ ℝ`. -/
private lemma exists_row_l1_le_of_forall_tendsto_zero {W : ℕ → ℕ → ℝ}
    (h : ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) → Tendsto (toeplitzTransform W u) atTop (𝓝 0)) :
    ∃ M : ℝ, ∀ n : ℕ, ∑ k ∈ Finset.range n, |W n k| ≤ M := by
  let S : Set (ℕ →ᵇ ℝ) := {u : ℕ →ᵇ ℝ | Tendsto (fun k ↦ u k) atTop (𝓝 0)}
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro u hu
    rw [Metric.mem_closure_iff] at hu
    change Tendsto (fun k ↦ u k) atTop (𝓝 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨v, hv, huv⟩ := hu (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv (ε / 2) (half_pos hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    have h1 : ‖u k - v k‖ ≤ ‖u - v‖ := BoundedContinuousFunction.norm_coe_le_norm (u - v) k
    have h2 : ‖u - v‖ < ε / 2 := by simpa [dist_eq_norm] using huv
    have h3 : ‖v k‖ < ε / 2 := by simpa [dist_eq_norm] using hN k hk
    rw [dist_zero_right]
    calc ‖u k‖ = ‖(u k - v k) + v k‖ := by ring_nf
      _ ≤ ‖u k - v k‖ + ‖v k‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (h1.trans_lt h2) h3
      _ = ε := add_halves ε
  have : CompleteSpace S := @IsClosed.completeSpace_coe _ _ _ _ hS_closed
  have : Nonempty S := ⟨⟨0, tendsto_const_nhds⟩⟩
  let F : ℕ → Set S := fun m ↦
    ⋂ n : ℕ, {u : S | |∑ k ∈ Finset.range n, W n k * u.1 k| ≤ (m : ℝ)}
  have hF_closed : ∀ m : ℕ, IsClosed (F m) := fun m ↦ isClosed_iInter fun n ↦ isClosed_le
    (by
      have hc : Continuous fun u : S ↦ ∑ k ∈ Finset.range n,
          W n k * (BoundedContinuousFunction.evalCLM ℝ k u.1) := by fun_prop
      exact hc.abs)
    continuous_const
  have hF_cover : ⋃ m : ℕ, F m = Set.univ := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, F, Set.mem_iInter, Set.mem_ofPred_eq]
    have ht : Tendsto (fun n ↦ |∑ k ∈ Finset.range n, W n k * u.1 k|) atTop (𝓝 0) := by
      simpa only [toeplitzTransform, smul_eq_mul, abs_zero] using (h (fun k ↦ u.1 k) u.2).abs
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
    obtain ⟨m, hm⟩ := exists_nat_ge (1 + ∑ i ∈ Finset.range N,
      |∑ k ∈ Finset.range i, W i k * u.1 k|)
    refine ⟨m, fun n ↦ le_trans ?_ hm⟩
    by_cases hn : n < N
    · linarith [single_le_sum (fun i _ ↦ abs_nonneg (∑ k ∈ Finset.range i, W i k * u.1 k))
        (mem_range.mpr hn)]
    · have hlt : |∑ k ∈ Finset.range n, W n k * u.1 k| < 1 := by
        simpa [Real.dist_eq, abs_of_nonneg (abs_nonneg _)] using hN n (not_lt.mp hn)
      linarith [sum_nonneg fun i (_ : i ∈ Finset.range N) ↦
        abs_nonneg (∑ k ∈ Finset.range i, W i k * u.1 k)]
  obtain ⟨m₀, u₀, hu₀⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cover
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu₀)
  set δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  refine ⟨2 * (m₀ : ℝ) / δ, fun n ↦ ?_⟩
  let f : ℕ → ℝ := fun k ↦ if k < n then (if 0 ≤ W n k then 1 else -1) else 0
  have hf_bound : ∀ k, ‖f k‖ ≤ 1 := fun k ↦ by dsimp only [f]; split_ifs <;> norm_num
  let v_bcf : ℕ →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup f continuous_of_discreteTopology 1 hf_bound
  have hv_apply : ∀ k, v_bcf k = f k := fun _ ↦ rfl
  have hv_norm : ‖v_bcf‖ ≤ 1 :=
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le continuous_of_discreteTopology
      zero_le_one hf_bound
  have hv_null : Tendsto (fun k ↦ v_bcf k) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    rw [hv_apply]; simp [f, not_lt.mpr hk]
  let w : S := ⟨u₀.1 + δ • v_bcf, by simpa [S] using u₀.2.add (hv_null.const_smul δ)⟩
  have hw_ball : w ∈ Metric.ball u₀ r := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hδ_pos]
    have hle := mul_le_mul_of_nonneg_left hv_norm hδ_pos.le
    dsimp only [δ] at hle ⊢; linarith
  have hw_Fm : |∑ k ∈ Finset.range n, W n k * (u₀.1 k + δ * f k)| ≤ m₀ := by
    have hmem : |∑ k ∈ Finset.range n, W n k * w.1 k| ≤ m₀ :=
      Set.mem_iInter.mp (hr_sub hw_ball) n
    have hw_apply : w.1 = fun k ↦ u₀.1 k + δ * f k := rfl
    rwa [hw_apply] at hmem
  have hu₀_Fm : |∑ k ∈ Finset.range n, W n k * u₀.1 k| ≤ m₀ :=
    Set.mem_iInter.mp (interior_subset hu₀) n
  have hsign : ∑ k ∈ Finset.range n, W n k * f k = ∑ k ∈ Finset.range n, |W n k| := by
    refine sum_congr rfl fun k hk ↦ ?_
    simp only [f, mem_range.mp hk, ↓reduceIte]
    split_ifs with hw
    · simp [abs_of_nonneg hw]
    · rw [abs_of_neg (not_le.mp hw)]; ring
  have hlin : δ * ∑ k ∈ Finset.range n, |W n k| =
      (∑ k ∈ Finset.range n, W n k * (u₀.1 k + δ * f k)) -
        ∑ k ∈ Finset.range n, W n k * u₀.1 k := by
    rw [← hsign, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hprod : δ * ∑ k ∈ Finset.range n, |W n k| ≤ 2 * (m₀ : ℝ) := by
    have habs := (le_abs_self _).trans ((congrArg abs hlin).le.trans (abs_sub _ _))
    linarith
  exact (le_div_iff₀ hδ_pos).mpr (by linarith)

/-- **Silverman–Toeplitz characterization.** A real weight kernel `W : ℕ → ℕ → ℝ` is Toeplitz
regular if and only if `Filter.toeplitzTransform W` preserves limits of all convergent real
sequences. -/
theorem isRegularMatrix_iff_forall_tendsto {W : ℕ → ℕ → ℝ} :
    IsRegularMatrix W ↔
      ∀ (u : ℕ → ℝ) (l : ℝ), Tendsto u atTop (𝓝 l) →
        Tendsto (toeplitzTransform W u) atTop (𝓝 l) := by
  refine ⟨fun _ _ _ hu ↦ IsRegularMatrix.tendsto_toeplitzTransform hu, fun h ↦ ?_⟩
  refine ⟨exists_row_l1_le_of_forall_tendsto_zero fun u hu ↦ h u 0 hu, fun k₀ ↦ ?_, ?_⟩
  · let e : ℕ → ℝ := fun k ↦ if k = k₀ then 1 else 0
    have he : Tendsto e atTop (𝓝 0) :=
      tendsto_const_nhds.congr' ((eventually_gt_atTop k₀).mono fun k hk ↦ by simp [e, hk.ne'])
    exact (h e 0 he).congr' ((eventually_gt_atTop k₀).mono fun n hn ↦ by
      simp [toeplitzTransform, e, mem_range.mpr hn])
  · exact (h (fun _ ↦ (1 : ℝ)) 1 tendsto_const_nhds).congr fun n ↦ by simp [toeplitzTransform_const]

/-! ### Weighted Riesz means and Kronecker's lemma -/

/-- The weighted Riesz summability kernel `R_{n,k} = (∑ j ∈ Finset.range n, w j)⁻¹ * w k`
associated to a sequence of real weights `w : ℕ → ℝ` (equal to `0` whenever the `n`-th partial
weight sum vanishes). -/
noncomputable def rieszKernel (w : ℕ → ℝ) (n k : ℕ) : ℝ := (∑ j ∈ Finset.range n, w j)⁻¹ * w k

/-- Explicit formula for `Filter.rieszKernel`. -/
theorem rieszKernel_def (w : ℕ → ℝ) (n k : ℕ) :
    rieszKernel w n k = (∑ j ∈ Finset.range n, w j)⁻¹ * w k := by rfl

/-- At `n = 0`, the Riesz kernel vanishes identically. -/
@[simp, grind =] theorem rieszKernel_zero (w : ℕ → ℝ) (k : ℕ) : rieszKernel w 0 k = 0 := by
  simp [rieszKernel]

section RieszMonoid

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The `n`-th weighted Riesz mean `(∑ j ∈ Finset.range n, w j)⁻¹ • ∑ k ∈ Finset.range n, w k • u k`
of a sequence `u : ℕ → E` in a real module `E` (equal to `0` when the partial weight sum
vanishes). -/
noncomputable def rieszMean (w : ℕ → ℝ) (u : ℕ → E) (n : ℕ) : E :=
  (∑ j ∈ Finset.range n, w j)⁻¹ • ∑ k ∈ Finset.range n, w k • u k

/-- Explicit formula for `Filter.rieszMean`. -/
theorem rieszMean_def (w : ℕ → ℝ) (u : ℕ → E) (n : ℕ) :
    rieszMean w u n = (∑ j ∈ Finset.range n, w j)⁻¹ • ∑ k ∈ Finset.range n, w k • u k := by rfl

/-- At `n = 0`, the weighted Riesz mean vanishes. -/
@[simp, grind =] theorem rieszMean_zero (w : ℕ → ℝ) (u : ℕ → E) : rieszMean w u 0 = 0 := by
  simp [rieszMean]

/-- `Filter.rieszMean w` coincides pointwise with the Toeplitz transform associated to
`Filter.rieszKernel w`. -/
theorem rieszMean_eq_toeplitzTransform (w : ℕ → ℝ) (u : ℕ → E) (n : ℕ) :
    rieszMean w u n = toeplitzTransform (rieszKernel w) u n := by
  simp only [rieszMean, toeplitzTransform, rieszKernel, smul_sum, mul_smul]

end RieszMonoid

/-- For a nonnegative weight sequence `w : ℕ → ℝ` whose partial sums diverge to `+∞`,
`Filter.rieszKernel w` is Toeplitz regular. -/
theorem isRegularMatrix_rieszKernel {w : ℕ → ℝ} (hw : ∀ k : ℕ, 0 ≤ w k)
    (hsum : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, w k) atTop atTop) :
    IsRegularMatrix (rieszKernel w) := by
  refine ⟨⟨1, fun n ↦ ?_⟩, fun k ↦ ?_, ?_⟩
  · set S : ℝ := ∑ j ∈ Finset.range n, w j
    rcases (sum_nonneg fun j (_ : j ∈ Finset.range n) ↦ hw j).eq_or_lt with h0 | hpos
    · have hS0 : ∑ j ∈ Finset.range n, w j = 0 := h0.symm
      simp [rieszKernel, hS0]
    · have heq : ∑ k ∈ Finset.range n, |rieszKernel w n k| = 1 := by
        calc ∑ k ∈ Finset.range n, |rieszKernel w n k|
            = ∑ k ∈ Finset.range n, S⁻¹ * w k :=
              sum_congr rfl fun k _ ↦ abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hpos.le) (hw k))
          _ = S⁻¹ * S := (mul_sum (Finset.range n) w S⁻¹).symm
          _ = 1 := inv_mul_cancel₀ hpos.ne'
      exact heq.le
  · simpa [rieszKernel] using hsum.inv_tendsto_atTop.mul_const (w k)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsum.eventually_gt_atTop 0] with n hn
    simp_rw [rieszKernel_def]
    rw [← mul_sum, inv_mul_cancel₀ hn.ne']

section RieszAndKronecker

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convergence of weighted Riesz means: if `w : ℕ → ℝ` is nonnegative with partial sums diverging
to `+∞`, then `Filter.rieszMean w u` converges to `l` whenever `u` converges to `l` in a real
seminormed space `E`. -/
theorem Tendsto.rieszMean {w : ℕ → ℝ} {u : ℕ → E} {l : E}
    (hu : Tendsto u atTop (𝓝 l)) (hw : ∀ k : ℕ, 0 ≤ w k)
    (hsum : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, w k) atTop atTop) :
    Tendsto (Filter.rieszMean w u) atTop (𝓝 l) := by
  have : IsRegularMatrix (rieszKernel w) := isRegularMatrix_rieszKernel hw hsum
  exact (IsRegularMatrix.tendsto_toeplitzTransform (W := rieszKernel w) hu).congr
    fun n ↦ (rieszMean_eq_toeplitzTransform w u n).symm

/-- **Kronecker's lemma.** Let `b : ℕ → ℝ` be positive, nondecreasing, and diverging to `+∞`, and
let `a : ℕ → E` be a sequence in a real seminormed space `E` whose partial sums
`∑ k ∈ Finset.range n, a k` converge to `S : E`. Then `(b n)⁻¹ • ∑ k ∈ Finset.range n, b k • a k`
converges to `0` as `n → ∞`. -/
theorem tendsto_inv_smul_sum_kronecker {b : ℕ → ℝ} {a : ℕ → E} {S : E}
    (hb_pos : ∀ k : ℕ, 0 < b k) (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (ha : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a k) atTop (𝓝 S)) :
    Tendsto (fun n ↦ (b n)⁻¹ • ∑ k ∈ Finset.range n, b k • a k) atTop (𝓝 0) := by
  set s : ℕ → E := fun n ↦ ∑ k ∈ Finset.range n, a k
  have habp : ∀ n : ℕ, ∑ k ∈ Finset.range n, b k • a k =
      b n • s n - ∑ k ∈ Finset.range n, (b (k + 1) - b k) • s (k + 1) := by
    intro n
    induction n with
    | zero => simp [s]
    | succ n ih =>
      have hstep : s (n + 1) - s n = a n := by simp [s, sum_range_succ]
      rw [sum_range_succ, sum_range_succ, ih, ← hstep, smul_sub, sub_smul]
      abel
  set w : ℕ → ℝ := fun k ↦ b (k + 1) - b k
  have hw_nonneg : ∀ k : ℕ, 0 ≤ w k := fun k ↦ sub_nonneg.mpr (hb_mono (Nat.le_succ k))
  have hw_sum_eq : ∀ n : ℕ, ∑ k ∈ Finset.range n, w k = b n - b 0 := fun n ↦ sum_range_sub b n
  have hw_sum : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, w k) atTop atTop := by
    simp_rw [hw_sum_eq, sub_eq_add_neg]; exact hb_top.atTop_add tendsto_const_nhds
  have hriesz : Tendsto (Filter.rieszMean w (fun k ↦ s (k + 1))) atTop (𝓝 S) :=
    ((tendsto_add_atTop_iff_nat 1).mpr ha).rieszMean hw_nonneg hw_sum
  have hb_ne : ∀ n : ℕ, b n ≠ 0 := fun n ↦ (hb_pos n).ne'
  have hratio : Tendsto (fun n ↦ (b n - b 0) * (b n)⁻¹) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n ↦ 1 - b 0 * (b n)⁻¹) atTop (𝓝 (1 - b 0 * 0)) :=
      tendsto_const_nhds.sub (hb_top.inv_tendsto_atTop.const_mul (b 0))
    rw [mul_zero, sub_zero] at h0
    exact h0.congr fun n ↦ by rw [sub_mul, mul_inv_cancel₀ (hb_ne n)]
  have hlim : Tendsto
      (fun n ↦ s n - ((b n - b 0) * (b n)⁻¹) • Filter.rieszMean w (fun k ↦ s (k + 1)) n)
      atTop (𝓝 0) := by simpa [one_smul, sub_self] using ha.sub (hratio.smul hriesz)
  refine hlim.congr' ?_
  filter_upwards [hw_sum.eventually_gt_atTop 0] with n hn
  have hbn0 : b n - b 0 ≠ 0 := by rw [hw_sum_eq n] at hn; exact hn.ne'
  rw [habp n, smul_sub, inv_smul_smul₀ (hb_ne n)]
  congr 1
  simp only [rieszMean_def, hw_sum_eq n, smul_smul]
  congr 1
  rw [mul_right_comm, mul_inv_cancel₀ hbn0, one_mul]

end RieszAndKronecker

/-! ### Stolz–Cesàro theorems and two-sided oscillation bounds -/

section StolzCesaroVector

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Stolz–Cesàro theorem (`· / ∞` vector-valued form).** Let `b : ℕ → ℝ` be strictly increasing
with `b n → +∞`, and let `a : ℕ → E` take values in a real seminormed space `E`. If
`(b (n + 1) - b n)⁻¹ • (a (n + 1) - a n) → l`, then `(b n)⁻¹ • a n → l` as `n → ∞`. -/
theorem tendsto_stolz_cesaro_atTop {b : ℕ → ℝ} {a : ℕ → E} {l : E}
    (hb_mono : StrictMono b) (hb_top : Tendsto b atTop atTop)
    (hab : Tendsto (fun n ↦ (b (n + 1) - b n)⁻¹ • (a (n + 1) - a n)) atTop (𝓝 l)) :
    Tendsto (fun n ↦ (b n)⁻¹ • a n) atTop (𝓝 l) := by
  set w : ℕ → ℝ := fun k ↦ b (k + 1) - b k
  set u : ℕ → E := fun k ↦ (b (k + 1) - b k)⁻¹ • (a (k + 1) - a k)
  have hw_pos : ∀ k : ℕ, 0 < w k := fun k ↦ sub_pos.mpr (hb_mono (Nat.lt_succ_self k))
  have hw_sum_eq : ∀ n : ℕ, ∑ k ∈ Finset.range n, w k = b n - b 0 := fun n ↦ sum_range_sub b n
  have hw_sum : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, w k) atTop atTop := by
    simp_rw [hw_sum_eq, sub_eq_add_neg]; exact hb_top.atTop_add tendsto_const_nhds
  have hwu_sum : ∀ n : ℕ, ∑ k ∈ Finset.range n, w k • u k = a n - a 0 := fun n ↦ by
    simp_rw [show ∀ k, w k • u k = a (k + 1) - a k from
      fun k ↦ smul_inv_smul₀ (hw_pos k).ne' (a (k + 1) - a k)]
    exact sum_range_sub a n
  have hriesz : Tendsto (fun n ↦ (b n - b 0)⁻¹ • (a n - a 0)) atTop (𝓝 l) :=
    (hab.rieszMean (fun k ↦ (hw_pos k).le) hw_sum).congr fun n ↦ by
      rw [rieszMean_def, hw_sum_eq, hwu_sum]
  have ha0 : Tendsto (fun n ↦ (b n)⁻¹ • a 0) atTop (𝓝 0) := by
    simpa using hb_top.inv_tendsto_atTop.smul_const (a 0)
  have hratio : Tendsto (fun n ↦ (b n - b 0) * (b n)⁻¹) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n ↦ 1 - b 0 * (b n)⁻¹) atTop (𝓝 (1 - b 0 * 0)) :=
      tendsto_const_nhds.sub (hb_top.inv_tendsto_atTop.const_mul (b 0))
    rw [mul_zero, sub_zero] at h0
    refine h0.congr' ?_
    filter_upwards [hb_top.eventually_gt_atTop 0] with n hn
    rw [sub_mul, mul_inv_cancel₀ hn.ne']
  have hcomb : Tendsto
      (fun n ↦ (b n)⁻¹ • a 0 + ((b n - b 0) * (b n)⁻¹) • ((b n - b 0)⁻¹ • (a n - a 0)))
      atTop (𝓝 l) := by simpa [one_smul] using ha0.add (hratio.smul hriesz)
  refine hcomb.congr' ?_
  filter_upwards [hw_sum.eventually_gt_atTop 0] with n hbn0
  have hbn0' : b n - b 0 ≠ 0 := by rw [hw_sum_eq n] at hbn0; exact hbn0.ne'
  rw [smul_smul, mul_right_comm, mul_inv_cancel₀ hbn0', one_mul, smul_sub, add_sub_cancel]

/-- **Stolz–Cesàro theorem (`0 / 0` vector-valued form).** Let `b : ℕ → ℝ` be strictly decreasing
with `b n → 0`, and let `a : ℕ → E` satisfy `a n → 0` in a real seminormed space `E`. Then
`0 < b n` for every `n : ℕ`, and if `(b n - b (n + 1))⁻¹ • (a n - a (n + 1)) → l`, then
`(b n)⁻¹ • a n → l` as `n → ∞`. -/
theorem tendsto_stolz_cesaro_zero {b : ℕ → ℝ} {a : ℕ → E} {l : E}
    (hb_anti : StrictAnti b) (hb_zero : Tendsto b atTop (𝓝 0))
    (ha_zero : Tendsto a atTop (𝓝 0))
    (hab : Tendsto (fun n ↦ (b n - b (n + 1))⁻¹ • (a n - a (n + 1))) atTop (𝓝 l)) :
    (∀ n : ℕ, 0 < b n) ∧ Tendsto (fun n ↦ (b n)⁻¹ • a n) atTop (𝓝 l) := by
  have hb_nonneg : ∀ m : ℕ, 0 ≤ b m := fun m ↦ by
    by_contra hm
    push Not at hm
    linarith [le_of_tendsto hb_zero ((eventually_ge_atTop m).mono fun _ hkm ↦ hb_anti.antitone hkm)]
  have hb_pos : ∀ n : ℕ, 0 < b n := fun n ↦
    (hb_nonneg (n + 1)).trans_lt (hb_anti (Nat.lt_succ_self n))
  refine ⟨hb_pos, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hab (ε / 2) (half_pos hε)
  have hstep : ∀ k ≥ N,
      ‖(a k - a (k + 1)) - (b k - b (k + 1)) • l‖ ≤ (ε / 2) * (b k - b (k + 1)) := fun k hk ↦ by
    have hbk : 0 < b k - b (k + 1) := sub_pos.mpr (hb_anti (Nat.lt_succ_self k))
    have hlt : ‖(b k - b (k + 1))⁻¹ • (a k - a (k + 1)) - l‖ < ε / 2 := by
      simpa [dist_eq_norm] using hN k hk
    have hid : (b k - b (k + 1)) • ((b k - b (k + 1))⁻¹ • (a k - a (k + 1)) - l) =
        (a k - a (k + 1)) - (b k - b (k + 1)) • l := by
      rw [smul_sub, smul_inv_smul₀ hbk.ne']
    rw [← hid, norm_smul, Real.norm_eq_abs, abs_of_pos hbk, mul_comm]
    exact mul_le_mul_of_nonneg_right hlt.le hbk.le
  refine ⟨N, fun n hn ↦ ?_⟩
  have htel : ∀ d : ℕ,
      ‖(a n - a (n + d)) - (b n - b (n + d)) • l‖ ≤ (ε / 2) * (b n - b (n + d)) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]
      have hsplit : (a n - a (n + d + 1)) - (b n - b (n + d + 1)) • l =
          ((a n - a (n + d)) - (b n - b (n + d)) • l) +
            ((a (n + d) - a (n + d + 1)) - (b (n + d) - b (n + d + 1)) • l) := by
        simp only [sub_smul]; abel
      rw [hsplit]
      exact (norm_add_le _ _).trans
        ((add_le_add ih (hstep (n + d) (hn.trans (Nat.le_add_right n d)))).trans_eq (by ring))
  have han_shift : Tendsto (fun d ↦ a (n + d)) atTop (𝓝 0) :=
    ((tendsto_add_atTop_iff_nat n).mpr ha_zero).congr fun d ↦ by rw [Nat.add_comm]
  have hbn_shift : Tendsto (fun d ↦ b (n + d)) atTop (𝓝 0) :=
    ((tendsto_add_atTop_iff_nat n).mpr hb_zero).congr fun d ↦ by rw [Nat.add_comm]
  have hlhs : Tendsto (fun d ↦ ‖(a n - a (n + d)) - (b n - b (n + d)) • l‖)
      atTop (𝓝 ‖a n - b n • l‖) := by
    simpa using ((tendsto_const_nhds.sub han_shift).sub
      ((tendsto_const_nhds.sub hbn_shift).smul_const l)).norm
  have hrhs : Tendsto (fun d ↦ (ε / 2) * (b n - b (n + d))) atTop (𝓝 ((ε / 2) * b n)) := by
    simpa using (tendsto_const_nhds.sub hbn_shift).const_mul (ε / 2)
  have hbound : ‖a n - b n • l‖ ≤ (ε / 2) * b n :=
    le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall htel)
  have hbn_pos : 0 < b n := hb_pos n
  have hid_n : (b n)⁻¹ • (a n - b n • l) = (b n)⁻¹ • a n - l := by
    rw [smul_sub, inv_smul_smul₀ hbn_pos.ne']
  rw [dist_eq_norm, ← hid_n, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hbn_pos)]
  calc (b n)⁻¹ * ‖a n - b n • l‖
      ≤ (b n)⁻¹ * ((ε / 2) * b n) := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hbn_pos.le)
    _ = ε / 2 := by field_simp [hbn_pos.ne']
    _ < ε := half_lt_self hε

end StolzCesaroVector

/-- Quantitative one-sided upper transfer from difference quotients to `(a n / b n)`. -/
private lemma stolz_cesaro_upper_step {a b : ℕ → ℝ}
    (hb_mono : StrictMono b) (hb_top : Tendsto b atTop atTop) {M : ℝ}
    (hM : ∀ᶠ n in atTop, (a (n + 1) - a n) / (b (n + 1) - b n) ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, a n / b n ≤ M + ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hM
  have htel : ∀ d : ℕ, a (N + d) - a N ≤ M * (b (N + d) - b N) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]
      have hpos : 0 < b (N + d + 1) - b (N + d) := sub_pos.mpr (hb_mono (Nat.lt_succ_self (N + d)))
      linarith [(div_le_iff₀ hpos).mp (hN (N + d) (Nat.le_add_right N d))]
  have hrem : Tendsto (fun n ↦ (a N - M * b N) * (b n)⁻¹) atTop (𝓝 0) := by
    simpa using hb_top.inv_tendsto_atTop.const_mul (a N - M * b N)
  filter_upwards [eventually_ge_atTop N, hb_top.eventually_gt_atTop 0,
    hrem.eventually (gt_mem_nhds hε)] with n hnN hbn hlt
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnN
  have hdiv : a (N + d) / b (N + d) ≤ M + (a N - M * b N) * (b (N + d))⁻¹ := by
    rw [div_le_iff₀ hbn, add_mul, mul_assoc, inv_mul_cancel₀ hbn.ne', mul_one]
    linarith [htel d]
  linarith

/-- **Stolz–Cesàro two-sided `liminf`/`limsup` bounds.** Let `a b : ℕ → ℝ` with `b` strictly
increasing and `b n → +∞`, and suppose the increment quotients
`q n = (a (n + 1) - a n) / (b (n + 1) - b n)` are eventually bounded both above and below along
`atTop`. Then `a n / b n` is also eventually bounded both above and below along `atTop`, and
`liminf q atTop ≤ liminf (a · / b ·) atTop ≤ limsup (a · / b ·) atTop ≤ limsup q atTop`. -/
theorem stolz_cesaro_liminf_limsup_bounds {a b : ℕ → ℝ}
    (hb_mono : StrictMono b) (hb_top : Tendsto b atTop atTop)
    (hq_upper : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (a (n + 1) - a n) / (b (n + 1) - b n)))
    (hq_lower : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ (a (n + 1) - a n) / (b (n + 1) - b n))) :
    (IsBoundedUnder (· ≤ ·) atTop (fun n ↦ a n / b n) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun n ↦ a n / b n)) ∧
    liminf (fun n ↦ (a (n + 1) - a n) / (b (n + 1) - b n)) atTop ≤
      liminf (fun n ↦ a n / b n) atTop ∧
    liminf (fun n ↦ a n / b n) atTop ≤ limsup (fun n ↦ a n / b n) atTop ∧
    limsup (fun n ↦ a n / b n) atTop ≤
      limsup (fun n ↦ (a (n + 1) - a n) / (b (n + 1) - b n)) atTop := by
  set q : ℕ → ℝ := fun n ↦ (a (n + 1) - a n) / (b (n + 1) - b n)
  set r : ℕ → ℝ := fun n ↦ a n / b n
  have ⟨M₀, hM₀⟩ := hq_upper
  have hM₀' : ∀ᶠ n in atTop, q n ≤ M₀ := by simpa [eventually_map] using hM₀
  have hr_upper : IsBoundedUnder (· ≤ ·) atTop r :=
    ⟨M₀ + 1, eventually_map.mpr (stolz_cesaro_upper_step hb_mono hb_top hM₀' zero_lt_one)⟩
  have ⟨m₀, hm₀⟩ := hq_lower
  have hm₀' : ∀ᶠ n in atTop, (-a (n + 1) - -a n) / (b (n + 1) - b n) ≤ -m₀ := by
    refine (show ∀ᶠ n in atTop, m₀ ≤ q n by simpa [eventually_map] using hm₀).mono fun n hn ↦ ?_
    have heq : (-a (n + 1) - -a n) / (b (n + 1) - b n) = -q n := by dsimp only [q]; ring
    linarith
  have hr_lower : IsBoundedUnder (· ≥ ·) atTop r :=
    ⟨m₀ - 1, eventually_map.mpr <|
      (stolz_cesaro_upper_step (a := fun n ↦ -a n) hb_mono hb_top hm₀' zero_lt_one).mono
        fun n hn ↦ by linarith [neg_div (b n) (a n)]⟩
  refine ⟨⟨hr_upper, hr_lower⟩, ?_, liminf_le_limsup hr_upper hr_lower, ?_⟩
  · rw [le_liminf_iff' hr_upper.isCoboundedUnder_ge hr_lower]
    intro y hy
    set c : ℝ := (y + liminf q atTop) / 2
    set ε : ℝ := (liminf q atTop - y) / 2
    have hc : c < liminf q atTop := by dsimp only [c]; linarith
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hqc : ∀ᶠ n in atTop, (-a (n + 1) - -a n) / (b (n + 1) - b n) ≤ -c :=
      (eventually_lt_of_lt_liminf hc hq_lower).mono fun n hn ↦ by
        have heq : (-a (n + 1) - -a n) / (b (n + 1) - b n) = -q n := by dsimp only [q]; ring
        linarith
    refine (stolz_cesaro_upper_step (a := fun n ↦ -a n) hb_mono hb_top hqc hε).mono fun n hn ↦ ?_
    have hcy : c - ε = y := by dsimp only [c, ε]; ring
    linarith [neg_div (b n) (a n)]
  · rw [limsup_le_iff' hr_lower.isCoboundedUnder_le hr_upper]
    intro y hy
    set C : ℝ := (limsup q atTop + y) / 2
    set ε : ℝ := (y - limsup q atTop) / 2
    have hC : limsup q atTop < C := by dsimp only [C]; linarith
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hqC : ∀ᶠ n in atTop, q n ≤ C :=
      (eventually_lt_of_limsup_lt hC hq_upper).mono fun _ ↦ le_of_lt
    refine (stolz_cesaro_upper_step hb_mono hb_top hqC hε).mono fun n hn ↦ ?_
    have hCy : C + ε = y := by dsimp only [C, ε]; ring
    linarith

/-! ### Cesàro summability kernel and regular-matrix sharpness witnesses -/

/-- The unweighted Cesàro kernel `W_{n,k} = n⁻¹` for `k < n` (`n ≥ 1`, and `0` at `n = 0` or
`k ≥ n`). -/
noncomputable def cesaroKernel (n k : ℕ) : ℝ := if k < n then (n : ℝ)⁻¹ else 0

/-- Explicit formula for `Filter.cesaroKernel`. -/
theorem cesaroKernel_def (n k : ℕ) : cesaroKernel n k = if k < n then (n : ℝ)⁻¹ else 0 := by rfl

/-- At `n = 0`, the Cesàro kernel vanishes for every column `k`. -/
@[simp, grind =] theorem cesaroKernel_zero (k : ℕ) : cesaroKernel 0 k = 0 := by simp [cesaroKernel]

/-- Below the diagonal (`k < n`), `Filter.cesaroKernel n k` equals `(n : ℝ)⁻¹`. -/
theorem cesaroKernel_of_lt {n k : ℕ} (hk : k < n) : cesaroKernel n k = (n : ℝ)⁻¹ := by
  simp [cesaroKernel, hk]

/-- On and above the diagonal (`n ≤ k`), `Filter.cesaroKernel n k` vanishes. -/
theorem cesaroKernel_of_le {n k : ℕ} (hn : n ≤ k) : cesaroKernel n k = 0 := by
  simp [cesaroKernel, not_lt.mpr hn]

/-- For any sequence `u : ℕ → E` in a real module `E`, `Filter.toeplitzTransform cesaroKernel u n`
is the `n`-th arithmetic Cesàro mean `(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, u k`. -/
theorem toeplitzTransform_cesaroKernel {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (u : ℕ → E) (n : ℕ) :
    toeplitzTransform cesaroKernel u n = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, u k := by
  rw [toeplitzTransform, smul_sum]
  exact sum_congr rfl fun _ hk ↦ by rw [cesaroKernel_of_lt (mem_range.mp hk)]

/-- The unweighted Cesàro kernel `Filter.cesaroKernel` is Toeplitz regular. -/
theorem isRegularMatrix_cesaroKernel : IsRegularMatrix cesaroKernel := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine ⟨⟨1, fun n ↦ ?_⟩, fun k ↦ ?_, ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hrow : ∑ k ∈ Finset.range n, |cesaroKernel n k| = 1 := by
        calc ∑ k ∈ Finset.range n, |cesaroKernel n k|
            = ∑ _k ∈ Finset.range n, (n : ℝ)⁻¹ :=
              sum_congr rfl fun k hk ↦ by
                rw [cesaroKernel_of_lt (mem_range.mp hk),
                  abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
          _ = (n : ℝ) * (n : ℝ)⁻¹ := by simp
          _ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)
      exact hrow.le
  · exact hinv.congr' ((eventually_gt_atTop k).mono fun _ hn ↦ (cesaroKernel_of_lt hn).symm)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    symm
    calc ∑ k ∈ Finset.range n, cesaroKernel n k
        = ∑ _k ∈ Finset.range n, (n : ℝ)⁻¹ :=
          sum_congr rfl fun _ hk ↦ cesaroKernel_of_lt (mem_range.mp hk)
      _ = (n : ℝ) * (n : ℝ)⁻¹ := by simp
      _ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')

/-- Canonical typeclass instance registering Toeplitz regularity of `Filter.cesaroKernel`. -/
instance instIsRegularMatrixCesaroKernel : IsRegularMatrix cesaroKernel :=
  isRegularMatrix_cesaroKernel

/-- The identically zero kernel `0 : ℕ → ℕ → ℝ` fails row-sum normalization and is not Toeplitz
regular. -/
theorem not_isRegularMatrix_zero : ¬ IsRegularMatrix 0 := fun h ↦
  one_ne_zero <| tendsto_nhds_unique h.tendsto_row_sum_one
    (by simp : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (0 : ℕ → ℕ → ℝ) n k) atTop (𝓝 0))

/-- Both Toeplitz-regular and non-Toeplitz-regular kernels exist on `ℕ × ℕ`. -/
theorem exists_isRegularMatrix_and_not_isRegularMatrix :
    (∃ W : ℕ → ℕ → ℝ, IsRegularMatrix W) ∧ ∃ W : ℕ → ℕ → ℝ, ¬ IsRegularMatrix W :=
  ⟨⟨cesaroKernel, isRegularMatrix_cesaroKernel⟩, ⟨0, not_isRegularMatrix_zero⟩⟩

/-- On any nontrivial real normed space `E`, there exists a sequence `u : ℕ → E` that fails to
converge in `E` while its Cesàro transform `Filter.toeplitzTransform cesaroKernel u` converges to
`0`, demonstrating that regular matrix summability strictly extends ordinary convergence. -/
theorem exists_not_tendsto_and_tendsto_cesaroKernel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ u : ℕ → E, (¬ ∃ l : E, Tendsto u atTop (𝓝 l)) ∧
      Tendsto (toeplitzTransform cesaroKernel u) atTop (𝓝 0) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : ℕ → E := fun k ↦ ((-1 : ℝ) ^ k) • v
  refine ⟨u, ?_, ?_⟩
  · rintro ⟨l, hl⟩
    have hnorm : Tendsto (fun k ↦ ‖u (k + 1) - u k‖) atTop (𝓝 0) := by
      simpa [sub_self] using (((tendsto_add_atTop_iff_nat 1).mpr hl).sub hl).norm
    have hconst : ∀ k : ℕ, ‖u (k + 1) - u k‖ = 2 * ‖v‖ := fun k ↦ by
      have hdiff : u (k + 1) - u k = ((-2 : ℝ) * (-1 : ℝ) ^ k) • v := by
        dsimp only [u]; rw [← sub_smul, pow_succ]; congr 1; ring
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]; norm_num
    linarith [tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hconst k).symm) hnorm]
  · have hsum_bound : ∀ n : ℕ, |∑ k ∈ Finset.range n, (-1 : ℝ) ^ k| ≤ 1 := fun n ↦ by
      have hgeom : ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k = ((-1 : ℝ) ^ n - 1) / (-2 : ℝ) := by
        simpa [show (-1 : ℝ) - 1 = -2 by norm_num] using
          geom_sum_eq (x := (-1 : ℝ)) (by norm_num : (-1 : ℝ) ≠ 1) n
      rw [hgeom, abs_div, show |(-2 : ℝ)| = 2 by norm_num, div_le_one (by positivity)]
      exact (abs_sub _ _).trans_eq (by rw [abs_pow]; norm_num)
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ‖v‖) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const ‖v‖
    refine squeeze_zero_norm (fun n ↦ ?_) hinv
    rw [toeplitzTransform_cesaroKernel,
      (sum_smul (s := Finset.range n) (f := fun k ↦ (-1 : ℝ) ^ k) (x := v)).symm,
      smul_smul, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg v) (hsum_bound n))
      (inv_nonneg.mpr (Nat.cast_nonneg n))

end Filter

namespace Real

/-! ### Cauchy's root-ratio theorem and geometric Cesàro means -/

/-- **Cauchy's root-ratio theorem (finite limit).** If `u : ℕ → ℝ` is eventually positive and
`u (n + 1) / u n → L` with `0 ≤ L`, then `(u n) ^ ((n : ℝ)⁻¹) → L` as `n → ∞`. -/
theorem tendsto_rpow_inv_of_tendsto_div {u : ℕ → ℝ} {L : ℝ}
    (hu_pos : ∀ᶠ n in atTop, 0 < u n) (hL : 0 ≤ L)
    (hdiv : Tendsto (fun n ↦ u (n + 1) / u n) atTop (𝓝 L)) :
    Tendsto (fun n ↦ (u n) ^ ((n : ℝ)⁻¹)) atTop (𝓝 L) := by
  have hinv_nat : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  rcases hL.eq_or_lt with rfl | hL_pos
  · rw [Metric.tendsto_atTop]
    intro ε hε
    set δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by positivity)
    have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hu_pos.and (hdiv.eventually (gt_mem_nhds hδ_pos)))
    set N : ℕ := max N₀ 1
    have hN_ge : N₀ ≤ N := le_max_left N₀ 1
    have hgeom : ∀ d : ℕ, u (N + d) ≤ u N * δ ^ d := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc]
        have hd := hN₀ (N + d) (hN_ge.trans (Nat.le_add_right N d))
        calc u (N + d + 1) ≤ δ * u (N + d) := by linarith [(div_le_iff₀ hd.1).mp hd.2.le]
          _ ≤ δ * (u N * δ ^ d) := mul_le_mul_of_nonneg_left ih hδ_pos.le
          _ = u N * δ ^ (d + 1) := by rw [pow_succ]; ring
    set C : ℝ := u N / δ ^ N
    have hC_pos : 0 < C := div_pos (hN₀ N hN_ge).1 (pow_pos hδ_pos N)
    have hC_root : Tendsto (fun n : ℕ ↦ C ^ ((n : ℝ)⁻¹) * δ) atTop (𝓝 δ) := by
      have hexp : Tendsto (fun n : ℕ ↦ exp (log C * (n : ℝ)⁻¹) * δ)
          atTop (𝓝 (exp (log C * 0) * δ)) :=
        ((continuous_exp.tendsto (log C * 0)).comp (hinv_nat.const_mul (log C))).mul_const δ
      rw [mul_zero, exp_zero, one_mul] at hexp
      exact hexp.congr fun n ↦ by rw [rpow_def_of_pos hC_pos]
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hC_root.eventually (gt_mem_nhds hδ_lt_ε))
    refine ⟨max N M, fun n hn ↦ ?_⟩
    have hnN : N ≤ n := le_of_max_le_left hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right N₀ 1).trans hnN)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnN
    have hu_nd_pos : 0 < u (N + d) := (hN₀ (N + d) (hN_ge.trans (Nat.le_add_right N d))).1
    have hMaj : u (N + d) ≤ C * δ ^ (N + d) := by
      calc u (N + d) ≤ u N * δ ^ d := hgeom d
        _ = (u N / δ ^ N) * (δ ^ N * δ ^ d) := by field_simp [(pow_pos hδ_pos N).ne']
        _ = C * δ ^ (N + d) := by rw [← pow_add]
    have hrpow_le : (u (N + d)) ^ (((N + d : ℕ) : ℝ)⁻¹) ≤ C ^ (((N + d : ℕ) : ℝ)⁻¹) * δ := by
      calc (u (N + d)) ^ (((N + d : ℕ) : ℝ)⁻¹)
          ≤ (C * δ ^ (N + d)) ^ (((N + d : ℕ) : ℝ)⁻¹) :=
            rpow_le_rpow hu_nd_pos.le hMaj (inv_nonneg.mpr hn_pos.le)
        _ = C ^ (((N + d : ℕ) : ℝ)⁻¹) * (δ ^ (N + d)) ^ (((N + d : ℕ) : ℝ)⁻¹) :=
            mul_rpow hC_pos.le (pow_nonneg hδ_pos.le _)
        _ = C ^ (((N + d : ℕ) : ℝ)⁻¹) * δ := by
            rw [← rpow_natCast δ (N + d), ← rpow_mul hδ_pos.le,
              mul_inv_cancel₀ hn_pos.ne', rpow_one]
    rw [dist_zero_right, norm_eq_abs, abs_of_nonneg (rpow_nonneg hu_nd_pos.le _)]
    exact hrpow_le.trans_lt (hM (N + d) (le_of_max_le_right hn))
  · obtain ⟨N, hN⟩ := eventually_atTop.mp hu_pos
    let a : ℕ → ℝ := fun n ↦ if N ≤ n then log (u n) else 0
    let b : ℕ → ℝ := fun n ↦ (n : ℝ)
    have hlog_div : Tendsto (fun n ↦ log (u (n + 1) / u n)) atTop (𝓝 (log L)) :=
      (continuousAt_log hL_pos.ne').tendsto.comp hdiv
    have hab : Tendsto (fun n ↦ (b (n + 1) - b n)⁻¹ • (a (n + 1) - a n)) atTop (𝓝 (log L)) := by
      refine hlog_div.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn1 : N ≤ n + 1 := hn.trans (Nat.le_succ n)
      have hb_diff : b (n + 1) - b n = 1 := by dsimp only [b]; push_cast; ring
      rw [hb_diff, inv_one, one_smul]
      simp only [a, hn, hn1, ↓reduceIte]
      exact log_div (hN (n + 1) hn1).ne' (hN n hn).ne'
    have hstolz : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * a n) atTop (𝓝 (log L)) :=
      tendsto_stolz_cesaro_atTop Nat.strictMono_cast tendsto_natCast_atTop_atTop hab
    have hexp : Tendsto (fun n : ℕ ↦ exp ((n : ℝ)⁻¹ * a n)) atTop (𝓝 L) := by
      have hc := (continuous_exp.tendsto (log L)).comp hstolz
      rwa [exp_log hL_pos] at hc
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [a, hn, ↓reduceIte]
    rw [rpow_def_of_pos (hN n hn), mul_comm]

/-- **Cauchy's root-ratio theorem (infinite limit).** If `u : ℕ → ℝ` is eventually positive and
`u (n + 1) / u n → +∞`, then `(u n) ^ ((n : ℝ)⁻¹) → +∞` as `n → ∞`. -/
theorem tendsto_rpow_inv_atTop_of_tendsto_div_atTop {u : ℕ → ℝ}
    (hu_pos : ∀ᶠ n in atTop, 0 < u n)
    (hdiv : Tendsto (fun n ↦ u (n + 1) / u n) atTop atTop) :
    Tendsto (fun n ↦ (u n) ^ ((n : ℝ)⁻¹)) atTop atTop := by
  let v : ℕ → ℝ := fun n ↦ (u n)⁻¹
  have hv_pos : ∀ᶠ n in atTop, 0 < v n := hu_pos.mono fun _ hn ↦ inv_pos.mpr hn
  have hv_div : Tendsto (fun n ↦ v (n + 1) / v n) atTop (𝓝 0) :=
    hdiv.inv_tendsto_atTop.congr fun n ↦ by
      simp only [Pi.inv_apply, v, div_eq_mul_inv, mul_inv, inv_inv]
  have hv_root : Tendsto (fun n ↦ (v n) ^ ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_rpow_inv_of_tendsto_div hv_pos le_rfl hv_div
  have hv_nhdsGT : Tendsto (fun n ↦ (v n) ^ ((n : ℝ)⁻¹)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv_root, hv_pos.mono fun _ hn ↦ rpow_pos_of_pos hn _⟩
  refine (tendsto_inv_nhdsGT_zero.comp hv_nhdsGT).congr' ?_
  filter_upwards [hu_pos] with n hn
  dsimp only [Function.comp_apply, v]
  rw [inv_rpow hn.le, inv_inv]

/-- **Geometric Cesàro mean theorem.** If `u : ℕ → ℝ` is a positive sequence converging to
`L ≥ 0`, then its geometric means `(∏ k ∈ Finset.range n, u k) ^ ((n : ℝ)⁻¹)` converge to `L` as
`n → ∞`. -/
theorem tendsto_geomMean_of_tendsto {u : ℕ → ℝ} {L : ℝ}
    (hu_pos : ∀ k : ℕ, 0 < u k) (hL : 0 ≤ L) (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun n ↦ (∏ k ∈ Finset.range n, u k) ^ ((n : ℝ)⁻¹)) atTop (𝓝 L) := by
  let P : ℕ → ℝ := fun n ↦ ∏ k ∈ Finset.range n, u k
  have hP_pos : ∀ n : ℕ, 0 < P n := fun n ↦ prod_pos fun k _ ↦ hu_pos k
  have hP_div : Tendsto (fun n ↦ P (n + 1) / P n) atTop (𝓝 L) :=
    hu.congr fun n ↦ by dsimp only [P]; rw [prod_range_succ, mul_div_cancel_left₀ _ (hP_pos n).ne']
  exact tendsto_rpow_inv_of_tendsto_div (Eventually.of_forall hP_pos) hL hP_div

/-- **Converse sharpness of Cauchy's root-ratio theorem.** The positive sequence
`u n = (2 : ℝ) ^ (n / 2)` satisfies `(u n) ^ ((n : ℝ)⁻¹) → Real.sqrt 2` as `n → ∞`, whereas its
consecutive ratios `u (n + 1) / u n` alternate between `1` and `2` and fail to converge. -/
theorem exists_tendsto_rpow_inv_and_not_tendsto_div :
    ∃ u : ℕ → ℝ, (∀ n : ℕ, 0 < u n) ∧
      Tendsto (fun n ↦ (u n) ^ ((n : ℝ)⁻¹)) atTop (𝓝 (Real.sqrt 2)) ∧
      ¬ ∃ L : ℝ, Tendsto (fun n ↦ u (n + 1) / u n) atTop (𝓝 L) := by
  let u : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (n / 2)
  refine ⟨u, fun _ ↦ by positivity, ?_, ?_⟩
  · have hexp_lim : Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 (1 / 2)) := by
      have hlower : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 2⁻¹ * (n : ℝ)⁻¹) atTop (𝓝 (1 / 2)) := by
        simpa using tendsto_const_nhds.sub
          ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)⁻¹)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
        ((eventually_gt_atTop 0).mono fun n hn ↦ ?_) ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hreal : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ _)
        calc (1 / 2 : ℝ) - 2⁻¹ * (n : ℝ)⁻¹
            = ((n : ℝ) - 1) * (2⁻¹ * (n : ℝ)⁻¹) := by field_simp [hn_pos.ne']
          _ ≤ (2 * ((n / 2 : ℕ) : ℝ)) * (2⁻¹ * (n : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = ((n / 2 : ℕ) : ℝ) * (n : ℝ)⁻¹ := by ring
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hreal : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
        calc ((n / 2 : ℕ) : ℝ) * (n : ℝ)⁻¹
            = (2 * ((n / 2 : ℕ) : ℝ)) * (2⁻¹ * (n : ℝ)⁻¹) := by ring
          _ ≤ (n : ℝ) * (2⁻¹ * (n : ℝ)⁻¹) := mul_le_mul_of_nonneg_right hreal (by positivity)
          _ = 1 / 2 := by field_simp [hn_pos.ne']
    have h2 : Tendsto (fun n : ℕ ↦ exp (log 2 * (((n / 2 : ℕ) : ℝ) * (n : ℝ)⁻¹)))
        atTop (𝓝 (Real.sqrt 2)) := by
      have hc := (continuous_exp.tendsto (log 2 * (1 / 2))).comp (hexp_lim.const_mul (log 2))
      rwa [← rpow_def_of_pos zero_lt_two, ← sqrt_eq_rpow] at hc
    exact h2.congr fun n ↦ by
      dsimp only [u]
      rw [← rpow_natCast (2 : ℝ) (n / 2), ← rpow_mul zero_lt_two.le, rpow_def_of_pos zero_lt_two]
  · rintro ⟨L, hL⟩
    have heven_top : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ by dsimp only [id_eq]; omega) tendsto_id
    have hodd_top : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ by dsimp only [id_eq]; omega) tendsto_id
    have heven_val : ∀ k : ℕ, u (2 * k + 1) / u (2 * k) = 1 := fun k ↦ by
      dsimp only [u]
      rw [show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega,
        div_self (by positivity)]
    have hodd_val : ∀ k : ℕ, u (2 * k + 1 + 1) / u (2 * k + 1) = 2 := fun k ↦ by
      dsimp only [u]
      rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega,
        pow_succ, mul_div_cancel_left₀ _ (by positivity)]
    have hL1 : L = 1 := tendsto_nhds_unique (hL.comp heven_top)
      (tendsto_const_nhds.congr fun k ↦ (heven_val k).symm)
    have hL2 : L = 2 := tendsto_nhds_unique (hL.comp hodd_top)
      (tendsto_const_nhds.congr fun k ↦ (hodd_val k).symm)
    linarith

end Real
