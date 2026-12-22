/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Probability/MarkovGame/CesaroLimit.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import OpenWorldRecursiveViability.Upstream.MarkovGameBasic

/-!
# Cesàro Limiting Matrices, Kemeny–Snell Potentials, and Vanishing-Discount Asymptotics

This module develops the multichain ergodic and vanishing-discount resolvent theory for finite-state
row-stochastic matrices `Q : Matrix S S ℝ` (`ProbabilityTheory.IsStochasticMatrix`), without
irreducibility or aperiodicity assumptions:

1. **Cesàro matrix averages, direct-sum decomposition, and ergodic convergence**:
   `(n + 1)`-step Cesàro averages `cesaroAvgMatrix`, entrywise Cesàro limit `cesaroLimitMatrix`,
   the kernel-image direct-sum decomposition `ℝ^S = ker(1 - Q) ⊕ im(1 - Q)`
   (`isCompl_ker_range_mulVecLin_one_sub`), entrywise and matrix Cesàro convergence
   (`tendsto_cesaroAvgMatrix_apply`, `tendsto_cesaroAvgMatrix`), vector Cesàro convergence in
   `(n + 1)`-step, unshifted `n`-step, and one-step shifted `n`-step forms
   (`tendsto_cesaroAvgMatrix_mulVec`, `tendsto_inv_nsmul_sum_pow_mulVec`,
   `tendsto_inv_nsmul_sum_Ico_pow_mulVec`), row-stochasticity, absorbing-projection identities
   (`Q * Q^* = Q^* * Q = Q^* * Q^* = Q^*`), and uniqueness (`eq_cesaroLimitMatrix_of_tendsto`).
2. **Kemeny–Snell fundamental matrix, deviation operator, and multichain Poisson equation**:
   invertibility of `1 - Q + Q^*` (`isUnit_one_sub_add_cesaroLimitMatrix`), the Kemeny–Snell
   fundamental matrix `kemenyFundamentalMatrix`, the Drazin group-inverse deviation matrix
   `deviationMatrix`, commutation and absorption identities, group-inverse equations
   (`(1 - Q) * H = H * (1 - Q) = 1 - Q^*`, `Q^* * H = H * Q^* = 0`, `H * (1 - Q) * H = H`), and
   the multichain vector Poisson equation `one_sub_mulVec_deviationMatrix_add_cesaroLimitMatrix`.
3. **Blackwell vanishing-discount resolvent expansion, `O(1 - γ)` error bound, and Abelian limits**:
   exact resolvent decomposition `one_sub_smul_inv_mulVec_eq_cesaro_add_deviation`, explicit
   supremum-norm remainder bound `norm_one_sub_smul_inv_mulVec_sub_cesaro_add_deviation_le`,
   left-neighborhood `𝓝[<] 1` Abelian limits `tendsto_one_sub_smul_resolvent_mulVec` and
   `tendsto_resolvent_sub_cesaro_mulVec`, and the periodic two-state flip witness
   `periodicFlipMatrix`.

## Main declarations

* `ProbabilityTheory.cesaroAvgMatrix`, `ProbabilityTheory.cesaroLimitMatrix`,
  `ProbabilityTheory.isCompl_ker_range_mulVecLin_one_sub`,
  `ProbabilityTheory.tendsto_cesaroAvgMatrix_apply`, `ProbabilityTheory.tendsto_cesaroAvgMatrix`,
  `ProbabilityTheory.tendsto_cesaroAvgMatrix_mulVec`,
  `ProbabilityTheory.tendsto_inv_nsmul_sum_pow_mulVec`,
  `ProbabilityTheory.tendsto_inv_nsmul_sum_Ico_pow_mulVec`,
  `ProbabilityTheory.isStochasticMatrix_cesaroLimitMatrix`,
  `ProbabilityTheory.mul_cesaroLimitMatrix`, `ProbabilityTheory.cesaroLimitMatrix_mul`,
  `ProbabilityTheory.cesaroLimitMatrix_mul_self`,
  `ProbabilityTheory.cesaroLimitMatrix_mulVec_of_mulVec_eq`,
  `ProbabilityTheory.mulVec_cesaroLimitMatrix_eq`,
  `ProbabilityTheory.eq_cesaroLimitMatrix_of_tendsto`.
* `ProbabilityTheory.kemenyFundamentalMatrix`, `ProbabilityTheory.deviationMatrix`,
  `ProbabilityTheory.isUnit_one_sub_add_cesaroLimitMatrix`,
  `ProbabilityTheory.mul_kemenyFundamentalMatrix_comm`,
  `ProbabilityTheory.kemenyFundamentalMatrix_mul_cesaroLimitMatrix`,
  `ProbabilityTheory.cesaroLimitMatrix_mul_kemenyFundamentalMatrix`,
  `ProbabilityTheory.one_sub_mul_deviationMatrix`,
  `ProbabilityTheory.deviationMatrix_mul_one_sub`,
  `ProbabilityTheory.cesaroLimitMatrix_mul_deviationMatrix`,
  `ProbabilityTheory.deviationMatrix_mul_cesaroLimitMatrix`,
  `ProbabilityTheory.deviationMatrix_mul_one_sub_mul_deviationMatrix`,
  `ProbabilityTheory.cesaroLimitMatrix_mulVec_deviationMatrix`,
  `ProbabilityTheory.one_sub_mulVec_deviationMatrix_add_cesaroLimitMatrix`.
* `ProbabilityTheory.one_sub_smul_inv_mulVec_eq_cesaro_add_deviation`,
  `ProbabilityTheory.norm_one_sub_smul_inv_mulVec_sub_cesaro_add_deviation_le`,
  `ProbabilityTheory.tendsto_one_sub_smul_resolvent_mulVec`,
  `ProbabilityTheory.tendsto_resolvent_sub_cesaro_mulVec`,
  `ProbabilityTheory.periodicFlipMatrix`,
  `ProbabilityTheory.isStochasticMatrix_periodicFlipMatrix`,
  `ProbabilityTheory.not_exists_tendsto_periodicFlipMatrix_pow`,
  `ProbabilityTheory.not_exists_tendsto_periodicFlipMatrix_pow_apply`,
  `ProbabilityTheory.cesaroLimitMatrix_periodicFlipMatrix_apply`.
-/


namespace ProbabilityTheory

/-! ### 1. Cesàro matrix averages, direct-sum decomposition, and ergodic convergence -/

section StochasticBounds

open Finset Matrix

variable {S : Type*} [Fintype S]

private lemma entry_le_one_of_isStochasticMatrix {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    (s s' : S) : M s s' ≤ 1 :=
  hM.row_sum s ▸ single_le_sum (fun k _ ↦ hM.nonneg s k) (mem_univ s')

private lemma norm_mulVec_le_of_isStochasticMatrix {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    (v : S → ℝ) : ‖M *ᵥ v‖ ≤ ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro s
  rw [Real.norm_eq_abs]
  calc
    |(M *ᵥ v) s| ≤ ∑ s', M s s' * |v s'| :=
      (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun s' _ ↦ by
        rw [abs_mul, abs_of_nonneg (hM.nonneg s s')])
    _ ≤ ∑ s', M s s' * ‖v‖ := sum_le_sum fun s' _ ↦
      mul_le_mul_of_nonneg_left (Real.norm_eq_abs (v s') ▸ norm_le_pi_norm v s') (hM.nonneg s s')
    _ = ‖v‖ := by rw [← sum_mul, hM.row_sum s, one_mul]

end StochasticBounds

section CesaroConvergence

open Finset Filter Matrix Topology

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The $(n + 1)$-step Cesàro matrix average
$C_n(Q) = (n + 1)^{-1} \sum_{m = 0}^{n} Q^m$ of a real matrix $Q \in \mathbb{R}^{S \times S}$. -/
noncomputable def cesaroAvgMatrix (Q : Matrix S S ℝ) (n : ℕ) : Matrix S S ℝ :=
  ((n + 1 : ℝ)⁻¹) • ∑ m ∈ Finset.range (n + 1), Q ^ m

lemma cesaroAvgMatrix_def (Q : Matrix S S ℝ) (n : ℕ) :
    cesaroAvgMatrix Q n = ((n + 1 : ℝ)⁻¹) • ∑ m ∈ Finset.range (n + 1), Q ^ m := rfl

@[simp, grind =]
lemma cesaroAvgMatrix_apply (Q : Matrix S S ℝ) (n : ℕ) (s s' : S) :
    cesaroAvgMatrix Q n s s' =
      (n + 1 : ℝ)⁻¹ * ∑ m ∈ Finset.range (n + 1), (Q ^ m) s s' := by
  rw [cesaroAvgMatrix_def, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]

/-- Initial value $C_0(Q) = I$ of the Cesàro matrix average. -/
theorem cesaroAvgMatrix_zero (Q : Matrix S S ℝ) : cesaroAvgMatrix Q 0 = 1 := by
  ext s s'
  simp

/-- The Cesàro limiting matrix $Q^* \in \mathbb{R}^{S \times S}$, defined entrywise as the limit
of `cesaroAvgMatrix Q n s s'` along `Filter.atTop`. -/
noncomputable def cesaroLimitMatrix (Q : Matrix S S ℝ) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ limUnder Filter.atTop fun n ↦ cesaroAvgMatrix Q n s s'

lemma cesaroLimitMatrix_def (Q : Matrix S S ℝ) :
    cesaroLimitMatrix Q =
      Matrix.of fun s s' ↦ limUnder Filter.atTop fun n ↦ cesaroAvgMatrix Q n s s' := rfl

@[simp, grind =]
lemma cesaroLimitMatrix_apply (Q : Matrix S S ℝ) (s s' : S) :
    cesaroLimitMatrix Q s s' = limUnder Filter.atTop fun n ↦ cesaroAvgMatrix Q n s s' := rfl

private lemma isStochasticMatrix_pow_nat {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) (m : ℕ) :
    IsStochasticMatrix (Q ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact isStochasticMatrix_one
  | succ _ ih => rw [pow_succ]; exact ih.mul hQ

private lemma pow_mulVec_eq_of_mulVec_eq {Q : Matrix S S ℝ} {v : S → ℝ} (hv : Q *ᵥ v = v)
    (m : ℕ) : (Q ^ m) *ᵥ v = v := by
  induction m with
  | zero => rw [pow_zero, one_mulVec]
  | succ m ih => rw [pow_succ', ← mulVec_mulVec, ih, hv]

private lemma sum_pow_mulVec_one_sub (Q : Matrix S S ℝ) (w : S → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range N, (Q ^ m) *ᵥ ((1 - Q) *ᵥ w) = w - (Q ^ N) *ᵥ w := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Matrix.sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec,
      ← pow_succ]
    abel

private lemma cesaroAvgMatrix_mulVec_eq_sum (Q : Matrix S S ℝ) (n : ℕ) (r : S → ℝ) :
    cesaroAvgMatrix Q n *ᵥ r = (n + 1 : ℝ)⁻¹ • ∑ m ∈ Finset.range (n + 1), ((Q ^ m) *ᵥ r) := by
  rw [cesaroAvgMatrix_def, Matrix.smul_mulVec]
  congr 1
  exact map_sum
    (AddMonoidHom.mk' (fun M : Matrix S S ℝ ↦ M *ᵥ r) fun A B ↦ Matrix.add_mulVec A B r) _ _

private lemma cesaroAvgMatrix_mulVec_of_mulVec_eq {Q : Matrix S S ℝ} {v : S → ℝ}
    (hv : Q *ᵥ v = v) (n : ℕ) : cesaroAvgMatrix Q n *ᵥ v = v := by
  have hpos : (0 : ℝ) < n + 1 := Nat.cast_add_one_pos n
  rw [cesaroAvgMatrix_mulVec_eq_sum]
  simp_rw [pow_mulVec_eq_of_mulVec_eq hv, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℝ]
  rw [Nat.cast_add, Nat.cast_one, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- For a row-stochastic matrix $Q$ on a finite state space $S$, the invariant subspace
$\ker(I - Q)$ and the coboundary subspace $\mathrm{im}(I - Q)$ intersect trivially. -/
theorem disjoint_ker_range_mulVecLin_one_sub {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    Disjoint (LinearMap.ker (Matrix.mulVecLin (1 - Q)))
      (LinearMap.range (Matrix.mulVecLin (1 - Q))) := by
  rw [Submodule.disjoint_def]
  rintro v hv ⟨w, hw⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, one_mulVec, sub_eq_zero] at hv
  rw [Matrix.mulVecLin_apply] at hw
  have hbound : ∀ N : ℕ, (N : ℝ) * ‖v‖ ≤ 2 * ‖w‖ := fun N ↦ by
    have htel := sum_pow_mulVec_one_sub Q w N
    rw [hw] at htel
    simp_rw [pow_mulVec_eq_of_mulVec_eq hv.symm, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ] at htel
    have hn : ‖(N : ℝ) • v‖ ≤ ‖w - (Q ^ N) *ᵥ w‖ := by rw [htel]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N)] at hn
    have hpow := norm_mulVec_le_of_isStochasticMatrix (isStochasticMatrix_pow_nat hQ N) w
    linarith [norm_sub_le w ((Q ^ N) *ᵥ w)]
  by_contra hv0
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖w‖ / ‖v‖)
  have hlt : 2 * ‖w‖ < (N : ℝ) * ‖v‖ := (div_lt_iff₀ hvpos).mp hN
  linarith [hbound N]

/-- Ergodic direct-sum decomposition $\mathbb{R}^S = \ker(I - Q) \oplus \mathrm{im}(I - Q)$ for any
row-stochastic matrix $Q$ on a finite state space $S$. -/
theorem isCompl_ker_range_mulVecLin_one_sub {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    IsCompl (LinearMap.ker (Matrix.mulVecLin (1 - Q)))
      (LinearMap.range (Matrix.mulVecLin (1 - Q))) := by
  have hdisj := disjoint_ker_range_mulVecLin_one_sub hQ
  refine ⟨hdisj, codisjoint_iff.mpr ?_⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (1 - Q))
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (Matrix.mulVecLin (1 - Q))) (LinearMap.range (Matrix.mulVecLin (1 - Q)))
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup
  exact Submodule.eq_top_of_finrank_eq (by omega)

private lemma tendsto_inv_add_one_mul_const (C : ℝ) :
    Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ * C) atTop (𝓝 0) := by
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop := by
    have h := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hcast
  simpa only [zero_mul] using hinv.mul_const C

private lemma tendsto_cesaroAvgMatrix_mulVec_one_sub {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    (w : S → ℝ) :
    Tendsto (fun n : ℕ ↦ cesaroAvgMatrix Q n *ᵥ ((1 - Q) *ᵥ w)) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_inv_add_one_mul_const (2 * ‖w‖))
  rw [sub_zero, cesaroAvgMatrix_mulVec_eq_sum, sum_pow_mulVec_one_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_add_one_pos n).le)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_add_one_pos n).le)
  have hpow := norm_mulVec_le_of_isStochasticMatrix (isStochasticMatrix_pow_nat hQ (n + 1)) w
  linarith [norm_sub_le w ((Q ^ (n + 1)) *ᵥ w)]

private lemma exists_tendsto_cesaroAvgMatrix_mulVec {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    (r : S → ℝ) : ∃ v : S → ℝ, Tendsto (fun n : ℕ ↦ cesaroAvgMatrix Q n *ᵥ r) atTop (𝓝 v) := by
  have htop : r ∈ LinearMap.ker (Matrix.mulVecLin (1 - Q)) ⊔
      LinearMap.range (Matrix.mulVecLin (1 - Q)) := by
    rw [(isCompl_ker_range_mulVecLin_one_sub hQ).sup_eq_top]
    exact Submodule.mem_top
  rw [Submodule.mem_sup] at htop
  obtain ⟨v, hv, u, ⟨w, rfl⟩, rfl⟩ := htop
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, one_mulVec, sub_eq_zero] at hv
  rw [Matrix.mulVecLin_apply]
  refine ⟨v, ?_⟩
  simpa only [mulVec_add, cesaroAvgMatrix_mulVec_of_mulVec_eq hv.symm, add_zero] using
    tendsto_const_nhds.add (tendsto_cesaroAvgMatrix_mulVec_one_sub hQ w)

/-- Entrywise convergence $C_n(Q)(s, s') \to Q^*(s, s')$ as $n \to \infty$ for any row-stochastic
matrix $Q$ on a finite state space $S$. -/
theorem tendsto_cesaroAvgMatrix_apply {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    (s s' : S) :
    Tendsto (fun n : ℕ ↦ cesaroAvgMatrix Q n s s') atTop (𝓝 (cesaroLimitMatrix Q s s')) := by
  obtain ⟨v, hv⟩ := exists_tendsto_cesaroAvgMatrix_mulVec hQ (Pi.single s' 1)
  have hs : Tendsto (fun n : ℕ ↦ (cesaroAvgMatrix Q n *ᵥ Pi.single s' 1) s) atTop (𝓝 (v s)) :=
    (tendsto_pi_nhds.mp hv) s
  have heq : (fun n : ℕ ↦ (cesaroAvgMatrix Q n *ᵥ Pi.single s' 1) s) =
      fun n : ℕ ↦ cesaroAvgMatrix Q n s s' := by
    ext n; simp [mulVec_single]
  rw [heq] at hs
  rw [cesaroLimitMatrix_apply, hs.limUnder_eq]
  exact hs

/-- Matrix convergence $C_n(Q) \to Q^*$ as $n \to \infty$ in the product topology on
$\mathbb{R}^{S \times S}$. -/
theorem tendsto_cesaroAvgMatrix {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    Tendsto (fun n : ℕ ↦ cesaroAvgMatrix Q n) atTop (𝓝 (cesaroLimitMatrix Q)) :=
  tendsto_pi_nhds.mpr fun s ↦ tendsto_pi_nhds.mpr fun s' ↦ tendsto_cesaroAvgMatrix_apply hQ s s'

/-- Vector Cesàro convergence $C_n(Q) r \to Q^* r$ as $n \to \infty$ for any row-stochastic matrix
$Q$ and vector $r \in \mathbb{R}^S$. -/
theorem tendsto_cesaroAvgMatrix_mulVec {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    (r : S → ℝ) :
    Tendsto (fun n : ℕ ↦ cesaroAvgMatrix Q n *ᵥ r) atTop (𝓝 (cesaroLimitMatrix Q *ᵥ r)) :=
  tendsto_pi_nhds.mpr fun s ↦ by
    simp only [mulVec, dotProduct]
    exact tendsto_finsetSum _ fun s' _ ↦ (tendsto_cesaroAvgMatrix_apply hQ s s').mul_const (r s')

/-- Unshifted $n$-step ergodic average convergence
$n^{-1} \sum_{m = 0}^{n - 1} Q^m r \to Q^* r$ as $n \to \infty$. -/
theorem tendsto_inv_nsmul_sum_pow_mulVec {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    (r : S → ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ m ∈ Finset.range n, (Q ^ m *ᵥ r)) atTop
      (𝓝 (cesaroLimitMatrix Q *ᵥ r)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have heq : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ m ∈ Finset.range (n + 1), (Q ^ m *ᵥ r)) =
      fun n : ℕ ↦ cesaroAvgMatrix Q n *ᵥ r := by
    ext n s
    rw [cesaroAvgMatrix_mulVec_eq_sum, Nat.cast_add, Nat.cast_one]
  rw [heq]
  exact tendsto_cesaroAvgMatrix_mulVec hQ r

/-- Shifted $n$-step ergodic average convergence
$n^{-1} \sum_{m = 1}^{n} Q^m r \to Q^* r$ as $n \to \infty$. -/
theorem tendsto_inv_nsmul_sum_Ico_pow_mulVec {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    (r : S → ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ m ∈ Finset.Ico 1 (n + 1), (Q ^ m *ᵥ r)) atTop
      (𝓝 (cesaroLimitMatrix Q *ᵥ r)) := by
  have hdiff : Tendsto (fun n : ℕ ↦
      ((n : ℝ)⁻¹ • ∑ m ∈ Finset.Ico 1 (n + 1), (Q ^ m *ᵥ r)) -
        ((n : ℝ)⁻¹ • ∑ m ∈ Finset.range n, (Q ^ m *ᵥ r))) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_inv_add_one_mul_const (2 * ‖r‖))
    rw [sub_zero, ← smul_sub, Nat.cast_add, Nat.cast_one]
    have hsum : (∑ m ∈ Finset.Ico 1 (n + 1 + 1), (Q ^ m *ᵥ r)) -
        (∑ m ∈ Finset.range (n + 1), (Q ^ m *ᵥ r)) = (Q ^ (n + 1) *ᵥ r) - r := by
      have h1 : ∑ m ∈ Finset.range (n + 1 + 1), (Q ^ m *ᵥ r) =
          (Q ^ 0 *ᵥ r) + ∑ m ∈ Finset.Ico 1 (n + 1 + 1), (Q ^ m *ᵥ r) := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      have h2 := Finset.sum_range_succ (fun m ↦ Q ^ m *ᵥ r) (n + 1)
      rw [pow_zero, one_mulVec] at h1
      have h12 := h1.symm.trans h2
      rw [sub_eq_sub_iff_add_eq_add, add_comm _ r, h12, add_comm]
    rw [hsum, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_add_one_pos n).le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_add_one_pos n).le)
    have hpow := norm_mulVec_le_of_isStochasticMatrix (isStochasticMatrix_pow_nat hQ (n + 1)) r
    linarith [norm_sub_le ((Q ^ (n + 1)) *ᵥ r) r]
  have hadd := (tendsto_inv_nsmul_sum_pow_mulVec hQ r).add hdiff
  rw [add_zero] at hadd
  exact hadd.congr fun n ↦ add_sub_cancel _ _

/-- The Cesàro limiting matrix $Q^*$ of a row-stochastic matrix $Q$ is row-stochastic. -/
theorem isStochasticMatrix_cesaroLimitMatrix {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    IsStochasticMatrix (cesaroLimitMatrix Q) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s s' ↦ ge_of_tendsto' (tendsto_cesaroAvgMatrix_apply hQ s s') fun n ↦ ?_, fun s ↦ ?_⟩
  · rw [cesaroAvgMatrix_apply]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_add_one_pos n).le)
      (sum_nonneg fun m _ ↦ (isStochasticMatrix_pow_nat hQ m).nonneg s s')
  · have hrow : ∀ n : ℕ, ∑ s', cesaroAvgMatrix Q n s s' = 1 := fun n ↦ by
      simp only [cesaroAvgMatrix_apply, ← mul_sum]
      rw [sum_comm]
      simp_rw [(isStochasticMatrix_pow_nat hQ _).row_sum s, sum_const, card_range, nsmul_eq_mul,
        mul_one, Nat.cast_add, Nat.cast_one]
      exact inv_mul_cancel₀ (Nat.cast_add_one_pos n).ne'
    have htend : Tendsto (fun n : ℕ ↦ ∑ s', cesaroAvgMatrix Q n s s') atTop
        (𝓝 (∑ s', cesaroLimitMatrix Q s s')) :=
      tendsto_finsetSum _ fun s' _ ↦ tendsto_cesaroAvgMatrix_apply hQ s s'
    simp_rw [hrow] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds

private lemma tendsto_inv_add_one_pow_sub_one_apply {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    (s s' : S) :
    Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ * ((Q ^ (n + 1)) s s' - (1 : Matrix S S ℝ) s s')) atTop
      (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (tendsto_inv_add_one_mul_const 2)
  rw [sub_zero, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_add_one_pos n).le)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_add_one_pos n).le)
  have h0 := (isStochasticMatrix_pow_nat hQ (n + 1)).nonneg s s'
  have h1 := entry_le_one_of_isStochasticMatrix (isStochasticMatrix_pow_nat hQ (n + 1)) s s'
  have hi0 := isStochasticMatrix_one.nonneg s s' (R := ℝ)
  have hi1 := entry_le_one_of_isStochasticMatrix (isStochasticMatrix_one (S := S)) s s'
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Left invariance $Q Q^* = Q^*$ of the Cesàro limiting matrix. -/
theorem mul_cesaroLimitMatrix {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    Q * cesaroLimitMatrix Q = cesaroLimitMatrix Q := by
  ext s s'
  have hmul_tend : Tendsto (fun n : ℕ ↦ (Q * cesaroAvgMatrix Q n) s s') atTop
      (𝓝 ((Q * cesaroLimitMatrix Q) s s')) := by
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun k _ ↦ (tendsto_cesaroAvgMatrix_apply hQ k s').const_mul (Q s k)
  have htele : ∀ n : ℕ, (Q * cesaroAvgMatrix Q n) s s' - cesaroAvgMatrix Q n s s' =
      (n + 1 : ℝ)⁻¹ * ((Q ^ (n + 1)) s s' - (1 : Matrix S S ℝ) s s') := fun n ↦ by
    have hm : Q * ∑ m ∈ Finset.range (n + 1), Q ^ m =
        ∑ m ∈ Finset.range (n + 1), Q ^ (m + 1) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun m _ ↦ (pow_succ' Q m).symm
    have hs1 := Finset.sum_range_succ' (fun m ↦ (Q ^ m) s s') (n + 1)
    have hs2 := Finset.sum_range_succ (fun m ↦ (Q ^ m) s s') (n + 1)
    rw [pow_zero] at hs1
    have hmul_eq : (Q * cesaroAvgMatrix Q n) s s' =
        (n + 1 : ℝ)⁻¹ * ∑ m ∈ Finset.range (n + 1), (Q ^ (m + 1)) s s' := by
      rw [cesaroAvgMatrix_def, Matrix.mul_smul, hm, Matrix.smul_apply, smul_eq_mul,
        Matrix.sum_apply]
    rw [hmul_eq, cesaroAvgMatrix_apply, ← mul_sub]
    congr 1
    linarith
  have hdiff := tendsto_inv_add_one_pow_sub_one_apply hQ s s'
  simp_rw [← htele] at hdiff
  have hrhs := (tendsto_cesaroAvgMatrix_apply hQ s s').add hdiff
  rw [add_zero] at hrhs
  exact tendsto_nhds_unique hmul_tend (hrhs.congr fun n ↦ add_sub_cancel _ _)

/-- Right invariance $Q^* Q = Q^*$ of the Cesàro limiting matrix. -/
theorem cesaroLimitMatrix_mul {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    cesaroLimitMatrix Q * Q = cesaroLimitMatrix Q := by
  ext s s'
  have hmul_tend : Tendsto (fun n : ℕ ↦ (cesaroAvgMatrix Q n * Q) s s') atTop
      (𝓝 ((cesaroLimitMatrix Q * Q) s s')) := by
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun k _ ↦ (tendsto_cesaroAvgMatrix_apply hQ s k).mul_const (Q k s')
  have htele : ∀ n : ℕ, (cesaroAvgMatrix Q n * Q) s s' - cesaroAvgMatrix Q n s s' =
      (n + 1 : ℝ)⁻¹ * ((Q ^ (n + 1)) s s' - (1 : Matrix S S ℝ) s s') := fun n ↦ by
    have hm : (∑ m ∈ Finset.range (n + 1), Q ^ m) * Q =
        ∑ m ∈ Finset.range (n + 1), Q ^ (m + 1) := by
      rw [Finset.sum_mul]
      exact sum_congr rfl fun m _ ↦ (pow_succ Q m).symm
    have hs1 := Finset.sum_range_succ' (fun m ↦ (Q ^ m) s s') (n + 1)
    have hs2 := Finset.sum_range_succ (fun m ↦ (Q ^ m) s s') (n + 1)
    rw [pow_zero] at hs1
    have hmul_eq : (cesaroAvgMatrix Q n * Q) s s' =
        (n + 1 : ℝ)⁻¹ * ∑ m ∈ Finset.range (n + 1), (Q ^ (m + 1)) s s' := by
      rw [cesaroAvgMatrix_def, Matrix.smul_mul, hm, Matrix.smul_apply, smul_eq_mul,
        Matrix.sum_apply]
    rw [hmul_eq, cesaroAvgMatrix_apply, ← mul_sub]
    congr 1
    linarith
  have hdiff := tendsto_inv_add_one_pow_sub_one_apply hQ s s'
  simp_rw [← htele] at hdiff
  have hrhs := (tendsto_cesaroAvgMatrix_apply hQ s s').add hdiff
  rw [add_zero] at hrhs
  exact tendsto_nhds_unique hmul_tend (hrhs.congr fun n ↦ add_sub_cancel _ _)

/-- Idempotence $Q^* Q^* = Q^*$ of the Cesàro limiting matrix. -/
theorem cesaroLimitMatrix_mul_self {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    cesaroLimitMatrix Q * cesaroLimitMatrix Q = cesaroLimitMatrix Q := by
  have hpow : ∀ m : ℕ, Q ^ m * cesaroLimitMatrix Q = cesaroLimitMatrix Q := fun m ↦ by
    induction m with
    | zero => rw [pow_zero, Matrix.one_mul]
    | succ m ih => rw [pow_succ, Matrix.mul_assoc, mul_cesaroLimitMatrix hQ, ih]
  have havg : ∀ n : ℕ, cesaroAvgMatrix Q n * cesaroLimitMatrix Q = cesaroLimitMatrix Q := fun n ↦ by
    rw [cesaroAvgMatrix_def, Matrix.smul_mul, Finset.sum_mul]
    simp_rw [hpow, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [Nat.cast_add, Nat.cast_one, smul_smul, inv_mul_cancel₀ (Nat.cast_add_one_pos n).ne',
      one_smul]
  ext s s'
  have htend : Tendsto (fun n : ℕ ↦ (cesaroAvgMatrix Q n * cesaroLimitMatrix Q) s s') atTop
      (𝓝 ((cesaroLimitMatrix Q * cesaroLimitMatrix Q) s s')) := by
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun k _ ↦
      (tendsto_cesaroAvgMatrix_apply hQ s k).mul_const (cesaroLimitMatrix Q k s')
  simp_rw [havg] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- Every harmonic ($Q$-invariant) vector $v$ satisfying $Q v = v$ is fixed by $Q^*$. -/
theorem cesaroLimitMatrix_mulVec_of_mulVec_eq {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    {v : S → ℝ} (hv : Q *ᵥ v = v) : cesaroLimitMatrix Q *ᵥ v = v := by
  have htend := tendsto_cesaroAvgMatrix_mulVec hQ v
  simp_rw [cesaroAvgMatrix_mulVec_of_mulVec_eq hv] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- For any vector $r \in \mathbb{R}^S$, its ergodic gain $Q^* r$ is $Q$-harmonic:
$Q (Q^* r) = Q^* r$. -/
theorem mulVec_cesaroLimitMatrix_eq {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) (r : S → ℝ) :
    Q *ᵥ (cesaroLimitMatrix Q *ᵥ r) = cesaroLimitMatrix Q *ᵥ r := by
  rw [mulVec_mulVec, mul_cesaroLimitMatrix hQ]

/-- Entrywise uniqueness of the Cesàro limiting matrix. -/
theorem eq_cesaroLimitMatrix_of_tendsto_apply {Q P : Matrix S S ℝ}
    (hP : ∀ s s', Tendsto (fun n : ℕ ↦ cesaroAvgMatrix Q n s s') atTop (𝓝 (P s s'))) :
    P = cesaroLimitMatrix Q := by
  ext s s'
  rw [cesaroLimitMatrix_apply, (hP s s').limUnder_eq]

/-- Uniqueness of the Cesàro limiting matrix in the product topology on
$\mathbb{R}^{S \times S}$. -/
theorem eq_cesaroLimitMatrix_of_tendsto {Q P : Matrix S S ℝ}
    (hP : Tendsto (fun n : ℕ ↦ cesaroAvgMatrix Q n) atTop (𝓝 P)) :
    P = cesaroLimitMatrix Q :=
  eq_cesaroLimitMatrix_of_tendsto_apply fun s s' ↦
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hP) s)) s'

end CesaroConvergence

/-! ### 2. Kemeny–Snell fundamental matrix, deviation operator, and multichain Poisson equation -/

section KemenyAndDeviation

open Matrix

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Kemeny–Snell fundamental matrix $Z(Q) = (I - Q + Q^*)^{-1}$ of a square real matrix $Q$. -/
noncomputable def kemenyFundamentalMatrix (Q : Matrix S S ℝ) : Matrix S S ℝ :=
  (1 - Q + cesaroLimitMatrix Q)⁻¹

lemma kemenyFundamentalMatrix_def (Q : Matrix S S ℝ) :
    kemenyFundamentalMatrix Q = (1 - Q + cesaroLimitMatrix Q)⁻¹ := rfl

/-- Deviation (Drazin group-inverse) matrix $H(Q) = Z(Q)(I - Q^*)$ of a square real matrix $Q$. -/
noncomputable def deviationMatrix (Q : Matrix S S ℝ) : Matrix S S ℝ :=
  kemenyFundamentalMatrix Q * (1 - cesaroLimitMatrix Q)

lemma deviationMatrix_def (Q : Matrix S S ℝ) :
    deviationMatrix Q = kemenyFundamentalMatrix Q * (1 - cesaroLimitMatrix Q) := rfl

private lemma cesaroLimitMatrix_mul_one_sub_add {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    cesaroLimitMatrix Q * (1 - Q + cesaroLimitMatrix Q) = cesaroLimitMatrix Q := by
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, cesaroLimitMatrix_mul hQ, sub_self, zero_add,
    cesaroLimitMatrix_mul_self hQ]

private lemma one_sub_add_mul_cesaroLimitMatrix {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    (1 - Q + cesaroLimitMatrix Q) * cesaroLimitMatrix Q = cesaroLimitMatrix Q := by
  rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, mul_cesaroLimitMatrix hQ, sub_self, zero_add,
    cesaroLimitMatrix_mul_self hQ]

/-- For any row-stochastic matrix $Q$ on a finite state space $S$, $I - Q + Q^*$ is a unit in
$\mathbb{R}^{S \times S}$. -/
theorem isUnit_one_sub_add_cesaroLimitMatrix {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    IsUnit (1 - Q + cesaroLimitMatrix Q) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have h0 : (1 - Q + cesaroLimitMatrix Q) *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
  have hQstar0 : cesaroLimitMatrix Q *ᵥ (u - v) = 0 := by
    calc
      cesaroLimitMatrix Q *ᵥ (u - v) =
          (cesaroLimitMatrix Q * (1 - Q + cesaroLimitMatrix Q)) *ᵥ (u - v) := by
        rw [cesaroLimitMatrix_mul_one_sub_add hQ]
      _ = cesaroLimitMatrix Q *ᵥ ((1 - Q + cesaroLimitMatrix Q) *ᵥ (u - v)) :=
        (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, mulVec_zero]
  have hinv : Q *ᵥ (u - v) = u - v := by
    rw [Matrix.add_mulVec, hQstar0, add_zero, Matrix.sub_mulVec, one_mulVec, sub_eq_zero] at h0
    exact h0.symm
  have hfix := cesaroLimitMatrix_mulVec_of_mulVec_eq hQ hinv
  rw [hQstar0] at hfix
  exact sub_eq_zero.mp hfix.symm

private lemma isUnit_det_one_sub_add_cesaroLimitMatrix {Q : Matrix S S ℝ}
    (hQ : IsStochasticMatrix Q) : IsUnit (1 - Q + cesaroLimitMatrix Q).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_add_cesaroLimitMatrix hQ)

/-- The Kemeny–Snell fundamental matrix $Z(Q)$ commutes with $Q$. -/
theorem mul_kemenyFundamentalMatrix_comm {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    Q * kemenyFundamentalMatrix Q = kemenyFundamentalMatrix Q * Q := by
  have hdet := isUnit_det_one_sub_add_cesaroLimitMatrix hQ
  have hcomm : (1 - Q + cesaroLimitMatrix Q) * Q = Q * (1 - Q + cesaroLimitMatrix Q) := by
    rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, cesaroLimitMatrix_mul hQ,
      Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, mul_cesaroLimitMatrix hQ]
  rw [kemenyFundamentalMatrix_def]
  calc
    Q * (1 - Q + cesaroLimitMatrix Q)⁻¹ =
        (1 - Q + cesaroLimitMatrix Q)⁻¹ * ((1 - Q + cesaroLimitMatrix Q) * Q) *
          (1 - Q + cesaroLimitMatrix Q)⁻¹ := by
      rw [Matrix.nonsing_inv_mul_cancel_left _ _ hdet]
    _ = (1 - Q + cesaroLimitMatrix Q)⁻¹ * (Q * (1 - Q + cesaroLimitMatrix Q)) *
          (1 - Q + cesaroLimitMatrix Q)⁻¹ := by rw [hcomm]
    _ = (1 - Q + cesaroLimitMatrix Q)⁻¹ * Q := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hdet]

/-- Right absorption $Z(Q) Q^* = Q^*$ of the Cesàro limiting matrix by $Z(Q)$. -/
theorem kemenyFundamentalMatrix_mul_cesaroLimitMatrix {Q : Matrix S S ℝ}
    (hQ : IsStochasticMatrix Q) :
    kemenyFundamentalMatrix Q * cesaroLimitMatrix Q = cesaroLimitMatrix Q := by
  rw [kemenyFundamentalMatrix_def]
  calc
    (1 - Q + cesaroLimitMatrix Q)⁻¹ * cesaroLimitMatrix Q =
        (1 - Q + cesaroLimitMatrix Q)⁻¹ *
          ((1 - Q + cesaroLimitMatrix Q) * cesaroLimitMatrix Q) := by
      rw [one_sub_add_mul_cesaroLimitMatrix hQ]
    _ = cesaroLimitMatrix Q :=
      Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_det_one_sub_add_cesaroLimitMatrix hQ)

/-- Left absorption $Q^* Z(Q) = Q^*$ of the Kemeny–Snell fundamental matrix by $Q^*$. -/
theorem cesaroLimitMatrix_mul_kemenyFundamentalMatrix {Q : Matrix S S ℝ}
    (hQ : IsStochasticMatrix Q) :
    cesaroLimitMatrix Q * kemenyFundamentalMatrix Q = cesaroLimitMatrix Q := by
  rw [kemenyFundamentalMatrix_def]
  calc
    cesaroLimitMatrix Q * (1 - Q + cesaroLimitMatrix Q)⁻¹ =
        cesaroLimitMatrix Q * (1 - Q + cesaroLimitMatrix Q) *
          (1 - Q + cesaroLimitMatrix Q)⁻¹ := by
      rw [cesaroLimitMatrix_mul_one_sub_add hQ]
    _ = cesaroLimitMatrix Q :=
      Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_det_one_sub_add_cesaroLimitMatrix hQ)

private lemma deviationMatrix_eq_sub {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    deviationMatrix Q = kemenyFundamentalMatrix Q - cesaroLimitMatrix Q := by
  rw [deviationMatrix_def, Matrix.mul_sub, Matrix.mul_one,
    kemenyFundamentalMatrix_mul_cesaroLimitMatrix hQ]

private lemma deviationMatrix_eq_one_sub_mul {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    deviationMatrix Q = (1 - cesaroLimitMatrix Q) * kemenyFundamentalMatrix Q := by
  rw [deviationMatrix_eq_sub hQ, Matrix.sub_mul, Matrix.one_mul,
    cesaroLimitMatrix_mul_kemenyFundamentalMatrix hQ]

/-- Left deviation identity $(I - Q) H(Q) = I - Q^*$. -/
theorem one_sub_mul_deviationMatrix {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    (1 - Q) * deviationMatrix Q = 1 - cesaroLimitMatrix Q := by
  have h1Q : 1 - Q = (1 - Q + cesaroLimitMatrix Q) - cesaroLimitMatrix Q :=
    (add_sub_cancel_right (1 - Q) (cesaroLimitMatrix Q)).symm
  have hZ : (1 - Q + cesaroLimitMatrix Q) * kemenyFundamentalMatrix Q = 1 := by
    rw [kemenyFundamentalMatrix_def]
    exact Matrix.mul_nonsing_inv _ (isUnit_det_one_sub_add_cesaroLimitMatrix hQ)
  rw [h1Q, deviationMatrix_def, Matrix.sub_mul, ← Matrix.mul_assoc, hZ, Matrix.one_mul,
    ← Matrix.mul_assoc, cesaroLimitMatrix_mul_kemenyFundamentalMatrix hQ, Matrix.mul_sub,
    Matrix.mul_one, cesaroLimitMatrix_mul_self hQ, sub_self, sub_zero]

/-- Right deviation identity $H(Q)(I - Q) = I - Q^*$. -/
theorem deviationMatrix_mul_one_sub {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    deviationMatrix Q * (1 - Q) = 1 - cesaroLimitMatrix Q := by
  have h1Q : 1 - Q = (1 - Q + cesaroLimitMatrix Q) - cesaroLimitMatrix Q :=
    (add_sub_cancel_right (1 - Q) (cesaroLimitMatrix Q)).symm
  have hZ : kemenyFundamentalMatrix Q * (1 - Q + cesaroLimitMatrix Q) = 1 := by
    rw [kemenyFundamentalMatrix_def]
    exact Matrix.nonsing_inv_mul _ (isUnit_det_one_sub_add_cesaroLimitMatrix hQ)
  rw [deviationMatrix_eq_one_sub_mul hQ, h1Q, Matrix.mul_sub, Matrix.mul_assoc, hZ, Matrix.mul_one,
    Matrix.mul_assoc, kemenyFundamentalMatrix_mul_cesaroLimitMatrix hQ, Matrix.sub_mul,
    Matrix.one_mul, cesaroLimitMatrix_mul_self hQ, sub_self, sub_zero]

/-- Left orthogonality $Q^* H(Q) = 0$ between the Cesàro projection and the deviation matrix. -/
theorem cesaroLimitMatrix_mul_deviationMatrix {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    cesaroLimitMatrix Q * deviationMatrix Q = 0 := by
  rw [deviationMatrix_def, ← Matrix.mul_assoc, cesaroLimitMatrix_mul_kemenyFundamentalMatrix hQ,
    Matrix.mul_sub, Matrix.mul_one, cesaroLimitMatrix_mul_self hQ, sub_self]

/-- Right orthogonality $H(Q) Q^* = 0$ between the deviation matrix and the Cesàro projection. -/
theorem deviationMatrix_mul_cesaroLimitMatrix {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    deviationMatrix Q * cesaroLimitMatrix Q = 0 := by
  rw [deviationMatrix_def, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul,
    cesaroLimitMatrix_mul_self hQ, sub_self, Matrix.mul_zero]

/-- Reflexive Drazin group-inverse identity $H(Q)(I - Q)H(Q) = H(Q)$. -/
theorem deviationMatrix_mul_one_sub_mul_deviationMatrix {Q : Matrix S S ℝ}
    (hQ : IsStochasticMatrix Q) :
    deviationMatrix Q * (1 - Q) * deviationMatrix Q = deviationMatrix Q := by
  rw [deviationMatrix_mul_one_sub hQ, Matrix.sub_mul, Matrix.one_mul,
    cesaroLimitMatrix_mul_deviationMatrix hQ, sub_zero]

/-- Zero-ergodic-gain normalization $Q^*(H(Q) r) = 0$ of the bias vector $h = H(Q) r$. -/
theorem cesaroLimitMatrix_mulVec_deviationMatrix {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    (r : S → ℝ) : cesaroLimitMatrix Q *ᵥ (deviationMatrix Q *ᵥ r) = 0 := by
  rw [mulVec_mulVec, cesaroLimitMatrix_mul_deviationMatrix hQ, zero_mulVec]

/-- Multichain Poisson equation $(I - Q)(H(Q) r) + Q^* r = r$ for any row-stochastic matrix $Q$ and
reward/cost vector $r \in \mathbb{R}^S$. -/
theorem one_sub_mulVec_deviationMatrix_add_cesaroLimitMatrix {Q : Matrix S S ℝ}
    (hQ : IsStochasticMatrix Q) (r : S → ℝ) :
    (1 - Q) *ᵥ (deviationMatrix Q *ᵥ r) + cesaroLimitMatrix Q *ᵥ r = r := by
  rw [mulVec_mulVec, one_sub_mul_deviationMatrix hQ, Matrix.sub_mulVec, one_mulVec, sub_add_cancel]

end KemenyAndDeviation

/-! ### 3. Blackwell vanishing-discount resolvent expansion, error bound, and Abelian limits -/

section VanishingDiscount

open Filter Matrix Topology

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma one_sub_smul_inv_mulVec_one_sub {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (u : S → ℝ) :
    (1 - γ • Q)⁻¹ *ᵥ ((1 - Q) *ᵥ u) = u - (1 - γ) • ((1 - γ • Q)⁻¹ *ᵥ (Q *ᵥ u)) := by
  have hdet :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_isStochasticMatrix hQ hγ₀ hγ₁)
  have hsplit : (1 - Q) *ᵥ u = (1 - γ • Q) *ᵥ u - (1 - γ) • (Q *ᵥ u) := by
    ext s
    simp only [Matrix.sub_mulVec, one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [hsplit, mulVec_sub, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec, mulVec_smul]

/-- Exact Blackwell vanishing-discount resolvent decomposition:
$(I - \gamma Q)^{-1} r = (1 - \gamma)^{-1} Q^* r + H(Q) r -
(1 - \gamma)(I - \gamma Q)^{-1} Q H(Q) r$ for $0 \le \gamma < 1$. -/
theorem one_sub_smul_inv_mulVec_eq_cesaro_add_deviation {Q : Matrix S S ℝ}
    (hQ : IsStochasticMatrix Q) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : S → ℝ) :
    (1 - γ • Q)⁻¹ *ᵥ r =
      (1 - γ)⁻¹ • (cesaroLimitMatrix Q *ᵥ r) + deviationMatrix Q *ᵥ r -
        (1 - γ) • ((1 - γ • Q)⁻¹ *ᵥ (Q *ᵥ (deviationMatrix Q *ᵥ r))) := by
  have hdet :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_isStochasticMatrix hQ hγ₀ hγ₁)
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
  have hgain : (1 - γ • Q)⁻¹ *ᵥ (cesaroLimitMatrix Q *ᵥ r) =
      (1 - γ)⁻¹ • (cesaroLimitMatrix Q *ᵥ r) := by
    have hmul : (1 - γ • Q) *ᵥ (cesaroLimitMatrix Q *ᵥ r) =
        (1 - γ) • (cesaroLimitMatrix Q *ᵥ r) := by
      rw [Matrix.sub_mulVec, one_mulVec, Matrix.smul_mulVec, mulVec_cesaroLimitMatrix_eq hQ,
        sub_smul, one_smul]
    calc
      (1 - γ • Q)⁻¹ *ᵥ (cesaroLimitMatrix Q *ᵥ r) =
          (1 - γ)⁻¹ • ((1 - γ • Q)⁻¹ *ᵥ ((1 - γ) • (cesaroLimitMatrix Q *ᵥ r))) := by
        rw [mulVec_smul, smul_smul, inv_mul_cancel₀ h1γ, one_smul]
      _ = (1 - γ)⁻¹ • ((1 - γ • Q)⁻¹ *ᵥ ((1 - γ • Q) *ᵥ (cesaroLimitMatrix Q *ᵥ r))) := by
        rw [hmul]
      _ = (1 - γ)⁻¹ • (cesaroLimitMatrix Q *ᵥ r) := by
        rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
  conv_lhs => rw [← one_sub_mulVec_deviationMatrix_add_cesaroLimitMatrix hQ r]
  rw [mulVec_add, one_sub_smul_inv_mulVec_one_sub hQ hγ₀ hγ₁, hgain]
  abel

/-- Non-asymptotic $O(1 - \gamma)$ supremum-norm error bound for Blackwell's resolvent expansion:
$\|(I - \gamma Q)^{-1} r - ((1 - \gamma)^{-1} Q^* r + H(Q) r)\|_\infty \le
2(1 - \gamma)\|H(Q) Q H(Q) r\|_\infty$ for $0 \le \gamma < 1$. -/
theorem norm_one_sub_smul_inv_mulVec_sub_cesaro_add_deviation_le {Q : Matrix S S ℝ}
    (hQ : IsStochasticMatrix Q) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : S → ℝ) :
    ‖(1 - γ • Q)⁻¹ *ᵥ r - ((1 - γ)⁻¹ • (cesaroLimitMatrix Q *ᵥ r) + deviationMatrix Q *ᵥ r)‖ ≤
      2 * (1 - γ) * ‖deviationMatrix Q *ᵥ (Q *ᵥ (deviationMatrix Q *ᵥ r))‖ := by
  let u := Q *ᵥ (deviationMatrix Q *ᵥ r)
  let w := deviationMatrix Q *ᵥ u
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hu_eq : (1 - Q) *ᵥ w = u := by
    have hp := one_sub_mulVec_deviationMatrix_add_cesaroLimitMatrix hQ u
    have hQstar_u : cesaroLimitMatrix Q *ᵥ u = 0 := by
      dsimp only [u]
      rw [mulVec_mulVec, cesaroLimitMatrix_mul hQ, cesaroLimitMatrix_mulVec_deviationMatrix hQ]
    rw [hQstar_u, add_zero] at hp
    exact hp
  have hres_u : (1 - γ • Q)⁻¹ *ᵥ u = w - (1 - γ) • ((1 - γ • Q)⁻¹ *ᵥ (Q *ᵥ w)) := by
    rw [← hu_eq]
    exact one_sub_smul_inv_mulVec_one_sub hQ hγ₀ hγ₁ w
  have hQw : ‖Q *ᵥ w‖ ≤ ‖w‖ := norm_mulVec_le_of_isStochasticMatrix hQ w
  have htail : ‖(1 - γ) • ((1 - γ • Q)⁻¹ *ᵥ (Q *ᵥ w))‖ ≤ ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1γ]
    calc
      (1 - γ) * ‖(1 - γ • Q)⁻¹ *ᵥ (Q *ᵥ w)‖ ≤ (1 - γ) * (‖Q *ᵥ w‖ / (1 - γ)) :=
        mul_le_mul_of_nonneg_left (norm_one_sub_smul_inv_mulVec_le hQ hγ₀ hγ₁ (Q *ᵥ w)) h1γ.le
      _ = ‖Q *ᵥ w‖ := mul_div_cancel₀ _ h1γ.ne'
      _ ≤ ‖w‖ := hQw
  have hu_norm : ‖(1 - γ • Q)⁻¹ *ᵥ u‖ ≤ 2 * ‖w‖ := by
    rw [hres_u]
    linarith [norm_sub_le w ((1 - γ) • ((1 - γ • Q)⁻¹ *ᵥ (Q *ᵥ w)))]
  rw [one_sub_smul_inv_mulVec_eq_cesaro_add_deviation hQ hγ₀ hγ₁ r, sub_sub_cancel_left, norm_neg,
    norm_smul, Real.norm_eq_abs, abs_of_pos h1γ]
  nlinarith

private lemma tendsto_one_sub_nhdsLT_one :
    Tendsto (fun γ : ℝ ↦ 1 - γ) (𝓝[<] 1) (𝓝 0) := by
  have hcont : Continuous (fun γ : ℝ ↦ 1 - γ) := continuous_const.sub continuous_id'
  have h1 : Tendsto (fun γ : ℝ ↦ 1 - γ) (𝓝 1) (𝓝 (1 - 1)) := hcont.tendsto 1
  rw [sub_self] at h1
  exact h1.mono_left nhdsWithin_le_nhds

/-- Vanishing-discount Abelian limit for the relative bias:
$(I - \gamma Q)^{-1} r - (1 - \gamma)^{-1} Q^* r \to H(Q) r$ along $\gamma \to 1^-$ (`𝓝[<] 1`). -/
theorem tendsto_resolvent_sub_cesaro_mulVec {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    (r : S → ℝ) :
    Tendsto (fun γ : ℝ ↦ (1 - γ • Q)⁻¹ *ᵥ r - (1 - γ)⁻¹ • (cesaroLimitMatrix Q *ᵥ r)) (𝓝[<] 1)
      (𝓝 (deviationMatrix Q *ᵥ r)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hgt : ∀ᶠ γ : ℝ in 𝓝[<] (1 : ℝ), (0 : ℝ) < γ :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  have hlt : ∀ᶠ γ : ℝ in 𝓝[<] (1 : ℝ), γ < 1 := self_mem_nhdsWithin
  have hmem : ∀ᶠ γ : ℝ in 𝓝[<] (1 : ℝ), (0 : ℝ) < γ ∧ γ < 1 := hgt.and hlt
  have hupper : Tendsto (fun γ : ℝ ↦
      2 * (1 - γ) * ‖deviationMatrix Q *ᵥ (Q *ᵥ (deviationMatrix Q *ᵥ r))‖) (𝓝[<] 1) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (tendsto_one_sub_nhdsLT_one.const_mul 2).mul_const _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (hmem.mono fun γ hγ ↦ ?_)
  rw [sub_sub]
  exact norm_one_sub_smul_inv_mulVec_sub_cesaro_add_deviation_le hQ hγ.1.le hγ.2 r

/-- Vanishing-discount Abelian limit for the ergodic gain:
$(1 - \gamma)(I - \gamma Q)^{-1} r \to Q^* r$ along $\gamma \to 1^-$ (`𝓝[<] 1`). -/
theorem tendsto_one_sub_smul_resolvent_mulVec {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    (r : S → ℝ) :
    Tendsto (fun γ : ℝ ↦ (1 - γ) • ((1 - γ • Q)⁻¹ *ᵥ r)) (𝓝[<] 1)
      (𝓝 (cesaroLimitMatrix Q *ᵥ r)) := by
  have hprod : Tendsto (fun γ : ℝ ↦
      (1 - γ) • ((1 - γ • Q)⁻¹ *ᵥ r - (1 - γ)⁻¹ • (cesaroLimitMatrix Q *ᵥ r))) (𝓝[<] 1)
      (𝓝 0) := by
    simpa only [zero_smul] using
      tendsto_one_sub_nhdsLT_one.smul (tendsto_resolvent_sub_cesaro_mulVec hQ r)
  have hadd := (tendsto_const_nhds (x := cesaroLimitMatrix Q *ᵥ r)).add hprod
  rw [add_zero] at hadd
  refine hadd.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun γ hγ ↦ ?_)
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ).ne'
  rw [smul_sub, smul_smul, mul_inv_cancel₀ h1γ, one_smul, add_sub_cancel]

end VanishingDiscount

/-! ### 4. Periodic two-state flip witness on `Fin 2` -/

section PeriodicFlipWitness

open Filter Matrix Topology

/-- Periodic two-state flip transition matrix
$Q_{\mathrm{flip}} = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ on `Fin 2`. -/
def periodicFlipMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

lemma periodicFlipMatrix_def :
    periodicFlipMatrix = Matrix.of fun i j ↦ if i = j then 0 else 1 := rfl

@[simp, grind =]
lemma periodicFlipMatrix_apply (i j : Fin 2) :
    periodicFlipMatrix i j = if i = j then 0 else 1 := rfl

/-- The periodic flip matrix $Q_{\mathrm{flip}}$ on `Fin 2` is row-stochastic. -/
theorem isStochasticMatrix_periodicFlipMatrix : IsStochasticMatrix periodicFlipMatrix := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num, fun i ↦ ?_⟩
  fin_cases i <;> simp [Fin.sum_univ_two]

private lemma periodicFlipMatrix_mul_self : periodicFlipMatrix * periodicFlipMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma periodicFlipMatrix_pow_even (k : ℕ) : periodicFlipMatrix ^ (2 * k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, ih, one_mul, pow_two, periodicFlipMatrix_mul_self]

private lemma periodicFlipMatrix_pow_odd (k : ℕ) :
    periodicFlipMatrix ^ (2 * k + 1) = periodicFlipMatrix := by
  rw [pow_succ, periodicFlipMatrix_pow_even, one_mul]

/-- The diagonal power sequence $n \mapsto (Q_{\mathrm{flip}}^n)(0, 0)$ oscillates between $1$ and
$0$ and therefore fails to converge as $n \to \infty$. -/
theorem not_exists_tendsto_periodicFlipMatrix_pow_apply :
    ¬ ∃ L : ℝ, Tendsto (fun n : ℕ ↦ (periodicFlipMatrix ^ n) 0 0) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have heven : Tendsto (fun k : ℕ ↦ (periodicFlipMatrix ^ (2 * k)) 0 0) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * k by omega) tendsto_id)
  have hodd : Tendsto (fun k : ℕ ↦ (periodicFlipMatrix ^ (2 * k + 1)) 0 0) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * k + 1 by omega) tendsto_id)
  have h00 : periodicFlipMatrix 0 0 = 0 := by simp
  simp_rw [periodicFlipMatrix_pow_even, Matrix.one_apply_eq] at heven
  simp_rw [periodicFlipMatrix_pow_odd, h00] at hodd
  have h1 : (1 : ℝ) = L := tendsto_nhds_unique tendsto_const_nhds heven
  have h0 : (0 : ℝ) = L := tendsto_nhds_unique tendsto_const_nhds hodd
  linarith

/-- The matrix power sequence $n \mapsto Q_{\mathrm{flip}}^n$ fails to converge as
$n \to \infty$. -/
theorem not_exists_tendsto_periodicFlipMatrix_pow :
    ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      Tendsto (fun n : ℕ ↦ periodicFlipMatrix ^ n) atTop (𝓝 M) := by
  rintro ⟨M, hM⟩
  exact not_exists_tendsto_periodicFlipMatrix_pow_apply
    ⟨M 0 0, (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hM) 0)) 0⟩

/-- Every entry of the Cesàro limiting matrix $Q_{\mathrm{flip}}^*$ on `Fin 2` equals $1 / 2$. -/
theorem cesaroLimitMatrix_periodicFlipMatrix_apply (i j : Fin 2) :
    cesaroLimitMatrix periodicFlipMatrix i j = 1 / 2 := by
  have hstoch := isStochasticMatrix_cesaroLimitMatrix isStochasticMatrix_periodicFlipMatrix
  have hmul := cesaroLimitMatrix_mul isStochasticMatrix_periodicFlipMatrix
  have hrow := hstoch.row_sum i
  rw [Fin.sum_univ_two] at hrow
  have hcol : cesaroLimitMatrix periodicFlipMatrix i 1 =
      cesaroLimitMatrix periodicFlipMatrix i 0 := by
    have h0 := congr_arg (fun M ↦ M i 0) hmul
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h0
  fin_cases j
  · change cesaroLimitMatrix periodicFlipMatrix i 0 = 1 / 2; linarith
  · change cesaroLimitMatrix periodicFlipMatrix i 1 = 1 / 2; linarith

/-- Explicit matrix evaluation
$Q_{\mathrm{flip}}^* = \frac{1}{2} \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$. -/
theorem cesaroLimitMatrix_periodicFlipMatrix :
    cesaroLimitMatrix periodicFlipMatrix = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
  ext i j
  rw [cesaroLimitMatrix_periodicFlipMatrix_apply, Matrix.of_apply]

end PeriodicFlipWitness

end ProbabilityTheory
