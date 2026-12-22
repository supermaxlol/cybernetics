/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Probability/MarkovGame/Basic.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import OpenWorldRecursiveViability.Upstream.ZeroSumGame
import OpenWorldRecursiveViability.Upstream.MarkovIntertwining
import OpenWorldRecursiveViability.Upstream.PMFBasic
import Mathlib.Topology.MetricSpace.Contracting

import OpenWorldRecursiveViability.Upstream.BellmanDuality

/-!
# Discounted Zero-Sum Markov Games, Neumann Resolvents, and Regularized Shapley Duality

This module develops finite-state infinite-horizon discounted two-player zero-sum Markov games and
convex-concave policy regularization over canonical transition kernels `P : S → A → B → S → ℝ`,
signed costs `c : S → A → B → ℝ`, row-stochastic stationary policies
(`ProbabilityTheory.IsStochasticMatrix`), simplex distributions (`ProbabilityTheory.IsProbDist`),
and guarded saddle-point values (`IsSaddlePointOn`, `GameTheory.minimaxValue`,
`GameTheory.maximinValue`):

1. **Markov game kernels, policies, and `Q`-values**: `IsMarkovGameKernel`, row-simplex bridge
   `isStochasticMatrix_iff_forall_isProbDist`, induced cost `mgPolicyCost`, transition matrix
   `mgPolicyTransitionMatrix`, regularizer difference `mgRegTerm`, and continuation matrix
   `mgQValue` (`norm_mgQValue_sub_le` under `Matrix.Norms.Elementwise`).
2. **Neumann-series resolvent `(1 - γ • M)⁻¹` and visitation distributions**: invertibility,
   `HasSum`/`Summable`/`tsum` series, sup-norm bound, positivity, monotonicity, constant-vector
   evaluation, and discounted visitation law `mgVisitationDist`.
3. **Regularized policy evaluation, Performance Difference Lemma, and `τ`-perturbation**:
   `mgRegPolicyValue`, Bellman identity, resolvent and visitation-distribution Performance
   Difference Lemmas, asymmetric one-sided `τ`-bounds, and Lipschitz `τ`-stability.
4. **Shapley Bellman contraction, strong duality, and Nash duality gap**: `mgBellmanOp`,
   `contractingWith_mgBellmanOp`, `mgOptimalValue`, Shapley strong duality
   `exists_stationary_saddle_of_stage_saddle`, value bounds, `mgDualityGap`, zero-gap saddle
   characterization, regularization approximation, stage-gap propagation, and witnesses.

## Main declarations

* `ProbabilityTheory.IsMarkovGameKernel`,
  `ProbabilityTheory.isStochasticMatrix_iff_forall_isProbDist`, `ProbabilityTheory.mgPolicyCost`,
  `ProbabilityTheory.mgPolicyTransitionMatrix`, `ProbabilityTheory.mgRegTerm`,
  `ProbabilityTheory.mgQValue`.
* `ProbabilityTheory.isUnit_one_sub_smul_of_isStochasticMatrix`,
  `ProbabilityTheory.one_sub_smul_inv_mulVec_eq_tsum`,
  `ProbabilityTheory.norm_one_sub_smul_inv_mulVec_le`,
  `ProbabilityTheory.one_sub_smul_inv_mulVec_mono`,
  `ProbabilityTheory.one_sub_smul_inv_mulVec_const`, `ProbabilityTheory.mgVisitationDist`.
* `ProbabilityTheory.mgRegPolicyValue`, `ProbabilityTheory.mgRegPolicyValue_bellman_eq`,
  `ProbabilityTheory.mgRegPolicyValue_sub_eq`,
  `ProbabilityTheory.mgRegPolicyValue_sub_eq_visitation`,
  `ProbabilityTheory.mgRegPolicyValue_sub_le_of_bounds`,
  `ProbabilityTheory.norm_mgRegPolicyValue_tau_sub_le`.
* `ProbabilityTheory.mgBellmanOp`, `ProbabilityTheory.contractingWith_mgBellmanOp`,
  `ProbabilityTheory.mgOptimalValue`, `ProbabilityTheory.exists_stationary_saddle_of_stage_saddle`,
  `ProbabilityTheory.norm_mgOptimalValue_le`, `ProbabilityTheory.norm_mgOptimalValue_tau_sub_le`,
  `ProbabilityTheory.mgDualityGap`, `ProbabilityTheory.mgDualityGap_eq_zero_iff`,
  `ProbabilityTheory.mgDualityGap_zero_le_add`, `ProbabilityTheory.mgDualityGap_le_of_stage_gap`.
-/


namespace ProbabilityTheory

/-! ### 1. Markov game kernels, policies, induced costs, transitions, and `Q`-values -/

section KernelsAndOperators

open Finset Matrix
open scoped Matrix.Norms.Elementwise

variable {S A B : Type*}

/-- On a finite state space $S$, $P : S \to A \to B \to S \to \mathbb{R}$ is a Markov game
transition kernel if $(P(s, a, b, s'))_{s, s' \in S}$ is row-stochastic for every $(a, b)$. -/
def IsMarkovGameKernel [Fintype S] (P : S → A → B → S → ℝ) : Prop :=
  ∀ a b, IsStochasticMatrix (Matrix.of fun s s' ↦ P s a b s')

lemma isMarkovGameKernel_def [Fintype S] (P : S → A → B → S → ℝ) :
    IsMarkovGameKernel P = ∀ a b, IsStochasticMatrix (Matrix.of fun s s' ↦ P s a b s') := rfl

@[simp, grind =]
lemma isMarkovGameKernel_iff [Fintype S] {P : S → A → B → S → ℝ} :
    IsMarkovGameKernel P ↔ ∀ a b, (∀ s s', 0 ≤ P s a b s') ∧ ∀ s, ∑ s', P s a b s' = 1 := by
  change (∀ a b, IsStochasticMatrix (Matrix.of fun s s' ↦ P s a b s')) ↔ _
  simp only [isStochasticMatrix_iff, Matrix.of_apply]

lemma IsMarkovGameKernel.isStochasticMatrix [Fintype S] {P : S → A → B → S → ℝ}
    (hP : IsMarkovGameKernel P) (a : A) (b : B) :
    IsStochasticMatrix (Matrix.of fun s s' ↦ P s a b s') := hP a b

lemma IsMarkovGameKernel.nonneg [Fintype S] {P : S → A → B → S → ℝ}
    (hP : IsMarkovGameKernel P) (s : S) (a : A) (b : B) (s' : S) : 0 ≤ P s a b s' :=
  (hP a b).nonneg s s'

lemma IsMarkovGameKernel.sum_eq_one [Fintype S] {P : S → A → B → S → ℝ}
    (hP : IsMarkovGameKernel P) (s : S) (a : A) (b : B) : ∑ s', P s a b s' = 1 :=
  (hP a b).row_sum s

/-- Equivalence between `IsMarkovGameKernel` and slicewise membership in
`Matrix.rowStochastic ℝ S`. -/
theorem isMarkovGameKernel_iff_mem_rowStochastic [Fintype S] [DecidableEq S]
    {P : S → A → B → S → ℝ} :
    IsMarkovGameKernel P ↔
      ∀ a b, Matrix.of (fun s s' ↦ P s a b s') ∈ Matrix.rowStochastic ℝ S := by
  change (∀ a b, IsStochasticMatrix (Matrix.of fun s s' ↦ P s a b s')) ↔ _
  simp only [isStochasticMatrix_iff_mem_rowStochastic]

/-- A real policy matrix $x \in \mathbb{R}^{S \times A}$ is row-stochastic iff every row $x_s$
satisfies `IsProbDist (x s)`. -/
theorem isStochasticMatrix_iff_forall_isProbDist [Fintype A] {x : Matrix S A ℝ} :
    IsStochasticMatrix x ↔ ∀ s, IsProbDist (x s) := by
  simp only [isStochasticMatrix_iff, isProbDist_iff, forall_and]

lemma IsStochasticMatrix.isProbDist [Fintype A] {x : Matrix S A ℝ}
    (hx : IsStochasticMatrix x) (s : S) : IsProbDist (x s) :=
  isStochasticMatrix_iff_forall_isProbDist.mp hx s

private lemma sum_mul_row_eq_one [Fintype A] [Fintype B] {x : Matrix S A ℝ} {y : Matrix S B ℝ}
    (hx : IsStochasticMatrix x) (hy : IsStochasticMatrix y) (s : S) :
    ∑ a, ∑ b, x s a * y s b = 1 := by
  have h : ∑ a, ∑ b, x s a * y s b = ∑ a, x s a * ∑ b, y s b :=
    sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
  rw [h]; simp [hy.row_sum s, hx.row_sum s]

/-- Expected one-step cost $c_{x, y}(s) = \sum_{a, b} x(s, a)\,y(s, b)\,c(s, a, b)$. -/
def mgPolicyCost [Fintype A] [Fintype B] (c : S → A → B → ℝ) (x : Matrix S A ℝ)
    (y : Matrix S B ℝ) (s : S) : ℝ := ∑ a, ∑ b, x s a * y s b * c s a b

lemma mgPolicyCost_def [Fintype A] [Fintype B] (c : S → A → B → ℝ) (x : Matrix S A ℝ)
    (y : Matrix S B ℝ) : mgPolicyCost c x y = fun s ↦ ∑ a, ∑ b, x s a * y s b * c s a b := rfl

@[simp, grind =]
lemma mgPolicyCost_apply [Fintype A] [Fintype B] (c : S → A → B → ℝ) (x : Matrix S A ℝ)
    (y : Matrix S B ℝ) (s : S) : mgPolicyCost c x y s = ∑ a, ∑ b, x s a * y s b * c s a b := rfl

/-- Uniform absolute bound $|c_{x, y}(s)| \le C$ under row-stochastic policies when $|c| \le C$. -/
theorem abs_mgPolicyCost_le [Fintype A] [Fintype B] {c : S → A → B → ℝ} {x : Matrix S A ℝ}
    {y : Matrix S B ℝ} (hx : IsStochasticMatrix x) (hy : IsStochasticMatrix y) {C : ℝ}
    (hc : ∀ s a b, |c s a b| ≤ C) (s : S) : |mgPolicyCost c x y s| ≤ C := by
  calc
    |mgPolicyCost c x y s| ≤ ∑ a, ∑ b, |x s a * y s b * c s a b| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ ↦ abs_sum_le_sum_abs _ _)
    _ = ∑ a, ∑ b, x s a * y s b * |c s a b| := sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (hx.nonneg s a), abs_of_nonneg (hy.nonneg s b)]
    _ ≤ ∑ a, ∑ b, x s a * y s b * C := sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦
      mul_le_mul_of_nonneg_left (hc s a b) (mul_nonneg (hx.nonneg s a) (hy.nonneg s b))
    _ = C := by simp_rw [← sum_mul]; rw [sum_mul_row_eq_one hx hy s, one_mul]

/-- Nonnegativity $c_{x, y}(s) \ge 0$ under row-stochastic policies when $c \ge 0$. -/
theorem mgPolicyCost_nonneg [Fintype A] [Fintype B] {c : S → A → B → ℝ} {x : Matrix S A ℝ}
    {y : Matrix S B ℝ} (hx : IsStochasticMatrix x) (hy : IsStochasticMatrix y)
    (hc : ∀ s a b, 0 ≤ c s a b) (s : S) : 0 ≤ mgPolicyCost c x y s :=
  sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦
    mul_nonneg (mul_nonneg (hx.nonneg s a) (hy.nonneg s b)) (hc s a b)

/-- Unit upper bound $c_{x, y}(s) \le 1$ under row-stochastic policies when $c \le 1$. -/
theorem mgPolicyCost_le_one [Fintype A] [Fintype B] {c : S → A → B → ℝ} {x : Matrix S A ℝ}
    {y : Matrix S B ℝ} (hx : IsStochasticMatrix x) (hy : IsStochasticMatrix y)
    (hc : ∀ s a b, c s a b ≤ 1) (s : S) : mgPolicyCost c x y s ≤ 1 :=
  (sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hc s a b)
    (mul_nonneg (hx.nonneg s a) (hy.nonneg s b))).trans_eq
    (by simp only [mul_one, sum_mul_row_eq_one hx hy s])

/-- Induced policy transition matrix
$P_{x, y}(s, s') = \sum_{a, b} x(s, a)\,y(s, b)\,P(s, a, b, s')$. -/
def mgPolicyTransitionMatrix [Fintype A] [Fintype B] (P : S → A → B → S → ℝ) (x : Matrix S A ℝ)
    (y : Matrix S B ℝ) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ ∑ a, ∑ b, x s a * y s b * P s a b s'

lemma mgPolicyTransitionMatrix_def [Fintype A] [Fintype B] (P : S → A → B → S → ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) :
    mgPolicyTransitionMatrix P x y = Matrix.of fun s s' ↦ ∑ a, ∑ b, x s a * y s b * P s a b s' :=
  rfl

@[simp, grind =]
lemma mgPolicyTransitionMatrix_apply [Fintype A] [Fintype B] (P : S → A → B → S → ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) (s s' : S) :
    mgPolicyTransitionMatrix P x y s s' = ∑ a, ∑ b, x s a * y s b * P s a b s' := rfl

/-- Row-stochasticity of $P_{x, y}$ for a Markov game kernel $P$ and row-stochastic $x, y$. -/
theorem isStochasticMatrix_mgPolicyTransitionMatrix [Fintype S] [Fintype A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) {x : Matrix S A ℝ} {y : Matrix S B ℝ}
    (hx : IsStochasticMatrix x) (hy : IsStochasticMatrix y) :
    IsStochasticMatrix (mgPolicyTransitionMatrix P x y) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s s' ↦ sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦
    mul_nonneg (mul_nonneg (hx.nonneg s a) (hy.nonneg s b)) (hP.nonneg s a b s'), fun s ↦ ?_⟩
  simp only [mgPolicyTransitionMatrix_apply]
  rw [sum_comm.trans (sum_congr rfl fun _ _ ↦ sum_comm)]
  simp_rw [← mul_sum, hP.sum_eq_one, mul_one]
  exact sum_mul_row_eq_one hx hy s

/-- One-step policy regularization difference $h_{x, y}(s) = w_A(x_s) - w_B(y_s)$. -/
def mgRegTerm (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ) (x : Matrix S A ℝ) (y : Matrix S B ℝ)
    (s : S) : ℝ := wA (x s) - wB (y s)

lemma mgRegTerm_def (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ) (x : Matrix S A ℝ) (y : Matrix S B ℝ) :
    mgRegTerm wA wB x y = fun s ↦ wA (x s) - wB (y s) := rfl

@[simp, grind =]
lemma mgRegTerm_apply (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ) (x : Matrix S A ℝ) (y : Matrix S B ℝ)
    (s : S) : mgRegTerm wA wB x y s = wA (x s) - wB (y s) := rfl

/-- Stage-action continuation matrix $Q_v(s)(a, b) = c(s, a, b) + \gamma \sum_{s'} P(s, a, b, s')
v(s')$. -/
def mgQValue [Fintype S] (P : S → A → B → S → ℝ) (c : S → A → B → ℝ) (γ : ℝ) (v : S → ℝ)
    (s : S) : Matrix A B ℝ := Matrix.of fun a b ↦ c s a b + γ * ∑ s', P s a b s' * v s'

lemma mgQValue_def [Fintype S] (P : S → A → B → S → ℝ) (c : S → A → B → ℝ) (γ : ℝ) (v : S → ℝ)
    (s : S) : mgQValue P c γ v s = Matrix.of fun a b ↦ c s a b + γ * ∑ s', P s a b s' * v s' := rfl

@[simp, grind =]
lemma mgQValue_apply [Fintype S] (P : S → A → B → S → ℝ) (c : S → A → B → ℝ) (γ : ℝ) (v : S → ℝ)
    (s : S) (a : A) (b : B) : mgQValue P c γ v s a b = c s a b + γ * ∑ s', P s a b s' * v s' := rfl

private lemma stage_bilinear_mgQValue_eq [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (c : S → A → B → ℝ) (γ : ℝ) (v : S → ℝ) (x : Matrix S A ℝ)
    (y : Matrix S B ℝ) (s : S) :
    (∑ a, ∑ b, x s a * y s b * mgQValue P c γ v s a b) =
      mgPolicyCost c x y s + γ * (mgPolicyTransitionMatrix P x y *ᵥ v) s := by
  simp only [mgQValue_apply, mul_add, sum_add_distrib, mgPolicyCost_apply, mulVec, dotProduct,
    mgPolicyTransitionMatrix_apply]
  congr 1
  have h1 : ∑ a, ∑ b, x s a * y s b * (γ * ∑ s', P s a b s' * v s') =
      ∑ a, ∑ b, ∑ s', γ * (x s a * y s b * P s a b s' * v s') :=
    sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [h1, (sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm, mul_sum]
  refine sum_congr rfl fun _ _ ↦ ?_
  rw [sum_mul, mul_sum]; exact sum_congr rfl fun _ _ ↦ by rw [sum_mul, mul_sum]

private lemma stage_payoff_mgQValue_eq [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (c : S → A → B → ℝ) (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ) (γ τ : ℝ)
    (v : S → ℝ) (x : Matrix S A ℝ) (y : Matrix S B ℝ) (s : S) :
    (∑ a, ∑ b, x s a * mgQValue P c γ v s a b * y s b) + τ * wA (x s) - τ * wB (y s) =
      (mgPolicyCost c x y + τ • mgRegTerm wA wB x y +
        γ • (mgPolicyTransitionMatrix P x y *ᵥ v)) s := by
  have hcomm : (∑ a, ∑ b, x s a * mgQValue P c γ v s a b * y s b) =
      ∑ a, ∑ b, x s a * y s b * mgQValue P c γ v s a b :=
    sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [hcomm, stage_bilinear_mgQValue_eq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mgRegTerm_apply]; ring

/-- Entrywise supremum (`Matrix.Norms.Elementwise`) Lipschitz bound
$\|Q_v(s) - Q_{v'}(s)\|_\infty \le \gamma \|v - v'\|_\infty$ for $\gamma \ge 0$. -/
theorem norm_mgQValue_sub_le [Fintype S] [Fintype A] [Fintype B] {P : S → A → B → S → ℝ}
    (hP : IsMarkovGameKernel P) (c : S → A → B → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (v v' : S → ℝ)
    (s : S) : ‖mgQValue P c γ v s - mgQValue P c γ v' s‖ ≤ γ * ‖v - v'‖ := by
  rw [Matrix.norm_le_iff (mul_nonneg hγ₀ (norm_nonneg (v - v')))]
  intro a b
  simp only [Matrix.sub_apply, mgQValue_apply, add_sub_add_left_eq_sub, ← mul_sub,
    ← sum_sub_distrib, Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left ?_ hγ₀
  calc
    |∑ s', P s a b s' * (v s' - v' s')| ≤ ∑ s', P s a b s' * |v s' - v' s'| :=
      (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun s' _ ↦ by
        rw [abs_mul, abs_of_nonneg (hP.nonneg s a b s')])
    _ ≤ ∑ s', P s a b s' * ‖v - v'‖ := sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (v - v') s')
      (hP.nonneg s a b s')
    _ = ‖v - v'‖ := by rw [← sum_mul, hP.sum_eq_one s a b, one_mul]

end KernelsAndOperators

/-! ### 2. Neumann-series resolvent `(1 - γ • M)⁻¹` and discounted visitation distributions -/

section NeumannResolvent

open Finset Matrix

variable {S A B : Type*} [Fintype S] [DecidableEq S]

private lemma isStochasticMatrix_pow {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) (t : ℕ) :
    IsStochasticMatrix (M ^ t) := by
  induction t with
  | zero => rw [pow_zero]; exact isStochasticMatrix_one
  | succ _ ih => rw [pow_succ]; exact ih.mul hM

private lemma summable_pow_mul_entry {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s s' : S) : Summable (fun t : ℕ ↦ γ ^ t * (M ^ t) s s') := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one hγ₀ hγ₁) fun t ↦ ?_
  have hMt := isStochasticMatrix_pow hM t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t), abs_of_nonneg (hMt.nonneg s s')]
  exact mul_le_of_le_one_right (pow_nonneg hγ₀ t)
    (hMt.row_sum s ▸ single_le_sum (fun k _ ↦ hMt.nonneg s k) (mem_univ s'))

private noncomputable def neumannSeriesMatrix (M : Matrix S S ℝ) (γ : ℝ) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ ∑' t : ℕ, γ ^ t * (M ^ t) s s'

private lemma one_sub_smul_mul_neumannSeriesMatrix {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : (1 - γ • M) * neumannSeriesMatrix M γ = 1 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  ext s s'
  have hsum := summable_pow_mul_entry hM hγ₀ hγ₁ s s'
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    neumannSeriesMatrix, Matrix.of_apply]
  have htail : γ * ∑ k, M s k * (∑' t : ℕ, γ ^ t * (M ^ t) k s') =
      ∑' t : ℕ, γ ^ (t + 1) * (M ^ (t + 1)) s s' := by
    rw [mul_sum]
    have hterm : ∀ k : S, γ * (M s k * ∑' t : ℕ, γ ^ t * (M ^ t) k s') =
        ∑' t : ℕ, γ * M s k * (γ ^ t * (M ^ t) k s') := fun _ ↦ by rw [← mul_assoc, ← tsum_mul_left]
    simp_rw [hterm]
    rw [← Summable.tsum_finsetSum
      (fun k _ ↦ (summable_pow_mul_entry hM hγ₀ hγ₁ k s').mul_left _)]
    refine tsum_congr fun t ↦ ?_
    rw [pow_succ', pow_succ', Matrix.mul_apply, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [htail, hsum.tsum_eq_zero_add]; simp [pow_zero]

/-- For a real row-stochastic matrix $M$ and $0 \le \gamma < 1$, $1 - \gamma M$ is a unit. -/
theorem isUnit_one_sub_smul_of_isStochasticMatrix {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : IsUnit (1 - γ • M) := by
  have hmul := one_sub_smul_mul_neumannSeriesMatrix hM hγ₀ hγ₁
  exact ⟨⟨1 - γ • M, neumannSeriesMatrix M γ, hmul, mul_eq_one_comm.mp hmul⟩, rfl⟩

private lemma one_sub_smul_inv_apply_eq_tsum {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s s' : S) :
    (1 - γ • M)⁻¹ s s' = ∑' t : ℕ, γ ^ t * (M ^ t) s s' := by
  have hdet : IsUnit (1 - γ • M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_isStochasticMatrix hM hγ₀ hγ₁)
  have hEq : (1 - γ • M)⁻¹ = neumannSeriesMatrix M γ := by
    rw [← Matrix.nonsing_inv_mul_cancel_left (1 - γ • M) (neumannSeriesMatrix M γ) hdet,
      one_sub_smul_mul_neumannSeriesMatrix hM hγ₀ hγ₁, Matrix.mul_one]
  rw [hEq, neumannSeriesMatrix, Matrix.of_apply]

private lemma one_sub_smul_inv_apply_nonneg {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s s' : S) : 0 ≤ (1 - γ • M)⁻¹ s s' := by
  rw [one_sub_smul_inv_apply_eq_tsum hM hγ₀ hγ₁ s s']
  exact tsum_nonneg fun t ↦
    mul_nonneg (pow_nonneg hγ₀ t) ((isStochasticMatrix_pow hM t).nonneg s s')

private lemma sum_one_sub_smul_inv_eq {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) : ∑ s', (1 - γ • M)⁻¹ s s' = (1 - γ)⁻¹ := by
  simp_rw [one_sub_smul_inv_apply_eq_tsum hM hγ₀ hγ₁ s]
  rw [← Summable.tsum_finsetSum (fun s' _ ↦ summable_pow_mul_entry hM hγ₀ hγ₁ s s')]
  have hrow : ∀ t : ℕ, ∑ s', γ ^ t * (M ^ t) s s' = γ ^ t := fun t ↦ by
    rw [← mul_sum, (isStochasticMatrix_pow hM t).row_sum s, mul_one]
  simp_rw [hrow]; exact tsum_geometric_of_lt_one hγ₀ hγ₁

/-- `HasSum` identity for the Neumann-series action of $(1 - \gamma M)^{-1}$ on $r$. -/
theorem hasSum_one_sub_smul_inv_mulVec {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : S → ℝ) (s : S) :
    HasSum (fun t : ℕ ↦ γ ^ t * ((M ^ t) *ᵥ r) s) (((1 - γ • M)⁻¹ *ᵥ r) s) := by
  have hsum : HasSum (fun t : ℕ ↦ ∑ s', (γ ^ t * (M ^ t) s s') * r s')
      (∑ s', ((1 - γ • M)⁻¹ s s') * r s') :=
    hasSum_sum fun s' _ ↦ (one_sub_smul_inv_apply_eq_tsum hM hγ₀ hγ₁ s s' ▸
      (summable_pow_mul_entry hM hγ₀ hγ₁ s s').hasSum).mul_right (r s')
  simpa only [mulVec, dotProduct, mul_sum, mul_assoc] using hsum

/-- Summability of $t \mapsto \gamma^t ((M^t) *_{\mathrm{v}} r)(s)$ for row-stochastic $M$ and
$0 \le \gamma < 1$. -/
theorem summable_one_sub_smul_inv_mulVec {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : S → ℝ) (s : S) :
    Summable (fun t : ℕ ↦ γ ^ t * ((M ^ t) *ᵥ r) s) :=
  (hasSum_one_sub_smul_inv_mulVec hM hγ₀ hγ₁ r s).summable

/-- Neumann-series identity $((1 - \gamma M)^{-1} *_{\mathrm{v}} r)(s) = \sum_{t=0}^\infty \gamma^t
((M^t) *_{\mathrm{v}} r)(s)$. -/
theorem one_sub_smul_inv_mulVec_eq_tsum {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : S → ℝ) (s : S) :
    ((1 - γ • M)⁻¹ *ᵥ r) s = ∑' t : ℕ, γ ^ t * ((M ^ t) *ᵥ r) s :=
  (hasSum_one_sub_smul_inv_mulVec hM hγ₀ hγ₁ r s).tsum_eq.symm

/-- Supremum-norm bound $\|(1 - \gamma M)^{-1} *_{\mathrm{v}} r\|_\infty \le \|r\|_\infty /
(1 - \gamma)$. -/
theorem norm_one_sub_smul_inv_mulVec_le {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : S → ℝ) : ‖(1 - γ • M)⁻¹ *ᵥ r‖ ≤ ‖r‖ / (1 - γ) := by
  rw [pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg r) (sub_nonneg.mpr hγ₁.le))]; intro s
  rw [Real.norm_eq_abs]
  calc
    |((1 - γ • M)⁻¹ *ᵥ r) s| ≤ ∑ s', (1 - γ • M)⁻¹ s s' * |r s'| :=
      (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun s' _ ↦ by
        rw [abs_mul, abs_of_nonneg (one_sub_smul_inv_apply_nonneg hM hγ₀ hγ₁ s s')])
    _ ≤ ∑ s', (1 - γ • M)⁻¹ s s' * ‖r‖ := sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
      (Real.norm_eq_abs (r s') ▸ norm_le_pi_norm r s')
      (one_sub_smul_inv_apply_nonneg hM hγ₀ hγ₁ s s')
    _ = ‖r‖ / (1 - γ) := by rw [← sum_mul, sum_one_sub_smul_inv_eq hM hγ₀ hγ₁ s, div_eq_inv_mul]

/-- Positivity preservation: $r \ge 0 \implies (1 - \gamma M)^{-1} *_{\mathrm{v}} r \ge 0$. -/
theorem one_sub_smul_inv_mulVec_nonneg {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r : S → ℝ} (hr : ∀ s, 0 ≤ r s) (s : S) :
    0 ≤ ((1 - γ • M)⁻¹ *ᵥ r) s :=
  sum_nonneg fun s' _ ↦ mul_nonneg (one_sub_smul_inv_apply_nonneg hM hγ₀ hγ₁ s s') (hr s')

/-- Monotonicity: $r_1 \le r_2 \implies (1 - \gamma M)^{-1} *_{\mathrm{v}} r_1 \le
(1 - \gamma M)^{-1} *_{\mathrm{v}} r_2$. -/
theorem one_sub_smul_inv_mulVec_mono {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₁ r₂ : S → ℝ} (hr : r₁ ≤ r₂) :
    (1 - γ • M)⁻¹ *ᵥ r₁ ≤ (1 - γ • M)⁻¹ *ᵥ r₂ :=
  fun s ↦ sum_le_sum fun s' _ ↦
    mul_le_mul_of_nonneg_left (hr s') (one_sub_smul_inv_apply_nonneg hM hγ₀ hγ₁ s s')

/-- Constant-vector evaluation $(1 - \gamma M)^{-1} *_{\mathrm{v}} (c \mathbf{1}) =
(c / (1 - \gamma)) \mathbf{1}$. -/
theorem one_sub_smul_inv_mulVec_const {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (c : ℝ) :
    (1 - γ • M)⁻¹ *ᵥ (fun _ ↦ c) = fun _ ↦ c / (1 - γ) := by
  ext s
  simp only [mulVec, dotProduct, ← sum_mul, sum_one_sub_smul_inv_eq hM hγ₀ hγ₁ s, div_eq_inv_mul]

/-- Discounted state visitation distribution
$d_s^{x, y}(s') = (1 - \gamma)(1 - \gamma P_{x, y})^{-1}(s, s')$. -/
noncomputable def mgVisitationDist [Fintype A] [Fintype B] (P : S → A → B → S → ℝ) (γ : ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) (s s' : S) : ℝ :=
  (1 - γ) * (1 - γ • mgPolicyTransitionMatrix P x y)⁻¹ s s'

lemma mgVisitationDist_def [Fintype A] [Fintype B] (P : S → A → B → S → ℝ) (γ : ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) :
    mgVisitationDist P γ x y =
      fun s s' ↦ (1 - γ) * (1 - γ • mgPolicyTransitionMatrix P x y)⁻¹ s s' := rfl

@[simp, grind =]
lemma mgVisitationDist_apply [Fintype A] [Fintype B] (P : S → A → B → S → ℝ) (γ : ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) (s s' : S) :
    mgVisitationDist P γ x y s s' = (1 - γ) * (1 - γ • mgPolicyTransitionMatrix P x y)⁻¹ s s' :=
  rfl

/-- The discounted visitation distribution $d_s^{x, y}$ is a probability distribution on $S$. -/
theorem isProbDist_mgVisitationDist [Fintype A] [Fintype B] {P : S → A → B → S → ℝ}
    (hP : IsMarkovGameKernel P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {x : Matrix S A ℝ}
    {y : Matrix S B ℝ} (hx : IsStochasticMatrix x) (hy : IsStochasticMatrix y) (s : S) :
    IsProbDist (mgVisitationDist P γ x y s) := by
  have hM := isStochasticMatrix_mgPolicyTransitionMatrix hP hx hy
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  refine isProbDist_iff.mpr ⟨fun s' ↦
    mul_nonneg h1γ.le (one_sub_smul_inv_apply_nonneg hM hγ₀ hγ₁ s s'), ?_⟩
  simp only [mgVisitationDist_apply, ← mul_sum, sum_one_sub_smul_inv_eq hM hγ₀ hγ₁ s]
  exact mul_inv_cancel₀ h1γ.ne'

/-- Visitation expectation identity $\sum_{s'} d_s^{x, y}(s') f(s') =
(1 - \gamma)((1 - \gamma P_{x, y})^{-1} *_{\mathrm{v}} f)(s)$. -/
theorem sum_mgVisitationDist_mul [Fintype A] [Fintype B] (P : S → A → B → S → ℝ) (γ : ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) (f : S → ℝ) (s : S) :
    ∑ s', mgVisitationDist P γ x y s s' * f s' =
      (1 - γ) * ((1 - γ • mgPolicyTransitionMatrix P x y)⁻¹ *ᵥ f) s := by
  simp only [mgVisitationDist_apply, mulVec, dotProduct, mul_sum, mul_assoc]

end NeumannResolvent

/-! ### 3. Regularized policy value, Performance Difference Lemma, and `τ`-perturbation -/

section RegularizedPolicyEvaluation

open Finset Matrix

variable {S A B : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]

/-- Infinite-horizon discounted regularized policy value function
$V_\tau^{x, y} = (1 - \gamma P_{x, y})^{-1} *_{\mathrm{v}} (c_{x, y} + \tau h_{x, y})$. -/
noncomputable def mgRegPolicyValue (P : S → A → B → S → ℝ) (c : S → A → B → ℝ)
    (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ) (γ τ : ℝ) (x : Matrix S A ℝ) (y : Matrix S B ℝ) :
    S → ℝ :=
  (1 - γ • mgPolicyTransitionMatrix P x y)⁻¹ *ᵥ (mgPolicyCost c x y + τ • mgRegTerm wA wB x y)

lemma mgRegPolicyValue_def (P : S → A → B → S → ℝ) (c : S → A → B → ℝ) (wA : (A → ℝ) → ℝ)
    (wB : (B → ℝ) → ℝ) (γ τ : ℝ) (x : Matrix S A ℝ) (y : Matrix S B ℝ) :
    mgRegPolicyValue P c wA wB γ τ x y =
      (1 - γ • mgPolicyTransitionMatrix P x y)⁻¹ *ᵥ
        (mgPolicyCost c x y + τ • mgRegTerm wA wB x y) := rfl

/-- Regularized Bellman policy evaluation equation for `mgRegPolicyValue`. -/
theorem mgRegPolicyValue_bellman_eq {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (c : S → A → B → ℝ) (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (τ : ℝ) {x : Matrix S A ℝ} {y : Matrix S B ℝ} (hx : IsStochasticMatrix x)
    (hy : IsStochasticMatrix y) (s : S) :
    mgRegPolicyValue P c wA wB γ τ x y s = mgPolicyCost c x y s + τ * mgRegTerm wA wB x y s +
      γ * ∑ s', mgPolicyTransitionMatrix P x y s s' * mgRegPolicyValue P c wA wB γ τ x y s' := by
  have hM := isStochasticMatrix_mgPolicyTransitionMatrix hP hx hy
  have hdet :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_isStochasticMatrix hM hγ₀ hγ₁)
  have hmul : (1 - γ • mgPolicyTransitionMatrix P x y) *ᵥ mgRegPolicyValue P c wA wB γ τ x y =
      mgPolicyCost c x y + τ • mgRegTerm wA wB x y := by
    rw [mgRegPolicyValue_def, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hmul
  have hs := congr_fun hmul s
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mulVec, dotProduct] at hs
  linarith

/-- Summability of the discounted trajectory series for `mgRegPolicyValue`. -/
theorem summable_mgRegPolicyValue {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (c : S → A → B → ℝ) (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (τ : ℝ) {x : Matrix S A ℝ} {y : Matrix S B ℝ} (hx : IsStochasticMatrix x)
    (hy : IsStochasticMatrix y) (s : S) :
    Summable (fun t : ℕ ↦ γ ^ t *
      (((mgPolicyTransitionMatrix P x y) ^ t) *ᵥ
        (mgPolicyCost c x y + τ • mgRegTerm wA wB x y)) s) :=
  summable_one_sub_smul_inv_mulVec
    (isStochasticMatrix_mgPolicyTransitionMatrix hP hx hy) hγ₀ hγ₁ _ s

/-- Infinite-horizon discounted series representation of `mgRegPolicyValue`. -/
theorem mgRegPolicyValue_eq_tsum {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (c : S → A → B → ℝ) (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (τ : ℝ) {x : Matrix S A ℝ} {y : Matrix S B ℝ} (hx : IsStochasticMatrix x)
    (hy : IsStochasticMatrix y) (s : S) :
    mgRegPolicyValue P c wA wB γ τ x y s = ∑' t : ℕ, γ ^ t *
      (((mgPolicyTransitionMatrix P x y) ^ t) *ᵥ
        (mgPolicyCost c x y + τ • mgRegTerm wA wB x y)) s :=
  one_sub_smul_inv_mulVec_eq_tsum (isStochasticMatrix_mgPolicyTransitionMatrix hP hx hy) hγ₀ hγ₁ _ s

private lemma mgRegPolicyValue_sub_vec_eq {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (c : S → A → B → ℝ) (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (τ : ℝ) {x' : Matrix S A ℝ} {y' : Matrix S B ℝ} (hx' : IsStochasticMatrix x')
    (hy' : IsStochasticMatrix y') (v : S → ℝ) :
    mgRegPolicyValue P c wA wB γ τ x' y' - v =
      (1 - γ • mgPolicyTransitionMatrix P x' y')⁻¹ *ᵥ
        (mgPolicyCost c x' y' + τ • mgRegTerm wA wB x' y' +
          γ • (mgPolicyTransitionMatrix P x' y' *ᵥ v) - v) := by
  let M' := mgPolicyTransitionMatrix P x' y'
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_of_isStochasticMatrix
      (isStochasticMatrix_mgPolicyTransitionMatrix hP hx' hy') hγ₀ hγ₁)
  have hv : (1 - γ • M')⁻¹ *ᵥ ((1 - γ • M') *ᵥ v) = v := by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
  have hsub : mgPolicyCost c x' y' + τ • mgRegTerm wA wB x' y' + γ • (M' *ᵥ v) - v =
      (mgPolicyCost c x' y' + τ • mgRegTerm wA wB x' y') - (1 - γ • M') *ᵥ v := by
    ext s; simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply]; ring
  rw [hsub, mulVec_sub, hv, mgRegPolicyValue_def]

/-- **Performance Difference Lemma** (resolvent form). -/
theorem mgRegPolicyValue_sub_eq {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (c : S → A → B → ℝ) (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (τ : ℝ) (x : Matrix S A ℝ) (y : Matrix S B ℝ) {x' : Matrix S A ℝ}
    {y' : Matrix S B ℝ} (hx' : IsStochasticMatrix x') (hy' : IsStochasticMatrix y') :
    mgRegPolicyValue P c wA wB γ τ x' y' - mgRegPolicyValue P c wA wB γ τ x y =
      (1 - γ • mgPolicyTransitionMatrix P x' y')⁻¹ *ᵥ
        (mgPolicyCost c x' y' + τ • mgRegTerm wA wB x' y' +
          γ • (mgPolicyTransitionMatrix P x' y' *ᵥ mgRegPolicyValue P c wA wB γ τ x y) -
          mgRegPolicyValue P c wA wB γ τ x y) :=
  mgRegPolicyValue_sub_vec_eq hP c wA wB hγ₀ hγ₁ τ hx' hy' (mgRegPolicyValue P c wA wB γ τ x y)

/-- **Performance Difference Lemma** (discounted visitation distribution form). -/
theorem mgRegPolicyValue_sub_eq_visitation {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (c : S → A → B → ℝ) (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (τ : ℝ) (x : Matrix S A ℝ) (y : Matrix S B ℝ) {x' : Matrix S A ℝ}
    {y' : Matrix S B ℝ} (hx' : IsStochasticMatrix x') (hy' : IsStochasticMatrix y') (s : S) :
    mgRegPolicyValue P c wA wB γ τ x' y' s - mgRegPolicyValue P c wA wB γ τ x y s =
      (1 - γ)⁻¹ * ∑ s', mgVisitationDist P γ x' y' s s' *
        ((∑ a, ∑ b, x' s' a * y' s' b *
            mgQValue P c γ (mgRegPolicyValue P c wA wB γ τ x y) s' a b +
          τ * (wA (x' s') - wB (y' s'))) - mgRegPolicyValue P c wA wB γ τ x y s') := by
  rw [sum_mgVisitationDist_mul, ← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr hγ₁).ne', one_mul]
  have hpdl := congr_fun (mgRegPolicyValue_sub_eq hP c wA wB hγ₀ hγ₁ τ x y hx' hy') s
  rw [Pi.sub_apply] at hpdl; rw [hpdl]; congr 1; ext s'
  rw [stage_bilinear_mgQValue_eq]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mgRegTerm_apply]; ring

private lemma mgRegPolicyValue_sub_tau (P : S → A → B → S → ℝ) (c : S → A → B → ℝ)
    (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ) (γ τ τ' : ℝ) (x : Matrix S A ℝ) (y : Matrix S B ℝ) :
    mgRegPolicyValue P c wA wB γ τ x y - mgRegPolicyValue P c wA wB γ τ' x y =
      (1 - γ • mgPolicyTransitionMatrix P x y)⁻¹ *ᵥ ((τ - τ') • mgRegTerm wA wB x y) := by
  rw [mgRegPolicyValue_def, mgRegPolicyValue_def, ← mulVec_sub]
  congr 1; ext s; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Asymmetric one-sided regularization perturbation bounds:
$-(\tau D_B / (1 - \gamma)) \le V_\tau^{x, y}(s) - V_0^{x, y}(s) \le \tau D_A / (1 - \gamma)$. -/
theorem mgRegPolicyValue_sub_le_of_bounds {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (c : S → A → B → ℝ) {wA : (A → ℝ) → ℝ} {wB : (B → ℝ) → ℝ} {DA DB : ℝ}
    (hwA : ∀ p, IsProbDist p → 0 ≤ wA p ∧ wA p ≤ DA)
    (hwB : ∀ q, IsProbDist q → 0 ≤ wB q ∧ wB q ≤ DB)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {τ : ℝ} (hτ : 0 ≤ τ)
    {x : Matrix S A ℝ} {y : Matrix S B ℝ} (hx : IsStochasticMatrix x)
    (hy : IsStochasticMatrix y) (s : S) :
    -(τ * DB / (1 - γ)) ≤
        mgRegPolicyValue P c wA wB γ τ x y s - mgRegPolicyValue P c wA wB γ 0 x y s ∧
      mgRegPolicyValue P c wA wB γ τ x y s - mgRegPolicyValue P c wA wB γ 0 x y s ≤
        τ * DA / (1 - γ) := by
  have hM := isStochasticMatrix_mgPolicyTransitionMatrix hP hx hy
  have hdiff := congr_fun (mgRegPolicyValue_sub_tau P c wA wB γ τ 0 x y) s
  rw [Pi.sub_apply, sub_zero] at hdiff
  have hlow : (fun _ : S ↦ -(τ * DB)) ≤ τ • mgRegTerm wA wB x y := fun s' ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, mgRegTerm_apply]
    nlinarith [hwA (x s') (hx.isProbDist s'), hwB (y s') (hy.isProbDist s')]
  have hhigh : τ • mgRegTerm wA wB x y ≤ fun _ : S ↦ τ * DA := fun s' ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, mgRegTerm_apply]
    nlinarith [hwA (x s') (hx.isProbDist s'), hwB (y s') (hy.isProbDist s')]
  have hmono₁ := one_sub_smul_inv_mulVec_mono hM hγ₀ hγ₁ hlow s
  have hmono₂ := one_sub_smul_inv_mulVec_mono hM hγ₀ hγ₁ hhigh s
  rw [one_sub_smul_inv_mulVec_const hM hγ₀ hγ₁, neg_div] at hmono₁
  rw [one_sub_smul_inv_mulVec_const hM hγ₀ hγ₁] at hmono₂
  exact ⟨hdiff.symm ▸ hmono₁, hdiff.symm ▸ hmono₂⟩

/-- Lipschitz perturbation bound
$\|V_\tau^{x, y} - V_{\tau'}^{x, y}\|_\infty \le |\tau - \tau'|\,(D_A + D_B) / (1 - \gamma)$. -/
theorem norm_mgRegPolicyValue_tau_sub_le {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (c : S → A → B → ℝ) {wA : (A → ℝ) → ℝ} {wB : (B → ℝ) → ℝ} {DA DB : ℝ} (hDA : 0 ≤ DA)
    (hDB : 0 ≤ DB) (hwA : ∀ p, IsProbDist p → 0 ≤ wA p ∧ wA p ≤ DA)
    (hwB : ∀ q, IsProbDist q → 0 ≤ wB q ∧ wB q ≤ DB) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (τ τ' : ℝ) {x : Matrix S A ℝ} {y : Matrix S B ℝ} (hx : IsStochasticMatrix x)
    (hy : IsStochasticMatrix y) :
    ‖mgRegPolicyValue P c wA wB γ τ x y - mgRegPolicyValue P c wA wB γ τ' x y‖ ≤
      |τ - τ'| * (DA + DB) / (1 - γ) := by
  have hM := isStochasticMatrix_mgPolicyTransitionMatrix hP hx hy
  have hreg : ‖mgRegTerm wA wB x y‖ ≤ DA + DB :=
    (pi_norm_le_iff_of_nonneg (add_nonneg hDA hDB)).mpr fun s ↦ by
      rw [Real.norm_eq_abs, mgRegTerm_apply, abs_le]
      exact ⟨by linarith [(hwA (x s) (hx.isProbDist s)).1, (hwB (y s) (hy.isProbDist s)).2],
        by linarith [(hwA (x s) (hx.isProbDist s)).2, (hwB (y s) (hy.isProbDist s)).1]⟩
  rw [mgRegPolicyValue_sub_tau, mulVec_smul, norm_smul, Real.norm_eq_abs, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_one_sub_smul_inv_mulVec_le hM hγ₀ hγ₁ _).trans
    (div_le_div_of_nonneg_right hreg (sub_nonneg.mpr hγ₁.le))) (abs_nonneg _)

end RegularizedPolicyEvaluation

/-! ### 4. Shapley Bellman contraction, optimal value `V*`, strong duality, and duality gap -/

section BellmanDef

variable {S A B : Type*} [Fintype S]

/-- Shapley stage-value Bellman operator $(T_\Phi v)(s) = \Phi(Q_v(s))$. -/
def mgBellmanOp (P : S → A → B → S → ℝ) (c : S → A → B → ℝ) (γ : ℝ) (Φ : Matrix A B ℝ → ℝ)
    (v : S → ℝ) (s : S) : ℝ := Φ (mgQValue P c γ v s)

lemma mgBellmanOp_def (P : S → A → B → S → ℝ) (c : S → A → B → ℝ) (γ : ℝ) (Φ : Matrix A B ℝ → ℝ)
    (v : S → ℝ) : mgBellmanOp P c γ Φ v = fun s ↦ Φ (mgQValue P c γ v s) := rfl

@[simp, grind =]
lemma mgBellmanOp_apply (P : S → A → B → S → ℝ) (c : S → A → B → ℝ) (γ : ℝ)
    (Φ : Matrix A B ℝ → ℝ) (v : S → ℝ) (s : S) :
    mgBellmanOp P c γ Φ v s = Φ (mgQValue P c γ v s) := rfl

end BellmanDef

section ShapleyBellmanAndDuality

open Finset Matrix Filter Topology
open scoped Matrix.Norms.Elementwise NNReal

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]

/-- Under `Matrix.Norms.Elementwise`, `mgBellmanOp P c γ Φ` is a $\gamma$-contraction when $P$ is a
Markov game kernel, $0 \le \gamma < 1$, and $\Phi$ is $1$-Lipschitz. -/
theorem contractingWith_mgBellmanOp {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (c : S → A → B → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Φ : Matrix A B ℝ → ℝ}
    (hΦ : ∀ M₁ M₂, |Φ M₁ - Φ M₂| ≤ ‖M₁ - M₂‖) :
    ContractingWith ⟨γ, hγ₀⟩ (mgBellmanOp P c γ Φ) := by
  refine ⟨by exact_mod_cast hγ₁, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hγ₀ dist_nonneg)).mpr fun s ↦ ?_
  rw [Real.dist_eq, mgBellmanOp_apply, mgBellmanOp_apply]
  exact (hΦ _ _).trans (by simpa only [dist_eq_norm] using norm_mgQValue_sub_le hP c hγ₀ v₁ v₂ s)

/-- Optimal discounted Markov game value $V^*_\Phi : S \to \mathbb{R}$, defined as the unique
Banach fixed point of `mgBellmanOp P c γ Φ` in the contractive regime (and `0` otherwise). -/
noncomputable def mgOptimalValue (P : S → A → B → S → ℝ) (c : S → A → B → ℝ) (γ : ℝ)
    (Φ : Matrix A B ℝ → ℝ) : S → ℝ := by
  classical
  exact if h : IsMarkovGameKernel P ∧ 0 ≤ γ ∧ γ < 1 ∧ ∀ M₁ M₂, |Φ M₁ - Φ M₂| ≤ ‖M₁ - M₂‖ then
    (contractingWith_mgBellmanOp h.1 c h.2.1 h.2.2.1 h.2.2.2).fixedPoint (mgBellmanOp P c γ Φ)
  else 0

lemma mgOptimalValue_eq_fixedPoint {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (c : S → A → B → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Φ : Matrix A B ℝ → ℝ}
    (hΦ : ∀ M₁ M₂, |Φ M₁ - Φ M₂| ≤ ‖M₁ - M₂‖) :
    mgOptimalValue P c γ Φ =
      (contractingWith_mgBellmanOp hP c hγ₀ hγ₁ hΦ).fixedPoint (mgBellmanOp P c γ Φ) :=
  dite_eq_left ⟨hP, hγ₀, hγ₁, hΦ⟩

lemma mgOptimalValue_of_not (P : S → A → B → S → ℝ) (c : S → A → B → ℝ) (γ : ℝ)
    (Φ : Matrix A B ℝ → ℝ)
    (h : ¬ (IsMarkovGameKernel P ∧ 0 ≤ γ ∧ γ < 1 ∧ ∀ M₁ M₂, |Φ M₁ - Φ M₂| ≤ ‖M₁ - M₂‖)) :
    mgOptimalValue P c γ Φ = 0 := dite_eq_right h

/-- Bellman fixed-point equation $T_\Phi V^*_\Phi = V^*_\Phi$. -/
theorem mgBellmanOp_mgOptimalValue {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (c : S → A → B → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Φ : Matrix A B ℝ → ℝ}
    (hΦ : ∀ M₁ M₂, |Φ M₁ - Φ M₂| ≤ ‖M₁ - M₂‖) :
    mgBellmanOp P c γ Φ (mgOptimalValue P c γ Φ) = mgOptimalValue P c γ Φ := by
  rw [mgOptimalValue_eq_fixedPoint hP c hγ₀ hγ₁ hΦ]
  exact (contractingWith_mgBellmanOp hP c hγ₀ hγ₁ hΦ).fixedPoint_isFixedPt

/-- Uniqueness of the Shapley Bellman fixed point. -/
theorem eq_mgOptimalValue_of_fixedPt {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (c : S → A → B → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Φ : Matrix A B ℝ → ℝ}
    (hΦ : ∀ M₁ M₂, |Φ M₁ - Φ M₂| ≤ ‖M₁ - M₂‖) {v : S → ℝ} (hv : mgBellmanOp P c γ Φ v = v) :
    v = mgOptimalValue P c γ Φ := by
  rw [mgOptimalValue_eq_fixedPoint hP c hγ₀ hγ₁ hΦ]
  exact (contractingWith_mgBellmanOp hP c hγ₀ hγ₁ hΦ).fixedPoint_unique hv

/-- Value-iteration convergence $T_\Phi^{[n]} v_0 \to V^*_\Phi$. -/
theorem tendsto_iterate_mgBellmanOp {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (c : S → A → B → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Φ : Matrix A B ℝ → ℝ}
    (hΦ : ∀ M₁ M₂, |Φ M₁ - Φ M₂| ≤ ‖M₁ - M₂‖) (v₀ : S → ℝ) :
    Tendsto (fun n : ℕ ↦ (mgBellmanOp P c γ Φ)^[n] v₀) atTop (𝓝 (mgOptimalValue P c γ Φ)) := by
  rw [mgOptimalValue_eq_fixedPoint hP c hγ₀ hγ₁ hΦ]
  exact (contractingWith_mgBellmanOp hP c hγ₀ hγ₁ hΦ).tendsto_iterate_fixedPoint v₀

-- Lean v4.35 Mathlib has no `Matrix.norm_apply_le_norm` for the elementwise norm;
-- the entry bound is the Pi sup-norm bound applied twice (row, then entry).
private lemma matrix_norm_apply_le_norm (M : Matrix A B ℝ) (a : A) (b : B) :
    ‖M a b‖ ≤ ‖M‖ :=
  (norm_le_pi_norm (f := M a) b).trans (norm_le_pi_norm (f := M) a)

private lemma bilinear_sub_le_norm (M₁ M₂ : Matrix A B ℝ) {p : A → ℝ} {q : B → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    (∑ a, ∑ b, p a * M₁ a b * q b) - (∑ a, ∑ b, p a * M₂ a b * q b) ≤ ‖M₁ - M₂‖ := by
  rw [← sum_sub_distrib]
  have h1 : ∑ a, (∑ b, p a * M₁ a b * q b - ∑ b, p a * M₂ a b * q b) =
      ∑ a, ∑ b, p a * (M₁ a b - M₂ a b) * q b :=
    sum_congr rfl fun _ _ ↦ by rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [h1]
  refine (sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs, Matrix.sub_apply] using
        matrix_norm_apply_le_norm (M₁ - M₂) a b)) (hp.nonneg a))
    (hq.nonneg b)).trans_eq ?_
  have h2 : ∑ a, ∑ b, p a * ‖M₁ - M₂‖ * q b = ∑ a, p a * ‖M₁ - M₂‖ * ∑ b, q b :=
    sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
  rw [h2]; simp only [hq.sum_eq_one, mul_one, ← sum_mul, hp.sum_eq_one, one_mul]

/-- Any stage functional $\Phi$ realized by saddle points on $\Delta_A \times \Delta_B$ of the
regularized stage game is $1$-Lipschitz under `Matrix.Norms.Elementwise`. -/
theorem abs_sub_le_norm_of_stage_saddle {wA : (A → ℝ) → ℝ} {wB : (B → ℝ) → ℝ} {τ : ℝ}
    {Φ : Matrix A B ℝ → ℝ}
    (hstage : ∀ M : Matrix A B ℝ, ∃ p, IsProbDist p ∧ ∃ q, IsProbDist q ∧
      IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
        (fun p q ↦ (∑ a, ∑ b, p a * M a b * q b) + τ * wA p - τ * wB q) p q ∧
      (∑ a, ∑ b, p a * M a b * q b) + τ * wA p - τ * wB q = Φ M)
    (M₁ M₂ : Matrix A B ℝ) : |Φ M₁ - Φ M₂| ≤ ‖M₁ - M₂‖ := by
  have hbound : ∀ N₁ N₂ : Matrix A B ℝ, Φ N₁ - Φ N₂ ≤ ‖N₁ - N₂‖ := fun N₁ N₂ ↦ by
    obtain ⟨_, _, q₁, hq₁, hs₁, hv₁⟩ := hstage N₁
    obtain ⟨p₂, hp₂, _, _, hs₂, hv₂⟩ := hstage N₂
    linarith [hv₁.symm.trans_le (hs₁ p₂ hp₂ q₁ hq₁), (hs₂ p₂ hp₂ q₁ hq₁).trans_eq hv₂,
      bilinear_sub_le_norm N₁ N₂ hp₂ hq₁]
  exact abs_sub_le_iff.mpr ⟨hbound M₁ M₂, norm_sub_rev M₁ M₂ ▸ hbound M₂ M₁⟩

private lemma exists_abs_mgRegPolicyValue_le [DecidableEq S] {P : S → A → B → S → ℝ}
    (hP : IsMarkovGameKernel P) (c : S → A → B → ℝ) {wA : (A → ℝ) → ℝ} {wB : (B → ℝ) → ℝ}
    (hwA : ∃ CA, ∀ p, IsProbDist p → |wA p| ≤ CA) (hwB : ∃ CB, ∀ q, IsProbDist q → |wB q| ≤ CB)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (τ : ℝ) :
    ∃ C, ∀ ⦃x y⦄, IsStochasticMatrix x → IsStochasticMatrix y → ∀ s,
      |mgRegPolicyValue P c wA wB γ τ x y s| ≤ C := by
  obtain ⟨CA, hCA⟩ := hwA; obtain ⟨CB, hCB⟩ := hwB
  let Cc := ‖fun sab : S × A × B ↦ c sab.1 sab.2.1 sab.2.2‖
  refine ⟨(Cc + |τ| * (max CA 0 + max CB 0)) / (1 - γ), fun x y hx hy s ↦ ?_⟩
  have hc_le : ∀ s a b, |c s a b| ≤ Cc := fun s a b ↦ Real.norm_eq_abs (c s a b) ▸
    norm_le_pi_norm (fun sab : S × A × B ↦ c sab.1 sab.2.1 sab.2.2) (s, a, b)
  have hr : ‖mgPolicyCost c x y + τ • mgRegTerm wA wB x y‖ ≤
      Cc + |τ| * (max CA 0 + max CB 0) :=
    (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg (abs_nonneg _)
      (add_nonneg (le_max_right _ _) (le_max_right _ _))))).mpr fun u ↦ by
      rw [Real.norm_eq_abs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mgRegTerm_apply]
      exact (abs_add_le _ _).trans (add_le_add (abs_mgPolicyCost_le hx hy hc_le u)
        ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
          ((hCA (x u) (hx.isProbDist u)).trans (le_max_left CA 0))
          ((hCB (y u) (hy.isProbDist u)).trans (le_max_left CB 0)))) (abs_nonneg τ))))
  exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (mgRegPolicyValue P c wA wB γ τ x y) s).trans
    ((norm_one_sub_smul_inv_mulVec_le (isStochasticMatrix_mgPolicyTransitionMatrix hP hx hy)
      hγ₀ hγ₁ _).trans (div_le_div_of_nonneg_right hr (sub_nonneg.mpr hγ₁.le)))

private lemma bddAbove_mgRegPolicyValue_row [DecidableEq S] {P : S → A → B → S → ℝ}
    (hP : IsMarkovGameKernel P) (c : S → A → B → ℝ) {wA : (A → ℝ) → ℝ} {wB : (B → ℝ) → ℝ}
    (hwA : ∃ CA, ∀ p, IsProbDist p → |wA p| ≤ CA) (hwB : ∃ CB, ∀ q, IsProbDist q → |wB q| ≤ CB)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (τ : ℝ) {x : Matrix S A ℝ} (hx : IsStochasticMatrix x)
    (s : S) : BddAbove ((fun y' ↦ mgRegPolicyValue P c wA wB γ τ x y' s) ''
      {y' | IsStochasticMatrix y'}) := by
  obtain ⟨C, hC⟩ := exists_abs_mgRegPolicyValue_le hP c hwA hwB hγ₀ hγ₁ τ
  exact ⟨C, by rintro _ ⟨y', hy', rfl⟩; exact (le_abs_self _).trans (hC hx hy' s)⟩

private lemma bddBelow_mgRegPolicyValue_col [DecidableEq S] {P : S → A → B → S → ℝ}
    (hP : IsMarkovGameKernel P) (c : S → A → B → ℝ) {wA : (A → ℝ) → ℝ} {wB : (B → ℝ) → ℝ}
    (hwA : ∃ CA, ∀ p, IsProbDist p → |wA p| ≤ CA) (hwB : ∃ CB, ∀ q, IsProbDist q → |wB q| ≤ CB)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (τ : ℝ) {y : Matrix S B ℝ} (hy : IsStochasticMatrix y)
    (s : S) : BddBelow ((fun x' ↦ mgRegPolicyValue P c wA wB γ τ x' y s) ''
      {x' | IsStochasticMatrix x'}) := by
  obtain ⟨C, hC⟩ := exists_abs_mgRegPolicyValue_le hP c hwA hwB hγ₀ hγ₁ τ
  exact ⟨-C, by rintro _ ⟨x', hx', rfl⟩; exact neg_le_of_abs_le (hC hx' hy s)⟩

/-- **Shapley Strong Duality Theorem**: stationary saddle-point policies $(x^*, y^*)$ exist and
realize both `GameTheory.minimaxValue` and `GameTheory.maximinValue` as $V^*_\Phi(s)$ at every
state $s \in S$. -/
theorem exists_stationary_saddle_of_stage_saddle [DecidableEq S] {P : S → A → B → S → ℝ}
    (hP : IsMarkovGameKernel P) (c : S → A → B → ℝ) {wA : (A → ℝ) → ℝ} {wB : (B → ℝ) → ℝ}
    (hwA : ∃ CA, ∀ p, IsProbDist p → |wA p| ≤ CA) (hwB : ∃ CB, ∀ q, IsProbDist q → |wB q| ≤ CB)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (τ : ℝ) {Φ : Matrix A B ℝ → ℝ}
    (hstage : ∀ M : Matrix A B ℝ, ∃ p, IsProbDist p ∧ ∃ q, IsProbDist q ∧
      IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
        (fun p q ↦ (∑ a, ∑ b, p a * M a b * q b) + τ * wA p - τ * wB q) p q ∧
      (∑ a, ∑ b, p a * M a b * q b) + τ * wA p - τ * wB q = Φ M) :
    ∃ xstar : Matrix S A ℝ, ∃ ystar : Matrix S B ℝ,
      IsStochasticMatrix xstar ∧ IsStochasticMatrix ystar ∧
      mgRegPolicyValue P c wA wB γ τ xstar ystar = mgOptimalValue P c γ Φ ∧
      (∀ s : S, IsSaddlePointOn {x | IsStochasticMatrix x} {y | IsStochasticMatrix y}
        (fun x y ↦ mgRegPolicyValue P c wA wB γ τ x y s) xstar ystar) ∧
      (∀ s : S,
        GameTheory.minimaxValue {x | IsStochasticMatrix x} {y | IsStochasticMatrix y}
            (fun x y ↦ mgRegPolicyValue P c wA wB γ τ x y s) = mgOptimalValue P c γ Φ s ∧
          GameTheory.maximinValue {x | IsStochasticMatrix x} {y | IsStochasticMatrix y}
            (fun x y ↦ mgRegPolicyValue P c wA wB γ τ x y s) = mgOptimalValue P c γ Φ s) := by
  classical
  have hΦ := abs_sub_le_norm_of_stage_saddle hstage
  let Vstar := mgOptimalValue P c γ Φ
  have hbell := congr_fun (mgBellmanOp_mgOptimalValue hP c hγ₀ hγ₁ hΦ)
  let xstar : Matrix S A ℝ := Matrix.of fun s ↦ Classical.choose (hstage (mgQValue P c γ Vstar s))
  let ystar : Matrix S B ℝ := Matrix.of fun s ↦
    Classical.choose (Classical.choose_spec (hstage (mgQValue P c γ Vstar s))).2
  have hx_spec : ∀ s : S, IsProbDist (xstar s) ∧ IsProbDist (ystar s) ∧
      IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
        (fun p q ↦ (∑ a, ∑ b, p a * mgQValue P c γ Vstar s a b * q b) + τ * wA p - τ * wB q)
        (xstar s) (ystar s) ∧
      (∑ a, ∑ b, xstar s a * mgQValue P c γ Vstar s a b * ystar s b) +
        τ * wA (xstar s) - τ * wB (ystar s) = Vstar s := fun s ↦ by
    have hp := Classical.choose_spec (hstage (mgQValue P c γ Vstar s))
    have hq := Classical.choose_spec hp.2
    exact ⟨hp.1, hq.1, hq.2.1, hq.2.2.trans (hbell s)⟩
  have hxstar : IsStochasticMatrix xstar :=
    isStochasticMatrix_iff_forall_isProbDist.mpr fun s ↦ (hx_spec s).1
  have hystar : IsStochasticMatrix ystar :=
    isStochasticMatrix_iff_forall_isProbDist.mpr fun s ↦ (hx_spec s).2.1
  have hval : mgRegPolicyValue P c wA wB γ τ xstar ystar = Vstar := by
    have hzero : mgPolicyCost c xstar ystar + τ • mgRegTerm wA wB xstar ystar +
        γ • (mgPolicyTransitionMatrix P xstar ystar *ᵥ Vstar) - Vstar = 0 := by
      ext s
      rw [Pi.sub_apply, ← stage_payoff_mgQValue_eq, (hx_spec s).2.2.2, sub_self, Pi.zero_apply]
    have hpdl := mgRegPolicyValue_sub_vec_eq hP c wA wB hγ₀ hγ₁ τ hxstar hystar Vstar
    rw [hzero, mulVec_zero, sub_eq_zero] at hpdl; exact hpdl
  have hsaddle : ∀ s : S, IsSaddlePointOn {x | IsStochasticMatrix x} {y | IsStochasticMatrix y}
      (fun x y ↦ mgRegPolicyValue P c wA wB γ τ x y s) xstar ystar := fun s x hx y hy ↦ by
    have hle_V : mgRegPolicyValue P c wA wB γ τ xstar y s ≤ Vstar s := by
      have hM := isStochasticMatrix_mgPolicyTransitionMatrix hP hxstar hy
      have hneg : mgPolicyCost c xstar y + τ • mgRegTerm wA wB xstar y +
          γ • (mgPolicyTransitionMatrix P xstar y *ᵥ Vstar) - Vstar ≤ 0 := fun s' ↦ by
        rw [Pi.sub_apply, Pi.zero_apply, sub_nonpos, ← stage_payoff_mgQValue_eq,
          ← (hx_spec s').2.2.2]
        exact (hx_spec s').2.2.1 (xstar s') (hx_spec s').1 (y s') (hy.isProbDist s')
      have hmono := one_sub_smul_inv_mulVec_mono hM hγ₀ hγ₁ hneg s
      have hpdl := congr_fun (mgRegPolicyValue_sub_vec_eq hP c wA wB hγ₀ hγ₁ τ hxstar hy Vstar) s
      rw [mulVec_zero, Pi.zero_apply] at hmono; rw [Pi.sub_apply] at hpdl; linarith
    have hV_le : Vstar s ≤ mgRegPolicyValue P c wA wB γ τ x ystar s := by
      have hM := isStochasticMatrix_mgPolicyTransitionMatrix hP hx hystar
      have hpos : ∀ s', 0 ≤ (mgPolicyCost c x ystar + τ • mgRegTerm wA wB x ystar +
          γ • (mgPolicyTransitionMatrix P x ystar *ᵥ Vstar) - Vstar) s' := fun s' ↦ by
        rw [Pi.sub_apply, sub_nonneg, ← stage_payoff_mgQValue_eq, ← (hx_spec s').2.2.2]
        exact (hx_spec s').2.2.1 (x s') (hx.isProbDist s') (ystar s') (hx_spec s').2.1
      have hnn := one_sub_smul_inv_mulVec_nonneg hM hγ₀ hγ₁ hpos s
      have hpdl := congr_fun (mgRegPolicyValue_sub_vec_eq hP c wA wB hγ₀ hγ₁ τ hx hystar Vstar) s
      rw [Pi.sub_apply] at hpdl; linarith
    exact hle_V.trans hV_le
  refine ⟨xstar, ystar, hxstar, hystar, hval, hsaddle, fun s ↦ ?_⟩
  have hVs := congr_fun hval s
  exact ⟨(GameTheory.minimaxValue_eq_of_isSaddlePointOn
      (X := {x | IsStochasticMatrix x}) (Y := {y | IsStochasticMatrix y})
      hxstar hystar (hsaddle s)
      (fun _ hx ↦ bddAbove_mgRegPolicyValue_row hP c hwA hwB hγ₀ hγ₁ τ hx s)).trans hVs,
    (GameTheory.maximinValue_eq_of_isSaddlePointOn
      (X := {x | IsStochasticMatrix x}) (Y := {y | IsStochasticMatrix y})
      hxstar hystar (hsaddle s)
      (fun _ hy ↦ bddBelow_mgRegPolicyValue_col hP c hwA hwB hγ₀ hγ₁ τ hy s)).trans hVs⟩

/-- Pointwise interval bound $0 \le V^*_\Phi(s) \le (1 - \gamma)^{-1}$ when $c \in [0, 1]$,
$\tau \ge 0$, $w_A, w_B \ge 0$, and $w_A, w_B$ each vanish at some simplex point. -/
theorem mgOptimalValue_nonneg_and_le {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    {c : S → A → B → ℝ} (hc : ∀ s a b, c s a b ∈ Set.Icc 0 1) {wA : (A → ℝ) → ℝ}
    {wB : (B → ℝ) → ℝ} (hwA : ∀ p, IsProbDist p → 0 ≤ wA p) (hwB : ∀ q, IsProbDist q → 0 ≤ wB q)
    (huA : ∃ uA, IsProbDist uA ∧ wA uA = 0) (huB : ∃ uB, IsProbDist uB ∧ wB uB = 0)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {τ : ℝ} (hτ : 0 ≤ τ) {Φ : Matrix A B ℝ → ℝ}
    (hstage : ∀ M : Matrix A B ℝ, ∃ p, IsProbDist p ∧ ∃ q, IsProbDist q ∧
      IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
        (fun p q ↦ (∑ a, ∑ b, p a * M a b * q b) + τ * wA p - τ * wB q) p q ∧
      (∑ a, ∑ b, p a * M a b * q b) + τ * wA p - τ * wB q = Φ M)
    (s : S) : 0 ≤ mgOptimalValue P c γ Φ s ∧ mgOptimalValue P c γ Φ s ≤ (1 - γ)⁻¹ := by
  obtain ⟨uA, huA_prob, huA_zero⟩ := huA; obtain ⟨uB, huB_prob, huB_zero⟩ := huB
  have hΦ := abs_sub_le_norm_of_stage_saddle hstage
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hstep : ∀ v : S → ℝ, (∀ s', 0 ≤ v s' ∧ v s' ≤ (1 - γ)⁻¹) →
      ∀ s', 0 ≤ mgBellmanOp P c γ Φ v s' ∧ mgBellmanOp P c γ Φ v s' ≤ (1 - γ)⁻¹ := fun v hv s' ↦ by
    let M := mgQValue P c γ v s'
    have hM_nn : ∀ a b, 0 ≤ M a b := fun a b ↦ add_nonneg (hc s' a b).1 (mul_nonneg hγ₀
      (sum_nonneg fun s'' _ ↦ mul_nonneg (hP.nonneg s' a b s'') (hv s'').1))
    have hM_le : ∀ a b, M a b ≤ (1 - γ)⁻¹ := fun a b ↦ by
      have hsum : ∑ s'', P s' a b s'' * v s'' ≤ (1 - γ)⁻¹ :=
        (sum_le_sum fun s'' _ ↦ mul_le_mul_of_nonneg_left (hv s'').2
          (hP.nonneg s' a b s'')).trans_eq (by rw [← sum_mul, hP.sum_eq_one s' a b, one_mul])
      exact (add_le_add (hc s' a b).2 (mul_le_mul_of_nonneg_left hsum hγ₀)).trans_eq
        (by field_simp [h1γ.ne']; ring)
    obtain ⟨p, hp, q, hq, hsad, hval⟩ := hstage M
    rw [mgBellmanOp_apply, ← hval]
    have hlow : 0 ≤ (∑ a, ∑ b, p a * M a b * uB b) + τ * wA p - τ * wB uB := by
      rw [huB_zero, mul_zero, sub_zero]
      exact add_nonneg (sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦
        mul_nonneg (mul_nonneg (hp.nonneg a) (hM_nn a b)) (huB_prob.nonneg b))
        (mul_nonneg hτ (hwA p hp))
    have hhigh : (∑ a, ∑ b, uA a * M a b * q b) + τ * wA uA - τ * wB q ≤ (1 - γ)⁻¹ := by
      rw [huA_zero, mul_zero, add_zero]
      have hbil : ∑ a, ∑ b, uA a * M a b * q b ≤ (1 - γ)⁻¹ :=
        (sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hM_le a b) (huA_prob.nonneg a)) (hq.nonneg b)).trans_eq (by
            have h1 : ∑ a, ∑ b, uA a * (1 - γ)⁻¹ * q b = ∑ a, uA a * (1 - γ)⁻¹ * ∑ b, q b :=
              sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
            rw [h1]; simp [hq.sum_eq_one, ← sum_mul, huA_prob.sum_eq_one])
      linarith [mul_nonneg hτ (hwB q hq)]
    exact ⟨hlow.trans (hsad p hp uB huB_prob), (hsad uA huA_prob q hq).trans hhigh⟩
  have hiter : ∀ n : ℕ, ∀ s', 0 ≤ ((mgBellmanOp P c γ Φ)^[n] 0) s' ∧
      ((mgBellmanOp P c γ Φ)^[n] 0) s' ≤ (1 - γ)⁻¹ := fun n ↦ by
    induction n with
    | zero => exact fun _ ↦ ⟨le_rfl, inv_nonneg.mpr h1γ.le⟩
    | succ _ ih => intro s'; rw [Function.iterate_succ_apply']; exact hstep _ ih s'
  have htend := (tendsto_pi_nhds.mp (tendsto_iterate_mgBellmanOp hP c hγ₀ hγ₁ hΦ 0)) s
  exact ⟨ge_of_tendsto' htend fun n ↦ (hiter n s).1, le_of_tendsto' htend fun n ↦ (hiter n s).2⟩

/-- Supremum-norm bound $\|V^*_\Phi\|_\infty \le 1 / (1 - \gamma)$ under normalized cost and
regularizer hypotheses. -/
theorem norm_mgOptimalValue_le {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    {c : S → A → B → ℝ} (hc : ∀ s a b, c s a b ∈ Set.Icc 0 1) {wA : (A → ℝ) → ℝ}
    {wB : (B → ℝ) → ℝ} (hwA : ∀ p, IsProbDist p → 0 ≤ wA p) (hwB : ∀ q, IsProbDist q → 0 ≤ wB q)
    (huA : ∃ uA, IsProbDist uA ∧ wA uA = 0) (huB : ∃ uB, IsProbDist uB ∧ wB uB = 0)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {τ : ℝ} (hτ : 0 ≤ τ) {Φ : Matrix A B ℝ → ℝ}
    (hstage : ∀ M : Matrix A B ℝ, ∃ p, IsProbDist p ∧ ∃ q, IsProbDist q ∧
      IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
        (fun p q ↦ (∑ a, ∑ b, p a * M a b * q b) + τ * wA p - τ * wB q) p q ∧
      (∑ a, ∑ b, p a * M a b * q b) + τ * wA p - τ * wB q = Φ M) :
    ‖mgOptimalValue P c γ Φ‖ ≤ 1 / (1 - γ) := by
  rw [pi_norm_le_iff_of_nonneg (div_nonneg zero_le_one (sub_nonneg.mpr hγ₁.le))]; intro s
  have h := mgOptimalValue_nonneg_and_le hP hc hwA hwB huA huB hγ₀ hγ₁ hτ hstage s
  rw [Real.norm_eq_abs, abs_of_nonneg h.1, one_div]; exact h.2

/-- Optimal value perturbation bound
$\|V^*_\Phi - V^*_{\Phi'}\|_\infty \le |\tau - \tau'|\,(D_A + D_B) / (1 - \gamma)$. -/
theorem norm_mgOptimalValue_tau_sub_le {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (c : S → A → B → ℝ) {wA : (A → ℝ) → ℝ} {wB : (B → ℝ) → ℝ} {DA DB : ℝ} (hDA : 0 ≤ DA)
    (hDB : 0 ≤ DB) (hwA : ∀ p, IsProbDist p → 0 ≤ wA p ∧ wA p ≤ DA)
    (hwB : ∀ q, IsProbDist q → 0 ≤ wB q ∧ wB q ≤ DB)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {τ τ' : ℝ} {Φ Φ' : Matrix A B ℝ → ℝ}
    (hstage : ∀ M : Matrix A B ℝ, ∃ p, IsProbDist p ∧ ∃ q, IsProbDist q ∧
      IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
        (fun p q ↦ (∑ a, ∑ b, p a * M a b * q b) + τ * wA p - τ * wB q) p q ∧
      (∑ a, ∑ b, p a * M a b * q b) + τ * wA p - τ * wB q = Φ M)
    (hstage' : ∀ M : Matrix A B ℝ, ∃ p, IsProbDist p ∧ ∃ q, IsProbDist q ∧
      IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
        (fun p q ↦ (∑ a, ∑ b, p a * M a b * q b) + τ' * wA p - τ' * wB q) p q ∧
      (∑ a, ∑ b, p a * M a b * q b) + τ' * wA p - τ' * wB q = Φ' M) :
    ‖mgOptimalValue P c γ Φ - mgOptimalValue P c γ Φ'‖ ≤ |τ - τ'| * (DA + DB) / (1 - γ) := by
  have hΦ := abs_sub_le_norm_of_stage_saddle hstage
  have hΦ' := abs_sub_le_norm_of_stage_saddle hstage'
  have hone : ∀ (t₁ t₂ : ℝ) (F₁ F₂ : Matrix A B ℝ → ℝ) (M : Matrix A B ℝ),
      (∃ p, IsProbDist p ∧ ∃ q, IsProbDist q ∧
        IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
          (fun p q ↦ (∑ a, ∑ b, p a * M a b * q b) + t₁ * wA p - t₁ * wB q) p q ∧
        (∑ a, ∑ b, p a * M a b * q b) + t₁ * wA p - t₁ * wB q = F₁ M) →
      (∃ p, IsProbDist p ∧ ∃ q, IsProbDist q ∧
        IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
          (fun p q ↦ (∑ a, ∑ b, p a * M a b * q b) + t₂ * wA p - t₂ * wB q) p q ∧
        (∑ a, ∑ b, p a * M a b * q b) + t₂ * wA p - t₂ * wB q = F₂ M) →
      F₁ M - F₂ M ≤ |t₁ - t₂| * (DA + DB) := by
    rintro t₁ t₂ F₁ F₂ M ⟨_, _, q₁, hq₁, hs₁, hv₁⟩ ⟨p₂, hp₂, _, _, hs₂, hv₂⟩
    have hw : |wA p₂ - wB q₁| ≤ DA + DB := abs_le.mpr
      ⟨by linarith [(hwA p₂ hp₂).1, (hwB q₁ hq₁).2], by linarith [(hwA p₂ hp₂).2, (hwB q₁ hq₁).1]⟩
    have hreg := (le_abs_self ((t₁ - t₂) * (wA p₂ - wB q₁))).trans
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hw (abs_nonneg _)))
    linarith [hv₁.symm.trans_le (hs₁ p₂ hp₂ q₁ hq₁), (hs₂ p₂ hp₂ q₁ hq₁).trans_eq hv₂]
  have hstage_diff : ∀ M : Matrix A B ℝ, |Φ M - Φ' M| ≤ |τ - τ'| * (DA + DB) := fun M ↦
    abs_sub_le_iff.mpr ⟨hone τ τ' Φ Φ' M (hstage M) (hstage' M), by
      rw [abs_sub_comm]; exact hone τ' τ Φ' Φ M (hstage' M) (hstage M)⟩
  have hfp := mgBellmanOp_mgOptimalValue hP c hγ₀ hγ₁ hΦ
  have hfp' := mgBellmanOp_mgOptimalValue hP c hγ₀ hγ₁ hΦ'
  have hstep : ‖mgOptimalValue P c γ Φ - mgOptimalValue P c γ Φ'‖ ≤
      γ * ‖mgOptimalValue P c γ Φ - mgOptimalValue P c γ Φ'‖ + |τ - τ'| * (DA + DB) :=
    (pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg hγ₀ (norm_nonneg _))
      (mul_nonneg (abs_nonneg _) (add_nonneg hDA hDB)))).mpr fun s ↦ by
      rw [Real.norm_eq_abs, Pi.sub_apply, ← congr_fun hfp s, ← congr_fun hfp' s,
        mgBellmanOp_apply, mgBellmanOp_apply]
      exact (abs_sub_le _ (Φ (mgQValue P c γ (mgOptimalValue P c γ Φ') s)) _).trans
        (add_le_add ((hΦ _ _).trans (norm_mgQValue_sub_le hP c hγ₀ _ _ s)) (hstage_diff _))
  rw [le_div_iff₀ (sub_pos.mpr hγ₁)]; linarith

/-- Regularized Nash duality gap
$G_\tau(x, y) = \max_{s \in S}(\sup_{y' \in \Pi_B} V_\tau^{x, y'}(s) -
\inf_{x' \in \Pi_A} V_\tau^{x', y}(s))$. -/
noncomputable def mgDualityGap [Nonempty S] [DecidableEq S] (P : S → A → B → S → ℝ)
    (c : S → A → B → ℝ) (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ) (γ τ : ℝ) (x : Matrix S A ℝ)
    (y : Matrix S B ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s ↦
    sSup ((fun y' ↦ mgRegPolicyValue P c wA wB γ τ x y' s) '' {y' | IsStochasticMatrix y'}) -
      sInf ((fun x' ↦ mgRegPolicyValue P c wA wB γ τ x' y s) '' {x' | IsStochasticMatrix x'}))

lemma mgDualityGap_def [Nonempty S] [DecidableEq S] (P : S → A → B → S → ℝ) (c : S → A → B → ℝ)
    (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ) (γ τ : ℝ) (x : Matrix S A ℝ) (y : Matrix S B ℝ) :
    mgDualityGap P c wA wB γ τ x y = Finset.univ.sup' Finset.univ_nonempty (fun s ↦
      sSup ((fun y' ↦ mgRegPolicyValue P c wA wB γ τ x y' s) '' {y' | IsStochasticMatrix y'}) -
        sInf ((fun x' ↦ mgRegPolicyValue P c wA wB γ τ x' y s) '' {x' | IsStochasticMatrix x'})) :=
  rfl

private lemma state_gap_le_mgDualityGap [Nonempty S] [DecidableEq S] (P : S → A → B → S → ℝ)
    (c : S → A → B → ℝ) (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ) (γ τ : ℝ) (x : Matrix S A ℝ)
    (y : Matrix S B ℝ) (s : S) :
    sSup ((fun y' ↦ mgRegPolicyValue P c wA wB γ τ x y' s) '' {y' | IsStochasticMatrix y'}) -
      sInf ((fun x' ↦ mgRegPolicyValue P c wA wB γ τ x' y s) '' {x' | IsStochasticMatrix x'}) ≤
      mgDualityGap P c wA wB γ τ x y :=
  Finset.le_sup' (f := fun u ↦
    sSup ((fun y' ↦ mgRegPolicyValue P c wA wB γ τ x y' u) '' {y' | IsStochasticMatrix y'}) -
      sInf ((fun x' ↦ mgRegPolicyValue P c wA wB γ τ x' y u) '' {x' | IsStochasticMatrix x'}))
    (mem_univ s)

/-- Nonnegativity $G_\tau(x, y) \ge 0$ of the regularized Nash duality gap. -/
theorem mgDualityGap_nonneg [Nonempty S] [DecidableEq S] {P : S → A → B → S → ℝ}
    (hP : IsMarkovGameKernel P) (c : S → A → B → ℝ) {wA : (A → ℝ) → ℝ} {wB : (B → ℝ) → ℝ}
    (hwA : ∃ CA, ∀ p, IsProbDist p → |wA p| ≤ CA) (hwB : ∃ CB, ∀ q, IsProbDist q → |wB q| ≤ CB)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (τ : ℝ) {x : Matrix S A ℝ} {y : Matrix S B ℝ}
    (hx : IsStochasticMatrix x) (hy : IsStochasticMatrix y) :
    0 ≤ mgDualityGap P c wA wB γ τ x y := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hsup := le_csSup (bddAbove_mgRegPolicyValue_row hP c hwA hwB hγ₀ hγ₁ τ hx s₀) ⟨y, hy, rfl⟩
  have hinf := csInf_le (bddBelow_mgRegPolicyValue_col hP c hwA hwB hγ₀ hγ₁ τ hy s₀) ⟨x, hx, rfl⟩
  exact (sub_nonneg.mpr (hinf.trans hsup)).trans (state_gap_le_mgDualityGap P c wA wB γ τ x y s₀)

/-- Zero duality gap characterization: $G_\tau(x, y) = 0 \iff \forall s,
\mathrm{IsSaddlePointOn}$. -/
theorem mgDualityGap_eq_zero_iff [Nonempty S] [DecidableEq S] {P : S → A → B → S → ℝ}
    (hP : IsMarkovGameKernel P) (c : S → A → B → ℝ) {wA : (A → ℝ) → ℝ} {wB : (B → ℝ) → ℝ}
    (hwA : ∃ CA, ∀ p, IsProbDist p → |wA p| ≤ CA) (hwB : ∃ CB, ∀ q, IsProbDist q → |wB q| ≤ CB)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (τ : ℝ) {x : Matrix S A ℝ} {y : Matrix S B ℝ}
    (hx : IsStochasticMatrix x) (hy : IsStochasticMatrix y) :
    mgDualityGap P c wA wB γ τ x y = 0 ↔
      ∀ s : S, IsSaddlePointOn {x' | IsStochasticMatrix x'} {y' | IsStochasticMatrix y'}
        (fun x' y' ↦ mgRegPolicyValue P c wA wB γ τ x' y' s) x y := by
  refine ⟨fun hgap s x' hx' y' hy' ↦ ?_, fun hsad ↦ le_antisymm ?_
    (mgDualityGap_nonneg hP c hwA hwB hγ₀ hγ₁ τ hx hy)⟩
  · linarith [hgap ▸ state_gap_le_mgDualityGap P c wA wB γ τ x y s,
      le_csSup (bddAbove_mgRegPolicyValue_row hP c hwA hwB hγ₀ hγ₁ τ hx s) ⟨y', hy', rfl⟩,
      csInf_le (bddBelow_mgRegPolicyValue_col hP c hwA hwB hγ₀ hγ₁ τ hy s) ⟨x', hx', rfl⟩]
  · rw [mgDualityGap_def, Finset.sup'_le_iff]; intro s _
    have hsup : sSup ((fun y' ↦ mgRegPolicyValue P c wA wB γ τ x y' s) ''
          {y' | IsStochasticMatrix y'}) ≤ mgRegPolicyValue P c wA wB γ τ x y s :=
      csSup_le ⟨_, ⟨y, hy, rfl⟩⟩ (by rintro _ ⟨y', hy', rfl⟩; exact hsad s x hx y' hy')
    have hinf : mgRegPolicyValue P c wA wB γ τ x y s ≤
        sInf ((fun x' ↦ mgRegPolicyValue P c wA wB γ τ x' y s) '' {x' | IsStochasticMatrix x'}) :=
      le_csInf ⟨_, ⟨x, hx, rfl⟩⟩ (by rintro _ ⟨x', hx', rfl⟩; exact hsad s x' hx' y hy)
    linarith

/-- Regularization approximation bound
$G_0(x, y) \le G_\tau(x, y) + \tau\,(D_A + D_B) / (1 - \gamma)$ for $\tau \ge 0$. -/
theorem mgDualityGap_zero_le_add [Nonempty S] [DecidableEq S] {P : S → A → B → S → ℝ}
    (hP : IsMarkovGameKernel P) (c : S → A → B → ℝ) {wA : (A → ℝ) → ℝ} {wB : (B → ℝ) → ℝ}
    {DA DB : ℝ} (hwA : ∀ p, IsProbDist p → 0 ≤ wA p ∧ wA p ≤ DA)
    (hwB : ∀ q, IsProbDist q → 0 ≤ wB q ∧ wB q ≤ DB) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {τ : ℝ} (hτ : 0 ≤ τ) {x : Matrix S A ℝ} {y : Matrix S B ℝ} (hx : IsStochasticMatrix x)
    (hy : IsStochasticMatrix y) :
    mgDualityGap P c wA wB γ 0 x y ≤ mgDualityGap P c wA wB γ τ x y + τ * (DA + DB) / (1 - γ) := by
  have hbA : ∃ CA, ∀ p, IsProbDist p → |wA p| ≤ CA :=
    ⟨DA, fun p hp ↦ (abs_of_nonneg (hwA p hp).1).trans_le (hwA p hp).2⟩
  have hbB : ∃ CB, ∀ q, IsProbDist q → |wB q| ≤ CB :=
    ⟨DB, fun q hq ↦ (abs_of_nonneg (hwB q hq).1).trans_le (hwB q hq).2⟩
  rw [mgDualityGap_def, Finset.sup'_le_iff]; intro s _
  have hsup_le : sSup ((fun y' ↦ mgRegPolicyValue P c wA wB γ 0 x y' s) ''
        {y' | IsStochasticMatrix y'}) ≤
      sSup ((fun y' ↦ mgRegPolicyValue P c wA wB γ τ x y' s) ''
        {y' | IsStochasticMatrix y'}) + τ * DB / (1 - γ) := by
    refine csSup_le ⟨_, ⟨y, hy, rfl⟩⟩ ?_; rintro _ ⟨y', hy', rfl⟩
    linarith [(mgRegPolicyValue_sub_le_of_bounds hP c hwA hwB hγ₀ hγ₁ hτ hx hy' s).1,
      le_csSup (bddAbove_mgRegPolicyValue_row hP c hbA hbB hγ₀ hγ₁ τ hx s) ⟨y', hy', rfl⟩]
  have hinf_ge : sInf ((fun x' ↦ mgRegPolicyValue P c wA wB γ τ x' y s) ''
        {x' | IsStochasticMatrix x'}) - τ * DA / (1 - γ) ≤
      sInf ((fun x' ↦ mgRegPolicyValue P c wA wB γ 0 x' y s) '' {x' | IsStochasticMatrix x'}) := by
    refine le_csInf ⟨_, ⟨x, hx, rfl⟩⟩ ?_; rintro _ ⟨x', hx', rfl⟩
    linarith [(mgRegPolicyValue_sub_le_of_bounds hP c hwA hwB hγ₀ hγ₁ hτ hx' hy s).2,
      csInf_le (bddBelow_mgRegPolicyValue_col hP c hbA hbB hγ₀ hγ₁ τ hy s) ⟨x', hx', rfl⟩]
  have hsplit : τ * (DA + DB) / (1 - γ) = τ * DA / (1 - γ) + τ * DB / (1 - γ) := by ring
  linarith [state_gap_le_mgDualityGap P c wA wB γ τ x y s]

/-- Local stage-game duality gap propagation: stage gap $\le \kappa$ at every state implies
$G_\tau(x, y) \le 2\kappa / (1 - \gamma)$. -/
theorem mgDualityGap_le_of_stage_gap [Nonempty S] [DecidableEq S] {P : S → A → B → S → ℝ}
    (hP : IsMarkovGameKernel P) (c : S → A → B → ℝ) {wA : (A → ℝ) → ℝ} {wB : (B → ℝ) → ℝ}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (τ : ℝ) {x : Matrix S A ℝ} {y : Matrix S B ℝ}
    (hx : IsStochasticMatrix x) (hy : IsStochasticMatrix y) {κ : ℝ}
    (hstage_gap : ∀ s' p q, IsProbDist p → IsProbDist q →
      ((∑ a, ∑ b, x s' a * mgQValue P c γ (mgRegPolicyValue P c wA wB γ τ x y) s' a b * q b) +
          τ * wA (x s') - τ * wB q) -
        ((∑ a, ∑ b, p a * mgQValue P c γ (mgRegPolicyValue P c wA wB γ τ x y) s' a b * y s' b) +
          τ * wA p - τ * wB (y s')) ≤ κ) :
    mgDualityGap P c wA wB γ τ x y ≤ 2 * κ / (1 - γ) := by
  let V := mgRegPolicyValue P c wA wB γ τ x y
  have hV_eq : ∀ s', V s' =
      (∑ a, ∑ b, x s' a * mgQValue P c γ V s' a b * y s' b) + τ * wA (x s') - τ * wB (y s') :=
    fun s' ↦ by
      rw [stage_payoff_mgQValue_eq]
      dsimp only [V]
      rw [mgRegPolicyValue_bellman_eq hP c wA wB hγ₀ hγ₁ τ hx hy]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  have hy_bound : ∀ y', IsStochasticMatrix y' → ∀ s,
      mgRegPolicyValue P c wA wB γ τ x y' s - V s ≤ κ / (1 - γ) := fun y' hy' s ↦ by
    have hpdl := congr_fun (mgRegPolicyValue_sub_vec_eq hP c wA wB hγ₀ hγ₁ τ hx hy' V) s
    have hM := isStochasticMatrix_mgPolicyTransitionMatrix hP hx hy'
    have hpt : mgPolicyCost c x y' + τ • mgRegTerm wA wB x y' +
        γ • (mgPolicyTransitionMatrix P x y' *ᵥ V) - V ≤ fun _ ↦ κ := fun s' ↦ by
      rw [Pi.sub_apply, ← stage_payoff_mgQValue_eq, hV_eq s']
      exact hstage_gap s' (x s') (y' s') (hx.isProbDist s') (hy'.isProbDist s')
    have hmono := one_sub_smul_inv_mulVec_mono hM hγ₀ hγ₁ hpt s
    rw [one_sub_smul_inv_mulVec_const hM hγ₀ hγ₁] at hmono; rw [Pi.sub_apply] at hpdl; linarith
  have hx_bound : ∀ x', IsStochasticMatrix x' → ∀ s,
      V s - mgRegPolicyValue P c wA wB γ τ x' y s ≤ κ / (1 - γ) := fun x' hx' s ↦ by
    have hpdl := congr_fun (mgRegPolicyValue_sub_vec_eq hP c wA wB hγ₀ hγ₁ τ hx' hy V) s
    have hM := isStochasticMatrix_mgPolicyTransitionMatrix hP hx' hy
    have hpt : (fun _ : S ↦ -κ) ≤ mgPolicyCost c x' y + τ • mgRegTerm wA wB x' y +
        γ • (mgPolicyTransitionMatrix P x' y *ᵥ V) - V := fun s' ↦ by
      rw [Pi.sub_apply, ← stage_payoff_mgQValue_eq, hV_eq s']
      linarith [hstage_gap s' (x' s') (y s') (hx'.isProbDist s') (hy.isProbDist s')]
    have hmono := one_sub_smul_inv_mulVec_mono hM hγ₀ hγ₁ hpt s
    rw [one_sub_smul_inv_mulVec_const hM hγ₀ hγ₁, neg_div] at hmono
    rw [Pi.sub_apply] at hpdl; linarith
  rw [mgDualityGap_def, Finset.sup'_le_iff]; intro s _
  have hsup : sSup ((fun y' ↦ mgRegPolicyValue P c wA wB γ τ x y' s) ''
        {y' | IsStochasticMatrix y'}) ≤ V s + κ / (1 - γ) :=
    csSup_le ⟨_, ⟨y, hy, rfl⟩⟩ (by rintro _ ⟨y', hy', rfl⟩; linarith [hy_bound y' hy' s])
  have hinf : V s - κ / (1 - γ) ≤
      sInf ((fun x' ↦ mgRegPolicyValue P c wA wB γ τ x' y s) '' {x' | IsStochasticMatrix x'}) :=
    le_csInf ⟨_, ⟨x, hx, rfl⟩⟩ (by rintro _ ⟨x', hx', rfl⟩; linarith [hx_bound x' hx' s])
  have htwo : 2 * κ / (1 - γ) = κ / (1 - γ) + κ / (1 - γ) := by ring
  linarith

end ShapleyBellmanAndDuality

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

open Finset Matrix

/-- Non-vacuity witness for `IsMarkovGameKernel` on nontrivial state and action spaces (`Bool`). -/
theorem exists_nontrivial_isMarkovGameKernel :
    ∃ P : Bool → Bool → Bool → Bool → ℝ,
      IsMarkovGameKernel P ∧ P false true true false ≠ P false true false false :=
  ⟨fun s a b s' ↦ if a = b then (if s' = s then 1 else 0) else (if s' = !s then 1 else 0),
    isMarkovGameKernel_iff.mpr fun a b ↦
      ⟨fun s s' ↦ by cases a <;> cases b <;> cases s <;> cases s' <;> norm_num,
        fun s ↦ by cases a <;> cases b <;> cases s <;> norm_num [Fintype.sum_bool]⟩,
    by norm_num⟩

/-- Non-tautology witness: the zero family on `Bool` is not a Markov game transition kernel. -/
theorem exists_not_isMarkovGameKernel :
    ∃ P : Bool → Bool → Bool → Bool → ℝ, ¬ IsMarkovGameKernel P :=
  ⟨fun _ _ _ _ ↦ 0, by simp [isMarkovGameKernel_iff]⟩

/-- Concrete nontrivial discounted Markov game on `Bool` achieving `mgDualityGap = 0` at a
stationary saddle point and `mgDualityGap > 0` at a non-saddle policy pair. -/
theorem exists_nontrivial_mgDualityGap_zero_and_pos :
    ∃ (P : Bool → Bool → Bool → Bool → ℝ) (c : Bool → Bool → Bool → ℝ)
      (xstar ystar x₀ y₀ : Matrix Bool Bool ℝ),
      IsMarkovGameKernel P ∧ IsStochasticMatrix xstar ∧ IsStochasticMatrix ystar ∧
      IsStochasticMatrix x₀ ∧ IsStochasticMatrix y₀ ∧
      mgDualityGap P c 0 0 (1 / 2) 0 xstar ystar = 0 ∧
      0 < mgDualityGap P c 0 0 (1 / 2) 0 x₀ y₀ := by
  obtain ⟨P, hP, _⟩ := exists_nontrivial_isMarkovGameKernel
  let c : Bool → Bool → Bool → ℝ := fun _ a b ↦ if a = b then 1 else 0
  let xstar : Matrix Bool Bool ℝ := uniformPolicyMatrix
  let x₀ : Matrix Bool Bool ℝ := deterministicPolicyMatrix fun _ ↦ true
  let x₁ : Matrix Bool Bool ℝ := deterministicPolicyMatrix fun _ ↦ false
  have hxstar : IsStochasticMatrix xstar := isStochasticMatrix_uniformPolicyMatrix
  have hx₀ : IsStochasticMatrix x₀ := isStochasticMatrix_deterministicPolicyMatrix _
  have hx₁ : IsStochasticMatrix x₁ := isStochasticMatrix_deterministicPolicyMatrix _
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hb0 : ∃ C : ℝ, ∀ p : Bool → ℝ, IsProbDist p → |(0 : (Bool → ℝ) → ℝ) p| ≤ C := ⟨0, by simp⟩
  have hconst_val : ∀ (x y : Matrix Bool Bool ℝ) (hx : IsStochasticMatrix x)
      (hy : IsStochasticMatrix y) (v : ℝ), mgPolicyCost c x y = (fun _ ↦ v) →
      ∀ s, mgRegPolicyValue P c 0 0 (1 / 2) 0 x y s = 2 * v := fun x y hx hy v hc s ↦ by
    have h := congr_fun (one_sub_smul_inv_mulVec_const
      (isStochasticMatrix_mgPolicyTransitionMatrix hP hx hy) hγ₀ hγ₁ v) s
    rw [mgRegPolicyValue_def, zero_smul, add_zero, hc, h]; ring
  have hgap_zero : mgDualityGap P c 0 0 (1 / 2) 0 xstar xstar = 0 := by
    rw [mgDualityGap_eq_zero_iff hP c hb0 hb0 hγ₀ hγ₁ 0 hxstar hxstar]; intro s x' hx' y' hy'
    have hcL : mgPolicyCost c xstar y' = fun _ ↦ (1 / 2 : ℝ) := by
      ext u; have hrow := hy'.row_sum u; rw [Fintype.sum_bool] at hrow
      simp only [mgPolicyCost_apply, xstar, uniformPolicyMatrix_apply, c, Fintype.sum_bool]
      norm_num; linarith
    have hcR : mgPolicyCost c x' xstar = fun _ ↦ (1 / 2 : ℝ) := by
      ext u; have hrow := hx'.row_sum u; rw [Fintype.sum_bool] at hrow
      simp only [mgPolicyCost_apply, xstar, uniformPolicyMatrix_apply, c, Fintype.sum_bool]
      norm_num; linarith
    linarith [hconst_val xstar y' hxstar hy' (1 / 2) hcL s,
      hconst_val x' xstar hx' hxstar (1 / 2) hcR s]
  have hgap_pos : 0 < mgDualityGap P c 0 0 (1 / 2) 0 x₀ x₀ := by
    by_contra! hle
    have hzero := le_antisymm hle (mgDualityGap_nonneg hP c hb0 hb0 hγ₀ hγ₁ 0 hx₀ hx₀)
    have hineq := (mgDualityGap_eq_zero_iff hP c hb0 hb0 hγ₀ hγ₁ 0 hx₀ hx₀).mp hzero true
      x₁ hx₁ x₀ hx₀
    have hc₀ : mgPolicyCost c x₀ x₀ = fun _ ↦ (1 : ℝ) := by ext; simp [mgPolicyCost_apply, x₀, c]
    have hc₁ : mgPolicyCost c x₁ x₀ = fun _ ↦ (0 : ℝ) := by
      ext; simp [mgPolicyCost_apply, x₁, x₀, c]
    linarith [hconst_val x₀ x₀ hx₀ hx₀ 1 hc₀ true, hconst_val x₁ x₀ hx₁ hx₀ 0 hc₁ true]
  exact ⟨P, c, xstar, xstar, x₀, x₀, hP, hxstar, hxstar, hx₀, hx₀, hgap_zero, hgap_pos⟩

end Witnesses

end ProbabilityTheory
