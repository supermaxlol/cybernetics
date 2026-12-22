/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Probability/MarkovProcess/IntertwiningDuality.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import OpenWorldRecursiveViability.Upstream.TauKernelMatrixBasic

import OpenWorldRecursiveViability.Upstream.TauKernelMatrixInvariance

/-!
# Rogers–Pitman Markov Function Intertwining and Stochastic Operator Duality

This module develops Rogers–Pitman Markov function intertwining, cylinder distribution identities,
and stochastic operator and expectation duality on finite state spaces, bridged directly to finite
Markov kernels and reversible measures via `TauCeti.Probability.Kernel.Matrix.Basic` and
`TauCeti.Probability.Kernel.Matrix.Invariance`:

1. **Rogers–Pitman Markov function intertwining**: deterministic projection kernels
   `ProbabilityTheory.detKernel`, rectangular row-stochastic matrices
   `ProbabilityTheory.IsStochasticMatrix` bridged to `Matrix.rowStochastic` and
   `ProbabilityTheory.Kernel.toMatrix`, matrix transition semigroups
   `ProbabilityTheory.IsMatrixTransitionSemigroup`, Markov sections
   `ProbabilityTheory.IsMarkovSection`, fused transition families `ProbabilityTheory.fusedFamily`,
   automatic fiber support, and equality of projected upstairs cylinder distributions with
   downstairs Markov cylinder distributions.
2. **Stochastic operator and expectation duality**: matrix operator duality
   `ProbabilityTheory.IsDualOperator`, family and expectation duality
   `ProbabilityTheory.IsDualFamily` and `ProbabilityTheory.IsExpectationDual`, self-duality
   `ProbabilityTheory.IsSelfDualOperator`, stationary row vectors
   `ProbabilityTheory.IsStationaryMeasure` bridged to `ProbabilityTheory.Kernel.Invariant`,
   dual stationary pushforwards, filter ergodic expectation transfer, Hadamard-product closure under
   `ProbabilityTheory.IsInvariantFunction`, commutant and intertwining closure, and reversible
   self-duality both in abstract matrix detailed-balance form and for reversible finite kernels
   `ProbabilityTheory.Kernel.IsReversible`.

## Main declarations

* `ProbabilityTheory.detKernel`, `ProbabilityTheory.IsStochasticMatrix`,
  `ProbabilityTheory.isStochasticMatrix_iff_mem_rowStochastic`,
  `ProbabilityTheory.Kernel.isStochasticMatrix_toMatrix`,
  `ProbabilityTheory.IsMatrixTransitionSemigroup`, `ProbabilityTheory.IsMarkovSection`,
  `ProbabilityTheory.fusedMatrix`, `ProbabilityTheory.fusedFamily`,
  `ProbabilityTheory.isMatrixTransitionSemigroup_fusedFamily`,
  `ProbabilityTheory.IsMarkovSection.isMatrixTransitionSemigroup_fusedFamily`.
* `ProbabilityTheory.IsSupportedOnFibers`,
  `ProbabilityTheory.isSupportedOnFibers_of_mul_detKernel_eq_one`,
  `ProbabilityTheory.IsMarkovSection.isSupportedOnFibers`, `ProbabilityTheory.fiberIndicatorDiag`,
  `ProbabilityTheory.stateIndicatorDiag`,
  `ProbabilityTheory.mul_fiberIndicatorDiag_of_isSupportedOnFibers`,
  `ProbabilityTheory.upstairsCylinderMatrix`, `ProbabilityTheory.downstairsCylinderMatrix`,
  `ProbabilityTheory.mul_upstairsCylinderMatrix_detKernel`,
  `ProbabilityTheory.rogers_pitman_cylinder_distribution`,
  `ProbabilityTheory.rogers_pitman_cylinder_distribution_of_nonneg`,
  `ProbabilityTheory.IsMarkovSection.rogers_pitman_cylinder_distribution`.
* `ProbabilityTheory.IsDualOperator`, `ProbabilityTheory.IsDualFamily`,
  `ProbabilityTheory.IsExpectationDual`, `ProbabilityTheory.IsSelfDualOperator`,
  `ProbabilityTheory.isDualOperator_iff_expectation`,
  `ProbabilityTheory.isDualFamily_iff_isExpectationDual`, `ProbabilityTheory.IsDualOperator.pow`,
  `ProbabilityTheory.IsStationaryMeasure`,
  `ProbabilityTheory.Kernel.invariant_iff_isStationaryMeasure_toMatrix`,
  `ProbabilityTheory.mulVec_vecMul_eq_of_isStationaryMeasure_of_isDualOperator`,
  `ProbabilityTheory.stationary_expectation_eq_of_tendsto`.
* `ProbabilityTheory.IsInvariantFunction`,
  `ProbabilityTheory.IsDualOperator.hadamard_of_isInvariantFunction`,
  `ProbabilityTheory.constDuality`, `ProbabilityTheory.rightFunctionDuality`,
  `ProbabilityTheory.isDualOperator_rightFunctionDuality`,
  `ProbabilityTheory.isDualOperator_constDuality_of_row_sum_eq_one`,
  `ProbabilityTheory.IsDualOperator.mul_left_of_comm`,
  `ProbabilityTheory.IsDualOperator.mul_right_of_comm_transpose`,
  `ProbabilityTheory.IsDualOperator.mul_transpose_of_intertwine_right`,
  `ProbabilityTheory.isSelfDualOperator_of_detailed_balance`,
  `ProbabilityTheory.Kernel.isSelfDualOperator_toMatrix_of_isReversible`.
-/


section RogersPitmanIntertwining

open MeasureTheory Matrix Finset
open scoped ENNReal NNReal Matrix

namespace ProbabilityTheory

variable {R S SHat S₁ S₂ S₃ Time : Type*}

/-- Let $\phi : S \to \widehat{S}$ be a map between state spaces and let $R$ have $0$ and $1$.
The deterministic projection kernel $\Phi_\phi$ is the $S \times \widehat{S}$ matrix with entry
$1$ at $(x, y)$ if $\phi(x) = y$ and $0$ otherwise. -/
def detKernel [Zero R] [One R] [DecidableEq SHat] (ϕ : S → SHat) : Matrix S SHat R :=
  fun x y ↦ if ϕ x = y then 1 else 0

/-- Definitional equality for `ProbabilityTheory.detKernel`. -/
lemma detKernel_def [Zero R] [One R] [DecidableEq SHat] (ϕ : S → SHat) :
    detKernel (R := R) ϕ = fun x y ↦ if ϕ x = y then 1 else 0 := (rfl)

/-- Entrywise evaluation of `ProbabilityTheory.detKernel`. -/
@[simp, grind =]
lemma detKernel_apply [Zero R] [One R] [DecidableEq SHat] (ϕ : S → SHat) (x : S) (y : SHat) :
    detKernel (R := R) ϕ x y = if ϕ x = y then 1 else 0 := rfl

/-- The deterministic projection kernel of the identity map is the identity matrix. -/
@[simp, grind =]
lemma detKernel_id [Zero R] [One R] [DecidableEq S] : detKernel (R := R) (id : S → S) = 1 := by
  ext x y; simp [detKernel_apply, Matrix.one_apply]

/-- Composition of state-space projections corresponds to multiplication of deterministic
projection kernels in transition order. -/
theorem detKernel_comp [Semiring R] [Fintype S₂] [DecidableEq S₂] [DecidableEq S₃]
    (ϕ : S₁ → S₂) (ψ : S₂ → S₃) :
    detKernel (R := R) (ψ ∘ ϕ) = detKernel (R := R) ϕ * detKernel (R := R) ψ := by
  ext x z
  rw [Matrix.mul_apply, Fintype.sum_eq_single (ϕ x) (fun j hj ↦ by simp [detKernel_apply, hj.symm])]
  simp [detKernel_apply]

/-- Over an ordered semiring $R$, every entry of `ProbabilityTheory.detKernel` is nonnegative. -/
lemma detKernel_nonneg [Semiring R] [PartialOrder R] [IsOrderedRing R] [DecidableEq SHat]
    (ϕ : S → SHat) (x : S) (y : SHat) : 0 ≤ detKernel (R := R) ϕ x y := by
  rw [detKernel_apply]; split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- Applying the deterministic projection kernel $\Phi_\phi$ to the all-ones vector on
$\widehat{S}$ yields the all-ones vector on $S$. -/
theorem detKernel_mulVec_one [Semiring R] [Fintype SHat] [DecidableEq SHat] (ϕ : S → SHat) :
    detKernel (R := R) ϕ *ᵥ 1 = 1 := by
  ext x; simp [mulVec, dotProduct, detKernel_apply]

/-- A rectangular matrix $M \in R^{S_1 \times S_2}$ with finite target index type $S_2$ is
row-stochastic if all its entries are nonnegative and every row sums to $1$. -/
def IsStochasticMatrix [Fintype S₂] [Semiring R] [PartialOrder R] (M : Matrix S₁ S₂ R) : Prop :=
  (∀ x y, 0 ≤ M x y) ∧ ∀ x, ∑ y, M x y = 1

/-- Unfolding equivalence for `ProbabilityTheory.IsStochasticMatrix`. -/
@[simp, grind =]
lemma isStochasticMatrix_iff [Fintype S₂] [Semiring R] [PartialOrder R] (M : Matrix S₁ S₂ R) :
    IsStochasticMatrix M ↔ (∀ x y, 0 ≤ M x y) ∧ ∀ x, ∑ y, M x y = 1 := Iff.rfl

/-- Entrywise nonnegativity of a row-stochastic matrix. -/
lemma IsStochasticMatrix.nonneg [Fintype S₂] [Semiring R] [PartialOrder R] {M : Matrix S₁ S₂ R}
    (hM : IsStochasticMatrix M) (x : S₁) (y : S₂) : 0 ≤ M x y := hM.1 x y

/-- Every row of a row-stochastic matrix sums to $1$. -/
lemma IsStochasticMatrix.row_sum [Fintype S₂] [Semiring R] [PartialOrder R] {M : Matrix S₁ S₂ R}
    (hM : IsStochasticMatrix M) (x : S₁) : ∑ y, M x y = 1 := hM.2 x

/-- On a square matrix $M \in R^{S \times S}$ over an ordered semiring $R$, row-stochasticity
`ProbabilityTheory.IsStochasticMatrix` coincides with membership in `Matrix.rowStochastic`. -/
theorem isStochasticMatrix_iff_mem_rowStochastic [Fintype S] [DecidableEq S] [Semiring R]
    [PartialOrder R] [IsOrderedRing R] (M : Matrix S S R) :
    IsStochasticMatrix M ↔ M ∈ rowStochastic R S := (mem_rowStochastic_iff_sum (M := M)).symm

/-- Over an ordered semiring $R$, the identity matrix on a finite state space is row-stochastic. -/
lemma isStochasticMatrix_one [Fintype S] [DecidableEq S] [Semiring R] [PartialOrder R]
    [IsOrderedRing R] : IsStochasticMatrix (1 : Matrix S S R) :=
  (isStochasticMatrix_iff_mem_rowStochastic 1).mpr (Submonoid.one_mem (rowStochastic R S))

/-- For every map $\phi : S \to \widehat{S}$ into a finite state space $\widehat{S}$ over an
ordered semiring $R$, the deterministic projection kernel $\Phi_\phi$ is row-stochastic. -/
theorem isStochasticMatrix_detKernel [Fintype SHat] [DecidableEq SHat] [Semiring R]
    [PartialOrder R] [IsOrderedRing R] (ϕ : S → SHat) :
    IsStochasticMatrix (detKernel (R := R) ϕ) :=
  ⟨detKernel_nonneg ϕ, fun x ↦ by simp [detKernel_apply]⟩

/-- For any Markov kernel $\kappa$ from a measurable space $\alpha$ into a finite measurable space
$\beta$ with measurable singletons, its singleton-mass transition matrix $\kappa.\mathrm{toMatrix}$
is a rectangular row-stochastic matrix over $\mathbb{R}_{\ge 0}$. -/
theorem Kernel.isStochasticMatrix_toMatrix {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Fintype β] [MeasurableSingletonClass β]
    (κ : Kernel α β) [IsMarkovKernel κ] : IsStochasticMatrix κ.toMatrix := by
  refine ⟨fun _ _ ↦ zero_le, fun a ↦ ?_⟩
  apply ENNReal.coe_injective
  simp only [ENNReal.ofNNReal_finsetSum, Kernel.coe_toMatrix_apply, ENNReal.coe_one]
  simp

/-- The uniform fiber fission kernel for $\mathrm{fst} : \mathrm{Bool} \times \mathrm{Bool} \to
\mathrm{Bool}$ assigns weight $1 / 2$ to each point in the fiber over $y$ and $0$ outside. -/
noncomputable def uniformFissionBool : Matrix Bool (Bool × Bool) ℝ :=
  fun y x ↦ if x.1 = y then 1 / 2 else 0

/-- Definitional equality for `ProbabilityTheory.uniformFissionBool`. -/
lemma uniformFissionBool_def : uniformFissionBool = fun y x ↦ if x.1 = y then 1 / 2 else 0 := (rfl)

/-- Entrywise evaluation of `ProbabilityTheory.uniformFissionBool`. -/
@[simp, grind =]
lemma uniformFissionBool_apply (y : Bool) (x : Bool × Bool) :
    uniformFissionBool y x = if x.1 = y then 1 / 2 else 0 := rfl

/-- `ProbabilityTheory.uniformFissionBool` is a rectangular row-stochastic matrix. -/
lemma isStochasticMatrix_uniformFissionBool : IsStochasticMatrix uniformFissionBool := by
  refine ⟨fun y x ↦ by rw [uniformFissionBool_apply]; split_ifs <;> positivity, fun y ↦ ?_⟩
  cases y <;> norm_num [uniformFissionBool_apply, Fintype.sum_prod_type, Fintype.sum_bool]

/-- The off-diagonal state-swap transition matrix on $\mathrm{Fin}\,2$ assigns probability $1$ to
the opposite state and $0$ to the diagonal. -/
def swapMatrixFinTwo : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ if i ≠ j then 1 else 0

/-- Definitional equality for `ProbabilityTheory.swapMatrixFinTwo`. -/
lemma swapMatrixFinTwo_def : swapMatrixFinTwo = fun i j ↦ if i ≠ j then 1 else 0 := (rfl)

/-- Entrywise evaluation of `ProbabilityTheory.swapMatrixFinTwo`. -/
@[simp, grind =]
lemma swapMatrixFinTwo_apply (i j : Fin 2) : swapMatrixFinTwo i j = if i ≠ j then 1 else 0 := rfl

/-- `ProbabilityTheory.swapMatrixFinTwo` is a row-stochastic matrix on `Fin 2`. -/
lemma isStochasticMatrix_swapMatrixFinTwo : IsStochasticMatrix swapMatrixFinTwo := by
  refine ⟨fun i j ↦ by rw [swapMatrixFinTwo_apply]; split_ifs <;> positivity, fun i ↦ ?_⟩
  fin_cases i <;> norm_num [swapMatrixFinTwo_apply, Fin.sum_univ_two]

/-- Over an ordered semiring $R$, the product of two composable rectangular row-stochastic
matrices is row-stochastic. -/
theorem IsStochasticMatrix.mul [Fintype S₂] [Fintype S₃] [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {M : Matrix S₁ S₂ R} {N : Matrix S₂ S₃ R} (hM : IsStochasticMatrix M)
    (hN : IsStochasticMatrix N) : IsStochasticMatrix (M * N) := by
  refine ⟨fun x z ↦ sum_nonneg fun y _ ↦ mul_nonneg (hM.nonneg x y) (hN.nonneg y z), fun x ↦ ?_⟩
  calc
    ∑ z, (M * N) x z = ∑ y, M x y * ∑ z, N y z := by
      simp only [Matrix.mul_apply]; rw [← sum_comm]
      exact sum_congr rfl fun y _ ↦ (mul_sum univ (fun z ↦ N y z) (M x y)).symm
    _ = 1 := by simp [hN.row_sum, hM.row_sum x]

/-- Negative witness: over a nontrivial ordered semiring $R$ with nonempty source state space, the
zero matrix is not row-stochastic. -/
lemma not_isStochasticMatrix_zero [Fintype S₂] [Nonempty S₁] [Semiring R] [PartialOrder R]
    [Nontrivial R] : ¬ IsStochasticMatrix (0 : Matrix S₁ S₂ R) := by
  obtain ⟨x⟩ := ‹Nonempty S₁›
  exact fun h ↦ zero_ne_one ((by simp : ∑ _ : S₂, (0 : R) = 0) ▸ h.row_sum x)

/-- A time-indexed family $P : T \to R^{S \times S}$ on a finite state space $S$ is a matrix
transition semigroup if $P_0 = I$, $P_{s + t} = P_s P_t$ for all $s, t \in T$, and each $P_t$ is
row-stochastic. -/
def IsMatrixTransitionSemigroup [AddMonoid Time] [Fintype S] [DecidableEq S] [Semiring R]
    [PartialOrder R] (P : Time → Matrix S S R) : Prop :=
  P 0 = 1 ∧ (∀ s t, P (s + t) = P s * P t) ∧ ∀ t, IsStochasticMatrix (P t)

/-- Unfolding equivalence for `ProbabilityTheory.IsMatrixTransitionSemigroup`. -/
@[simp, grind =]
lemma isMatrixTransitionSemigroup_iff [AddMonoid Time] [Fintype S] [DecidableEq S] [Semiring R]
    [PartialOrder R] (P : Time → Matrix S S R) :
    IsMatrixTransitionSemigroup P ↔
      P 0 = 1 ∧ (∀ s t, P (s + t) = P s * P t) ∧ ∀ t, IsStochasticMatrix (P t) := Iff.rfl

/-- At time $0$, a matrix transition semigroup evaluates to the identity matrix. -/
lemma IsMatrixTransitionSemigroup.zero [AddMonoid Time] [Fintype S] [DecidableEq S] [Semiring R]
    [PartialOrder R] {P : Time → Matrix S S R} (hP : IsMatrixTransitionSemigroup P) : P 0 = 1 :=
  hP.1

/-- Chapman–Kolmogorov semigroup identity $P_{s + t} = P_s P_t$ for a matrix transition semigroup.
-/
lemma IsMatrixTransitionSemigroup.add [AddMonoid Time] [Fintype S] [DecidableEq S] [Semiring R]
    [PartialOrder R] {P : Time → Matrix S S R} (hP : IsMatrixTransitionSemigroup P) (s t : Time) :
    P (s + t) = P s * P t := hP.2.1 s t

/-- Every member $P_t$ of a matrix transition semigroup is row-stochastic. -/
lemma IsMatrixTransitionSemigroup.isStochasticMatrix [AddMonoid Time] [Fintype S] [DecidableEq S]
    [Semiring R] [PartialOrder R] {P : Time → Matrix S S R} (hP : IsMatrixTransitionSemigroup P)
    (t : Time) : IsStochasticMatrix (P t) := hP.2.2 t

/-- For any Markov kernel $\kappa$ on a finite measurable space $\alpha$ with measurable
singletons, the discrete-time transition matrices $n \mapsto (\kappa^n).\mathrm{toMatrix}$ form a
matrix transition semigroup over $\mathbb{R}_{\ge 0}$. -/
theorem Kernel.isMatrixTransitionSemigroup_toMatrix_pow {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ] :
    IsMatrixTransitionSemigroup (fun n : ℕ ↦ (κ ^ n).toMatrix) := by
  refine ⟨by dsimp only; rw [Kernel.toMatrix_pow, pow_zero], fun m n ↦ ?_, fun n ↦ ?_⟩
  · dsimp only; rw [Kernel.toMatrix_pow, Kernel.toMatrix_pow, Kernel.toMatrix_pow, _root_.pow_add]
  · exact Kernel.isStochasticMatrix_toMatrix (κ ^ n)

/-- Positive witness: the powers $n \mapsto \mathrm{swapMatrixFinTwo}^n$ form a matrix transition
semigroup on `Fin 2`. -/
lemma isMatrixTransitionSemigroup_swapMatrixFinTwo_pow :
    IsMatrixTransitionSemigroup (fun n : ℕ ↦ swapMatrixFinTwo ^ n) := by
  refine ⟨pow_zero _, pow_add _, fun n ↦ ?_⟩
  induction n with
  | zero => dsimp only; rw [pow_zero]; exact isStochasticMatrix_one
  | succ n ih => dsimp only at ih ⊢; rw [pow_succ]; exact ih.mul isStochasticMatrix_swapMatrixFinTwo

/-- Negative witness: over a nontrivial ordered semiring $R$ on a nonempty finite state space, the
constant zero family is not a matrix transition semigroup. -/
lemma not_isMatrixTransitionSemigroup_const_zero [AddMonoid Time] [Fintype S] [DecidableEq S]
    [Nonempty S] [Semiring R] [PartialOrder R] [Nontrivial R] :
    ¬ IsMatrixTransitionSemigroup (fun (_ : Time) ↦ (0 : Matrix S S R)) :=
  fun h ↦ not_isStochasticMatrix_zero (h.isStochasticMatrix 0)

/-- A matrix $\Lambda \in R^{\widehat{S} \times S}$ is a *Markov section* (or Rogers–Pitman
fission kernel) for a state-space projection $\phi : S \to \widehat{S}$ if $\Lambda$ is
row-stochastic and satisfies the right-inverse identity $\Lambda \Phi_\phi = I_{\widehat{S}}$. -/
def IsMarkovSection [Fintype S] [DecidableEq SHat] [Semiring R] [PartialOrder R]
    (ϕ : S → SHat) (Λ : Matrix SHat S R) : Prop :=
  IsStochasticMatrix Λ ∧ Λ * detKernel (R := R) ϕ = 1

/-- Unfolding equivalence for `ProbabilityTheory.IsMarkovSection`. -/
@[simp, grind =]
lemma isMarkovSection_iff [Fintype S] [DecidableEq SHat] [Semiring R] [PartialOrder R]
    (ϕ : S → SHat) (Λ : Matrix SHat S R) :
    IsMarkovSection ϕ Λ ↔ IsStochasticMatrix Λ ∧ Λ * detKernel (R := R) ϕ = 1 := Iff.rfl

/-- Every Markov section is row-stochastic. -/
lemma IsMarkovSection.isStochasticMatrix [Fintype S] [DecidableEq SHat] [Semiring R]
    [PartialOrder R] {ϕ : S → SHat} {Λ : Matrix SHat S R} (hΛ : IsMarkovSection ϕ Λ) :
    IsStochasticMatrix Λ := hΛ.1

/-- Every Markov section $\Lambda$ for $\phi$ satisfies $\Lambda \Phi_\phi = I_{\widehat{S}}$. -/
lemma IsMarkovSection.mul_detKernel [Fintype S] [DecidableEq SHat] [Semiring R]
    [PartialOrder R] {ϕ : S → SHat} {Λ : Matrix SHat S R} (hΛ : IsMarkovSection ϕ Λ) :
    Λ * detKernel (R := R) ϕ = 1 := hΛ.2

/-- Over an ordered semiring $R$, the identity matrix is a Markov section for `id`. -/
lemma isMarkovSection_id [Fintype S] [DecidableEq S] [Semiring R] [PartialOrder R]
    [IsOrderedRing R] : IsMarkovSection (id : S → S) (1 : Matrix S S R) :=
  ⟨isStochasticMatrix_one, by simp⟩

/-- Positive witness: `ProbabilityTheory.uniformFissionBool` is a Markov section for `Prod.fst`
on `Bool × Bool`. -/
lemma isMarkovSection_uniformFissionBool : IsMarkovSection Prod.fst uniformFissionBool := by
  refine ⟨isStochasticMatrix_uniformFissionBool, ?_⟩
  ext y z; cases y <;> cases z <;>
    norm_num [uniformFissionBool_apply, detKernel_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_bool, Matrix.one_apply]

/-- Negative witness: over a nontrivial ordered semiring $R$ on a nonempty finite state space, the
zero matrix is not a Markov section for `id`. -/
lemma not_isMarkovSection_zero [Fintype S] [DecidableEq S] [Nonempty S]
    [Semiring R] [PartialOrder R] [Nontrivial R] : ¬ IsMarkovSection id (0 : Matrix S S R) :=
  fun h ↦ not_isStochasticMatrix_zero h.isStochasticMatrix

/-- Given a fission kernel $\Lambda \in R^{\widehat{S} \times S}$, an upstairs operator
$P \in R^{S \times S}$, and a fusion kernel $\Phi \in R^{S \times \widehat{S}}$, the fused
operator on $\widehat{S}$ is $Q = \Lambda P \Phi$. -/
def fusedMatrix [Fintype S] [Mul R] [AddCommMonoid R] (Λ : Matrix SHat S R) (P : Matrix S S R)
    (Φ : Matrix S SHat R) : Matrix SHat SHat R := Λ * P * Φ

/-- Definitional equality for `ProbabilityTheory.fusedMatrix`. -/
@[grind =]
lemma fusedMatrix_def [Fintype S] [Mul R] [AddCommMonoid R] (Λ : Matrix SHat S R)
    (P : Matrix S S R) (Φ : Matrix S SHat R) : fusedMatrix Λ P Φ = Λ * P * Φ := rfl

/-- Given a fission kernel $\Lambda \in R^{\widehat{S} \times S}$, an upstairs transition family
$(P_t)_{t \in T}$, and a fusion kernel $\Phi \in R^{S \times \widehat{S}}$, the fused transition
family on $\widehat{S}$ is $Q_t = \Lambda P_t \Phi$. -/
def fusedFamily [Fintype S] [Mul R] [AddCommMonoid R] (Λ : Matrix SHat S R)
    (P : Time → Matrix S S R) (Φ : Matrix S SHat R) (t : Time) : Matrix SHat SHat R :=
  fusedMatrix Λ (P t) Φ

/-- Definitional equality for `ProbabilityTheory.fusedFamily`. -/
lemma fusedFamily_def [Fintype S] [Mul R] [AddCommMonoid R] (Λ : Matrix SHat S R)
    (P : Time → Matrix S S R) (Φ : Matrix S SHat R) :
    fusedFamily Λ P Φ = fun t ↦ fusedMatrix Λ (P t) Φ := (rfl)

/-- Timewise evaluation of `ProbabilityTheory.fusedFamily`. -/
@[simp, grind =]
lemma fusedFamily_apply_eq [Fintype S] [Mul R] [AddCommMonoid R]
    (Λ : Matrix SHat S R) (P : Time → Matrix S S R) (Φ : Matrix S SHat R) (t : Time) :
    fusedFamily Λ P Φ t = Λ * P t * Φ := rfl

/-- Under the intertwining condition $\Lambda P_1 = \Lambda P_1 \Phi \Lambda$, multiplying fused
matrices respects upstairs matrix multiplication. -/
lemma fusedMatrix_mul_fusedMatrix [Fintype S] [Fintype SHat] [Semiring R] {Λ : Matrix SHat S R}
    {P₁ P₂ : Matrix S S R} {Φ : Matrix S SHat R} (hInter : Λ * P₁ = Λ * P₁ * Φ * Λ) :
    fusedMatrix Λ P₁ Φ * fusedMatrix Λ P₂ Φ = fusedMatrix Λ (P₁ * P₂) Φ := by
  calc
    (Λ * P₁ * Φ) * (Λ * P₂ * Φ) = (Λ * P₁ * Φ * Λ) * P₂ * Φ := by simp only [Matrix.mul_assoc]
    _ = (Λ * P₁) * P₂ * Φ := by rw [← hInter]
    _ = Λ * (P₁ * P₂) * Φ := by simp only [Matrix.mul_assoc]

/-- Under timewise intertwining $\Lambda P_t = \Lambda P_t \Phi \Lambda$ and the upstairs
semigroup law $P_{s + t} = P_s P_t$, the fused family satisfies $Q_{s + t} = Q_s Q_t$. -/
lemma fusedFamily_add [Add Time] [Fintype S] [Fintype SHat] [Semiring R] {Λ : Matrix SHat S R}
    {P : Time → Matrix S S R} {Φ : Matrix S SHat R} (hInter : ∀ t, Λ * P t = Λ * P t * Φ * Λ)
    (hP : ∀ s t, P (s + t) = P s * P t) (s t : Time) :
    fusedFamily Λ P Φ (s + t) = fusedFamily Λ P Φ s * fusedFamily Λ P Φ t := by
  simp only [fusedFamily_apply_eq, hP s t, ← fusedMatrix_def]
  exact (fusedMatrix_mul_fusedMatrix (hInter s)).symm

/-- If $(P_t)_{t \in T}$ is a matrix transition semigroup on $S$ and $\Lambda, \Phi$ are
row-stochastic matrices with $\Lambda \Phi = I_{\widehat{S}}$ and
$\Lambda P_t = \Lambda P_t \Phi \Lambda$ for all $t \in T$, then the fused family
$Q_t = \Lambda P_t \Phi$ is a matrix transition semigroup on $\widehat{S}$. -/
theorem isMatrixTransitionSemigroup_fusedFamily [AddMonoid Time] [Fintype S] [Fintype SHat]
    [DecidableEq S] [DecidableEq SHat] [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {Λ : Matrix SHat S R} {P : Time → Matrix S S R} {Φ : Matrix S SHat R}
    (hP : IsMatrixTransitionSemigroup P) (hΛ : IsStochasticMatrix Λ) (hΦ : IsStochasticMatrix Φ)
    (hΛΦ : Λ * Φ = 1) (hInter : ∀ t, Λ * P t = Λ * P t * Φ * Λ) :
    IsMatrixTransitionSemigroup (fusedFamily Λ P Φ) :=
  ⟨by simpa [fusedFamily_apply_eq, hP.zero] using hΛΦ, fusedFamily_add hInter hP.add,
   fun t ↦ (hΛ.mul (hP.isStochasticMatrix t)).mul hΦ⟩

/-- If $\Lambda$ is a Markov section for $\phi : S \to \widehat{S}$ and $(P_t)_{t \in T}$ is a
matrix transition semigroup on $S$ satisfying $\Lambda P_t = \Lambda P_t \Phi_\phi \Lambda$ for all
$t \in T$, then $(\Lambda P_t \Phi_\phi)_{t \in T}$ is a matrix transition semigroup on
$\widehat{S}$. -/
theorem IsMarkovSection.isMatrixTransitionSemigroup_fusedFamily [AddMonoid Time]
    [Fintype S] [Fintype SHat] [DecidableEq S] [DecidableEq SHat] [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {ϕ : S → SHat} {Λ : Matrix SHat S R} (hΛ : IsMarkovSection ϕ Λ)
    {P : Time → Matrix S S R} (hP : IsMatrixTransitionSemigroup P)
    (hInter : ∀ t, Λ * P t = Λ * P t * detKernel (R := R) ϕ * Λ) :
    IsMatrixTransitionSemigroup (fusedFamily Λ P (detKernel (R := R) ϕ)) :=
  ProbabilityTheory.isMatrixTransitionSemigroup_fusedFamily hP hΛ.isStochasticMatrix
    (isStochasticMatrix_detKernel ϕ) hΛ.mul_detKernel hInter

/-- A kernel $\Lambda \in R^{\widehat{S} \times S}$ is supported on the fibers of
$\phi : S \to \widehat{S}$ if $\Lambda(y, x) = 0$ whenever $\phi(x) \ne y$. -/
def IsSupportedOnFibers [Zero R] (ϕ : S → SHat) (Λ : Matrix SHat S R) : Prop :=
  ∀ y x, ϕ x ≠ y → Λ y x = 0

/-- Unfolding equivalence for `ProbabilityTheory.IsSupportedOnFibers`. -/
@[simp, grind =]
lemma isSupportedOnFibers_iff [Zero R] (ϕ : S → SHat) (Λ : Matrix SHat S R) :
    IsSupportedOnFibers ϕ Λ ↔ ∀ y x, ϕ x ≠ y → Λ y x = 0 := Iff.rfl

/-- Over an ordered semiring $R$, if $\Lambda \in R^{\widehat{S} \times S}$ has nonnegative
entries and satisfies $\Lambda \Phi_\phi = I_{\widehat{S}}$, then $\Lambda$ is supported on the
fibers of $\phi$. -/
theorem isSupportedOnFibers_of_mul_detKernel_eq_one [Fintype S] [DecidableEq SHat] [Semiring R]
    [PartialOrder R] [IsOrderedRing R] {ϕ : S → SHat} {Λ : Matrix SHat S R}
    (hΛ : ∀ y x, 0 ≤ Λ y x) (hΛΦ : Λ * detKernel (R := R) ϕ = 1) : IsSupportedOnFibers ϕ Λ := by
  intro y x hxy
  have hzero : (Λ * detKernel (R := R) ϕ) y (ϕ x) = 0 := by
    rw [hΛΦ, Matrix.one_apply_ne (Ne.symm hxy)]
  have hle : Λ y x ≤ (Λ * detKernel (R := R) ϕ) y (ϕ x) := by
    rw [Matrix.mul_apply]
    calc
      Λ y x = Λ y x * detKernel (R := R) ϕ x (ϕ x) := by simp
      _ ≤ ∑ z : S, Λ y z * detKernel (R := R) ϕ z (ϕ x) :=
        single_le_sum (fun z _ ↦ mul_nonneg (hΛ y z) (detKernel_nonneg ϕ z (ϕ x))) (mem_univ x)
  exact le_antisymm (hzero ▸ hle) (hΛ y x)

/-- Over an ordered semiring $R$, every Markov section $\Lambda$ for $\phi : S \to \widehat{S}$ is
supported on the fibers of $\phi$. -/
theorem IsMarkovSection.isSupportedOnFibers [Fintype S] [DecidableEq SHat] [Semiring R]
    [PartialOrder R] [IsOrderedRing R] {ϕ : S → SHat} {Λ : Matrix SHat S R}
    (hΛ : IsMarkovSection ϕ Λ) : IsSupportedOnFibers ϕ Λ :=
  isSupportedOnFibers_of_mul_detKernel_eq_one hΛ.isStochasticMatrix.nonneg hΛ.mul_detKernel

/-- Positive witness: `ProbabilityTheory.uniformFissionBool` is supported on the fibers of
`Prod.fst`. -/
lemma isSupportedOnFibers_uniformFissionBool : IsSupportedOnFibers Prod.fst uniformFissionBool := by
  intro y x hne; simp [uniformFissionBool_apply, hne]

/-- Negative witness: over any nontrivial semiring $R$, there exists a matrix on `Bool` not
supported on the fibers of `id`. -/
lemma exists_not_isSupportedOnFibers_bool [Semiring R] [Nontrivial R] :
    ∃ Λ : Matrix Bool Bool R, ¬ IsSupportedOnFibers id Λ :=
  ⟨fun _ _ ↦ 1, fun h ↦ one_ne_zero (h false true (by decide))⟩

/-- For $\phi : S \to \widehat{S}$ and $y \in \widehat{S}$, the diagonal fiber-indicator matrix on
$S$ has diagonal entries $1$ when $\phi(x) = y$ and $0$ otherwise. -/
def fiberIndicatorDiag [Zero R] [One R] [DecidableEq S] [DecidableEq SHat] (ϕ : S → SHat)
    (y : SHat) : Matrix S S R := diagonal (fun x ↦ if ϕ x = y then 1 else 0)

/-- Definitional equality for `ProbabilityTheory.fiberIndicatorDiag`. -/
lemma fiberIndicatorDiag_def [Zero R] [One R] [DecidableEq S] [DecidableEq SHat] (ϕ : S → SHat)
    (y : SHat) :
    fiberIndicatorDiag (R := R) ϕ y = diagonal (fun z ↦ if ϕ z = y then (1 : R) else 0) := (rfl)

/-- Entrywise evaluation of `ProbabilityTheory.fiberIndicatorDiag`. -/
@[simp, grind =]
lemma fiberIndicatorDiag_apply [Zero R] [One R] [DecidableEq S] [DecidableEq SHat] (ϕ : S → SHat)
    (y : SHat) (x x' : S) :
    fiberIndicatorDiag (R := R) ϕ y x x' =
      diagonal (fun z ↦ if ϕ z = y then (1 : R) else 0) x x' := rfl

/-- For $y \in \widehat{S}$, the diagonal state-indicator matrix on $\widehat{S}$ has diagonal
entry $1$ at $y$ and $0$ elsewhere. -/
def stateIndicatorDiag [Zero R] [One R] [DecidableEq SHat] (y : SHat) : Matrix SHat SHat R :=
  diagonal (fun y' ↦ if y' = y then 1 else 0)

/-- Definitional equality for `ProbabilityTheory.stateIndicatorDiag`. -/
lemma stateIndicatorDiag_def [Zero R] [One R] [DecidableEq SHat] (y : SHat) :
    stateIndicatorDiag (R := R) y = diagonal (fun y' ↦ if y' = y then (1 : R) else 0) := (rfl)

/-- Entrywise evaluation of `ProbabilityTheory.stateIndicatorDiag`. -/
@[simp, grind =]
lemma stateIndicatorDiag_apply [Zero R] [One R] [DecidableEq SHat] (y z z' : SHat) :
    stateIndicatorDiag (R := R) y z z' =
      diagonal (fun y' ↦ if y' = y then (1 : R) else 0) z z' := rfl

/-- If $\Lambda \in R^{\widehat{S} \times S}$ is supported on the fibers of
$\phi : S \to \widehat{S}$, then $\Lambda$ intertwines the diagonal fiber indicator at
$y \in \widehat{S}$ with the diagonal state indicator at $y$. -/
theorem mul_fiberIndicatorDiag_of_isSupportedOnFibers [Semiring R] [Fintype S] [Fintype SHat]
    [DecidableEq S] [DecidableEq SHat] {ϕ : S → SHat} {Λ : Matrix SHat S R}
    (hsupp : IsSupportedOnFibers ϕ Λ) (y : SHat) :
    Λ * fiberIndicatorDiag (R := R) ϕ y = stateIndicatorDiag (R := R) y * Λ := by
  ext y' x; rw [fiberIndicatorDiag_def, stateIndicatorDiag_def, mul_diagonal, diagonal_mul]
  by_cases hxy' : ϕ x = y'
  · subst hxy'; split_ifs <;> simp
  · rw [hsupp y' x hxy']; simp

/-- Given a finite observation schedule of time-step and state pairs in $T \times \widehat{S}$,
the upstairs cylinder matrix on $S$ applies $P_t$ followed by the fiber-indicator matrix at $y$
for each step. -/
def upstairsCylinderMatrix [Semiring R] [Fintype S] [DecidableEq S] [DecidableEq SHat]
    (ϕ : S → SHat) (P : Time → Matrix S S R) : List (Time × SHat) → Matrix S S R
  | [] => 1
  | (t, y) :: rest => P t * fiberIndicatorDiag (R := R) ϕ y * upstairsCylinderMatrix ϕ P rest

/-- Base case for `ProbabilityTheory.upstairsCylinderMatrix` on the empty observation schedule. -/
@[simp, grind =]
lemma upstairsCylinderMatrix_nil [Semiring R] [Fintype S] [DecidableEq S] [DecidableEq SHat]
    (ϕ : S → SHat) (P : Time → Matrix S S R) : upstairsCylinderMatrix ϕ P [] = 1 := rfl

/-- Recursive step for `ProbabilityTheory.upstairsCylinderMatrix` on a nonempty schedule. -/
@[simp, grind =]
lemma upstairsCylinderMatrix_cons [Semiring R] [Fintype S] [DecidableEq S] [DecidableEq SHat]
    (ϕ : S → SHat) (P : Time → Matrix S S R) (t : Time) (y : SHat) (rest : List (Time × SHat)) :
    upstairsCylinderMatrix ϕ P ((t, y) :: rest) =
      P t * fiberIndicatorDiag (R := R) ϕ y * upstairsCylinderMatrix ϕ P rest := rfl

/-- Given a finite observation schedule of time-step and state pairs in $T \times \widehat{S}$,
the downstairs cylinder matrix on $\widehat{S}$ applies $Q_t$ followed by the state-indicator
matrix at $y$ for each step. -/
def downstairsCylinderMatrix [Semiring R] [Fintype SHat] [DecidableEq SHat]
    (Q : Time → Matrix SHat SHat R) : List (Time × SHat) → Matrix SHat SHat R
  | [] => 1
  | (t, y) :: rest => Q t * stateIndicatorDiag (R := R) y * downstairsCylinderMatrix Q rest

/-- Base case for `ProbabilityTheory.downstairsCylinderMatrix` on the empty observation schedule.
-/
@[simp, grind =]
lemma downstairsCylinderMatrix_nil [Semiring R] [Fintype SHat] [DecidableEq SHat]
    (Q : Time → Matrix SHat SHat R) : downstairsCylinderMatrix Q [] = 1 := rfl

/-- Recursive step for `ProbabilityTheory.downstairsCylinderMatrix` on a nonempty schedule. -/
@[simp, grind =]
lemma downstairsCylinderMatrix_cons [Semiring R] [Fintype SHat] [DecidableEq SHat]
    (Q : Time → Matrix SHat SHat R) (t : Time) (y : SHat) (rest : List (Time × SHat)) :
    downstairsCylinderMatrix Q ((t, y) :: rest) =
      Q t * stateIndicatorDiag (R := R) y * downstairsCylinderMatrix Q rest := rfl

/-- If $\Lambda \Phi_\phi = I_{\widehat{S}}$, $\Lambda$ is supported on the fibers of $\phi$, and
$\Lambda P_t = \Lambda P_t \Phi_\phi \Lambda$ for all $t \in T$, then sandwiching the upstairs
cylinder matrix between $\Lambda$ and $\Phi_\phi$ equals the downstairs cylinder matrix for
$Q_t = \Lambda P_t \Phi_\phi$. -/
theorem mul_upstairsCylinderMatrix_detKernel [Semiring R] [Fintype S] [Fintype SHat]
    [DecidableEq S] [DecidableEq SHat] {ϕ : S → SHat} {Λ : Matrix SHat S R}
    {P : Time → Matrix S S R} (hΛΦ : Λ * detKernel (R := R) ϕ = 1)
    (hsupp : IsSupportedOnFibers ϕ Λ) (hInter : ∀ t, Λ * P t = Λ * P t * detKernel (R := R) ϕ * Λ)
    (obs : List (Time × SHat)) : Λ * upstairsCylinderMatrix ϕ P obs * detKernel (R := R) ϕ =
    downstairsCylinderMatrix (fusedFamily Λ P (detKernel (R := R) ϕ)) obs := by
  induction obs with
  | nil => simpa using hΛΦ
  | cons hd rest ih =>
    obtain ⟨t, y⟩ := hd; rw [upstairsCylinderMatrix_cons]
    calc
      Λ * (P t * fiberIndicatorDiag (R := R) ϕ y * upstairsCylinderMatrix ϕ P rest) *
            detKernel (R := R) ϕ
          = (Λ * P t) * fiberIndicatorDiag (R := R) ϕ y * upstairsCylinderMatrix ϕ P rest *
              detKernel (R := R) ϕ := by simp only [Matrix.mul_assoc]
      _ = (Λ * P t * detKernel (R := R) ϕ * Λ) * fiberIndicatorDiag (R := R) ϕ y *
            upstairsCylinderMatrix ϕ P rest * detKernel (R := R) ϕ := by rw [← hInter t]
      _ = fusedFamily Λ P (detKernel (R := R) ϕ) t * (Λ * fiberIndicatorDiag (R := R) ϕ y) *
            upstairsCylinderMatrix ϕ P rest * detKernel (R := R) ϕ := by
        simp only [fusedFamily_apply_eq, Matrix.mul_assoc]
      _ = fusedFamily Λ P (detKernel (R := R) ϕ) t * stateIndicatorDiag (R := R) y *
            (Λ * upstairsCylinderMatrix ϕ P rest * detKernel (R := R) ϕ) := by
        rw [mul_fiberIndicatorDiag_of_isSupportedOnFibers hsupp y]; simp only [Matrix.mul_assoc]
      _ = downstairsCylinderMatrix (fusedFamily Λ P (detKernel (R := R) ϕ)) ((t, y) :: rest) := by
        rw [ih, downstairsCylinderMatrix_cons]

/-- If $\Lambda \Phi_\phi = I_{\widehat{S}}$, $\Lambda$ is supported on the fibers of $\phi$, and
$\Lambda P_t = \Lambda P_t \Phi_\phi \Lambda$ for all $t \in T$, then starting from initial law
$\Lambda(y, \cdot)$ the projected finite-dimensional cylinder mass of $\phi(X_t)$ equals the
downstairs Markov cylinder mass started at $y \in \widehat{S}$. -/
theorem rogers_pitman_cylinder_distribution [Semiring R] [Fintype S] [Fintype SHat]
    [DecidableEq S] [DecidableEq SHat] {ϕ : S → SHat} {Λ : Matrix SHat S R}
    {P : Time → Matrix S S R} (hΛΦ : Λ * detKernel (R := R) ϕ = 1) (hsupp : IsSupportedOnFibers ϕ Λ)
    (hInter : ∀ t, Λ * P t = Λ * P t * detKernel (R := R) ϕ * Λ) (y : SHat)
    (obs : List (Time × SHat)) :
    ∑ x : S, ((Pi.single y (1 : R) ᵥ* Λ) ᵥ* upstairsCylinderMatrix ϕ P obs) x =
      ∑ z : SHat, (Pi.single y (1 : R) ᵥ*
        downstairsCylinderMatrix (fusedFamily Λ P (detKernel (R := R) ϕ)) obs) z := by
  have hsum (v : S → R) : ∑ z : SHat, (v ᵥ* detKernel (R := R) ϕ) z = ∑ x : S, v x := by
    calc
      ∑ z : SHat, (v ᵥ* detKernel (R := R) ϕ) z
          = ∑ x : S, v x * (detKernel (R := R) ϕ *ᵥ 1) x := by
            simp only [vecMul, mulVec, dotProduct, Pi.one_apply, mul_one, mul_sum]; exact sum_comm
      _ = ∑ x : S, v x := by rw [detKernel_mulVec_one]; simp
  rw [← hsum, vecMul_vecMul, vecMul_vecMul, ← Matrix.mul_assoc,
    mul_upstairsCylinderMatrix_detKernel hΛΦ hsupp hInter obs]

/-- Over an ordered semiring $R$, if $\Lambda \in R^{\widehat{S} \times S}$ has nonnegative
entries, satisfies $\Lambda \Phi_\phi = I_{\widehat{S}}$, and intertwines $P_t$ via
$\Lambda P_t = \Lambda P_t \Phi_\phi \Lambda$ for all $t \in T$, then the projected cylinder mass
started from $\Lambda(y, \cdot)$ equals the downstairs Markov cylinder mass started at $y$. -/
theorem rogers_pitman_cylinder_distribution_of_nonneg [Semiring R] [PartialOrder R]
    [IsOrderedRing R] [Fintype S] [Fintype SHat] [DecidableEq S] [DecidableEq SHat]
    {ϕ : S → SHat} {Λ : Matrix SHat S R} {P : Time → Matrix S S R} (hΛ : ∀ y x, 0 ≤ Λ y x)
    (hΛΦ : Λ * detKernel (R := R) ϕ = 1)
    (hInter : ∀ t, Λ * P t = Λ * P t * detKernel (R := R) ϕ * Λ) (y : SHat)
    (obs : List (Time × SHat)) :
    ∑ x : S, ((Pi.single y (1 : R) ᵥ* Λ) ᵥ* upstairsCylinderMatrix ϕ P obs) x =
      ∑ z : SHat, (Pi.single y (1 : R) ᵥ*
        downstairsCylinderMatrix (fusedFamily Λ P (detKernel (R := R) ϕ)) obs) z :=
  rogers_pitman_cylinder_distribution hΛΦ
    (isSupportedOnFibers_of_mul_detKernel_eq_one hΛ hΛΦ) hInter y obs

/-- Over an ordered semiring $R$, if $\Lambda$ is a Markov section for $\phi : S \to \widehat{S}$
intertwining $(P_t)_{t \in T}$ via $\Lambda P_t = \Lambda P_t \Phi_\phi \Lambda$ for all $t \in T$,
then starting from initial law $\Lambda(y, \cdot)$ the projected cylinder mass equals the
downstairs Markov cylinder mass started at $y \in \widehat{S}$. -/
theorem IsMarkovSection.rogers_pitman_cylinder_distribution [Semiring R] [PartialOrder R]
    [IsOrderedRing R] [Fintype S] [Fintype SHat] [DecidableEq S] [DecidableEq SHat]
    {ϕ : S → SHat} {Λ : Matrix SHat S R} (hΛ : IsMarkovSection ϕ Λ) {P : Time → Matrix S S R}
    (hInter : ∀ t, Λ * P t = Λ * P t * detKernel (R := R) ϕ * Λ) (y : SHat)
    (obs : List (Time × SHat)) :
    ∑ x : S, ((Pi.single y (1 : R) ᵥ* Λ) ᵥ* upstairsCylinderMatrix ϕ P obs) x =
      ∑ z : SHat, (Pi.single y (1 : R) ᵥ*
        downstairsCylinderMatrix (fusedFamily Λ P (detKernel (R := R) ϕ)) obs) z :=
  rogers_pitman_cylinder_distribution_of_nonneg hΛ.isStochasticMatrix.nonneg hΛ.mul_detKernel
    hInter y obs

end ProbabilityTheory

end RogersPitmanIntertwining

section MarkovProcessDuality

open MeasureTheory Matrix Finset
open scoped ENNReal NNReal Matrix

namespace ProbabilityTheory

variable {R X Y W Time : Type*}

/-- Two operators $L_X \in R^{X \times X}$ and $L_Y \in R^{Y \times Y}$ on finite state spaces are
dual with respect to a duality matrix $D \in R^{X \times Y}$ if $L_X D = D L_Y^{\mathsf{T}}$. -/
def IsDualOperator [Fintype X] [Fintype Y] [Mul R] [AddCommMonoid R] (L_X : Matrix X X R)
    (L_Y : Matrix Y Y R) (D : Matrix X Y R) : Prop := L_X * D = D * L_Yᵀ

/-- Unfolding equivalence for `ProbabilityTheory.IsDualOperator`. -/
@[simp, grind =]
lemma isDualOperator_iff [Fintype X] [Fintype Y] [Mul R] [AddCommMonoid R] (L_X : Matrix X X R)
    (L_Y : Matrix Y Y R) (D : Matrix X Y R) : IsDualOperator L_X L_Y D ↔ L_X * D = D * L_Yᵀ :=
  Iff.rfl

/-- Over a commutative semiring, operator duality is symmetric upon transposing the duality
matrix $D$. -/
theorem isDualOperator_transpose_iff [Fintype X] [Fintype Y] [CommSemiring R]
    (L_X : Matrix X X R) (L_Y : Matrix Y Y R) (D : Matrix X Y R) :
    IsDualOperator L_Y L_X Dᵀ ↔ IsDualOperator L_X L_Y D := by
  rw [isDualOperator_iff, isDualOperator_iff]
  constructor <;> intro h <;> simpa [Matrix.transpose_mul] using (congrArg Matrix.transpose h).symm

/-- Two time-indexed families $(P_{X,t})_{t \in T}$ and $(P_{Y,t})_{t \in T}$ on finite state
spaces are dual with respect to $D \in R^{X \times Y}$ if $P_{X,t}$ and $P_{Y,t}$ are dual with
respect to $D$ for every $t \in T$. -/
def IsDualFamily [Fintype X] [Fintype Y] [Mul R] [AddCommMonoid R] (P_X : Time → Matrix X X R)
    (P_Y : Time → Matrix Y Y R) (D : Matrix X Y R) : Prop := ∀ t, IsDualOperator (P_X t) (P_Y t) D

/-- Unfolding equivalence for `ProbabilityTheory.IsDualFamily`. -/
@[simp, grind =]
lemma isDualFamily_iff [Fintype X] [Fintype Y] [Mul R] [AddCommMonoid R]
    (P_X : Time → Matrix X X R) (P_Y : Time → Matrix Y Y R) (D : Matrix X Y R) :
    IsDualFamily P_X P_Y D ↔ ∀ t, IsDualOperator (P_X t) (P_Y t) D := Iff.rfl

/-- Two time-indexed families $(P_{X,t})_{t \in T}$ and $(P_{Y,t})_{t \in T}$ on finite state
spaces are expectation-dual with respect to $D \in R^{X \times Y}$ if
$\sum_{x' \in X} P_{X,t}(x, x') D(x', y) = \sum_{y' \in Y} P_{Y,t}(y, y') D(x, y')$ for all
$t \in T$ and $(x, y) \in X \times Y$. -/
def IsExpectationDual [Fintype X] [Fintype Y] [Mul R] [AddCommMonoid R]
    (P_X : Time → Matrix X X R) (P_Y : Time → Matrix Y Y R) (D : Matrix X Y R) : Prop :=
  ∀ t x y, ∑ x', P_X t x x' * D x' y = ∑ y', P_Y t y y' * D x y'

/-- Unfolding equivalence for `ProbabilityTheory.IsExpectationDual`. -/
@[simp, grind =]
lemma isExpectationDual_iff [Fintype X] [Fintype Y] [Mul R] [AddCommMonoid R]
    (P_X : Time → Matrix X X R) (P_Y : Time → Matrix Y Y R) (D : Matrix X Y R) :
    IsExpectationDual P_X P_Y D ↔
      ∀ t x y, ∑ x', P_X t x x' * D x' y = ∑ y', P_Y t y y' * D x y' := Iff.rfl

/-- Over any commutative semiring $R$ on finite state spaces $X$ and $Y$, the matrix equation
$P_X D = D P_Y^{\mathsf{T}}$ holds if and only if
$\sum_{x' \in X} P_X(x, x') D(x', y) = \sum_{y' \in Y} P_Y(y, y') D(x, y')$ for all
$(x, y) \in X \times Y$. -/
theorem isDualOperator_iff_expectation [Fintype X] [Fintype Y] [CommSemiring R]
    (P_X : Matrix X X R) (P_Y : Matrix Y Y R) (D : Matrix X Y R) :
    IsDualOperator P_X P_Y D ↔ ∀ x y, ∑ x', P_X x x' * D x' y = ∑ y', P_Y y y' * D x y' := by
  rw [isDualOperator_iff, ← Matrix.ext_iff]; refine forall₂_congr fun x y ↦ ?_
  simp only [Matrix.mul_apply, transpose_apply]
  exact ⟨fun h ↦ h.trans (sum_congr rfl fun y' _ ↦ mul_comm (D x y') (P_Y y y')),
    fun h ↦ h.trans (sum_congr rfl fun y' _ ↦ mul_comm (P_Y y y') (D x y'))⟩

/-- Over any commutative semiring $R$ on finite state spaces $X$ and $Y$, two families
$(P_{X,t})_{t \in T}$ and $(P_{Y,t})_{t \in T}$ satisfy $P_{X,t} D = D P_{Y,t}^{\mathsf{T}}$ for
all $t \in T$ if and only if their single-step expectations of $D$ agree at every $t, x, y$. -/
theorem isDualFamily_iff_isExpectationDual [Fintype X] [Fintype Y] [CommSemiring R]
    (P_X : Time → Matrix X X R) (P_Y : Time → Matrix Y Y R) (D : Matrix X Y R) :
    IsDualFamily P_X P_Y D ↔ IsExpectationDual P_X P_Y D :=
  forall_congr' fun t ↦ isDualOperator_iff_expectation (P_X t) (P_Y t) D

/-- If $P_X$ and $P_Y$ are dual with respect to $D$, then for every $n \in \mathbb{N}$ the matrix
powers $P_X^n$ and $P_Y^n$ are dual with respect to $D$. -/
theorem IsDualOperator.pow [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [CommSemiring R] {P_X : Matrix X X R} {P_Y : Matrix Y Y R} {D : Matrix X Y R}
    (hD : IsDualOperator P_X P_Y D) (n : ℕ) : IsDualOperator (P_X ^ n) (P_Y ^ n) D := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, isDualOperator_iff, transpose_one, Matrix.one_mul, Matrix.mul_one]
  | succ n ih =>
    rw [isDualOperator_iff, pow_succ, Matrix.mul_assoc, hD, ← Matrix.mul_assoc, ih,
      Matrix.mul_assoc, ← transpose_mul, ← pow_succ']

/-- An operator $L \in R^{X \times X}$ on a finite state space $X$ is self-dual with respect to
$D \in R^{X \times X}$ if $L D = D L^{\mathsf{T}}$. -/
def IsSelfDualOperator [Fintype X] [Mul R] [AddCommMonoid R] (L : Matrix X X R) (D : Matrix X X R) :
    Prop := IsDualOperator L L D

/-- Unfolding equivalence for `ProbabilityTheory.IsSelfDualOperator`. -/
@[simp, grind =]
lemma isSelfDualOperator_iff [Fintype X] [Mul R] [AddCommMonoid R] (L : Matrix X X R)
    (D : Matrix X X R) : IsSelfDualOperator L D ↔ L * D = D * Lᵀ := Iff.rfl

/-- If $P$ is self-dual with respect to $D$, then every natural power $P^n$ is self-dual with
respect to $D$. -/
theorem IsSelfDualOperator.pow [Fintype X] [DecidableEq X] [CommSemiring R]
    {P D : Matrix X X R} (hD : IsSelfDualOperator P D) (n : ℕ) : IsSelfDualOperator (P ^ n) D :=
  IsDualOperator.pow hD n

/-- Positive witness for `ProbabilityTheory.IsDualOperator` between a lifted swap operator on
`Fin 2 × Fin 2` and `ProbabilityTheory.swapMatrixFinTwo` via `detKernel Prod.fst`. -/
lemma isDualOperator_fst_swapMatrixFinTwo :
    IsDualOperator (of fun u v : Fin 2 × Fin 2 ↦ if u.1 ≠ v.1 ∧ u.2 = v.2 then (1 : ℝ) else 0)
      swapMatrixFinTwo (detKernel (R := ℝ) (Prod.fst : Fin 2 × Fin 2 → Fin 2)) := by
  ext ⟨u1, u2⟩ y; rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  fin_cases u1 <;> fin_cases u2 <;> fin_cases y <;>
    norm_num [swapMatrixFinTwo_apply, detKernel_apply]

/-- Negative witness for `ProbabilityTheory.IsDualOperator` over any nontrivial semiring $R$ on
`Fin 2 × Fin 2` and `Fin 2`. -/
lemma exists_not_isDualOperator_fin_two [Semiring R] [Nontrivial R] :
    ∃ (L_X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) (L_Y : Matrix (Fin 2) (Fin 2) R)
      (D : Matrix (Fin 2 × Fin 2) (Fin 2) R), ¬ IsDualOperator L_X L_Y D := by
  refine ⟨0, 1, detKernel (R := R) Prod.fst, ?_⟩
  rw [isDualOperator_iff, Matrix.zero_mul, transpose_one, Matrix.mul_one]
  exact fun h ↦
    zero_ne_one (α := R) (by simpa [detKernel_apply] using congr_fun (congr_fun h (0, 0)) 0)

/-- Positive witness: `ProbabilityTheory.swapMatrixFinTwo` is self-dual with respect to itself. -/
lemma isSelfDualOperator_swapMatrixFinTwo :
    IsSelfDualOperator swapMatrixFinTwo swapMatrixFinTwo := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [swapMatrixFinTwo_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Negative witness for `ProbabilityTheory.IsSelfDualOperator` over any nontrivial semiring $R$ on
`Fin 2`. -/
lemma exists_not_isSelfDualOperator_fin_two [Semiring R] [Nontrivial R] :
    ∃ L : Matrix (Fin 2) (Fin 2) R, ¬ IsSelfDualOperator L 1 := by
  refine ⟨of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0), ?_⟩
  rw [isSelfDualOperator_iff, Matrix.mul_one, Matrix.one_mul]
  exact fun h ↦ by simpa using congr_fun (congr_fun h 0) 1

/-- Positive witness for `ProbabilityTheory.IsDualFamily` using powers of
`ProbabilityTheory.swapMatrixFinTwo`. -/
lemma isDualFamily_swapMatrixFinTwo_pow :
    IsDualFamily (fun n : ℕ ↦ swapMatrixFinTwo ^ n) (fun n : ℕ ↦ swapMatrixFinTwo ^ n)
      swapMatrixFinTwo := fun n ↦ isSelfDualOperator_swapMatrixFinTwo.pow n

/-- Negative witness for `ProbabilityTheory.IsDualFamily` over any nontrivial semiring $R$ on
`Fin 2`. -/
lemma exists_not_isDualFamily_fin_two [Semiring R] [Nontrivial R] :
    ∃ (P_X P_Y : ℕ → Matrix (Fin 2) (Fin 2) R) (D : Matrix (Fin 2) (Fin 2) R),
      ¬ IsDualFamily P_X P_Y D := by
  obtain ⟨L, hL⟩ := exists_not_isSelfDualOperator_fin_two (R := R)
  exact ⟨fun _ ↦ L, fun _ ↦ L, 1, fun h ↦ hL (h 0)⟩

/-- Positive witness for `ProbabilityTheory.IsExpectationDual` using powers of
`ProbabilityTheory.swapMatrixFinTwo`. -/
lemma isExpectationDual_swapMatrixFinTwo_pow :
    IsExpectationDual (fun n : ℕ ↦ swapMatrixFinTwo ^ n) (fun n : ℕ ↦ swapMatrixFinTwo ^ n)
      swapMatrixFinTwo :=
  (isDualFamily_iff_isExpectationDual _ _ _).mp isDualFamily_swapMatrixFinTwo_pow

/-- Negative witness for `ProbabilityTheory.IsExpectationDual` on `Fin 2`. -/
lemma exists_not_isExpectationDual_fin_two :
    ∃ (P_X P_Y : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ),
      ¬ IsExpectationDual P_X P_Y D := by
  obtain ⟨P_X, P_Y, D, hD⟩ := exists_not_isDualFamily_fin_two (R := ℝ)
  exact ⟨P_X, P_Y, D, fun h ↦ hD ((isDualFamily_iff_isExpectationDual _ _ _).mpr h)⟩

/-- A row vector $\pi : X \to R$ on a finite state space $X$ is a stationary measure for
$P \in R^{X \times X}$ if $\pi P = \pi$. -/
def IsStationaryMeasure [Fintype X] [Semiring R] (P : Matrix X X R) (π : X → R) : Prop :=
  π ᵥ* P = π

/-- Unfolding equivalence for `ProbabilityTheory.IsStationaryMeasure`. -/
@[simp, grind =]
lemma isStationaryMeasure_iff [Fintype X] [Semiring R] (P : Matrix X X R) (π : X → R) :
    IsStationaryMeasure P π ↔ π ᵥ* P = π := Iff.rfl

/-- For a finite kernel $\kappa$ and a finite measure $\mu$ on a finite measurable space $\alpha$
with measurable singletons, $\mu$ is $\kappa$-invariant (`ProbabilityTheory.Kernel.Invariant`) if
and only if its singleton-mass vector $a \mapsto (\mu\{a\}).\mathrm{toNNReal}$ is a stationary
measure for $\kappa.\mathrm{toMatrix}$. -/
theorem Kernel.invariant_iff_isStationaryMeasure_toMatrix {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (κ : Kernel α α) [IsFiniteKernel κ]
    (μ : Measure α) [IsFiniteMeasure μ] :
    κ.Invariant μ ↔ IsStationaryMeasure κ.toMatrix (fun a ↦ (μ {a}).toNNReal) := by
  rw [Kernel.invariant_iff_vecMul, isStationaryMeasure_iff]

/-- Positive witness: the uniform probability vector $(1/2, 1/2)$ is stationary for
`ProbabilityTheory.swapMatrixFinTwo`. -/
lemma isStationaryMeasure_swapMatrixFinTwo :
    IsStationaryMeasure swapMatrixFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  ext i; fin_cases i <;> norm_num [swapMatrixFinTwo_apply, vecMul, dotProduct, Fin.sum_univ_two]

/-- Negative witness: over a nontrivial semiring $R$ on a nonempty finite state space, there exists
a row vector that is not stationary for the zero matrix. -/
lemma not_isStationaryMeasure_zero [Fintype X] [Nonempty X] [Semiring R] [Nontrivial R] :
    ∃ π : X → R, ¬ IsStationaryMeasure (0 : Matrix X X R) π := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; exact ⟨fun _ ↦ 1, fun h ↦ by simpa using congr_fun h x₀⟩

/-- If $\pi_X$ is stationary for $P_X$, then $\pi_X (P_X D) = \pi_X D$ for every matrix $D$. -/
lemma vecMul_mul_eq_of_isStationaryMeasure [Fintype X] [Semiring R] {P_X : Matrix X X R}
    {π_X : X → R} (hπ : IsStationaryMeasure P_X π_X) (D : Matrix X Y R) :
    π_X ᵥ* (P_X * D) = π_X ᵥ* D := by rw [← vecMul_vecMul, hπ]

/-- If $\pi_X$ is stationary for $P_X$ and $P_X, P_Y$ are dual with respect to $D$, then
$\pi_X D$ is left-invariant under $P_Y^{\mathsf{T}}$. -/
lemma vecMul_transpose_eq_of_isStationaryMeasure_of_isDualOperator [Fintype X] [Fintype Y]
    [Semiring R] {P_X : Matrix X X R} {P_Y : Matrix Y Y R} {D : Matrix X Y R} {π_X : X → R}
    (hπ : IsStationaryMeasure P_X π_X) (hD : IsDualOperator P_X P_Y D) :
    (π_X ᵥ* D) ᵥ* P_Yᵀ = π_X ᵥ* D := by
  rw [vecMul_vecMul, ← hD, vecMul_mul_eq_of_isStationaryMeasure hπ D]

/-- If $\pi_X$ is a stationary measure for $P_X$ and $P_X, P_Y$ are dual with respect to $D$,
then the dual pushforward $\pi_X D$ is right-invariant for $P_Y$: $P_Y (\pi_X D) = \pi_X D$. -/
theorem mulVec_vecMul_eq_of_isStationaryMeasure_of_isDualOperator [Fintype X] [Fintype Y]
    [CommSemiring R] {P_X : Matrix X X R} {P_Y : Matrix Y Y R} {D : Matrix X Y R} {π_X : X → R}
    (hπ : IsStationaryMeasure P_X π_X) (hD : IsDualOperator P_X P_Y D) :
    P_Y *ᵥ (π_X ᵥ* D) = π_X ᵥ* D := by
  rw [← vecMul_transpose, vecMul_transpose_eq_of_isStationaryMeasure_of_isDualOperator hπ hD]

/-- Over a Hausdorff topological commutative semiring $R$, if $(P_{X,t})$ and $(P_{Y,t})$ are
eventually dual with respect to $D$ along a nontrivial filter $\mathcal{F}$ and for fixed states
$x \in X$, $y \in Y$ the rows $P_{X,t}(x, \cdot)$ and $P_{Y,t}(y, \cdot)$ converge pointwise to
$\pi_X$ and $\pi_Y$, then $(\pi_X D)(y) = (D \pi_Y)(x)$. -/
theorem stationary_expectation_eq_of_tendsto [Fintype X] [Fintype Y] [CommSemiring R]
    [TopologicalSpace R] [T2Space R] [ContinuousAdd R] [ContinuousMul R]
    {P_X : Time → Matrix X X R} {P_Y : Time → Matrix Y Y R} {D : Matrix X Y R} {π_X : X → R}
    {π_Y : Y → R} {l : Filter Time} [l.NeBot] (x : X) (y : Y)
    (hDual : ∀ᶠ t in l, IsDualOperator (P_X t) (P_Y t) D)
    (hLimX : ∀ x', Filter.Tendsto (fun t ↦ P_X t x x') l (nhds (π_X x')))
    (hLimY : ∀ y', Filter.Tendsto (fun t ↦ P_Y t y y') l (nhds (π_Y y'))) :
    (π_X ᵥ* D) y = (D *ᵥ π_Y) x := by
  have hLHS : Filter.Tendsto (fun t ↦ ∑ x', P_X t x x' * D x' y) l (nhds ((π_X ᵥ* D) y)) := by
    simpa [vecMul, dotProduct] using
      tendsto_finsetSum univ fun x' _ ↦ (hLimX x').mul tendsto_const_nhds
  have hRHS : Filter.Tendsto (fun t ↦ ∑ y', P_Y t y y' * D x y') l (nhds ((D *ᵥ π_Y) x)) := by
    have hsum : ∑ y', π_Y y' * D x y' = (D *ᵥ π_Y) x := by simp [mulVec, dotProduct, mul_comm]
    rw [← hsum]; exact tendsto_finsetSum univ fun y' _ ↦ (hLimY y').mul tendsto_const_nhds
  have hEq : (fun t ↦ ∑ x', P_X t x x' * D x' y) =ᶠ[l] (fun t ↦ ∑ y', P_Y t y y' * D x y') :=
    hDual.mono fun t ht ↦ (isDualOperator_iff_expectation (P_X t) (P_Y t) D).mp ht x y
  exact tendsto_nhds_unique (hLHS.congr' hEq) hRHS

/-- A kernel $c \in R^{X \times Y}$ is jointly invariant under $(L_X, L_Y)$ if $c(x', y) = c(x, y)$
whenever $L_X(x, x') \ne 0$ and $c(x, y') = c(x, y)$ whenever $L_Y(y, y') \ne 0$. -/
def IsInvariantFunction [Zero R] (L_X : Matrix X X R) (L_Y : Matrix Y Y R)
    (c : Matrix X Y R) : Prop :=
  (∀ x x' y, L_X x x' ≠ 0 → c x' y = c x y) ∧ ∀ x y y', L_Y y y' ≠ 0 → c x y' = c x y

/-- Unfolding equivalence for `ProbabilityTheory.IsInvariantFunction`. -/
@[simp, grind =]
lemma isInvariantFunction_iff [Zero R] (L_X : Matrix X X R) (L_Y : Matrix Y Y R)
    (c : Matrix X Y R) :
    IsInvariantFunction L_X L_Y c ↔
      (∀ x x' y, L_X x x' ≠ 0 → c x' y = c x y) ∧ ∀ x y y', L_Y y y' ≠ 0 → c x y' = c x y :=
  Iff.rfl

/-- Left invariance projection of `ProbabilityTheory.IsInvariantFunction`. -/
lemma IsInvariantFunction.left [Zero R] {L_X : Matrix X X R} {L_Y : Matrix Y Y R}
    {c : Matrix X Y R} (hc : IsInvariantFunction L_X L_Y c) {x x' : X} (y : Y)
    (hx : L_X x x' ≠ 0) : c x' y = c x y := hc.1 x x' y hx

/-- Right invariance projection of `ProbabilityTheory.IsInvariantFunction`. -/
lemma IsInvariantFunction.right [Zero R] {L_X : Matrix X X R} {L_Y : Matrix Y Y R}
    {c : Matrix X Y R} (hc : IsInvariantFunction L_X L_Y c) (x : X) {y y' : Y}
    (hy : L_Y y y' ≠ 0) : c x y' = c x y := hc.2 x y y' hy

/-- Positive witness for `ProbabilityTheory.IsInvariantFunction` on `Fin 3`. -/
lemma isInvariantFunction_fin_three [Semiring R] :
    IsInvariantFunction (of fun i j : Fin 3 ↦ if i = 0 ∧ j = 1 then (1 : R) else 0)
      (of fun i j : Fin 3 ↦ if i = 0 ∧ j = 1 then (1 : R) else 0)
      (of fun x y : Fin 3 ↦ if x = 2 ∧ y = 2 then (1 : R) else 0) := by
  refine ⟨fun x x' y hne ↦ ?_, fun x y y' hne ↦ ?_⟩
  · have hx : x = 0 ∧ x' = 1 := by by_contra h; exact hne (by simp [h])
    simp [show x ≠ 2 by rw [hx.1]; decide, show x' ≠ 2 by rw [hx.2]; decide]
  · have hy : y = 0 ∧ y' = 1 := by by_contra h; exact hne (by simp [h])
    simp [show y ≠ 2 by rw [hy.1]; decide, show y' ≠ 2 by rw [hy.2]; decide]

/-- Negative witness for `ProbabilityTheory.IsInvariantFunction` over any nontrivial semiring $R$
on `Fin 2`. -/
lemma exists_not_isInvariantFunction_fin_two [Semiring R] [Nontrivial R] :
    ∃ (L_X L_Y c : Matrix (Fin 2) (Fin 2) R), ¬ IsInvariantFunction L_X L_Y c := by
  refine ⟨of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0), 0,
    of (fun x _ ↦ if x = 0 then 1 else 0), fun h ↦ ?_⟩
  simpa using h.left 0 (x := 0) (x' := 1) (by simp)

/-- If $c \in R^{X \times Y}$ is jointly invariant under $(L_X, L_Y)$ and $D \in R^{X \times Y}$ is
a duality matrix between $L_X$ and $L_Y$, then the Hadamard product $c \odot D$ is also a duality
matrix between $L_X$ and $L_Y$. -/
theorem IsDualOperator.hadamard_of_isInvariantFunction [Fintype X] [Fintype Y]
    [CommSemiring R] {L_X : Matrix X X R} {L_Y : Matrix Y Y R} {D c : Matrix X Y R}
    (hc : IsInvariantFunction L_X L_Y c) (hD : IsDualOperator L_X L_Y D) :
    IsDualOperator L_X L_Y (c ⊙ D) := by
  ext x y
  have hLHS : (L_X * (c ⊙ D)) x y = c x y * (L_X * D) x y := by
    rw [Matrix.mul_apply, Matrix.mul_apply, mul_sum]; refine sum_congr rfl fun x' _ ↦ ?_
    by_cases hx' : L_X x x' = 0
    · simp [hx']
    · rw [hadamard_apply, hc.left y hx', mul_left_comm]
  have hRHS : ((c ⊙ D) * L_Yᵀ) x y = c x y * (D * L_Yᵀ) x y := by
    rw [Matrix.mul_apply, Matrix.mul_apply, mul_sum]; refine sum_congr rfl fun y' _ ↦ ?_
    rw [transpose_apply]
    by_cases hy' : L_Y y y' = 0
    · simp [hy']
    · rw [hadamard_apply, hc.right x hy', mul_assoc]
  rw [hLHS, hRHS, hD]

/-- The constant duality matrix $C_c \in R^{X \times Y}$ has every entry equal to $c \in R$. -/
def constDuality (c : R) : Matrix X Y R := fun _ _ ↦ c

/-- Definitional equality for `ProbabilityTheory.constDuality`. -/
lemma constDuality_def (c : R) : constDuality (X := X) (Y := Y) c = fun _ _ ↦ c := (rfl)

/-- Entrywise evaluation of `ProbabilityTheory.constDuality`. -/
@[simp, grind =]
lemma constDuality_apply (c : R) (x : X) (y : Y) : constDuality (X := X) (Y := Y) c x y = c := rfl

/-- Given $\pi : Y \to R$, the right-coordinate duality matrix $R_\pi \in R^{X \times Y}$ has
entries $R_\pi(x, y) = \pi(y)$. -/
def rightFunctionDuality (π : Y → R) : Matrix X Y R := fun _ y ↦ π y

/-- Definitional equality for `ProbabilityTheory.rightFunctionDuality`. -/
lemma rightFunctionDuality_def (π : Y → R) :
    rightFunctionDuality (X := X) π = fun _ y ↦ π y := (rfl)

/-- Entrywise evaluation of `ProbabilityTheory.rightFunctionDuality`. -/
@[simp, grind =]
lemma rightFunctionDuality_apply (π : Y → R) (x : X) (y : Y) :
    rightFunctionDuality (X := X) π x y = π y := rfl

/-- If every row of $P_X$ sums to $1$ and $\pi : Y \to R$ satisfies $P_Y \pi = \pi$, then
$R_\pi(x, y) = \pi(y)$ is a duality matrix between $P_X$ and $P_Y$. -/
theorem isDualOperator_rightFunctionDuality [Fintype X] [Fintype Y] [CommSemiring R]
    {P_X : Matrix X X R} {P_Y : Matrix Y Y R} {π : Y → R} (hPX : ∀ x, ∑ x', P_X x x' = 1)
    (hπ : P_Y *ᵥ π = π) : IsDualOperator P_X P_Y (rightFunctionDuality π) := by
  ext x y
  have hLHS : (P_X * rightFunctionDuality (X := X) π) x y = π y := by
    simp [Matrix.mul_apply, ← sum_mul, hPX x]
  have hRHS : (rightFunctionDuality (X := X) π * P_Yᵀ) x y = π y := by
    calc
      (rightFunctionDuality (X := X) π * P_Yᵀ) x y = ∑ y', π y' * P_Y y y' := by
        simp [Matrix.mul_apply]
      _ = (P_Y *ᵥ π) y := by simp [mulVec, dotProduct, mul_comm]
      _ = π y := congr_fun hπ y
  rw [hLHS, hRHS]

/-- If both $P_X$ and $P_Y$ have unit row sums, then for every $c \in R$ the constant matrix $C_c$
is a duality matrix between $P_X$ and $P_Y$. -/
theorem isDualOperator_constDuality_of_row_sum_eq_one [Fintype X] [Fintype Y] [Semiring R]
    {P_X : Matrix X X R} {P_Y : Matrix Y Y R} (hPX : ∀ x, ∑ x', P_X x x' = 1)
    (hPY : ∀ y, ∑ y', P_Y y y' = 1) (c : R) : IsDualOperator P_X P_Y (constDuality c) := by
  ext x y; simp [Matrix.mul_apply, ← sum_mul, ← mul_sum, hPX x, hPY y]

/-- If $Z_X$ commutes with $L_X$ and $D$ is a duality matrix between $L_X$ and $L_Y$, then
$Z_X D$ is also a duality matrix between $L_X$ and $L_Y$. -/
theorem IsDualOperator.mul_left_of_comm [Fintype X] [Fintype Y] [Semiring R]
    {L_X Z_X : Matrix X X R} {L_Y : Matrix Y Y R} {D : Matrix X Y R}
    (hD : IsDualOperator L_X L_Y D) (hZ : L_X * Z_X = Z_X * L_X) :
    IsDualOperator L_X L_Y (Z_X * D) := by
  rw [isDualOperator_iff, ← Matrix.mul_assoc, hZ, Matrix.mul_assoc, hD, Matrix.mul_assoc]

/-- If $Z_Y^{\mathsf{T}}$ commutes with $L_Y$ and $D$ is a duality matrix between $L_X$ and $L_Y$,
then $D Z_Y$ is also a duality matrix between $L_X$ and $L_Y$. -/
theorem IsDualOperator.mul_right_of_comm_transpose [Fintype X] [Fintype Y] [CommSemiring R]
    {L_X : Matrix X X R} {L_Y Z_Y : Matrix Y Y R} {D : Matrix X Y R}
    (hD : IsDualOperator L_X L_Y D) (hZ : L_Y * Z_Yᵀ = Z_Yᵀ * L_Y) :
    IsDualOperator L_X L_Y (D * Z_Y) := by
  have hZT : L_Yᵀ * Z_Y = Z_Y * L_Yᵀ := by
    calc
      L_Yᵀ * Z_Y = (Z_Yᵀ * L_Y)ᵀ := by simp
      _ = (L_Y * Z_Yᵀ)ᵀ := by rw [hZ]
      _ = Z_Y * L_Yᵀ := by simp
  rw [isDualOperator_iff, ← Matrix.mul_assoc, hD, Matrix.mul_assoc, hZT, ← Matrix.mul_assoc]

/-- If $Q \in R^{W \times Y}$ intertwines $L_Y$ and $L_W$ via $Q L_Y = L_W Q$ and $D$ is a duality
matrix between $L_X$ and $L_Y$, then $D Q^{\mathsf{T}}$ is a duality matrix between $L_X$ and
$L_W$. -/
theorem IsDualOperator.mul_transpose_of_intertwine_right [Fintype X] [Fintype Y] [Fintype W]
    [CommSemiring R] {L_X : Matrix X X R} {L_Y : Matrix Y Y R} {L_W : Matrix W W R}
    {D : Matrix X Y R} {Q : Matrix W Y R} (hD : IsDualOperator L_X L_Y D) (hQ : Q * L_Y = L_W * Q) :
    IsDualOperator L_X L_W (D * Qᵀ) := by
  rw [isDualOperator_iff, ← Matrix.mul_assoc, hD, Matrix.mul_assoc, ← transpose_mul, hQ,
    transpose_mul, Matrix.mul_assoc]

/-- Over any semiring $R$, if $\pi \pi_{\mathrm{inv}} = I_Y$ and
$\pi_{\mathrm{inv}} L_Y \pi = L_Y^{\mathsf{T}}$, then $L_Y$ is self-dual with respect to $\pi$. -/
theorem isSelfDualOperator_of_detailed_balance [Fintype Y] [DecidableEq Y] [Semiring R]
    {L_Y π π_inv : Matrix Y Y R} (hinv : π * π_inv = 1) (hdb : π_inv * L_Y * π = L_Yᵀ) :
    IsSelfDualOperator L_Y π := by
  rw [isSelfDualOperator_iff, ← hdb]
  calc
    L_Y * π = (π * π_inv) * (L_Y * π) := by rw [hinv, Matrix.one_mul]
    _ = π * (π_inv * L_Y * π) := by simp only [Matrix.mul_assoc]

/-- If a finite kernel $\kappa$ on a finite measurable space $\alpha$ with measurable singletons
is reversible (`ProbabilityTheory.Kernel.IsReversible`) with respect to a finite measure $\mu$ that
assigns nonzero mass to every singleton, then the real transition matrix of $\kappa$ is self-dual
with respect to the diagonal matrix of inverse singleton weights
$a \mapsto (\mu_{\mathbb{R}}\{a\})^{-1}$. -/
theorem Kernel.isSelfDualOperator_toMatrix_of_isReversible {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (κ : Kernel α α) [IsFiniteKernel κ]
    (μ : Measure α) [IsFiniteMeasure μ] (hrev : κ.IsReversible μ) (hpos : ∀ a, μ {a} ≠ 0) :
    IsSelfDualOperator (κ.toMatrix.map (↑) : Matrix α α ℝ)
      (Matrix.diagonal fun a ↦ (μ.real {a})⁻¹) := by
  have hsym := (Kernel.isReversible_iff_isSymm_diagonal_mul κ μ).mp hrev
  have hne : ∀ a : α, μ.real {a} ≠ 0 := fun a ↦
    (ENNReal.toReal_pos (hpos a) (measure_ne_top μ {a})).ne'
  have hinv :
      Matrix.diagonal (fun a ↦ (μ.real {a})⁻¹) * Matrix.diagonal (fun a ↦ μ.real {a}) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := α) (α := ℝ) with a
    exact inv_mul_cancel₀ (hne a)
  have hdb :
      Matrix.diagonal (fun a ↦ μ.real {a}) * (κ.toMatrix.map (↑) : Matrix α α ℝ) *
        Matrix.diagonal (fun a ↦ (μ.real {a})⁻¹) = (κ.toMatrix.map (↑) : Matrix α α ℝ)ᵀ := by
    refine Matrix.ext fun a b ↦ ?_
    have habNN : (μ {a}).toNNReal * κ.toMatrix a b = (μ {b}).toNNReal * κ.toMatrix b a := by
      simpa [Matrix.diagonal_mul] using (hsym.apply a b).symm
    have hab : μ.real {a} * (κ.toMatrix a b : ℝ) = μ.real {b} * (κ.toMatrix b a : ℝ) := by
      simpa [Measure.real, ENNReal.coe_toNNReal_eq_toReal] using
        congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) habNN
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, Matrix.transpose_apply,
      Matrix.map_apply, hab, mul_right_comm, mul_inv_cancel₀ (hne b), one_mul]
  exact isSelfDualOperator_of_detailed_balance hinv hdb

end ProbabilityTheory

end MarkovProcessDuality
