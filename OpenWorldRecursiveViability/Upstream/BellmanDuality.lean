/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Probability/Control/BellmanDuality.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import OpenWorldRecursiveViability.Upstream.MarkovIntertwining
import Mathlib.Topology.MetricSpace.Contracting

import OpenWorldRecursiveViability.Upstream.MarkovExpectation

/-!
# Finite-State Discounted Bellman Contraction, State–Action Duality, and Strategy Optimality

This module develops infinite-horizon discounted Markov decision processes (MDPs) on finite state
and action spaces directly over canonical transition families `P : S → A → S → ℝ`, signed one-step
cost functions `c : S → A → ℝ`, row-stochastic matrices (`Matrix.rowStochastic` and
`ProbabilityTheory.IsStochasticMatrix`), and nonstationary Markov strategies `ℕ → Matrix S A ℝ`:

1. **Row-stochastic MDP kernels, policies, and Markov strategies**: `IsMDPTransitionKernel` bridged
   to `Matrix.rowStochastic` and `ProbabilityTheory.Kernel.toMatrix`, deterministic and uniform
   stationary policy matrices (`deterministicPolicyMatrix`, `uniformPolicyMatrix`), nonstationary
   Markov strategies (`IsMarkovStrategy`), induced transition matrices
   (`mdpPolicyTransitionMatrix`), policy costs (`mdpPolicyCost`), and multi-step strategy
   transition operators (`mdpStrategyTransitionOp`).
2. **Sup-norm Bellman contractions and exact `V*`–`Q*` duality**: `γ`-contraction (`0 ≤ γ < 1`) and
   unique Banach fixed points for the state-value operator (`mdpBellmanValueOp`, `mdpOptimalValue`),
   stationary policy evaluation operator (`mdpPolicyBellmanOp`, `mdpPolicyValue`), and state-action
   `Q`-operator (`mdpBellmanQOp`, `mdpOptimalQValue`), absolute summability of infinite-horizon
   discounted policy and strategy series for arbitrary signed costs, exact Bellman duality between
   `mdpOptimalValue` and `mdpOptimalQValue`, and simultaneous optimality of any greedy deterministic
   rule (`mdpGreedyRule`) over all randomized stationary policies and all nonstationary Markov
   strategies.

## Main declarations

* `ProbabilityTheory.IsMDPTransitionKernel`,
  `ProbabilityTheory.isMDPTransitionKernel_iff_mem_rowStochastic`: row-stochastic action-indexed
  transition kernels on finite state spaces.
* `ProbabilityTheory.deterministicPolicyMatrix`, `ProbabilityTheory.uniformPolicyMatrix`,
  `ProbabilityTheory.IsMarkovStrategy`: deterministic and uniform stationary policy matrices and
  nonstationary Markov strategies.
* `ProbabilityTheory.mdpPolicyTransitionMatrix`, `ProbabilityTheory.mdpPolicyCost`,
  `ProbabilityTheory.mdpStrategyTransitionOp`: one-step policy transition matrix, expected cost, and
  multi-step strategy expectation operator $\Phi^\sigma_t$.
* `ProbabilityTheory.mdpBellmanValueOp`, `ProbabilityTheory.mdpOptimalValue`,
  `ProbabilityTheory.mdpPolicyBellmanOp`, `ProbabilityTheory.mdpPolicyValue`,
  `ProbabilityTheory.mdpStrategyValue`, `ProbabilityTheory.mdpBellmanQOp`,
  `ProbabilityTheory.mdpOptimalQValue`, `ProbabilityTheory.mdpGreedyRule`: Bellman operators,
  fixed-point value and $Q$-functions, infinite-horizon policy/strategy values, and greedy selector.
* `ProbabilityTheory.mdpOptimalValue_eq_inf_mdpOptimalQValue`,
  `ProbabilityTheory.mdpOptimalQValue_eq_cost_add_mul_sum_mdpOptimalValue`,
  `ProbabilityTheory.mdpPolicyValue_deterministicPolicyMatrix_of_greedy`,
  `ProbabilityTheory.mdpOptimalValue_eq_sInf_mdpPolicyValue`,
  `ProbabilityTheory.mdpOptimalValue_eq_sInf_mdpStrategyValue`: exact state-value/$Q$-value duality
  and simultaneous greedy deterministic optimality over stationary policies and Markov strategies.
-/


section KernelsPoliciesAndStrategies

open Finset Matrix
open scoped NNReal

namespace ProbabilityTheory

variable {S A : Type*}

/-- On a finite state space $S$, a transition family $P : S \to A \to S \to \mathbb{R}$ is an MDP
transition kernel if for every action $a \in A$, the transition matrix
$(P(s, a, s'))_{s, s' \in S}$ is row-stochastic. -/
def IsMDPTransitionKernel [Fintype S] (P : S → A → S → ℝ) : Prop :=
  ∀ a : A, IsStochasticMatrix (Matrix.of fun s s' ↦ P s a s')

/-- Entrywise characterization of `IsMDPTransitionKernel` by nonnegativity and unit row sums for
every action $a \in A$. -/
@[simp, grind =]
lemma isMDPTransitionKernel_iff [Fintype S] {P : S → A → S → ℝ} :
    IsMDPTransitionKernel P ↔
      ∀ a : A, (∀ s s', 0 ≤ P s a s') ∧ ∀ s, ∑ s', P s a s' = 1 := by
  change (∀ a : A, IsStochasticMatrix (Matrix.of fun s s' ↦ P s a s')) ↔ _
  simp only [isStochasticMatrix_iff, Matrix.of_apply]

/-- Equivalence between `ProbabilityTheory.IsMDPTransitionKernel` and actionwise membership in
`Matrix.rowStochastic ℝ S`. -/
theorem isMDPTransitionKernel_iff_mem_rowStochastic [Fintype S] [DecidableEq S]
    {P : S → A → S → ℝ} :
    IsMDPTransitionKernel P ↔
      ∀ a : A, Matrix.of (fun s s' ↦ P s a s') ∈ Matrix.rowStochastic ℝ S := by
  change (∀ a : A, IsStochasticMatrix (Matrix.of fun s s' ↦ P s a s')) ↔ _
  simp only [isStochasticMatrix_iff_mem_rowStochastic]

/-- For each action $a \in A$, the action slice of an MDP transition kernel is row-stochastic. -/
lemma IsMDPTransitionKernel.isStochasticMatrix [Fintype S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (a : A) :
    IsStochasticMatrix (Matrix.of fun s s' ↦ P s a s') :=
  hP a

/-- Nonnegativity of transition probabilities $P(s, a, s') \ge 0$ of an MDP transition kernel. -/
lemma IsMDPTransitionKernel.nonneg [Fintype S] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (s : S) (a : A) (s' : S) : 0 ≤ P s a s' :=
  (hP a).nonneg s s'

/-- Unit row-sum identity $\sum_{s'} P(s, a, s') = 1$ of an MDP transition kernel. -/
lemma IsMDPTransitionKernel.sum_eq_one [Fintype S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (s : S) (a : A) : ∑ s', P s a s' = 1 :=
  (hP a).row_sum s

/-- Membership of each action slice of an MDP transition kernel in `Matrix.rowStochastic ℝ S`. -/
lemma IsMDPTransitionKernel.mem_rowStochastic [Fintype S] [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (a : A) :
    Matrix.of (fun s s' ↦ P s a s') ∈ Matrix.rowStochastic ℝ S :=
  (isMDPTransitionKernel_iff_mem_rowStochastic.mp hP) a

/-- Every action-indexed family of finite-state Markov transition kernels $\kappa_a$ ($a \in A$)
induces an `IsMDPTransitionKernel` via singleton transition masses. -/
theorem isMDPTransitionKernel_of_markovKernel [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : A → Kernel S S) [∀ a, IsMarkovKernel (κ a)] :
    IsMDPTransitionKernel (fun s a s' ↦ ((κ a).toMatrix s s' : ℝ)) := by
  rw [isMDPTransitionKernel_iff]
  intro a
  have hst := Kernel.isStochasticMatrix_toMatrix (κ a)
  refine ⟨fun s s' ↦ NNReal.coe_nonneg _, fun s ↦ ?_⟩
  exact_mod_cast hst.row_sum s

/-- Non-vacuity witness for `ProbabilityTheory.IsMDPTransitionKernel` on nontrivial state and
action spaces (`Bool`). -/
theorem exists_nontrivial_isMDPTransitionKernel :
    ∃ P : Bool → Bool → Bool → ℝ,
      IsMDPTransitionKernel P ∧ P false true true ≠ P false false true := by
  refine ⟨fun s a s' ↦ if a then (if s' = !s then 1 else 0) else 1 / 2, ?_, by norm_num⟩
  rw [isMDPTransitionKernel_iff]
  intro a
  refine ⟨fun s s' ↦ by cases a <;> cases s <;> cases s' <;> norm_num,
    fun s ↦ by cases a <;> cases s <;> norm_num [Fintype.sum_bool]⟩

/-- Non-tautology witness: the identically zero transition family on `Bool` is not an MDP
transition kernel. -/
theorem exists_not_isMDPTransitionKernel :
    ∃ P : Bool → Bool → Bool → ℝ, ¬ IsMDPTransitionKernel P :=
  ⟨fun _ _ _ ↦ 0, by simp [isMDPTransitionKernel_iff]⟩

/-- Deterministic stationary policy matrix $\pi_d \in \mathbb{R}^{S \times A}$ concentrating unit
mass on action $d(s)$ at each state $s \in S$. -/
noncomputable def deterministicPolicyMatrix (d : S → A) : Matrix S A ℝ :=
  Matrix.of fun s a ↦ by classical exact if d s = a then 1 else 0

/-- Definitional formula for `deterministicPolicyMatrix d`. -/
lemma deterministicPolicyMatrix_def (d : S → A) :
    deterministicPolicyMatrix d =
      Matrix.of fun s a ↦ by classical exact if d s = a then 1 else 0 := rfl

/-- At state $s$, `deterministicPolicyMatrix d` assigns probability $1$ to action $d(s)$. -/
@[simp, grind =]
lemma deterministicPolicyMatrix_apply_self (d : S → A) (s : S) :
    deterministicPolicyMatrix d s (d s) = 1 := by
  rw [deterministicPolicyMatrix_def, Matrix.of_apply]; classical simp

/-- At state $s$, `deterministicPolicyMatrix d` assigns probability $0$ to any action
$a \ne d(s)$. -/
lemma deterministicPolicyMatrix_apply_of_ne (d : S → A) {s : S} {a : A} (h : d s ≠ a) :
    deterministicPolicyMatrix d s a = 0 := by
  rw [deterministicPolicyMatrix_def, Matrix.of_apply]; classical simp [h]

/-- Entrywise evaluation of `deterministicPolicyMatrix d` under `[DecidableEq A]`. -/
@[simp, grind =]
lemma deterministicPolicyMatrix_apply [DecidableEq A] (d : S → A) (s : S) (a : A) :
    deterministicPolicyMatrix d s a = if d s = a then 1 else 0 := by
  by_cases h : d s = a
  · subst h; simp
  · simp [deterministicPolicyMatrix_apply_of_ne d h, h]

/-- Bridge identifying `deterministicPolicyMatrix d` with `ProbabilityTheory.detKernel d`. -/
lemma deterministicPolicyMatrix_eq_detKernel [DecidableEq A] (d : S → A) :
    deterministicPolicyMatrix d = detKernel (R := ℝ) d := by
  ext s a
  rw [deterministicPolicyMatrix_apply, detKernel_apply]

/-- Every deterministic decision rule $d : S \to A$ into a finite action space $A$ induces a
row-stochastic policy matrix. -/
theorem isStochasticMatrix_deterministicPolicyMatrix [Fintype A] (d : S → A) :
    IsStochasticMatrix (deterministicPolicyMatrix d) := by
  classical
  rw [deterministicPolicyMatrix_eq_detKernel]
  exact isStochasticMatrix_detKernel d

/-- Uniform stationary randomized policy matrix $\pi_{\mathrm{unif}}(s, a) = |A|^{-1}$ on a finite
action space $A$. -/
noncomputable def uniformPolicyMatrix [Fintype A] : Matrix S A ℝ :=
  Matrix.of fun _ _ ↦ (Fintype.card A : ℝ)⁻¹

/-- Definitional formula for `uniformPolicyMatrix`. -/
lemma uniformPolicyMatrix_def [Fintype A] :
    (uniformPolicyMatrix : Matrix S A ℝ) = Matrix.of fun _ _ ↦ (Fintype.card A : ℝ)⁻¹ := rfl

/-- Entrywise evaluation of `uniformPolicyMatrix` at state `s` and action `a`. -/
@[simp, grind =]
lemma uniformPolicyMatrix_apply [Fintype A] (s : S) (a : A) :
    (uniformPolicyMatrix : Matrix S A ℝ) s a = (Fintype.card A : ℝ)⁻¹ := rfl

/-- On a nonempty finite action space $A$, the uniform policy matrix is row-stochastic. -/
theorem isStochasticMatrix_uniformPolicyMatrix [Fintype A] [Nonempty A] :
    IsStochasticMatrix (uniformPolicyMatrix : Matrix S A ℝ) := by
  rw [isStochasticMatrix_iff]
  exact ⟨fun _ _ ↦ by simp only [uniformPolicyMatrix_apply]; positivity,
    fun _ ↦ by simp [uniformPolicyMatrix_apply, Fintype.card_ne_zero]⟩

/-- A sequence $\sigma : \mathbb{N} \to \mathbb{R}^{S \times A}$ is a Markov strategy if every
stage policy $\sigma_k$ ($k \in \mathbb{N}$) is a row-stochastic policy matrix. -/
def IsMarkovStrategy [Fintype A] (σ : ℕ → Matrix S A ℝ) : Prop :=
  ∀ k : ℕ, IsStochasticMatrix (σ k)

/-- Characterization of `IsMarkovStrategy` as stagewise row-stochasticity. -/
@[simp, grind =]
lemma isMarkovStrategy_iff [Fintype A] {σ : ℕ → Matrix S A ℝ} :
    IsMarkovStrategy σ ↔ ∀ k : ℕ, IsStochasticMatrix (σ k) :=
  Iff.rfl

/-- Stationary embedding: repeating any row-stochastic policy $\pi$ at every stage defines a Markov
strategy. -/
theorem IsMarkovStrategy.stationary [Fintype A] {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    IsMarkovStrategy (fun _ ↦ π) :=
  fun _ ↦ hπ

/-- Non-vacuity witness: there exists a genuinely nonstationary Markov strategy on `Bool`. -/
theorem exists_nontrivial_isMarkovStrategy :
    ∃ σ : ℕ → Matrix Bool Bool ℝ, IsMarkovStrategy σ ∧ σ 0 ≠ σ 1 := by
  refine ⟨fun k ↦ if k = 0 then deterministicPolicyMatrix id else uniformPolicyMatrix,
    fun k ↦ ?_, fun hEq ↦ ?_⟩
  · dsimp only
    split_ifs
    · exact isStochasticMatrix_deterministicPolicyMatrix id
    · exact isStochasticMatrix_uniformPolicyMatrix
  · have hval := congr_fun (congr_fun hEq true) true
    norm_num at hval

/-- Non-tautology witness: the zero matrix sequence on `Bool` is not a Markov strategy. -/
theorem exists_not_isMarkovStrategy :
    ∃ σ : ℕ → Matrix Bool Bool ℝ, ¬ IsMarkovStrategy σ :=
  ⟨fun _ ↦ 0, fun h ↦ not_isStochasticMatrix_zero (h 0)⟩

/-- Induced state-transition matrix $P^\pi(s, s') = \sum_{a \in A} P(s, a, s')\,\pi(s, a)$ of a
stationary randomized policy $\pi \in \mathbb{R}^{S \times A}$. -/
def mdpPolicyTransitionMatrix [Fintype A] (P : S → A → S → ℝ) (π : Matrix S A ℝ) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ ∑ a, P s a s' * π s a

/-- Definitional formula for `mdpPolicyTransitionMatrix P π`. -/
lemma mdpPolicyTransitionMatrix_def [Fintype A] (P : S → A → S → ℝ) (π : Matrix S A ℝ) :
    mdpPolicyTransitionMatrix P π = Matrix.of fun s s' ↦ ∑ a, P s a s' * π s a := rfl

/-- Entrywise evaluation of `mdpPolicyTransitionMatrix P π` at states `s` and `s'`. -/
@[simp, grind =]
lemma mdpPolicyTransitionMatrix_apply [Fintype A] (P : S → A → S → ℝ) (π : Matrix S A ℝ)
    (s s' : S) :
    mdpPolicyTransitionMatrix P π s s' = ∑ a, P s a s' * π s a := rfl

/-- For a deterministic decision rule $d$, the induced transition entry $P^{\pi_d}(s, s')$ equals
$P(s, d(s), s')$. -/
lemma mdpPolicyTransitionMatrix_deterministicPolicyMatrix [Fintype A] (P : S → A → S → ℝ)
    (d : S → A) (s s' : S) :
    mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d) s s' = P s (d s) s' := by
  classical
  simp [mdpPolicyTransitionMatrix_apply]

/-- Expected one-step cost vector $c_\pi(s) = \sum_{a \in A} c(s, a)\,\pi(s, a)$ under a policy
matrix $\pi \in \mathbb{R}^{S \times A}$. -/
def mdpPolicyCost [Fintype A] (c : S → A → ℝ) (π : Matrix S A ℝ) (s : S) : ℝ :=
  ∑ a, c s a * π s a

/-- Definitional formula for `mdpPolicyCost c π`. -/
lemma mdpPolicyCost_def [Fintype A] (c : S → A → ℝ) (π : Matrix S A ℝ) :
    mdpPolicyCost c π = fun s ↦ ∑ a, c s a * π s a := rfl

/-- Pointwise evaluation of `mdpPolicyCost c π` at state `s`. -/
@[simp, grind =]
lemma mdpPolicyCost_apply [Fintype A] (c : S → A → ℝ) (π : Matrix S A ℝ) (s : S) :
    mdpPolicyCost c π s = ∑ a, c s a * π s a := rfl

/-- For a deterministic decision rule $d$, the expected one-step cost $c_{\pi_d}(s)$ equals
$c(s, d(s))$. -/
lemma mdpPolicyCost_deterministicPolicyMatrix [Fintype A] (c : S → A → ℝ) (d : S → A) (s : S) :
    mdpPolicyCost c (deterministicPolicyMatrix d) s = c s (d s) := by
  classical
  simp [mdpPolicyCost_apply]

/-- If $P$ is an MDP transition kernel and $\pi$ is a row-stochastic policy, then $P^\pi$ is
row-stochastic. -/
theorem isStochasticMatrix_mdpPolicyTransitionMatrix [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) :
    IsStochasticMatrix (mdpPolicyTransitionMatrix P π) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s s' ↦ sum_nonneg fun a _ ↦ mul_nonneg (hP.nonneg s a s') (hπ.nonneg s a),
    fun s ↦ ?_⟩
  simp only [mdpPolicyTransitionMatrix_apply]
  rw [sum_comm]
  calc
    ∑ a, ∑ s', P s a s' * π s a = ∑ a, (∑ s', P s a s') * π s a :=
      sum_congr rfl fun a _ ↦ (sum_mul univ (fun s' ↦ P s a s') (π s a)).symm
    _ = 1 := by simp [hP.sum_eq_one s, hπ.row_sum s]

/-- Membership of $P^\pi$ in `Matrix.rowStochastic ℝ S` for an MDP transition kernel $P$ and
row-stochastic policy $\pi$. -/
theorem mdpPolicyTransitionMatrix_mem_rowStochastic [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) :
    mdpPolicyTransitionMatrix P π ∈ Matrix.rowStochastic ℝ S :=
  (isStochasticMatrix_iff_mem_rowStochastic _).mp
    (isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ)

/-- Multi-step expectation operator $\Phi^\sigma_t : (S \to \mathbb{R}) \to_{\mathbb{R}}
(S \to \mathbb{R})$ of a Markov strategy $\sigma$, defined recursively by
$\Phi^\sigma_0 v = v$ and $\Phi^\sigma_{t+1} v = \Phi^\sigma_t(P^{\sigma_t} *_{\mathrm{v}} v)$. -/
def mdpStrategyTransitionOp [Fintype S] [Fintype A] (P : S → A → S → ℝ)
    (σ : ℕ → Matrix S A ℝ) : ℕ → (S → ℝ) →ₗ[ℝ] (S → ℝ)
  | 0 => LinearMap.id
  | t + 1 =>
    (mdpStrategyTransitionOp P σ t).comp (Matrix.mulVecLin (mdpPolicyTransitionMatrix P (σ t)))

/-- Base case $\Phi^\sigma_0 v = v$ of the multi-step strategy expectation operator. -/
@[simp, grind =]
lemma mdpStrategyTransitionOp_zero [Fintype S] [Fintype A] (P : S → A → S → ℝ)
    (σ : ℕ → Matrix S A ℝ) (v : S → ℝ) :
    mdpStrategyTransitionOp P σ 0 v = v := rfl

/-- Inductive step $\Phi^\sigma_{t+1} v = \Phi^\sigma_t(P^{\sigma_t} *_{\mathrm{v}} v)$ of the
multi-step strategy expectation operator. -/
@[simp, grind =]
lemma mdpStrategyTransitionOp_succ [Fintype S] [Fintype A] (P : S → A → S → ℝ)
    (σ : ℕ → Matrix S A ℝ) (t : ℕ) (v : S → ℝ) :
    mdpStrategyTransitionOp P σ (t + 1) v =
      mdpStrategyTransitionOp P σ t (mdpPolicyTransitionMatrix P (σ t) *ᵥ v) := rfl

/-- For a stationary strategy $\sigma_k \equiv \pi$, $\Phi^\sigma_t v$ coincides with the $t$-fold
iterate of multiplication by $P^\pi$. -/
theorem mdpStrategyTransitionOp_stationary [Fintype S] [Fintype A] (P : S → A → S → ℝ)
    (π : Matrix S A ℝ) (t : ℕ) (v : S → ℝ) :
    mdpStrategyTransitionOp P (fun _ ↦ π) t v =
      ((fun w ↦ mdpPolicyTransitionMatrix P π *ᵥ w)^[t] v) := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    rw [mdpStrategyTransitionOp_succ, ih, Function.iterate_succ_apply]

/-- Matrix-power form of $\Phi^{\pi}_t v = ((P^\pi)^t *_{\mathrm{v}} v)$ when `DecidableEq S` is
available. -/
theorem mdpStrategyTransitionOp_stationary_eq_pow_mulVec [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (π : Matrix S A ℝ) (t : ℕ) (v : S → ℝ) :
    mdpStrategyTransitionOp P (fun _ ↦ π) t v =
      ((mdpPolicyTransitionMatrix P π) ^ t) *ᵥ v := by
  induction t generalizing v with
  | zero => simp
  | succ t ih =>
    rw [mdpStrategyTransitionOp_succ, ih, Matrix.mulVec_mulVec, ← pow_succ]

end ProbabilityTheory

end KernelsPoliciesAndStrategies

section BellmanContractionAndDuality

open Finset Matrix Filter Topology
open scoped NNReal

namespace ProbabilityTheory

private lemma dist_inf'_le {A : Type*} [Fintype A] [Nonempty A] {g₁ g₂ : A → ℝ} {C : ℝ}
    (h : ∀ a, dist (g₁ a) (g₂ a) ≤ C) :
    dist (Finset.univ.inf' Finset.univ_nonempty g₁)
      (Finset.univ.inf' Finset.univ_nonempty g₂) ≤ C := by
  have hsub : ∀ f₁ f₂ : A → ℝ, (∀ a, f₁ a - f₂ a ≤ C) →
      Finset.univ.inf' Finset.univ_nonempty f₁ -
        Finset.univ.inf' Finset.univ_nonempty f₂ ≤ C := fun f₁ f₂ hf ↦ by
    suffices Finset.univ.inf' Finset.univ_nonempty f₁ - C ≤
        Finset.univ.inf' Finset.univ_nonempty f₂ by linarith
    rw [Finset.le_inf'_iff]
    intro a _
    linarith [Finset.inf'_le f₁ (mem_univ a), hf a]
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨hsub g₁ g₂ fun a ↦ (abs_sub_le_iff.mp (Real.dist_eq (g₁ a) (g₂ a) ▸ h a)).1,
    hsub g₂ g₁ fun a ↦ (abs_sub_le_iff.mp (Real.dist_eq (g₁ a) (g₂ a) ▸ h a)).2⟩

private lemma isMarkovExpectationOp_mulVecLin {S : Type*} [Fintype S] {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) : IsMarkovExpectationOp (Matrix.mulVecLin M) :=
  ⟨fun _ _ huv s ↦ Finset.sum_le_sum fun s' _ ↦
      mul_le_mul_of_nonneg_left (huv s') (hM.nonneg s s'),
    fun s ↦ by simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hM.row_sum s⟩

private lemma abs_mdpPolicyCost_le {S A : Type*} [Fintype A] {c : S → A → ℝ} {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) {C : ℝ} (hc : ∀ s a, |c s a| ≤ C) (s : S) :
    |mdpPolicyCost c π s| ≤ C := by
  calc
    |mdpPolicyCost c π s| ≤ ∑ a, |c s a * π s a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, |c s a| * π s a :=
      Finset.sum_congr rfl fun a _ ↦ by rw [abs_mul, abs_of_nonneg (hπ.nonneg s a)]
    _ ≤ ∑ a, C * π s a :=
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hc s a) (hπ.nonneg s a)
    _ = C := by rw [← Finset.mul_sum, hπ.row_sum s, mul_one]

variable {S A : Type*} [Fintype S] [Fintype A]

private lemma isMarkovExpectationOp_mdpStrategyTransitionOp {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {σ : ℕ → Matrix S A ℝ} (hσ : IsMarkovStrategy σ) (t : ℕ) :
    IsMarkovExpectationOp (mdpStrategyTransitionOp P σ t) := by
  induction t with
  | zero => exact IsMarkovExpectationOp.id
  | succ t ih =>
    exact ih.comp (isMarkovExpectationOp_mulVecLin
      (isStochasticMatrix_mdpPolicyTransitionMatrix hP (hσ t)))

/-- Cost-minimization Bellman state-value operator
$(B V)(s) = \min_{a \in A}\bigl(c(s, a) + \gamma \sum_{s' \in S} P(s, a, s')\,V(s')\bigr)$. -/
noncomputable def mdpBellmanValueOp [Nonempty A] (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (V : S → ℝ) (s : S) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun a ↦ c s a + γ * ∑ s', P s a s' * V s')

/-- Definitional formula for `mdpBellmanValueOp P c γ V`. -/
lemma mdpBellmanValueOp_def [Nonempty A] (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (V : S → ℝ) :
    mdpBellmanValueOp P c γ V = fun s ↦
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ c s a + γ * ∑ s', P s a s' * V s') := rfl

/-- Pointwise evaluation of `mdpBellmanValueOp P c γ V` at state `s`. -/
@[simp, grind =]
lemma mdpBellmanValueOp_apply [Nonempty A] (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (V : S → ℝ) (s : S) :
    mdpBellmanValueOp P c γ V s =
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ c s a + γ * ∑ s', P s a s' * V s') := rfl

/-- For an MDP transition kernel $P$ and $0 \le \gamma < 1$, the Bellman state-value operator $B$
is a $\gamma$-contraction on $S \to \mathbb{R}$ under the supremum metric. -/
theorem contractingWith_mdpBellmanValueOp [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith ⟨γ, hγ₀⟩ (mdpBellmanValueOp P c γ) := by
  refine ⟨by exact_mod_cast hγ₁, LipschitzWith.of_dist_le_mul fun V₁ V₂ ↦ ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hγ₀ dist_nonneg)).mpr fun s ↦ dist_inf'_le fun a ↦ ?_
  rw [Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hγ₀]
  exact mul_le_mul_of_nonneg_left
    ((isMarkovExpectationOp_mulVecLin (hP.isStochasticMatrix a)).abs_sub_apply_le
      (fun s' ↦ Real.dist_eq (V₁ s') (V₂ s') ▸ dist_le_pi_dist V₁ V₂ s') s) hγ₀

/-- Optimal discounted state-value function $V^* : S \to \mathbb{R}$, defined as the unique Banach
fixed point of `mdpBellmanValueOp P c γ` when `IsMDPTransitionKernel P` and `0 ≤ γ < 1` (and `0`
outside that regime). -/
noncomputable def mdpOptimalValue [Nonempty A] (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) :
    S → ℝ := by
  classical
  exact if h : IsMDPTransitionKernel P ∧ 0 ≤ γ ∧ γ < 1 then
    (contractingWith_mdpBellmanValueOp h.1 c h.2.1 h.2.2).fixedPoint (mdpBellmanValueOp P c γ)
  else 0

/-- Within the contractive regime `IsMDPTransitionKernel P` and $0 \le \gamma < 1$,
`mdpOptimalValue` equals the Banach fixed point of `mdpBellmanValueOp`. -/
lemma mdpOptimalValue_eq_fixedPoint [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    mdpOptimalValue P c γ =
      (contractingWith_mdpBellmanValueOp hP c hγ₀ hγ₁).fixedPoint (mdpBellmanValueOp P c γ) :=
  dite_eq_left ⟨hP, hγ₀, hγ₁⟩

/-- Outside the contractive regime `IsMDPTransitionKernel P` and $0 \le \gamma < 1$,
`mdpOptimalValue` takes the default value `0`. -/
lemma mdpOptimalValue_of_not [Nonempty A] (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (h : ¬ (IsMDPTransitionKernel P ∧ 0 ≤ γ ∧ γ < 1)) :
    mdpOptimalValue P c γ = 0 :=
  dite_eq_right h

/-- Fixed-point equation $B V^* = V^*$ for the optimal state-value function. -/
theorem mdpBellmanValueOp_mdpOptimalValue [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    mdpBellmanValueOp P c γ (mdpOptimalValue P c γ) = mdpOptimalValue P c γ := by
  rw [mdpOptimalValue_eq_fixedPoint hP c hγ₀ hγ₁]
  exact (contractingWith_mdpBellmanValueOp hP c hγ₀ hγ₁).fixedPoint_isFixedPt

/-- Uniqueness of the Bellman state-value fixed point: any $V$ satisfying $B V = V$ equals $V^*$. -/
theorem eq_mdpOptimalValue_of_fixedPt [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {V : S → ℝ} (hV : mdpBellmanValueOp P c γ V = V) :
    V = mdpOptimalValue P c γ := by
  rw [mdpOptimalValue_eq_fixedPoint hP c hγ₀ hγ₁]
  exact (contractingWith_mdpBellmanValueOp hP c hγ₀ hγ₁).fixedPoint_unique hV

/-- Value-iteration convergence $B^{[n]} V_0 \to V^*$ on $S \to \mathbb{R}$. -/
theorem tendsto_iterate_mdpBellmanValueOp [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (V₀ : S → ℝ) :
    Tendsto (fun n : ℕ ↦ (mdpBellmanValueOp P c γ)^[n] V₀) atTop (𝓝 (mdpOptimalValue P c γ)) := by
  rw [mdpOptimalValue_eq_fixedPoint hP c hγ₀ hγ₁]
  exact (contractingWith_mdpBellmanValueOp hP c hγ₀ hγ₁).tendsto_iterate_fixedPoint V₀

/-- Stationary randomized policy evaluation operator
$(B^\pi V)(s) = c_\pi(s) + \gamma \sum_{s' \in S} P^\pi(s, s')\,V(s')$. -/
def mdpPolicyBellmanOp (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) (π : Matrix S A ℝ)
    (V : S → ℝ) (s : S) : ℝ :=
  mdpPolicyCost c π s + γ * ∑ s', mdpPolicyTransitionMatrix P π s s' * V s'

/-- Definitional formula for `mdpPolicyBellmanOp P c γ π V`. -/
lemma mdpPolicyBellmanOp_def (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) (π : Matrix S A ℝ)
    (V : S → ℝ) :
    mdpPolicyBellmanOp P c γ π V =
      fun s ↦ mdpPolicyCost c π s + γ * ∑ s', mdpPolicyTransitionMatrix P π s s' * V s' := rfl

/-- Pointwise evaluation of `mdpPolicyBellmanOp P c γ π V` at state `s`. -/
@[simp, grind =]
lemma mdpPolicyBellmanOp_apply (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) (π : Matrix S A ℝ)
    (V : S → ℝ) (s : S) :
    mdpPolicyBellmanOp P c γ π V s =
      mdpPolicyCost c π s + γ * ∑ s', mdpPolicyTransitionMatrix P π s s' * V s' := rfl

/-- For an MDP transition kernel $P$, row-stochastic policy $\pi$, and $0 \le \gamma < 1$, the
policy evaluation operator $B^\pi$ is a $\gamma$-contraction on $S \to \mathbb{R}$. -/
theorem contractingWith_mdpPolicyBellmanOp {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) :
    ContractingWith ⟨γ, hγ₀⟩ (mdpPolicyBellmanOp P c γ π) := by
  have hPπ := isMarkovExpectationOp_mulVecLin (isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ)
  refine ⟨by exact_mod_cast hγ₁, LipschitzWith.of_dist_le_mul fun V₁ V₂ ↦ ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hγ₀ dist_nonneg)).mpr fun s ↦ ?_
  simp only [mdpPolicyBellmanOp_apply]
  rw [Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hγ₀]
  exact mul_le_mul_of_nonneg_left
    (hPπ.abs_sub_apply_le (fun s' ↦ Real.dist_eq (V₁ s') (V₂ s') ▸ dist_le_pi_dist V₁ V₂ s') s) hγ₀

/-- Infinite-horizon discounted policy value function
$V^\pi(s) = \sum_{t=0}^\infty \gamma^t ((P^\pi)^t c_\pi)(s)$. -/
noncomputable def mdpPolicyValue (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) (π : Matrix S A ℝ)
    (s : S) : ℝ :=
  ∑' t : ℕ, γ ^ t * ((fun v ↦ mdpPolicyTransitionMatrix P π *ᵥ v)^[t] (mdpPolicyCost c π)) s

/-- Definitional formula for `mdpPolicyValue P c γ π`. -/
lemma mdpPolicyValue_def (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) (π : Matrix S A ℝ) :
    mdpPolicyValue P c γ π = fun s ↦
      ∑' t : ℕ, γ ^ t * ((fun v ↦ mdpPolicyTransitionMatrix P π *ᵥ v)^[t] (mdpPolicyCost c π)) s :=
  rfl

/-- Pointwise evaluation of `mdpPolicyValue P c γ π` at state `s`. -/
@[simp, grind =]
lemma mdpPolicyValue_apply (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) (π : Matrix S A ℝ)
    (s : S) :
    mdpPolicyValue P c γ π s =
      ∑' t : ℕ, γ ^ t * ((fun v ↦ mdpPolicyTransitionMatrix P π *ᵥ v)^[t] (mdpPolicyCost c π)) s :=
  rfl

/-- Matrix-power representation of $V^\pi(s)$ when `DecidableEq S` is available. -/
theorem mdpPolicyValue_eq_tsum_pow_mulVec [DecidableEq S] (P : S → A → S → ℝ) (c : S → A → ℝ)
    (γ : ℝ) (π : Matrix S A ℝ) (s : S) :
    mdpPolicyValue P c γ π s =
      ∑' t : ℕ, γ ^ t * (((mdpPolicyTransitionMatrix P π) ^ t) *ᵥ mdpPolicyCost c π) s := by
  simp_rw [← mdpStrategyTransitionOp_stationary_eq_pow_mulVec, mdpStrategyTransitionOp_stationary,
    mdpPolicyValue_apply]

/-- Infinite-horizon discounted strategy value function
$V^\sigma(s) = \sum_{t=0}^\infty \gamma^t (\Phi^\sigma_t c_{\sigma_t})(s)$ of a Markov strategy
$\sigma = (\sigma_k)_{k \in \mathbb{N}}$. -/
noncomputable def mdpStrategyValue (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (σ : ℕ → Matrix S A ℝ) (s : S) : ℝ :=
  ∑' t : ℕ, γ ^ t * mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s

/-- Definitional formula for `mdpStrategyValue P c γ σ`. -/
lemma mdpStrategyValue_def (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) (σ : ℕ → Matrix S A ℝ) :
    mdpStrategyValue P c γ σ =
      fun s ↦ ∑' t : ℕ, γ ^ t * mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s := rfl

/-- Pointwise evaluation of `mdpStrategyValue P c γ σ` at state `s`. -/
@[simp, grind =]
lemma mdpStrategyValue_apply (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) (σ : ℕ → Matrix S A ℝ)
    (s : S) :
    mdpStrategyValue P c γ σ s =
      ∑' t : ℕ, γ ^ t * mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s := rfl

/-- For a stationary strategy $\sigma_k \equiv \pi$, `mdpStrategyValue` agrees with
`mdpPolicyValue`. -/
@[simp]
theorem mdpStrategyValue_stationary (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (π : Matrix S A ℝ) :
    mdpStrategyValue P c γ (fun _ ↦ π) = mdpPolicyValue P c γ π := by
  ext s
  simp only [mdpStrategyValue_apply, mdpPolicyValue_apply, mdpStrategyTransitionOp_stationary]

/-- Absolute summability of the infinite-horizon discounted strategy series defining $V^\sigma(s)$
for any signed cost function $c : S \to A \to \mathbb{R}$, MDP transition kernel $P$, Markov
strategy $\sigma$, and $0 \le \gamma < 1$. -/
theorem summable_mdpStrategyValue {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {σ : ℕ → Matrix S A ℝ}
    (hσ : IsMarkovStrategy σ) (s : S) :
    Summable (fun t : ℕ ↦ γ ^ t * mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s) := by
  let : Nonempty S := ⟨s⟩
  have hA_ne : (Finset.univ : Finset A).Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [(hσ 0).row_sum s]; exact one_ne_zero)
  let : Nonempty A := Finset.univ_nonempty_iff.mp hA_ne
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun sa : S × A ↦ |c sa.1 sa.2|)
  have hc_le : ∀ u a, |c u a| ≤ M := fun u a ↦
    Finset.le_sup' (fun sa : S × A ↦ |c sa.1 sa.2|) (mem_univ (u, a))
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right M) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
  exact mul_le_mul_of_nonneg_left
    ((isMarkovExpectationOp_mdpStrategyTransitionOp hP hσ t).abs_apply_le
      (abs_mdpPolicyCost_le (hσ t) hc_le) s)
    (pow_nonneg hγ₀ t)

/-- Absolute summability of the infinite-horizon discounted policy series defining $V^\pi(s)$ for
any signed cost function $c : S \to A \to \mathbb{R}$ and $0 \le \gamma < 1$. -/
theorem summable_mdpPolicyValue {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (s : S) :
    Summable (fun t : ℕ ↦
      γ ^ t * ((fun v ↦ mdpPolicyTransitionMatrix P π *ᵥ v)^[t] (mdpPolicyCost c π)) s) := by
  simpa only [mdpStrategyTransitionOp_stationary] using
    summable_mdpStrategyValue hP c hγ₀ hγ₁ (IsMarkovStrategy.stationary hπ) s

/-- The infinite-horizon discounted policy value $V^\pi$ satisfies $B^\pi V^\pi = V^\pi$. -/
theorem mdpPolicyBellmanOp_mdpPolicyValue {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) :
    mdpPolicyBellmanOp P c γ π (mdpPolicyValue P c γ π) = mdpPolicyValue P c γ π := by
  ext s
  let step : (S → ℝ) → (S → ℝ) := fun v ↦ mdpPolicyTransitionMatrix P π *ᵥ v
  have hsplit : mdpPolicyValue P c γ π s = mdpPolicyCost c π s +
      ∑' t : ℕ, γ ^ (t + 1) * (step^[t + 1] (mdpPolicyCost c π)) s := by
    rw [mdpPolicyValue_apply, (summable_mdpPolicyValue hP c hγ₀ hγ₁ hπ s).tsum_eq_zero_add]
    simp only [pow_zero, Function.iterate_zero_apply, one_mul]; rfl
  rw [hsplit, mdpPolicyBellmanOp_apply]; congr 1
  have hterm : ∀ t : ℕ, γ ^ (t + 1) * (step^[t + 1] (mdpPolicyCost c π)) s =
      ∑ s', γ * mdpPolicyTransitionMatrix P π s s' *
        (γ ^ t * (step^[t] (mdpPolicyCost c π)) s') := fun t ↦ by
    rw [pow_succ' γ t, Function.iterate_succ_apply' step t]
    simp only [step, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ ↦ by ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum
      (fun s' _ ↦ (summable_mdpPolicyValue hP c hγ₀ hγ₁ hπ s').mul_left _),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun s' _ ↦ by rw [tsum_mul_left, mul_assoc, mdpPolicyValue_apply]

/-- Uniqueness of the policy evaluation fixed point: any $V$ satisfying $B^\pi V = V$ equals
$V^\pi$. -/
theorem eq_mdpPolicyValue_of_fixedPt {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) {V : S → ℝ} (hV : mdpPolicyBellmanOp P c γ π V = V) :
    V = mdpPolicyValue P c γ π := by
  have hcontr := contractingWith_mdpPolicyBellmanOp hP c hγ₀ hγ₁ hπ
  exact (hcontr.fixedPoint_unique hV).trans
    (hcontr.fixedPoint_unique (mdpPolicyBellmanOp_mdpPolicyValue hP c hγ₀ hγ₁ hπ)).symm

private lemma mdpOptimalValue_le_mdpPolicyBellmanOp [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (u : S) :
    mdpOptimalValue P c γ u ≤ mdpPolicyBellmanOp P c γ π (mdpOptimalValue P c γ) u := by
  rw [← congr_fun (mdpBellmanValueOp_mdpOptimalValue hP c hγ₀ hγ₁) u]
  calc
    mdpBellmanValueOp P c γ (mdpOptimalValue P c γ) u =
        ∑ a, mdpBellmanValueOp P c γ (mdpOptimalValue P c γ) u * π u a := by
      rw [← Finset.mul_sum, hπ.row_sum u, mul_one]
    _ ≤ ∑ a, (c u a + γ * ∑ s', P u a s' * mdpOptimalValue P c γ s') * π u a :=
      Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ (mem_univ a)) (hπ.nonneg u a)
    _ = mdpPolicyBellmanOp P c γ π (mdpOptimalValue P c γ) u := by
      simp only [mdpPolicyBellmanOp_apply, mdpPolicyCost_apply, mdpPolicyTransitionMatrix_apply,
        add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- Bellman optimality over all Markov strategies: every Markov strategy $\sigma$ satisfies
$V^*(s) \le V^\sigma(s)$ at every state $s \in S$. -/
theorem mdpOptimalValue_le_mdpStrategyValue [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {σ : ℕ → Matrix S A ℝ} (hσ : IsMarkovStrategy σ) (s : S) :
    mdpOptimalValue P c γ s ≤ mdpStrategyValue P c γ σ s := by
  let Vstar := mdpOptimalValue P c γ
  have hfin : ∀ N : ℕ, Vstar s ≤
      (∑ t ∈ Finset.range N, γ ^ t * mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s) +
        γ ^ N * mdpStrategyTransitionOp P σ N Vstar s := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      have hpoint : Vstar ≤ mdpPolicyCost c (σ N) +
          γ • (mdpPolicyTransitionMatrix P (σ N) *ᵥ Vstar) := fun u ↦
        mdpOptimalValue_le_mdpPolicyBellmanOp hP c hγ₀ hγ₁ (hσ N) u
      have hmono := (isMarkovExpectationOp_mdpStrategyTransitionOp hP hσ N).mono hpoint s
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ← mdpStrategyTransitionOp_succ] at hmono
      have hmul := mul_le_mul_of_nonneg_left hmono (pow_nonneg hγ₀ N)
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  have hrem : Tendsto (fun N : ℕ ↦ γ ^ N * mdpStrategyTransitionOp P σ N Vstar s) atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun N : ℕ ↦ γ ^ N * ‖Vstar‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const ‖Vstar‖
    refine squeeze_zero_norm (fun N ↦ ?_) hpow0
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ N)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ₀ N)
    exact (isMarkovExpectationOp_mdpStrategyTransitionOp hP hσ N).abs_apply_le
      (fun u ↦ Real.norm_eq_abs (Vstar u) ▸ norm_le_pi_norm Vstar u) s
  exact ge_of_tendsto (by simpa only [mdpStrategyValue_apply, add_zero] using
      (summable_mdpStrategyValue hP c hγ₀ hγ₁ hσ s).hasSum.tendsto_sum_nat.add hrem)
    (Eventually.of_forall hfin)

/-- Every stationary row-stochastic policy $\pi$ satisfies $V^*(s) \le V^\pi(s)$ at every state
$s \in S$. -/
theorem mdpOptimalValue_le_mdpPolicyValue [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (s : S) :
    mdpOptimalValue P c γ s ≤ mdpPolicyValue P c γ π s := by
  rw [← mdpStrategyValue_stationary]
  exact mdpOptimalValue_le_mdpStrategyValue hP c hγ₀ hγ₁ (IsMarkovStrategy.stationary hπ) s

/-- Bellman state-action $Q$-operator
$(G Q)(s, a) = c(s, a) + \gamma \sum_{s' \in S} P(s, a, s') \min_{b \in A} Q(s', b)$. -/
noncomputable def mdpBellmanQOp [Nonempty A] (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (Q : S × A → ℝ) (sa : S × A) : ℝ :=
  c sa.1 sa.2 +
    γ * ∑ s', P sa.1 sa.2 s' * Finset.univ.inf' Finset.univ_nonempty (fun b ↦ Q (s', b))

/-- Definitional formula for `mdpBellmanQOp P c γ Q`. -/
lemma mdpBellmanQOp_def [Nonempty A] (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) (Q : S × A → ℝ) :
    mdpBellmanQOp P c γ Q = fun sa ↦ c sa.1 sa.2 +
      γ * ∑ s', P sa.1 sa.2 s' * Finset.univ.inf' Finset.univ_nonempty (fun b ↦ Q (s', b)) := rfl

/-- Pointwise evaluation of `mdpBellmanQOp P c γ Q` at state-action pair `sa`. -/
@[simp, grind =]
lemma mdpBellmanQOp_apply [Nonempty A] (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (Q : S × A → ℝ) (sa : S × A) :
    mdpBellmanQOp P c γ Q sa = c sa.1 sa.2 +
      γ * ∑ s', P sa.1 sa.2 s' * Finset.univ.inf' Finset.univ_nonempty (fun b ↦ Q (s', b)) := rfl

/-- For an MDP transition kernel $P$ and $0 \le \gamma < 1$, the Bellman $Q$-operator $G$ is a
$\gamma$-contraction on $S \times A \to \mathbb{R}$ under the supremum metric. -/
theorem contractingWith_mdpBellmanQOp [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith ⟨γ, hγ₀⟩ (mdpBellmanQOp P c γ) := by
  refine ⟨by exact_mod_cast hγ₁, LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hγ₀ dist_nonneg)).mpr fun sa ↦ ?_
  simp only [mdpBellmanQOp_apply]
  rw [Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left ?_ hγ₀
  let v₁ : S → ℝ := fun s' ↦ Finset.univ.inf' Finset.univ_nonempty (fun b ↦ Q₁ (s', b))
  let v₂ : S → ℝ := fun s' ↦ Finset.univ.inf' Finset.univ_nonempty (fun b ↦ Q₂ (s', b))
  exact (isMarkovExpectationOp_mulVecLin (hP.isStochasticMatrix sa.2)).abs_sub_apply_le
    (fun s' ↦ Real.dist_eq (v₁ s') (v₂ s') ▸ dist_inf'_le fun b ↦ dist_le_pi_dist Q₁ Q₂ (s', b))
    sa.1

/-- Optimal discounted state-action $Q$-value function $Q^* : S \times A \to \mathbb{R}$, defined
as the unique Banach fixed point of `mdpBellmanQOp P c γ` when `IsMDPTransitionKernel P` and
`0 ≤ γ < 1` (and `0` outside that regime). -/
noncomputable def mdpOptimalQValue [Nonempty A] (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) :
    S × A → ℝ := by
  classical
  exact if h : IsMDPTransitionKernel P ∧ 0 ≤ γ ∧ γ < 1 then
    (contractingWith_mdpBellmanQOp h.1 c h.2.1 h.2.2).fixedPoint (mdpBellmanQOp P c γ)
  else 0

/-- Within the contractive regime `IsMDPTransitionKernel P` and $0 \le \gamma < 1$,
`mdpOptimalQValue` equals the Banach fixed point of `mdpBellmanQOp`. -/
lemma mdpOptimalQValue_eq_fixedPoint [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    mdpOptimalQValue P c γ =
      (contractingWith_mdpBellmanQOp hP c hγ₀ hγ₁).fixedPoint (mdpBellmanQOp P c γ) :=
  dite_eq_left ⟨hP, hγ₀, hγ₁⟩

/-- Outside the contractive regime `IsMDPTransitionKernel P` and $0 \le \gamma < 1$,
`mdpOptimalQValue` takes the default value `0`. -/
lemma mdpOptimalQValue_of_not [Nonempty A] (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (h : ¬ (IsMDPTransitionKernel P ∧ 0 ≤ γ ∧ γ < 1)) :
    mdpOptimalQValue P c γ = 0 :=
  dite_eq_right h

/-- Fixed-point equation $G Q^* = Q^*$ for the optimal $Q$-value function. -/
theorem mdpBellmanQOp_mdpOptimalQValue [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    mdpBellmanQOp P c γ (mdpOptimalQValue P c γ) = mdpOptimalQValue P c γ := by
  rw [mdpOptimalQValue_eq_fixedPoint hP c hγ₀ hγ₁]
  exact (contractingWith_mdpBellmanQOp hP c hγ₀ hγ₁).fixedPoint_isFixedPt

/-- Uniqueness of the Bellman $Q$-value fixed point: any $Q$ satisfying $G Q = Q$ equals $Q^*$. -/
theorem eq_mdpOptimalQValue_of_fixedPt [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Q : S × A → ℝ} (hQ : mdpBellmanQOp P c γ Q = Q) :
    Q = mdpOptimalQValue P c γ := by
  rw [mdpOptimalQValue_eq_fixedPoint hP c hγ₀ hγ₁]
  exact (contractingWith_mdpBellmanQOp hP c hγ₀ hγ₁).fixedPoint_unique hQ

/-- Exact state-value/$Q$-value duality: $V^*(s) = \min_{a \in A} Q^*(s, a)$. -/
theorem mdpOptimalValue_eq_inf_mdpOptimalQValue [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    mdpOptimalValue P c γ s =
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ mdpOptimalQValue P c γ (s, a)) := by
  let V_Q : S → ℝ := fun u ↦
    Finset.univ.inf' Finset.univ_nonempty (fun a ↦ mdpOptimalQValue P c γ (u, a))
  have hfp : mdpBellmanValueOp P c γ V_Q = V_Q := by
    ext u
    simp only [mdpBellmanValueOp_apply, V_Q]
    congr 1
    ext a
    simpa only [mdpBellmanQOp_apply] using
      congr_fun (mdpBellmanQOp_mdpOptimalQValue hP c hγ₀ hγ₁) (u, a)
  exact (congr_fun (eq_mdpOptimalValue_of_fixedPt hP c hγ₀ hγ₁ hfp) s).symm

/-- Exact $Q$-value/state-value duality:
$Q^*(s, a) = c(s, a) + \gamma \sum_{s' \in S} P(s, a, s')\,V^*(s')$. -/
theorem mdpOptimalQValue_eq_cost_add_mul_sum_mdpOptimalValue [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s : S) (a : A) :
    mdpOptimalQValue P c γ (s, a) =
      c s a + γ * ∑ s', P s a s' * mdpOptimalValue P c γ s' := by
  rw [← congr_fun (mdpBellmanQOp_mdpOptimalQValue hP c hγ₀ hγ₁) (s, a), mdpBellmanQOp_apply]
  congr 2
  exact Finset.sum_congr rfl fun s' _ ↦ by
    rw [mdpOptimalValue_eq_inf_mdpOptimalQValue hP c hγ₀ hγ₁ s']

/-- Canonical greedy deterministic decision rule $d^* : S \to A$ selecting at each state $s \in S$
an action attaining $\min_{a \in A} Q^*(s, a)$. -/
noncomputable def mdpGreedyRule [Nonempty A] (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) (s : S) :
    A :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun a ↦ mdpOptimalQValue P c γ (s, a))).choose

/-- Definitional formula for `mdpGreedyRule P c γ`. -/
lemma mdpGreedyRule_def [Nonempty A] (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) :
    mdpGreedyRule P c γ = fun s ↦
      (Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun a ↦ mdpOptimalQValue P c γ (s, a))).choose := rfl

/-- At every state $s \in S$, `mdpGreedyRule P c γ s` attains $\min_{a \in A} Q^*(s, a)$. -/
theorem mdpOptimalQValue_mdpGreedyRule [Nonempty A] (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (s : S) :
    mdpOptimalQValue P c γ (s, mdpGreedyRule P c γ s) =
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ mdpOptimalQValue P c γ (s, a)) :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun a ↦ mdpOptimalQValue P c γ (s, a))).choose_spec.2.symm

/-- Optimality of any greedy deterministic decision rule $d : S \to A$: if $d(s)$ attains
$\min_{a \in A} Q^*(s, a)$ at every $s \in S$, then $V^{\pi_d} = V^*$. -/
theorem mdpPolicyValue_deterministicPolicyMatrix_of_greedy [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {d : S → A}
    (hd : ∀ s, mdpOptimalQValue P c γ (s, d s) =
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ mdpOptimalQValue P c γ (s, a))) :
    mdpPolicyValue P c γ (deterministicPolicyMatrix d) = mdpOptimalValue P c γ := by
  refine (eq_mdpPolicyValue_of_fixedPt hP c hγ₀ hγ₁
    (isStochasticMatrix_deterministicPolicyMatrix d) ?_).symm
  ext s
  rw [mdpPolicyBellmanOp_apply, mdpPolicyCost_deterministicPolicyMatrix]
  simp only [mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
  rw [← mdpOptimalQValue_eq_cost_add_mul_sum_mdpOptimalValue hP c hγ₀ hγ₁ s (d s), hd s,
    ← mdpOptimalValue_eq_inf_mdpOptimalQValue hP c hγ₀ hγ₁ s]

/-- The deterministic stationary policy induced by `mdpGreedyRule P c γ` achieves $V^*$. -/
theorem mdpPolicyValue_mdpGreedyRule [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    mdpPolicyValue P c γ (deterministicPolicyMatrix (mdpGreedyRule P c γ)) =
      mdpOptimalValue P c γ :=
  mdpPolicyValue_deterministicPolicyMatrix_of_greedy hP c hγ₀ hγ₁
    (mdpOptimalQValue_mdpGreedyRule P c γ)

/-- Nonemptiness of the set of stationary policy values $\{V^\pi(s) : \pi \in \Pi\}$ when $A$ is
nonempty. -/
theorem nonempty_image_mdpPolicyValue [Nonempty A] (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (s : S) :
    ((fun π ↦ mdpPolicyValue P c γ π s) '' {π : Matrix S A ℝ | IsStochasticMatrix π}).Nonempty :=
  ⟨mdpPolicyValue P c γ uniformPolicyMatrix s, uniformPolicyMatrix,
    isStochasticMatrix_uniformPolicyMatrix, rfl⟩

/-- Lower-boundedness (`BddBelow`) of the set of stationary policy values
$\{V^\pi(s) : \pi \in \Pi\}$. -/
theorem bddBelow_image_mdpPolicyValue [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    BddBelow ((fun π ↦ mdpPolicyValue P c γ π s) '' {π : Matrix S A ℝ | IsStochasticMatrix π}) := by
  refine ⟨mdpOptimalValue P c γ s, ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  exact mdpOptimalValue_le_mdpPolicyValue hP c hγ₀ hγ₁ hπ s

/-- Exact infimum characterization over all randomized stationary policies:
$V^*(s) = \inf_{\pi \in \Pi} V^\pi(s)$ at every state $s \in S$. -/
theorem mdpOptimalValue_eq_sInf_mdpPolicyValue [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    mdpOptimalValue P c γ s =
      sInf ((fun π ↦ mdpPolicyValue P c γ π s) '' {π : Matrix S A ℝ | IsStochasticMatrix π}) := by
  let πstar := deterministicPolicyMatrix (mdpGreedyRule P c γ)
  have hπstar : IsStochasticMatrix πstar := isStochasticMatrix_deterministicPolicyMatrix _
  have hval := congr_fun (mdpPolicyValue_mdpGreedyRule hP c hγ₀ hγ₁) s
  refine le_antisymm ?_ ?_
  · exact le_csInf (nonempty_image_mdpPolicyValue P c γ s) fun _ ⟨π, hπ, hEq⟩ ↦
      hEq ▸ mdpOptimalValue_le_mdpPolicyValue hP c hγ₀ hγ₁ hπ s
  · rw [← hval]
    exact csInf_le (bddBelow_image_mdpPolicyValue hP c hγ₀ hγ₁ s) ⟨πstar, hπstar, rfl⟩

/-- Nonemptiness of the set of Markov-strategy values $\{V^\sigma(s) : \sigma \in \Sigma\}$ when
$A$ is nonempty. -/
theorem nonempty_image_mdpStrategyValue [Nonempty A] (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (s : S) :
    ((fun σ ↦ mdpStrategyValue P c γ σ s) ''
      {σ : ℕ → Matrix S A ℝ | IsMarkovStrategy σ}).Nonempty :=
  ⟨mdpStrategyValue P c γ (fun _ ↦ uniformPolicyMatrix) s, fun _ ↦ uniformPolicyMatrix,
    IsMarkovStrategy.stationary isStochasticMatrix_uniformPolicyMatrix, rfl⟩

/-- Lower-boundedness (`BddBelow`) of the set of Markov-strategy values
$\{V^\sigma(s) : \sigma \in \Sigma\}$. -/
theorem bddBelow_image_mdpStrategyValue [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    BddBelow
      ((fun σ ↦ mdpStrategyValue P c γ σ s) '' {σ : ℕ → Matrix S A ℝ | IsMarkovStrategy σ}) := by
  refine ⟨mdpOptimalValue P c γ s, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  exact mdpOptimalValue_le_mdpStrategyValue hP c hγ₀ hγ₁ hσ s

/-- Exact infimum characterization over all nonstationary Markov strategies:
$V^*(s) = \inf_{\sigma \in \Sigma} V^\sigma(s)$ at every state $s \in S$. -/
theorem mdpOptimalValue_eq_sInf_mdpStrategyValue [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    mdpOptimalValue P c γ s =
      sInf ((fun σ ↦ mdpStrategyValue P c γ σ s) ''
        {σ : ℕ → Matrix S A ℝ | IsMarkovStrategy σ}) := by
  let σstar : ℕ → Matrix S A ℝ := fun _ ↦ deterministicPolicyMatrix (mdpGreedyRule P c γ)
  have hσstar : IsMarkovStrategy σstar :=
    IsMarkovStrategy.stationary (isStochasticMatrix_deterministicPolicyMatrix _)
  have hval : mdpStrategyValue P c γ σstar s = mdpOptimalValue P c γ s := by
    rw [mdpStrategyValue_stationary, congr_fun (mdpPolicyValue_mdpGreedyRule hP c hγ₀ hγ₁) s]
  refine le_antisymm ?_ ?_
  · exact le_csInf (nonempty_image_mdpStrategyValue P c γ s) fun _ ⟨σ, hσ, hEq⟩ ↦
      hEq ▸ mdpOptimalValue_le_mdpStrategyValue hP c hγ₀ hγ₁ hσ s
  · rw [← hval]
    exact csInf_le (bddBelow_image_mdpStrategyValue hP c hγ₀ hγ₁ s) ⟨σstar, hσstar, rfl⟩

end ProbabilityTheory

end BellmanContractionAndDuality
