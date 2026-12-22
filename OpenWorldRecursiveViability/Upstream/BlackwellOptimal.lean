/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Probability/MarkovGame/Blackwell.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import OpenWorldRecursiveViability.Upstream.MarkovCesaro

import Mathlib.Topology.Algebra.Polynomial

/-!
# Blackwell Optimality, Multichain Gain–Bias Potentials, and Best-Response Dynamics

This module develops Blackwell optimality for finite-state Markov decision processes with
state-dependent finite action sets `(A s)_{s ∈ S}`, multichain Howard gain–bias optimality
inequalities, modified-bias potentials, and pure Blackwell best-response dynamics in two-player
zero-sum Markov games with perfect information:

1. **State-dependent MDP kernels, policies, and discounted values**: `IsStateDepMDPKernel`,
   `IsStateDepPolicy`, `stateDepPurePolicy`, `stateDepMDPMatrix`, `stateDepMDPReward`,
   `stateDepDiscountedValue`, Bellman evaluation `stateDepDiscountedValue_bellman_eq`, Abelian
   limit `tendsto_stateDepDiscountedValue_cesaro`, and fixed-discount pure greedy existence
   `exists_pure_discountedOptimal_stateDepMDP`.
2. **Blackwell optimality and multichain gain–bias equations**: `IsBlackwellOptimalPolicy`,
   `IsBlackwellMinOptimalPolicy`, pure existence `exists_pure_isBlackwellOptimalPolicy` and
   `exists_pure_isBlackwellMinOptimalPolicy`, Cesàro gain optimality
   `cesaroGain_le_of_isBlackwellOptimalPolicy` and `cesaroGain_ge_of_isBlackwellMinOptimalPolicy`,
   gain–bias Bellman inequalities `gain_bias_bellman_of_isBlackwellOptimalPolicy` and
   `gain_bias_bellman_of_isBlackwellMinOptimalPolicy`, modified-bias compression
   `exists_modified_bias_le_of_gain_bias` and `exists_modified_bias_ge_of_gain_bias`, and the
   absorbing separation witness `exists_gainOptimal_not_isBlackwellOptimalPolicy`.
3. **Perfect-information zero-sum games and Raghavan–Syed termination**: `IsPerfectInfoPartition`,
   `IsMutualBlackwellBestResponse`, dual modified-bias potential pairs
   `exists_modified_bias_pair_of_isMutualBlackwellBestResponse` and
   `exists_perfectInfo_modified_bias_pair_of_isMutualBlackwellBestResponse`, best-response orbits
   `IsBlackwellBestResponseOrbit` and `exists_isBlackwellBestResponseOrbit`, finite termination
   `HasBlackwellBestResponseTermination`, `RaghavanSyedBlackwellTerminationConjecture`,
   `hasBlackwellBestResponseTermination_of_conjecture`, and single-controller base cases
   `hasBlackwellBestResponseTermination_of_subsingleton_right` and
   `hasBlackwellBestResponseTermination_of_subsingleton_left`.

## Main declarations

* `ProbabilityTheory.IsStateDepMDPKernel`, `ProbabilityTheory.IsStateDepPolicy`,
  `ProbabilityTheory.stateDepPurePolicy`, `ProbabilityTheory.stateDepMDPMatrix`,
  `ProbabilityTheory.stateDepMDPReward`, `ProbabilityTheory.stateDepDiscountedValue`,
  `ProbabilityTheory.stateDepDiscountedValue_bellman_eq`,
  `ProbabilityTheory.tendsto_stateDepDiscountedValue_cesaro`,
  `ProbabilityTheory.exists_pure_discountedOptimal_stateDepMDP`.
* `ProbabilityTheory.IsBlackwellOptimalPolicy`, `ProbabilityTheory.IsBlackwellMinOptimalPolicy`,
  `ProbabilityTheory.exists_pure_isBlackwellOptimalPolicy`,
  `ProbabilityTheory.exists_pure_isBlackwellMinOptimalPolicy`,
  `ProbabilityTheory.cesaroGain_le_of_isBlackwellOptimalPolicy`,
  `ProbabilityTheory.cesaroGain_ge_of_isBlackwellMinOptimalPolicy`,
  `ProbabilityTheory.gain_bias_bellman_of_isBlackwellOptimalPolicy`,
  `ProbabilityTheory.gain_bias_bellman_of_isBlackwellMinOptimalPolicy`,
  `ProbabilityTheory.exists_modified_bias_le_of_gain_bias`,
  `ProbabilityTheory.exists_modified_bias_ge_of_gain_bias`,
  `ProbabilityTheory.exists_gainOptimal_not_isBlackwellOptimalPolicy`.
* `ProbabilityTheory.IsPerfectInfoPartition`, `ProbabilityTheory.IsMutualBlackwellBestResponse`,
  `ProbabilityTheory.exists_modified_bias_pair_of_isMutualBlackwellBestResponse`,
  `ProbabilityTheory.exists_perfectInfo_modified_bias_pair_of_isMutualBlackwellBestResponse`,
  `ProbabilityTheory.IsBlackwellBestResponseOrbit`,
  `ProbabilityTheory.exists_isBlackwellBestResponseOrbit`,
  `ProbabilityTheory.HasBlackwellBestResponseTermination`,
  `ProbabilityTheory.RaghavanSyedBlackwellTerminationConjecture`,
  `ProbabilityTheory.hasBlackwellBestResponseTermination_of_conjecture`,
  `ProbabilityTheory.hasBlackwellBestResponseTermination_of_subsingleton_right`,
  `ProbabilityTheory.hasBlackwellBestResponseTermination_of_subsingleton_left`.
-/


namespace ProbabilityTheory

/-! ### 1. State-dependent finite-action MDP kernels, policies, and discounted values -/

section StateDepMDPDefs

open Finset Matrix

variable {S : Type*} {A : S → Type*}

/-- On a finite state space $S$ with state-dependent action sets $(A_s)_{s \in S}$, a transition
family $q : \forall s, A_s \to S \to \mathbb{R}$ is a state-dependent MDP kernel if every slice
$q(s, a, \cdot)$ has nonnegative coordinates summing to $1$. -/
def IsStateDepMDPKernel [Fintype S] (q : ∀ s, A s → S → ℝ) : Prop :=
  ∀ s (a : A s), (∀ s', 0 ≤ q s a s') ∧ ∑ s', q s a s' = 1

lemma isStateDepMDPKernel_def [Fintype S] (q : ∀ s, A s → S → ℝ) :
    IsStateDepMDPKernel q = ∀ s (a : A s), (∀ s', 0 ≤ q s a s') ∧ ∑ s', q s a s' = 1 := rfl

@[simp, grind =]
lemma isStateDepMDPKernel_iff [Fintype S] {q : ∀ s, A s → S → ℝ} :
    IsStateDepMDPKernel q ↔ ∀ s (a : A s), (∀ s', 0 ≤ q s a s') ∧ ∑ s', q s a s' = 1 := Iff.rfl

lemma IsStateDepMDPKernel.nonneg [Fintype S] {q : ∀ s, A s → S → ℝ} (hq : IsStateDepMDPKernel q)
    (s : S) (a : A s) (s' : S) : 0 ≤ q s a s' := (hq s a).1 s'

lemma IsStateDepMDPKernel.row_sum [Fintype S] {q : ∀ s, A s → S → ℝ} (hq : IsStateDepMDPKernel q)
    (s : S) (a : A s) : ∑ s', q s a s' = 1 := (hq s a).2

/-- A family $f : \forall s, A_s \to \mathbb{R}$ on finite state-dependent action spaces is a
stationary policy if $f(s, \cdot)$ is a probability distribution on $A_s$ for every $s \in S$. -/
def IsStateDepPolicy [∀ s, Fintype (A s)] (f : ∀ s, A s → ℝ) : Prop :=
  ∀ s, IsProbDist (f s)

lemma isStateDepPolicy_def [∀ s, Fintype (A s)] (f : ∀ s, A s → ℝ) :
    IsStateDepPolicy f = ∀ s, IsProbDist (f s) := rfl

@[simp, grind =]
lemma isStateDepPolicy_iff [∀ s, Fintype (A s)] {f : ∀ s, A s → ℝ} :
    IsStateDepPolicy f ↔ ∀ s, IsProbDist (f s) := Iff.rfl

lemma IsStateDepPolicy.isProbDist [∀ s, Fintype (A s)] {f : ∀ s, A s → ℝ}
    (hf : IsStateDepPolicy f) (s : S) : IsProbDist (f s) := hf s

lemma IsStateDepPolicy.nonneg [∀ s, Fintype (A s)] {f : ∀ s, A s → ℝ}
    (hf : IsStateDepPolicy f) (s : S) (a : A s) : 0 ≤ f s a := (hf s).nonneg a

lemma IsStateDepPolicy.sum_eq_one [∀ s, Fintype (A s)] {f : ∀ s, A s → ℝ}
    (hf : IsStateDepPolicy f) (s : S) : ∑ a, f s a = 1 := (hf s).sum_eq_one

/-- Deterministic stationary policy $\delta_d(s, a) = \mathbf{1}_{d(s) = a}$ associated to a pure
decision rule $d : \forall s, A_s$. -/
noncomputable def stateDepPurePolicy (d : ∀ s, A s) : ∀ s, A s → ℝ :=
  fun s a ↦ by classical exact if d s = a then 1 else 0

lemma stateDepPurePolicy_def (d : ∀ s, A s) :
    stateDepPurePolicy d = fun s a ↦ by classical exact if d s = a then 1 else 0 := rfl

@[simp, grind =]
lemma stateDepPurePolicy_apply_self (d : ∀ s, A s) (s : S) : stateDepPurePolicy d s (d s) = 1 := by
  rw [stateDepPurePolicy_def]; simp only [↓reduceIte]

lemma stateDepPurePolicy_apply_of_ne (d : ∀ s, A s) (s : S) {a : A s} (ha : d s ≠ a) :
    stateDepPurePolicy d s a = 0 := by
  rw [stateDepPurePolicy_def]; simp only [ha, ↓reduceIte]

@[simp, grind =]
lemma stateDepPurePolicy_apply [∀ s, DecidableEq (A s)] (d : ∀ s, A s) (s : S) (a : A s) :
    stateDepPurePolicy d s a = if d s = a then 1 else 0 := by
  rw [stateDepPurePolicy_def]; congr!

/-- Every deterministic decision rule $d : \forall s, A_s$ induces a valid stationary policy
`stateDepPurePolicy d`. -/
theorem isStateDepPolicy_stateDepPurePolicy [∀ s, Fintype (A s)] (d : ∀ s, A s) :
    IsStateDepPolicy (stateDepPurePolicy d) := by
  rw [isStateDepPolicy_iff]; intro s; classical
  refine isProbDist_iff.mpr ⟨fun a ↦ ?_, ?_⟩
  · rw [stateDepPurePolicy_apply]; split_ifs <;> norm_num
  · simp only [stateDepPurePolicy_apply, sum_ite_eq, mem_univ, ↓reduceIte]

private noncomputable def singleStateDevPolicy (f : ∀ s, A s → ℝ) (s₀ : S) (a₀ : A s₀) :
    ∀ s, A s → ℝ :=
  fun s a ↦ by classical exact if hs : s = s₀ then (if hs ▸ a = a₀ then 1 else 0) else f s a

private lemma isStateDepPolicy_singleStateDevPolicy [∀ s, Fintype (A s)] {f : ∀ s, A s → ℝ}
    (hf : IsStateDepPolicy f) (s₀ : S) (a₀ : A s₀) :
    IsStateDepPolicy (singleStateDevPolicy f s₀ a₀) := by
  rw [isStateDepPolicy_iff]; intro s; classical
  by_cases hs : s = s₀
  · subst hs
    refine isProbDist_iff.mpr ⟨fun a ↦ ?_, ?_⟩
    · simp only [singleStateDevPolicy, ↓reduceDIte]; split_ifs <;> norm_num
    · simp only [singleStateDevPolicy, ↓reduceDIte, sum_ite_eq', mem_univ, ↓reduceIte]
  · exact (show singleStateDevPolicy f s₀ a₀ s = f s by ext a; simp [singleStateDevPolicy, hs]) ▸
      hf s

/-- Induced state-transition matrix $Q_f(s, s') = \sum_{a \in A_s} f(s, a)\,q(s, a, s')$ of a
state-dependent policy $f$. -/
def stateDepMDPMatrix [∀ s, Fintype (A s)] (q : ∀ s, A s → S → ℝ) (f : ∀ s, A s → ℝ) :
    Matrix S S ℝ :=
  Matrix.of fun s s' ↦ ∑ a : A s, f s a * q s a s'

lemma stateDepMDPMatrix_def [∀ s, Fintype (A s)] (q : ∀ s, A s → S → ℝ) (f : ∀ s, A s → ℝ) :
    stateDepMDPMatrix q f = Matrix.of fun s s' ↦ ∑ a : A s, f s a * q s a s' := rfl

@[simp, grind =]
lemma stateDepMDPMatrix_apply [∀ s, Fintype (A s)] (q : ∀ s, A s → S → ℝ) (f : ∀ s, A s → ℝ)
    (s s' : S) : stateDepMDPMatrix q f s s' = ∑ a : A s, f s a * q s a s' := rfl

/-- Under a pure policy $\delta_d$, the induced transition matrix has entries $q(s, d(s), s')$. -/
@[simp]
theorem stateDepMDPMatrix_pure [∀ s, Fintype (A s)] (q : ∀ s, A s → S → ℝ) (d : ∀ s, A s) :
    stateDepMDPMatrix q (stateDepPurePolicy d) = Matrix.of fun s s' ↦ q s (d s) s' := by
  classical ext s s'; simp [stateDepMDPMatrix_apply]

/-- For a state-dependent MDP kernel $q$ and stationary policy $f$, the induced transition matrix
$Q_f$ is row-stochastic. -/
theorem isStochasticMatrix_stateDepMDPMatrix [Fintype S] [∀ s, Fintype (A s)]
    {q : ∀ s, A s → S → ℝ} (hq : IsStateDepMDPKernel q) {f : ∀ s, A s → ℝ}
    (hf : IsStateDepPolicy f) : IsStochasticMatrix (stateDepMDPMatrix q f) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s s' ↦ sum_nonneg fun a _ ↦ mul_nonneg (hf.nonneg s a) (hq.nonneg s a s'),
    fun s ↦ ?_⟩
  simp only [stateDepMDPMatrix_apply]; rw [sum_comm]
  simp_rw [← mul_sum, hq.row_sum s, mul_one]; exact hf.sum_eq_one s

/-- Induced expected one-step reward vector $r_f(s) = \sum_{a \in A_s} f(s, a)\,r(s, a)$ of a
state-dependent policy $f$. -/
def stateDepMDPReward [∀ s, Fintype (A s)] (r : ∀ s, A s → ℝ) (f : ∀ s, A s → ℝ) : S → ℝ :=
  fun s ↦ ∑ a : A s, f s a * r s a

lemma stateDepMDPReward_def [∀ s, Fintype (A s)] (r : ∀ s, A s → ℝ) (f : ∀ s, A s → ℝ) :
    stateDepMDPReward r f = fun s ↦ ∑ a : A s, f s a * r s a := rfl

@[simp, grind =]
lemma stateDepMDPReward_apply [∀ s, Fintype (A s)] (r : ∀ s, A s → ℝ) (f : ∀ s, A s → ℝ) (s : S) :
    stateDepMDPReward r f s = ∑ a : A s, f s a * r s a := rfl

/-- Under a pure policy $\delta_d$, the expected one-step reward vector equals
$s \mapsto r(s, d(s))$. -/
@[simp]
theorem stateDepMDPReward_pure [∀ s, Fintype (A s)] (r : ∀ s, A s → ℝ) (d : ∀ s, A s) :
    stateDepMDPReward r (stateDepPurePolicy d) = fun s ↦ r s (d s) := by
  classical ext s; simp [stateDepMDPReward_apply]

@[simp]
lemma stateDepMDPReward_neg [∀ s, Fintype (A s)] (r : ∀ s, A s → ℝ) (f : ∀ s, A s → ℝ) :
    stateDepMDPReward (fun s a ↦ -r s a) f = -stateDepMDPReward r f := by
  ext s; simp [stateDepMDPReward_apply, mul_neg, sum_neg_distrib]

/-- Normalized infinite-horizon discounted value vector
$V_\gamma^f = (1 - \gamma)(I - \gamma Q_f)^{-1} r_f$ of a state-dependent policy $f$. -/
noncomputable def stateDepDiscountedValue [Fintype S] [∀ s, Fintype (A s)]
    (q : ∀ s, A s → S → ℝ) (r : ∀ s, A s → ℝ) (γ : ℝ) (f : ∀ s, A s → ℝ) : S → ℝ := by
  classical
  exact (1 - γ) • ((1 - γ • stateDepMDPMatrix q f)⁻¹ *ᵥ stateDepMDPReward r f)

lemma stateDepDiscountedValue_def [Fintype S] [∀ s, Fintype (A s)]
    (q : ∀ s, A s → S → ℝ) (r : ∀ s, A s → ℝ) (γ : ℝ) (f : ∀ s, A s → ℝ) :
    stateDepDiscountedValue q r γ f = by
      classical
      exact (1 - γ) • ((1 - γ • stateDepMDPMatrix q f)⁻¹ *ᵥ stateDepMDPReward r f) := rfl

lemma stateDepDiscountedValue_eq [Fintype S] [DecidableEq S] [∀ s, Fintype (A s)]
    (q : ∀ s, A s → S → ℝ) (r : ∀ s, A s → ℝ) (γ : ℝ) (f : ∀ s, A s → ℝ) :
    stateDepDiscountedValue q r γ f =
      (1 - γ) • ((1 - γ • stateDepMDPMatrix q f)⁻¹ *ᵥ stateDepMDPReward r f) := by
  rw [stateDepDiscountedValue_def]; congr!

@[simp, grind =]
lemma stateDepDiscountedValue_apply [Fintype S] [DecidableEq S] [∀ s, Fintype (A s)]
    (q : ∀ s, A s → S → ℝ) (r : ∀ s, A s → ℝ) (γ : ℝ) (f : ∀ s, A s → ℝ) (s : S) :
    stateDepDiscountedValue q r γ f s =
      (1 - γ) * (((1 - γ • stateDepMDPMatrix q f)⁻¹ *ᵥ stateDepMDPReward r f) s) := by
  rw [stateDepDiscountedValue_eq, Pi.smul_apply, smul_eq_mul]

@[simp]
lemma stateDepDiscountedValue_neg [Fintype S] [∀ s, Fintype (A s)]
    (q : ∀ s, A s → S → ℝ) (r : ∀ s, A s → ℝ) (γ : ℝ) (f : ∀ s, A s → ℝ) :
    stateDepDiscountedValue q (fun s a ↦ -r s a) γ f = -stateDepDiscountedValue q r γ f := by
  classical ext s; simp [stateDepDiscountedValue_apply, mulVec_neg]

end StateDepMDPDefs

section StateDepBellmanAndGreedy

open Filter Finset Matrix Topology

variable {S : Type*} [Fintype S] {A : S → Type*} [∀ s, Fintype (A s)]

private lemma stateDepDiscountedValue_sub_vec_eq [DecidableEq S] {q : ∀ s, A s → S → ℝ}
    (hq : IsStateDepMDPKernel q) (r : ∀ s, A s → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {f : ∀ s, A s → ℝ} (hf : IsStateDepPolicy f) (v : S → ℝ) :
    stateDepDiscountedValue q r γ f - v =
      (1 - γ • stateDepMDPMatrix q f)⁻¹ *ᵥ
        ((1 - γ) • stateDepMDPReward r f + γ • (stateDepMDPMatrix q f *ᵥ v) - v) := by
  let M := stateDepMDPMatrix q f
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_of_isStochasticMatrix (isStochasticMatrix_stateDepMDPMatrix hq hf)
      hγ₀ hγ₁)
  have hv : (1 - γ • M)⁻¹ *ᵥ ((1 - γ • M) *ᵥ v) = v := by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
  have hsub : (1 - γ) • stateDepMDPReward r f + γ • (M *ᵥ v) - v =
      (1 - γ) • stateDepMDPReward r f - (1 - γ • M) *ᵥ v := by
    ext s; simp only [Matrix.sub_mulVec, one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply]; ring
  rw [stateDepDiscountedValue_eq, hsub, mulVec_sub, mulVec_smul, hv]

/-- Normalized Bellman policy evaluation equation for `stateDepDiscountedValue` when
$0 \le \gamma < 1$. -/
theorem stateDepDiscountedValue_bellman_eq {q : ∀ s, A s → S → ℝ} (hq : IsStateDepMDPKernel q)
    (r : ∀ s, A s → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {f : ∀ s, A s → ℝ}
    (hf : IsStateDepPolicy f) (s : S) :
    stateDepDiscountedValue q r γ f s =
      (1 - γ) * stateDepMDPReward r f s +
        γ * ∑ s', stateDepMDPMatrix q f s s' * stateDepDiscountedValue q r γ f s' := by
  classical
  let M := stateDepMDPMatrix q f
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_of_isStochasticMatrix (isStochasticMatrix_stateDepMDPMatrix hq hf)
      hγ₀ hγ₁)
  have hmul : (1 - γ • M) *ᵥ stateDepDiscountedValue q r γ f =
      (1 - γ) • stateDepMDPReward r f := by
    rw [stateDepDiscountedValue_eq, mulVec_smul, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      one_mulVec]
  rw [Matrix.sub_mulVec, one_mulVec, Matrix.smul_mulVec] at hmul
  have hs := congr_fun hmul s
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, M] at hs
  linarith

/-- Vanishing-discount Abelian limit $\lim_{\gamma \to 1^-} V_\gamma^f = Q_f^* r_f$ along
`𝓝[<] 1` for any stationary policy $f$ of a state-dependent MDP. -/
theorem tendsto_stateDepDiscountedValue_cesaro [DecidableEq S] {q : ∀ s, A s → S → ℝ}
    (hq : IsStateDepMDPKernel q) (r : ∀ s, A s → ℝ) {f : ∀ s, A s → ℝ}
    (hf : IsStateDepPolicy f) :
    Tendsto (fun γ : ℝ ↦ stateDepDiscountedValue q r γ f) (𝓝[<] 1)
      (𝓝 (cesaroLimitMatrix (stateDepMDPMatrix q f) *ᵥ stateDepMDPReward r f)) := by
  simp_rw [stateDepDiscountedValue_eq]
  exact tendsto_one_sub_smul_resolvent_mulVec (isStochasticMatrix_stateDepMDPMatrix hq hf)
    (stateDepMDPReward r f)

private lemma dist_sup'_le {X : Type*} [Fintype X] [Nonempty X] {g₁ g₂ : X → ℝ} {C : ℝ}
    (h : ∀ x, dist (g₁ x) (g₂ x) ≤ C) :
    dist (Finset.univ.sup' Finset.univ_nonempty g₁)
      (Finset.univ.sup' Finset.univ_nonempty g₂) ≤ C := by
  have hsub : ∀ u₁ u₂ : X → ℝ, (∀ x, u₁ x - u₂ x ≤ C) →
      Finset.univ.sup' Finset.univ_nonempty u₁ -
        Finset.univ.sup' Finset.univ_nonempty u₂ ≤ C := fun u₁ u₂ hu ↦ by
    suffices Finset.univ.sup' Finset.univ_nonempty u₁ ≤
        Finset.univ.sup' Finset.univ_nonempty u₂ + C by linarith
    exact (Finset.sup'_le_iff _ _).mpr fun x _ ↦ by linarith [Finset.le_sup' u₂ (mem_univ x), hu x]
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨hsub g₁ g₂ fun x ↦ (abs_sub_le_iff.mp (Real.dist_eq (g₁ x) (g₂ x) ▸ h x)).1,
    hsub g₂ g₁ fun x ↦ (abs_sub_le_iff.mp (Real.dist_eq (g₁ x) (g₂ x) ▸ h x)).2⟩

/-- At any fixed discount factor $0 \le \gamma < 1$, a finite state-dependent MDP with nonempty
action spaces admits a deterministic decision rule $d : \forall s, A_s$ whose pure policy
dominates every stationary policy $f'$ at every initial state $s \in S$. -/
theorem exists_pure_discountedOptimal_stateDepMDP [∀ s, Nonempty (A s)] {q : ∀ s, A s → S → ℝ}
    (hq : IsStateDepMDPKernel q) (r : ∀ s, A s → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ d : ∀ s, A s, ∀ f', IsStateDepPolicy f' → ∀ s,
      stateDepDiscountedValue q r γ f' s ≤
        stateDepDiscountedValue q r γ (stateDepPurePolicy d) s := by
  classical
  let T : (S → ℝ) → (S → ℝ) := fun v s ↦
    Finset.univ.sup' Finset.univ_nonempty fun a : A s ↦
      (1 - γ) * r s a + γ * ∑ s', q s a s' * v s'
  have hContract : ContractingWith ⟨γ, hγ₀⟩ T := by
    refine ⟨by exact_mod_cast hγ₁, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
    refine (dist_pi_le_iff (mul_nonneg hγ₀ dist_nonneg)).mpr fun s ↦ dist_sup'_le fun a ↦ ?_
    rw [Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib]
    simp_rw [← mul_sub]; rw [abs_mul, abs_of_nonneg hγ₀]
    refine mul_le_mul_of_nonneg_left ?_ hγ₀
    calc
      |∑ s', q s a s' * (v₁ s' - v₂ s')| ≤ ∑ s', q s a s' * |v₁ s' - v₂ s'| :=
        (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun s' _ ↦ by
          rw [abs_mul, abs_of_nonneg (hq.nonneg s a s')])
      _ ≤ ∑ s', q s a s' * dist v₁ v₂ := sum_le_sum fun s' _ ↦
        mul_le_mul_of_nonneg_left (Real.dist_eq (v₁ s') (v₂ s') ▸ dist_le_pi_dist v₁ v₂ s')
          (hq.nonneg s a s')
      _ = dist v₁ v₂ := by rw [← sum_mul, hq.row_sum s a, one_mul]
  let vStar := hContract.fixedPoint T
  have hvStar : T vStar = vStar := hContract.fixedPoint_isFixedPt
  have hex : ∀ s : S, ∃ a : A s,
      (1 - γ) * r s a + γ * ∑ s', q s a s' * vStar s' = vStar s := fun s ↦ by
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a : A s ↦ (1 - γ) * r s a + γ * ∑ s', q s a s' * vStar s')
    exact ⟨a, ha.symm.trans (congr_fun hvStar s)⟩
  choose d hd using hex
  have hval_d : stateDepDiscountedValue q r γ (stateDepPurePolicy d) = vStar := by
    have hdiff := stateDepDiscountedValue_sub_vec_eq hq r hγ₀ hγ₁
      (isStateDepPolicy_stateDepPurePolicy d) vStar
    have hzero : (1 - γ) • stateDepMDPReward r (stateDepPurePolicy d) +
        γ • (stateDepMDPMatrix q (stateDepPurePolicy d) *ᵥ vStar) - vStar = 0 := by
      ext s
      simp only [stateDepMDPReward_pure, stateDepMDPMatrix_pure, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      linarith [hd s]
    rw [hzero, mulVec_zero] at hdiff; exact sub_eq_zero.mp hdiff
  refine ⟨d, fun f' hf' s ↦ ?_⟩
  rw [hval_d]
  have hle_act : ∀ s' (a : A s'),
      (1 - γ) * r s' a + γ * ∑ s'', q s' a s'' * vStar s'' ≤ vStar s' := fun s' a ↦ by
    rw [← congr_fun hvStar s']
    exact Finset.le_sup' (fun a : A s' ↦ (1 - γ) * r s' a + γ * ∑ s'', q s' a s'' * vStar s'')
      (mem_univ a)
  have hle_pol : (1 - γ) • stateDepMDPReward r f' +
      γ • (stateDepMDPMatrix q f' *ᵥ vStar) - vStar ≤ 0 := fun s' ↦ by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      stateDepMDPReward_apply, mulVec, dotProduct, stateDepMDPMatrix_apply]
    have hsum_le : ∑ a : A s', f' s' a *
        ((1 - γ) * r s' a + γ * ∑ s'', q s' a s'' * vStar s'') ≤
        ∑ a : A s', f' s' a * vStar s' :=
      sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hle_act s' a) (hf'.nonneg s' a)
    rw [← sum_mul, hf'.sum_eq_one s', one_mul] at hsum_le
    have hexpand : ∑ a : A s', f' s' a *
        ((1 - γ) * r s' a + γ * ∑ s'', q s' a s'' * vStar s'') =
        (1 - γ) * (∑ a : A s', f' s' a * r s' a) +
          γ * ∑ s'', (∑ a : A s', f' s' a * q s' a s'') * vStar s'' := by
      simp_rw [mul_add, sum_add_distrib]; congr 1
      · rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      · rw [mul_sum]; simp_rw [sum_mul, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hdiff := stateDepDiscountedValue_sub_vec_eq hq r hγ₀ hγ₁ hf' vStar
  have hmono := one_sub_smul_inv_mulVec_mono (isStochasticMatrix_stateDepMDPMatrix hq hf')
    hγ₀ hγ₁ hle_pol s
  rw [mulVec_zero, Pi.zero_apply, ← hdiff, Pi.sub_apply] at hmono; linarith

end StateDepBellmanAndGreedy

/-! ### 2. Blackwell optimality and multichain gain–bias optimality equations -/

section BlackwellOptimality

open Filter Finset Matrix Polynomial Topology

variable {S : Type*} [Fintype S] {A : S → Type*} [∀ s, Fintype (A s)]

/-- A stationary policy $f$ is Blackwell optimal (for reward maximization) if there exists a
threshold $\gamma_0 \in [0, 1)$ such that $V_\gamma^{f'}(s) \le V_\gamma^f(s)$ for all
$\gamma \in [\gamma_0, 1)$, all stationary policies $f'$, and all $s \in S$. -/
def IsBlackwellOptimalPolicy (q : ∀ s, A s → S → ℝ) (r : ∀ s, A s → ℝ) (f : ∀ s, A s → ℝ) : Prop :=
  IsStateDepPolicy f ∧ ∃ γ₀ ∈ Set.Ico (0 : ℝ) 1, ∀ γ ∈ Set.Ico γ₀ 1,
    ∀ f', IsStateDepPolicy f' → ∀ s,
      stateDepDiscountedValue q r γ f' s ≤ stateDepDiscountedValue q r γ f s

lemma isBlackwellOptimalPolicy_def (q : ∀ s, A s → S → ℝ) (r : ∀ s, A s → ℝ) (f : ∀ s, A s → ℝ) :
    IsBlackwellOptimalPolicy q r f =
      (IsStateDepPolicy f ∧ ∃ γ₀ ∈ Set.Ico (0 : ℝ) 1, ∀ γ ∈ Set.Ico γ₀ 1,
        ∀ f', IsStateDepPolicy f' → ∀ s,
          stateDepDiscountedValue q r γ f' s ≤ stateDepDiscountedValue q r γ f s) := rfl

@[simp, grind =]
lemma isBlackwellOptimalPolicy_iff {q : ∀ s, A s → S → ℝ} {r : ∀ s, A s → ℝ} {f : ∀ s, A s → ℝ} :
    IsBlackwellOptimalPolicy q r f ↔
      IsStateDepPolicy f ∧ ∃ γ₀ ∈ Set.Ico (0 : ℝ) 1, ∀ γ ∈ Set.Ico γ₀ 1,
        ∀ f', IsStateDepPolicy f' → ∀ s,
          stateDepDiscountedValue q r γ f' s ≤ stateDepDiscountedValue q r γ f s := Iff.rfl

/-- A stationary policy $f$ is Blackwell minimizing optimal (for cost minimization) if it is
Blackwell optimal for the negated family $-r$. -/
def IsBlackwellMinOptimalPolicy (q : ∀ s, A s → S → ℝ) (r : ∀ s, A s → ℝ)
    (f : ∀ s, A s → ℝ) : Prop :=
  IsBlackwellOptimalPolicy q (fun s a ↦ -r s a) f

lemma isBlackwellMinOptimalPolicy_def (q : ∀ s, A s → S → ℝ) (r : ∀ s, A s → ℝ)
    (f : ∀ s, A s → ℝ) :
    IsBlackwellMinOptimalPolicy q r f = IsBlackwellOptimalPolicy q (fun s a ↦ -r s a) f := rfl

/-- Explicit inequality characterization of `IsBlackwellMinOptimalPolicy`: $V_\gamma^f(s) \le
V_\gamma^{f'}(s)$ for all $\gamma \in [\gamma_0, 1)$, stationary policies $f'$, and $s \in S$. -/
@[simp, grind =]
theorem isBlackwellMinOptimalPolicy_iff {q : ∀ s, A s → S → ℝ} {r : ∀ s, A s → ℝ}
    {f : ∀ s, A s → ℝ} :
    IsBlackwellMinOptimalPolicy q r f ↔
      IsStateDepPolicy f ∧ ∃ γ₀ ∈ Set.Ico (0 : ℝ) 1, ∀ γ ∈ Set.Ico γ₀ 1,
        ∀ f', IsStateDepPolicy f' → ∀ s,
          stateDepDiscountedValue q r γ f s ≤ stateDepDiscountedValue q r γ f' s := by
  simp only [isBlackwellMinOptimalPolicy_def, isBlackwellOptimalPolicy_iff,
    stateDepDiscountedValue_neg, Pi.neg_apply, neg_le_neg_iff]

private noncomputable def polyResolventMatrix [DecidableEq S] (M : Matrix S S ℝ) :
    Matrix S S ℝ[X] :=
  (1 : Matrix S S ℝ[X]) - M.map fun x ↦ Polynomial.C x * Polynomial.X

private lemma mapMatrix_eval_polyResolventMatrix [DecidableEq S] (M : Matrix S S ℝ) (γ : ℝ) :
    ((Polynomial.evalRingHom γ).mapMatrix) (polyResolventMatrix M) = 1 - γ • M := by
  rw [polyResolventMatrix, map_sub, map_one]; ext s s'
  simp only [Matrix.sub_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Matrix.smul_apply, smul_eq_mul]
  ring

private lemma eval_det_polyResolventMatrix [DecidableEq S] (M : Matrix S S ℝ) (γ : ℝ) :
    (polyResolventMatrix M).det.eval γ = (1 - γ • M).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det, mapMatrix_eval_polyResolventMatrix]

private lemma eval_det_polyResolventMatrix_pos [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    0 < (polyResolventMatrix M).det.eval γ := by
  have hne : ∀ t ∈ Set.Ico (0 : ℝ) 1, (polyResolventMatrix M).det.eval t ≠ 0 := fun t ht ↦ by
    rw [eval_det_polyResolventMatrix]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_smul_of_isStochasticMatrix hM ht.1 ht.2)).ne_zero
  have h0 : (polyResolventMatrix M).det.eval 0 = 1 := by
    rw [eval_det_polyResolventMatrix, zero_smul, sub_zero, Matrix.det_one]
  by_contra hle; push Not at hle
  have hlt : (polyResolventMatrix M).det.eval γ < 0 := lt_of_le_of_ne hle (hne γ ⟨hγ₀, hγ₁⟩)
  obtain ⟨t, ht_mem, ht_zero⟩ := intermediate_value_Icc' hγ₀
    (polyResolventMatrix M).det.continuous.continuousOn ⟨hlt.le, by linarith⟩
  exact hne t ⟨ht_mem.1, ht_mem.2.trans_lt hγ₁⟩ ht_zero

private noncomputable def polyResolventNum [DecidableEq S] (M : Matrix S S ℝ) (u : S → ℝ)
    (s : S) : ℝ[X] :=
  ∑ s', (polyResolventMatrix M).adjugate s s' * Polynomial.C (u s')

private lemma det_mul_inv_mulVec_eq_eval_polyResolventNum [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) (u : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    (polyResolventMatrix M).det.eval γ * (((1 - γ • M)⁻¹ *ᵥ u) s) =
      (polyResolventNum M u s).eval γ := by
  have hdet_unit := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_of_isStochasticMatrix hM hγ₀ hγ₁)
  have hadj_vec : (1 - γ • M).det • ((1 - γ • M)⁻¹ *ᵥ u) = (1 - γ • M).adjugate *ᵥ u := by
    calc
      (1 - γ • M).det • ((1 - γ • M)⁻¹ *ᵥ u) =
          (1 - γ • M)⁻¹ *ᵥ (((1 - γ • M).det • (1 : Matrix S S ℝ)) *ᵥ u) := by
        rw [Matrix.smul_mulVec, one_mulVec, mulVec_smul]
      _ = (1 - γ • M)⁻¹ *ᵥ (((1 - γ • M) * (1 - γ • M).adjugate) *ᵥ u) := by
        rw [Matrix.mul_adjugate]
      _ = (1 - γ • M).adjugate *ᵥ u := by
        rw [← mulVec_mulVec, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_unit, one_mulVec]
  have hs := congr_fun hadj_vec s
  rw [Pi.smul_apply, smul_eq_mul, ← eval_det_polyResolventMatrix] at hs
  rw [hs, polyResolventNum, ← Polynomial.coe_evalRingHom, map_sum]
  rw [show (1 - γ • M).adjugate =
      ((Polynomial.evalRingHom γ).mapMatrix) (polyResolventMatrix M).adjugate by
    rw [← mapMatrix_eval_polyResolventMatrix, RingHom.map_adjugate]]
  simp only [mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
    Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]

private lemma exists_rootFree_Ico_one (P : ℝ[X]) (hP : P ≠ 0) :
    ∃ γ₁ ∈ Set.Ico (0 : ℝ) 1, ∀ γ ∈ Set.Ico γ₁ 1, P.eval γ ≠ 0 := by
  classical
  let R : Finset ℝ := insert 0 (P.roots.toFinset.filter (· < 1))
  have hR_ne : R.Nonempty := Finset.insert_nonempty 0 _
  let m := R.max' hR_ne
  have hm0 : 0 ≤ m := Finset.le_max' R 0 (Finset.mem_insert_self 0 _)
  have hm1 : m < 1 := by
    rcases Finset.mem_insert.mp (Finset.max'_mem R hR_ne) with hm_eq | hflt
    · change m = 0 at hm_eq; linarith
    · exact (Finset.mem_filter.mp hflt).2
  refine ⟨(m + 1) / 2, ⟨by linarith, by linarith⟩, fun γ hγ hroot ↦ ?_⟩
  have hmem_R : γ ∈ R := Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hroot), hγ.2⟩)
  linarith [Finset.le_max' R γ hmem_R, hγ.1]

/-- **Blackwell's Pure Existence Theorem** (maximization): every finite-state, finite-action
state-dependent MDP with nonempty action sets admits a deterministic decision rule $d^*$ whose
pure policy $\delta_{d^*}$ is Blackwell optimal. -/
theorem exists_pure_isBlackwellOptimalPolicy [∀ s, Nonempty (A s)] {q : ∀ s, A s → S → ℝ}
    (hq : IsStateDepMDPKernel q) (r : ∀ s, A s → ℝ) :
    ∃ d : ∀ s, A s, IsBlackwellOptimalPolicy q r (stateDepPurePolicy d) := by
  classical
  let γSeq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hγSeq_mem : ∀ k : ℕ, γSeq k ∈ Set.Ico (0 : ℝ) 1 := fun k ↦ by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpos : 0 < 1 / ((k : ℝ) + 2) := by positivity
    have hle : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
    exact ⟨by linarith, by linarith⟩
  choose dSeq hdSeq using fun k : ℕ ↦
    exists_pure_discountedOptimal_stateDepMDP hq r (hγSeq_mem k).1 (hγSeq_mem k).2
  obtain ⟨dStar, hdStar_inf⟩ := Finite.exists_infinite_fiber dSeq
  have hInfSet : (dSeq ⁻¹' {dStar}).Infinite := Set.infinite_coe_iff.mp hdStar_inf
  have hpair : ∀ p : (∀ s, A s) × S, ∃ γ_p ∈ Set.Ico (0 : ℝ) 1, ∀ γ ∈ Set.Ico γ_p 1,
      stateDepDiscountedValue q r γ (stateDepPurePolicy p.1) p.2 ≤
        stateDepDiscountedValue q r γ (stateDepPurePolicy dStar) p.2 := by
    rintro ⟨d, s⟩
    let M₁ := stateDepMDPMatrix q (stateDepPurePolicy dStar)
    let r₁ := stateDepMDPReward r (stateDepPurePolicy dStar)
    let M₂ := stateDepMDPMatrix q (stateDepPurePolicy d)
    let r₂ := stateDepMDPReward r (stateDepPurePolicy d)
    have hM₁ := isStochasticMatrix_stateDepMDPMatrix hq (isStateDepPolicy_stateDepPurePolicy dStar)
    have hM₂ := isStochasticMatrix_stateDepMDPMatrix hq (isStateDepPolicy_stateDepPurePolicy d)
    let P : ℝ[X] := (polyResolventMatrix M₂).det * polyResolventNum M₁ r₁ s -
      (polyResolventMatrix M₁).det * polyResolventNum M₂ r₂ s
    have hP_ident : ∀ γ ∈ Set.Ico (0 : ℝ) 1,
        (polyResolventMatrix M₁).det.eval γ * (polyResolventMatrix M₂).det.eval γ *
          (stateDepDiscountedValue q r γ (stateDepPurePolicy dStar) s -
            stateDepDiscountedValue q r γ (stateDepPurePolicy d) s) =
          (1 - γ) * P.eval γ := fun γ hγ ↦ by
      have h1 := det_mul_inv_mulVec_eq_eval_polyResolventNum hM₁ r₁ hγ.1 hγ.2 s
      have h2 := det_mul_inv_mulVec_eq_eval_polyResolventNum hM₂ r₂ hγ.1 hγ.2 s
      simp only [stateDepDiscountedValue_apply, P, Polynomial.eval_sub, Polynomial.eval_mul]
      change (polyResolventMatrix M₁).det.eval γ * (polyResolventMatrix M₂).det.eval γ *
        ((1 - γ) * (((1 - γ • M₁)⁻¹ *ᵥ r₁) s) - (1 - γ) * (((1 - γ • M₂)⁻¹ *ᵥ r₂) s)) = _
      linear_combination (1 - γ) * (polyResolventMatrix M₂).det.eval γ * h1 -
        (1 - γ) * (polyResolventMatrix M₁).det.eval γ * h2
    by_cases hP : P = 0
    · refine ⟨0, ⟨le_rfl, zero_lt_one⟩, fun γ hγ ↦ ?_⟩
      have hid := hP_ident γ hγ; rw [hP, Polynomial.eval_zero, mul_zero] at hid
      have hprod_pos := mul_pos (eval_det_polyResolventMatrix_pos hM₁ hγ.1 hγ.2)
        (eval_det_polyResolventMatrix_pos hM₂ hγ.1 hγ.2)
      linarith [(mul_eq_zero.mp hid).resolve_left hprod_pos.ne']
    · obtain ⟨γ₁, hγ₁_mem, hγ₁_root⟩ := exists_rootFree_Ico_one P hP
      refine ⟨γ₁, hγ₁_mem, fun γ hγ ↦ ?_⟩
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / (1 - γ₁))
      obtain ⟨k, hk_mem, hk_gt⟩ := hInfSet.exists_gt K
      have hk_eq : dSeq k = dStar := hk_mem
      have hγk_Ico₁ : γSeq k ∈ Set.Ico γ₁ 1 := by
        refine ⟨?_, (hγSeq_mem k).2⟩
        have h1γ₁ : 0 < 1 - γ₁ := sub_pos.mpr hγ₁_mem.2
        have hk2_gt : 1 / (1 - γ₁) < (k : ℝ) + 2 := by linarith [Nat.cast_lt (α := ℝ).mpr hk_gt]
        have hinv_lt : 1 / ((k : ℝ) + 2) < 1 - γ₁ :=
          (div_lt_iff₀ (by positivity)).mpr
            ((div_lt_iff₀ h1γ₁).mp hk2_gt |>.trans_eq (mul_comm _ _))
        dsimp only [γSeq]; linarith
      have hval_k : stateDepDiscountedValue q r (γSeq k) (stateDepPurePolicy d) s ≤
          stateDepDiscountedValue q r (γSeq k) (stateDepPurePolicy dStar) s :=
        hk_eq ▸ hdSeq k (stateDepPurePolicy d) (isStateDepPolicy_stateDepPurePolicy d) s
      have hP_pos_k : 0 < P.eval (γSeq k) := by
        have hid_k := hP_ident (γSeq k) (hγSeq_mem k)
        have hprod_pos := mul_pos
          (eval_det_polyResolventMatrix_pos hM₁ (hγSeq_mem k).1 (hγSeq_mem k).2)
          (eval_det_polyResolventMatrix_pos hM₂ (hγSeq_mem k).1 (hγSeq_mem k).2)
        have hnonneg : 0 ≤ P.eval (γSeq k) := nonneg_of_mul_nonneg_right
          (hid_k ▸ mul_nonneg hprod_pos.le (sub_nonneg.mpr hval_k))
          (sub_pos.mpr (hγSeq_mem k).2)
        exact lt_of_le_of_ne hnonneg (hγ₁_root (γSeq k) hγk_Ico₁).symm
      have hP_nonneg_γ : 0 ≤ P.eval γ := by
        by_contra hlt; push Not at hlt
        rcases le_total γ (γSeq k) with hle | hge
        · obtain ⟨t, ht_mem, ht_zero⟩ :=
            intermediate_value_Icc hle P.continuous.continuousOn ⟨hlt.le, hP_pos_k.le⟩
          exact hγ₁_root t ⟨hγ.1.trans ht_mem.1, ht_mem.2.trans_lt hγk_Ico₁.2⟩ ht_zero
        · obtain ⟨t, ht_mem, ht_zero⟩ :=
            intermediate_value_Icc' hge P.continuous.continuousOn ⟨hlt.le, hP_pos_k.le⟩
          exact hγ₁_root t ⟨hγk_Ico₁.1.trans ht_mem.1, ht_mem.2.trans_lt hγ.2⟩ ht_zero
      have hγ_Ico0 : γ ∈ Set.Ico (0 : ℝ) 1 := ⟨hγ₁_mem.1.trans hγ.1, hγ.2⟩
      have hprod_pos := mul_pos (eval_det_polyResolventMatrix_pos hM₁ hγ_Ico0.1 hγ_Ico0.2)
        (eval_det_polyResolventMatrix_pos hM₂ hγ_Ico0.1 hγ_Ico0.2)
      have hdiff_nonneg : 0 ≤ stateDepDiscountedValue q r γ (stateDepPurePolicy dStar) s -
          stateDepDiscountedValue q r γ (stateDepPurePolicy d) s :=
        nonneg_of_mul_nonneg_right
          ((hP_ident γ hγ_Ico0).symm ▸ mul_nonneg (sub_nonneg.mpr hγ.2.le) hP_nonneg_γ) hprod_pos
      linarith
  choose γMap hγMap_mem hγMap_le using hpair
  let Γ : Finset ℝ := insert 0 (Finset.univ.image γMap)
  have hΓ_ne : Γ.Nonempty := Finset.insert_nonempty 0 _
  let γ₀ := Γ.max' hΓ_ne
  have hγ₀_mem : γ₀ ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨Finset.le_max' Γ 0 (Finset.mem_insert_self 0 _), ?_⟩
    rcases Finset.mem_insert.mp (Finset.max'_mem Γ hΓ_ne) with h0_eq | himg
    · change γ₀ = 0 at h0_eq; linarith
    · obtain ⟨p, _, hp_eq⟩ := Finset.mem_image.mp himg
      change γMap p = γ₀ at hp_eq; exact hp_eq ▸ (hγMap_mem p).2
  refine ⟨dStar, isStateDepPolicy_stateDepPurePolicy dStar, γ₀, hγ₀_mem, fun γ hγ f' hf' s ↦ ?_⟩
  obtain ⟨d_γ, hd_γ⟩ := exists_pure_discountedOptimal_stateDepMDP hq r (hγ₀_mem.1.trans hγ.1) hγ.2
  have hγ_ge_p : γMap (d_γ, s) ≤ γ :=
    (Finset.le_max' Γ (γMap (d_γ, s))
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem γMap (mem_univ (d_γ, s))))).trans hγ.1
  exact (hd_γ f' hf' s).trans (hγMap_le (d_γ, s) γ ⟨hγ_ge_p, hγ.2⟩)

/-- **Blackwell's Pure Existence Theorem** (minimization): every finite-state, finite-action
state-dependent MDP with nonempty action sets admits a deterministic decision rule $d^*$ whose
pure policy $\delta_{d^*}$ is Blackwell minimizing optimal. -/
theorem exists_pure_isBlackwellMinOptimalPolicy [∀ s, Nonempty (A s)] {q : ∀ s, A s → S → ℝ}
    (hq : IsStateDepMDPKernel q) (r : ∀ s, A s → ℝ) :
    ∃ d : ∀ s, A s, IsBlackwellMinOptimalPolicy q r (stateDepPurePolicy d) :=
  exists_pure_isBlackwellOptimalPolicy hq (fun s a ↦ -r s a)

/-- Any Blackwell optimal policy achieves maximal Cesàro limiting-average gain $Q_f^* r_f$ over
all stationary policies $f'$ at every initial state $s \in S$. -/
theorem cesaroGain_le_of_isBlackwellOptimalPolicy [DecidableEq S] {q : ∀ s, A s → S → ℝ}
    (hq : IsStateDepMDPKernel q) {r : ∀ s, A s → ℝ} {f : ∀ s, A s → ℝ}
    (hf : IsBlackwellOptimalPolicy q r f) {f' : ∀ s, A s → ℝ} (hf' : IsStateDepPolicy f')
    (s : S) :
    (cesaroLimitMatrix (stateDepMDPMatrix q f') *ᵥ stateDepMDPReward r f') s ≤
      (cesaroLimitMatrix (stateDepMDPMatrix q f) *ᵥ stateDepMDPReward r f) s := by
  obtain ⟨hf_pol, γ₀, hγ₀_mem, hopt⟩ := hf
  exact le_of_tendsto_of_tendsto
    ((tendsto_pi_nhds.mp (tendsto_stateDepDiscountedValue_cesaro hq r hf')) s)
    ((tendsto_pi_nhds.mp (tendsto_stateDepDiscountedValue_cesaro hq r hf_pol)) s)
    (Filter.eventually_of_mem (Ico_mem_nhdsLT hγ₀_mem.2) fun γ hγ ↦ hopt γ hγ f' hf' s)

/-- Any Blackwell minimizing optimal policy achieves minimal Cesàro limiting-average cost
$Q_f^* r_f$ over all stationary policies $f'$ at every initial state $s \in S$. -/
theorem cesaroGain_ge_of_isBlackwellMinOptimalPolicy [DecidableEq S] {q : ∀ s, A s → S → ℝ}
    (hq : IsStateDepMDPKernel q) {r : ∀ s, A s → ℝ} {f : ∀ s, A s → ℝ}
    (hf : IsBlackwellMinOptimalPolicy q r f) {f' : ∀ s, A s → ℝ} (hf' : IsStateDepPolicy f')
    (s : S) :
    (cesaroLimitMatrix (stateDepMDPMatrix q f) *ᵥ stateDepMDPReward r f) s ≤
      (cesaroLimitMatrix (stateDepMDPMatrix q f') *ᵥ stateDepMDPReward r f') s := by
  have h := cesaroGain_le_of_isBlackwellOptimalPolicy hq hf hf' s
  simpa only [stateDepMDPReward_neg, mulVec_neg, Pi.neg_apply, neg_le_neg_iff] using h

private lemma bellman_ineq_of_discountedOptimal {q : ∀ s, A s → S → ℝ}
    (hq : IsStateDepMDPKernel q) {r : ∀ s, A s → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {f : ∀ s, A s → ℝ} (hf : IsStateDepPolicy f)
    (hopt : ∀ f', IsStateDepPolicy f' → ∀ s,
      stateDepDiscountedValue q r γ f' s ≤ stateDepDiscountedValue q r γ f s)
    (s₀ : S) (a₀ : A s₀) :
    (1 - γ) * r s₀ a₀ + γ * ∑ s', q s₀ a₀ s' * stateDepDiscountedValue q r γ f s' ≤
      stateDepDiscountedValue q r γ f s₀ := by
  classical
  by_contra hlt; push Not at hlt
  let f' := singleStateDevPolicy f s₀ a₀
  have hf' : IsStateDepPolicy f' := isStateDepPolicy_singleStateDevPolicy hf s₀ a₀
  let Vf := stateDepDiscountedValue q r γ f
  let Vf' := stateDepDiscountedValue q r γ f'
  let Δ : S → ℝ := (1 - γ) • stateDepMDPReward r f' + γ • (stateDepMDPMatrix q f' *ᵥ Vf) - Vf
  have hΔ_s₀ : Δ s₀ = (1 - γ) * r s₀ a₀ + γ * ∑ s', q s₀ a₀ s' * Vf s' - Vf s₀ := by
    have hrew : stateDepMDPReward r f' s₀ = r s₀ a₀ := by
      simp [f', singleStateDevPolicy, stateDepMDPReward_apply]
    have hmat : ∀ s', stateDepMDPMatrix q f' s₀ s' = q s₀ a₀ s' := fun s' ↦ by
      simp [f', singleStateDevPolicy, stateDepMDPMatrix_apply]
    simp only [Δ, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      hrew, hmat]
  have hΔ_nonneg : ∀ s, 0 ≤ Δ s := fun s ↦ by
    by_cases hs : s = s₀
    · rw [hs, hΔ_s₀]; linarith
    · have hf'_eq : f' s = f s := by ext a; simp [f', singleStateDevPolicy, hs]
      have hrew : stateDepMDPReward r f' s = stateDepMDPReward r f s := by
        simp [stateDepMDPReward_apply, hf'_eq]
      have hmat : ∀ s', stateDepMDPMatrix q f' s s' = stateDepMDPMatrix q f s s' := fun s' ↦ by
        simp [stateDepMDPMatrix_apply, hf'_eq]
      have hbell := stateDepDiscountedValue_bellman_eq hq r hγ₀ hγ₁ hf s
      simp only [Δ, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
        hrew, hmat, Vf]; linarith
  have hdiff : Vf' - Vf = (1 - γ • stateDepMDPMatrix q f')⁻¹ *ᵥ Δ :=
    stateDepDiscountedValue_sub_vec_eq hq r hγ₀ hγ₁ hf' Vf
  have hM' := isStochasticMatrix_stateDepMDPMatrix hq hf'
  have hge : ∀ s, Vf s ≤ Vf' s := fun s ↦ by
    have h0 := one_sub_smul_inv_mulVec_nonneg hM' hγ₀ hγ₁ hΔ_nonneg s
    rw [← hdiff, Pi.sub_apply] at h0; linarith
  have heq : Vf' = Vf := funext fun s ↦ le_antisymm (hopt f' hf' s) (hge s)
  have hdet' := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_of_isStochasticMatrix hM' hγ₀ hγ₁)
  have hΔ_zero : Δ = 0 := by
    calc
      Δ = (1 - γ • stateDepMDPMatrix q f') *ᵥ ((1 - γ • stateDepMDPMatrix q f')⁻¹ *ᵥ Δ) := by
        rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet', one_mulVec]
      _ = (1 - γ • stateDepMDPMatrix q f') *ᵥ (Vf' - Vf) := by rw [hdiff]
      _ = 0 := by rw [heq, sub_self, mulVec_zero]
  have hs₀_zero : Δ s₀ = 0 := congr_fun hΔ_zero s₀
  linarith [hΔ_s₀]

/-- **Multichain Gain–Bias Optimality Inequalities** (maximization): if $f$ is Blackwell optimal,
its Cesàro gain $\varphi = Q_f^* r_f$ and Kemeny–Snell deviation bias $h = H(Q_f) r_f$ satisfy
$\sum_{s'} q(s, a, s') \varphi(s') \le \varphi(s)$ for all $(s, a)$, and
$r(s, a) + \sum_{s'} q(s, a, s') h(s') \le \varphi(s) + h(s)$ whenever
$\sum_{s'} q(s, a, s') \varphi(s') = \varphi(s)$. -/
theorem gain_bias_bellman_of_isBlackwellOptimalPolicy [DecidableEq S] {q : ∀ s, A s → S → ℝ}
    (hq : IsStateDepMDPKernel q) {r : ∀ s, A s → ℝ} {f : ∀ s, A s → ℝ}
    (hf : IsBlackwellOptimalPolicy q r f) (s : S) (a : A s) :
    let Q := stateDepMDPMatrix q f
    let rf := stateDepMDPReward r f
    let φ := cesaroLimitMatrix Q *ᵥ rf
    let h := deviationMatrix Q *ᵥ rf
    (∑ s', q s a s' * φ s' ≤ φ s) ∧
      (∑ s', q s a s' * φ s' = φ s → r s a + ∑ s', q s a s' * h s' ≤ φ s + h s) := by
  intro Q rf φ h
  obtain ⟨hf_pol, γ₀, hγ₀_mem, hopt⟩ := hf
  have hQ : IsStochasticMatrix Q := isStochasticMatrix_stateDepMDPMatrix hq hf_pol
  have hbell_ev : ∀ γ ∈ Set.Ico γ₀ 1,
      (1 - γ) * r s a + γ * ∑ s', q s a s' * stateDepDiscountedValue q r γ f s' ≤
        stateDepDiscountedValue q r γ f s := fun γ hγ ↦
    bellman_ineq_of_discountedOptimal hq (hγ₀_mem.1.trans hγ.1) hγ.2 hf_pol (hopt γ hγ) s a
  have htend_V : Tendsto (fun γ : ℝ ↦ stateDepDiscountedValue q r γ f) (𝓝[<] 1) (𝓝 φ) :=
    tendsto_stateDepDiscountedValue_cesaro hq r hf_pol
  have hcont_id : Tendsto (fun γ : ℝ ↦ γ) (𝓝[<] 1) (𝓝 1) :=
    continuous_id.tendsto 1 |>.mono_left nhdsWithin_le_nhds
  have hcont_sub : Tendsto (fun γ : ℝ ↦ 1 - γ) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous (fun γ : ℝ ↦ 1 - γ) := continuous_const.sub continuous_id
    simpa only [sub_self] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hgain : ∑ s', q s a s' * φ s' ≤ φ s := by
    have htend_lhs : Tendsto
        (fun γ : ℝ ↦ (1 - γ) * r s a + γ * ∑ s', q s a s' * stateDepDiscountedValue q r γ f s')
        (𝓝[<] 1) (𝓝 (∑ s', q s a s' * φ s')) := by
      have hsum : Tendsto
          (fun γ : ℝ ↦ ∑ s', q s a s' * stateDepDiscountedValue q r γ f s')
          (𝓝[<] 1) (𝓝 (∑ s', q s a s' * φ s')) :=
        tendsto_finsetSum _ fun s' _ ↦ ((tendsto_pi_nhds.mp htend_V) s').const_mul (q s a s')
      simpa only [zero_mul, zero_add, one_mul] using
        (hcont_sub.mul_const (r s a)).add (hcont_id.mul hsum)
    exact le_of_tendsto_of_tendsto htend_lhs ((tendsto_pi_nhds.mp htend_V) s)
      (Filter.eventually_of_mem (Ico_mem_nhdsLT hγ₀_mem.2) hbell_ev)
  refine ⟨hgain, fun hφ_eq ↦ ?_⟩
  let W : ℝ → S → ℝ := fun γ ↦ (1 - γ • Q)⁻¹ *ᵥ rf - (1 - γ)⁻¹ • φ
  have htend_W : Tendsto W (𝓝[<] 1) (𝓝 h) := tendsto_resolvent_sub_cesaro_mulVec hQ rf
  have hW_ineq : ∀ γ ∈ Set.Ico γ₀ 1,
      r s a + γ * ∑ s', q s a s' * W γ s' ≤ φ s + W γ s := fun γ hγ ↦ by
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2
    have hbell := hbell_ev γ hγ
    simp only [stateDepDiscountedValue_apply] at hbell
    change (1 - γ) * r s a + γ * ∑ s', q s a s' * ((1 - γ) * (((1 - γ • Q)⁻¹ *ᵥ rf) s')) ≤
      (1 - γ) * (((1 - γ • Q)⁻¹ *ᵥ rf) s) at hbell
    have hU : ∀ t : S, ((1 - γ • Q)⁻¹ *ᵥ rf) t = (1 - γ)⁻¹ * φ t + W γ t := fun t ↦ by simp [W]
    have hunnorm : r s a + γ * ∑ s', q s a s' * (((1 - γ • Q)⁻¹ *ᵥ rf) s') ≤
        ((1 - γ • Q)⁻¹ *ᵥ rf) s := by
      refine le_of_mul_le_mul_left ?_ h1γ
      have hsum_eq : γ * ∑ s', q s a s' * ((1 - γ) * (((1 - γ • Q)⁻¹ *ᵥ rf) s')) =
          (1 - γ) * (γ * ∑ s', q s a s' * (((1 - γ • Q)⁻¹ *ᵥ rf) s')) := by
        simp_rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      linarith
    simp_rw [hU, mul_add, sum_add_distrib] at hunnorm
    have hφ_term : ∑ s', q s a s' * ((1 - γ)⁻¹ * φ s') = (1 - γ)⁻¹ * φ s := by
      rw [← hφ_eq, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [hφ_term] at hunnorm
    have hcancel : (1 - γ)⁻¹ * φ s - γ * ((1 - γ)⁻¹ * φ s) = φ s := by
      calc
        (1 - γ)⁻¹ * φ s - γ * ((1 - γ)⁻¹ * φ s) = ((1 - γ) * (1 - γ)⁻¹) * φ s := by ring
        _ = φ s := by rw [mul_inv_cancel₀ h1γ.ne', one_mul]
    linarith
  have htend_lhs : Tendsto (fun γ : ℝ ↦ r s a + γ * ∑ s', q s a s' * W γ s') (𝓝[<] 1)
      (𝓝 (r s a + ∑ s', q s a s' * h s')) := by
    have hsum : Tendsto (fun γ : ℝ ↦ ∑ s', q s a s' * W γ s') (𝓝[<] 1)
        (𝓝 (∑ s', q s a s' * h s')) :=
      tendsto_finsetSum _ fun s' _ ↦ ((tendsto_pi_nhds.mp htend_W) s').const_mul (q s a s')
    simpa only [one_mul] using tendsto_const_nhds.add (hcont_id.mul hsum)
  exact le_of_tendsto_of_tendsto htend_lhs (tendsto_const_nhds.add ((tendsto_pi_nhds.mp htend_W) s))
    (Filter.eventually_of_mem (Ico_mem_nhdsLT hγ₀_mem.2) hW_ineq)

/-- **Multichain Gain–Bias Optimality Inequalities** (minimization): if $f$ is Blackwell minimizing
optimal, its Cesàro cost $\varphi = Q_f^* r_f$ and Kemeny–Snell deviation bias $h = H(Q_f) r_f$
satisfy $\varphi(s) \le \sum_{s'} q(s, a, s') \varphi(s')$ for all $(s, a)$, and
$\varphi(s) + h(s) \le r(s, a) + \sum_{s'} q(s, a, s') h(s')$ whenever
$\sum_{s'} q(s, a, s') \varphi(s') = \varphi(s)$. -/
theorem gain_bias_bellman_of_isBlackwellMinOptimalPolicy [DecidableEq S] {q : ∀ s, A s → S → ℝ}
    (hq : IsStateDepMDPKernel q) {r : ∀ s, A s → ℝ} {f : ∀ s, A s → ℝ}
    (hf : IsBlackwellMinOptimalPolicy q r f) (s : S) (a : A s) :
    let Q := stateDepMDPMatrix q f
    let rf := stateDepMDPReward r f
    let φ := cesaroLimitMatrix Q *ᵥ rf
    let h := deviationMatrix Q *ᵥ rf
    (φ s ≤ ∑ s', q s a s' * φ s') ∧
      (∑ s', q s a s' * φ s' = φ s → φ s + h s ≤ r s a + ∑ s', q s a s' * h s') := by
  intro Q rf φ h
  have hmax := gain_bias_bellman_of_isBlackwellOptimalPolicy hq hf s a
  dsimp only at hmax
  simp only [stateDepMDPReward_neg, mulVec_neg, Pi.neg_apply, mul_neg, sum_neg_distrib] at hmax
  exact ⟨by linarith [hmax.1], fun hφ_eq ↦ by linarith [hmax.2 (neg_inj.mpr hφ_eq)]⟩

end BlackwellOptimality

section ModifiedBias

open Finset

variable {S : Type*} [Fintype S] {A : S → Type*} [∀ s, Finite (A s)]

/-- **Modified Bias Potential Compression** (maximization): from any vectors $\varphi, h \in
\mathbb{R}^S$ satisfying the nested multichain gain–bias maximization inequalities, adding a
sufficiently large positive multiple $w = h + M \varphi$ compresses both conditions into the single
inequality $r(s, a) + \sum_{s'} q(s, a, s') w(s') - w(s) \le \varphi(s)$, while preserving equality
wherever both gain and bias equalities hold. -/
theorem exists_modified_bias_le_of_gain_bias (q : ∀ s, A s → S → ℝ) (r : ∀ s, A s → ℝ)
    {φ h : S → ℝ} (hφ : ∀ s (a : A s), ∑ s', q s a s' * φ s' ≤ φ s)
    (hh : ∀ s (a : A s), ∑ s', q s a s' * φ s' = φ s →
      r s a + ∑ s', q s a s' * h s' ≤ φ s + h s) :
    ∃ w : S → ℝ,
      (∀ s (a : A s), r s a + ∑ s', q s a s' * w s' - w s ≤ φ s) ∧
      (∀ s (a : A s), ∑ s', q s a s' * φ s' = φ s →
        r s a + ∑ s', q s a s' * h s' = φ s + h s →
        r s a + ∑ s', q s a s' * w s' - w s = φ s) := by
  classical
  let instFin : Fintype (Σ s : S, A s) := Fintype.ofFinite (Σ s : S, A s)
  let gap : (Σ s : S, A s) → ℝ := fun p ↦ φ p.1 - ∑ s', q p.1 p.2 s' * φ s'
  let viol : (Σ s : S, A s) → ℝ := fun p ↦
    (r p.1 p.2 + ∑ s', q p.1 p.2 s' * h s' - h p.1) - φ p.1
  let B : Finset (Σ s : S, A s) := (@Finset.univ _ instFin).filter fun p ↦ 0 < gap p
  let Γ : Finset ℝ := insert 1 (B.image fun p ↦ viol p / gap p)
  let M : ℝ := Γ.max' (Finset.insert_nonempty 1 _)
  have hexpand : ∀ s (a : A s), r s a + ∑ s', q s a s' * (h s' + M * φ s') - (h s + M * φ s) =
      (r s a + ∑ s', q s a s' * h s' - h s) - M * gap ⟨s, a⟩ := fun s a ↦ by
    dsimp only [gap]; simp_rw [mul_add, sum_add_distrib]
    have hMsum : ∑ s', q s a s' * (M * φ s') = M * ∑ s', q s a s' * φ s' := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [hMsum]; ring
  refine ⟨fun s ↦ h s + M * φ s, fun s a ↦ ?_, fun s a hφ_eq hh_eq ↦ ?_⟩
  · rw [hexpand s a]
    by_cases hgap_zero : gap ⟨s, a⟩ = 0
    · have hφ_eq : ∑ s', q s a s' * φ s' = φ s := by dsimp only [gap] at hgap_zero; linarith
      rw [hgap_zero, mul_zero, sub_zero]; linarith [hh s a hφ_eq]
    · have hgap_pos : 0 < gap ⟨s, a⟩ :=
        lt_of_le_of_ne (sub_nonneg.mpr (hφ s a)) (Ne.symm hgap_zero)
      have hp_mem : (⟨s, a⟩ : Σ t : S, A t) ∈ B :=
        Finset.mem_filter.mpr ⟨@Finset.mem_univ _ instFin _, hgap_pos⟩
      have hdiv_le : viol ⟨s, a⟩ / gap ⟨s, a⟩ ≤ M :=
        Finset.le_max' Γ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp_mem))
      have hviol_le : viol ⟨s, a⟩ ≤ M * gap ⟨s, a⟩ := (div_le_iff₀ hgap_pos).mp hdiv_le
      dsimp only [viol] at hviol_le; linarith
  · rw [hexpand s a]
    have hgap0 : gap ⟨s, a⟩ = 0 := by dsimp only [gap]; linarith
    rw [hgap0, mul_zero, sub_zero]; linarith

/-- **Modified Bias Potential Compression** (minimization): from any vectors $\varphi, h \in
\mathbb{R}^S$ satisfying the nested multichain gain–bias minimization inequalities, there exists a
modified bias vector $w \in \mathbb{R}^S$ satisfying $\varphi(s) \le r(s, a) +
\sum_{s'} q(s, a, s') w(s') - w(s)$ everywhere and preserving equality wherever both gain and bias
equalities hold. -/
theorem exists_modified_bias_ge_of_gain_bias (q : ∀ s, A s → S → ℝ) (r : ∀ s, A s → ℝ)
    {φ h : S → ℝ} (hφ : ∀ s (a : A s), φ s ≤ ∑ s', q s a s' * φ s')
    (hh : ∀ s (a : A s), ∑ s', q s a s' * φ s' = φ s →
      φ s + h s ≤ r s a + ∑ s', q s a s' * h s') :
    ∃ w : S → ℝ,
      (∀ s (a : A s), φ s ≤ r s a + ∑ s', q s a s' * w s' - w s) ∧
      (∀ s (a : A s), ∑ s', q s a s' * φ s' = φ s →
        r s a + ∑ s', q s a s' * h s' = φ s + h s →
        r s a + ∑ s', q s a s' * w s' - w s = φ s) := by
  have hφ' : ∀ s (a : A s), ∑ s', q s a s' * (-φ s') ≤ -φ s := fun s a ↦ by
    simp_rw [mul_neg, sum_neg_distrib, neg_le_neg_iff]; exact hφ s a
  have hh' : ∀ s (a : A s), ∑ s', q s a s' * (-φ s') = -φ s →
      -r s a + ∑ s', q s a s' * (-h s') ≤ -φ s + -h s := fun s a heq ↦ by
    simp_rw [mul_neg, sum_neg_distrib, neg_inj] at heq
    simp_rw [mul_neg, sum_neg_distrib]; linarith [hh s a heq]
  obtain ⟨w', hw'_le, hw'_eq⟩ :=
    exists_modified_bias_le_of_gain_bias q (fun s a ↦ -r s a) hφ' hh'
  refine ⟨fun s ↦ -w' s, fun s a ↦ ?_, fun s a hφ_eq hh_eq ↦ ?_⟩
  · have hle := hw'_le s a; simp_rw [mul_neg, sum_neg_distrib]; linarith
  · have heq' := hw'_eq s a (by simp_rw [mul_neg, sum_neg_distrib, hφ_eq])
      (by simp_rw [mul_neg, sum_neg_distrib]; linarith)
    simp_rw [mul_neg, sum_neg_distrib]; linarith

end ModifiedBias

section SeparationWitness

open Finset Matrix

/-- Strictness of Blackwell optimality over Cesàro gain optimality: on `S = Bool` with `A _ = Bool`
where state `false` transitions immediately to absorbing `true` under both actions (`r false true =
1` and `0` otherwise), the pure policy choosing `false` achieves optimal Cesàro gain `0` everywhere
yet is not Blackwell optimal. -/
theorem exists_gainOptimal_not_isBlackwellOptimalPolicy :
    ∃ (q : Bool → Bool → Bool → ℝ) (r : Bool → Bool → ℝ) (d : Bool → Bool),
      IsStateDepMDPKernel q ∧
        (∀ f', IsStateDepPolicy f' → ∀ s,
          (cesaroLimitMatrix (stateDepMDPMatrix q f') *ᵥ stateDepMDPReward r f') s ≤
            (cesaroLimitMatrix (stateDepMDPMatrix q (stateDepPurePolicy d)) *ᵥ
              stateDepMDPReward r (stateDepPurePolicy d)) s) ∧
        ¬ IsBlackwellOptimalPolicy q r (stateDepPurePolicy d) := by
  let q : Bool → Bool → Bool → ℝ := fun _ _ s' ↦ if s' then 1 else 0
  let r : Bool → Bool → ℝ := fun s a ↦ if !s && a then 1 else 0
  let d₀ : Bool → Bool := fun _ ↦ false
  let d₁ : Bool → Bool := fun _ ↦ true
  let Q₀ : Matrix Bool Bool ℝ := Matrix.of fun _ s' ↦ if s' then 1 else 0
  have hq : IsStateDepMDPKernel q :=
    isStateDepMDPKernel_iff.mpr fun _ _ ↦ ⟨fun s' ↦ by cases s' <;> norm_num [q], by simp [q]⟩
  have hmat_eq : ∀ f : Bool → Bool → ℝ, IsStateDepPolicy f → stateDepMDPMatrix q f = Q₀ :=
    fun f hf ↦ by
      ext s s'
      simp only [stateDepMDPMatrix_apply, q, Q₀, Matrix.of_apply, ← sum_mul, hf.sum_eq_one s,
        one_mul]
  have hQ₀_stoch : IsStochasticMatrix Q₀ :=
    hmat_eq _ (isStateDepPolicy_stateDepPurePolicy d₀) ▸
      isStochasticMatrix_stateDepMDPMatrix hq (isStateDepPolicy_stateDepPurePolicy d₀)
  have hQ₀_lim_false : ∀ s : Bool, cesaroLimitMatrix Q₀ s false = 0 := fun s ↦ by
    have hmul := congr_arg (fun M ↦ M s false) (cesaroLimitMatrix_mul hQ₀_stoch)
    simpa [Matrix.mul_apply, Q₀] using hmul.symm
  have hgain_zero : ∀ f : Bool → Bool → ℝ, IsStateDepPolicy f →
      cesaroLimitMatrix (stateDepMDPMatrix q f) *ᵥ stateDepMDPReward r f = 0 := fun f hf ↦ by
    ext s; rw [hmat_eq f hf]
    have hrew_true : stateDepMDPReward r f true = 0 := by simp [stateDepMDPReward_apply, r]
    simp only [mulVec, dotProduct, Fintype.sum_bool, hQ₀_lim_false s, hrew_true, mul_zero,
      zero_mul, add_zero, Pi.zero_apply]
  refine ⟨q, r, d₀, hq, fun f' hf' s ↦ ?_, fun hbw ↦ ?_⟩
  · rw [hgain_zero f' hf', hgain_zero _ (isStateDepPolicy_stateDepPurePolicy d₀)]
  · obtain ⟨_, γ₀, hγ₀_mem, hopt⟩ := hbw
    have hle := hopt γ₀ ⟨le_rfl, hγ₀_mem.2⟩ (stateDepPurePolicy d₁)
      (isStateDepPolicy_stateDepPurePolicy d₁) false
    have hrew₀ : stateDepMDPReward r (stateDepPurePolicy d₀) = 0 := by
      ext s; cases s <;> simp [d₀, r]
    have hval₀ : stateDepDiscountedValue q r γ₀ (stateDepPurePolicy d₀) false = 0 := by
      simp [stateDepDiscountedValue_apply, hrew₀]
    have hrew₁_t : stateDepMDPReward r (stateDepPurePolicy d₁) true = 0 := by simp [d₁, r]
    have hrew₁_f : stateDepMDPReward r (stateDepPurePolicy d₁) false = 1 := by simp [d₁, r]
    have hmat₁ : stateDepMDPMatrix q (stateDepPurePolicy d₁) = Q₀ :=
      hmat_eq _ (isStateDepPolicy_stateDepPurePolicy d₁)
    have hbell_t := stateDepDiscountedValue_bellman_eq hq r hγ₀_mem.1 hγ₀_mem.2
      (isStateDepPolicy_stateDepPurePolicy d₁) true
    rw [hrew₁_t, hmat₁] at hbell_t
    simp only [Fintype.sum_bool, Q₀, Matrix.of_apply, ↓reduceIte, Bool.false_eq_true, mul_zero,
      one_mul, zero_mul, add_zero, zero_add] at hbell_t
    have hval₁_t : stateDepDiscountedValue q r γ₀ (stateDepPurePolicy d₁) true = 0 :=
      (mul_eq_zero.mp (show (1 - γ₀) *
          stateDepDiscountedValue q r γ₀ (stateDepPurePolicy d₁) true = 0 by linarith)).resolve_left
        (sub_pos.mpr hγ₀_mem.2).ne'
    have hbell_f := stateDepDiscountedValue_bellman_eq hq r hγ₀_mem.1 hγ₀_mem.2
      (isStateDepPolicy_stateDepPurePolicy d₁) false
    rw [hrew₁_f, hmat₁] at hbell_f
    simp only [Fintype.sum_bool, Q₀, Matrix.of_apply, ↓reduceIte, Bool.false_eq_true, hval₁_t,
      mul_one, mul_zero, zero_mul, add_zero] at hbell_f
    linarith [hγ₀_mem.2]

end SeparationWitness

/-! ### 3. Perfect-information zero-sum games and Raghavan–Syed termination conjecture -/

section PerfectInfoPartitionDefs

/-- Subsets $S_1, S_2 \subseteq S$ form a perfect-information partition for state-dependent action
families $(A_s)_{s \in S}$ and $(B_s)_{s \in S}$ if $S = S_1 \sqcup S_2$, $B_s$ is a subsingleton
on $S_1$ (Player $1$ controls $S_1$), and $A_s$ is a subsingleton on $S_2$ (Player $2$ controls
$S_2$). -/
def IsPerfectInfoPartition {S : Type*} (A B : S → Type*) (S₁ S₂ : Set S) : Prop :=
  S₁ ∪ S₂ = Set.univ ∧ Disjoint S₁ S₂ ∧
    (∀ s ∈ S₁, Subsingleton (B s)) ∧ (∀ s ∈ S₂, Subsingleton (A s))

lemma isPerfectInfoPartition_def {S : Type*} (A B : S → Type*) (S₁ S₂ : Set S) :
    IsPerfectInfoPartition A B S₁ S₂ =
      (S₁ ∪ S₂ = Set.univ ∧ Disjoint S₁ S₂ ∧
        (∀ s ∈ S₁, Subsingleton (B s)) ∧ (∀ s ∈ S₂, Subsingleton (A s))) := rfl

@[simp, grind =]
lemma isPerfectInfoPartition_iff {S : Type*} {A B : S → Type*} {S₁ S₂ : Set S} :
    IsPerfectInfoPartition A B S₁ S₂ ↔
      S₁ ∪ S₂ = Set.univ ∧ Disjoint S₁ S₂ ∧
        (∀ s ∈ S₁, Subsingleton (B s)) ∧ (∀ s ∈ S₂, Subsingleton (A s)) := Iff.rfl

end PerfectInfoPartitionDefs

section PerfectInfoGame

open Finset Matrix

variable {S : Type*} [Fintype S] {A B : S → Type*} [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]

/-- Pure policy profile $(f, g)$ is a mutual Blackwell best response in a two-player zero-sum
Markov game $(q, r)$ if $\delta_f$ is Blackwell maximizing optimal against $g$ and $\delta_g$ is
Blackwell minimizing optimal against $f$. -/
def IsMutualBlackwellBestResponse (q : ∀ s, A s → B s → S → ℝ) (r : ∀ s, A s → B s → ℝ)
    (f : ∀ s, A s) (g : ∀ s, B s) : Prop :=
  IsBlackwellOptimalPolicy (fun s a ↦ q s a (g s)) (fun s a ↦ r s a (g s))
      (stateDepPurePolicy f) ∧
    IsBlackwellMinOptimalPolicy (fun s b ↦ q s (f s) b) (fun s b ↦ r s (f s) b)
      (stateDepPurePolicy g)

lemma isMutualBlackwellBestResponse_def (q : ∀ s, A s → B s → S → ℝ) (r : ∀ s, A s → B s → ℝ)
    (f : ∀ s, A s) (g : ∀ s, B s) :
    IsMutualBlackwellBestResponse q r f g =
      (IsBlackwellOptimalPolicy (fun s a ↦ q s a (g s)) (fun s a ↦ r s a (g s))
          (stateDepPurePolicy f) ∧
        IsBlackwellMinOptimalPolicy (fun s b ↦ q s (f s) b) (fun s b ↦ r s (f s) b)
          (stateDepPurePolicy g)) := rfl

@[simp, grind =]
lemma isMutualBlackwellBestResponse_iff {q : ∀ s, A s → B s → S → ℝ} {r : ∀ s, A s → B s → ℝ}
    {f : ∀ s, A s} {g : ∀ s, B s} :
    IsMutualBlackwellBestResponse q r f g ↔
      IsBlackwellOptimalPolicy (fun s a ↦ q s a (g s)) (fun s a ↦ r s a (g s))
          (stateDepPurePolicy f) ∧
        IsBlackwellMinOptimalPolicy (fun s b ↦ q s (f s) b) (fun s b ↦ r s (f s) b)
          (stateDepPurePolicy g) := Iff.rfl

/-- At any mutual pure Blackwell best-response profile $(f, g)$, the shared Cesàro gain vector
$\varphi = Q_{f, g}^* r_{f, g}$ admits a pair of modified bias vectors $w_1, w_2 \in \mathbb{R}^S$
satisfying Player 2's minimizing gain–potential inequalities against $f$, Player 1's maximizing
gain–potential inequalities against $g$, and exact equality at $(f(s), g(s))$. -/
theorem exists_modified_bias_pair_of_isMutualBlackwellBestResponse [DecidableEq S]
    {q : ∀ s, A s → B s → S → ℝ}
    (hq : ∀ s a b, (∀ s', 0 ≤ q s a b s') ∧ ∑ s', q s a b s' = 1) (r : ∀ s, A s → B s → ℝ)
    {f : ∀ s, A s} {g : ∀ s, B s} (hfg : IsMutualBlackwellBestResponse q r f g) :
    let Q : Matrix S S ℝ := Matrix.of fun s s' ↦ q s (f s) (g s) s'
    let rfg : S → ℝ := fun s ↦ r s (f s) (g s)
    let φ : S → ℝ := cesaroLimitMatrix Q *ᵥ rfg
    ∃ w₁ w₂ : S → ℝ,
      (∀ s (b : B s), φ s ≤ ∑ s', q s (f s) b s' * φ s' ∧
        φ s ≤ r s (f s) b + ∑ s', q s (f s) b s' * w₁ s' - w₁ s) ∧
      (∀ s (a : A s), ∑ s', q s a (g s) s' * φ s' ≤ φ s ∧
        r s a (g s) + ∑ s', q s a (g s) s' * w₂ s' - w₂ s ≤ φ s) ∧
      (∀ s, r s (f s) (g s) + ∑ s', q s (f s) (g s) s' * w₁ s' - w₁ s = φ s ∧
        r s (f s) (g s) + ∑ s', q s (f s) (g s) s' * w₂ s' - w₂ s = φ s) := by
  intro Q rfg φ
  let h : S → ℝ := deviationMatrix Q *ᵥ rfg
  have hq₁ : IsStateDepMDPKernel (fun s a ↦ q s a (g s)) := fun s a ↦ hq s a (g s)
  have hq₂ : IsStateDepMDPKernel (fun s b ↦ q s (f s) b) := fun s b ↦ hq s (f s) b
  have hQ_stoch : IsStochasticMatrix Q := by
    rw [isStochasticMatrix_iff]
    exact ⟨fun s s' ↦ (hq s (f s) (g s)).1 s', fun s ↦ (hq s (f s) (g s)).2⟩
  have hQφ_eq : ∀ s, ∑ s', q s (f s) (g s) s' * φ s' = φ s := fun s ↦ by
    have hmul := congr_fun (mulVec_cesaroLimitMatrix_eq hQ_stoch rfg) s
    change (Q *ᵥ φ) s = φ s at hmul
    simpa only [mulVec, dotProduct, Q, Matrix.of_apply] using hmul
  have hpoisson_eq : ∀ s, r s (f s) (g s) + ∑ s', q s (f s) (g s) s' * h s' = φ s + h s :=
    fun s ↦ by
      have hp := one_sub_mulVec_deviationMatrix_add_cesaroLimitMatrix hQ_stoch rfg
      rw [Matrix.sub_mulVec, one_mulVec] at hp
      have hps := congr_fun hp s
      simp only [Pi.add_apply, Pi.sub_apply] at hps
      have hQh : (Q *ᵥ h) s = ∑ s', q s (f s) (g s) s' * h s' := by
        simp only [mulVec, dotProduct, Q, Matrix.of_apply]
      change h s - (Q *ᵥ h) s + φ s = r s (f s) (g s) at hps
      linarith
  have hgb₂ := fun s b ↦ gain_bias_bellman_of_isBlackwellMinOptimalPolicy hq₂ hfg.2 s b
  simp only [stateDepMDPMatrix_pure, stateDepMDPReward_pure] at hgb₂
  obtain ⟨w₁, hw₁_ge, hw₁_eq⟩ := exists_modified_bias_ge_of_gain_bias
    (fun s b ↦ q s (f s) b) (fun s b ↦ r s (f s) b)
    (fun s b ↦ (hgb₂ s b).1) (fun s b ↦ (hgb₂ s b).2)
  have hgb₁ := fun s a ↦ gain_bias_bellman_of_isBlackwellOptimalPolicy hq₁ hfg.1 s a
  simp only [stateDepMDPMatrix_pure, stateDepMDPReward_pure] at hgb₁
  obtain ⟨w₂, hw₂_le, hw₂_eq⟩ := exists_modified_bias_le_of_gain_bias
    (fun s a ↦ q s a (g s)) (fun s a ↦ r s a (g s))
    (fun s a ↦ (hgb₁ s a).1) (fun s a ↦ (hgb₁ s a).2)
  exact ⟨w₁, w₂,
    fun s b ↦ ⟨(hgb₂ s b).1, hw₁_ge s b⟩,
    fun s a ↦ ⟨(hgb₁ s a).1, hw₂_le s a⟩,
    fun s ↦ ⟨hw₁_eq s (g s) (hQφ_eq s) (hpoisson_eq s),
      hw₂_eq s (f s) (hQφ_eq s) (hpoisson_eq s)⟩⟩

/-- Under a perfect-information partition $S = S_1 \sqcup S_2$, the dual modified-bias pair
$(w_1, w_2)$ of a mutual Blackwell best response $(f, g)$ satisfies the Raghavan–Syed gain and
potential inequalities across all joint actions $(a, b) \in A_s \times B_s$ on $S_1$ and $S_2$. -/
theorem exists_perfectInfo_modified_bias_pair_of_isMutualBlackwellBestResponse [DecidableEq S]
    {q : ∀ s, A s → B s → S → ℝ}
    (hq : ∀ s a b, (∀ s', 0 ≤ q s a b s') ∧ ∑ s', q s a b s' = 1) (r : ∀ s, A s → B s → ℝ)
    {S₁ S₂ : Set S} (hpart : IsPerfectInfoPartition A B S₁ S₂)
    {f : ∀ s, A s} {g : ∀ s, B s} (hfg : IsMutualBlackwellBestResponse q r f g) :
    let Q : Matrix S S ℝ := Matrix.of fun s s' ↦ q s (f s) (g s) s'
    let rfg : S → ℝ := fun s ↦ r s (f s) (g s)
    let φ : S → ℝ := cesaroLimitMatrix Q *ᵥ rfg
    ∃ w₁ w₂ : S → ℝ,
      (∀ s (b : B s), φ s ≤ ∑ s', q s (f s) b s' * φ s' ∧
        φ s ≤ r s (f s) b + ∑ s', q s (f s) b s' * w₁ s' - w₁ s) ∧
      (∀ s (a : A s), ∑ s', q s a (g s) s' * φ s' ≤ φ s ∧
        r s a (g s) + ∑ s', q s a (g s) s' * w₂ s' - w₂ s ≤ φ s) ∧
      (∀ s ∈ S₁, ∀ (a : A s) (b : B s), ∑ s', q s a b s' * φ s' ≤ φ s ∧
        r s a b + ∑ s', q s a b s' * w₂ s' - w₂ s ≤ φ s) ∧
      (∀ s ∈ S₂, ∀ (a : A s) (b : B s), φ s ≤ ∑ s', q s a b s' * φ s' ∧
        φ s ≤ r s a b + ∑ s', q s a b s' * w₁ s' - w₁ s) := by
  intro Q rfg φ
  obtain ⟨w₁, w₂, hw₁, hw₂, _⟩ :=
    exists_modified_bias_pair_of_isMutualBlackwellBestResponse hq r hfg
  exact ⟨w₁, w₂, hw₁, hw₂,
    fun s hs₁ a b ↦ (hpart.2.2.1 s hs₁).elim b (g s) ▸ hw₂ s a,
    fun s hs₂ a b ↦ (hpart.2.2.2 s hs₂).elim a (f s) ▸ hw₁ s b⟩

/-- Alternating pure Blackwell best-response orbit $(f_k, g_k)_{k \in \mathbb{N}}$: at every step
$k$, $f_k$ is Blackwell optimal against $g_k$, and either $g_k$ is already Blackwell minimizing
optimal against $f_k$ with $(f_{k+1}, g_{k+1}) = (f_k, g_k)$, or $g_k$ is not Blackwell minimizing
optimal against $f_k$ and $g_{k+1}$ updates to a Blackwell minimizing optimal response to $f_k$. -/
def IsBlackwellBestResponseOrbit (q : ∀ s, A s → B s → S → ℝ) (r : ∀ s, A s → B s → ℝ)
    (seq : ℕ → (∀ s, A s) × (∀ s, B s)) : Prop :=
  ∀ k : ℕ,
    IsBlackwellOptimalPolicy (fun s a ↦ q s a ((seq k).2 s))
      (fun s a ↦ r s a ((seq k).2 s)) (stateDepPurePolicy (seq k).1) ∧
    ((IsBlackwellMinOptimalPolicy (fun s b ↦ q s ((seq k).1 s) b)
        (fun s b ↦ r s ((seq k).1 s) b) (stateDepPurePolicy (seq k).2) ∧
      seq (k + 1) = seq k) ∨
    (¬ IsBlackwellMinOptimalPolicy (fun s b ↦ q s ((seq k).1 s) b)
        (fun s b ↦ r s ((seq k).1 s) b) (stateDepPurePolicy (seq k).2) ∧
      IsBlackwellMinOptimalPolicy (fun s b ↦ q s ((seq k).1 s) b)
        (fun s b ↦ r s ((seq k).1 s) b) (stateDepPurePolicy (seq (k + 1)).2)))

lemma isBlackwellBestResponseOrbit_def (q : ∀ s, A s → B s → S → ℝ) (r : ∀ s, A s → B s → ℝ)
    (seq : ℕ → (∀ s, A s) × (∀ s, B s)) :
    IsBlackwellBestResponseOrbit q r seq = ∀ k : ℕ,
      IsBlackwellOptimalPolicy (fun s a ↦ q s a ((seq k).2 s))
        (fun s a ↦ r s a ((seq k).2 s)) (stateDepPurePolicy (seq k).1) ∧
      ((IsBlackwellMinOptimalPolicy (fun s b ↦ q s ((seq k).1 s) b)
          (fun s b ↦ r s ((seq k).1 s) b) (stateDepPurePolicy (seq k).2) ∧ seq (k + 1) = seq k) ∨
      (¬ IsBlackwellMinOptimalPolicy (fun s b ↦ q s ((seq k).1 s) b)
          (fun s b ↦ r s ((seq k).1 s) b) (stateDepPurePolicy (seq k).2) ∧
        IsBlackwellMinOptimalPolicy (fun s b ↦ q s ((seq k).1 s) b)
          (fun s b ↦ r s ((seq k).1 s) b) (stateDepPurePolicy (seq (k + 1)).2))) := rfl

@[simp, grind =]
lemma isBlackwellBestResponseOrbit_iff {q : ∀ s, A s → B s → S → ℝ} {r : ∀ s, A s → B s → ℝ}
    {seq : ℕ → (∀ s, A s) × (∀ s, B s)} :
    IsBlackwellBestResponseOrbit q r seq ↔ ∀ k : ℕ,
      IsBlackwellOptimalPolicy (fun s a ↦ q s a ((seq k).2 s))
        (fun s a ↦ r s a ((seq k).2 s)) (stateDepPurePolicy (seq k).1) ∧
      ((IsBlackwellMinOptimalPolicy (fun s b ↦ q s ((seq k).1 s) b)
          (fun s b ↦ r s ((seq k).1 s) b) (stateDepPurePolicy (seq k).2) ∧ seq (k + 1) = seq k) ∨
      (¬ IsBlackwellMinOptimalPolicy (fun s b ↦ q s ((seq k).1 s) b)
          (fun s b ↦ r s ((seq k).1 s) b) (stateDepPurePolicy (seq k).2) ∧
        IsBlackwellMinOptimalPolicy (fun s b ↦ q s ((seq k).1 s) b)
          (fun s b ↦ r s ((seq k).1 s) b) (stateDepPurePolicy (seq (k + 1)).2))) := Iff.rfl

/-- From any initial pure policy $g_0$ of Player 2 in a finite game with nonempty action spaces,
there exists a valid Blackwell best-response orbit starting with second component $g_0$. -/
theorem exists_isBlackwellBestResponseOrbit [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)]
    {q : ∀ s, A s → B s → S → ℝ}
    (hq : ∀ s a b, (∀ s', 0 ≤ q s a b s') ∧ ∑ s', q s a b s' = 1) (r : ∀ s, A s → B s → ℝ)
    (g₀ : ∀ s, B s) :
    ∃ seq : ℕ → (∀ s, A s) × (∀ s, B s),
      (seq 0).2 = g₀ ∧ IsBlackwellBestResponseOrbit q r seq := by
  classical
  choose brA hbrA using fun g : ∀ s, B s ↦
    exists_pure_isBlackwellOptimalPolicy (q := fun s a ↦ q s a (g s))
      (fun s a ↦ hq s a (g s)) (fun s a ↦ r s a (g s))
  choose brB hbrB using fun f : ∀ s, A s ↦
    exists_pure_isBlackwellMinOptimalPolicy (q := fun s b ↦ q s (f s) b)
      (fun s b ↦ hq s (f s) b) (fun s b ↦ r s (f s) b)
  let step : ((∀ s, A s) × (∀ s, B s)) → (∀ s, A s) × (∀ s, B s) := fun cur ↦
    if IsBlackwellMinOptimalPolicy (fun s b ↦ q s (cur.1 s) b)
        (fun s b ↦ r s (cur.1 s) b) (stateDepPurePolicy cur.2) then cur
    else (brA (brB cur.1), brB cur.1)
  let seq : ℕ → (∀ s, A s) × (∀ s, B s) := fun k ↦ step^[k] (brA g₀, g₀)
  have hsucc : ∀ k : ℕ, seq (k + 1) = step (seq k) := fun k ↦
    Function.iterate_succ_apply' step k (brA g₀, g₀)
  have hoptA : ∀ k : ℕ, IsBlackwellOptimalPolicy (fun s a ↦ q s a ((seq k).2 s))
      (fun s a ↦ r s a ((seq k).2 s)) (stateDepPurePolicy (seq k).1) := fun k ↦ by
    induction k with
    | zero => exact hbrA g₀
    | succ k ih =>
      rw [hsucc k]; dsimp only [step]
      split_ifs with hmin
      · exact ih
      · exact hbrA (brB (seq k).1)
  refine ⟨seq, rfl, fun k ↦ ⟨hoptA k, ?_⟩⟩
  rw [hsucc k]; dsimp only [step]
  split_ifs with hmin
  · exact Or.inl ⟨hmin, rfl⟩
  · exact Or.inr ⟨hmin, hbrB (seq k).1⟩

/-- A game $(q, r)$ has Blackwell best-response termination if every pure Blackwell best-response
orbit reaches a mutual Blackwell best-response pair at some finite step $k \in \mathbb{N}$. -/
def HasBlackwellBestResponseTermination (q : ∀ s, A s → B s → S → ℝ)
    (r : ∀ s, A s → B s → ℝ) : Prop :=
  ∀ seq, IsBlackwellBestResponseOrbit q r seq →
    ∃ k, IsMutualBlackwellBestResponse q r (seq k).1 (seq k).2

lemma hasBlackwellBestResponseTermination_def (q : ∀ s, A s → B s → S → ℝ)
    (r : ∀ s, A s → B s → ℝ) :
    HasBlackwellBestResponseTermination q r =
      (∀ seq, IsBlackwellBestResponseOrbit q r seq →
        ∃ k, IsMutualBlackwellBestResponse q r (seq k).1 (seq k).2) := rfl

@[simp, grind =]
lemma hasBlackwellBestResponseTermination_iff {q : ∀ s, A s → B s → S → ℝ}
    {r : ∀ s, A s → B s → ℝ} :
    HasBlackwellBestResponseTermination q r ↔
      ∀ seq, IsBlackwellBestResponseOrbit q r seq →
        ∃ k, IsMutualBlackwellBestResponse q r (seq k).1 (seq k).2 := Iff.rfl

/-- Unconditional single-controller base case ($B_s$ subsingleton everywhere): every Blackwell
best-response orbit already reaches a mutual Blackwell best response at step $k = 0$. -/
theorem hasBlackwellBestResponseTermination_of_subsingleton_right [∀ s, Subsingleton (B s)]
    (q : ∀ s, A s → B s → S → ℝ) (r : ∀ s, A s → B s → ℝ) :
    HasBlackwellBestResponseTermination q r := by
  intro seq hseq
  refine ⟨0, (hseq 0).1, isBlackwellMinOptimalPolicy_iff.mpr
    ⟨isStateDepPolicy_stateDepPurePolicy (seq 0).2, 0, ⟨le_rfl, zero_lt_one⟩,
      fun γ _ g' hg' s ↦ ?_⟩⟩
  have hg'_eq : g' = stateDepPurePolicy (seq 0).2 := by
    ext t b; obtain rfl : b = (seq 0).2 t := Subsingleton.elim b ((seq 0).2 t)
    have huniv : (Finset.univ : Finset (B t)) = {(seq 0).2 t} := by
      ext b'; simp [Subsingleton.elim b' ((seq 0).2 t)]
    have hsum := hg'.sum_eq_one t
    rw [huniv, Finset.sum_singleton] at hsum; rw [hsum, stateDepPurePolicy_apply_self]
  rw [hg'_eq]

/-- Unconditional single-controller base case ($A_s$ subsingleton everywhere): every Blackwell
best-response orbit reaches a mutual Blackwell best response in at most $1$ step ($k \le 1$). -/
theorem hasBlackwellBestResponseTermination_of_subsingleton_left [∀ s, Subsingleton (A s)]
    (q : ∀ s, A s → B s → S → ℝ) (r : ∀ s, A s → B s → ℝ) :
    HasBlackwellBestResponseTermination q r := by
  intro seq hseq
  rcases (hseq 0).2 with ⟨hmin₀, _⟩ | ⟨_, hmin₁⟩
  · exact ⟨0, (hseq 0).1, hmin₀⟩
  · have hf_eq : (seq 1).1 = (seq 0).1 := funext fun _ ↦ Subsingleton.elim _ _
    rw [← hf_eq] at hmin₁; exact ⟨1, (hseq 1).1, hmin₁⟩

end PerfectInfoGame

section RaghavanSyedConjecture

open Finset Matrix

/-- **Raghavan–Syed Blackwell Best-Response Termination Conjecture**: every finite two-player
zero-sum Markov game of perfect information on canonical finite state and nonempty action spaces
has finite Blackwell best-response termination. -/
def RaghavanSyedBlackwellTerminationConjecture : Prop :=
  ∀ (n : ℕ) (mA mB : Fin n → ℕ) (S₁ S₂ : Set (Fin n)),
    IsPerfectInfoPartition (fun s ↦ Fin (mA s + 1)) (fun s ↦ Fin (mB s + 1)) S₁ S₂ →
    ∀ (q : ∀ s : Fin n, Fin (mA s + 1) → Fin (mB s + 1) → Fin n → ℝ)
      (r : ∀ s : Fin n, Fin (mA s + 1) → Fin (mB s + 1) → ℝ),
      (∀ s a b, (∀ s', 0 ≤ q s a b s') ∧ ∑ s', q s a b s' = 1) →
        HasBlackwellBestResponseTermination q r

lemma raghavanSyedBlackwellTerminationConjecture_def :
    RaghavanSyedBlackwellTerminationConjecture =
      ∀ (n : ℕ) (mA mB : Fin n → ℕ) (S₁ S₂ : Set (Fin n)),
        IsPerfectInfoPartition (fun s ↦ Fin (mA s + 1)) (fun s ↦ Fin (mB s + 1)) S₁ S₂ →
        ∀ (q : ∀ s : Fin n, Fin (mA s + 1) → Fin (mB s + 1) → Fin n → ℝ)
          (r : ∀ s : Fin n, Fin (mA s + 1) → Fin (mB s + 1) → ℝ),
          (∀ s a b, (∀ s', 0 ≤ q s a b s') ∧ ∑ s', q s a b s' = 1) →
            HasBlackwellBestResponseTermination q r := rfl

lemma raghavanSyedBlackwellTerminationConjecture_iff :
    RaghavanSyedBlackwellTerminationConjecture ↔
      ∀ (n : ℕ) (mA mB : Fin n → ℕ) (S₁ S₂ : Set (Fin n)),
        IsPerfectInfoPartition (fun s ↦ Fin (mA s + 1)) (fun s ↦ Fin (mB s + 1)) S₁ S₂ →
        ∀ (q : ∀ s : Fin n, Fin (mA s + 1) → Fin (mB s + 1) → Fin n → ℝ)
          (r : ∀ s : Fin n, Fin (mA s + 1) → Fin (mB s + 1) → ℝ),
          (∀ s a b, (∀ s', 0 ≤ q s a b s') ∧ ∑ s', q s a b s' = 1) →
            HasBlackwellBestResponseTermination q r := Iff.rfl

private lemma stateDepDiscountedValue_reindex {S S' : Type*} [Fintype S] [Fintype S']
    {A : S → Type*} {A' : S' → Type*} [∀ s, Fintype (A s)] [∀ i, Fintype (A' i)]
    (eS : S' ≃ S) (eA : ∀ i : S', A' i ≃ A (eS i))
    {q : ∀ s, A s → S → ℝ} (hq : IsStateDepMDPKernel q) (r : ∀ s, A s → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {f : ∀ s, A s → ℝ} (hf : IsStateDepPolicy f) (i : S') :
    stateDepDiscountedValue (fun i a' j ↦ q (eS i) (eA i a') (eS j))
        (fun i a' ↦ r (eS i) (eA i a')) γ (fun i a' ↦ f (eS i) (eA i a')) i =
      stateDepDiscountedValue q r γ f (eS i) := by
  classical
  let q' : ∀ i : S', A' i → S' → ℝ := fun i a' j ↦ q (eS i) (eA i a') (eS j)
  let r' : ∀ i : S', A' i → ℝ := fun i a' ↦ r (eS i) (eA i a')
  let f' : ∀ i : S', A' i → ℝ := fun i a' ↦ f (eS i) (eA i a')
  have hq' : IsStateDepMDPKernel q' := isStateDepMDPKernel_iff.mpr fun k a' ↦
    ⟨fun j ↦ hq.nonneg (eS k) (eA k a') (eS j), by
      simpa only [q', eS.sum_comp] using hq.row_sum (eS k) (eA k a')⟩
  have hf' : IsStateDepPolicy f' := isStateDepPolicy_iff.mpr fun k ↦
    isProbDist_iff.mpr ⟨fun a' ↦ hf.nonneg (eS k) (eA k a'), by
      simpa only [f', (eA k).sum_comp] using hf.sum_eq_one (eS k)⟩
  let v := stateDepDiscountedValue q r γ f
  have hdiff := stateDepDiscountedValue_sub_vec_eq hq' r' hγ₀ hγ₁ hf' (fun j ↦ v (eS j))
  have hzero : (1 - γ) • stateDepMDPReward r' f' +
      γ • (stateDepMDPMatrix q' f' *ᵥ fun j ↦ v (eS j)) - (fun j ↦ v (eS j)) = 0 := by
    ext k
    have hrew_k : stateDepMDPReward r' f' k = stateDepMDPReward r f (eS k) :=
      (eA k).sum_comp fun a ↦ f (eS k) a * r (eS k) a
    have hmat_k : ∀ j : S', stateDepMDPMatrix q' f' k j = stateDepMDPMatrix q f (eS k) (eS j) :=
      fun j ↦ (eA k).sum_comp fun a ↦ f (eS k) a * q (eS k) a (eS j)
    have hmul_k : (stateDepMDPMatrix q' f' *ᵥ fun j ↦ v (eS j)) k =
        ∑ s', stateDepMDPMatrix q f (eS k) s' * v s' := by
      simp only [mulVec, dotProduct, hmat_k]
      exact eS.sum_comp fun s' ↦ stateDepMDPMatrix q f (eS k) s' * v s'
    have hbell := stateDepDiscountedValue_bellman_eq hq r hγ₀ hγ₁ hf (eS k)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hrew_k,
      hmul_k, v]; linarith
  rw [hzero, mulVec_zero] at hdiff; exact congr_fun (sub_eq_zero.mp hdiff) i

private lemma isBlackwellOptimalPolicy_reindex_iff {S S' : Type*} [Fintype S] [Fintype S']
    {A : S → Type*} {A' : S' → Type*} [∀ s, Fintype (A s)] [∀ i, Fintype (A' i)]
    (eS : S' ≃ S) (eA : ∀ i : S', A' i ≃ A (eS i))
    {q : ∀ s, A s → S → ℝ} (hq : IsStateDepMDPKernel q) (r : ∀ s, A s → ℝ) (d : ∀ s, A s) :
    IsBlackwellOptimalPolicy (fun i a' j ↦ q (eS i) (eA i a') (eS j))
        (fun i a' ↦ r (eS i) (eA i a'))
        (stateDepPurePolicy fun i ↦ (eA i).symm (d (eS i))) ↔
      IsBlackwellOptimalPolicy q r (stateDepPurePolicy d) := by
  let d' : ∀ i : S', A' i := fun i ↦ (eA i).symm (d (eS i))
  have hpure_eq : stateDepPurePolicy d' = fun i a' ↦ stateDepPurePolicy d (eS i) (eA i a') := by
    ext i a'; classical simp only [stateDepPurePolicy_apply, d', Equiv.symm_apply_eq]
  constructor
  · rintro ⟨_, γ₀, hγ₀_mem, hopt'⟩
    refine ⟨isStateDepPolicy_stateDepPurePolicy d, γ₀, hγ₀_mem, fun γ hγ f₁ hf₁ s ↦ ?_⟩
    have hγ01 : γ ∈ Set.Ico (0 : ℝ) 1 := ⟨hγ₀_mem.1.trans hγ.1, hγ.2⟩
    let f₁' : ∀ i : S', A' i → ℝ := fun i a' ↦ f₁ (eS i) (eA i a')
    have hf₁' : IsStateDepPolicy f₁' := isStateDepPolicy_iff.mpr fun i ↦
      isProbDist_iff.mpr ⟨fun a' ↦ hf₁.nonneg (eS i) (eA i a'), by
        simpa only [f₁', (eA i).sum_comp] using hf₁.sum_eq_one (eS i)⟩
    have hle := hopt' γ hγ f₁' hf₁' (eS.symm s)
    rw [hpure_eq, stateDepDiscountedValue_reindex eS eA hq r hγ01.1 hγ01.2
        (isStateDepPolicy_stateDepPurePolicy d),
      stateDepDiscountedValue_reindex eS eA hq r hγ01.1 hγ01.2 hf₁, eS.apply_symm_apply] at hle
    exact hle
  · rintro ⟨_, γ₀, hγ₀_mem, hopt⟩
    refine ⟨isStateDepPolicy_stateDepPurePolicy d', γ₀, hγ₀_mem, fun γ hγ f₁' hf₁' i ↦ ?_⟩
    have hγ01 : γ ∈ Set.Ico (0 : ℝ) 1 := ⟨hγ₀_mem.1.trans hγ.1, hγ.2⟩
    let ePol : (∀ s : S, A s → ℝ) ≃ (∀ j : S', A (eS j) → ℝ) :=
      Equiv.piCongrLeft' (fun s ↦ A s → ℝ) eS.symm
    let f₁ : ∀ s : S, A s → ℝ := ePol.symm fun j a ↦ f₁' j ((eA j).symm a)
    have hf₁_comp : ∀ j : S', ∀ a' : A' j, f₁ (eS j) (eA j a') = f₁' j a' := fun j a' ↦ by
      have hj : f₁ (eS j) = fun a ↦ f₁' j ((eA j).symm a) :=
        congr_fun (ePol.apply_symm_apply (fun k a ↦ f₁' k ((eA k).symm a))) j
      rw [hj]; exact congr_arg (f₁' j) ((eA j).symm_apply_apply a')
    have hf₁ : IsStateDepPolicy f₁ := isStateDepPolicy_iff.mpr fun s ↦ by
      obtain ⟨j, rfl⟩ := eS.surjective s
      refine isProbDist_iff.mpr ⟨fun a ↦ ?_, ?_⟩
      · obtain ⟨a', rfl⟩ := (eA j).surjective a; rw [hf₁_comp]; exact hf₁'.nonneg j a'
      · rw [← (eA j).sum_comp]; simp_rw [hf₁_comp]; exact hf₁'.sum_eq_one j
    have hle := hopt γ hγ f₁ hf₁ (eS i)
    have hf₁'_eq : f₁' = fun j a' ↦ f₁ (eS j) (eA j a') := by ext j a'; exact (hf₁_comp j a').symm
    rw [hpure_eq, hf₁'_eq,
      stateDepDiscountedValue_reindex eS eA hq r hγ01.1 hγ01.2 hf₁,
      stateDepDiscountedValue_reindex eS eA hq r hγ01.1 hγ01.2
        (isStateDepPolicy_stateDepPurePolicy d)]
    exact hle

/-- Universe-polymorphic transfer: if `RaghavanSyedBlackwellTerminationConjecture` holds, then
every finite perfect-information two-player zero-sum Markov game with nonempty action sets has
Blackwell best-response termination. -/
theorem hasBlackwellBestResponseTermination_of_conjecture {S : Type*} [Fintype S]
    {A B : S → Type*} [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)] [∀ s, Fintype (B s)]
    [∀ s, Nonempty (B s)] {S₁ S₂ : Set S} (hpart : IsPerfectInfoPartition A B S₁ S₂)
    {q : ∀ s, A s → B s → S → ℝ}
    (hq : ∀ s a b, (∀ s', 0 ≤ q s a b s') ∧ ∑ s', q s a b s' = 1) (r : ∀ s, A s → B s → ℝ)
    (hconj : RaghavanSyedBlackwellTerminationConjecture) :
    HasBlackwellBestResponseTermination q r := by
  let n := Fintype.card S
  let eS : Fin n ≃ S := (Fintype.equivFin S).symm
  let mA : Fin n → ℕ := fun i ↦ Fintype.card (A (eS i)) - 1
  let mB : Fin n → ℕ := fun i ↦ Fintype.card (B (eS i)) - 1
  let eA : ∀ i : Fin n, Fin (mA i + 1) ≃ A (eS i) := fun i ↦
    (finCongr (Nat.sub_add_cancel Fintype.card_pos)).trans (Fintype.equivFin (A (eS i))).symm
  let eB : ∀ i : Fin n, Fin (mB i + 1) ≃ B (eS i) := fun i ↦
    (finCongr (Nat.sub_add_cancel Fintype.card_pos)).trans (Fintype.equivFin (B (eS i))).symm
  let S₁' : Set (Fin n) := eS ⁻¹' S₁
  let S₂' : Set (Fin n) := eS ⁻¹' S₂
  have hpart' : IsPerfectInfoPartition (fun i ↦ Fin (mA i + 1)) (fun i ↦ Fin (mB i + 1))
      S₁' S₂' :=
    ⟨by rw [← Set.preimage_union, hpart.1, Set.preimage_univ], hpart.2.1.preimage eS,
      fun i hi ↦ @Equiv.subsingleton _ _ (eB i) (hpart.2.2.1 (eS i) hi),
      fun i hi ↦ @Equiv.subsingleton _ _ (eA i) (hpart.2.2.2 (eS i) hi)⟩
  let q' : ∀ i : Fin n, Fin (mA i + 1) → Fin (mB i + 1) → Fin n → ℝ :=
    fun i a' b' j ↦ q (eS i) (eA i a') (eB i b') (eS j)
  let r' : ∀ i : Fin n, Fin (mA i + 1) → Fin (mB i + 1) → ℝ :=
    fun i a' b' ↦ r (eS i) (eA i a') (eB i b')
  have hq' : ∀ i a' b', (∀ j, 0 ≤ q' i a' b' j) ∧ ∑ j, q' i a' b' j = 1 := fun i a' b' ↦
    ⟨fun j ↦ (hq (eS i) (eA i a') (eB i b')).1 (eS j), by
      simpa only [q', eS.sum_comp] using (hq (eS i) (eA i a') (eB i b')).2⟩
  have hbwA : ∀ (f : ∀ s, A s) (g : ∀ s, B s),
      IsBlackwellOptimalPolicy
        (fun i a' ↦ q' i a' ((eB i).symm (g (eS i))))
        (fun i a' ↦ r' i a' ((eB i).symm (g (eS i))))
        (stateDepPurePolicy fun i ↦ (eA i).symm (f (eS i))) ↔
      IsBlackwellOptimalPolicy (fun s a ↦ q s a (g s)) (fun s a ↦ r s a (g s))
        (stateDepPurePolicy f) := fun f g ↦ by
    have hq_eq : (fun i a' j ↦ q' i a' ((eB i).symm (g (eS i))) j) =
        fun i a' j ↦ q (eS i) (eA i a') (g (eS i)) (eS j) := by ext i a' j; simp [q']
    have hr_eq : (fun i a' ↦ r' i a' ((eB i).symm (g (eS i)))) =
        fun i a' ↦ r (eS i) (eA i a') (g (eS i)) := by ext i a'; simp [r']
    rw [hq_eq, hr_eq]
    exact isBlackwellOptimalPolicy_reindex_iff eS eA (fun s a ↦ hq s a (g s))
      (fun s a ↦ r s a (g s)) f
  have hbwB : ∀ (f : ∀ s, A s) (g : ∀ s, B s),
      IsBlackwellMinOptimalPolicy
        (fun i b' ↦ q' i ((eA i).symm (f (eS i))) b')
        (fun i b' ↦ r' i ((eA i).symm (f (eS i))) b')
        (stateDepPurePolicy fun i ↦ (eB i).symm (g (eS i))) ↔
      IsBlackwellMinOptimalPolicy (fun s b ↦ q s (f s) b) (fun s b ↦ r s (f s) b)
        (stateDepPurePolicy g) := fun f g ↦ by
    simp only [isBlackwellMinOptimalPolicy_def]
    have hq_eq : (fun i b' j ↦ q' i ((eA i).symm (f (eS i))) b' j) =
        fun i b' j ↦ q (eS i) (f (eS i)) (eB i b') (eS j) := by ext i b' j; simp [q']
    have hr_eq : (fun i b' ↦ -r' i ((eA i).symm (f (eS i))) b') =
        fun i b' ↦ -r (eS i) (f (eS i)) (eB i b') := by ext i b'; simp [r']
    rw [hq_eq, hr_eq]
    exact isBlackwellOptimalPolicy_reindex_iff eS eB (fun s b ↦ hq s (f s) b)
      (fun s b ↦ -r s (f s) b) g
  intro seq hseq
  let seq' : ℕ → (∀ i : Fin n, Fin (mA i + 1)) × (∀ i : Fin n, Fin (mB i + 1)) :=
    fun k ↦ (fun i ↦ (eA i).symm ((seq k).1 (eS i)), fun i ↦ (eB i).symm ((seq k).2 (eS i)))
  have hseq' : IsBlackwellBestResponseOrbit q' r' seq' := fun k ↦ by
    obtain ⟨hkA, hkB⟩ := hseq k
    refine ⟨(hbwA (seq k).1 (seq k).2).mpr hkA, ?_⟩
    rcases hkB with ⟨hmin, heq⟩ | ⟨hnmin, hmin_succ⟩
    · refine Or.inl ⟨(hbwB (seq k).1 (seq k).2).mpr hmin, ?_⟩
      dsimp only [seq']; rw [heq]
    · exact Or.inr ⟨fun h ↦ hnmin ((hbwB (seq k).1 (seq k).2).mp h),
        (hbwB (seq k).1 (seq (k + 1)).2).mpr hmin_succ⟩
  obtain ⟨k, hk_mut⟩ := hconj n mA mB S₁' S₂' hpart' q' r' hq' seq' hseq'
  exact ⟨k, (hbwA (seq k).1 (seq k).2).mp hk_mut.1, (hbwB (seq k).1 (seq k).2).mp hk_mut.2⟩

end RaghavanSyedConjecture

end ProbabilityTheory
