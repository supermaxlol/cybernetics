/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Probability/Control/MarkovExpectation.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Defs

/-!
# Markov Expectation Operators and Discounted Policy Evaluation

This module develops positive unit-preserving linear Markov expectation operators on real-valued
functions `X → ℝ`, canonical integration bridges from deterministic state-transition maps and
finite-state `ProbabilityTheory.Kernel` transition kernels, stationary policy transition and
discounted policy evaluation operators, reward-resource shadow-price decompositions, the
superharmonic comparison principle, bounded fixed-point uniqueness, and the Laurent-series centered
bias identity with left-neighborhood (`𝓝[<] 1`) vanishing-discount limits.

## Main declarations

* `ProbabilityTheory.IsMarkovExpectationOp`: monotone unit-preserving linear operator on `X → ℝ`.
* `ProbabilityTheory.deterministicExpectationOp`: Koopman pullback expectation operator of
  `φ : X → X`.
* `ProbabilityTheory.kernelExpectationOp`: single-step Bochner expectation operator of a finite
  transition kernel `κ : Kernel X X` on a finite measurable singleton space.
* `ProbabilityTheory.policyTransitionOp`: one-step policy transition operator
  `(P_π f)(x) = (K_{π(x)} f)(x)` of a stationary deterministic policy `π : X → A`.
* `ProbabilityTheory.netReward`: one-step shadow-priced net reward `r(x, a) - μ * c(x, a)`.
* `ProbabilityTheory.policyEvalOp`, `ProbabilityTheory.policyQValue`,
  `ProbabilityTheory.marginalPolicyQValue`: discounted policy evaluation operator, state-action
  `Q`-value, and binary (`Bool`) marginal action value.
* `ProbabilityTheory.le_of_sub_le_mul_markovExpectationOp`,
  `ProbabilityTheory.eq_of_policyEvalOp_fixedPt`: superharmonic comparison principle and uniqueness
  of bounded-difference policy evaluation fixed points for `0 ≤ γ < 1`.
* `ProbabilityTheory.centeredBias_policyEvalOp_eq`,
  `ProbabilityTheory.tendsto_policyPoisson_of_centeredBias`,
  `ProbabilityTheory.tendsto_marginal_of_centeredBias`: centered bias identity for `γ ≠ 1` and
  vanishing-discount Poisson and binary marginal limits along `𝓝[<] 1`.
-/


section MarkovExpectationOp

namespace ProbabilityTheory

variable {X : Type*}

/-- A linear map $K : (X \to \mathbb{R}) \to_{\mathbb{R}} (X \to \mathbb{R})$ is a Markov
expectation operator if it is pointwise monotone ($f \le g \implies K f \le K g$) and preserves the
unit constant function ($K(\mathbf{1})(x) = 1$ for every $x \in X$). -/
def IsMarkovExpectationOp (K : (X → ℝ) →ₗ[ℝ] (X → ℝ)) : Prop :=
  (∀ f g : X → ℝ, f ≤ g → K f ≤ K g) ∧ ∀ x : X, K (fun _ ↦ 1) x = 1

/-- Characterization of `IsMarkovExpectationOp` by pointwise monotonicity and preservation of the
unit constant function. -/
@[simp, grind =]
lemma isMarkovExpectationOp_iff {K : (X → ℝ) →ₗ[ℝ] (X → ℝ)} :
    IsMarkovExpectationOp K ↔
      (∀ f g : X → ℝ, f ≤ g → K f ≤ K g) ∧ ∀ x : X, K (fun _ ↦ 1) x = 1 :=
  Iff.rfl

/-- Pointwise monotonicity of a Markov expectation operator. -/
lemma IsMarkovExpectationOp.mono {K : (X → ℝ) →ₗ[ℝ] (X → ℝ)} (hK : IsMarkovExpectationOp K)
    {f g : X → ℝ} (hfg : f ≤ g) : K f ≤ K g :=
  hK.1 f g hfg

/-- Evaluation of a Markov expectation operator on the unit constant function. -/
lemma IsMarkovExpectationOp.map_one {K : (X → ℝ) →ₗ[ℝ] (X → ℝ)} (hK : IsMarkovExpectationOp K)
    (x : X) : K (fun _ ↦ 1) x = 1 :=
  hK.2 x

/-- Every Markov expectation operator preserves pointwise nonnegativity
($f \ge 0 \implies K f \ge 0$). -/
theorem IsMarkovExpectationOp.nonneg {K : (X → ℝ) →ₗ[ℝ] (X → ℝ)} (hK : IsMarkovExpectationOp K)
    {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (x : X) : 0 ≤ K f x := by
  have h0 : (0 : X → ℝ) ≤ f := hf
  simpa only [map_zero, Pi.zero_apply] using hK.mono h0 x

/-- Every Markov expectation operator preserves constant functions $x \mapsto c$ pointwise. -/
theorem IsMarkovExpectationOp.map_const {K : (X → ℝ) →ₗ[ℝ] (X → ℝ)} (hK : IsMarkovExpectationOp K)
    (c : ℝ) (x : X) : K (fun _ ↦ c) x = c := by
  have hc : (fun _ : X ↦ c) = c • (fun _ : X ↦ (1 : ℝ)) := by ext; simp
  rw [hc, map_smul, Pi.smul_apply, hK.map_one x, smul_eq_mul, mul_one]

/-- Functional form of constant preservation $K(c \mathbf{1}) = c \mathbf{1}$. -/
lemma IsMarkovExpectationOp.map_const_fn {K : (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hK : IsMarkovExpectationOp K) (c : ℝ) : K (fun _ ↦ c) = fun _ ↦ c :=
  funext (hK.map_const c)

/-- Every Markov expectation operator commutes with adding a scalar constant $c \in \mathbb{R}$. -/
lemma IsMarkovExpectationOp.map_add_const {K : (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hK : IsMarkovExpectationOp K) (f : X → ℝ) (c : ℝ) (x : X) :
    K (fun y ↦ f y + c) x = K f x + c := by
  have hadd : (fun y ↦ f y + c) = f + fun _ ↦ c := rfl
  rw [hadd, map_add, Pi.add_apply, hK.map_const]

/-- Every Markov expectation operator commutes with subtracting a scalar constant
$c \in \mathbb{R}$. -/
theorem IsMarkovExpectationOp.map_sub_const {K : (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hK : IsMarkovExpectationOp K) (f : X → ℝ) (c : ℝ) (x : X) :
    K (fun y ↦ f y - c) x = K f x - c := by
  have hsub : (fun y ↦ f y - c) = f - fun _ ↦ c := rfl
  rw [hsub, map_sub, Pi.sub_apply, hK.map_const]

/-- Uniform bound preservation $|(K f)(x)| \le C$ whenever $|f(y)| \le C$ for all $y \in X$. -/
theorem IsMarkovExpectationOp.abs_apply_le {K : (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hK : IsMarkovExpectationOp K) {f : X → ℝ} {C : ℝ} (hf : ∀ y, |f y| ≤ C) (x : X) :
    |K f x| ≤ C := by
  rw [abs_le]
  have h1 := hK.mono (fun y ↦ (abs_le.mp (hf y)).1 : (fun _ : X ↦ -C) ≤ f) x
  have h2 := hK.mono (fun y ↦ (abs_le.mp (hf y)).2 : f ≤ (fun _ : X ↦ C)) x
  rw [hK.map_const (-C) x] at h1
  rw [hK.map_const C x] at h2
  exact ⟨h1, h2⟩

/-- Uniform difference bound $|(K f)(x) - (K g)(x)| \le C$ whenever $|f(y) - g(y)| \le C$ for all
$y \in X$. -/
theorem IsMarkovExpectationOp.abs_sub_apply_le {K : (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hK : IsMarkovExpectationOp K) {f g : X → ℝ} {C : ℝ} (hfg : ∀ y, |f y - g y| ≤ C) (x : X) :
    |K f x - K g x| ≤ C := by
  have hsub : K f x - K g x = K (f - g) x := by rw [map_sub, Pi.sub_apply]
  rw [hsub]
  exact hK.abs_apply_le (fun y ↦ by simpa only [Pi.sub_apply] using hfg y) x

/-- The identity linear map on $X \to \mathbb{R}$ is a Markov expectation operator. -/
theorem IsMarkovExpectationOp.id : IsMarkovExpectationOp (LinearMap.id : (X → ℝ) →ₗ[ℝ] (X → ℝ)) :=
  ⟨fun _ _ hfg ↦ hfg, fun _ ↦ rfl⟩

/-- Markov expectation operators are closed under linear composition. -/
theorem IsMarkovExpectationOp.comp {K₁ K₂ : (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hK₁ : IsMarkovExpectationOp K₁) (hK₂ : IsMarkovExpectationOp K₂) :
    IsMarkovExpectationOp (K₁.comp K₂) := by
  refine ⟨fun f g hfg ↦ hK₁.mono (hK₂.mono hfg), fun x ↦ ?_⟩
  simp only [LinearMap.comp_apply]
  rw [hK₂.map_const_fn 1, hK₁.map_one x]

-- Lean v4.35 Mathlib has no `IsOneApplyEqSelf` / `IsMulApplyEqComp` instances for plain
-- linear endomorphisms (they exist for continuous linear maps); provide them here.
instance : IsOneApplyEqSelf ((X → ℝ) →ₗ[ℝ] (X → ℝ)) (X → ℝ) where
  one_apply_eq_self _ := rfl

instance : IsMulApplyEqComp ((X → ℝ) →ₗ[ℝ] (X → ℝ)) (X → ℝ) where
  mul_apply_eq_comp _ _ _ := rfl

/-- Markov expectation operators are closed under $t$-fold endomorphism powers $K^t$
($t \in \mathbb{N}$), whose underlying action is $K^{[t]}$. -/
theorem IsMarkovExpectationOp.pow {K : (X → ℝ) →ₗ[ℝ] (X → ℝ)} (hK : IsMarkovExpectationOp K)
    (t : ℕ) : IsMarkovExpectationOp (K ^ t) := by
  induction t with
  | zero => exact IsMarkovExpectationOp.id
  | succ t ih =>
    rw [pow_succ']
    exact hK.comp ih

/-- Iterates $K^{[t]}$ of a Markov expectation operator are pointwise monotone. -/
theorem IsMarkovExpectationOp.iterate_mono {K : (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hK : IsMarkovExpectationOp K) (t : ℕ) {f g : X → ℝ} (hfg : f ≤ g) : K^[t] f ≤ K^[t] g := by
  rw [← FunLike.coe_pow_eq_iterate]
  exact (hK.pow t).mono hfg

/-- Iterates $K^{[t]}$ of a Markov expectation operator preserve pointwise nonnegativity. -/
lemma IsMarkovExpectationOp.iterate_nonneg {K : (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hK : IsMarkovExpectationOp K) (t : ℕ) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (x : X) :
    0 ≤ (K^[t] f) x := by
  rw [← FunLike.coe_pow_eq_iterate]
  exact (hK.pow t).nonneg hf x

/-- Iterates $K^{[t]}$ of a Markov expectation operator preserve constant functions. -/
theorem IsMarkovExpectationOp.iterate_map_const {K : (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hK : IsMarkovExpectationOp K) (c : ℝ) (t : ℕ) : K^[t] (fun _ ↦ c) = fun _ ↦ c := by
  rw [← FunLike.coe_pow_eq_iterate]
  exact (hK.pow t).map_const_fn c

/-- Iterates $K^{[t]}$ of a Markov expectation operator preserve uniform bounds $|f| \le C$. -/
theorem IsMarkovExpectationOp.iterate_abs_apply_le {K : (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hK : IsMarkovExpectationOp K) {f : X → ℝ} {C : ℝ} (hf : ∀ y, |f y| ≤ C) (t : ℕ) (x : X) :
    |(K^[t] f) x| ≤ C := by
  rw [← FunLike.coe_pow_eq_iterate]
  exact (hK.pow t).abs_apply_le hf x

/-- Deterministic transition expectation operator $(K_\varphi f)(x) = f(\varphi(x))$ on
$X \to \mathbb{R}$ induced by a state-transition map $\varphi : X \to X$. -/
def deterministicExpectationOp (φ : X → X) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun f x := f (φ x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional formula for `deterministicExpectationOp φ f`. -/
lemma deterministicExpectationOp_def (φ : X → X) (f : X → ℝ) :
    deterministicExpectationOp φ f = fun x ↦ f (φ x) :=
  rfl

/-- Pointwise evaluation of `deterministicExpectationOp φ` on a function `f` at `x`. -/
@[simp, grind =]
lemma deterministicExpectationOp_apply (φ : X → X) (f : X → ℝ) (x : X) :
    deterministicExpectationOp φ f x = f (φ x) :=
  rfl

/-- The deterministic expectation operator of the identity map is the identity linear map. -/
@[simp]
lemma deterministicExpectationOp_id :
    deterministicExpectationOp (id : X → X) = LinearMap.id :=
  rfl

/-- Contravariant functoriality of `deterministicExpectationOp` under map composition. -/
lemma deterministicExpectationOp_comp (φ ψ : X → X) :
    deterministicExpectationOp (ψ ∘ φ) =
      (deterministicExpectationOp φ).comp (deterministicExpectationOp ψ) :=
  rfl

/-- Every deterministic state-transition map $\varphi : X \to X$ induces a Markov expectation
operator. -/
theorem isMarkovExpectationOp_deterministicExpectationOp (φ : X → X) :
    IsMarkovExpectationOp (deterministicExpectationOp φ) :=
  ⟨fun _ _ hfg x ↦ hfg (φ x), fun _ ↦ rfl⟩

end ProbabilityTheory

end MarkovExpectationOp

section KernelExpectationBridge

open MeasureTheory

namespace ProbabilityTheory

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Single-step Bochner expectation operator $(P_\kappa f)(x) = \int_X f(y)\,\kappa(x, \mathrm{d}y)$
on $X \to \mathbb{R}$ induced by a finite transition kernel $\kappa$ on a finite measurable space
with measurable singletons. -/
noncomputable def kernelExpectationOp (κ : Kernel X X) [IsFiniteKernel κ] :
    (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun f x := ∫ y, f y ∂(κ x)
  map_add' f g := by
    ext x
    exact integral_add Integrable.of_finite Integrable.of_finite
  map_smul' c f := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, integral_const_mul]

/-- Definitional formula for `kernelExpectationOp κ f`. -/
lemma kernelExpectationOp_def (κ : Kernel X X) [IsFiniteKernel κ] (f : X → ℝ) :
    kernelExpectationOp κ f = fun x ↦ ∫ y, f y ∂(κ x) :=
  rfl

/-- Pointwise evaluation of `kernelExpectationOp κ` on a function `f` at `x`. -/
@[simp, grind =]
lemma kernelExpectationOp_apply (κ : Kernel X X) [IsFiniteKernel κ] (f : X → ℝ) (x : X) :
    kernelExpectationOp κ f x = ∫ y, f y ∂(κ x) :=
  rfl

/-- On any finite measurable space $X$ with measurable singletons, every Markov transition kernel
$\kappa$ on $X$ induces a Markov expectation operator via single-step Bochner integration. -/
theorem isMarkovExpectationOp_kernelExpectationOp (κ : Kernel X X) [IsMarkovKernel κ] :
    IsMarkovExpectationOp (kernelExpectationOp κ) := by
  refine ⟨fun f g hfg x ↦ ?_, fun x ↦ ?_⟩
  · exact integral_mono Integrable.of_finite Integrable.of_finite hfg
  · simp [kernelExpectationOp_apply]

end ProbabilityTheory

end KernelExpectationBridge

section MarkovExpectationWitnesses

namespace ProbabilityTheory

/-- On any state space $X$ with at least two distinct elements, there exists a non-identity Markov
expectation operator on $X \to \mathbb{R}$. -/
theorem exists_isMarkovExpectationOp_ne_id {X : Type*} [Nontrivial X] :
    ∃ K : (X → ℝ) →ₗ[ℝ] (X → ℝ), IsMarkovExpectationOp K ∧ K ≠ LinearMap.id := by
  classical
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  refine ⟨deterministicExpectationOp (fun _ ↦ x₀),
    isMarkovExpectationOp_deterministicExpectationOp _, fun hEq ↦ ?_⟩
  have hval := congr_fun (DFunLike.congr_fun hEq (fun x ↦ if x = x₁ then (1 : ℝ) else 0)) x₁
  simp [hne] at hval

/-- Non-vacuity witness for `ProbabilityTheory.IsMarkovExpectationOp` on a nontrivial state space.
-/
theorem exists_nontrivial_isMarkovExpectationOp :
    ∃ (X : Type) (_ : Nontrivial X) (K : (X → ℝ) →ₗ[ℝ] (X → ℝ)),
      IsMarkovExpectationOp K ∧ K ≠ LinearMap.id :=
  ⟨ℝ, inferInstance, exists_isMarkovExpectationOp_ne_id⟩

/-- On any nonempty state space $X$, the zero linear map fails unit preservation and is not a
Markov expectation operator. -/
theorem not_isMarkovExpectationOp_zero {X : Type*} [Nonempty X] :
    ¬ IsMarkovExpectationOp (0 : (X → ℝ) →ₗ[ℝ] (X → ℝ)) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  intro h
  have h1 := h.map_one x₀
  simp at h1

/-- Non-tautology witness: on any nontrivial state space $X$, there exists a linear operator on
$X \to \mathbb{R}$ that is not a Markov expectation operator. -/
theorem exists_not_isMarkovExpectationOp {X : Type*} [Nontrivial X] :
    ∃ K : (X → ℝ) →ₗ[ℝ] (X → ℝ), ¬ IsMarkovExpectationOp K :=
  ⟨0, not_isMarkovExpectationOp_zero⟩

end ProbabilityTheory

end MarkovExpectationWitnesses

section PolicyEvaluation

open Filter Topology

namespace ProbabilityTheory

variable {X A : Type*}

/-- One-step policy transition operator $(P_\pi f)(x) = (K_{\pi(x)} f)(x)$ on $X \to \mathbb{R}$
for an action-indexed family of linear operators $K_a$ ($a \in A$) and stationary deterministic
policy $\pi : X \to A$. -/
def policyTransitionOp (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (π : X → A) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun f x := K (π x) f x
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Definitional formula for `policyTransitionOp K π f`. -/
lemma policyTransitionOp_def (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (π : X → A) (f : X → ℝ) :
    policyTransitionOp K π f = fun x ↦ K (π x) f x :=
  rfl

/-- Pointwise evaluation of `policyTransitionOp K π` on a function `f` at state `x`. -/
@[simp, grind =]
lemma policyTransitionOp_apply (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (π : X → A) (f : X → ℝ) (x : X) :
    policyTransitionOp K π f x = K (π x) f x :=
  rfl

/-- If each $K_a$ ($a \in A$) is a Markov expectation operator, then so is the stationary policy
transition operator $P_\pi$. -/
theorem IsMarkovExpectationOp.policyTransitionOp {K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hK : ∀ a, IsMarkovExpectationOp (K a)) (π : X → A) :
    IsMarkovExpectationOp (ProbabilityTheory.policyTransitionOp K π) :=
  ⟨fun _ _ hfg x ↦ (hK (π x)).mono hfg x, fun x ↦ (hK (π x)).map_one x⟩

/-- One-step net reward $r_\mu(x, a) = r(x, a) - \mu\,c(x, a)$ at shadow price
$\mu \in \mathbb{R}$. -/
def netReward (r c : X → A → ℝ) (μ : ℝ) (x : X) (a : A) : ℝ :=
  r x a - μ * c x a

/-- Definitional formula for `netReward r c μ`. -/
lemma netReward_def (r c : X → A → ℝ) (μ : ℝ) :
    netReward r c μ = fun x a ↦ r x a - μ * c x a :=
  rfl

/-- Pointwise evaluation of `netReward r c μ` at state `x` and action `a`. -/
@[simp, grind =]
lemma netReward_apply (r c : X → A → ℝ) (μ : ℝ) (x : X) (a : A) :
    netReward r c μ x a = r x a - μ * c x a :=
  rfl

/-- At zero shadow price $\mu = 0$, `netReward r c 0` reduces to the raw reward `r`. -/
@[simp]
lemma netReward_zero_price (r c : X → A → ℝ) :
    netReward r c 0 = r := by
  ext x a
  simp [netReward_apply]

/-- Discounted policy evaluation operator
$(\mathcal{T}_\gamma^\pi f)(x) = u(x, \pi(x)) + \gamma\,(K_{\pi(x)} f)(x)$ on $X \to \mathbb{R}$. -/
def policyEvalOp (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (u : X → A → ℝ) (γ : ℝ) (π : X → A) (f : X → ℝ)
    (x : X) : ℝ :=
  u x (π x) + γ * K (π x) f x

/-- Definitional formula for `policyEvalOp K u γ π f`. -/
lemma policyEvalOp_def (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (u : X → A → ℝ) (γ : ℝ) (π : X → A)
    (f : X → ℝ) :
    policyEvalOp K u γ π f = fun x ↦ u x (π x) + γ * K (π x) f x :=
  rfl

/-- Pointwise evaluation of `policyEvalOp K u γ π f` at state `x`. -/
@[simp, grind =]
lemma policyEvalOp_apply (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (u : X → A → ℝ) (γ : ℝ) (π : X → A)
    (f : X → ℝ) (x : X) :
    policyEvalOp K u γ π f x = u x (π x) + γ * K (π x) f x :=
  rfl

/-- Discounted state-action $Q$-value $Q_\gamma(x, a; f) = u(x, a) + \gamma\,(K_a f)(x)$. -/
def policyQValue (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (u : X → A → ℝ) (γ : ℝ) (f : X → ℝ) (x : X)
    (a : A) : ℝ :=
  u x a + γ * K a f x

/-- Definitional formula for `policyQValue K u γ f`. -/
lemma policyQValue_def (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (u : X → A → ℝ) (γ : ℝ) (f : X → ℝ) :
    policyQValue K u γ f = fun x a ↦ u x a + γ * K a f x :=
  rfl

/-- Pointwise evaluation of `policyQValue K u γ f` at state `x` and action `a`. -/
@[simp, grind =]
lemma policyQValue_apply (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (u : X → A → ℝ) (γ : ℝ) (f : X → ℝ)
    (x : X) (a : A) :
    policyQValue K u γ f x a = u x a + γ * K a f x :=
  rfl

/-- Evaluation of `policyEvalOp K u γ π f` at state `x` equals `policyQValue K u γ f x (π x)`. -/
lemma policyEvalOp_eq_policyQValue (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (u : X → A → ℝ) (γ : ℝ)
    (π : X → A) (f : X → ℝ) (x : X) :
    policyEvalOp K u γ π f x = policyQValue K u γ f x (π x) :=
  rfl

/-- Binary-action marginal action value
$v_\gamma(x; f) = Q_\gamma(x, \mathrm{true}; f) - Q_\gamma(x, \mathrm{false}; f)$ of action
$\mathrm{true}$ relative to action $\mathrm{false}$ on action space $\mathrm{Bool}$. -/
def marginalPolicyQValue (K : Bool → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (u : X → Bool → ℝ) (γ : ℝ)
    (f : X → ℝ) (x : X) : ℝ :=
  policyQValue K u γ f x true - policyQValue K u γ f x false

/-- Definitional formula for `marginalPolicyQValue K u γ f`. -/
lemma marginalPolicyQValue_def (K : Bool → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (u : X → Bool → ℝ) (γ : ℝ)
    (f : X → ℝ) :
    marginalPolicyQValue K u γ f =
      fun x ↦ policyQValue K u γ f x true - policyQValue K u γ f x false :=
  rfl

/-- Pointwise evaluation of `marginalPolicyQValue K u γ f` at state `x`. -/
@[simp, grind =]
lemma marginalPolicyQValue_apply (K : Bool → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (u : X → Bool → ℝ) (γ : ℝ)
    (f : X → ℝ) (x : X) :
    marginalPolicyQValue K u γ f x =
      policyQValue K u γ f x true - policyQValue K u γ f x false :=
  rfl

/-- Explicit payoff-and-continuation difference decomposition of the binary marginal action value
$v_\gamma(x; f) = (u(x, \mathrm{true}) - u(x, \mathrm{false})) +
\gamma\,((K_{\mathrm{true}} f)(x) - (K_{\mathrm{false}} f)(x))$. -/
theorem marginalPolicyQValue_eq_sub_add_mul_sub (K : Bool → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (u : X → Bool → ℝ) (γ : ℝ) (f : X → ℝ) (x : X) :
    marginalPolicyQValue K u γ f x =
      (u x true - u x false) + γ * (K true f x - K false f x) := by
  simp only [marginalPolicyQValue_apply, policyQValue_apply]
  ring

/-- Reward-resource linearity of discounted policy evaluation fixed points: if
$\mathcal{T}_{\gamma, r}^\pi F = F$ and $\mathcal{T}_{\gamma, c}^\pi G = G$, then
$V_\mu(x) = F(x) - \mu\,G(x)$ satisfies $\mathcal{T}_{\gamma, r_\mu}^\pi V_\mu = V_\mu$. -/
theorem policyEvalOp_netReward_sub (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (r c : X → A → ℝ) (γ μ : ℝ)
    (π : X → A) {F G : X → ℝ} (hF : policyEvalOp K r γ π F = F)
    (hG : policyEvalOp K c γ π G = G) :
    policyEvalOp K (netReward r c μ) γ π (fun x ↦ F x - μ * G x) = fun x ↦ F x - μ * G x := by
  ext x
  have hFx := congr_fun hF x
  have hGx := congr_fun hG x
  simp only [policyEvalOp_apply, netReward_apply] at hFx hGx ⊢
  rw [show (fun y ↦ F y - μ * G y) = F - μ • G from rfl, map_sub, map_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, ← hFx, ← hGx]
  ring

/-- Shadow-price linearity of discounted state-action $Q$-values:
$Q_{\gamma, r_\mu}(x, a; F - \mu G) = Q_{\gamma, r}(x, a; F) - \mu\,Q_{\gamma, c}(x, a; G)$. -/
theorem policyQValue_netReward_sub (K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (r c : X → A → ℝ) (γ μ : ℝ)
    (F G : X → ℝ) (x : X) (a : A) :
    policyQValue K (netReward r c μ) γ (fun y ↦ F y - μ * G y) x a =
      policyQValue K r γ F x a - μ * policyQValue K c γ G x a := by
  simp only [policyQValue_apply, netReward_apply]
  rw [show (fun y ↦ F y - μ * G y) = F - μ • G from rfl, map_sub, map_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- Shadow-price linearity of binary marginal action values:
$v_{\gamma, r_\mu}(x; F - \mu G) = v_{\gamma, r}(x; F) - \mu\,v_{\gamma, c}(x; G)$. -/
theorem marginalPolicyQValue_netReward_sub (K : Bool → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (r c : X → Bool → ℝ) (γ μ : ℝ) (F G : X → ℝ) (x : X) :
    marginalPolicyQValue K (netReward r c μ) γ (fun y ↦ F y - μ * G y) x =
      marginalPolicyQValue K r γ F x - μ * marginalPolicyQValue K c γ G x := by
  simp only [marginalPolicyQValue_apply, policyQValue_netReward_sub]
  ring

/-- Superharmonic comparison principle for a Markov expectation operator $P$ when
$0 \le \gamma < 1$: if $f(x) - g(x) \le \gamma\,(P(f - g))(x)$ and $f(x) - g(x) \le M$ for all
$x \in X$, then $f(x) \le g(x)$ for all $x \in X$. -/
theorem le_of_sub_le_mul_markovExpectationOp {P : (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hP : IsMarkovExpectationOp P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {f g : X → ℝ}
    (hstep : ∀ x : X, f x - g x ≤ γ * P (f - g) x) {M : ℝ} (hM : ∀ x : X, f x - g x ≤ M)
    (x : X) : f x ≤ g x := by
  have hiter : ∀ n : ℕ, ∀ y : X, f y - g y ≤ γ ^ n * max M 0 := fun n ↦ by
    induction n with
    | zero =>
      intro y
      simpa only [pow_zero, one_mul] using (hM y).trans (le_max_left M 0)
    | succ n ih =>
      intro y
      have hmono := hP.mono ih y
      rw [hP.map_const] at hmono
      calc
        f y - g y ≤ γ * P (f - g) y := hstep y
        _ ≤ γ * (γ ^ n * max M 0) := mul_le_mul_of_nonneg_left hmono hγ₀
        _ = γ ^ (n + 1) * max M 0 := by rw [pow_succ', mul_assoc]
  have hlim : Tendsto (fun n : ℕ ↦ γ ^ n * max M 0) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const (max M 0)
  linarith [ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hiter n x)]

/-- Uniqueness of fixed points of $\mathcal{T}_\gamma^\pi$ up to uniformly bounded differences when
$0 \le \gamma < 1$. -/
theorem eq_of_policyEvalOp_fixedPt {K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hK : ∀ a, IsMarkovExpectationOp (K a)) {u : X → A → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : X → A} {f₁ f₂ : X → ℝ} (hf₁ : policyEvalOp K u γ π f₁ = f₁)
    (hf₂ : policyEvalOp K u γ π f₂ = f₂) {M : ℝ} (hM : ∀ x, |f₁ x - f₂ x| ≤ M) : f₁ = f₂ := by
  have hP := IsMarkovExpectationOp.policyTransitionOp hK π
  have hle : ∀ g₁ g₂ : X → ℝ, policyEvalOp K u γ π g₁ = g₁ → policyEvalOp K u γ π g₂ = g₂ →
      (∀ y, g₁ y - g₂ y ≤ M) → ∀ x, g₁ x ≤ g₂ x := by
    intro g₁ g₂ hg₁ hg₂ hMg x
    refine le_of_sub_le_mul_markovExpectationOp hP hγ₀ hγ₁ (fun y ↦ ?_) hMg x
    have h1 := congr_fun hg₁ y
    have h2 := congr_fun hg₂ y
    simp only [policyEvalOp_apply, policyTransitionOp_apply, map_sub, Pi.sub_apply] at h1 h2 ⊢
    linarith
  ext x
  exact le_antisymm
    (hle f₁ f₂ hf₁ hf₂ (fun y ↦ (le_abs_self _).trans (hM y)) x)
    (hle f₂ f₁ hf₂ hf₁ (fun y ↦ by linarith [(abs_sub_le_iff.mp (hM y)).2]) x)

/-- Centered bias identity: when $\gamma \ne 1$ and $\mathcal{T}_\gamma^\pi F = F$, for any scalar
$g \in \mathbb{R}$ the centered bias $H_\gamma(x) = F(x) - g / (1 - \gamma)$ satisfies
$g + H_\gamma(x) = u(x, \pi(x)) + \gamma\,(K_{\pi(x)} H_\gamma)(x)$. -/
theorem centeredBias_policyEvalOp_eq {K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hK : ∀ a, IsMarkovExpectationOp (K a)) {u : X → A → ℝ} {γ g : ℝ} (hγ : γ ≠ 1) {π : X → A}
    {F : X → ℝ} (hF : policyEvalOp K u γ π F = F) (x : X) :
    g + (F x - g / (1 - γ)) = u x (π x) + γ * K (π x) (fun y ↦ F y - g / (1 - γ)) x := by
  have hFx := congr_fun hF x
  simp only [policyEvalOp_apply] at hFx
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  rw [(hK (π x)).map_sub_const F (g / (1 - γ)) x, ← hFx]
  field_simp [h1γ]
  ring

/-- Invariance of the binary marginal action value under subtracting any scalar constant
$c \in \mathbb{R}$ from the continuation function. -/
lemma marginalPolicyQValue_sub_const {K : Bool → (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hK : ∀ a, IsMarkovExpectationOp (K a)) (u : X → Bool → ℝ) (γ c : ℝ) (F : X → ℝ) (x : X) :
    marginalPolicyQValue K u γ (fun y ↦ F y - c) x = marginalPolicyQValue K u γ F x := by
  simp only [marginalPolicyQValue_apply, policyQValue_apply]
  rw [(hK true).map_sub_const F c x, (hK false).map_sub_const F c x]
  ring

/-- Cancellation of the gain pole $g / (1 - \gamma)$ in the binary marginal action value:
$v_\gamma(x; F) = v_\gamma(x; F - g / (1 - \gamma))$. -/
theorem discountedMarginal_eq_centeredBias {K : Bool → (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hK : ∀ a, IsMarkovExpectationOp (K a)) (u : X → Bool → ℝ) (γ g : ℝ) (F : X → ℝ) (x : X) :
    marginalPolicyQValue K u γ F x =
      marginalPolicyQValue K u γ (fun y ↦ F y - g / (1 - γ)) x :=
  (marginalPolicyQValue_sub_const hK u γ (g / (1 - γ)) F x).symm

/-- Vanishing-discount policy Poisson equation limit as $\gamma \to 1^-$: if
$\mathcal{T}_\gamma^\pi F_\gamma = F_\gamma$ eventually in $\mathcal{N}_{<}(1)$ and the centered
bias $H_\gamma = F_\gamma - g / (1 - \gamma)$ satisfies $H_\gamma(x) \to h(x)$ and
$(K_{\pi(x)} H_\gamma)(x) \to (K_{\pi(x)} h)(x)$ along $\mathcal{N}_{<}(1)$, then
$g + h(x) = u(x, \pi(x)) + (K_{\pi(x)} h)(x)$. -/
theorem tendsto_policyPoisson_of_centeredBias {K : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hK : ∀ a, IsMarkovExpectationOp (K a)) {u : X → A → ℝ} {g : ℝ} {π : X → A} {F : ℝ → X → ℝ}
    {h : X → ℝ} (hF : ∀ᶠ γ in 𝓝[<] (1 : ℝ), policyEvalOp K u γ π (F γ) = F γ) (x : X)
    (hH : Tendsto (fun γ : ℝ ↦ F γ x - g / (1 - γ)) (𝓝[<] (1 : ℝ)) (𝓝 (h x)))
    (hKH : Tendsto (fun γ : ℝ ↦ K (π x) (fun y ↦ F γ y - g / (1 - γ)) x)
      (𝓝[<] (1 : ℝ)) (𝓝 (K (π x) h x))) :
    g + h x = u x (π x) + K (π x) h x := by
  have hγ_lim : Tendsto (fun γ : ℝ ↦ γ) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlhs : Tendsto (fun γ : ℝ ↦ g + (F γ x - g / (1 - γ))) (𝓝[<] (1 : ℝ)) (𝓝 (g + h x)) :=
    tendsto_const_nhds.add hH
  have hrhs : Tendsto (fun γ : ℝ ↦ u x (π x) + γ * K (π x) (fun y ↦ F γ y - g / (1 - γ)) x)
      (𝓝[<] (1 : ℝ)) (𝓝 (u x (π x) + K (π x) h x)) := by
    simpa only [one_mul] using tendsto_const_nhds.add (hγ_lim.mul hKH)
  have heq : (fun γ : ℝ ↦ g + (F γ x - g / (1 - γ))) =ᶠ[𝓝[<] (1 : ℝ)]
      fun γ : ℝ ↦ u x (π x) + γ * K (π x) (fun y ↦ F γ y - g / (1 - γ)) x := by
    filter_upwards [self_mem_nhdsWithin, hF] with γ hγlt hFγ
    exact centeredBias_policyEvalOp_eq hK (ne_of_lt hγlt) hFγ x
  exact tendsto_nhds_unique hlhs (hrhs.congr' heq.symm)

/-- Vanishing-discount limit of the binary marginal action value as $\gamma \to 1^-$ when
$(K_a H_\gamma)(x) \to (K_a h)(x)$ along $\mathcal{N}_{<}(1)$ for $a \in \{\mathrm{false},
\mathrm{true}\}$. -/
theorem tendsto_marginal_of_centeredBias {K : Bool → (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hK : ∀ a, IsMarkovExpectationOp (K a)) {u : X → Bool → ℝ} {g : ℝ} {F : ℝ → X → ℝ}
    {h : X → ℝ} (x : X)
    (hKa : ∀ a : Bool,
      Tendsto (fun γ : ℝ ↦ K a (fun y ↦ F γ y - g / (1 - γ)) x) (𝓝[<] (1 : ℝ)) (𝓝 (K a h x))) :
    Tendsto (fun γ : ℝ ↦ marginalPolicyQValue K u γ (F γ) x) (𝓝[<] (1 : ℝ))
      (𝓝 ((u x true - u x false) + (K true h x - K false h x))) := by
  have hγ_lim : Tendsto (fun γ : ℝ ↦ γ) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun γ : ℝ ↦ marginalPolicyQValue K u γ (fun y ↦ F γ y - g / (1 - γ)) x)
      (𝓝[<] (1 : ℝ)) (𝓝 ((u x true - u x false) + (K true h x - K false h x))) := by
    simp only [marginalPolicyQValue_apply, policyQValue_apply]
    have htarget : (u x true - u x false) + (K true h x - K false h x) =
        (u x true + 1 * K true h x) - (u x false + 1 * K false h x) := by ring
    rw [htarget]
    exact (tendsto_const_nhds.add (hγ_lim.mul (hKa true))).sub
      (tendsto_const_nhds.add (hγ_lim.mul (hKa false)))
  exact hlim.congr fun γ ↦ (discountedMarginal_eq_centeredBias hK u γ g (F γ) x).symm

end ProbabilityTheory

end PolicyEvaluation
