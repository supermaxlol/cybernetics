/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Optimization/FeedbackLinearization/Basic.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Geometry.Manifold.Diffeomorph

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lie Derivatives, Nonlinear Relative Degree, and Feedback-Linearizing Coordinates

Foundational differential-geometric control infrastructure for single-input single-output (SISO)
control-affine systems $\dot{x} = f(x) + g(x) u$, $y = h(x)$ on real normed vector spaces:

1. **Lie derivatives (`Dynamics.lieDeriv`, `Dynamics.iteratedLieDeriv`)**: directional derivative
   $L_V \varphi(x) := D\varphi(x)[V(x)]$, algebraic and analytic calculus (`lieDeriv_const`,
   `lieDeriv_id`, `lieDeriv_zero_field`, `lieDeriv_clm`, `lieDeriv_add`, `lieDeriv_sub`,
   `lieDeriv_neg`, `lieDeriv_const_smul`, `lieDeriv_mul`, `lieDeriv_sqrt`), regularity propagation
   on open sets (`contDiffOn_lieDeriv`, `contDiffOn_iteratedLieDeriv`,
   `differentiableAt_lieDeriv`, `differentiableAt_iteratedLieDeriv_of_contDiffOn`), and the
   control-affine trajectory chain rule (`hasDerivAt_comp_of_hasDerivAt_add_smul`).
2. **Open-set diffeomorphisms (`Diffeomorph.ofContDiffOn`)**: constructs a $C^n$ diffeomorphism
   $U \simeqₘ^n⟮\mathcal{I}(\mathbb{R}, E), \mathcal{I}(\mathbb{R}, F)⟯ V$ between open subsets
   $U \subseteq E$ and $V \subseteq F$ from mutually inverse $C^n$ maps on $U$ and $V$, with
   `@[simp, grind =]` coercion evaluation lemmas `Diffeomorph.coe_ofContDiffOn_apply` and
   `Diffeomorph.coe_ofContDiffOn_symm_apply`.
3. **Nonlinear relative degree and feedback linearization
   (`Dynamics.HasNonlinearRelativeDegreeOn`, `Dynamics.normalOutputCoord`,
   `Dynamics.feedbackLinearizingInput`)**: relative degree $r \ge 1$ on $U \subseteq E$,
   uniqueness on nonempty domains (`Dynamics.HasNonlinearRelativeDegreeOn.unique`),
   output-derivative normal coordinates $H(x)_i = L_f^i h(x)$ ($0 \le i < r$), the
   decoupling-canceling linearizing input
   $u_{\mathrm{lin}}(x, \nu) = (L_g L_f^{r-1} h(x))^{-1}(-L_f^r h(x) + \nu)$, exact
   integrator-chain trajectory derivatives (`Dynamics.hasDerivAt_normalOutputCoord_lt`,
   `Dynamics.hasDerivAt_normalOutputCoord_last`,
   `Dynamics.hasDerivAt_normalOutputCoord_feedbackLinearizing`), and identification of output
   time derivatives with iterated Lie derivatives
   (`Dynamics.iteratedDeriv_comp_eq_iteratedLieDeriv_of_hasNonlinearRelativeDegreeOn`).
4. **Concrete non-vacuity and sharpness witnesses on `Fin 2 → ℝ`**:
   a positive relative-degree-$2$ input-output linearizing witness (including explicit
   diffeomorphism and trajectory verification) and a negative relative-degree-$1$ sharpness
   witness.

## Main declarations

* `Dynamics.lieDeriv`, `Dynamics.lieDeriv_def`, `Dynamics.lieDeriv_const`, `Dynamics.lieDeriv_id`,
  `Dynamics.lieDeriv_zero_field`, `Dynamics.lieDeriv_clm`, `Dynamics.lieDeriv_add`,
  `Dynamics.lieDeriv_sub`, `Dynamics.lieDeriv_neg`, `Dynamics.lieDeriv_const_smul`,
  `Dynamics.lieDeriv_mul`, `Dynamics.lieDeriv_sqrt`, `Dynamics.contDiffOn_lieDeriv`,
  `Dynamics.differentiableAt_lieDeriv`, `Dynamics.hasDerivAt_comp_of_hasDerivAt_add_smul`.
* `Dynamics.iteratedLieDeriv`, `Dynamics.iteratedLieDeriv_zero`, `Dynamics.iteratedLieDeriv_succ`,
  `Dynamics.iteratedLieDeriv_one`, `Dynamics.iteratedLieDeriv_two`,
  `Dynamics.contDiffOn_iteratedLieDeriv`,
  `Dynamics.differentiableAt_iteratedLieDeriv_of_contDiffOn`.
* `Diffeomorph.ofContDiffOn`, `Diffeomorph.coe_ofContDiffOn_apply`,
  `Diffeomorph.coe_ofContDiffOn_symm_apply`.
* `Dynamics.HasNonlinearRelativeDegreeOn`, `Dynamics.hasNonlinearRelativeDegreeOn_def`,
  `Dynamics.hasNonlinearRelativeDegreeOn_iff`, `Dynamics.HasNonlinearRelativeDegreeOn.pos`,
  `Dynamics.HasNonlinearRelativeDegreeOn.lieDeriv_g_eq_zero`,
  `Dynamics.HasNonlinearRelativeDegreeOn.decoupling_ne_zero`,
  `Dynamics.HasNonlinearRelativeDegreeOn.unique`.
* `Dynamics.normalOutputCoord`, `Dynamics.feedbackLinearizingInput`,
  `Dynamics.hasDerivAt_normalOutputCoord_lt`, `Dynamics.hasDerivAt_normalOutputCoord_last`,
  `Dynamics.hasDerivAt_normalOutputCoord_feedbackLinearizing`,
  `Dynamics.iteratedDeriv_comp_eq_iteratedLieDeriv_of_hasNonlinearRelativeDegreeOn`.
* `Dynamics.witnessNonlinearPlantDrift`, `Dynamics.witnessNonlinearPlantInput`,
  `Dynamics.witnessNonlinearPlantOutput`, `Dynamics.witnessNonlinearPlant_relDegTwo`,
  `Dynamics.witnessNonlinearPlant_linearizes`,
  `Dynamics.witnessSharpRelDegOne_hasRelativeDegreeOne`,
  `Dynamics.witnessSharpRelDegOne_not_hasRelativeDegreeTwo`.
-/


open scoped ContDiff Manifold Topology

/-! ### Open-Set Diffeomorphisms from `ContDiffOn` Maps -/

namespace Diffeomorph

section OfContDiffOn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Construct a $C^n$ diffeomorphism between open subsets `U : Opens E` and `V : Opens F` from
two maps `f : E → F` and `g : F → E` that map `U` into `V` and `V` into `U`, are mutual inverses
on `U` and `V`, and satisfy `ContDiffOn ℝ n f U` and `ContDiffOn ℝ n g V`. -/
def ofContDiffOn {n : ℕ∞ω} (U : TopologicalSpace.Opens E) (V : TopologicalSpace.Opens F)
    (f : E → F) (g : F → E) (hfU : ∀ x ∈ U, f x ∈ V) (hgV : ∀ y ∈ V, g y ∈ U)
    (hleft : ∀ x ∈ U, g (f x) = x) (hright : ∀ y ∈ V, f (g y) = y)
    (hf : ContDiffOn ℝ n f U) (hg : ContDiffOn ℝ n g V) :
    U ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ V where
  toFun x := ⟨f x.1, hfU x.1 x.2⟩
  invFun y := ⟨g y.1, hgV y.1 y.2⟩
  left_inv x := Subtype.ext (hleft x.1 x.2)
  right_inv y := Subtype.ext (hright y.1 y.2)
  contMDiff_toFun x := by
    change ChartedSpace.LiftPropWithinAt (ContDiffWithinAtProp 𝓘(ℝ, E) 𝓘(ℝ, F) n)
      (fun u : U ↦ (⟨f u.1, hfU u.1 u.2⟩ : V)) Set.univ x
    rw [← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
    change ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) n (fun u : U ↦ f u.1) x
    rw [contMDiffAt_subtype_iff, contMDiffAt_iff_contDiffAt]
    exact hf.contDiffAt (U.isOpen.mem_nhds x.2)
  contMDiff_invFun y := by
    change ChartedSpace.LiftPropWithinAt (ContDiffWithinAtProp 𝓘(ℝ, F) 𝓘(ℝ, E) n)
      (fun v : V ↦ (⟨g v.1, hgV v.1 v.2⟩ : U)) Set.univ y
    rw [← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
    change ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) n (fun v : V ↦ g v.1) y
    rw [contMDiffAt_subtype_iff, contMDiffAt_iff_contDiffAt]
    exact hg.contDiffAt (V.isOpen.mem_nhds y.2)

/-- Underlying-space evaluation of `Diffeomorph.ofContDiffOn`. -/
@[simp, grind =]
theorem coe_ofContDiffOn_apply {n : ℕ∞ω} (U : TopologicalSpace.Opens E)
    (V : TopologicalSpace.Opens F) (f : E → F) (g : F → E)
    (hfU : ∀ x ∈ U, f x ∈ V) (hgV : ∀ y ∈ V, g y ∈ U)
    (hleft : ∀ x ∈ U, g (f x) = x) (hright : ∀ y ∈ V, f (g y) = y)
    (hf : ContDiffOn ℝ n f U) (hg : ContDiffOn ℝ n g V) (x : U) :
    ((ofContDiffOn U V f g hfU hgV hleft hright hf hg x : V) : F) = f x := rfl

/-- Underlying-space evaluation of the inverse of `Diffeomorph.ofContDiffOn`. -/
@[simp, grind =]
theorem coe_ofContDiffOn_symm_apply {n : ℕ∞ω} (U : TopologicalSpace.Opens E)
    (V : TopologicalSpace.Opens F) (f : E → F) (g : F → E)
    (hfU : ∀ x ∈ U, f x ∈ V) (hgV : ∀ y ∈ V, g y ∈ U)
    (hleft : ∀ x ∈ U, g (f x) = x) (hright : ∀ y ∈ V, f (g y) = y)
    (hf : ContDiffOn ℝ n f U) (hg : ContDiffOn ℝ n g V) (y : V) :
    (((ofContDiffOn U V f g hfU hgV hleft hright hf hg).symm y : U) : E) = g y := rfl

end OfContDiffOn

end Diffeomorph

namespace Dynamics

/-! ### Lie Derivatives and Iterated Lie Derivatives -/

section LieDeriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Lie derivative of a map `φ : E → F` along a vector field `V : E → E` at `x : E`, defined
using the Fréchet derivative: `L_V φ(x) = Dφ(x)[V(x)]`. -/
noncomputable def lieDeriv (V : E → E) (φ : E → F) (x : E) : F :=
  fderiv ℝ φ x (V x)

/-- Definitional unfolding of `Dynamics.lieDeriv`. -/
theorem lieDeriv_def (V : E → E) (φ : E → F) (x : E) :
    lieDeriv V φ x = fderiv ℝ φ x (V x) := rfl

/-- The Lie derivative of a constant function vanishes identically. -/
@[simp, grind =]
theorem lieDeriv_const (V : E → E) (c : F) (x : E) :
    lieDeriv V (Function.const E c) x = 0 := by
  simp [lieDeriv_def]

/-- The Lie derivative of a constant lambda vanishes identically. -/
@[simp]
theorem lieDeriv_fun_const (V : E → E) (c : F) (x : E) :
    lieDeriv V (fun _ ↦ c) x = 0 := by
  simp [lieDeriv_def]

/-- The Lie derivative of the zero function vanishes identically. -/
@[simp, grind =]
theorem lieDeriv_zero (V : E → E) (x : E) :
    lieDeriv V (0 : E → F) x = 0 := by
  simp [lieDeriv_def]

/-- The Lie derivative of the identity map `id : E → E` along `V` is `V`. -/
@[simp, grind =]
theorem lieDeriv_id (V : E → E) (x : E) :
    lieDeriv V id x = V x := by
  simp [lieDeriv_def]

/-- The Lie derivative of `fun y ↦ y` along `V` is `V`. -/
@[simp, grind =]
theorem lieDeriv_fun_id (V : E → E) (x : E) :
    lieDeriv V (fun y ↦ y) x = V x := by
  simp [lieDeriv_def]

/-- The Lie derivative along the zero vector field vanishes identically. -/
@[simp, grind =]
theorem lieDeriv_zero_field (φ : E → F) (x : E) :
    lieDeriv 0 φ x = 0 := by
  simp [lieDeriv_def]

/-- The Lie derivative along `fun _ ↦ 0` vanishes identically. -/
@[simp, grind =]
theorem lieDeriv_fun_zero_field (φ : E → F) (x : E) :
    lieDeriv (fun _ ↦ 0) φ x = 0 := by
  simp [lieDeriv_def]

/-- The Lie derivative of a continuous linear map `L : E →L[ℝ] F` along `V` is `L (V x)`. -/
@[simp, grind =]
theorem lieDeriv_clm (V : E → E) (L : E →L[ℝ] F) (x : E) :
    lieDeriv V L x = L (V x) := by
  simp [lieDeriv_def]

/-- The Lie derivative of a coordinate projection `fun y : ι → F ↦ y i` along `V` is `V x i`. -/
@[simp]
theorem lieDeriv_apply {ι : Type*} [Fintype ι] (V : (ι → F) → (ι → F)) (i : ι) (x : ι → F) :
    lieDeriv V (fun y : ι → F ↦ y i) x = V x i := by
  have hp : HasFDerivAt (fun y : ι → F ↦ y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ F) i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ F) i).hasFDerivAt
  rw [lieDeriv_def, hp.fderiv, ContinuousLinearMap.proj_apply]

/-- Additivity of `Dynamics.lieDeriv` on Pi-added differentiable functions. -/
@[simp, grind =]
theorem lieDeriv_add {V : E → E} {φ ψ : E → F} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    lieDeriv V (φ + ψ) x = lieDeriv V φ x + lieDeriv V ψ x := by
  simp [lieDeriv_def, fderiv_add hφ hψ]

/-- Additivity of `Dynamics.lieDeriv` on pointwise sums of differentiable functions. -/
@[simp]
theorem lieDeriv_fun_add {V : E → E} {φ ψ : E → F} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    lieDeriv V (fun y ↦ φ y + ψ y) x = lieDeriv V φ x + lieDeriv V ψ x := by
  simp [lieDeriv_def, fderiv_fun_add hφ hψ]

/-- Subtractivity of `Dynamics.lieDeriv` on Pi-subtracted differentiable functions. -/
@[simp, grind =]
theorem lieDeriv_sub {V : E → E} {φ ψ : E → F} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    lieDeriv V (φ - ψ) x = lieDeriv V φ x - lieDeriv V ψ x := by
  simp [lieDeriv_def, fderiv_sub hφ hψ]

/-- Subtractivity of `Dynamics.lieDeriv` on pointwise differences of differentiable functions. -/
@[simp]
theorem lieDeriv_fun_sub {V : E → E} {φ ψ : E → F} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    lieDeriv V (fun y ↦ φ y - ψ y) x = lieDeriv V φ x - lieDeriv V ψ x := by
  simp [lieDeriv_def, fderiv_fun_sub hφ hψ]

/-- Negation equivariance of `Dynamics.lieDeriv` on `-φ` (unconditional). -/
@[simp, grind =]
theorem lieDeriv_neg (V : E → E) (φ : E → F) (x : E) :
    lieDeriv V (-φ) x = -lieDeriv V φ x := by
  simp [lieDeriv_def, fderiv_neg]

/-- Negation equivariance of `Dynamics.lieDeriv` on `fun y ↦ -φ y` (unconditional). -/
@[simp]
theorem lieDeriv_fun_neg (V : E → E) (φ : E → F) (x : E) :
    lieDeriv V (fun y ↦ -φ y) x = -lieDeriv V φ x := by
  simp [lieDeriv_def]

/-- Real scalar equivariance of `Dynamics.lieDeriv` on `c • φ` (unconditional). -/
@[simp, grind =]
theorem lieDeriv_const_smul (V : E → E) (c : ℝ) (φ : E → F) (x : E) :
    lieDeriv V (c • φ) x = c • lieDeriv V φ x := by
  have h : fderiv ℝ (c • φ) x = c • fderiv ℝ φ x := congrFun (fderiv_const_smul_field c) x
  simpa [lieDeriv_def] using congrArg (fun L : E →L[ℝ] F ↦ L (V x)) h

/-- Real scalar equivariance of `Dynamics.lieDeriv` on `fun y ↦ c • φ y` (unconditional). -/
@[simp]
theorem lieDeriv_fun_const_smul (V : E → E) (c : ℝ) (φ : E → F) (x : E) :
    lieDeriv V (fun y ↦ c • φ y) x = c • lieDeriv V φ x :=
  lieDeriv_const_smul V c φ x

/-- Real scalar multiplication rule for `Dynamics.lieDeriv` on scalar functions (unconditional). -/
@[simp]
theorem lieDeriv_fun_const_mul (V : E → E) (c : ℝ) (φ : E → ℝ) (x : E) :
    lieDeriv V (fun y ↦ c * φ y) x = c * lieDeriv V φ x :=
  lieDeriv_const_smul V c φ x

/-- Product rule for `Dynamics.lieDeriv` on Pi-multiplied differentiable scalar functions. -/
@[simp, grind =]
theorem lieDeriv_mul {V : E → E} {φ ψ : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    lieDeriv V (φ * ψ) x = lieDeriv V φ x * ψ x + φ x * lieDeriv V ψ x := by
  simp [lieDeriv_def, fderiv_mul hφ hψ]
  ring

/-- Product rule for `Dynamics.lieDeriv` on pointwise products of differentiable scalar
functions. -/
@[simp]
theorem lieDeriv_fun_mul {V : E → E} {φ ψ : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    lieDeriv V (fun y ↦ φ y * ψ y) x = lieDeriv V φ x * ψ x + φ x * lieDeriv V ψ x :=
  lieDeriv_mul hφ hψ

/-- Power rule for `Dynamics.lieDeriv` on differentiable scalar-valued functions. -/
@[simp]
theorem lieDeriv_pow {V : E → E} {φ : E → ℝ} {x : E} (k : ℕ) (hφ : DifferentiableAt ℝ φ x) :
    lieDeriv V (fun y ↦ φ y ^ k) x = (k : ℝ) * φ x ^ (k - 1) * lieDeriv V φ x := by
  simp [lieDeriv_def, fderiv_fun_pow k hφ, mul_assoc]

/-- Square-root chain rule for `Dynamics.lieDeriv` on `Real.sqrt ∘ φ` at points where
`φ x ≠ 0`. -/
@[simp, grind =]
theorem lieDeriv_sqrt {V : E → E} {φ : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hx : φ x ≠ 0) :
    lieDeriv V (Real.sqrt ∘ φ) x = lieDeriv V φ x / (2 * Real.sqrt (φ x)) := by
  change lieDeriv V (fun y ↦ Real.sqrt (φ y)) x = _
  simp [lieDeriv_def, fderiv_sqrt hφ hx, div_eq_inv_mul, mul_comm]

/-- Square-root chain rule for `Dynamics.lieDeriv` on `fun y ↦ Real.sqrt (φ y)` at points where
`φ x ≠ 0`. -/
@[simp]
theorem lieDeriv_fun_sqrt {V : E → E} {φ : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hx : φ x ≠ 0) :
    lieDeriv V (fun y ↦ Real.sqrt (φ y)) x = lieDeriv V φ x / (2 * Real.sqrt (φ x)) :=
  lieDeriv_sqrt hφ hx

/-- Regularity propagation for `Dynamics.lieDeriv`: on an open set `U`, if `V` is `C^m` and `φ` is
`C^n` with `m + 1 ≤ n`, then `lieDeriv V φ` is `C^m` on `U`. -/
theorem contDiffOn_lieDeriv {V : E → E} {φ : E → F} {U : Set E} {m n : ℕ∞ω}
    (hU : IsOpen U) (hV : ContDiffOn ℝ m V U) (hφ : ContDiffOn ℝ n φ U) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (lieDeriv V φ) U :=
  (hφ.fderiv_of_isOpen hU hmn).clm_apply hV

/-- Pointwise differentiability of `Dynamics.lieDeriv V φ` when `V` is differentiable at `x` and
`φ` is at least `C^2` at `x`. -/
theorem differentiableAt_lieDeriv {V : E → E} {φ : E → F} {x : E} {n : ℕ∞ω}
    (hV : DifferentiableAt ℝ V x) (hφ : ContDiffAt ℝ n φ x) (hn : 2 ≤ n) :
    DifferentiableAt ℝ (lieDeriv V φ) x := by
  have hf : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) hn).differentiableAt one_ne_zero
  exact hf.clm_apply hV

/-- Control-affine trajectory chain rule: if `x` satisfies `x'(t) = f(x t) + u • g(x t)` and `φ`
is differentiable at `x t`, then `s ↦ φ (x s)` has derivative
`lieDeriv f φ (x t) + u • lieDeriv g φ (x t)` at `t`. -/
theorem hasDerivAt_comp_of_hasDerivAt_add_smul {f g : E → E} {φ : E → F} {x : ℝ → E} {u t : ℝ}
    (hx : HasDerivAt x (f (x t) + u • g (x t)) t) (hφ : DifferentiableAt ℝ φ (x t)) :
    HasDerivAt (fun s ↦ φ (x s)) (lieDeriv f φ (x t) + u • lieDeriv g φ (x t)) t := by
  have hcomp := hφ.hasFDerivAt.comp_hasDerivAt t hx
  simpa only [Function.comp_def, lieDeriv_def, map_add, map_smul] using hcomp

/-- Drift-only specialization of `Dynamics.hasDerivAt_comp_of_hasDerivAt_add_smul`. -/
theorem hasDerivAt_comp_of_hasDerivAt {f : E → E} {φ : E → F} {x : ℝ → E} {t : ℝ}
    (hx : HasDerivAt x (f (x t)) t) (hφ : DifferentiableAt ℝ φ (x t)) :
    HasDerivAt (fun s ↦ φ (x s)) (lieDeriv f φ (x t)) t := by
  simpa [zero_smul, add_zero] using
    hasDerivAt_comp_of_hasDerivAt_add_smul (g := 0) (u := 0) (by simpa using hx) hφ

/-! ### Iterated Lie Derivatives -/

/-- The `k`-th iterated Lie derivative $L_V^k \varphi$ of `φ : E → F` along `V : E → E`, defined
recursively by $L_V^0 \varphi = \varphi$ and $L_V^{k+1} \varphi = L_V(L_V^k \varphi)$. -/
noncomputable def iteratedLieDeriv (V : E → E) : ℕ → (E → F) → E → F
  | 0, φ => φ
  | k + 1, φ => lieDeriv V (iteratedLieDeriv V k φ)

/-- Structural recursion characterization of `Dynamics.iteratedLieDeriv`. -/
theorem iteratedLieDeriv_def (V : E → E) (k : ℕ) (φ : E → F) :
    iteratedLieDeriv V k φ = Nat.rec φ (fun _ acc ↦ lieDeriv V acc) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iteratedLieDeriv, ih]

/-- Zeroth iterated Lie derivative is the function itself. -/
@[simp, grind =]
theorem iteratedLieDeriv_zero (V : E → E) (φ : E → F) :
    iteratedLieDeriv V 0 φ = φ := rfl

/-- Successor step for `Dynamics.iteratedLieDeriv`: $L_V^{k+1} \varphi = L_V (L_V^k \varphi)$. -/
@[simp, grind =]
theorem iteratedLieDeriv_succ (V : E → E) (k : ℕ) (φ : E → F) :
    iteratedLieDeriv V (k + 1) φ = lieDeriv V (iteratedLieDeriv V k φ) := rfl

/-- First iterated Lie derivative equals `Dynamics.lieDeriv`. -/
@[simp, grind =]
theorem iteratedLieDeriv_one (V : E → E) (φ : E → F) :
    iteratedLieDeriv V 1 φ = lieDeriv V φ := rfl

/-- Second iterated Lie derivative equals `lieDeriv V (lieDeriv V φ)`. -/
@[simp, grind =]
theorem iteratedLieDeriv_two (V : E → E) (φ : E → F) :
    iteratedLieDeriv V 2 φ = lieDeriv V (lieDeriv V φ) := rfl

/-- Commutation form of `Dynamics.iteratedLieDeriv`:
$L_V^{k+1} \varphi = L_V^k (L_V \varphi)$. -/
theorem iteratedLieDeriv_succ' (V : E → E) (k : ℕ) (φ : E → F) :
    iteratedLieDeriv V (k + 1) φ = iteratedLieDeriv V k (lieDeriv V φ) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iteratedLieDeriv_succ, ih, iteratedLieDeriv_succ]

/-- Equivalence of `Dynamics.iteratedLieDeriv` with function iteration `(lieDeriv V)^[k]`. -/
theorem iteratedLieDeriv_eq_iterate (V : E → E) (k : ℕ) (φ : E → F) :
    iteratedLieDeriv V k φ = (lieDeriv V)^[k] φ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iteratedLieDeriv_succ, ih, Function.iterate_succ_apply']

/-- Regularity propagation for `Dynamics.iteratedLieDeriv` on an open set `U`: if `φ` is `C^{nφ}`
with `m + k ≤ nφ`, and (whenever `k ≠ 0`) `V` is `C^{nV}` with `m + (k - 1) ≤ nV`, then
`iteratedLieDeriv V k φ` is `C^m` on `U`. -/
theorem contDiffOn_iteratedLieDeriv {V : E → E} {φ : E → F} {U : Set E} {m nV nφ : ℕ∞ω}
    (hU : IsOpen U) (hV : ContDiffOn ℝ nV V U) (hφ : ContDiffOn ℝ nφ φ U) :
    ∀ (k : ℕ), (k ≠ 0 → m + ((k - 1 : ℕ) : ℕ∞ω) ≤ nV) → m + (k : ℕ∞ω) ≤ nφ →
      ContDiffOn ℝ m (iteratedLieDeriv V k φ) U := by
  intro k hkV hkφ
  induction k generalizing m with
  | zero =>
    simpa only [iteratedLieDeriv_zero, Nat.cast_zero, add_zero] using hφ.of_le hkφ
  | succ k ih =>
    rw [iteratedLieDeriv_succ]
    have hmV : m ≤ nV :=
      le_trans (le_add_right le_rfl) (hkV (Nat.succ_ne_zero k))
    refine contDiffOn_lieDeriv hU (hV.of_le hmV) ?_ le_rfl
    refine ih ?_ ?_
    · intro hk0
      have hsucc : m + ((k : ℕ) : ℕ∞ω) ≤ nV := by
        simpa only [Nat.add_sub_cancel] using hkV (Nat.succ_ne_zero k)
      have hrewrite : m + 1 + ((k - 1 : ℕ) : ℕ∞ω) = m + ((k : ℕ) : ℕ∞ω) := by
        cases k with
        | zero => exact (hk0 rfl).elim
        | succ j =>
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          ac_rfl
      rw [hrewrite]
      exact hsucc
    · have hrewrite : m + 1 + (k : ℕ∞ω) = m + ((k + 1 : ℕ) : ℕ∞ω) := by
        simp only [Nat.cast_add, Nat.cast_one]
        ac_rfl
      rw [hrewrite]
      exact hkφ

/-- Pointwise differentiability of `iteratedLieDeriv V k φ` at `x ∈ U` on an open set `U` from
`ContDiffOn` bounds on `V` and `φ`. -/
theorem differentiableAt_iteratedLieDeriv_of_contDiffOn
    {V : E → E} {φ : E → F} {U : Set E} {nV nφ : ℕ∞ω} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hV : ContDiffOn ℝ nV V U) (hφ : ContDiffOn ℝ nφ φ U)
    (k : ℕ) (hkV : k ≠ 0 → (k : ℕ∞ω) ≤ nV) (hkφ : ((k + 1 : ℕ) : ℕ∞ω) ≤ nφ) :
    DifferentiableAt ℝ (iteratedLieDeriv V k φ) x := by
  have h1 : ContDiffOn ℝ 1 (iteratedLieDeriv V k φ) U := by
    refine contDiffOn_iteratedLieDeriv hU hV hφ k ?_ ?_
    · intro hk0
      have hk1 : (1 : ℕ∞ω) + ((k - 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) := by
        cases k with
        | zero => exact (hk0 rfl).elim
        | succ j =>
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_comm]
      rw [hk1]
      exact hkV hk0
    · simpa only [Nat.cast_add, Nat.cast_one, add_comm] using hkφ
  exact (h1.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero

end LieDeriv

/-! ### Nonlinear Relative Degree, Output Coordinates, and Linearization -/

section RelativeDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A SISO control-affine system $\dot{x} = f(x) + g(x) u$, $y = h(x)$ has **nonlinear relative
degree** $r$ on $U \subseteq E$ if $r > 0$, $L_g L_f^k h = 0$ on $U$ for all $k < r - 1$, and
the decoupling coefficient $L_g L_f^{r-1} h(x)$ is nonzero everywhere on $U$. -/
def HasNonlinearRelativeDegreeOn (f g : E → E) (h : E → ℝ) (U : Set E) (r : ℕ) : Prop :=
  0 < r ∧ (∀ k < r - 1, ∀ x ∈ U, lieDeriv g (iteratedLieDeriv f k h) x = 0) ∧
    (∀ x ∈ U, lieDeriv g (iteratedLieDeriv f (r - 1) h) x ≠ 0)

/-- Definitional unfolding of `Dynamics.HasNonlinearRelativeDegreeOn`. -/
theorem hasNonlinearRelativeDegreeOn_def (f g : E → E) (h : E → ℝ) (U : Set E) (r : ℕ) :
    HasNonlinearRelativeDegreeOn f g h U r =
      (0 < r ∧ (∀ k < r - 1, ∀ x ∈ U, lieDeriv g (iteratedLieDeriv f k h) x = 0) ∧
        (∀ x ∈ U, lieDeriv g (iteratedLieDeriv f (r - 1) h) x ≠ 0)) := rfl

/-- Characterization of `Dynamics.HasNonlinearRelativeDegreeOn`. -/
@[simp, grind =]
theorem hasNonlinearRelativeDegreeOn_iff (f g : E → E) (h : E → ℝ) (U : Set E) (r : ℕ) :
    HasNonlinearRelativeDegreeOn f g h U r ↔
      0 < r ∧ (∀ k < r - 1, ∀ x ∈ U, lieDeriv g (iteratedLieDeriv f k h) x = 0) ∧
        (∀ x ∈ U, lieDeriv g (iteratedLieDeriv f (r - 1) h) x ≠ 0) := Iff.rfl

/-- Relative degree is strictly positive. -/
theorem HasNonlinearRelativeDegreeOn.pos {f g : E → E} {h : E → ℝ} {U : Set E} {r : ℕ}
    (hr : HasNonlinearRelativeDegreeOn f g h U r) : 0 < r := hr.1

/-- Vanishing of `lieDeriv g (iteratedLieDeriv f k h)` on `U` for every `k < r - 1`. -/
theorem HasNonlinearRelativeDegreeOn.lieDeriv_g_eq_zero
    {f g : E → E} {h : E → ℝ} {U : Set E} {r : ℕ}
    (hr : HasNonlinearRelativeDegreeOn f g h U r) {k : ℕ} (hk : k < r - 1) {x : E} (hx : x ∈ U) :
    lieDeriv g (iteratedLieDeriv f k h) x = 0 :=
  hr.2.1 k hk x hx

/-- Nonvanishing of the decoupling coefficient `lieDeriv g (iteratedLieDeriv f (r - 1) h)` on
`U`. -/
theorem HasNonlinearRelativeDegreeOn.decoupling_ne_zero
    {f g : E → E} {h : E → ℝ} {U : Set E} {r : ℕ}
    (hr : HasNonlinearRelativeDegreeOn f g h U r) {x : E} (hx : x ∈ U) :
    lieDeriv g (iteratedLieDeriv f (r - 1) h) x ≠ 0 :=
  hr.2.2 x hx

/-- Relative degree restricts to any subset `V ⊆ U`. -/
theorem HasNonlinearRelativeDegreeOn.mono
    {f g : E → E} {h : E → ℝ} {U V : Set E} {r : ℕ}
    (hr : HasNonlinearRelativeDegreeOn f g h U r) (hVU : V ⊆ U) :
    HasNonlinearRelativeDegreeOn f g h V r :=
  ⟨hr.pos, fun _ hk _ hx ↦ hr.lieDeriv_g_eq_zero hk (hVU hx),
    fun _ hx ↦ hr.decoupling_ne_zero (hVU hx)⟩

/-- Uniqueness of nonlinear relative degree on any nonempty domain `U`. -/
theorem HasNonlinearRelativeDegreeOn.unique
    {f g : E → E} {h : E → ℝ} {U : Set E} {r₁ r₂ : ℕ}
    (hr₁ : HasNonlinearRelativeDegreeOn f g h U r₁)
    (hr₂ : HasNonlinearRelativeDegreeOn f g h U r₂) (hU : U.Nonempty) :
    r₁ = r₂ := by
  obtain ⟨x, hx⟩ := hU
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have h1pos := hr₁.pos
    exact absurd (hr₂.lieDeriv_g_eq_zero (by omega) hx) (hr₁.decoupling_ne_zero hx)
  · rfl
  · have h2pos := hr₂.pos
    exact absurd (hr₁.lieDeriv_g_eq_zero (by omega) hx) (hr₂.decoupling_ne_zero hx)

/-- The normal output-derivative coordinate map $H(x) \in \mathbb{R}^r$, given at index
$i \in \mathrm{Fin}\, r$ by $H(x)_i = L_f^i h(x)$. -/
noncomputable def normalOutputCoord (f : E → E) (h : E → ℝ) (r : ℕ) (x : E) (i : Fin r) : ℝ :=
  iteratedLieDeriv f i.1 h x

/-- Definitional unfolding of `Dynamics.normalOutputCoord`. -/
theorem normalOutputCoord_def (f : E → E) (h : E → ℝ) (r : ℕ) (x : E) (i : Fin r) :
    normalOutputCoord f h r x i = iteratedLieDeriv f i.1 h x := rfl

/-- Evaluation of `Dynamics.normalOutputCoord` at index `0` recovers the output `h x`. -/
@[simp, grind =]
theorem normalOutputCoord_zero (f : E → E) (h : E → ℝ) (r : ℕ) [NeZero r] (x : E) :
    normalOutputCoord f h r x 0 = h x := rfl

/-- Evaluation of `Dynamics.normalOutputCoord` at an explicit `Fin.mk` index. -/
@[simp, grind =]
theorem normalOutputCoord_mk (f : E → E) (h : E → ℝ) {r i : ℕ} (hi : i < r) (x : E) :
    normalOutputCoord f h r x ⟨i, hi⟩ = iteratedLieDeriv f i h x := rfl

/-- Regularity of the normal output-coordinate map `x ↦ normalOutputCoord f h r x` on an open set
`U`. -/
theorem contDiffOn_normalOutputCoord {f : E → E} {h : E → ℝ} {U : Set E} {r : ℕ}
    {m nV nφ : ℕ∞ω} (hU : IsOpen U) (hf : ContDiffOn ℝ nV f U) (hh : ContDiffOn ℝ nφ h U)
    (hmV : 1 < r → m + ((r - 2 : ℕ) : ℕ∞ω) ≤ nV) (hmφ : m + ((r - 1 : ℕ) : ℕ∞ω) ≤ nφ) :
    ContDiffOn ℝ m (normalOutputCoord f h r) U := by
  rw [contDiffOn_pi]
  intro i
  refine contDiffOn_iteratedLieDeriv hU hf hh i.1 ?_ ?_
  · intro hi0
    have hlt1 : 1 < r := by omega
    have hle : ((i.1 - 1 : ℕ) : ℕ∞ω) ≤ ((r - 2 : ℕ) : ℕ∞ω) := by
      exact_mod_cast (by omega : i.1 - 1 ≤ r - 2)
    exact le_trans (add_le_add_right hle m) (hmV hlt1)
  · have hle : (i.1 : ℕ∞ω) ≤ ((r - 1 : ℕ) : ℕ∞ω) := by
      exact_mod_cast (by omega : i.1 ≤ r - 1)
    exact le_trans (add_le_add_right hle m) hmφ

/-- The feedback-linearizing state-feedback control law at relative degree `r`:
$u_{\mathrm{lin}}(x, \nu) := (L_g L_f^{r-1} h(x))^{-1} (-L_f^r h(x) + \nu)$. -/
noncomputable def feedbackLinearizingInput (f g : E → E) (h : E → ℝ) (r : ℕ) (x : E) (ν : ℝ) :
    ℝ :=
  (lieDeriv g (iteratedLieDeriv f (r - 1) h) x)⁻¹ * (-iteratedLieDeriv f r h x + ν)

/-- Definitional unfolding of `Dynamics.feedbackLinearizingInput`. -/
theorem feedbackLinearizingInput_def (f g : E → E) (h : E → ℝ) (r : ℕ) (x : E) (ν : ℝ) :
    feedbackLinearizingInput f g h r x ν =
      (lieDeriv g (iteratedLieDeriv f (r - 1) h) x)⁻¹ * (-iteratedLieDeriv f r h x + ν) := rfl

/-- Exact cancellation identity for `Dynamics.feedbackLinearizingInput` whenever the decoupling
coefficient $L_g L_f^{r-1} h(x)$ is nonzero. -/
@[simp, grind =]
theorem feedbackLinearizingInput_identity {f g : E → E} {h : E → ℝ} {r : ℕ} {x : E} {ν : ℝ}
    (hb : lieDeriv g (iteratedLieDeriv f (r - 1) h) x ≠ 0) :
    iteratedLieDeriv f r h x +
        feedbackLinearizingInput f g h r x ν * lieDeriv g (iteratedLieDeriv f (r - 1) h) x =
      ν := by
  rw [feedbackLinearizingInput_def, mul_comm, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
  ring

/-- Trajectory derivative of the normal coordinate `z_i(t) = L_f^i h(x(t))` for `i + 1 < r`:
under relative degree `r` on `U`, `z_i'(t) = z_{i+1}(t)` regardless of the input `u`. -/
theorem hasDerivAt_normalOutputCoord_lt {f g : E → E} {h : E → ℝ} {U : Set E} {r : ℕ}
    (hr : HasNonlinearRelativeDegreeOn f g h U r) {x : ℝ → E} {u t : ℝ}
    (hxU : x t ∈ U) (hx : HasDerivAt x (f (x t) + u • g (x t)) t)
    {i : Fin r} (hi : i.1 + 1 < r)
    (hdiff : DifferentiableAt ℝ (iteratedLieDeriv f i.1 h) (x t)) :
    HasDerivAt (fun s ↦ normalOutputCoord f h r (x s) i)
      (normalOutputCoord f h r (x t) ⟨i.1 + 1, hi⟩) t := by
  have hcomp := hasDerivAt_comp_of_hasDerivAt_add_smul hx hdiff
  have hg0 : lieDeriv g (iteratedLieDeriv f i.1 h) (x t) = 0 :=
    hr.lieDeriv_g_eq_zero (by omega) hxU
  simpa only [normalOutputCoord_def, hg0, smul_zero, add_zero, iteratedLieDeriv_succ] using hcomp

/-- Trajectory derivative of the top normal coordinate `z_{r-1}(t) = L_f^{r-1} h(x(t))`:
`z_{r-1}'(t) = L_f^r h(x(t)) + u • L_g L_f^{r-1} h(x(t))`. -/
theorem hasDerivAt_normalOutputCoord_last {f g : E → E} {h : E → ℝ} {r : ℕ}
    {x : ℝ → E} {u t : ℝ} (hx : HasDerivAt x (f (x t) + u • g (x t)) t)
    {i : Fin r} (hi : i.1 + 1 = r)
    (hdiff : DifferentiableAt ℝ (iteratedLieDeriv f (r - 1) h) (x t)) :
    HasDerivAt (fun s ↦ normalOutputCoord f h r (x s) i)
      (iteratedLieDeriv f r h (x t) + u * lieDeriv g (iteratedLieDeriv f (r - 1) h) (x t)) t := by
  have hir : i.1 = r - 1 := by omega
  have hr_eq : (r - 1) + 1 = r := by omega
  have hdiff_i : DifferentiableAt ℝ (iteratedLieDeriv f i.1 h) (x t) := hir ▸ hdiff
  have hcomp := hasDerivAt_comp_of_hasDerivAt_add_smul hx hdiff_i
  simpa only [normalOutputCoord_def, hir, ← iteratedLieDeriv_succ, hr_eq, smul_eq_mul] using hcomp

/-- Under the feedback-linearizing input `feedbackLinearizingInput f g h r (x t) ν`, the top
normal coordinate satisfies `z_{r-1}'(t) = ν`. -/
theorem hasDerivAt_normalOutputCoord_feedbackLinearizing
    {f g : E → E} {h : E → ℝ} {U : Set E} {r : ℕ}
    (hr : HasNonlinearRelativeDegreeOn f g h U r) {x : ℝ → E} {t ν : ℝ}
    (hxU : x t ∈ U)
    (hx : HasDerivAt x (f (x t) + feedbackLinearizingInput f g h r (x t) ν • g (x t)) t)
    {i : Fin r} (hi : i.1 + 1 = r)
    (hdiff : DifferentiableAt ℝ (iteratedLieDeriv f (r - 1) h) (x t)) :
    HasDerivAt (fun s ↦ normalOutputCoord f h r (x s) i) ν t := by
  have hlast := hasDerivAt_normalOutputCoord_last hx hi hdiff
  rwa [feedbackLinearizingInput_identity (hr.decoupling_ne_zero hxU)] at hlast

private lemma iteratedDeriv_comp_eq_iteratedLieDeriv_aux
    {f g : E → E} {h : E → ℝ} {U : Set E} {r : ℕ}
    (hr : HasNonlinearRelativeDegreeOn f g h U r) (hU : IsOpen U) {nV nφ : ℕ∞ω}
    (hf : ContDiffOn ℝ nV f U) (hh : ContDiffOn ℝ nφ h U)
    {I : Set ℝ} (hI : IsOpen I) {x : ℝ → E} {u : ℝ → ℝ}
    (hxU : ∀ τ ∈ I, x τ ∈ U)
    (hx : ∀ τ ∈ I, HasDerivAt x (f (x τ) + u τ • g (x τ)) τ) :
    ∀ k : ℕ, k < r → (1 < k → ((k - 1 : ℕ) : ℕ∞ω) ≤ nV) → (k ≠ 0 → (k : ℕ∞ω) ≤ nφ) →
      ∀ τ ∈ I, iteratedDeriv k (fun s ↦ h (x s)) τ = iteratedLieDeriv f k h (x τ)
  | 0, _, _, _, _, _ => by simp
  | k + 1, hkr, hkf, hkh, τ, hτ => by
    have hk_lt : k < r := Nat.lt_of_succ_lt hkr
    have hk_V : 1 < k → ((k - 1 : ℕ) : ℕ∞ω) ≤ nV := fun hk1 ↦
      le_trans (by exact_mod_cast (by omega : k - 1 ≤ k)) (hkf (by omega))
    have hk_h : k ≠ 0 → (k : ℕ∞ω) ≤ nφ := fun hk0 ↦
      le_trans (by exact_mod_cast (by omega : k ≤ k + 1)) (hkh (Nat.succ_ne_zero k))
    have hprev : Set.EqOn (iteratedDeriv k (fun s ↦ h (x s)))
        (fun s ↦ iteratedLieDeriv f k h (x s)) I := fun s hs ↦
      iteratedDeriv_comp_eq_iteratedLieDeriv_aux hr hU hf hh hI hxU hx k hk_lt hk_V hk_h s hs
    have hev : iteratedDeriv k (fun s ↦ h (x s)) =ᶠ[𝓝 τ]
        fun s ↦ iteratedLieDeriv f k h (x s) :=
      Filter.eventuallyEq_of_mem (hI.mem_nhds hτ) hprev
    have hdiff_k : DifferentiableAt ℝ (iteratedLieDeriv f k h) (x τ) := by
      refine differentiableAt_iteratedLieDeriv_of_contDiffOn hU (hxU τ hτ) hf hh k ?_ ?_
      · intro hk0
        exact hkf (by omega)
      · exact hkh (Nat.succ_ne_zero k)
    have hcomp := hasDerivAt_comp_of_hasDerivAt_add_smul (hx τ hτ) hdiff_k
    have hg0 : lieDeriv g (iteratedLieDeriv f k h) (x τ) = 0 :=
      hr.lieDeriv_g_eq_zero (by omega) (hxU τ hτ)
    rw [iteratedDeriv_succ, hev.deriv_eq, hcomp.deriv, hg0, smul_zero, add_zero,
      iteratedLieDeriv_succ]

/-- Along any control-affine trajectory remaining in `U` over an open time set `I`, the `k`-th
time derivative of the output $y(t) = h(x(t))$ equals $L_f^k h(x(t))$ for every order `k < r`,
independent of the control signal `u`. -/
theorem iteratedDeriv_comp_eq_iteratedLieDeriv_of_hasNonlinearRelativeDegreeOn
    {f g : E → E} {h : E → ℝ} {U : Set E} {r : ℕ}
    (hr : HasNonlinearRelativeDegreeOn f g h U r) (hU : IsOpen U) {nV nφ : ℕ∞ω}
    (hf : ContDiffOn ℝ nV f U) (hh : ContDiffOn ℝ nφ h U)
    {I : Set ℝ} (hI : IsOpen I) {x : ℝ → E} {u : ℝ → ℝ}
    (hxU : ∀ τ ∈ I, x τ ∈ U)
    (hx : ∀ τ ∈ I, HasDerivAt x (f (x τ) + u τ • g (x τ)) τ)
    {k : ℕ} (hkr : k < r) (hkf : 1 < k → ((k - 1 : ℕ) : ℕ∞ω) ≤ nV)
    (hkh : k ≠ 0 → (k : ℕ∞ω) ≤ nφ) {t : ℝ} (ht : t ∈ I) :
    iteratedDeriv k (fun s ↦ h (x s)) t = iteratedLieDeriv f k h (x t) :=
  iteratedDeriv_comp_eq_iteratedLieDeriv_aux hr hU hf hh hI hxU hx k hkr hkf hkh t ht

/-- At the relative degree `r`, the `r`-th time derivative of the output along any control-affine
trajectory in `U` equals $L_f^r h(x(t)) + u(t) \, L_g L_f^{r-1} h(x(t))$. -/
theorem iteratedDeriv_comp_last_of_hasNonlinearRelativeDegreeOn
    {f g : E → E} {h : E → ℝ} {U : Set E} {r : ℕ}
    (hr : HasNonlinearRelativeDegreeOn f g h U r) (hU : IsOpen U) {nV nφ : ℕ∞ω}
    (hf : ContDiffOn ℝ nV f U) (hh : ContDiffOn ℝ nφ h U)
    {I : Set ℝ} (hI : IsOpen I) {x : ℝ → E} {u : ℝ → ℝ}
    (hxU : ∀ τ ∈ I, x τ ∈ U)
    (hx : ∀ τ ∈ I, HasDerivAt x (f (x τ) + u τ • g (x τ)) τ)
    (hrf : 1 < r → ((r - 1 : ℕ) : ℕ∞ω) ≤ nV) (hrh : (r : ℕ∞ω) ≤ nφ) {t : ℝ} (ht : t ∈ I) :
    iteratedDeriv r (fun s ↦ h (x s)) t =
      iteratedLieDeriv f r h (x t) + u t * lieDeriv g (iteratedLieDeriv f (r - 1) h) (x t) := by
  have hrpos := hr.pos
  have hprev : Set.EqOn (iteratedDeriv (r - 1) (fun s ↦ h (x s)))
      (fun s ↦ iteratedLieDeriv f (r - 1) h (x s)) I := fun s hs ↦
    iteratedDeriv_comp_eq_iteratedLieDeriv_of_hasNonlinearRelativeDegreeOn hr hU hf hh hI hxU hx
      (Nat.sub_lt hrpos zero_lt_one)
      (fun hr1 ↦ le_trans (by exact_mod_cast (by omega : r - 1 - 1 ≤ r - 1)) (hrf (by omega)))
      (fun hr0 ↦ le_trans (by exact_mod_cast (by omega : r - 1 ≤ r)) hrh) hs
  have hev : iteratedDeriv (r - 1) (fun s ↦ h (x s)) =ᶠ[𝓝 t]
      fun s ↦ iteratedLieDeriv f (r - 1) h (x s) :=
    Filter.eventuallyEq_of_mem (hI.mem_nhds ht) hprev
  have hdiff : DifferentiableAt ℝ (iteratedLieDeriv f (r - 1) h) (x t) := by
    refine differentiableAt_iteratedLieDeriv_of_contDiffOn hU (hxU t ht) hf hh (r - 1) ?_ ?_
    · intro hr1
      exact hrf (by omega)
    · have hr_eq : ((r - 1 + 1 : ℕ) : ℕ∞ω) = (r : ℕ∞ω) := by
        exact_mod_cast Nat.sub_add_cancel hrpos
      rw [hr_eq]
      exact hrh
  have hcomp := hasDerivAt_comp_of_hasDerivAt_add_smul (hx t ht) hdiff
  have hr_eq : (r - 1) + 1 = r := Nat.sub_add_cancel hrpos
  rw [← hr_eq, iteratedDeriv_succ, hev.deriv_eq, hcomp.deriv, ← iteratedLieDeriv_succ, hr_eq,
    smul_eq_mul]

/-- Under the feedback-linearizing input `u τ = feedbackLinearizingInput f g h r (x τ) (ν τ)`,
the `r`-th time derivative of the output equals `ν t`. -/
theorem iteratedDeriv_comp_feedbackLinearizing_of_hasNonlinearRelativeDegreeOn
    {f g : E → E} {h : E → ℝ} {U : Set E} {r : ℕ}
    (hr : HasNonlinearRelativeDegreeOn f g h U r) (hU : IsOpen U) {nV nφ : ℕ∞ω}
    (hf : ContDiffOn ℝ nV f U) (hh : ContDiffOn ℝ nφ h U)
    {I : Set ℝ} (hI : IsOpen I) {x : ℝ → E} {ν : ℝ → ℝ}
    (hxU : ∀ τ ∈ I, x τ ∈ U)
    (hx : ∀ τ ∈ I,
      HasDerivAt x (f (x τ) + feedbackLinearizingInput f g h r (x τ) (ν τ) • g (x τ)) τ)
    (hrf : 1 < r → ((r - 1 : ℕ) : ℕ∞ω) ≤ nV) (hrh : (r : ℕ∞ω) ≤ nφ) {t : ℝ} (ht : t ∈ I) :
    iteratedDeriv r (fun s ↦ h (x s)) t = ν t := by
  rw [iteratedDeriv_comp_last_of_hasNonlinearRelativeDegreeOn hr hU hf hh hI hxU hx hrf hrh ht]
  exact feedbackLinearizingInput_identity (hr.decoupling_ne_zero (hxU t ht))

end RelativeDegree

/-! ### Concrete Non-Vacuity and Sharpness Witnesses on `Fin 2 → ℝ` -/

section FinTwoWitnesses

/-- Drift vector field of the concrete relative-degree-2 witness on `Fin 2 → ℝ`:
`f(x₀, x₁) = (x₁ + x₀², 0)`. -/
def witnessNonlinearPlantDrift (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 1 + x 0 ^ 2, 0]

/-- Input vector field of the concrete relative-degree-2 witness on `Fin 2 → ℝ`:
`g(x₀, x₁) = (0, 1)`. -/
def witnessNonlinearPlantInput (_ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![0, 1]

/-- Output function on `Fin 2 → ℝ`: `h(x₀, x₁) = x₀`. -/
def witnessNonlinearPlantOutput (x : Fin 2 → ℝ) : ℝ := x 0

private lemma differentiableAt_proj_finTwo (i : Fin 2) (x : Fin 2 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).differentiableAt

private lemma witness_iteratedLieDeriv_one (x : Fin 2 → ℝ) :
    iteratedLieDeriv witnessNonlinearPlantDrift 1 witnessNonlinearPlantOutput x =
      x 1 + x 0 ^ 2 := by
  rw [iteratedLieDeriv_one]
  change lieDeriv witnessNonlinearPlantDrift (fun y : Fin 2 → ℝ ↦ y 0) x = _
  rw [lieDeriv_apply, witnessNonlinearPlantDrift, Matrix.cons_val_zero]

private lemma witness_iteratedLieDeriv_one_fun :
    iteratedLieDeriv witnessNonlinearPlantDrift 1 witnessNonlinearPlantOutput =
      fun y : Fin 2 → ℝ ↦ y 1 + y 0 ^ 2 :=
  funext witness_iteratedLieDeriv_one

private lemma witness_decoupling_eq_one (x : Fin 2 → ℝ) :
    lieDeriv witnessNonlinearPlantInput
      (iteratedLieDeriv witnessNonlinearPlantDrift 1 witnessNonlinearPlantOutput) x = 1 := by
  rw [witness_iteratedLieDeriv_one_fun]
  have hd0 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 0 ^ 2) x :=
    (differentiableAt_proj_finTwo 0 x).pow 2
  rw [lieDeriv_fun_add (differentiableAt_proj_finTwo 1 x) hd0,
    lieDeriv_pow 2 (differentiableAt_proj_finTwo 0 x), lieDeriv_apply, lieDeriv_apply]
  simp [witnessNonlinearPlantInput]

private lemma witness_iteratedLieDeriv_two (x : Fin 2 → ℝ) :
    iteratedLieDeriv witnessNonlinearPlantDrift 2 witnessNonlinearPlantOutput x =
      2 * x 0 * (x 1 + x 0 ^ 2) := by
  change lieDeriv witnessNonlinearPlantDrift
    (iteratedLieDeriv witnessNonlinearPlantDrift 1 witnessNonlinearPlantOutput) x = _
  rw [witness_iteratedLieDeriv_one_fun]
  have hd0 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 0 ^ 2) x :=
    (differentiableAt_proj_finTwo 0 x).pow 2
  rw [lieDeriv_fun_add (differentiableAt_proj_finTwo 1 x) hd0,
    lieDeriv_pow 2 (differentiableAt_proj_finTwo 0 x), lieDeriv_apply, lieDeriv_apply]
  simp [witnessNonlinearPlantDrift]

/-- The concrete planar system `(f(x₀, x₁) = (x₁ + x₀², 0), g = (0, 1), h(x) = x₀)` has global
nonlinear relative degree `2` on `Set.univ`. -/
theorem witnessNonlinearPlant_relDegTwo :
    HasNonlinearRelativeDegreeOn witnessNonlinearPlantDrift witnessNonlinearPlantInput
      witnessNonlinearPlantOutput Set.univ 2 := by
  refine ⟨by norm_num, fun k hk x _ ↦ ?_, fun x _ ↦ ?_⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    rw [iteratedLieDeriv_zero]
    change lieDeriv witnessNonlinearPlantInput (fun y : Fin 2 → ℝ ↦ y 0) x = 0
    rw [lieDeriv_apply, witnessNonlinearPlantInput, Matrix.cons_val_zero]
  · change lieDeriv witnessNonlinearPlantInput
      (iteratedLieDeriv witnessNonlinearPlantDrift 1 witnessNonlinearPlantOutput) x ≠ 0
    rw [witness_decoupling_eq_one]
    exact one_ne_zero

/-- Explicit global $C^\infty$ diffeomorphism `(x₀, x₁) ↦ (x₀, x₁ + x₀²)` realized by the normal
output coordinates of the concrete planar witness on `⊤ : Opens (Fin 2 → ℝ)`. -/
noncomputable def witnessNonlinearPlantDiffeomorph :
    (⊤ : TopologicalSpace.Opens (Fin 2 → ℝ)) ≃ₘ^∞⟮𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, Fin 2 → ℝ)⟯
      (⊤ : TopologicalSpace.Opens (Fin 2 → ℝ)) :=
  Diffeomorph.ofContDiffOn ⊤ ⊤
    (normalOutputCoord witnessNonlinearPlantDrift witnessNonlinearPlantOutput 2)
    (fun z ↦ ![z 0, z 1 - z 0 ^ 2])
    (fun _ _ ↦ trivial)
    (fun _ _ ↦ trivial)
    (fun x _ ↦ by
      ext i
      fin_cases i
      · rfl
      · dsimp
        change lieDeriv witnessNonlinearPlantDrift (fun y : Fin 2 → ℝ ↦ y 0) x - x 0 ^ 2 = x 1
        rw [lieDeriv_apply, witnessNonlinearPlantDrift, Matrix.cons_val_zero]
        ring)
    (fun z _ ↦ by
      ext i
      fin_cases i
      · rfl
      · dsimp
        change lieDeriv witnessNonlinearPlantDrift
          (fun y : Fin 2 → ℝ ↦ y 0) ![z 0, z 1 - z 0 ^ 2] = z 1
        rw [lieDeriv_apply, witnessNonlinearPlantDrift, Matrix.cons_val_zero]
        simp)
    (by
      rw [contDiffOn_pi]
      intro i
      fin_cases i
      · exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).contDiffOn
      · dsimp
        have heq : (fun x : Fin 2 → ℝ ↦
            normalOutputCoord witnessNonlinearPlantDrift witnessNonlinearPlantOutput 2 x 1) =
            fun x ↦ x 1 + x 0 ^ 2 := funext fun x ↦ by
          change lieDeriv witnessNonlinearPlantDrift (fun y : Fin 2 → ℝ ↦ y 0) x = x 1 + x 0 ^ 2
          rw [lieDeriv_apply, witnessNonlinearPlantDrift, Matrix.cons_val_zero]
        rw [heq]
        exact ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).add
          ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2)).contDiffOn)
    (by
      rw [contDiffOn_pi]
      intro i
      fin_cases i
      · exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).contDiffOn
      · dsimp
        exact ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).sub
          ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2)).contDiffOn)

/-- Positive feedback-linearization witness on `Fin 2 → ℝ`: the normal coordinates
`(z₀, z₁) = (x₀, x₁ + x₀²)` and linearizing input `u = -2 x₀ (x₁ + x₀²) + ν` yield the exact
double-integrator chain `(z₀', z₁') = (z₁, ν)` along closed-loop trajectories (with an explicit
trajectory witness at `ν = 0`). -/
theorem witnessNonlinearPlant_linearizes :
    (∀ x : Fin 2 → ℝ,
      normalOutputCoord witnessNonlinearPlantDrift witnessNonlinearPlantOutput 2 x 0 = x 0 ∧
      normalOutputCoord witnessNonlinearPlantDrift witnessNonlinearPlantOutput 2 x 1 =
        x 1 + x 0 ^ 2) ∧
    (∀ (x : Fin 2 → ℝ) (ν : ℝ),
      feedbackLinearizingInput witnessNonlinearPlantDrift witnessNonlinearPlantInput
        witnessNonlinearPlantOutput 2 x ν = -2 * x 0 * (x 1 + x 0 ^ 2) + ν) ∧
    (∀ (x : ℝ → Fin 2 → ℝ) (t ν : ℝ),
      HasDerivAt x
        (witnessNonlinearPlantDrift (x t) +
          feedbackLinearizingInput witnessNonlinearPlantDrift witnessNonlinearPlantInput
            witnessNonlinearPlantOutput 2 (x t) ν • witnessNonlinearPlantInput (x t)) t →
      HasDerivAt
        (fun s ↦ normalOutputCoord witnessNonlinearPlantDrift
          witnessNonlinearPlantOutput 2 (x s) 0)
        (normalOutputCoord witnessNonlinearPlantDrift witnessNonlinearPlantOutput 2 (x t) 1) t ∧
      HasDerivAt
        (fun s ↦ normalOutputCoord witnessNonlinearPlantDrift
          witnessNonlinearPlantOutput 2 (x s) 1) ν t) ∧
    (∃ x : ℝ → Fin 2 → ℝ, ∀ t : ℝ,
      HasDerivAt x
        (witnessNonlinearPlantDrift (x t) +
          feedbackLinearizingInput witnessNonlinearPlantDrift witnessNonlinearPlantInput
            witnessNonlinearPlantOutput 2 (x t) 0 • witnessNonlinearPlantInput (x t)) t) := by
  refine ⟨fun x ↦ ⟨rfl, witness_iteratedLieDeriv_one x⟩, fun x ν ↦ ?_, fun x t ν hx ↦ ?_, ?_⟩
  · change (lieDeriv witnessNonlinearPlantInput
        (iteratedLieDeriv witnessNonlinearPlantDrift 1 witnessNonlinearPlantOutput) x)⁻¹ *
      (-iteratedLieDeriv witnessNonlinearPlantDrift 2 witnessNonlinearPlantOutput x + ν) = _
    rw [witness_decoupling_eq_one, inv_one, one_mul, witness_iteratedLieDeriv_two]
    ring
  · refine ⟨?_, ?_⟩
    · refine hasDerivAt_normalOutputCoord_lt witnessNonlinearPlant_relDegTwo (Set.mem_univ _) hx
        (by decide : (0 : Fin 2).1 + 1 < 2) ?_
      exact differentiableAt_proj_finTwo 0 (x t)
    · refine hasDerivAt_normalOutputCoord_feedbackLinearizing witnessNonlinearPlant_relDegTwo
        (Set.mem_univ _) hx (by decide : (1 : Fin 2).1 + 1 = 2) ?_
      change DifferentiableAt ℝ
        (iteratedLieDeriv witnessNonlinearPlantDrift 1 witnessNonlinearPlantOutput) (x t)
      rw [witness_iteratedLieDeriv_one_fun]
      exact (differentiableAt_proj_finTwo 1 (x t)).add
        ((differentiableAt_proj_finTwo 0 (x t)).pow 2)
  · refine ⟨fun t ↦ ![t, 1 - t ^ 2], fun t ↦ ?_⟩
    have h0 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
      simpa [mul_comm] using HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_pow 2 t)
    have hpi : HasDerivAt (fun s : ℝ ↦ (![s, 1 - s ^ 2] : Fin 2 → ℝ)) ![1, -2 * t] t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa using h0
      · simpa using h1
    refine hpi.congr_deriv ?_
    ext i
    fin_cases i
    · simp [witnessNonlinearPlantDrift, witnessNonlinearPlantInput]
    · dsimp
      change -2 * t = (witnessNonlinearPlantDrift ![t, 1 - t ^ 2] +
        ((lieDeriv witnessNonlinearPlantInput
            (iteratedLieDeriv witnessNonlinearPlantDrift 1 witnessNonlinearPlantOutput)
            ![t, 1 - t ^ 2])⁻¹ *
          (-iteratedLieDeriv witnessNonlinearPlantDrift 2 witnessNonlinearPlantOutput
            ![t, 1 - t ^ 2] + 0)) •
          witnessNonlinearPlantInput ![t, 1 - t ^ 2]) 1
      rw [witness_decoupling_eq_one, witness_iteratedLieDeriv_two]
      simp [witnessNonlinearPlantDrift, witnessNonlinearPlantInput]

/-- Drift vector field of the relative-degree-1 sharpness witness on `Fin 2 → ℝ`:
`f₂(x₀, x₁) = (x₁, 0)`. -/
def witnessSharpRelDegOneDrift (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 1, 0]

/-- Input vector field of the relative-degree-1 sharpness witness on `Fin 2 → ℝ`:
`g₂(x₀, x₁) = (1, 1)`. -/
def witnessSharpRelDegOneInput (_ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![1, 1]

/-- Negative sharpness witness: `(f₂(x₀, x₁) = (x₁, 0), g₂ = (1, 1), h(x) = x₀)` has nonlinear
relative degree `1` on `Set.univ`. -/
theorem witnessSharpRelDegOne_hasRelativeDegreeOne :
    HasNonlinearRelativeDegreeOn witnessSharpRelDegOneDrift witnessSharpRelDegOneInput
      witnessNonlinearPlantOutput Set.univ 1 := by
  refine ⟨by norm_num, fun k hk ↦ by omega, fun x _ ↦ ?_⟩
  rw [Nat.sub_self, iteratedLieDeriv_zero]
  change lieDeriv witnessSharpRelDegOneInput (fun y : Fin 2 → ℝ ↦ y 0) x ≠ 0
  rw [lieDeriv_apply, witnessSharpRelDegOneInput, Matrix.cons_val_zero]
  exact one_ne_zero

/-- Negative sharpness witness: `(f₂(x₀, x₁) = (x₁, 0), g₂ = (1, 1), h(x) = x₀)` does not have
nonlinear relative degree `2` on `Set.univ`. -/
theorem witnessSharpRelDegOne_not_hasRelativeDegreeTwo :
    ¬ HasNonlinearRelativeDegreeOn witnessSharpRelDegOneDrift witnessSharpRelDegOneInput
        witnessNonlinearPlantOutput Set.univ 2 := by
  intro h2
  have h12 : (1 : ℕ) = 2 :=
    witnessSharpRelDegOne_hasRelativeDegreeOne.unique h2 ⟨0, Set.mem_univ 0⟩
  omega

end FinTwoWitnesses

end Dynamics
