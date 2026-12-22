/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Analysis/ODE/Compartmental.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Topology.Algebra.Order.Floor
import OpenWorldRecursiveViability.Upstream.TauGronwallInterior
import OpenWorldRecursiveViability.Upstream.TauODEScalarComparison

/-!
# Compartmental ODEs, Simplex Invariance, and Nonautonomous Well-Posedness

This module develops geometric invariance and global well-posedness on compact intervals for
nonautonomous ordinary differential equations in real Banach spaces and compartmental (Metzler /
essentially nonnegative) systems on `EuclideanSpace ℝ ι`:

1. **Canonical state-space regions and coordinatewise clamping**: on `EuclideanSpace ℝ ι`, we define
   the nonnegative orthant `ODE.nonnegOrthant`, the mass simplex `ODE.massSimplex`, the closed
   hypercube `ODE.boxCube`, and the `1`-Lipschitz coordinatewise clamping retraction `ODE.clampCube`
   built directly from `Set.projIcc`. We provide complete membership, convexity, closedness,
   compactness, Euclidean norm-bound (`‖x‖ ≤ N` on `massSimplex ι N`), and Lipschitz APIs.
2. **Mass conservation and forward invariance of the orthant and simplex**: for a curve continuous
   on `[a, b]` solving `x' = v t (x t)` on `(a, b)`, vanishing coordinate sum `∑ i, v t (x t) i = 0`
   conserves total mass `∑ i, x t i = ∑ i, x a i` on `[a, b]`. For a spatially Lipschitz vector
   field that is inward-pointing on the boundary of `nonnegOrthant ι` (`y ∈ nonnegOrthant ι`,
   `y i = 0 → 0 ≤ v t y i`), the `C¹` negative-part energy `E(t) = ∑ i, (min (x t i) 0) ^ 2`
   satisfies `E'(t) ≤ (2 * L) * E(t)`, forcing `E ≡ 0` via
   `TauCeti.eq_zero_on_interval_of_deriv_le_mul` and hence forward invariance of `nonnegOrthant ι`
   and `massSimplex ι N`.
3. **Global existence, uniqueness, and perturbed stability on `[a, b]`**: via an iterated Picard
   contraction on `C(Icc a b, E)` (with no smallness restriction on `b - a`), every nonautonomous
   vector field continuous in time and uniformly Lipschitz in space admits a unique solution on
   `[a, b]`. Combining this with the clamped extension `v t (clampCube hN x)` yields global
   existence and uniqueness on `massSimplex ι N` for conservative inward-pointing compartmental
   fields defined only on `boxCube ι 0 N`. We also prove forward and backward perturbed-RHS
   Grönwall stability bounds and terminal-value well-posedness, a priori bounds, and perturbation
   stability for backward linear ODEs `p'(t) = M t (p t) + F t`, `p(b) = pb`.
4. **Non-vacuity and sharpness witnesses**: on `EuclideanSpace ℝ (Fin 2)`, we exhibit a nontrivial
   two-compartment conservative Markov exchange field `ODE.twoCompartmentMarkovField` with its exact
   simplex-invariant trajectory, together with the constant conservative drift
   `ODE.constantDriftField` showing that dropping the inward-pointing boundary condition breaks
   forward invariance of `nonnegOrthant` and `massSimplex`.

## Main declarations

- `ODE.nonnegOrthant`, `ODE.massSimplex`, `ODE.boxCube`, `ODE.clampCube`: canonical orthant,
  simplex, hypercube, and `1`-Lipschitz clamping retraction on `EuclideanSpace ℝ ι`, with
  `ODE.lipschitzWith_one_clampCube`, `ODE.massSimplex_subset_boxCube`,
  `ODE.norm_le_of_mem_massSimplex`, and `ODE.isCompact_massSimplex`.
- `ODE.sum_eq_const_of_sum_deriv_eq_zero`: total-mass conservation on `[a, b]`.
- `ODE.mem_nonnegOrthant_of_inward`, `ODE.mem_massSimplex_of_inward_conservative`: forward
  invariance of `nonnegOrthant ι` and `massSimplex ι N` for Lipschitz inward-pointing (and
  conservative) vector fields.
- `ODE.existsUnique_sol_on_Icc_of_lipschitz`: global existence and uniqueness on `[a, b]` for
  nonautonomous uniformly Lipschitz Banach-space ODEs.
- `ODE.existsUnique_simplex_sol_on_Icc`: global existence and uniqueness on `massSimplex ι N` for
  conservative inward-pointing compartmental ODEs via clamping and energy invariance.
- `ODE.norm_sol_sub_le_of_perturbed`, `ODE.norm_sol_sub_le_of_perturbed_right`: forward and
  backward perturbed-RHS Grönwall stability bounds.
- `ODE.existsUnique_backward_linear_sol_on_Icc`, `ODE.norm_backward_linear_sol_le`,
  `ODE.norm_backward_linear_sol_sub_le`: terminal-value well-posedness, a priori norm bound, and
  perturbation stability for backward linear ODEs `p' = M t (p t) + F t`.
- `ODE.twoCompartmentMarkovField`, `ODE.twoCompartmentMarkovSol`, `ODE.constantDriftField`:
  non-vacuity and sharpness counterexample witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped Nat NNReal Topology RealInnerProductSpace

namespace ODE

/-! ## Nonnegative Orthant, Mass Simplex, Hypercube, and Coordinate Clamping -/

section CompartmentalRegions

/-- The **nonnegative orthant** `{x : EuclideanSpace ℝ ι | ∀ i, 0 ≤ x i}`. -/
def nonnegOrthant (ι : Type*) : Set (EuclideanSpace ℝ ι) := {x | ∀ i, 0 ≤ x i}

/-- Defining equality for `ODE.nonnegOrthant`. -/
theorem nonnegOrthant_def (ι : Type*) :
    nonnegOrthant ι = {x : EuclideanSpace ℝ ι | ∀ i, 0 ≤ x i} := rfl

/-- Coordinatewise membership characterization for `ODE.nonnegOrthant ι`. -/
@[grind =]
theorem mem_nonnegOrthant_iff {ι : Type*} {x : EuclideanSpace ℝ ι} :
    x ∈ nonnegOrthant ι ↔ ∀ i, 0 ≤ x i := Iff.rfl

/-- The origin belongs to `ODE.nonnegOrthant ι`. -/
theorem zero_mem_nonnegOrthant (ι : Type*) : (0 : EuclideanSpace ℝ ι) ∈ nonnegOrthant ι :=
  fun _ ↦ le_rfl

/-- The nonnegative orthant is convex. -/
theorem convex_nonnegOrthant (ι : Type*) : Convex ℝ (nonnegOrthant ι) :=
  fun _ hx _ hy _ _ ha hb _ i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- The nonnegative orthant is closed in `EuclideanSpace ℝ ι`. -/
theorem isClosed_nonnegOrthant (ι : Type*) [Finite ι] : IsClosed (nonnegOrthant ι) := by
  have := Fintype.ofFinite ι
  have heq : nonnegOrthant ι = ⋂ i : ι, (fun x : EuclideanSpace ℝ ι ↦ x i) ⁻¹' Ici 0 := by
    ext x; simp [mem_nonnegOrthant_iff]
  exact heq ▸ isClosed_iInter fun i ↦ isClosed_Ici.preimage (EuclideanSpace.proj i).continuous

/-- The **mass simplex** `{x : EuclideanSpace ℝ ι | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = N}` of total
mass `N` in `EuclideanSpace ℝ ι`. -/
def massSimplex (ι : Type*) [Fintype ι] (N : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = N}

/-- Defining equality for `ODE.massSimplex`. -/
theorem massSimplex_def (ι : Type*) [Fintype ι] (N : ℝ) :
    massSimplex ι N = {x : EuclideanSpace ℝ ι | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = N} := rfl

/-- Coordinatewise membership characterization for `ODE.massSimplex ι N`. -/
@[grind =]
theorem mem_massSimplex_iff {ι : Type*} [Fintype ι] {N : ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ massSimplex ι N ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = N := Iff.rfl

/-- Every point of `ODE.massSimplex ι N` lies in `ODE.nonnegOrthant ι`. -/
theorem massSimplex_subset_nonnegOrthant (ι : Type*) [Fintype ι] (N : ℝ) :
    massSimplex ι N ⊆ nonnegOrthant ι := fun _ hx ↦ hx.1

/-- Every coordinate of a point in `ODE.massSimplex ι N` is at most `N`. -/
theorem coord_le_of_mem_massSimplex {ι : Type*} [Fintype ι] {N : ℝ} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ massSimplex ι N) (i : ι) : x i ≤ N :=
  hx.2 ▸ Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)

/-- The mass simplex is convex. -/
theorem convex_massSimplex (ι : Type*) [Fintype ι] (N : ℝ) : Convex ℝ (massSimplex ι N) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx.2, hy.2, ← add_mul, hab, one_mul]

/-- The mass simplex is closed in `EuclideanSpace ℝ ι`. -/
theorem isClosed_massSimplex (ι : Type*) [Fintype ι] (N : ℝ) : IsClosed (massSimplex ι N) := by
  refine (isClosed_nonnegOrthant ι).inter (isClosed_eq ?_ continuous_const)
  have hproj (i : ι) : Continuous (fun x : EuclideanSpace ℝ ι ↦ x i) :=
    (EuclideanSpace.proj i).continuous
  fun_prop

/-- Every point of `ODE.massSimplex ι N` (with `0 ≤ N`) has Euclidean norm at most `N`, since
`∑ i, (x i) ^ 2 ≤ (∑ i, x i) ^ 2 = N ^ 2`. -/
theorem norm_le_of_mem_massSimplex {ι : Type*} [Fintype ι] {N : ℝ} (hN : 0 ≤ N)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ massSimplex ι N) : ‖x‖ ≤ N := by
  rw [← sq_le_sq₀ (norm_nonneg x) hN, EuclideanSpace.real_norm_sq_eq, ← hx.2]
  have hle : ∑ i, x i ^ 2 ≤ ∑ i, x i * ∑ j, x j :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)) (hx.1 i)
  simpa only [← Finset.sum_mul, sq] using hle

/-- The mass simplex `ODE.massSimplex ι N` is compact in `EuclideanSpace ℝ ι`. -/
theorem isCompact_massSimplex (ι : Type*) [Fintype ι] (N : ℝ) : IsCompact (massSimplex ι N) := by
  by_cases hN : 0 ≤ N
  · refine isCompact_of_isClosed_isBounded (isClosed_massSimplex ι N) ?_
    exact isBounded_iff_forall_norm_le.mpr ⟨N, fun x hx ↦ norm_le_of_mem_massSimplex hN hx⟩
  · have hempty : massSimplex ι N = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      hN (hx.2 ▸ Finset.sum_nonneg fun i _ ↦ hx.1 i)
    exact hempty ▸ isCompact_empty

/-- The closed hypercube `{x : EuclideanSpace ℝ ι | ∀ i, l ≤ x i ∧ x i ≤ u}`. -/
def boxCube (ι : Type*) (l u : ℝ) : Set (EuclideanSpace ℝ ι) := {x | ∀ i, l ≤ x i ∧ x i ≤ u}

/-- Defining equality for `ODE.boxCube`. -/
theorem boxCube_def (ι : Type*) (l u : ℝ) :
    boxCube ι l u = {x : EuclideanSpace ℝ ι | ∀ i, l ≤ x i ∧ x i ≤ u} := rfl

/-- Coordinatewise membership characterization for `ODE.boxCube ι l u`. -/
@[grind =]
theorem mem_boxCube_iff {ι : Type*} {l u : ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ boxCube ι l u ↔ ∀ i, l ≤ x i ∧ x i ≤ u := Iff.rfl

/-- The mass simplex `ODE.massSimplex ι N` is contained in `ODE.boxCube ι 0 N`. -/
theorem massSimplex_subset_boxCube (ι : Type*) [Fintype ι] (N : ℝ) :
    massSimplex ι N ⊆ boxCube ι 0 N :=
  fun _ hx i ↦ ⟨hx.1 i, coord_le_of_mem_massSimplex hx i⟩

/-- The hypercube `ODE.boxCube ι l u` is convex. -/
theorem convex_boxCube (ι : Type*) (l u : ℝ) : Convex ℝ (boxCube ι l u) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ convex_Icc l u (hx i) (hy i) ha hb hab

/-- The hypercube `ODE.boxCube ι l u` is closed in `EuclideanSpace ℝ ι`. -/
theorem isClosed_boxCube (ι : Type*) [Finite ι] (l u : ℝ) : IsClosed (boxCube ι l u) := by
  have := Fintype.ofFinite ι
  have heq : boxCube ι l u = ⋂ i : ι, (fun x : EuclideanSpace ℝ ι ↦ x i) ⁻¹' Icc l u := by
    ext x; simp [mem_boxCube_iff, mem_Icc]
  exact heq ▸ isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous

/-- The coordinatewise clamping retraction onto `ODE.boxCube ι l u`, sending each coordinate `x i`
to `(Set.projIcc l u hlu (x i) : ℝ)`. -/
noncomputable def clampCube {ι : Type*} {l u : ℝ} (hlu : l ≤ u) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ (Set.projIcc l u hlu (x i) : ℝ))

/-- Defining equality for `ODE.clampCube`. -/
theorem clampCube_def {ι : Type*} {l u : ℝ} (hlu : l ≤ u) (x : EuclideanSpace ℝ ι) :
    clampCube hlu x = WithLp.toLp 2 (fun i ↦ (Set.projIcc l u hlu (x i) : ℝ)) := rfl

/-- Coordinatewise evaluation formula for `ODE.clampCube hlu x`. -/
@[simp, grind =]
theorem clampCube_apply {ι : Type*} {l u : ℝ} (hlu : l ≤ u) (x : EuclideanSpace ℝ ι) (i : ι) :
    clampCube hlu x i = (Set.projIcc l u hlu (x i) : ℝ) := rfl

/-- The clamped vector `ODE.clampCube hlu x` always lies in `ODE.boxCube ι l u`. -/
theorem clampCube_mem_boxCube {ι : Type*} {l u : ℝ} (hlu : l ≤ u) (x : EuclideanSpace ℝ ι) :
    clampCube hlu x ∈ boxCube ι l u := fun i ↦ (Set.projIcc l u hlu (x i)).2

/-- `ODE.clampCube hlu` fixes every point of `ODE.boxCube ι l u`. -/
theorem clampCube_eq_self {ι : Type*} {l u : ℝ} (hlu : l ≤ u) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ boxCube ι l u) : clampCube hlu x = x := by
  ext i; rw [clampCube_apply, Set.projIcc_of_mem hlu (hx i)]

/-- Whenever `x i ≤ l`, the `i`-th coordinate of `ODE.clampCube hlu x` equals `l`. -/
theorem clampCube_apply_eq_left_of_le {ι : Type*} {l u : ℝ} (hlu : l ≤ u)
    {x : EuclideanSpace ℝ ι} {i : ι} (hxi : x i ≤ l) : clampCube hlu x i = l := by
  rw [clampCube_apply, Set.projIcc_of_le_left hlu hxi]

/-- Coordinatewise clamping `ODE.clampCube hlu` is `1`-Lipschitz on `EuclideanSpace ℝ ι`. -/
theorem lipschitzWith_one_clampCube {ι : Type*} [Fintype ι] {l u : ℝ} (hlu : l ≤ u) :
    LipschitzWith 1 (clampCube (ι := ι) hlu) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : dist (Set.projIcc l u hlu (x i)) (Set.projIcc l u hlu (y i)) ≤ dist (x i) (y i) := by
    simpa only [NNReal.coe_one, one_mul] using (LipschitzWith.projIcc hlu).dist_le_mul (x i) (y i)
  rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq] at h1
  simpa only [PiLp.sub_apply, clampCube_apply, sq_abs] using sq_le_sq.mpr h1

/-- Coordinatewise clamping `ODE.clampCube hlu` is continuous on `EuclideanSpace ℝ ι`. -/
theorem continuous_clampCube {ι : Type*} [Finite ι] {l u : ℝ} (hlu : l ≤ u) :
    Continuous (clampCube (ι := ι) hlu) := by
  have := Fintype.ofFinite ι; exact (lipschitzWith_one_clampCube hlu).continuous

end CompartmentalRegions

/-! ## Mass Conservation and Forward Invariance of Orthant and Simplex -/

section Invariance

/-- The negative-part square `r ↦ (min r 0) ^ 2` is continuously differentiable on `ℝ` with
derivative `2 * min r 0`. -/
private theorem hasDerivAt_sq_min_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun s : ℝ ↦ s ^ 2) := by
      filter_upwards [Iio_mem_nhds hr] with s hs; simp [min_eq_left (mem_Iio.mp hs).le]
    rw [min_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r)
      |>.congr_of_eventuallyEq h_ev
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
        continuous_abs.continuousAt.tendsto
      rw [abs_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmin_le : |min h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [min_eq_left h0]
      · rw [min_eq_right h0, abs_zero]; exact abs_nonneg h
    calc |h|⁻¹ * (|min h 0| * |min h 0|)
      _ ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmin_le hmin_le (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs; simp [min_eq_right (mem_Ioi.mp hs).le]
    rw [min_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h_ev

variable {ι : Type*} [Fintype ι]

/-- **Total-mass conservation on `[a, b]`**: if `x : ℝ → EuclideanSpace ℝ ι` is continuous on
`Icc a b` and has interior derivative `f t` with vanishing coordinate sum `∑ i, f t i = 0` for
every `t ∈ Ioo a b`, then `∑ i, x t i = ∑ i, x a i` for all `t ∈ Icc a b`. -/
theorem sum_eq_const_of_sum_deriv_eq_zero {a b : ℝ} {x f : ℝ → EuclideanSpace ℝ ι}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (f t) t)
    (hsum : ∀ t ∈ Ioo a b, ∑ i, f t i = 0) :
    ∀ t ∈ Icc a b, ∑ i, x t i = ∑ i, x a i := by
  let S : ℝ → ℝ := fun t ↦ ∑ i, x t i
  have hcoord (i : ι) : ContinuousOn (fun t ↦ x t i) (Icc a b) :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hx_cont
  have hS_cont : ContinuousOn S (Icc a b) := by
    change ContinuousOn (fun t ↦ ∑ i : ι, x t i) (Icc a b); fun_prop
  have hS_deriv : ∀ t ∈ interior (Icc a b), HasDerivWithinAt S 0 (interior (Icc a b)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have hd : HasDerivAt S (∑ i, f t i) t := HasDerivAt.fun_sum fun i _ ↦ by
      change HasDerivAt (EuclideanSpace.proj i ∘ x) (EuclideanSpace.proj i (f t)) t
      exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t (hx_deriv t ht)
    exact (hsum t ht ▸ hd).hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hS_cont hS_deriv
    (fun _ _ ↦ le_rfl)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hS_cont hS_deriv
    (fun _ _ ↦ le_rfl)
  exact fun t ht ↦ le_antisymm (hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)
    (hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)

/-- **Forward invariance of the nonnegative orthant** for Lipschitz inward-pointing (essentially
nonnegative / Metzler) vector fields: if `x : ℝ → EuclideanSpace ℝ ι` is continuous on `Icc a b`,
starts in `nonnegOrthant ι` at `a`, and solves `x' = v t (x t)` on `Ioo a b`, where `v t` is
`L`-Lipschitz on `EuclideanSpace ℝ ι` and points inward on the boundary of `nonnegOrthant ι`
(`y ∈ nonnegOrthant ι`, `y i = 0 → 0 ≤ v t y i`), then `x t ∈ nonnegOrthant ι` for all
`t ∈ Icc a b`. -/
theorem mem_nonnegOrthant_of_inward {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {L a b : ℝ} {x : ℝ → EuclideanSpace ℝ ι}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (v t (x t)) t)
    (hxa : x a ∈ nonnegOrthant ι)
    (hv_lip : ∀ t ∈ Ioo a b, ∀ y z, ‖v t y - v t z‖ ≤ L * ‖y - z‖)
    (hv_inward : ∀ t ∈ Ioo a b, ∀ y ∈ nonnegOrthant ι, ∀ i, y i = 0 → 0 ≤ v t y i) :
    ∀ t ∈ Icc a b, x t ∈ nonnegOrthant ι := by
  let E : ℝ → ℝ := fun t ↦ ∑ i, (min (x t i) 0) ^ 2
  have hE_cont : ContinuousOn E (Icc a b) := by
    have hcoord (i : ι) : ContinuousOn (fun t ↦ x t i) (Icc a b) :=
      (EuclideanSpace.proj i).continuous.comp_continuousOn hx_cont
    have hterm (i : ι) : ContinuousOn (fun t ↦ (min (x t i) 0) ^ 2) (Icc a b) := by
      have hi := hcoord i; fun_prop
    change ContinuousOn (fun t ↦ ∑ i : ι, (min (x t i) 0) ^ 2) (Icc a b); fun_prop
  have hE_deriv : ∀ t ∈ Ioo a b, HasDerivAt E (2 * ∑ i, min (x t i) 0 * v t (x t) i) t := by
    intro t ht
    have hsum : HasDerivAt E (∑ i, 2 * min (x t i) 0 * v t (x t) i) t :=
      HasDerivAt.fun_sum fun i _ ↦ by
        have hxi : HasDerivAt (fun s ↦ x s i) (v t (x t) i) t := by
          change HasDerivAt (EuclideanSpace.proj i ∘ x) (EuclideanSpace.proj i (v t (x t))) t
          exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t (hx_deriv t ht)
        exact (hasDerivAt_sq_min_zero (x t i)).comp t hxi
    simpa only [Finset.mul_sum, mul_assoc] using hsum
  have hE_a : E a = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [min_eq_right (hxa i), zero_pow two_ne_zero]
  have hE_ineq : ∀ t ∈ Ioo a b, deriv E t ≤ (2 * L) * E t := by
    intro t ht
    rw [(hE_deriv t ht).deriv]
    let yPos : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ max (x t i) 0)
    have hdiff_apply (i : ι) : (x t - yPos) i = min (x t i) 0 := by
      change x t i - max (x t i) 0 = min (x t i) 0
      rcases le_total (x t i) 0 with hle | hge
      · rw [max_eq_right hle, min_eq_left hle, sub_zero]
      · rw [max_eq_left hge, min_eq_right hge, sub_self]
    have hnorm_sq : ‖x t - yPos‖ ^ 2 = E t := by
      rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hdiff_apply]
    have hsum_le : ∑ i, min (x t i) 0 * v t (x t) i ≤ ⟪x t - yPos, v t (x t) - v t yPos⟫ := by
      calc ∑ i, min (x t i) 0 * v t (x t) i
        _ ≤ ∑ i, min (x t i) 0 * (v t (x t) i - v t yPos i) := Finset.sum_le_sum fun i _ ↦ by
            have hterm : min (x t i) 0 * v t yPos i ≤ 0 := by
              rcases lt_or_ge (x t i) 0 with hlt | hge
              · exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _)
                  (hv_inward t ht yPos (fun j ↦ le_max_right _ _) i (max_eq_right hlt.le))
              · rw [min_eq_right hge, zero_mul]
            linarith
        _ = ⟪x t - yPos, v t (x t) - v t yPos⟫ := by
            rw [PiLp.inner_apply]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [RCLike.inner_apply, conj_trivial, hdiff_apply i, PiLp.sub_apply, mul_comm]
    have hcs : ⟪x t - yPos, v t (x t) - v t yPos⟫ ≤ L * E t := calc
      ⟪x t - yPos, v t (x t) - v t yPos⟫ ≤ ‖x t - yPos‖ * ‖v t (x t) - v t yPos‖ :=
        real_inner_le_norm _ _
      _ ≤ ‖x t - yPos‖ * (L * ‖x t - yPos‖) :=
        mul_le_mul_of_nonneg_left (hv_lip t ht (x t) yPos) (norm_nonneg _)
      _ = L * E t := by rw [← hnorm_sq]; ring
    linarith
  have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
    (fun t ht ↦ (hE_deriv t ht).differentiableAt) hE_a
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hE_ineq
  intro t ht i
  have hsq0 : (min (x t i) 0) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp (hE_zero ht) i (Finset.mem_univ i)
  exact min_eq_right_iff.mp (sq_eq_zero_iff.mp hsq0)

/-- **Forward invariance of the mass simplex**: if `v` is spatially Lipschitz, conservative
(`∑ i, v t y i = 0`), and inward-pointing on `nonnegOrthant ι`, then any continuous solution on
`Icc a b` starting in `massSimplex ι N` remains in `massSimplex ι N` on all of `Icc a b`. -/
theorem mem_massSimplex_of_inward_conservative
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L a b N : ℝ}
    {x : ℝ → EuclideanSpace ℝ ι}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (v t (x t)) t)
    (hxa : x a ∈ massSimplex ι N)
    (hv_lip : ∀ t ∈ Ioo a b, ∀ y z, ‖v t y - v t z‖ ≤ L * ‖y - z‖)
    (hv_cons : ∀ t ∈ Ioo a b, ∀ y, ∑ i, v t y i = 0)
    (hv_inward : ∀ t ∈ Ioo a b, ∀ y ∈ nonnegOrthant ι, ∀ i, y i = 0 → 0 ≤ v t y i) :
    ∀ t ∈ Icc a b, x t ∈ massSimplex ι N := fun t ht ↦
  ⟨mem_nonnegOrthant_of_inward hx_cont hx_deriv hxa.1 hv_lip hv_inward t ht,
    (sum_eq_const_of_sum_deriv_eq_zero hx_cont hx_deriv (fun s hs ↦ hv_cons s hs (x s)) t ht).trans
      hxa.2⟩

end Invariance

/-! ## Global Existence, Uniqueness, and Perturbed Stability on Closed Intervals -/

section NonautonomousLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Picard integral operator on `C(Icc a b, E)` for a nonautonomous vector field continuous in
time and uniformly Lipschitz in space. -/
private noncomputable def picardIccOp {v : ℝ → E → E} {a b : ℝ} (hab : a ≤ b) {L : ℝ≥0}
    (hv_cont : ∀ x, ContinuousOn (fun t ↦ v t x) (Icc a b))
    (hv_lip : ∀ t ∈ Icc a b, LipschitzWith L (v t)) (x₀ : E) (y : C(Icc a b, E)) :
    C(Icc a b, E) where
  toFun t := picard v a x₀ (IccExtend hab y) t
  continuous_toFun := by
    have hv_uc : ContinuousOn (uncurry v) (Icc a b ×ˢ univ) :=
      continuousOn_prod_of_continuousOn_lipschitzOnWith' _ L
        (fun t ht ↦ (hv_lip t ht).lipschitzOnWith) (fun x _ ↦ hv_cont x)
    have hI : IntegrableOn (fun s ↦ v s (IccExtend hab y s)) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact (continuousOn_comp hv_uc y.continuous.Icc_extend'.continuousOn
        fun _ _ ↦ mem_univ _).integrableOn_Icc
    have hprim := continuousOn_primitive_interval hI
    rw [uIcc_of_le hab] at hprim
    exact (continuousOn_const.add hprim).comp_continuous continuous_subtype_val Subtype.prop

private theorem dist_iterate_picardIccOp_le {v : ℝ → E → E} {a b : ℝ} (hab : a ≤ b) {L : ℝ≥0}
    (hv_cont : ∀ x, ContinuousOn (fun t ↦ v t x) (Icc a b))
    (hv_lip : ∀ t ∈ Icc a b, LipschitzWith L (v t)) (x₀ : E)
    (n : ℕ) (y z : C(Icc a b, E)) (t : Icc a b) :
    dist ((picardIccOp hab hv_cont hv_lip x₀)^[n] y t)
      ((picardIccOp hab hv_cont hv_lip x₀)^[n] z t) ≤
      ((L : ℝ) * (t - a)) ^ n / n ! * dist y z := by
  have hv_uc : ContinuousOn (uncurry v) (Icc a b ×ˢ univ) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith' _ L
      (fun s hs ↦ (hv_lip s hs).lipschitzOnWith) (fun x _ ↦ hv_cont x)
  induction n generalizing t with
  | zero => simpa using ContinuousMap.dist_apply_le_dist (f := y) (g := z) t
  | succ n ih =>
    set Y := (picardIccOp hab hv_cont hv_lip x₀)^[n] y
    set Z := (picardIccOp hab hv_cont hv_lip x₀)^[n] z
    have hint : ∀ W : C(Icc a b, E),
        IntervalIntegrable (fun s ↦ v s (IccExtend hab W s)) volume a t := fun W ↦
      ((continuousOn_comp hv_uc W.continuous.Icc_extend'.continuousOn fun _ _ ↦ mem_univ _).mono
        (uIcc_subset_Icc ⟨le_rfl, hab⟩ t.2)).intervalIntegrable
    rw [iterate_succ_apply', iterate_succ_apply', dist_eq_norm]
    change ‖picard v a x₀ (IccExtend hab Y) t - picard v a x₀ (IccExtend hab Z) t‖ ≤ _
    rw [picard_apply, picard_apply, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hint Y) (hint Z)]
    calc ‖∫ s in a..t, (v s (IccExtend hab Y s) - v s (IccExtend hab Z s))‖
      _ ≤ ∫ s in a..t, (L : ℝ) * (((L : ℝ) * (s - a)) ^ n / n ! * dist y z) := by
          refine norm_integral_le_of_norm_le t.2.1 (Eventually.of_forall fun s hst ↦ ?_)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          have hs' : s ∈ Icc a b := ⟨hst.1.le, hst.2.trans t.2.2⟩
          rw [IccExtend_of_mem hab _ hs', IccExtend_of_mem hab _ hs']
          exact ((hv_lip s hs').norm_sub_le _ _).trans
            (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using ih ⟨s, hs'⟩) L.2)
      _ = ((L : ℝ) * (t - a)) ^ (n + 1) / (n + 1)! * dist y z := by
          have hpull : ∫ s in a..t, (L : ℝ) * (((L : ℝ) * (s - a)) ^ n / n ! * dist y z) =
              (L : ℝ) ^ (n + 1) * dist y z / n ! * ∫ s in a..t, (s - a) ^ n := by
            rw [← intervalIntegral.integral_const_mul]
            congr 1; ext s; rw [mul_pow, pow_succ]; ring
          rw [hpull, intervalIntegral.integral_comp_sub_right (fun s ↦ s ^ n), integral_pow,
            sub_self, zero_pow n.succ_ne_zero, sub_zero, Nat.factorial_succ, mul_pow]
          push_cast; field_simp

/-- **Global existence and uniqueness on `[a, b]` for nonautonomous uniformly Lipschitz ODEs** on a
real Banach space `E`: if `v : ℝ → E → E` is continuous in `t ∈ Icc a b` for each `x : E` and
uniformly `L`-Lipschitz in `x` for each `t ∈ Icc a b`, then for every `x₀ : E` there exists a
curve `x : ℝ → E` continuous on `Icc a b` with `x a = x₀` solving `x' = v t (x t)` (in
`HasDerivWithinAt` form on `Icc a b`, `HasDerivAt` form on `Ioo a b`, and Picard integral form on
`Icc a b`), and any continuous curve on `Icc a b` solving `HasDerivAt y (v t (y t)) t` on `Ioo a b`
with `y a = x₀` coincides with `x` on `Icc a b`. -/
theorem existsUnique_sol_on_Icc_of_lipschitz [CompleteSpace E]
    {v : ℝ → E → E} {a b : ℝ} (hab : a ≤ b) {L : ℝ≥0}
    (hv_cont : ∀ x, ContinuousOn (fun t ↦ v t x) (Icc a b))
    (hv_lip : ∀ t ∈ Icc a b, LipschitzWith L (v t)) (x₀ : E) :
    ∃ x : ℝ → E,
      ContinuousOn x (Icc a b) ∧ x a = x₀ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt x (v t (x t)) (Icc a b) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt x (v t (x t)) t) ∧
      (∀ t ∈ Icc a b, x t = picard v a x₀ x t) ∧
      ∀ y : ℝ → E, ContinuousOn y (Icc a b) → y a = x₀ →
        (∀ t ∈ Ioo a b, HasDerivAt y (v t (y t)) t) → EqOn y x (Icc a b) := by
  obtain ⟨n, hn⟩ := (FloorSemiring.tendsto_pow_div_factorial_atTop ((L : ℝ) * (b - a))).eventually
    (gt_mem_nhds zero_lt_one) |>.exists
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have h0 : 0 ≤ ((L : ℝ) * (b - a)) ^ n / n ! := by positivity
  have hC : ContractingWith (((L : ℝ) * (b - a)) ^ n / n !).toNNReal
      (picardIccOp hab hv_cont hv_lip x₀)^[n] := by
    refine ⟨Real.toNNReal_lt_one.mpr hn, LipschitzWith.of_dist_le_mul fun y z ↦ ?_⟩
    rw [Real.coe_toNNReal _ h0, ContinuousMap.dist_le (by positivity)]
    intro t
    refine (dist_iterate_picardIccOp_le hab hv_cont hv_lip x₀ n y z t).trans ?_
    have h1 : 0 ≤ (L : ℝ) * (t - a) := mul_nonneg L.2 (sub_nonneg.mpr t.2.1)
    have h2 : (L : ℝ) * (t - a) ≤ (L : ℝ) * (b - a) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 a) L.2
    gcongr
  obtain ⟨y, hy⟩ : ∃ y, IsFixedPt (picardIccOp hab hv_cont hv_lip x₀) y :=
    ⟨_, hC.isFixedPt_fixedPoint_iterate⟩
  let x : ℝ → E := IccExtend hab y
  have hx_cont : ContinuousOn x (Icc a b) := y.continuous.Icc_extend'.continuousOn
  have hx_pic : ∀ t ∈ Icc a b, x t = picard v a x₀ x t := fun t ht ↦ by
    change IccExtend hab y t = picard v a x₀ (IccExtend hab y) t
    rw [IccExtend_of_mem hab _ ht]
    conv_lhs => rw [← hy]
    rfl
  have hx_a : x a = x₀ := by simpa only [picard_apply₀] using hx_pic a ⟨le_rfl, hab⟩
  have hv_uc : ContinuousOn (uncurry v) (Icc a b ×ˢ univ) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith' _ L
      (fun t ht ↦ (hv_lip t ht).lipschitzOnWith) (fun z _ ↦ hv_cont z)
  have hx_derivIcc : ∀ t ∈ Icc a b, HasDerivWithinAt x (v t (x t)) (Icc a b) t := fun t ht ↦
    (hasDerivWithinAt_picard_Icc ⟨le_rfl, hab⟩ hv_uc hx_cont (fun _ _ ↦ mem_univ _) x₀ ht).congr
      hx_pic (hx_pic t ht)
  have hx_derivIoo : ∀ t ∈ Ioo a b, HasDerivAt x (v t (x t)) t :=
    fun t ht ↦ (hx_derivIcc t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨x, hx_cont, hx_a, hx_derivIcc, hx_derivIoo, hx_pic, fun z hz_cont hz_a hz_deriv t ht ↦ ?_⟩
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := fun s ↦ z s - x s)
    (f' := fun s ↦ v s (z s) - v s (x s)) (t₀ := a) (δ := 0) (K := L) (ε := 0) ⟨le_rfl, hab⟩
    (hz_cont.sub hx_cont) (fun s hs ↦ (hz_deriv s hs).sub (hx_derivIoo s hs)) (by simp [hz_a, hx_a])
    (fun s hs ↦ by simpa only [add_zero] using (hv_lip s (Ioo_subset_Icc_self hs)).norm_sub_le _ _)
    t ht
  rw [gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

private theorem norm_sol_sub_le_of_perturbed_aux {v₁ v₂ : ℝ → E → E} {s : ℝ → Set E}
    {a b t₀ L δ : ℝ} {x y : ℝ → E} (ht₀ : t₀ ∈ Icc a b)
    (hx_cont : ContinuousOn x (Icc a b)) (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (v₁ t (x t)) t)
    (hxs : ∀ t ∈ Ioo a b, x t ∈ s t) (hy_cont : ContinuousOn y (Icc a b))
    (hy_deriv : ∀ t ∈ Ioo a b, HasDerivAt y (v₂ t (y t)) t) (hys : ∀ t ∈ Ioo a b, y t ∈ s t)
    (hv₁_lip : ∀ t ∈ Ioo a b, ∀ u ∈ s t, ∀ w ∈ s t, ‖v₁ t u - v₁ t w‖ ≤ L * ‖u - w‖)
    (hpert : ∀ t ∈ Ioo a b, ‖v₁ t (y t) - v₂ t (y t)‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖x t - y t‖ ≤ gronwallBound ‖x t₀ - y t₀‖ L δ |t - t₀| :=
  TauCeti.norm_le_gronwallBound_of_norm_deriv_le ht₀ (hx_cont.sub hy_cont)
    (fun r hr ↦ (hx_deriv r hr).sub (hy_deriv r hr)) le_rfl fun r hr ↦ by
      have htri : ‖v₁ r (x r) - v₂ r (y r)‖ ≤
          ‖v₁ r (x r) - v₁ r (y r)‖ + ‖v₁ r (y r) - v₂ r (y r)‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (v₁ r (x r) - v₁ r (y r))
          (v₁ r (y r) - v₂ r (y r))
      exact htri.trans (add_le_add (hv₁_lip r hr (x r) (hxs r hr) (y r) (hys r hr)) (hpert r hr))

/-- **Forward perturbed-RHS Grönwall stability bound**: if `x` solves `x' = v₁ t (x t)` and `y`
solves `y' = v₂ t (y t)` on `Ioo a b` with both trajectories staying in `s t`, `v₁ t` is
`L`-Lipschitz on `s t`, and `‖v₁ t (y t) - v₂ t (y t)‖ ≤ δ` on `Ioo a b`, then
`‖x t - y t‖ ≤ gronwallBound ‖x a - y a‖ L δ (t - a)` for all `t ∈ Icc a b`. -/
theorem norm_sol_sub_le_of_perturbed {v₁ v₂ : ℝ → E → E} {s : ℝ → Set E} {a b L δ : ℝ}
    {x y : ℝ → E}
    (hx_cont : ContinuousOn x (Icc a b)) (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (v₁ t (x t)) t)
    (hxs : ∀ t ∈ Ioo a b, x t ∈ s t) (hy_cont : ContinuousOn y (Icc a b))
    (hy_deriv : ∀ t ∈ Ioo a b, HasDerivAt y (v₂ t (y t)) t) (hys : ∀ t ∈ Ioo a b, y t ∈ s t)
    (hv₁_lip : ∀ t ∈ Ioo a b, ∀ u ∈ s t, ∀ w ∈ s t, ‖v₁ t u - v₁ t w‖ ≤ L * ‖u - w‖)
    (hpert : ∀ t ∈ Ioo a b, ‖v₁ t (y t) - v₂ t (y t)‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖x t - y t‖ ≤ gronwallBound ‖x a - y a‖ L δ (t - a) := fun t ht ↦ by
  simpa only [abs_of_nonneg (sub_nonneg.mpr ht.1)] using
    norm_sol_sub_le_of_perturbed_aux ⟨le_rfl, ht.1.trans ht.2⟩ hx_cont hx_deriv hxs hy_cont
      hy_deriv hys hv₁_lip hpert t ht

/-- **Backward perturbed-RHS Grönwall stability bound** anchored at the right endpoint `b`: under
the same hypotheses as `ODE.norm_sol_sub_le_of_perturbed`,
`‖x t - y t‖ ≤ gronwallBound ‖x b - y b‖ L δ (b - t)` for all `t ∈ Icc a b`. -/
theorem norm_sol_sub_le_of_perturbed_right {v₁ v₂ : ℝ → E → E} {s : ℝ → Set E} {a b L δ : ℝ}
    {x y : ℝ → E}
    (hx_cont : ContinuousOn x (Icc a b)) (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (v₁ t (x t)) t)
    (hxs : ∀ t ∈ Ioo a b, x t ∈ s t) (hy_cont : ContinuousOn y (Icc a b))
    (hy_deriv : ∀ t ∈ Ioo a b, HasDerivAt y (v₂ t (y t)) t) (hys : ∀ t ∈ Ioo a b, y t ∈ s t)
    (hv₁_lip : ∀ t ∈ Ioo a b, ∀ u ∈ s t, ∀ w ∈ s t, ‖v₁ t u - v₁ t w‖ ≤ L * ‖u - w‖)
    (hpert : ∀ t ∈ Ioo a b, ‖v₁ t (y t) - v₂ t (y t)‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖x t - y t‖ ≤ gronwallBound ‖x b - y b‖ L δ (b - t) := fun t ht ↦ by
  simpa only [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] using
    norm_sol_sub_le_of_perturbed_aux ⟨ht.1.trans ht.2, le_rfl⟩ hx_cont hx_deriv hxs hy_cont
      hy_deriv hys hv₁_lip hpert t ht

end NonautonomousLipschitz

/-! ## Global Well-Posedness for Conservative Compartmental ODEs on the Simplex -/

section CompartmentalWellPosed

variable {ι : Type*} [Fintype ι]

/-- **Global existence and uniqueness on `massSimplex ι N` for conservative compartmental ODEs**:
if `v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι` is continuous in `t ∈ Icc a b` on
`boxCube ι 0 N`, uniformly `L`-Lipschitz on `boxCube ι 0 N`, conservative (`∑ i, v t x i = 0`),
and inward-pointing on the zero faces of `boxCube ι 0 N`, then for every initial state
`x₀ ∈ massSimplex ι N` (`0 ≤ N`) there exists a curve `x` on `Icc a b` starting at `x₀`, staying
in `massSimplex ι N`, solving `x' = v t (x t)` on `Icc a b` (and `Ioo a b`), and unique among all
continuous solutions on `Icc a b` whose interior trajectory lies in `boxCube ι 0 N`. -/
theorem existsUnique_simplex_sol_on_Icc
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {a b N : ℝ} (hab : a ≤ b) (hN : 0 ≤ N)
    {L : ℝ≥0} {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ massSimplex ι N)
    (hv_cont : ∀ x ∈ boxCube ι 0 N, ContinuousOn (fun t ↦ v t x) (Icc a b))
    (hv_lip : ∀ t ∈ Icc a b, LipschitzOnWith L (v t) (boxCube ι 0 N))
    (hv_cons : ∀ t ∈ Icc a b, ∀ x ∈ boxCube ι 0 N, ∑ i, v t x i = 0)
    (hv_inward : ∀ t ∈ Icc a b, ∀ x ∈ boxCube ι 0 N, ∀ i, x i = 0 → 0 ≤ v t x i) :
    ∃ x : ℝ → EuclideanSpace ℝ ι,
      ContinuousOn x (Icc a b) ∧ x a = x₀ ∧
      (∀ t ∈ Icc a b, x t ∈ massSimplex ι N) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt x (v t (x t)) (Icc a b) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt x (v t (x t)) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ ι, ContinuousOn y (Icc a b) → y a = x₀ →
        (∀ t ∈ Ioo a b, y t ∈ boxCube ι 0 N) →
        (∀ t ∈ Ioo a b, HasDerivAt y (v t (y t)) t) → EqOn y x (Icc a b) := by
  let vClamp : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun t y ↦ v t (clampCube hN y)
  have hvClamp_lip : ∀ t ∈ Icc a b, LipschitzWith L (vClamp t) := fun t ht ↦
    LipschitzWith.of_dist_le_mul fun y z ↦
      ((hv_lip t ht).dist_le_mul _ (clampCube_mem_boxCube hN y) _
        (clampCube_mem_boxCube hN z)).trans <| mul_le_mul_of_nonneg_left
          (by simpa only [NNReal.coe_one, one_mul] using
            (lipschitzWith_one_clampCube hN).dist_le_mul y z) L.2
  obtain ⟨x, hx_cont, hx_a, hx_dIcc, hx_dIoo, -, -⟩ := existsUnique_sol_on_Icc_of_lipschitz hab
    (fun y ↦ hv_cont (clampCube hN y) (clampCube_mem_boxCube hN y)) hvClamp_lip x₀
  have hx_simplex : ∀ t ∈ Icc a b, x t ∈ massSimplex ι N :=
    mem_massSimplex_of_inward_conservative hx_cont hx_dIoo (hx_a ▸ hx₀)
      (fun t ht y z ↦ (hvClamp_lip t (Ioo_subset_Icc_self ht)).norm_sub_le y z)
      (fun t ht y ↦ hv_cons t (Ioo_subset_Icc_self ht) _ (clampCube_mem_boxCube hN y))
      (fun t ht y _ i hyi ↦ hv_inward t (Ioo_subset_Icc_self ht) _ (clampCube_mem_boxCube hN y) i
        (clampCube_apply_eq_left_of_le hN hyi.le))
  have hx_eq : ∀ t ∈ Icc a b, vClamp t (x t) = v t (x t) := fun t ht ↦ by
    dsimp only [vClamp]
    rw [clampCube_eq_self hN (massSimplex_subset_boxCube ι N (hx_simplex t ht))]
  refine ⟨x, hx_cont, hx_a, hx_simplex,
    fun t ht ↦ hx_eq t ht ▸ hx_dIcc t ht,
    fun t ht ↦ hx_eq t (Ioo_subset_Icc_self ht) ▸ hx_dIoo t ht,
    fun y hy_cont hy_a hy_box hy_deriv t ht ↦ ?_⟩
  have hgr := norm_sol_sub_le_of_perturbed (v₁ := v) (v₂ := v) (s := fun _ ↦ boxCube ι 0 N)
    (L := L) (δ := 0) hy_cont hy_deriv hy_box hx_cont
    (fun s hs ↦ hx_eq s (Ioo_subset_Icc_self hs) ▸ hx_dIoo s hs)
    (fun s hs ↦ massSimplex_subset_boxCube ι N (hx_simplex s (Ioo_subset_Icc_self hs)))
    (fun s hs u hu w hw ↦ (hv_lip s (Ioo_subset_Icc_self hs)).norm_sub_le hu hw)
    (fun _ _ ↦ by simp) t ht
  rw [hy_a, hx_a, sub_self, norm_zero, gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

end CompartmentalWellPosed

/-! ## Backward Terminal-Value Linear ODEs on `[a, b]` -/

section BackwardLinearODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Backward terminal-value existence and uniqueness for linear ODEs on `[a, b]`**: for
continuous `M : ℝ → E →L[ℝ] E` and `F : ℝ → E` on `Icc a b` (`a ≤ b`) and terminal value `pb : E`,
there exists a curve `p : ℝ → E` continuous on `Icc a b` with `p b = pb` satisfying
`p'(t) = M t (p t) + F t` on `Icc a b` (and `Ioo a b`), and any continuous curve on `Icc a b`
solving the same equation on `Ioo a b` with `q b = pb` agrees with `p` on `Icc a b`. -/
theorem existsUnique_backward_linear_sol_on_Icc [CompleteSpace E]
    {M : ℝ → E →L[ℝ] E} {F : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hM : ContinuousOn M (Icc a b)) (hF : ContinuousOn F (Icc a b)) (pb : E) :
    ∃ p : ℝ → E,
      ContinuousOn p (Icc a b) ∧ p b = pb ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt p (M t (p t) + F t) (Icc a b) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt p (M t (p t) + F t) t) ∧
      ∀ q : ℝ → E, ContinuousOn q (Icc a b) → q b = pb →
        (∀ t ∈ Ioo a b, HasDerivAt q (M t (q t) + F t) t) → EqOn q p (Icc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hM
  let K : ℝ≥0 := C.toNNReal
  have hM_le : ∀ t ∈ Icc a b, ‖M t‖ ≤ K := fun t ht ↦ (hC t ht).trans (Real.le_coe_toNNReal C)
  let vRev : ℝ → E → E := fun s z ↦ -(M (b - s) z + F (b - s))
  have hmap_rev : MapsTo (fun s : ℝ ↦ b - s) (Icc 0 (b - a)) (Icc a b) :=
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hmap_fwd : MapsTo (fun t : ℝ ↦ b - t) (Icc a b) (Icc 0 (b - a)) :=
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hvRev_cont : ∀ z, ContinuousOn (fun s ↦ vRev s z) (Icc 0 (b - a)) := fun _ ↦
    (((hM.comp (continuous_const.sub continuous_id).continuousOn hmap_rev).clm_apply
      continuousOn_const).add
        (hF.comp (continuous_const.sub continuous_id).continuousOn hmap_rev)).neg
  have hvRev_lip : ∀ s ∈ Icc 0 (b - a), LipschitzWith K (vRev s) := fun s hs ↦
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm,
        show vRev s z₁ - vRev s z₂ = -(M (b - s) (z₁ - z₂)) by simp only [vRev, map_sub]; abel,
        norm_neg]
      exact (M (b - s)).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right (hM_le (b - s) (hmap_rev hs)) (norm_nonneg _))
  obtain ⟨q, hq_cont, hq_0, hq_dIcc, -, -, -⟩ :=
    existsUnique_sol_on_Icc_of_lipschitz (sub_nonneg.mpr hab) hvRev_cont hvRev_lip pb
  let p : ℝ → E := fun t ↦ q (b - t)
  have hp_cont : ContinuousOn p (Icc a b) :=
    hq_cont.comp (continuous_const.sub continuous_id).continuousOn hmap_fwd
  have hp_b : p b = pb := by simp [p, hq_0]
  have hp_dIcc : ∀ t ∈ Icc a b, HasDerivWithinAt p (M t (p t) + F t) (Icc a b) t := fun t ht ↦ by
    have hsub_d : HasDerivWithinAt (fun r : ℝ ↦ b - r) (-1 : ℝ) (Icc a b) t :=
      (by simpa only [zero_sub] using (hasDerivAt_id' t).const_sub b :
        HasDerivAt (fun r : ℝ ↦ b - r) (-1 : ℝ) t).hasDerivWithinAt
    simpa only [Function.comp_def, p, vRev, sub_sub_cancel, neg_one_smul, neg_neg] using
      (hq_dIcc (b - t) (hmap_fwd ht)).scomp t hsub_d hmap_fwd
  have hp_dIoo : ∀ t ∈ Ioo a b, HasDerivAt p (M t (p t) + F t) t :=
    fun t ht ↦ (hp_dIcc t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨p, hp_cont, hp_b, hp_dIcc, hp_dIoo, fun r hr_cont hr_b hr_deriv t ht ↦ ?_⟩
  have hgr := norm_sol_sub_le_of_perturbed_right (v₁ := fun s z ↦ M s z + F s)
    (v₂ := fun s z ↦ M s z + F s) (s := fun _ ↦ univ) (L := K) (δ := 0)
    hr_cont hr_deriv (fun _ _ ↦ mem_univ _) hp_cont hp_dIoo (fun _ _ ↦ mem_univ _)
    (fun s hs u _ w _ ↦ by
      rw [add_sub_add_right_eq_sub, ← map_sub]
      exact (M s).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right (hM_le s (Ioo_subset_Icc_self hs)) (norm_nonneg _)))
    (fun _ _ ↦ by simp) t ht
  rw [hr_b, hp_b, sub_self, norm_zero, gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- **A priori Grönwall norm bound for backward linear ODEs**: if `p` is continuous on `Icc a b`
and satisfies `p'(t) = M t (p t) + F t` on `Ioo a b` with `‖M t‖ ≤ K` and `‖F t‖ ≤ C` on
`Ioo a b`, then `‖p t‖ ≤ gronwallBound ‖p b‖ K C (b - t)` for all `t ∈ Icc a b`. -/
theorem norm_backward_linear_sol_le {M : ℝ → E →L[ℝ] E} {F p : ℝ → E} {a b K C : ℝ}
    (hp_cont : ContinuousOn p (Icc a b))
    (hp_deriv : ∀ t ∈ Ioo a b, HasDerivAt p (M t (p t) + F t) t)
    (hM : ∀ t ∈ Ioo a b, ‖M t‖ ≤ K) (hF : ∀ t ∈ Ioo a b, ‖F t‖ ≤ C) :
    ∀ t ∈ Icc a b, ‖p t‖ ≤ gronwallBound ‖p b‖ K C (b - t) := fun t ht ↦ by
  simpa only [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] using
    TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := p) (f' := fun r ↦ M r (p r) + F r)
      (t₀ := b) (δ := ‖p b‖) (K := K) (ε := C) ⟨ht.1.trans ht.2, le_rfl⟩ hp_cont hp_deriv le_rfl
      (fun r hr ↦ (norm_add_le _ _).trans <|
        add_le_add ((M r).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right (hM r hr) (norm_nonneg _))) (hF r hr)) t ht

/-- **Perturbation stability bound for backward linear ODEs**: if `p' = M₁ p + F₁` and
`q' = M₂ q + F₂` on `Ioo a b`, `‖M₁ t‖ ≤ K`, and `‖(M₁ t - M₂ t) (q t) + (F₁ t - F₂ t)‖ ≤ δ` on
`Ioo a b`, then `‖p t - q t‖ ≤ gronwallBound ‖p b - q b‖ K δ (b - t)` for all `t ∈ Icc a b`. -/
theorem norm_backward_linear_sol_sub_le {M₁ M₂ : ℝ → E →L[ℝ] E} {F₁ F₂ p q : ℝ → E}
    {a b K δ : ℝ}
    (hp_cont : ContinuousOn p (Icc a b))
    (hp_deriv : ∀ t ∈ Ioo a b, HasDerivAt p (M₁ t (p t) + F₁ t) t)
    (hq_cont : ContinuousOn q (Icc a b))
    (hq_deriv : ∀ t ∈ Ioo a b, HasDerivAt q (M₂ t (q t) + F₂ t) t)
    (hM₁ : ∀ t ∈ Ioo a b, ‖M₁ t‖ ≤ K)
    (hpert : ∀ t ∈ Ioo a b, ‖(M₁ t - M₂ t) (q t) + (F₁ t - F₂ t)‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖p t - q t‖ ≤ gronwallBound ‖p b - q b‖ K δ (b - t) :=
  norm_sol_sub_le_of_perturbed_right (v₁ := fun r z ↦ M₁ r z + F₁ r)
    (v₂ := fun r z ↦ M₂ r z + F₂ r) (s := fun _ ↦ univ) (L := K) (δ := δ)
    hp_cont hp_deriv (fun _ _ ↦ mem_univ _) hq_cont hq_deriv (fun _ _ ↦ mem_univ _)
    (fun r hr u _ w _ ↦ by
      rw [add_sub_add_right_eq_sub, ← map_sub]
      exact (M₁ r).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hM₁ r hr) (norm_nonneg _)))
    (fun r hr ↦ by
      rw [show (M₁ r (q r) + F₁ r) - (M₂ r (q r) + F₂ r) =
          (M₁ r - M₂ r) (q r) + (F₁ r - F₂ r) by simp only [FunLike.coe_sub, Pi.sub_apply]; abel]
      exact hpert r hr)

end BackwardLinearODE

/-! ## Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- A two-compartment symmetric Markov exchange vector field `x ↦ (-x₀ + x₁, x₀ - x₁)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def twoCompartmentMarkovField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 0 + x 1, x 0 - x 1]

/-- Defining equality for `ODE.twoCompartmentMarkovField`. -/
theorem twoCompartmentMarkovField_def (x : EuclideanSpace ℝ (Fin 2)) :
    twoCompartmentMarkovField x = WithLp.toLp 2 ![-x 0 + x 1, x 0 - x 1] := rfl

/-- Zeroth coordinate of `ODE.twoCompartmentMarkovField x`. -/
@[simp, grind =]
theorem twoCompartmentMarkovField_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    twoCompartmentMarkovField x 0 = -x 0 + x 1 := rfl

/-- First coordinate of `ODE.twoCompartmentMarkovField x`. -/
@[simp, grind =]
theorem twoCompartmentMarkovField_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    twoCompartmentMarkovField x 1 = x 0 - x 1 := rfl

/-- `ODE.twoCompartmentMarkovField` conserves total mass. -/
theorem twoCompartmentMarkovField_sum_eq_zero (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i, twoCompartmentMarkovField x i = 0 := by
  rw [Fin.sum_univ_two]
  simp only [twoCompartmentMarkovField_apply_zero, twoCompartmentMarkovField_apply_one]; ring

/-- `ODE.twoCompartmentMarkovField` points inward on the boundary of `ODE.nonnegOrthant (Fin 2)`. -/
theorem twoCompartmentMarkovField_inward {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ nonnegOrthant (Fin 2)) (i : Fin 2) (hxi : x i = 0) :
    0 ≤ twoCompartmentMarkovField x i := by
  fin_cases i
  · change 0 ≤ -x 0 + x 1; have hx0 : x 0 = 0 := hxi; linarith [hx 1]
  · change 0 ≤ x 0 - x 1; have hx1 : x 1 = 0 := hxi; linarith [hx 0]

/-- `ODE.twoCompartmentMarkovField` is globally `2`-Lipschitz. -/
theorem lipschitzWith_twoCompartmentMarkovField :
    LipschitzWith 2 twoCompartmentMarkovField := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat,
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [PiLp.sub_apply, twoCompartmentMarkovField_apply_zero,
    twoCompartmentMarkovField_apply_one]
  nlinarith [sq_nonneg ((x 0 - y 0) + (x 1 - y 1))]

/-- Exact closed-form trajectory of `ODE.twoCompartmentMarkovField` starting at `!₂[1, 0]` in
`ODE.massSimplex (Fin 2) 1`. -/
noncomputable def twoCompartmentMarkovSol (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 + Real.exp (-2 * t)) / 2, (1 - Real.exp (-2 * t)) / 2]

/-- Defining equality for `ODE.twoCompartmentMarkovSol`. -/
theorem twoCompartmentMarkovSol_def (t : ℝ) :
    twoCompartmentMarkovSol t =
      WithLp.toLp 2 ![(1 + Real.exp (-2 * t)) / 2, (1 - Real.exp (-2 * t)) / 2] := rfl

/-- Zeroth coordinate of `ODE.twoCompartmentMarkovSol t`. -/
@[simp, grind =]
theorem twoCompartmentMarkovSol_apply_zero (t : ℝ) :
    twoCompartmentMarkovSol t 0 = (1 + Real.exp (-2 * t)) / 2 := rfl

/-- First coordinate of `ODE.twoCompartmentMarkovSol t`. -/
@[simp, grind =]
theorem twoCompartmentMarkovSol_apply_one (t : ℝ) :
    twoCompartmentMarkovSol t 1 = (1 - Real.exp (-2 * t)) / 2 := rfl

/-- `ODE.twoCompartmentMarkovSol` starts at `!₂[1, 0]` in `ODE.massSimplex (Fin 2) 1`. -/
theorem twoCompartmentMarkovSol_zero_mem : twoCompartmentMarkovSol 0 ∈ massSimplex (Fin 2) 1 :=
  ⟨fun i ↦ by fin_cases i <;> simp, by rw [Fin.sum_univ_two]; simp⟩

/-- `ODE.twoCompartmentMarkovSol` solves `x' = twoCompartmentMarkovField x` everywhere on `ℝ`. -/
theorem hasDerivAt_twoCompartmentMarkovSol (t : ℝ) :
    HasDerivAt twoCompartmentMarkovSol
      (twoCompartmentMarkovField (twoCompartmentMarkovSol t)) t := by
  have hd_lin : HasDerivAt (fun s : ℝ ↦ (-2 : ℝ) * s) (-2) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-2 : ℝ)
  have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    simpa only [mul_comm (Real.exp (-2 * t)) (-2 : ℝ)] using hd_lin.exp
  have hpi : HasDerivAt (fun s : ℝ ↦ ![(1 + Real.exp (-2 * s)) / 2, (1 - Real.exp (-2 * s)) / 2])
      ![-twoCompartmentMarkovSol t 0 + twoCompartmentMarkovSol t 1,
        twoCompartmentMarkovSol t 0 - twoCompartmentMarkovSol t 1] t := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · change HasDerivAt (fun s : ℝ ↦ (1 + Real.exp (-2 * s)) / 2)
        (-twoCompartmentMarkovSol t 0 + twoCompartmentMarkovSol t 1) t
      convert ((hasDerivAt_const t (1 : ℝ)).add hd_exp).div_const 2 using 1
      simp only [twoCompartmentMarkovSol_apply_zero, twoCompartmentMarkovSol_apply_one]; ring
    · change HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-2 * s)) / 2)
        (twoCompartmentMarkovSol t 0 - twoCompartmentMarkovSol t 1) t
      convert ((hasDerivAt_const t (1 : ℝ)).sub hd_exp).div_const 2 using 1
      simp only [twoCompartmentMarkovSol_apply_zero, twoCompartmentMarkovSol_apply_one]; ring
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hpi

/-- Non-vacuity witness: `ODE.twoCompartmentMarkovSol` stays in `ODE.massSimplex (Fin 2) 1` for
every `t ≥ 0` (via `ODE.mem_massSimplex_of_inward_conservative`). -/
theorem twoCompartmentMarkovSol_mem_massSimplex {t : ℝ} (ht : 0 ≤ t) :
    twoCompartmentMarkovSol t ∈ massSimplex (Fin 2) 1 :=
  mem_massSimplex_of_inward_conservative
    (v := fun _ ↦ twoCompartmentMarkovField) (L := 2) (a := 0) (b := t)
    (HasDerivAt.continuousOn fun s _ ↦ hasDerivAt_twoCompartmentMarkovSol s)
    (fun s _ ↦ hasDerivAt_twoCompartmentMarkovSol s) twoCompartmentMarkovSol_zero_mem
    (fun _ _ y z ↦ by
      simpa only [NNReal.coe_ofNat] using lipschitzWith_twoCompartmentMarkovField.norm_sub_le y z)
    (fun _ _ y ↦ twoCompartmentMarkovField_sum_eq_zero y)
    (fun _ _ y hy i hyi ↦ twoCompartmentMarkovField_inward hy i hyi) t ⟨ht, le_rfl⟩

/-- Constant conservative drift `!₂[-1, 1]` on `EuclideanSpace ℝ (Fin 2)`, serving as a sharpness
counterexample showing that dropping the inward-pointing boundary condition breaks forward
invariance of `ODE.nonnegOrthant` and `ODE.massSimplex`. -/
def constantDriftField : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]

/-- Defining equality for `ODE.constantDriftField`. -/
theorem constantDriftField_def : constantDriftField = WithLp.toLp 2 ![-1, 1] := rfl

/-- Zeroth coordinate of `ODE.constantDriftField`. -/
@[simp, grind =]
theorem constantDriftField_apply_zero : constantDriftField 0 = -1 := rfl

/-- First coordinate of `ODE.constantDriftField`. -/
@[simp, grind =]
theorem constantDriftField_apply_one : constantDriftField 1 = 1 := rfl

/-- Sharpness counterexample: the conservative, globally `0`-Lipschitz ODE
`x'(t) = constantDriftField` admits a solution starting in `massSimplex (Fin 2) 1` at `t = 0` that
leaves `nonnegOrthant (Fin 2)` (and hence `massSimplex (Fin 2) 1`) at `t = 1`. -/
theorem constantDrift_leaves_nonnegOrthant :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      x 0 ∈ massSimplex (Fin 2) 1 ∧ (∑ i, constantDriftField i = 0) ∧
      (∀ t, HasDerivAt x constantDriftField t) ∧
      x 1 ∉ nonnegOrthant (Fin 2) ∧ x 1 ∉ massSimplex (Fin 2) 1 := by
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![-t, 1 + t]
  refine ⟨x, ⟨fun i ↦ by fin_cases i <;> simp [x], by rw [Fin.sum_univ_two]; simp [x]⟩,
    by rw [Fin.sum_univ_two]; norm_num, fun t ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpi : HasDerivAt (fun s : ℝ ↦ ![-s, 1 + s]) ![-1, 1] t := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact (hasDerivAt_id' t).neg
      · exact (hasDerivAt_id' t).const_add (1 : ℝ)
    exact (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hpi
  · have h0 : 0 ≤ x 1 0 := h 0; simp only [x, Matrix.cons_val_zero] at h0; linarith
  · have h0 : 0 ≤ x 1 0 := h.1 0; simp only [x, Matrix.cons_val_zero] at h0; linarith

end Witnesses

end ODE
