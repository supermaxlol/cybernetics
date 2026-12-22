/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Optimization/Control/RobustInvariantSet.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time Admissible Sets, Maximal Robust Positively Invariant Sets, and Barrier Conditions

Foundational set-theoretic, trigonometric-saturation, Carathéodory-trajectory, and Pontryagin
barrier theory for continuous-time nonlinear systems with measurable disturbances on real Banach
spaces, proved under standard Lean axioms:

1. **Constrained state space and active-constraint geometry (`namespace Dynamics`)**:
   closed constraint set `Dynamics.constrainedStateSet g = {x | ∀ i, g i x ≤ 0}`, strict interior
   `Dynamics.strictConstrainedStateSet g = {x | ∀ i, g i x < 0}`, active constraint boundary
   `Dynamics.activeConstraintBoundary g = {x | ∃ i, g i x = 0}`, active index sets
   `Dynamics.activeConstraintIndices g x`, partition identities, and topological closedness and
   openness.
2. **Interval saturation and sinusoidal box extrema (`namespace Real`)**:
   box clamping `Real.sat x hi lo = max lo (min hi x)`, range membership, endpoint saturation,
   metric projection optimality `|x - Real.sat x hi lo| ≤ |x - y|`, `1`-Lipschitz continuity, and
   exact box maximization and minimization of `u ↦ Real.sin (u - δ)` on `[lo, hi]` and symmetric
   intervals `[-B, B]`.
3. **Continuous-time disturbed Carathéodory trajectories, admissible sets, and MRPI sets
   (`namespace Dynamics`)**:
   measurable disturbance processes `Dynamics.MeasurableDisturbanceSet D t₀`, Carathéodory integral
   solutions `Dynamics.IsCaratheodorySolFrom f d t₀ x₀ x`, time-shift, translation, and gluing
   concatenation, the admissible set `Dynamics.admissibleSet f D G t₀`, continuous-time robust
   positive invariance `Dynamics.IsContRobustPosInvariant`, the maximal robust positively invariant
   (MRPI) set `Dynamics.mrpiSet f D G t₀`, invariance and `IsGreatest` / `sUnion` maximality of the
   MRPI set, disturbance monotonicity, subsingleton collapse, and semi-permeability / non-reentry
   criteria.
4. **Barrier sets and Pontryagin invariance-barrier necessary conditions (`namespace Dynamics`)**:
   interior-relative boundary barriers `Dynamics.barrierSet A G_minus = frontier A ∩ G_minus`
   (`[\partial \mathcal{A}]_-` and `[\partial \mathcal{M}]_-`), backward adjoint trajectories
   `Dynamics.IsAdjointTrajectoryOn`, maximized and minimized zero-Hamiltonian conditions, ultimate
   constraint tangentiality `Dynamics.IsMaxUltimateTangentialAt` and
   `Dynamics.IsMinUltimateTangentialAt`, bundled barrier necessary conditions
   `Dynamics.SatisfiesMRPIBarrierConditions` and `Dynamics.SatisfiesAdmissibleBarrierConditions`,
   Hamiltonian invariance, costate-negation duality, and explicit double-integrator witnesses.

## Main definitions

- `Dynamics.constrainedStateSet`, `Dynamics.strictConstrainedStateSet`,
  `Dynamics.activeConstraintBoundary`, `Dynamics.activeConstraintIndices`: inequality-constrained
  state sets and active constraint indices.
- `Real.sat`: interval saturation (box clamping) operator.
- `Dynamics.MeasurableDisturbanceSet`, `Dynamics.IsCaratheodorySolFrom`, `Dynamics.admissibleSet`,
  `Dynamics.IsContRobustPosInvariant`, `Dynamics.mrpiSet`: Carathéodory trajectories, admissible
  sets, and continuous-time MRPI sets.
- `Dynamics.barrierSet`, `Dynamics.IsAdjointTrajectoryOn`, `Dynamics.IsMaxHamiltonianZeroOn`,
  `Dynamics.IsMinHamiltonianZeroOn`, `Dynamics.IsMaxUltimateTangentialAt`,
  `Dynamics.IsMinUltimateTangentialAt`, `Dynamics.SatisfiesMRPIBarrierConditions`,
  `Dynamics.SatisfiesAdmissibleBarrierConditions`: barrier sets and Pontryagin invariance-barrier
  necessary conditions.

## Main results

- `Dynamics.strictConstrainedStateSet_subset`,
  `Dynamics.strictConstrainedStateSet_disjoint_activeConstraintBoundary`,
  `Dynamics.constrainedStateSet_eq_union`, `Dynamics.isClosed_constrainedStateSet`,
  `Dynamics.isOpen_strictConstrainedStateSet`, `Dynamics.frontier_constrainedStateSet_subset`.
- `Real.sat_mem_Icc`, `Real.sat_eq_of_mem_Icc`, `Real.sat_eq_right_of_le`,
  `Real.sat_eq_left_of_ge`, `Real.abs_sub_sat_le`, `Real.lipschitzWith_sat`, `Real.continuous_sat`,
  `Real.sin_le_sin_sat_add_half_pi`, `Real.sin_sat_sub_half_pi_le_sin`,
  `Real.sin_le_sin_sat_add_half_pi_symm`, `Real.sin_sat_sub_half_pi_le_sin_symm`.
- `Dynamics.IsCaratheodorySolFrom.apply_self`, `Dynamics.IsCaratheodorySolFrom.of_hasDerivWithinAt`,
  `Dynamics.IsCaratheodorySolFrom.shift`, `Dynamics.IsCaratheodorySolFrom.translate`,
  `Dynamics.IsCaratheodorySolFrom.concat`, `Dynamics.isContRobustPosInvariant_mrpiSet`,
  `Dynamics.isGreatest_mrpiSet`, `Dynamics.mrpiSet_eq_sUnion_rpi`,
  `Dynamics.mrpiSet_subset_admissibleSet`, `Dynamics.mrpiSet_antitone_disturbance`,
  `Dynamics.admissibleSet_monotone_disturbance`,
  `Dynamics.mem_mrpiSet_iff_mem_admissibleSet_of_subsingleton`,
  `Dynamics.mrpiSet_eq_admissibleSet_of_subsingleton`,
  `Dynamics.not_mem_mrpiSet_of_exists_notMem`,
  `Dynamics.not_mem_mrpiSet_of_eventually_notMem`,
  `Dynamics.not_mem_admissibleSet_of_notMem_before_exit`,
  `Dynamics.not_mem_admissibleSet_of_notMem_on_Icc`.
- `Dynamics.IsAdjointTrajectoryOn.neg`,
  `Dynamics.IsAdjointTrajectoryOn.hamiltonian_const_of_fixed_disturbance`,
  `Dynamics.SatisfiesMRPIBarrierConditions.terminal_mem_boundary`,
  `Dynamics.SatisfiesAdmissibleBarrierConditions.terminal_mem_boundary`,
  `Dynamics.IsMaxHamiltonianZeroOn.neg`, `Dynamics.IsMinHamiltonianZeroOn.neg`,
  `Dynamics.barrier_nonpos_on_Icc_of_deriv_nonpos`,
  `Dynamics.witness_doubleIntegrator_admissible_barrier`,
  `Dynamics.witness_doubleIntegrator_mrpi_barrier`.

## References

* F. Blanchini and S. Miani, *Set-Theoretic Methods in Control*, 2nd ed., Birkhäuser, 2015.
* J.-P. Aubin, *Viability Theory*, Birkhäuser, 1991.
* L. S. Pontryagin, V. G. Boltyanskii, R. V. Gamkrelidze, and E. F. Mishchenko,
  *The Mathematical Theory of Optimal Processes*, Interscience, 1962.

## Tags

optimal control, robust positive invariance, admissible set, Carathéodory solution, barrier
conditions, Pontryagin maximum principle
-/


open Filter Function MeasureTheory Set
open scoped Topology Interval

/-! ## Part 1: Constrained State Space and Active-Constraint Geometry -/

namespace Dynamics

section ConstrainedState

variable {ι E : Type*}

/-- The **constrained state set** `{x | ∀ i, g i x ≤ 0}` defined by inequality constraints
`g : ι → E → ℝ`. -/
def constrainedStateSet (g : ι → E → ℝ) : Set E := {x | ∀ i, g i x ≤ 0}

lemma constrainedStateSet_def (g : ι → E → ℝ) :
    constrainedStateSet g = {x | ∀ i, g i x ≤ 0} := rfl

lemma mem_constrainedStateSet_iff (g : ι → E → ℝ) (x : E) :
    x ∈ constrainedStateSet g ↔ ∀ i, g i x ≤ 0 := Iff.rfl

/-- The **strictly constrained state set** `{x | ∀ i, g i x < 0}` where every inequality
constraint `g i x ≤ 0` holds strictly. -/
def strictConstrainedStateSet (g : ι → E → ℝ) : Set E := {x | ∀ i, g i x < 0}

lemma strictConstrainedStateSet_def (g : ι → E → ℝ) :
    strictConstrainedStateSet g = {x | ∀ i, g i x < 0} := rfl

lemma mem_strictConstrainedStateSet_iff (g : ι → E → ℝ) (x : E) :
    x ∈ strictConstrainedStateSet g ↔ ∀ i, g i x < 0 := Iff.rfl

/-- The **active constraint boundary** `{x | ∃ i, g i x = 0}` where at least one constraint
vanishes. -/
def activeConstraintBoundary (g : ι → E → ℝ) : Set E := {x | ∃ i, g i x = 0}

lemma activeConstraintBoundary_def (g : ι → E → ℝ) :
    activeConstraintBoundary g = {x | ∃ i, g i x = 0} := rfl

lemma mem_activeConstraintBoundary_iff (g : ι → E → ℝ) (x : E) :
    x ∈ activeConstraintBoundary g ↔ ∃ i, g i x = 0 := Iff.rfl

/-- The set of **active constraint indices** `{i | g i x = 0}` at state `x`. -/
def activeConstraintIndices (g : ι → E → ℝ) (x : E) : Set ι := {i | g i x = 0}

lemma activeConstraintIndices_def (g : ι → E → ℝ) (x : E) :
    activeConstraintIndices g x = {i | g i x = 0} := rfl

@[simp, grind =]
lemma mem_activeConstraintIndices_iff (g : ι → E → ℝ) (x : E) (i : ι) :
    i ∈ activeConstraintIndices g x ↔ g i x = 0 := Iff.rfl

/-- `x` lies on the active constraint boundary iff its active constraint index set is nonempty. -/
lemma mem_activeConstraintBoundary_iff_nonempty_activeConstraintIndices (g : ι → E → ℝ) (x : E) :
    x ∈ activeConstraintBoundary g ↔ (activeConstraintIndices g x).Nonempty := Iff.rfl

/-- Every strictly constrained state satisfies all non-strict inequality constraints. -/
theorem strictConstrainedStateSet_subset (g : ι → E → ℝ) :
    strictConstrainedStateSet g ⊆ constrainedStateSet g :=
  fun _ hx i ↦ le_of_lt (hx i)

/-- The strictly constrained state set is disjoint from the active constraint boundary. -/
theorem strictConstrainedStateSet_disjoint_activeConstraintBoundary (g : ι → E → ℝ) :
    Disjoint (strictConstrainedStateSet g) (activeConstraintBoundary g) :=
  Set.disjoint_left.mpr fun _ hx ⟨i, hi⟩ ↦ by
    have hlt := hx i
    linarith

/-- Partition of `constrainedStateSet g` into `strictConstrainedStateSet g` and the active
boundary states in `constrainedStateSet g ∩ activeConstraintBoundary g`. -/
theorem constrainedStateSet_eq_union (g : ι → E → ℝ) :
    constrainedStateSet g =
      strictConstrainedStateSet g ∪ (constrainedStateSet g ∩ activeConstraintBoundary g) := by
  ext x
  simp only [mem_constrainedStateSet_iff, mem_union, mem_strictConstrainedStateSet_iff,
    mem_inter_iff, mem_activeConstraintBoundary_iff]
  constructor
  · intro hx
    by_cases hlt : ∀ i, g i x < 0
    · exact Or.inl hlt
    · push Not at hlt
      obtain ⟨i, hi⟩ := hlt
      exact Or.inr ⟨hx, i, le_antisymm (hx i) hi⟩
  · rintro (hlt | ⟨hx, _⟩)
    · exact fun i ↦ le_of_lt (hlt i)
    · exact hx

/-- When every constraint function `g i` is continuous, `constrainedStateSet g` is closed. -/
theorem isClosed_constrainedStateSet [TopologicalSpace E] {g : ι → E → ℝ}
    (hg : ∀ i, Continuous (g i)) : IsClosed (constrainedStateSet g) := by
  have heq : constrainedStateSet g = ⋂ i, {x | g i x ≤ 0} := by
    ext x; simp [mem_constrainedStateSet_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le (hg i) continuous_const

/-- When `ι` is finite and every `g i` is continuous, `strictConstrainedStateSet g` is open. -/
theorem isOpen_strictConstrainedStateSet [TopologicalSpace E] [Finite ι] {g : ι → E → ℝ}
    (hg : ∀ i, Continuous (g i)) : IsOpen (strictConstrainedStateSet g) := by
  have heq : strictConstrainedStateSet g = ⋂ i, {x | g i x < 0} := by
    ext x; simp [mem_strictConstrainedStateSet_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (hg i) continuous_const

/-- Under finite continuous constraints, the topological frontier of `constrainedStateSet g` is
contained in `constrainedStateSet g ∩ activeConstraintBoundary g`. -/
theorem frontier_constrainedStateSet_subset [TopologicalSpace E] [Finite ι] {g : ι → E → ℝ}
    (hg : ∀ i, Continuous (g i)) :
    frontier (constrainedStateSet g) ⊆
      constrainedStateSet g ∩ activeConstraintBoundary g := by
  intro x hx
  have hx_mem : x ∈ constrainedStateSet g :=
    (isClosed_constrainedStateSet hg).closure_eq ▸ hx.1
  have hx_not_int : x ∉ interior (constrainedStateSet g) := hx.2
  have hx_not_strict : x ∉ strictConstrainedStateSet g := fun hlt ↦
    hx_not_int (interior_maximal (strictConstrainedStateSet_subset g)
      (isOpen_strictConstrainedStateSet hg) hlt)
  refine ⟨hx_mem, ?_⟩
  simp only [mem_strictConstrainedStateSet_iff, not_forall, not_lt] at hx_not_strict
  obtain ⟨i, hi⟩ := hx_not_strict
  exact ⟨i, le_antisymm (hx_mem i) hi⟩

end ConstrainedState

end Dynamics

/-! ## Part 2: Interval Saturation and Sinusoidal Box Extrema -/

namespace Real

section Saturation

/-- **Interval saturation (box clamping)** `max lo (min hi x)` projecting `x : ℝ` onto the
closed interval `[lo, hi]` when `lo ≤ hi`. -/
def sat (x hi lo : ℝ) : ℝ := max lo (min hi x)

lemma sat_def : sat = fun x hi lo ↦ max lo (min hi x) := rfl

@[simp, grind =]
lemma sat_apply (x hi lo : ℝ) : sat x hi lo = max lo (min hi x) := rfl

/-- When `lo ≤ hi`, `Real.sat x hi lo` belongs to `Set.Icc lo hi`. -/
theorem sat_mem_Icc {x hi lo : ℝ} (h : lo ≤ hi) : sat x hi lo ∈ Icc lo hi :=
  ⟨le_max_left lo (min hi x), max_le h (min_le_left hi x)⟩

/-- If `x ∈ Set.Icc lo hi`, then `Real.sat x hi lo = x`. -/
theorem sat_eq_of_mem_Icc {x hi lo : ℝ} (hx : x ∈ Icc lo hi) : sat x hi lo = x := by
  rw [sat_apply, min_eq_right hx.2, max_eq_right hx.1]

/-- Upper saturation: if `lo ≤ hi` and `hi ≤ x`, then `Real.sat x hi lo = hi`. -/
theorem sat_eq_right_of_le {x hi lo : ℝ} (h : lo ≤ hi) (hx : hi ≤ x) : sat x hi lo = hi := by
  rw [sat_apply, min_eq_left hx, max_eq_right h]

/-- Lower saturation: if `lo ≤ hi` and `x ≤ lo`, then `Real.sat x hi lo = lo`. -/
theorem sat_eq_left_of_ge {x hi lo : ℝ} (h : lo ≤ hi) (hx : x ≤ lo) : sat x hi lo = lo := by
  rw [sat_apply, min_eq_right (hx.trans h), max_eq_left hx]

/-- Nearest-point projection property on `[lo, hi]`: `|x - Real.sat x hi lo| ≤ |x - y|` for every
`y ∈ Set.Icc lo hi`. -/
theorem abs_sub_sat_le {x hi lo y : ℝ} (hy : y ∈ Icc lo hi) :
    |x - sat x hi lo| ≤ |x - y| := by
  have h : lo ≤ hi := hy.1.trans hy.2
  rcases le_total x lo with hxl | hxl
  · rw [sat_eq_left_of_ge h hxl, abs_of_nonpos (sub_nonpos.mpr hxl),
      abs_of_nonpos (sub_nonpos.mpr (hxl.trans hy.1))]
    linarith [hy.1]
  · rcases le_total x hi with hxh | hxh
    · rw [sat_eq_of_mem_Icc ⟨hxl, hxh⟩, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [sat_eq_right_of_le h hxh, abs_of_nonneg (sub_nonneg.mpr hxh),
        abs_of_nonneg (sub_nonneg.mpr (hy.2.trans hxh))]
      linarith [hy.2]

/-- `x ↦ Real.sat x hi lo` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_sat (hi lo : ℝ) : LipschitzWith 1 (fun x ↦ sat x hi lo) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, sat_apply]
  have hmin_eq (z : ℝ) : min hi z = -max (-hi) (-z) := by
    rcases le_total hi z with h | h <;> simp [h]
  have hmin : |min hi x - min hi y| ≤ |x - y| := by
    rw [hmin_eq x, hmin_eq y, neg_sub_neg, max_comm (-hi), max_comm (-hi)]
    exact (abs_max_sub_max_le_abs (-y) (-x) (-hi)).trans_eq (by rw [neg_sub_neg])
  rw [max_comm lo, max_comm lo]
  exact (abs_max_sub_max_le_abs (min hi x) (min hi y) lo).trans hmin

/-- `x ↦ Real.sat x hi lo` is continuous on `ℝ`. -/
theorem continuous_sat (hi lo : ℝ) : Continuous (fun x ↦ sat x hi lo) :=
  (lipschitzWith_sat hi lo).continuous

end Saturation

section SinusoidalBoxExtrema

/-- **Box maximization of `u ↦ Real.sin (u - δ)` on `[lo, hi]`:** when `[lo - δ, hi - δ]` lies in
`[-π, π]` with `hi - δ ≥ -π / 2`, `lo - δ ≤ π / 2`, and `lo + hi - 2 * δ ≥ -π`, the supremum over
`u ∈ [lo, hi]` is attained at `Real.sat (δ + Real.pi / 2) hi lo`. -/
theorem sin_le_sin_sat_add_half_pi {lo hi δ u : ℝ}
    (hlo_hi : lo ≤ hi)
    (_ : lo - δ ≥ -Real.pi)
    (_ : hi - δ ≤ Real.pi)
    (_ : hi - δ ≥ -Real.pi / 2)
    (hlo_half : lo - δ ≤ Real.pi / 2)
    (hsum : lo + hi - 2 * δ ≥ -Real.pi)
    (hu : u ∈ Icc lo hi) :
    Real.sin (u - δ) ≤ Real.sin (sat (δ + Real.pi / 2) hi lo - δ) := by
  rcases le_total (δ + Real.pi / 2) hi with hle | hge
  · have hmem : δ + Real.pi / 2 ∈ Icc lo hi := ⟨by linarith, hle⟩
    rw [sat_eq_of_mem_Icc hmem, add_sub_cancel_left, Real.sin_pi_div_two]
    exact Real.sin_le_one _
  · rw [sat_eq_right_of_le hlo_hi hge]
    have hhi_le_half : hi - δ ≤ Real.pi / 2 := by linarith
    rcases le_total (-(Real.pi / 2)) (u - δ) with hu_half | hu_half
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two hu_half hhi_le_half (by linarith [hu.2])
    · have hrefl : Real.sin (u - δ) = Real.sin (-Real.pi - (u - δ)) := by
        have h1 : Real.sin (-Real.pi - (u - δ)) = -Real.sin ((u - δ) + Real.pi) := by
          rw [show -Real.pi - (u - δ) = -((u - δ) + Real.pi) by ring, Real.sin_neg]
        rw [h1, Real.sin_add_pi, neg_neg]
      rw [hrefl]
      have hrefl_lo : -(Real.pi / 2) ≤ -Real.pi - (u - δ) := by linarith
      have hrefl_hi : -Real.pi - (u - δ) ≤ hi - δ := by linarith [hu.1]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two hrefl_lo hhi_le_half hrefl_hi

/-- **Box minimization of `u ↦ Real.sin (u - δ)` on `[lo, hi]`:** when `[lo - δ, hi - δ]` lies in
`[-π, π]` with `hi - δ ≥ -π / 2`, `lo - δ ≤ π / 2`, and `lo + hi - 2 * δ ≤ π`, the infimum over
`u ∈ [lo, hi]` is attained at `Real.sat (δ - Real.pi / 2) hi lo`. -/
theorem sin_sat_sub_half_pi_le_sin {lo hi δ u : ℝ}
    (hlo_hi : lo ≤ hi)
    (_ : lo - δ ≥ -Real.pi)
    (_ : hi - δ ≤ Real.pi)
    (hhi_half : hi - δ ≥ -Real.pi / 2)
    (_ : lo - δ ≤ Real.pi / 2)
    (hsum : lo + hi - 2 * δ ≤ Real.pi)
    (hu : u ∈ Icc lo hi) :
    Real.sin (sat (δ - Real.pi / 2) hi lo - δ) ≤ Real.sin (u - δ) := by
  rcases le_total lo (δ - Real.pi / 2) with hge | hle
  · have hmem : δ - Real.pi / 2 ∈ Icc lo hi := ⟨hge, by linarith⟩
    rw [sat_eq_of_mem_Icc hmem, sub_sub_cancel_left, Real.sin_neg, Real.sin_pi_div_two]
    exact Real.neg_one_le_sin _
  · rw [sat_eq_left_of_ge hlo_hi hle]
    have hlo_ge_half : -(Real.pi / 2) ≤ lo - δ := by linarith
    rcases le_total (u - δ) (Real.pi / 2) with hu_half | hu_half
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two hlo_ge_half hu_half (by linarith [hu.1])
    · have hrefl : Real.sin (u - δ) = Real.sin (Real.pi - (u - δ)) :=
        (Real.sin_pi_sub (u - δ)).symm
      rw [hrefl]
      have hrefl_lo : lo - δ ≤ Real.pi - (u - δ) := by linarith [hu.2]
      have hrefl_hi : Real.pi - (u - δ) ≤ Real.pi / 2 := by linarith
      exact Real.sin_le_sin_of_le_of_le_pi_div_two hlo_ge_half hrefl_hi hrefl_lo

/-- Symmetric-box specialization of `Real.sin_le_sin_sat_add_half_pi` on `[-B, B]` for
`0 ≤ B ≤ π / 2` and `|δ| ≤ π / 2`. -/
theorem sin_le_sin_sat_add_half_pi_symm {B δ u : ℝ}
    (hB0 : 0 ≤ B) (hB : B ≤ Real.pi / 2) (hδ : |δ| ≤ Real.pi / 2) (hu : u ∈ Icc (-B) B) :
    Real.sin (u - δ) ≤ Real.sin (sat (δ + Real.pi / 2) B (-B) - δ) := by
  rw [abs_le] at hδ
  exact sin_le_sin_sat_add_half_pi (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) hu

/-- Symmetric-box specialization of `Real.sin_sat_sub_half_pi_le_sin` on `[-B, B]` for
`0 ≤ B ≤ π / 2` and `|δ| ≤ π / 2`. -/
theorem sin_sat_sub_half_pi_le_sin_symm {B δ u : ℝ}
    (hB0 : 0 ≤ B) (hB : B ≤ Real.pi / 2) (hδ : |δ| ≤ Real.pi / 2) (hu : u ∈ Icc (-B) B) :
    Real.sin (sat (δ - Real.pi / 2) B (-B) - δ) ≤ Real.sin (u - δ) := by
  rw [abs_le] at hδ
  exact sin_sat_sub_half_pi_le_sin (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) hu

end SinusoidalBoxExtrema

end Real

/-! ## Part 3: Continuous-Time Admissible Sets, RPI Sets, and MRPI Sets -/

namespace Dynamics

section ContinuousRPIDefs

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set of measurable disturbance/control signals `d : ℝ → W` taking values in `D` for all
times `t ≥ t₀`. -/
def MeasurableDisturbanceSet [MeasurableSpace W] (D : Set W) (t₀ : ℝ) : Set (ℝ → W) :=
  {d | Measurable d ∧ ∀ t ≥ t₀, d t ∈ D}

lemma MeasurableDisturbanceSet_def [MeasurableSpace W] (D : Set W) (t₀ : ℝ) :
    MeasurableDisturbanceSet D t₀ = {d | Measurable d ∧ ∀ t ≥ t₀, d t ∈ D} := rfl

lemma mem_measurableDisturbanceSet_iff [MeasurableSpace W] (D : Set W) (t₀ : ℝ) (d : ℝ → W) :
    d ∈ MeasurableDisturbanceSet D t₀ ↔ Measurable d ∧ ∀ t ≥ t₀, d t ∈ D := Iff.rfl

/-- Constant signals valued in `D` belong to `MeasurableDisturbanceSet D t₀`. -/
lemma const_mem_measurableDisturbanceSet [MeasurableSpace W] {D : Set W} {w : W} (hw : w ∈ D)
    (t₀ : ℝ) : (fun _ : ℝ ↦ w) ∈ MeasurableDisturbanceSet D t₀ :=
  ⟨measurable_const, fun _ _ ↦ hw⟩

/-- `x : ℝ → E` is a **Carathéodory integral solution** of `ẋ = f(x, d(t))` starting from
`(t₀, x₀)` on `[t₀, ∞)`. -/
def IsCaratheodorySolFrom (f : E → W → E) (d : ℝ → W) (t₀ : ℝ) (x₀ : E)
    (x : ℝ → E) : Prop :=
  ContinuousOn x (Ici t₀) ∧
    ∀ t ≥ t₀, IntervalIntegrable (fun s ↦ f (x s) (d s)) volume t₀ t ∧
      x t = x₀ + ∫ s in t₀..t, f (x s) (d s)

lemma isCaratheodorySolFrom_def (f : E → W → E) (d : ℝ → W) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) :
    IsCaratheodorySolFrom f d t₀ x₀ x ↔
      ContinuousOn x (Ici t₀) ∧
        ∀ t ≥ t₀, IntervalIntegrable (fun s ↦ f (x s) (d s)) volume t₀ t ∧
          x t = x₀ + ∫ s in t₀..t, f (x s) (d s) := Iff.rfl

/-- A Carathéodory solution from `(t₀, x₀)` evaluates to `x₀` at `t = t₀`. -/
theorem IsCaratheodorySolFrom.apply_self {f : E → W → E} {d : ℝ → W} {t₀ : ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsCaratheodorySolFrom f d t₀ x₀ x) : x t₀ = x₀ := by
  have h := (hx.2 t₀ le_rfl).2
  simpa only [intervalIntegral.integral_same, add_zero] using h

/-- Restricting a Carathéodory solution from `(t₀, x₀)` to a later initial time `t₁ ≥ t₀` yields
a Carathéodory solution from `(t₁, x t₁)`. -/
theorem IsCaratheodorySolFrom.shift {f : E → W → E} {d : ℝ → W} {t₀ t₁ : ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsCaratheodorySolFrom f d t₀ x₀ x) (ht₁ : t₁ ≥ t₀) :
    IsCaratheodorySolFrom f d t₁ (x t₁) x := by
  refine ⟨hx.1.mono (Ici_subset_Ici.mpr ht₁), fun t ht ↦ ?_⟩
  have h01 := hx.2 t₁ ht₁
  have h0t := hx.2 t (ht₁.trans ht)
  have h1t_int : IntervalIntegrable (fun s ↦ f (x s) (d s)) volume t₁ t :=
    h0t.1.mono_set (by rw [uIcc_of_le ht, uIcc_of_le (ht₁.trans ht)]; exact Icc_subset_Icc_left ht₁)
  refine ⟨h1t_int, ?_⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals h01.1 h1t_int
  rw [h01.2, h0t.2, ← hadj, add_assoc]

/-- The **continuous-time admissible set** `\mathcal{A}(f, D, G, t₀)` of initial states `x₀`
from which *there exists* a measurable disturbance/control `d ∈ MeasurableDisturbanceSet D t₀`
and a Carathéodory trajectory remaining in `G` for all `t ≥ t₀`. -/
def admissibleSet [MeasurableSpace W] (f : E → W → E) (D : Set W) (G : Set E)
    (t₀ : ℝ) : Set E :=
  {x₀ | ∃ d ∈ MeasurableDisturbanceSet D t₀,
    ∃ x, IsCaratheodorySolFrom f d t₀ x₀ x ∧ ∀ t ≥ t₀, x t ∈ G}

lemma admissibleSet_def [MeasurableSpace W] (f : E → W → E) (D : Set W) (G : Set E) (t₀ : ℝ) :
    admissibleSet f D G t₀ =
      {x₀ | ∃ d ∈ MeasurableDisturbanceSet D t₀,
        ∃ x, IsCaratheodorySolFrom f d t₀ x₀ x ∧ ∀ t ≥ t₀, x t ∈ G} := rfl

lemma mem_admissibleSet_iff [MeasurableSpace W] (f : E → W → E) (D : Set W) (G : Set E)
    (t₀ : ℝ) (x₀ : E) :
    x₀ ∈ admissibleSet f D G t₀ ↔
      ∃ d ∈ MeasurableDisturbanceSet D t₀,
        ∃ x, IsCaratheodorySolFrom f d t₀ x₀ x ∧ ∀ t ≥ t₀, x t ∈ G := Iff.rfl

/-- `Ω : Set E` is **continuous-time robust positively invariant (RPI)** for `(f, D, t₀)` if
every Carathéodory solution starting in `Ω` at `t₀` under any measurable disturbance
`d ∈ MeasurableDisturbanceSet D t₀` stays in `Ω` for all `t ≥ t₀`. -/
def IsContRobustPosInvariant [MeasurableSpace W] (f : E → W → E) (D : Set W) (t₀ : ℝ)
    (Ω : Set E) : Prop :=
  ∀ x₀ ∈ Ω, ∀ d ∈ MeasurableDisturbanceSet D t₀,
    ∀ x, IsCaratheodorySolFrom f d t₀ x₀ x → ∀ t ≥ t₀, x t ∈ Ω

lemma isContRobustPosInvariant_def [MeasurableSpace W] (f : E → W → E) (D : Set W) (t₀ : ℝ)
    (Ω : Set E) :
    IsContRobustPosInvariant f D t₀ Ω ↔
      ∀ x₀ ∈ Ω, ∀ d ∈ MeasurableDisturbanceSet D t₀,
        ∀ x, IsCaratheodorySolFrom f d t₀ x₀ x → ∀ t ≥ t₀, x t ∈ Ω := Iff.rfl

/-- The **continuous-time maximal robust positively invariant (MRPI) set**
`\mathcal{M}(f, D, G, t₀)` of initial states `x₀` from which *every* measurable disturbance
`d ∈ MeasurableDisturbanceSet D t₀` and Carathéodory trajectory remains in `G` for all `t ≥ t₀`.
Note that `x₀ ∈ G` is not enforced separately and follows whenever `D` is nonempty and a global
Carathéodory solution exists from `x₀` (see `isGreatest_mrpiSet`). -/
def mrpiSet [MeasurableSpace W] (f : E → W → E) (D : Set W) (G : Set E) (t₀ : ℝ) :
    Set E :=
  {x₀ | ∀ d ∈ MeasurableDisturbanceSet D t₀,
    ∀ x, IsCaratheodorySolFrom f d t₀ x₀ x → ∀ t ≥ t₀, x t ∈ G}

lemma mrpiSet_def [MeasurableSpace W] (f : E → W → E) (D : Set W) (G : Set E) (t₀ : ℝ) :
    mrpiSet f D G t₀ =
      {x₀ | ∀ d ∈ MeasurableDisturbanceSet D t₀,
        ∀ x, IsCaratheodorySolFrom f d t₀ x₀ x → ∀ t ≥ t₀, x t ∈ G} := rfl

lemma mem_mrpiSet_iff [MeasurableSpace W] (f : E → W → E) (D : Set W) (G : Set E)
    (t₀ : ℝ) (x₀ : E) :
    x₀ ∈ mrpiSet f D G t₀ ↔
      ∀ d ∈ MeasurableDisturbanceSet D t₀,
        ∀ x, IsCaratheodorySolFrom f d t₀ x₀ x → ∀ t ≥ t₀, x t ∈ G := Iff.rfl

end ContinuousRPIDefs

section ContinuousRPI

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any curve continuous on `[t₀, ∞)` with `x t₀ = x₀`, right/interior derivative `f (x t) (d t)`
on `[t₀, ∞)`, and interval-integrable velocity is a Carathéodory solution from `(t₀, x₀)`. -/
theorem IsCaratheodorySolFrom.of_hasDerivWithinAt [CompleteSpace E] {f : E → W → E} {d : ℝ → W}
    {t₀ : ℝ} {x₀ : E} {x : ℝ → E} (hx₀ : x t₀ = x₀) (hcont : ContinuousOn x (Ici t₀))
    (hderiv : ∀ t ≥ t₀, HasDerivWithinAt x (f (x t) (d t)) (Ici t₀) t)
    (hint : ∀ t ≥ t₀, IntervalIntegrable (fun s ↦ f (x s) (d s)) volume t₀ t) :
    IsCaratheodorySolFrom f d t₀ x₀ x := by
  refine ⟨hcont, fun t ht ↦ ⟨hint t ht, ?_⟩⟩
  rcases eq_or_lt_of_le ht with rfl | _
  · simp [hx₀]
  · have hderiv_open : ∀ s ∈ Ioo t₀ t, HasDerivAt x (f (x s) (d s)) s := fun s hs ↦
      (hderiv s (le_of_lt hs.1)).hasDerivAt (Ici_mem_nhds hs.1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (hcont.mono Icc_subset_Ici_self) hderiv_open (hint t ht)
    rw [hftc, hx₀]
    abel

/-- Autonomous time translation of a Carathéodory solution by an arbitrary offset `τ : ℝ`. -/
theorem IsCaratheodorySolFrom.translate {f : E → W → E} {d : ℝ → W} {t₀ : ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsCaratheodorySolFrom f d t₀ x₀ x) (τ : ℝ) :
    IsCaratheodorySolFrom f (fun s ↦ d (s - τ)) (t₀ + τ) x₀ (fun s ↦ x (s - τ)) := by
  have hcont : ContinuousOn (fun s ↦ x (s - τ)) (Ici (t₀ + τ)) :=
    hx.1.comp (continuous_id.sub continuous_const).continuousOn (fun s hs ↦ by
      simp only [mem_Ici] at hs ⊢; linarith)
  refine ⟨hcont, fun t ht ↦ ?_⟩
  have ht' : t - τ ≥ t₀ := by linarith
  obtain ⟨hint, heq⟩ := hx.2 (t - τ) ht'
  have hint' : IntervalIntegrable (fun s ↦ f (x (s - τ)) (d (s - τ))) volume (t₀ + τ) t := by
    have hcomp := hint.comp_sub_right τ
    rwa [sub_add_cancel] at hcomp
  refine ⟨hint', ?_⟩
  have hsub := intervalIntegral.integral_comp_sub_right
    (fun s ↦ f (x s) (d s)) τ (a := t₀ + τ) (b := t)
  rw [add_sub_cancel_right] at hsub
  dsimp only
  rw [hsub, heq]

/-- Concatenating two Carathéodory solutions `(x₁, d₁)` from `(t₀, x₀)` up to `t₁ ≥ t₀` and
`(x₂, d₂)` from `(t₁, x₁ t₁)` yields a Carathéodory solution for the switched disturbance
`fun t ↦ if t ≤ t₁ then d₁ t else d₂ t` from `(t₀, x₀)`. -/
theorem IsCaratheodorySolFrom.concat {f : E → W → E} {d₁ d₂ : ℝ → W} {t₀ t₁ : ℝ} {x₀ : E}
    {x₁ x₂ : ℝ → E} (hx₁ : IsCaratheodorySolFrom f d₁ t₀ x₀ x₁)
    (hx₂ : IsCaratheodorySolFrom f d₂ t₁ (x₁ t₁) x₂) (ht₁ : t₁ ≥ t₀) :
    IsCaratheodorySolFrom f (fun t ↦ if t ≤ t₁ then d₁ t else d₂ t) t₀ x₀
      (fun t ↦ if t ≤ t₁ then x₁ t else x₂ t) := by
  let x : ℝ → E := fun t ↦ if t ≤ t₁ then x₁ t else x₂ t
  let d : ℝ → W := fun t ↦ if t ≤ t₁ then d₁ t else d₂ t
  have hcont_left : ContinuousOn x (Icc t₀ t₁) :=
    (hx₁.1.mono Icc_subset_Ici_self).congr fun s hs ↦ by simp only [x, hs.2, ↓reduceIte]
  have hcont_right : ContinuousOn x (Ici t₁) := by
    refine hx₂.1.congr fun s hs ↦ ?_
    rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hlt
    · simp [x, hx₂.apply_self]
    · simp [x, not_le.mpr hlt]
  have hcont : ContinuousOn x (Ici t₀) := by
    have hunion : Ici t₀ = Icc t₀ t₁ ∪ Ici t₁ := (Icc_union_Ici_eq_Ici ht₁).symm
    rw [hunion]
    exact hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Ici
  refine ⟨hcont, fun t ht ↦ ?_⟩
  rcases le_total t t₁ with htt₁ | ht₁t
  · obtain ⟨hint₁, heq₁⟩ := hx₁.2 t ht
    have hcongr : EqOn (fun s ↦ f (x s) (d s)) (fun s ↦ f (x₁ s) (d₁ s)) (uIcc t₀ t) := by
      intro s hs
      rw [uIcc_of_le ht] at hs
      have hs1 : s ≤ t₁ := hs.2.trans htt₁
      simp [x, d, hs1]
    refine ⟨hint₁.congr (hcongr.symm.mono uIoc_subset_uIcc), ?_⟩
    dsimp only
    rw [intervalIntegral.integral_congr hcongr, heq₁]
    simp [htt₁]
  · obtain ⟨hint₁, heq₁⟩ := hx₁.2 t₁ ht₁
    obtain ⟨hint₂, heq₂⟩ := hx₂.2 t ht₁t
    have hcongr₁ : EqOn (fun s ↦ f (x s) (d s)) (fun s ↦ f (x₁ s) (d₁ s)) (uIcc t₀ t₁) := by
      intro s hs
      rw [uIcc_of_le ht₁] at hs
      simp [x, d, hs.2]
    have hint_01 : IntervalIntegrable (fun s ↦ f (x s) (d s)) volume t₀ t₁ :=
      hint₁.congr (hcongr₁.symm.mono uIoc_subset_uIcc)
    have hcongr₂ : EqOn (fun s ↦ f (x s) (d s)) (fun s ↦ f (x₂ s) (d₂ s)) (Ioc t₁ t) := by
      intro s hs
      have hnot : ¬ s ≤ t₁ := not_le.mpr hs.1
      simp [x, d, hnot]
    have hint_1t : IntervalIntegrable (fun s ↦ f (x s) (d s)) volume t₁ t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁t] at hint₂ ⊢
      exact hint₂.congr_fun hcongr₂.symm measurableSet_Ioc
    refine ⟨hint_01.trans hint_1t, ?_⟩
    have hint_eq₁ : ∫ s in t₀..t₁, f (x s) (d s) = ∫ s in t₀..t₁, f (x₁ s) (d₁ s) :=
      intervalIntegral.integral_congr hcongr₁
    have hint_eq₂ : ∫ s in t₁..t, f (x s) (d s) = ∫ s in t₁..t, f (x₂ s) (d₂ s) := by
      rw [intervalIntegral.integral_of_le ht₁t, intervalIntegral.integral_of_le ht₁t]
      exact setIntegral_congr_fun measurableSet_Ioc hcongr₂
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_01 hint_1t,
      hint_eq₁, hint_eq₂, ← add_assoc, ← heq₁, ← heq₂]
    rcases eq_or_lt_of_le ht₁t with rfl | hlt
    · simp [hx₂.apply_self]
    · simp [not_le.mpr hlt]

/-- **Invariance of the MRPI set:** for any autonomous dynamics `f : E → W → E`, `mrpiSet f D G t₀`
is continuous-time robust positively invariant. -/
theorem isContRobustPosInvariant_mrpiSet [MeasurableSpace W] (f : E → W → E)
    (D : Set W) (G : Set E) (t₀ : ℝ) :
    IsContRobustPosInvariant f D t₀ (mrpiSet f D G t₀) := by
  intro x₀ hx₀ d₁ hd₁ x₁ hx₁ t₁ ht₁ d₂ hd₂ x₂ hx₂ τ hτ
  let δ : ℝ := t₁ - t₀
  have ht₁_eq : t₀ + δ = t₁ := by simp [δ]
  have hx₂' : IsCaratheodorySolFrom f (fun s ↦ d₂ (s - δ)) t₁ (x₁ t₁) (fun s ↦ x₂ (s - δ)) := by
    simpa only [ht₁_eq] using hx₂.translate δ
  have hx_cat := hx₁.concat hx₂' ht₁
  let d_cat : ℝ → W := fun s ↦ if s ≤ t₁ then d₁ s else d₂ (s - δ)
  have hd_cat : d_cat ∈ MeasurableDisturbanceSet D t₀ := by
    refine ⟨Measurable.ite measurableSet_Iic hd₁.1
      (hd₂.1.comp (measurable_id.sub measurable_const)), fun s hs ↦ ?_⟩
    by_cases hs1 : s ≤ t₁
    · simp only [d_cat, hs1, ↓reduceIte]
      exact hd₁.2 s hs
    · simp only [d_cat, hs1, ↓reduceIte]
      exact hd₂.2 (s - δ) (by linarith [not_le.mp hs1])
  rcases eq_or_lt_of_le hτ with rfl | hτ_gt
  · have hmem := hx₀ d_cat hd_cat _ hx_cat t₁ ht₁
    simpa [hx₂.apply_self] using hmem
  · have hs_gt : t₁ < τ + δ := by linarith
    have hs_ge : τ + δ ≥ t₀ := by linarith
    have hmem := hx₀ d_cat hd_cat _ hx_cat (τ + δ) hs_ge
    simpa [not_le.mpr hs_gt] using hmem

/-- **Order-theoretic maximality (`IsGreatest`) of the MRPI set:** when `D` is nonempty and
every initial state admits a Carathéodory solution for every measurable disturbance,
`mrpiSet f D G t₀` is the greatest RPI subset of `G`. -/
theorem isGreatest_mrpiSet [MeasurableSpace W] {f : E → W → E} {D : Set W}
    {G : Set E} {t₀ : ℝ} (hD : D.Nonempty)
    (hex : ∀ x₀ : E, ∀ d ∈ MeasurableDisturbanceSet D t₀,
      ∃ x, IsCaratheodorySolFrom f d t₀ x₀ x) :
    IsGreatest {Ω : Set E | Ω ⊆ G ∧ IsContRobustPosInvariant f D t₀ Ω} (mrpiSet f D G t₀) := by
  refine ⟨⟨?_, isContRobustPosInvariant_mrpiSet f D G t₀⟩, ?_⟩
  · intro x₀ hx₀
    obtain ⟨w₀, hw₀⟩ := hD
    have hd₀ := const_mem_measurableDisturbanceSet hw₀ t₀
    obtain ⟨x, hx⟩ := hex x₀ _ hd₀
    have h0 := hx₀ _ hd₀ x hx t₀ le_rfl
    rwa [hx.apply_self] at h0
  · rintro Ω ⟨hΩG, hΩinv⟩ x₀ hx₀ d hd x hx t ht
    exact hΩG (hΩinv x₀ hx₀ d hd x hx t ht)

/-- **Union characterization of the MRPI set:** under global Carathéodory existence and
nonempty disturbance set `D`, `mrpiSet f D G t₀` equals the union of all RPI subsets of `G`. -/
theorem mrpiSet_eq_sUnion_rpi [MeasurableSpace W] {f : E → W → E} {D : Set W}
    {G : Set E} {t₀ : ℝ} (hD : D.Nonempty)
    (hex : ∀ x₀ : E, ∀ d ∈ MeasurableDisturbanceSet D t₀,
      ∃ x, IsCaratheodorySolFrom f d t₀ x₀ x) :
    mrpiSet f D G t₀ = ⋃₀ {Ω : Set E | Ω ⊆ G ∧ IsContRobustPosInvariant f D t₀ Ω} := by
  have hg := isGreatest_mrpiSet (f := f) (G := G) hD hex
  exact le_antisymm (subset_sUnion_of_mem hg.1) (sUnion_subset fun Ω hΩ ↦ hg.2 hΩ)

end ContinuousRPI

section ContinuousRPIOrder

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace W]

/-- Whenever `(f, D, t₀, x₀)` admits at least one Carathéodory solution, `x₀ ∈ mrpiSet f D G t₀`
implies `x₀ ∈ admissibleSet f D G t₀`. -/
theorem mrpiSet_subset_admissibleSet {f : E → W → E} {D : Set W} {G : Set E} {t₀ : ℝ} {x₀ : E}
    (hex : ∃ d ∈ MeasurableDisturbanceSet D t₀, ∃ x, IsCaratheodorySolFrom f d t₀ x₀ x)
    (hx₀ : x₀ ∈ mrpiSet f D G t₀) :
    x₀ ∈ admissibleSet f D G t₀ := by
  obtain ⟨d, hd, x, hx⟩ := hex
  exact ⟨d, hd, x, hx, hx₀ d hd x hx⟩

/-- **Antitonicity of the MRPI set in the disturbance set:** enlarging `D₁ ⊆ D₂` shrinks
`mrpiSet f D₂ G t₀ ⊆ mrpiSet f D₁ G t₀`. -/
theorem mrpiSet_antitone_disturbance {f : E → W → E} {D₁ D₂ : Set W} {G : Set E} {t₀ : ℝ}
    (hD : D₁ ⊆ D₂) :
    mrpiSet f D₂ G t₀ ⊆ mrpiSet f D₁ G t₀ :=
  fun _ hx₀ d hd x hx t ht ↦ hx₀ d ⟨hd.1, fun s hs ↦ hD (hd.2 s hs)⟩ x hx t ht

/-- **Monotonicity of the admissible set in the disturbance/control set:** enlarging `D₁ ⊆ D₂`
enlarges `admissibleSet f D₁ G t₀ ⊆ admissibleSet f D₂ G t₀`. -/
theorem admissibleSet_monotone_disturbance {f : E → W → E} {D₁ D₂ : Set W} {G : Set E} {t₀ : ℝ}
    (hD : D₁ ⊆ D₂) :
    admissibleSet f D₁ G t₀ ⊆ admissibleSet f D₂ G t₀ :=
  fun _ ⟨d, hd, x, hx, hG⟩ ↦ ⟨d, ⟨hd.1, fun s hs ↦ hD (hd.2 s hs)⟩, x, hx, hG⟩

/-- **Deterministic collapse (`D.Subsingleton`):** when the disturbance set `D` is a subsingleton
and Carathéodory solutions from `x₀` exist and are unique on `[t₀, ∞)`, the MRPI set and the
admissible set coincide at `x₀`. -/
theorem mem_mrpiSet_iff_mem_admissibleSet_of_subsingleton {f : E → W → E} {D : Set W} {G : Set E}
    {t₀ : ℝ} {x₀ : E} (hD : D.Subsingleton)
    (hex : ∃ d ∈ MeasurableDisturbanceSet D t₀, ∃ x, IsCaratheodorySolFrom f d t₀ x₀ x)
    (huniq : ∀ d₁ ∈ MeasurableDisturbanceSet D t₀, ∀ d₂ ∈ MeasurableDisturbanceSet D t₀,
      ∀ x₁ x₂, IsCaratheodorySolFrom f d₁ t₀ x₀ x₁ → IsCaratheodorySolFrom f d₂ t₀ x₀ x₂ →
        ∀ t ≥ t₀, x₁ t = x₂ t) :
    x₀ ∈ mrpiSet f D G t₀ ↔ x₀ ∈ admissibleSet f D G t₀ := by
  refine ⟨mrpiSet_subset_admissibleSet hex, ?_⟩
  rintro ⟨d₁, hd₁, x₁, hx₁, hG₁⟩ d₂ hd₂ x₂ hx₂ t ht
  have _ := hD
  rw [huniq d₂ hd₂ d₁ hd₁ x₂ x₁ hx₂ hx₁ t ht]
  exact hG₁ t ht

/-- **Deterministic collapse (`[Subsingleton W]`):** for a subsingleton disturbance space `W` and
unique Carathéodory solutions, `mrpiSet f D G t₀ = admissibleSet f D G t₀`. -/
theorem mrpiSet_eq_admissibleSet_of_subsingleton [Subsingleton W] {f : E → W → E} {D : Set W}
    {G : Set E} {t₀ : ℝ}
    (hex : ∀ x₀ : E, ∃ d ∈ MeasurableDisturbanceSet D t₀, ∃ x, IsCaratheodorySolFrom f d t₀ x₀ x)
    (huniq : ∀ x₀ : E, ∀ d ∈ MeasurableDisturbanceSet D t₀, ∀ x₁ x₂,
      IsCaratheodorySolFrom f d t₀ x₀ x₁ → IsCaratheodorySolFrom f d t₀ x₀ x₂ →
        ∀ t ≥ t₀, x₁ t = x₂ t) :
    mrpiSet f D G t₀ = admissibleSet f D G t₀ := by
  ext x₀
  refine mem_mrpiSet_iff_mem_admissibleSet_of_subsingleton Set.subsingleton_of_subsingleton
    (hex x₀) fun d₁ hd₁ d₂ _ x₁ x₂ hx₁ hx₂ t ht ↦ ?_
  have hd_eq : d₁ = d₂ := Subsingleton.elim d₁ d₂
  exact huniq x₀ d₁ hd₁ x₁ x₂ hx₁ (hd_eq ▸ hx₂) t ht

/-- **Non-reentry / semi-permeability for the MRPI set:** if some measurable disturbance and
Carathéodory solution from `x₀` exits `G` at some time `t ≥ t₀`, then `x₀ ∉ mrpiSet f D G t₀`. -/
theorem not_mem_mrpiSet_of_exists_notMem {f : E → W → E} {D : Set W} {G : Set E} {t₀ : ℝ} {x₀ : E}
    (d : ℝ → W) (hd : d ∈ MeasurableDisturbanceSet D t₀)
    (x : ℝ → E) (hx : IsCaratheodorySolFrom f d t₀ x₀ x)
    (hexit : ∃ t ≥ t₀, x t ∉ G) :
    x₀ ∉ mrpiSet f D G t₀ := by
  intro hx₀
  obtain ⟨t, ht, hnot⟩ := hexit
  exact hnot (hx₀ d hd x hx t ht)

/-- **Asymptotic exit criterion for the MRPI set:** if some measurable disturbance and Carathéodory
solution from `x₀` is eventually outside `G` as `t → +∞`, then `x₀ ∉ mrpiSet f D G t₀`. -/
theorem not_mem_mrpiSet_of_eventually_notMem {f : E → W → E} {D : Set W} {G : Set E} {t₀ : ℝ}
    {x₀ : E} (d : ℝ → W) (hd : d ∈ MeasurableDisturbanceSet D t₀)
    (x : ℝ → E) (hx : IsCaratheodorySolFrom f d t₀ x₀ x)
    (hev : ∀ᶠ t in atTop, x t ∉ G) :
    x₀ ∉ mrpiSet f D G t₀ := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  exact not_mem_mrpiSet_of_exists_notMem d hd x hx
    ⟨max t₀ T, le_max_left _ _, hT _ (le_max_right _ _)⟩

/-- **Non-reentry / semi-permeability for the admissible set:** if every measurable disturbance and
Carathéodory solution from `x₀` exits `G` at some time `t ≥ t₀`, then
`x₀ ∉ admissibleSet f D G t₀`. -/
theorem not_mem_admissibleSet_of_notMem_before_exit {f : E → W → E} {D : Set W} {G : Set E}
    {t₀ : ℝ} {x₀ : E}
    (hexit : ∀ d ∈ MeasurableDisturbanceSet D t₀,
      ∀ x, IsCaratheodorySolFrom f d t₀ x₀ x → ∃ t ≥ t₀, x t ∉ G) :
    x₀ ∉ admissibleSet f D G t₀ := by
  rintro ⟨d, hd, x, hx, hG⟩
  obtain ⟨t, ht, hnot⟩ := hexit d hd x hx
  exact hnot (hG t ht)

/-- Finite-horizon specialization of `Dynamics.not_mem_admissibleSet_of_notMem_before_exit`: if
every trajectory from `x₀` exits `G` during `[t₀, T]`, then `x₀ ∉ admissibleSet f D G t₀`. -/
theorem not_mem_admissibleSet_of_notMem_on_Icc {f : E → W → E} {D : Set W} {G : Set E}
    {t₀ T : ℝ} {x₀ : E}
    (hexit : ∀ d ∈ MeasurableDisturbanceSet D t₀,
      ∀ x, IsCaratheodorySolFrom f d t₀ x₀ x → ∃ t ∈ Icc t₀ T, x t ∉ G) :
    x₀ ∉ admissibleSet f D G t₀ :=
  not_mem_admissibleSet_of_notMem_before_exit fun d hd x hx ↦ by
    obtain ⟨t, ht, hnot⟩ := hexit d hd x hx
    exact ⟨t, ht.1, hnot⟩

end ContinuousRPIOrder

end Dynamics

/-! ## Part 4: Barrier Sets and Invariance-Barrier Necessary Conditions -/

namespace Dynamics

section BarrierSetBasic

variable {ι E : Type*}

/-- The **interior-relative boundary barrier** `[\partial A]_- := frontier A ∩ G_minus` of a
set `A` relative to an interior constraint domain `G_minus` (such as `strictConstrainedStateSet g`).
-/
def barrierSet [TopologicalSpace E] (A G_minus : Set E) : Set E :=
  frontier A ∩ G_minus

lemma barrierSet_def [TopologicalSpace E] (A G_minus : Set E) :
    barrierSet A G_minus = frontier A ∩ G_minus := rfl

@[simp, grind =]
lemma mem_barrierSet_iff [TopologicalSpace E] (A G_minus : Set E) (x : E) :
    x ∈ barrierSet A G_minus ↔ x ∈ frontier A ∧ x ∈ G_minus := Iff.rfl

lemma barrierSet_subset_frontier [TopologicalSpace E] (A G_minus : Set E) :
    barrierSet A G_minus ⊆ frontier A :=
  inter_subset_left

lemma barrierSet_subset_right [TopologicalSpace E] (A G_minus : Set E) :
    barrierSet A G_minus ⊆ G_minus :=
  inter_subset_right

lemma barrierSet_mono_right [TopologicalSpace E] {A G₁ G₂ : Set E} (hG : G₁ ⊆ G₂) :
    barrierSet A G₁ ⊆ barrierSet A G₂ :=
  inter_subset_inter_right _ hG

/-- Any barrier `barrierSet A (strictConstrainedStateSet g)` relative to the strict constraint
interior is disjoint from `activeConstraintBoundary g`. -/
theorem barrierSet_disjoint_activeConstraintBoundary [TopologicalSpace E] (A : Set E)
    (g : ι → E → ℝ) :
    Disjoint (barrierSet A (strictConstrainedStateSet g)) (activeConstraintBoundary g) :=
  (strictConstrainedStateSet_disjoint_activeConstraintBoundary g).mono_left
    (barrierSet_subset_right A _)

end BarrierSetBasic

section BarrierConditions

variable {ι E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `lam : ℝ → StrongDual ℝ E` solves the **backward linear adjoint ODE**
`d/dt lam(t) = -lam(t) ∘ D_x f(x(t), d(t))` on `[t₀, T]`. -/
def IsAdjointTrajectoryOn (f : E → W → E) (d : ℝ → W) (t₀ T : ℝ)
    (x : ℝ → E) (lam : ℝ → StrongDual ℝ E) : Prop :=
  ContinuousOn lam (Icc t₀ T) ∧
    ∀ t ∈ Ioo t₀ T,
      HasDerivAt lam (-((lam t).comp (fderiv ℝ (fun y ↦ f y (d t)) (x t)))) t

lemma isAdjointTrajectoryOn_def (f : E → W → E) (d : ℝ → W) (t₀ T : ℝ)
    (x : ℝ → E) (lam : ℝ → StrongDual ℝ E) :
    IsAdjointTrajectoryOn f d t₀ T x lam ↔
      ContinuousOn lam (Icc t₀ T) ∧
        ∀ t ∈ Ioo t₀ T,
          HasDerivAt lam (-((lam t).comp (fderiv ℝ (fun y ↦ f y (d t)) (x t)))) t := Iff.rfl

/-- Negating the costate preserves `IsAdjointTrajectoryOn`. -/
theorem IsAdjointTrajectoryOn.neg {f : E → W → E} {d : ℝ → W} {t₀ T : ℝ}
    {x : ℝ → E} {lam : ℝ → StrongDual ℝ E} (hlam : IsAdjointTrajectoryOn f d t₀ T x lam) :
    IsAdjointTrajectoryOn f d t₀ T x (-lam) := by
  refine ⟨hlam.1.neg, fun t ht ↦ ?_⟩
  have hd := (hlam.2 t ht).neg
  have hlin : -(-((lam t).comp (fderiv ℝ (fun y ↦ f y (d t)) (x t)))) =
      -(((-lam) t).comp (fderiv ℝ (fun y ↦ f y (d t)) (x t))) :=
    ContinuousLinearMap.ext fun v ↦ by simp
  rwa [hlin] at hd

/-- Along a differentiable trajectory `x` with `x'(t) = f (x t) w` for fixed `w`, the Hamiltonian
`t ↦ lam t (f (x t) w)` is constant on `[t₀, T]` whenever `lam` solves the adjoint ODE. -/
theorem IsAdjointTrajectoryOn.hamiltonian_const_of_fixed_disturbance {f : E → W → E} {d : ℝ → W}
    {t₀ T : ℝ} {x : ℝ → E} {lam : ℝ → StrongDual ℝ E}
    (hlam : IsAdjointTrajectoryOn f d t₀ T x lam) {w : W}
    (hdw : ∀ t ∈ Ioo t₀ T, d t = w)
    (hx_cont : ContinuousOn x (Icc t₀ T))
    (hx_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt x (f (x t) w) t)
    (hf_diff : ∀ y : E, DifferentiableAt ℝ (fun z ↦ f z w) y) :
    ∀ t ∈ Icc t₀ T, lam t (f (x t) w) = lam t₀ (f (x t₀) w) := by
  have hf_cont : Continuous (fun z ↦ f z w) :=
    Differentiable.continuous fun y ↦ hf_diff y
  have hH_cont : ContinuousOn (fun t ↦ lam t (f (x t) w)) (Icc t₀ T) :=
    hlam.1.clm_apply (hf_cont.comp_continuousOn hx_cont)
  have hH_deriv : ∀ t ∈ interior (Icc t₀ T),
      HasDerivAt (fun s ↦ lam s (f (x s) w)) 0 t := by
    intro t ht
    rw [interior_Icc] at ht
    have hlam_t := hlam.2 t ht
    rw [hdw t ht] at hlam_t
    have hfx_t : HasDerivAt (fun s ↦ f (x s) w)
        (fderiv ℝ (fun y ↦ f y w) (x t) (f (x t) w)) t :=
      (hf_diff (x t)).hasFDerivAt.comp_hasDerivAt t (hx_deriv t ht)
    have hprod := hlam_t.clm_apply hfx_t
    have hzero : (-((lam t).comp (fderiv ℝ (fun y ↦ f y w) (x t)))) (f (x t) w) +
        lam t (fderiv ℝ (fun y ↦ f y w) (x t) (f (x t) w)) = 0 := by
      simp [ContinuousLinearMap.comp_apply]
    rwa [hzero] at hprod
  have hH_diff : ∀ t ∈ interior (Icc t₀ T),
      DifferentiableAt ℝ (fun s ↦ lam s (f (x s) w)) t :=
    fun t ht ↦ (hH_deriv t ht).differentiableAt
  have hanti : AntitoneOn (fun s ↦ lam s (f (x s) w)) (Icc t₀ T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₀ T) hH_cont
      (fun t ht ↦ (hH_diff t ht).differentiableWithinAt) fun t ht ↦ by
      rw [(hH_deriv t ht).deriv]
  have hmono : MonotoneOn (fun s ↦ lam s (f (x s) w)) (Icc t₀ T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc t₀ T) hH_cont
      (fun t ht ↦ (hH_diff t ht).differentiableWithinAt) fun t ht ↦ by
      rw [(hH_deriv t ht).deriv]
  intro t ht
  exact le_antisymm (hanti (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1)
    (hmono (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1)

/-- **Maximized Hamiltonian = 0 condition** along `(x, d, lam)` on `[t₀, T]` for MRPI invariance
barriers: `lam t (f (x t) (d t)) = 0` and `lam t (f (x t) w) ≤ 0` for all `w ∈ D`. -/
def IsMaxHamiltonianZeroOn (f : E → W → E) (D : Set W) (t₀ T : ℝ)
    (x : ℝ → E) (d : ℝ → W) (lam : ℝ → StrongDual ℝ E) : Prop :=
  ∀ t ∈ Icc t₀ T, lam t (f (x t) (d t)) = 0 ∧ ∀ w ∈ D, lam t (f (x t) w) ≤ 0

/-- **Minimized Hamiltonian = 0 condition** along `(x, d, lam)` on `[t₀, T]` for admissible-set
barriers: `lam t (f (x t) (d t)) = 0` and `0 ≤ lam t (f (x t) w)` for all `w ∈ D`. -/
def IsMinHamiltonianZeroOn (f : E → W → E) (D : Set W) (t₀ T : ℝ)
    (x : ℝ → E) (d : ℝ → W) (lam : ℝ → StrongDual ℝ E) : Prop :=
  ∀ t ∈ Icc t₀ T, lam t (f (x t) (d t)) = 0 ∧ ∀ w ∈ D, 0 ≤ lam t (f (x t) w)

/-- **Ultimate tangentiality (max = 0)** at terminal contact `(x, wStar)` on
`activeConstraintIndices g x`: for some active constraint `i`,
`max_{w ∈ D} D g_i(x)(f(x, w)) = D g_i(x)(f(x, wStar)) = 0`. -/
def IsMaxUltimateTangentialAt (f : E → W → E) (D : Set W) (g : ι → E → ℝ)
    (x : E) (wStar : W) : Prop :=
  ∃ i ∈ activeConstraintIndices g x,
    fderiv ℝ (g i) x (f x wStar) = 0 ∧ ∀ w ∈ D, fderiv ℝ (g i) x (f x w) ≤ 0

/-- **Ultimate tangentiality (min = 0)** at terminal contact `(x, wStar)` on
`activeConstraintIndices g x`: for some active constraint `i`,
`min_{w ∈ D} D g_i(x)(f(x, w)) = D g_i(x)(f(x, wStar)) = 0`. -/
def IsMinUltimateTangentialAt (f : E → W → E) (D : Set W) (g : ι → E → ℝ)
    (x : E) (wStar : W) : Prop :=
  ∃ i ∈ activeConstraintIndices g x,
    fderiv ℝ (g i) x (f x wStar) = 0 ∧ ∀ w ∈ D, 0 ≤ fderiv ℝ (g i) x (f x w)

/-- **MRPI invariance-barrier necessary conditions** along `(x, d, lam)` on `[t₀, T]`:
`(x, d)` is a Carathéodory trajectory remaining in `constrainedStateSet g` on `[t₀, T]`, `lam`
solves the backward adjoint ODE with `lam T ≠ 0`, the maximized Hamiltonian vanishes identically
along `(x, d, lam)` on `[t₀, T]`, and `(x T, d T)` satisfies ultimate tangentiality (`max = 0`).
-/
def SatisfiesMRPIBarrierConditions [MeasurableSpace W]
    (f : E → W → E) (D : Set W) (g : ι → E → ℝ)
    (t₀ T : ℝ) (x : ℝ → E) (d : ℝ → W) (lam : ℝ → StrongDual ℝ E) : Prop :=
  t₀ ≤ T ∧
  d ∈ MeasurableDisturbanceSet D t₀ ∧
  IsCaratheodorySolFrom f d t₀ (x t₀) x ∧
  (∀ t ∈ Icc t₀ T, x t ∈ constrainedStateSet g) ∧
  IsAdjointTrajectoryOn f d t₀ T x lam ∧
  lam T ≠ 0 ∧
  IsMaxHamiltonianZeroOn f D t₀ T x d lam ∧
  IsMaxUltimateTangentialAt f D g (x T) (d T)

/-- **Admissible-set barrier necessary conditions** along `(x, d, lam)` on `[t₀, T]`:
`(x, d)` is a Carathéodory trajectory remaining in `constrainedStateSet g` on `[t₀, T]`, `lam`
solves the backward adjoint ODE with `lam T ≠ 0`, the minimized Hamiltonian vanishes identically
along `(x, d, lam)` on `[t₀, T]`, and `(x T, d T)` satisfies ultimate tangentiality (`min = 0`).
-/
def SatisfiesAdmissibleBarrierConditions [MeasurableSpace W]
    (f : E → W → E) (D : Set W) (g : ι → E → ℝ)
    (t₀ T : ℝ) (x : ℝ → E) (d : ℝ → W) (lam : ℝ → StrongDual ℝ E) : Prop :=
  t₀ ≤ T ∧
  d ∈ MeasurableDisturbanceSet D t₀ ∧
  IsCaratheodorySolFrom f d t₀ (x t₀) x ∧
  (∀ t ∈ Icc t₀ T, x t ∈ constrainedStateSet g) ∧
  IsAdjointTrajectoryOn f d t₀ T x lam ∧
  lam T ≠ 0 ∧
  IsMinHamiltonianZeroOn f D t₀ T x d lam ∧
  IsMinUltimateTangentialAt f D g (x T) (d T)

/-- At the terminal contact time `T`, `SatisfiesMRPIBarrierConditions` implies `x T` lies on
`constrainedStateSet g ∩ activeConstraintBoundary g`. -/
theorem SatisfiesMRPIBarrierConditions.terminal_mem_boundary [MeasurableSpace W]
    {f : E → W → E} {D : Set W} {g : ι → E → ℝ} {t₀ T : ℝ} {x : ℝ → E} {d : ℝ → W}
    {lam : ℝ → StrongDual ℝ E} (h : SatisfiesMRPIBarrierConditions f D g t₀ T x d lam) :
    x T ∈ constrainedStateSet g ∩ activeConstraintBoundary g := by
  obtain ⟨ht₀T, _, _, hG, _, _, _, i, hi, _⟩ := h
  exact ⟨hG T (right_mem_Icc.mpr ht₀T), i, hi⟩

/-- At the terminal contact time `T`, `SatisfiesAdmissibleBarrierConditions` implies `x T` lies on
`constrainedStateSet g ∩ activeConstraintBoundary g`. -/
theorem SatisfiesAdmissibleBarrierConditions.terminal_mem_boundary
    [MeasurableSpace W] {f : E → W → E} {D : Set W} {g : ι → E → ℝ} {t₀ T : ℝ} {x : ℝ → E}
    {d : ℝ → W} {lam : ℝ → StrongDual ℝ E}
    (h : SatisfiesAdmissibleBarrierConditions f D g t₀ T x d lam) :
    x T ∈ constrainedStateSet g ∩ activeConstraintBoundary g := by
  obtain ⟨ht₀T, _, _, hG, _, _, _, i, hi, _⟩ := h
  exact ⟨hG T (right_mem_Icc.mpr ht₀T), i, hi⟩

/-- Negating the costate turns `IsMaxHamiltonianZeroOn` into `IsMinHamiltonianZeroOn`. -/
theorem IsMaxHamiltonianZeroOn.neg {f : E → W → E} {D : Set W} {t₀ T : ℝ}
    {x : ℝ → E} {d : ℝ → W} {lam : ℝ → StrongDual ℝ E}
    (h : IsMaxHamiltonianZeroOn f D t₀ T x d lam) :
    IsMinHamiltonianZeroOn f D t₀ T x d (-lam) := by
  intro t ht
  obtain ⟨h0, hle⟩ := h t ht
  refine ⟨by simp [h0], fun w hw ↦ ?_⟩
  simp only [Pi.neg_apply, neg_apply, Left.nonneg_neg_iff]
  exact hle w hw

/-- Negating the costate turns `IsMinHamiltonianZeroOn` into `IsMaxHamiltonianZeroOn`. -/
theorem IsMinHamiltonianZeroOn.neg {f : E → W → E} {D : Set W} {t₀ T : ℝ}
    {x : ℝ → E} {d : ℝ → W} {lam : ℝ → StrongDual ℝ E}
    (h : IsMinHamiltonianZeroOn f D t₀ T x d lam) :
    IsMaxHamiltonianZeroOn f D t₀ T x d (-lam) := by
  intro t ht
  obtain ⟨h0, hge⟩ := h t ht
  refine ⟨by simp [h0], fun w hw ↦ ?_⟩
  simp only [Pi.neg_apply, neg_apply, Left.neg_nonpos_iff]
  exact hge w hw

end BarrierConditions

section BarrierNonPenetration

variable {E : Type*}

/-- **First-order barrier non-penetration along differentiable trajectories:** if `B : E → ℝ` is
continuous along `x` on `[t₀, T]` with `B (x t₀) ≤ 0` and `(B ∘ x)'(t) ≤ 0` whenever `B (x t) > 0`
on `(t₀, T)`, then `B (x t) ≤ 0` for all `t ∈ [t₀, T]`. -/
theorem barrier_nonpos_on_Icc_of_deriv_nonpos {B : E → ℝ} {x : ℝ → E} {t₀ T : ℝ}
    (hB0 : B (x t₀) ≤ 0)
    (hBx_cont : ContinuousOn (fun s ↦ B (x s)) (Icc t₀ T))
    (hBx_deriv : ∀ t ∈ Ioo t₀ T, B (x t) > 0 →
      ∃ dB : ℝ, HasDerivAt (fun s ↦ B (x s)) dB t ∧ dB ≤ 0) :
    ∀ t ∈ Icc t₀ T, B (x t) ≤ 0 := by
  intro t ht
  by_contra hpos
  push Not at hpos
  let S : Set ℝ := {s ∈ Icc t₀ t | B (x s) ≤ 0}
  have hS_ne : S.Nonempty := ⟨t₀, ⟨left_mem_Icc.mpr ht.1, hB0⟩⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  let s₀ : ℝ := sSup S
  have hS_closed : IsClosed S :=
    (hBx_cont.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs₀_ge : t₀ ≤ s₀ := hs₀_mem.1.1
  have hs₀_le : s₀ ≤ t := hs₀_mem.1.2
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_le fun h_eq ↦ by linarith [hs₀_mem.2, h_eq ▸ hpos]
  have hpos_open : ∀ r ∈ Ioo s₀ t, B (x r) > 0 := by
    intro r hr
    by_contra hle
    push Not at hle
    have hr_mem : r ∈ S := ⟨⟨hs₀_ge.trans hr.1.le, hr.2.le⟩, hle⟩
    exact not_lt_of_ge (le_csSup hS_bdd hr_mem) hr.1
  have hsub_cont : ContinuousOn (fun s ↦ B (x s)) (Icc s₀ t) :=
    hBx_cont.mono (Icc_subset_Icc hs₀_ge ht.2)
  have hsub_diff : ∀ r ∈ interior (Icc s₀ t), DifferentiableAt ℝ (fun s ↦ B (x s)) r := by
    intro r hr
    rw [interior_Icc] at hr
    obtain ⟨dB, hdB, _⟩ :=
      hBx_deriv r ⟨hs₀_ge.trans_lt hr.1, hr.2.trans_le ht.2⟩ (hpos_open r hr)
    exact hdB.differentiableAt
  have hsub_nonpos : ∀ r ∈ interior (Icc s₀ t), deriv (fun s ↦ B (x s)) r ≤ 0 := by
    intro r hr
    rw [interior_Icc] at hr
    obtain ⟨dB, hdB, hdB_le⟩ :=
      hBx_deriv r ⟨hs₀_ge.trans_lt hr.1, hr.2.trans_le ht.2⟩ (hpos_open r hr)
    rwa [hdB.deriv]
  have hanti : AntitoneOn (fun s ↦ B (x s)) (Icc s₀ t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc s₀ t) hsub_cont
      (fun r hr ↦ (hsub_diff r hr).differentiableWithinAt) hsub_nonpos
  have hle_t := hanti (left_mem_Icc.mpr hs₀_lt.le) (right_mem_Icc.mpr hs₀_lt.le) hs₀_lt.le
  linarith [hs₀_mem.2]

end BarrierNonPenetration

section DoubleIntegratorWitnesses

private def doubleIntegratorField (x : ℝ × ℝ) (w : ℝ) : ℝ × ℝ := (x.2, w)

private def biasedIntegratorField (x : ℝ × ℝ) (w : ℝ) : ℝ × ℝ := (x.2, w - 3)

private def doubleIntegratorConstraint (_ : Unit) (x : ℝ × ℝ) : ℝ := x.1 - 1

private lemma hasDerivAt_doubleIntegrator_braking (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((1 - (1 - s) ^ 2 / 2 : ℝ), (1 - s : ℝ)))
      (doubleIntegratorField ((1 - (1 - t) ^ 2 / 2), (1 - t)) (-1)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - (1 - s) ^ 2 / 2 : ℝ)) (1 - t) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (2 * (1 - t) ^ (2 - 1) * (-1)) t :=
      ((hasDerivAt_id' t).const_sub 1).pow 2
    exact ((ha.div_const 2).const_sub 1).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s : ℝ)) (-1) t :=
    ((hasDerivAt_id' t).const_sub 1).congr_deriv (by ring)
  exact h1.prodMk h2

private lemma hasDerivAt_biasedIntegrator_mrpi (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((1 - (1 - s) ^ 2 : ℝ), (2 * (1 - s) : ℝ)))
      (biasedIntegratorField ((1 - (1 - t) ^ 2), (2 * (1 - t))) 1) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - (1 - s) ^ 2 : ℝ)) (2 * (1 - t)) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (2 * (1 - t) ^ (2 - 1) * (-1)) t :=
      ((hasDerivAt_id' t).const_sub 1).pow 2
    exact (ha.const_sub 1).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ (2 * (1 - s) : ℝ)) (-2) t :=
    (((hasDerivAt_id' t).const_sub 1).const_mul 2).congr_deriv (by ring)
  exact h1.prodMk (h2.congr_deriv (by norm_num [biasedIntegratorField]))

private lemma fderiv_doubleIntegratorField (x : ℝ × ℝ) (w : ℝ) :
    fderiv ℝ (fun y ↦ doubleIntegratorField y w) x =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0 :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.prodMk (hasFDerivAt_const w x)).fderiv

private lemma fderiv_biasedIntegratorField (x : ℝ × ℝ) (w : ℝ) :
    fderiv ℝ (fun y ↦ biasedIntegratorField y w) x =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0 :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.prodMk (hasFDerivAt_const (w - 3) x)).fderiv

private lemma fderiv_doubleIntegratorConstraint (x : ℝ × ℝ) :
    fderiv ℝ (doubleIntegratorConstraint ()) x = ContinuousLinearMap.fst ℝ ℝ ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub_const 1).fderiv

private def doubleIntegratorCostate (t : ℝ) : StrongDual ℝ (ℝ × ℝ) :=
  (1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 - t) • ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma isAdjointTrajectoryOn_doubleIntegratorCostate
    {f : ℝ × ℝ → ℝ → ℝ × ℝ} {d : ℝ → ℝ} {x : ℝ → ℝ × ℝ}
    (hf : ∀ t ∈ Ioo (0 : ℝ) 1,
      fderiv ℝ (fun y ↦ f y (d t)) (x t) = (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0) :
    IsAdjointTrajectoryOn f d 0 1 x doubleIntegratorCostate := by
  have hlam_cont : Continuous doubleIntegratorCostate :=
    continuous_const.add ((continuous_const.sub continuous_id).smul continuous_const)
  refine ⟨hlam_cont.continuousOn, fun t ht ↦ ?_⟩
  have hd_snd : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
    ((hasDerivAt_id' t).const_sub 1).congr_deriv (by norm_num)
  have hd1 : HasDerivAt doubleIntegratorCostate
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) t :=
    ((hasDerivAt_const t (1 : ℝ)).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
      (hd_snd.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hcomp : (0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ =
      -((doubleIntegratorCostate t).comp (fderiv ℝ (fun y ↦ f y (d t)) (x t))) := by
    rw [hf t ht]
    exact ContinuousLinearMap.ext fun v ↦ by simp [doubleIntegratorCostate]
  rwa [hcomp] at hd1

private lemma doubleIntegratorCostate_one_ne_zero : doubleIntegratorCostate 1 ≠ 0 := by
  intro h0
  have heval := congrArg (fun L : StrongDual ℝ (ℝ × ℝ) ↦ L (1, 0)) h0
  simp [doubleIntegratorCostate] at heval

/-- **Concrete admissible-set barrier witness (`\mathbb{R}^2` double integrator):** along the
maximum-braking trajectory `x(t) = (1 - (1 - t)^2 / 2, 1 - t)` from `x(0) = (1/2, 1)` (strictly
inside `{x | x₁ ≤ 1}`) to `x(1) = (1, 0)` (tangential contact on `{x | x₁ = 1}`) with costate
`λ(t) = (1, 1 - t)`, all conditions of `Dynamics.SatisfiesAdmissibleBarrierConditions` hold. -/
theorem witness_doubleIntegrator_admissible_barrier :
    ∃ (f : ℝ × ℝ → ℝ → ℝ × ℝ) (D : Set ℝ) (g : Unit → ℝ × ℝ → ℝ)
      (x : ℝ → ℝ × ℝ) (d : ℝ → ℝ) (lam : ℝ → StrongDual ℝ (ℝ × ℝ)),
      SatisfiesAdmissibleBarrierConditions f D g 0 1 x d lam ∧
      x 0 ∈ strictConstrainedStateSet g ∧
      x 1 ∈ activeConstraintBoundary g := by
  refine ⟨doubleIntegratorField, Icc (-1) 1, doubleIntegratorConstraint,
    fun t ↦ (1 - (1 - t) ^ 2 / 2, 1 - t), fun _ ↦ -1, doubleIntegratorCostate, ?_⟩
  have hx_cont : Continuous (fun t : ℝ ↦ (1 - (1 - t) ^ 2 / 2, 1 - t)) :=
    (continuous_const.sub ((continuous_const.sub continuous_id).pow 2 |>.div_const 2)).prodMk
      (continuous_const.sub continuous_id)
  have hx_sol : IsCaratheodorySolFrom doubleIntegratorField (fun _ ↦ -1) 0
      (1 - (1 - 0) ^ 2 / 2, 1 - 0) (fun t ↦ (1 - (1 - t) ^ 2 / 2, 1 - t)) := by
    refine IsCaratheodorySolFrom.of_hasDerivWithinAt rfl hx_cont.continuousOn
      (fun t _ ↦ (hasDerivAt_doubleIntegrator_braking t).hasDerivWithinAt)
      (fun t _ ↦ ?_)
    have hv_cont : Continuous (fun s : ℝ ↦
        doubleIntegratorField (1 - (1 - s) ^ 2 / 2, 1 - s) (-1)) :=
      (continuous_const.sub continuous_id).prodMk continuous_const
    exact hv_cont.intervalIntegrable 0 t
  have hlam_ode : IsAdjointTrajectoryOn doubleIntegratorField (fun _ ↦ -1) 0 1
      (fun t ↦ (1 - (1 - t) ^ 2 / 2, 1 - t)) doubleIntegratorCostate :=
    isAdjointTrajectoryOn_doubleIntegratorCostate fun t _ ↦ fderiv_doubleIntegratorField _ _
  refine ⟨⟨zero_le_one, ⟨measurable_const, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩, hx_sol,
    fun t _ _ ↦ by dsimp [doubleIntegratorConstraint]; nlinarith [sq_nonneg (1 - t)],
    hlam_ode, doubleIntegratorCostate_one_ne_zero, ?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    refine ⟨by simp [doubleIntegratorCostate, doubleIntegratorField], fun w hw ↦ ?_⟩
    have hval : doubleIntegratorCostate t
        (doubleIntegratorField (1 - (1 - t) ^ 2 / 2, 1 - t) w) = (1 - t) * (1 + w) := by
      simp [doubleIntegratorCostate, doubleIntegratorField]; ring
    rw [hval]
    exact mul_nonneg (sub_nonneg.mpr ht.2) (by linarith [hw.1])
  · refine ⟨(), by simp [doubleIntegratorConstraint], ?_, fun w _ ↦ ?_⟩
    · simp [fderiv_doubleIntegratorConstraint, doubleIntegratorField]
    · simp [fderiv_doubleIntegratorConstraint, doubleIntegratorField]
  · intro ⟨⟩
    simp [doubleIntegratorConstraint]
  · exact ⟨(), by simp [doubleIntegratorConstraint]⟩

/-- **Concrete MRPI barrier witness (`\mathbb{R}^2` biased double integrator):** along the
worst-case disturbance trajectory `x(t) = (1 - (1 - t)^2, 2(1 - t))` of `ẋ₁ = x₂, ẋ₂ = w - 3`
(`w ∈ [-1, 1]`) from `x(0) = (0, 2)` (strictly inside `{x | x₁ ≤ 1}`) to `x(1) = (1, 0)`
(tangential contact on `{x | x₁ = 1}`) with costate `λ(t) = (1, 1 - t)`, all conditions of
`Dynamics.SatisfiesMRPIBarrierConditions` hold. -/
theorem witness_doubleIntegrator_mrpi_barrier :
    ∃ (f : ℝ × ℝ → ℝ → ℝ × ℝ) (D : Set ℝ) (g : Unit → ℝ × ℝ → ℝ)
      (x : ℝ → ℝ × ℝ) (d : ℝ → ℝ) (lam : ℝ → StrongDual ℝ (ℝ × ℝ)),
      SatisfiesMRPIBarrierConditions f D g 0 1 x d lam ∧
      x 0 ∈ strictConstrainedStateSet g ∧
      x 1 ∈ activeConstraintBoundary g := by
  refine ⟨biasedIntegratorField, Icc (-1) 1, doubleIntegratorConstraint,
    fun t ↦ (1 - (1 - t) ^ 2, 2 * (1 - t)), fun _ ↦ 1, doubleIntegratorCostate, ?_⟩
  have hx_cont : Continuous (fun t : ℝ ↦ (1 - (1 - t) ^ 2, 2 * (1 - t))) :=
    (continuous_const.sub ((continuous_const.sub continuous_id).pow 2)).prodMk
      (continuous_const.mul (continuous_const.sub continuous_id))
  have hx_sol : IsCaratheodorySolFrom biasedIntegratorField (fun _ ↦ 1) 0
      (1 - (1 - 0) ^ 2, 2 * (1 - 0)) (fun t ↦ (1 - (1 - t) ^ 2, 2 * (1 - t))) := by
    refine IsCaratheodorySolFrom.of_hasDerivWithinAt rfl hx_cont.continuousOn
      (fun t _ ↦ (hasDerivAt_biasedIntegrator_mrpi t).hasDerivWithinAt)
      (fun t _ ↦ ?_)
    have hv_cont : Continuous (fun s : ℝ ↦
        biasedIntegratorField (1 - (1 - s) ^ 2, 2 * (1 - s)) 1) :=
      (continuous_const.mul (continuous_const.sub continuous_id)).prodMk continuous_const
    exact hv_cont.intervalIntegrable 0 t
  have hlam_ode : IsAdjointTrajectoryOn biasedIntegratorField (fun _ ↦ 1) 0 1
      (fun t ↦ (1 - (1 - t) ^ 2, 2 * (1 - t))) doubleIntegratorCostate :=
    isAdjointTrajectoryOn_doubleIntegratorCostate fun t _ ↦ fderiv_biasedIntegratorField _ _
  refine ⟨⟨zero_le_one, ⟨measurable_const, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩, hx_sol,
    fun t _ _ ↦ by dsimp [doubleIntegratorConstraint]; nlinarith [sq_nonneg (1 - t)],
    hlam_ode, doubleIntegratorCostate_one_ne_zero, ?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    refine ⟨by simp [doubleIntegratorCostate, biasedIntegratorField]; ring, fun w hw ↦ ?_⟩
    have hval : doubleIntegratorCostate t
        (biasedIntegratorField (1 - (1 - t) ^ 2, 2 * (1 - t)) w) = (1 - t) * (w - 1) := by
      simp [doubleIntegratorCostate, biasedIntegratorField]; ring
    rw [hval]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (by linarith [hw.2])
  · refine ⟨(), by simp [doubleIntegratorConstraint], ?_, fun w _ ↦ ?_⟩
    · simp [fderiv_doubleIntegratorConstraint, biasedIntegratorField]
    · simp [fderiv_doubleIntegratorConstraint, biasedIntegratorField]
  · intro ⟨⟩
    simp [doubleIntegratorConstraint]
  · exact ⟨(), by simp [doubleIntegratorConstraint]⟩

end DoubleIntegratorWitnesses

end Dynamics
