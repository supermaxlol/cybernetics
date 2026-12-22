/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Analysis/ODE/NagumoViability.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import OpenWorldRecursiveViability.Upstream.TauExponential

/-!
# Bouligand Tangent Cones, Nagumo's Viability Theorem, and Backward-Euler Invariance

This module develops geometric viability theory for autonomous ODEs on real normed spaces using
Mathlib's canonical Bouligand tangent cone `tangentConeAt ℝ≥0 S x`:

1. **Bouligand tangent cone characterizations**: closedness, scalar invariance, interior
   triviality, frontier reduction, exact sequential difference-quotient and `Metric.infDist`
   characterizations, and (for convex `S`, `x ∈ S`) monotonicity of the distance quotient, the
   full `𝓝[>] 0` limit characterization, inward chord membership, and convexity of the cone.
2. **Nagumo's viability theorem**: necessity for right-differentiable curves remaining in `S`, a
   scalar lower-right Dini comparison principle, nonlinear sufficiency for globally Lipschitz vector
   fields on proper real normed spaces (`[ProperSpace E]`) with closed `S`, and exact linear `iff`
   characterizations for operators `L : E →L[ℝ] E` and matrices `A : Matrix n n ℝ`.
3. **Laplace-integral backward-Euler invariance**: on any real Banach space, the Laplace resolvent
   identity for `Ring.inverse (1 - τ • L)` (`0 < τ`, `τ * ‖L‖ < 1`), Hahn–Banach resolvent
   preservation of closed convex invariant sets, and the exact three-way equivalence (`List.TFAE`)
   with small-step backward-Euler invariance for operators and matrices.
4. **Non-vacuity and sharpness witnesses**: a nontrivial damped rotation on the closed unit ball
   in `EuclideanSpace ℝ (Fin 2)` and a counterexample on `Set.Ioo (-1 : ℝ) 1` showing closedness
   of `S` is essential for Nagumo sufficiency.

## Main declarations

- `ODE.isClosed_tangentConeAt`, `ODE.smul_mem_tangentConeAt`,
  `ODE.tangentConeAt_eq_univ_of_mem_interior`, `ODE.forall_mem_tangentConeAt_iff_frontier`,
  `ODE.mem_tangentConeAt_nnreal_iff_seq`, `ODE.mem_tangentConeAt_nnreal_iff_infDist`,
  `ODE.sub_mem_tangentConeAt_of_convex`,
  `ODE.mem_tangentConeAt_nnreal_iff_tendsto_infDist_of_convex`,
  `ODE.convex_tangentConeAt_of_convex`.
- `ODE.hasDerivWithinAt_mem_tangentConeAt`, `ODE.le_of_lower_dini_nonpos`, `ODE.nagumo_viability`,
  `ODE.exp_smul_apply_mem_iff_mem_tangentConeAt`, `ODE.exp_smul_mulVec_mem_iff_mem_tangentConeAt`.
- `ODE.resolvent_eq_laplace_integral`, `ODE.resolvent_mem_of_exp_smul_mem`,
  `ODE.mem_tangentConeAt_of_backwardEuler`, `ODE.linear_invariance_tfae`,
  `ODE.exp_smul_apply_mem_iff_backwardEuler`, `ODE.matrix_invariance_tfae`,
  `ODE.exp_smul_mulVec_mem_iff_backwardEuler`.
- `ODE.exists_nontrivial_linear_invariant_fin_two`, `ODE.nagumo_closedness_sharp`.
-/


open Filter MeasureTheory Metric NormedSpace Set
open scoped InnerProductSpace Matrix NNReal Topology

namespace ODE

/-! ### Bouligand tangent cone: basic, sequential, metric, and convex properties -/

section TangentConeGeneral

/-- The tangent cone `tangentConeAt R S x` is closed in any topological additive group with
scalar multiplication by `R`. -/
theorem isClosed_tangentConeAt {R E : Type*} [AddCommGroup E] [SMul R E] [TopologicalSpace E]
    (S : Set E) (x : E) : IsClosed (tangentConeAt R S x) := by
  rw [tangentConeAt_eq_biInter_closure]
  exact isClosed_biInter fun _ _ ↦ isClosed_closure

/-- The tangent cone `tangentConeAt R S x` is closed under scalar multiplication by `R` when
scalar multiplication is separately continuous in the vector argument. -/
theorem smul_mem_tangentConeAt {R E : Type*} [Semiring R] [AddCommGroup E] [Module R E]
    [TopologicalSpace E] [ContinuousConstSMul R E] {S : Set E} {x v : E}
    (hv : v ∈ tangentConeAt R S x) (a : R) : a • v ∈ tangentConeAt R S x := by
  rcases exists_fun_of_mem_tangentConeAt hv with ⟨_, l, _, c, d, hd₀, hds, hcd⟩
  refine mem_tangentConeAt_of_seq l (fun n ↦ a * c n) d hd₀ hds ?_
  simpa only [mul_smul] using hcd.const_smul a

end TangentConeGeneral

section TangentConeNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At an interior point `x ∈ interior S`, the Bouligand tangent cone `tangentConeAt ℝ≥0 S x`
is the entire space `Set.univ`. -/
theorem tangentConeAt_eq_univ_of_mem_interior {S : Set E} {x : E} (hx : x ∈ interior S) :
    tangentConeAt ℝ≥0 S x = Set.univ :=
  tangentConeAt_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)

/-- For a closed set `S`, a vector field `f : E → E` takes values in `tangentConeAt ℝ≥0 S x` at
every `x ∈ S` if and only if it does so at every boundary point `x ∈ frontier S`. -/
theorem forall_mem_tangentConeAt_iff_frontier {S : Set E} (hS : IsClosed S) (f : E → E) :
    (∀ x ∈ S, f x ∈ tangentConeAt ℝ≥0 S x) ↔ ∀ x ∈ frontier S, f x ∈ tangentConeAt ℝ≥0 S x := by
  refine ⟨fun h x hx ↦ h x (hS.frontier_subset hx), fun h x hx ↦ ?_⟩
  by_cases hxint : x ∈ interior S
  · rw [tangentConeAt_eq_univ_of_mem_interior hxint]; trivial
  · exact h x ⟨subset_closure hx, hxint⟩

/-- Sequential difference-quotient characterization of `tangentConeAt ℝ≥0 S x` in any real normed
space: `v ∈ tangentConeAt ℝ≥0 S x` if and only if there exist positive step sizes `h k → 0` and
points `y k ∈ S` with `(h k)⁻¹ • (y k - x) → v`. -/
theorem mem_tangentConeAt_nnreal_iff_seq {S : Set E} {x v : E} :
    v ∈ tangentConeAt ℝ≥0 S x ↔
      ∃ (h : ℕ → ℝ) (y : ℕ → E),
        (∀ k, 0 < h k) ∧ Tendsto h atTop (𝓝 0) ∧ (∀ k, y k ∈ S) ∧
        Tendsto (fun k ↦ (h k)⁻¹ • (y k - x)) atTop (𝓝 v) := by
  constructor
  · intro hv
    by_cases hv0 : v = 0
    · subst hv0
      have hxcl : x ∈ closure S := mem_closure_of_nonempty_tangentConeAt ⟨0, hv⟩
      have hex : ∀ k : ℕ, ∃ y ∈ S, dist y x < (1 : ℝ) / ((k + 1 : ℝ) ^ 2) := fun k ↦ by
        rcases Metric.mem_closure_iff.mp hxcl (1 / ((k + 1 : ℝ) ^ 2)) (by positivity) with
          ⟨y, hyS, hxy⟩
        exact ⟨y, hyS, by rwa [dist_comm]⟩
      choose y hyS hy_dist using hex
      refine ⟨fun k ↦ (1 : ℝ) / (k + 1 : ℝ), y, fun _ ↦ by positivity,
        tendsto_one_div_add_atTop_nhds_zero_nat, hyS,
        squeeze_zero_norm (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat⟩
      have hkpos : (0 : ℝ) < k + 1 := by positivity
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div, inv_inv]
      have hdist : ‖y k - x‖ < 1 / ((k + 1 : ℝ) ^ 2) := by
        simpa only [dist_eq_norm] using hy_dist k
      exact (mul_lt_mul_of_pos_left hdist hkpos).le.trans_eq (by field_simp)
    · rw [mem_tangentConeAt_iff_exists_seq] at hv
      rcases hv with ⟨c, d, hd0, hds, hcd⟩
      have hc_pos : ∀ᶠ n in atTop, (0 : ℝ) < (c n : ℝ) := by
        filter_upwards [hcd.eventually_ne hv0] with n hn
        exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr fun h0 ↦ hn (by simp [h0]))
      rcases Filter.eventually_atTop.mp (hds.and hc_pos) with ⟨N, hN⟩
      refine ⟨fun k ↦ ((c (k + N) : ℝ))⁻¹, fun k ↦ x + d (k + N),
        fun k ↦ inv_pos.mpr (hN (k + N) (Nat.le_add_left N k)).2, ?_,
        fun k ↦ (hN (k + N) (Nat.le_add_left N k)).1, ?_⟩
      · have hnorm_d : Tendsto (fun k ↦ ‖d (k + N)‖) atTop (𝓝 0) :=
          (hd0.norm.comp (tendsto_add_atTop_nat N)).trans (by simp)
        have hnorm_cd : Tendsto (fun k ↦ ‖(c (k + N) : ℝ) • d (k + N)‖) atTop (𝓝 ‖v‖) := by
          simpa only [Function.comp_def, NNReal.smul_def] using
            hcd.norm.comp (tendsto_add_atTop_nat N)
        have hdiv : Tendsto (fun k ↦ ‖d (k + N)‖ / ‖(c (k + N) : ℝ) • d (k + N)‖)
            atTop (𝓝 0) :=
          ((hnorm_d.div hnorm_cd (norm_ne_zero_iff.mpr hv0)).congr fun _ ↦ rfl).trans
            (by rw [zero_div])
        refine hdiv.congr' ?_
        filter_upwards [hnorm_cd.eventually (lt_mem_nhds (norm_pos_iff.mpr hv0))] with k hk
        have hck : (0 : ℝ) < (c (k + N) : ℝ) := (hN (k + N) (Nat.le_add_left N k)).2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hck] at hk ⊢
        have hdk : ‖d (k + N)‖ ≠ 0 := fun h0 ↦ by simp [h0] at hk
        field_simp
      · have hshift : Tendsto (fun k ↦ (c (k + N) : ℝ) • d (k + N)) atTop (𝓝 v) := by
          simpa only [Function.comp_def, NNReal.smul_def] using hcd.comp (tendsto_add_atTop_nat N)
        exact hshift.congr fun k ↦ by simp only [inv_inv, add_sub_cancel_left]
  · rintro ⟨h, y, hh_pos, hh0, hyS, hlim⟩
    refine mem_tangentConeAt_of_seq atTop
      (fun k ↦ ⟨(h k)⁻¹, inv_nonneg.mpr (hh_pos k).le⟩) (fun k ↦ y k - x) ?_
      (.of_forall fun k ↦ by simpa only [add_sub_cancel] using hyS k) (hlim.congr fun _ ↦ rfl)
    have hprod : Tendsto (fun k ↦ h k • ((h k)⁻¹ • (y k - x))) atTop (𝓝 0) := by
      simpa only [zero_smul] using hh0.smul hlim
    exact hprod.congr fun k ↦ by rw [smul_smul, mul_inv_cancel₀ (hh_pos k).ne', one_smul]

private lemma dist_div_eq_norm_slope_sub {x v y : E} {h : ℝ} (hh : 0 < h) :
    dist (x + h • v) y / h = ‖h⁻¹ • (y - x) - v‖ := by
  rw [dist_comm, dist_eq_norm]
  have hvec : y - (x + h • v) = h • (h⁻¹ • (y - x) - v) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hh.ne', one_smul, sub_add_eq_sub_sub]
  rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hh, mul_div_cancel_left₀ _ hh.ne']

/-- Sequential metric-distance characterization of `tangentConeAt ℝ≥0 S x` for any nonempty set
`S : Set E` in a real normed space `E`: `v ∈ tangentConeAt ℝ≥0 S x` if and only if there exists
a sequence `h k > 0` with `h k → 0` and `Metric.infDist (x + h k • v) S / h k → 0`. -/
theorem mem_tangentConeAt_nnreal_iff_infDist {S : Set E} (hS : S.Nonempty) {x v : E} :
    v ∈ tangentConeAt ℝ≥0 S x ↔
      ∃ h : ℕ → ℝ, (∀ k, 0 < h k) ∧ Tendsto h atTop (𝓝 0) ∧
        Tendsto (fun k ↦ Metric.infDist (x + h k • v) S / h k) atTop (𝓝 0) := by
  rw [mem_tangentConeAt_nnreal_iff_seq]
  constructor
  · rintro ⟨h, y, hh_pos, hh0, hyS, hlim⟩
    exact ⟨h, hh_pos, hh0, squeeze_zero (fun k ↦ div_nonneg Metric.infDist_nonneg (hh_pos k).le)
      (fun k ↦ (div_le_div_of_nonneg_right (Metric.infDist_le_dist_of_mem (hyS k))
        (hh_pos k).le).trans_eq (dist_div_eq_norm_slope_sub (hh_pos k)))
      (tendsto_iff_norm_sub_tendsto_zero.mp hlim)⟩
  · rintro ⟨h, hh_pos, hh0, hlim⟩
    have hex : ∀ k : ℕ, ∃ y ∈ S,
        dist (x + h k • v) y < Metric.infDist (x + h k • v) S + (h k) ^ 2 := fun k ↦
      (Metric.infDist_lt_iff hS).mp (lt_add_of_pos_right _ (pow_pos (hh_pos k) 2))
    choose y hyS hy_lt using hex
    refine ⟨h, y, hh_pos, hh0, hyS, tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa only [add_zero] using hlim.add hh0))⟩
    rw [← dist_div_eq_norm_slope_sub (hh_pos k)]
    exact (div_lt_div_of_pos_right (hy_lt k) (hh_pos k)).le.trans_eq
      (by rw [add_div, sq, mul_div_cancel_right₀ _ (hh_pos k).ne'])

/-- For a convex set `S` and `x, y ∈ S`, the inward chord direction `y - x` belongs to
`tangentConeAt ℝ≥0 S x`. -/
theorem sub_mem_tangentConeAt_of_convex {S : Set E} (hS : Convex ℝ S) {x y : E}
    (hx : x ∈ S) (hy : y ∈ S) : y - x ∈ tangentConeAt ℝ≥0 S x :=
  sub_mem_posTangentConeAt_of_openSegment_subset (hS.openSegment_subset hx hy)

private lemma infDist_div_mono_of_convex {S : Set E} (hS : Convex ℝ S) {x : E} (hx : x ∈ S)
    (v : E) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hle : h₁ ≤ h₂) :
    Metric.infDist (x + h₁ • v) S / h₁ ≤ Metric.infDist (x + h₂ • v) S / h₂ := by
  have hh₂ : 0 < h₂ := hh₁.trans_le hle
  set θ : ℝ := h₁ / h₂
  have hθ_pos : 0 < θ := div_pos hh₁ hh₂
  have hθh₂ : θ * h₂ = h₁ := div_mul_cancel₀ h₁ hh₂.ne'
  have hle' : Metric.infDist (x + h₁ • v) S ≤ θ * Metric.infDist (x + h₂ • v) S := by
    rw [← div_le_iff₀' hθ_pos]
    refine (Metric.le_infDist ⟨x, hx⟩).mpr fun y hy ↦ ?_
    rw [div_le_iff₀' hθ_pos]
    have hz : (1 - θ) • x + θ • y ∈ S :=
      hS hx hy (sub_nonneg.mpr ((div_le_one hh₂).mpr hle)) hθ_pos.le (by ring)
    have hsub : (x + h₁ • v) - ((1 - θ) • x + θ • y) = θ • ((x + h₂ • v) - y) := by
      rw [← hθh₂, mul_smul, sub_smul, one_smul, smul_sub, smul_add]; abel
    calc Metric.infDist (x + h₁ • v) S
        ≤ dist (x + h₁ • v) ((1 - θ) • x + θ • y) := Metric.infDist_le_dist_of_mem hz
      _ = θ * dist (x + h₂ • v) y := by
          rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos, dist_eq_norm]
  rw [div_le_iff₀ hh₁, div_mul_eq_mul_div, le_div_iff₀ hh₂]
  calc Metric.infDist (x + h₁ • v) S * h₂
      ≤ (θ * Metric.infDist (x + h₂ • v) S) * h₂ := mul_le_mul_of_nonneg_right hle' hh₂.le
    _ = Metric.infDist (x + h₂ • v) S * (θ * h₂) := by ring
    _ = Metric.infDist (x + h₂ • v) S * h₁ := by rw [hθh₂]

/-- Full right-limit characterization of `tangentConeAt ℝ≥0 S x` for convex sets: when `S` is
convex and `x ∈ S`, `v ∈ tangentConeAt ℝ≥0 S x` if and only if the metric distance quotient
`h ↦ Metric.infDist (x + h • v) S / h` tends to `0` along `𝓝[>] 0`. -/
theorem mem_tangentConeAt_nnreal_iff_tendsto_infDist_of_convex
    {S : Set E} (hS : Convex ℝ S) {x : E} (hx : x ∈ S) {v : E} :
    v ∈ tangentConeAt ℝ≥0 S x ↔
      Tendsto (fun h : ℝ ↦ Metric.infDist (x + h • v) S / h) (𝓝[>] 0) (𝓝 0) := by
  rw [mem_tangentConeAt_nnreal_iff_infDist ⟨x, hx⟩]
  constructor
  · rintro ⟨h, hh_pos, _, hlim⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    rcases (hlim.eventually (gt_mem_nhds hε)).exists with ⟨k, hk⟩
    filter_upwards [Ioo_mem_nhdsGT (hh_pos k)] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg Metric.infDist_nonneg ht.1.le)]
    exact (infDist_div_mono_of_convex hS hx v ht.1 ht.2.le).trans_lt hk
  · intro hlim
    refine ⟨fun k ↦ (1 : ℝ) / (k + 1 : ℝ), fun _ ↦ by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat,
      hlim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (.of_forall fun _ ↦ Set.mem_Ioi.mpr (by positivity)))⟩

/-- For a convex set `S` and `x ∈ S`, the Bouligand tangent cone `tangentConeAt ℝ≥0 S x` is
convex. -/
theorem convex_tangentConeAt_of_convex {S : Set E} (hS : Convex ℝ S) {x : E} (hx : x ∈ S) :
    Convex ℝ (tangentConeAt ℝ≥0 S x) := by
  intro u hu v hv a b ha hb hab
  rw [mem_tangentConeAt_nnreal_iff_tendsto_infDist_of_convex hS hx] at hu hv ⊢
  refine squeeze_zero'
    (by filter_upwards [self_mem_nhdsWithin] with h hh
        exact div_nonneg Metric.infDist_nonneg (Set.mem_Ioi.mp hh).le)
    (by
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh_pos : 0 < h := Set.mem_Ioi.mp hh
      have hinf : Metric.infDist (x + h • (a • u + b • v)) S ≤
          a * Metric.infDist (x + h • u) S + b * Metric.infDist (x + h • v) S := by
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        rcases (Metric.infDist_lt_iff ⟨x, hx⟩).mp
            (lt_add_of_pos_right (Metric.infDist (x + h • u) S) (half_pos hδ)) with
          ⟨y₁, hy₁, hdy₁⟩
        rcases (Metric.infDist_lt_iff ⟨x, hx⟩).mp
            (lt_add_of_pos_right (Metric.infDist (x + h • v) S) (half_pos hδ)) with
          ⟨y₂, hy₂, hdy₂⟩
        have hsub : (x + h • (a • u + b • v)) - (a • y₁ + b • y₂) =
            a • ((x + h • u) - y₁) + b • ((x + h • v) - y₂) := by
          calc (x + h • (a • u + b • v)) - (a • y₁ + b • y₂)
              = (a + b) • x + a • (h • u) + b • (h • v) - (a • y₁ + b • y₂) := by
                rw [hab, one_smul, smul_add, smul_comm h a u, smul_comm h b v, add_assoc]
            _ = a • ((x + h • u) - y₁) + b • ((x + h • v) - y₂) := by
                rw [add_smul, smul_sub, smul_sub, smul_add, smul_add]; abel
        have htri : dist (x + h • (a • u + b • v)) (a • y₁ + b • y₂) ≤
            a * dist (x + h • u) y₁ + b * dist (x + h • v) y₂ := by
          rw [dist_eq_norm, hsub]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb, dist_eq_norm, dist_eq_norm]
        have h1 := Metric.infDist_le_dist_of_mem (hS hy₁ hy₂ ha hb hab)
          (x := x + h • (a • u + b • v))
        have h2 := add_le_add (mul_le_mul_of_nonneg_left hdy₁.le ha)
          (mul_le_mul_of_nonneg_left hdy₂.le hb)
        nlinarith
      simpa only [add_div, mul_div_assoc] using div_le_div_of_nonneg_right hinf hh_pos.le)
    (by simpa only [mul_zero, add_zero] using (hu.const_mul a).add (hv.const_mul b))

end TangentConeNormed

/-! ### Nagumo's forward-invariance (viability) theorem -/

section NagumoViability

/-- **Nagumo necessity**: if a curve `γ : ℝ → E` starts at `γ 0 = x`, has right derivative `v` at
`0` within `Set.Ici 0`, and stays in `S` on a right neighborhood of `0`, then
`v ∈ tangentConeAt ℝ≥0 S x`. -/
theorem hasDerivWithinAt_mem_tangentConeAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {γ : ℝ → E} {x v : E}
    (hγ0 : γ 0 = x) (hderiv : HasDerivWithinAt γ v (Set.Ici 0) 0)
    (hmem : ∀ᶠ t in 𝓝[≥] (0 : ℝ), γ t ∈ S) :
    v ∈ tangentConeAt ℝ≥0 S x := by
  have hle : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≥] (0 : ℝ) := nhdsWithin_mono 0 Set.Ioi_subset_Ici_self
  have hcont : Tendsto (fun t : ℝ ↦ γ t - x) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto γ (𝓝[>] 0) (𝓝 x) := (hγ0 ▸ hderiv.continuousWithinAt.tendsto).mono_left hle
    simpa only [sub_self] using h0.sub_const x
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (γ t - x)) (𝓝[>] 0) (𝓝 v) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp hderiv
    have hset : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by ext t; simp [lt_iff_le_and_ne, ne_comm]
    rw [hset] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [slope_def_module, sub_zero, hγ0]
  refine mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun t ↦ Real.toNNReal t⁻¹)
    (fun t ↦ γ t - x) hcont
    ((hmem.filter_mono hle).mono fun t ht ↦ by simpa only [add_sub_cancel] using ht) ?_
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.mpr (Set.mem_Ioi.mp ht).le)]

/-- **Scalar lower-right Dini comparison principle**: if `g : ℝ → ℝ` is continuous on `[0, T]`
and satisfies at every `t ∈ [0, T)` the lower-right Dini nonpositivity condition
`∀ ε > 0, ∀ δ > 0, ∃ h ∈ Set.Ioo 0 δ, g (t + h) ≤ g t + ε * h`, then `g t ≤ g 0` for all
`t ∈ Set.Icc 0 T`. -/
theorem le_of_lower_dini_nonpos {g : ℝ → ℝ} {T : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T))
    (hdini : ∀ t ∈ Set.Ico 0 T, ∀ ε > 0, ∀ δ > 0, ∃ h ∈ Set.Ioo 0 δ, g (t + h) ≤ g t + ε * h) :
    ∀ t ∈ Set.Icc 0 T, g t ≤ g 0 := by
  intro t₀ ht₀
  suffices hε : ∀ ε > 0, g t₀ ≤ g 0 + ε * t₀ by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    by_cases ht₀0 : t₀ = 0
    · subst ht₀0; linarith
    · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 (Ne.symm ht₀0)
      simpa only [div_mul_cancel₀ _ ht₀_pos.ne'] using hε (η / t₀) (div_pos hη ht₀_pos)
  intro ε hε
  set A : Set ℝ := {s ∈ Set.Icc 0 t₀ | g s ≤ g 0 + ε * s}
  have hA_ne : A.Nonempty := ⟨0, ⟨le_rfl, ht₀.1⟩, by simp⟩
  have hA_bdd : BddAbove A := ⟨t₀, fun _ hs ↦ hs.1.2⟩
  set s : ℝ := sSup A
  have hs_Icc : s ∈ Set.Icc 0 t₀ :=
    ⟨le_csSup hA_bdd ⟨⟨le_rfl, ht₀.1⟩, by simp⟩, csSup_le hA_ne fun _ hu ↦ hu.1.2⟩
  have hA_closed : IsClosed A := by
    have hcont : ContinuousOn (fun u ↦ g u - (g 0 + ε * u)) (Set.Icc 0 t₀) :=
      (hg.mono (Set.Icc_subset_Icc_right ht₀.2)).sub
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    have hpre : A = Set.Icc 0 t₀ ∩ (fun u ↦ g u - (g 0 + ε * u)) ⁻¹' Set.Iic 0 := by
      ext u; simp [A]
    rw [hpre]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hs_mem : s ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have hs_eq : s = t₀ := by
    by_contra hne
    have hs_lt : s < t₀ := lt_of_le_of_ne hs_Icc.2 hne
    rcases hdini s ⟨hs_Icc.1, hs_lt.trans_le ht₀.2⟩ ε hε (t₀ - s) (sub_pos.mpr hs_lt) with
      ⟨h, ⟨hh_pos, hh_lt⟩, hgh⟩
    linarith [le_csSup hA_bdd (show s + h ∈ A from
      ⟨⟨by linarith [hs_Icc.1], by linarith⟩, by linarith [hs_mem.2]⟩)]
  simpa only [hs_eq] using hs_mem.2

/-- **Nonlinear Nagumo viability theorem**: let `E` be a proper real normed space, `S : Set E` a
closed set, and `f : E → E` globally Lipschitz (`LipschitzWith L f`) satisfying
`f x ∈ tangentConeAt ℝ≥0 S x` for every `x ∈ S`. Then for any `T : ℝ` and any trajectory
`γ : ℝ → E` with `γ 0 ∈ S` and `HasDerivAt γ (f (γ t)) t` for all `t ∈ Set.Icc 0 T`, one has
`γ t ∈ S` for all `t ∈ Set.Icc 0 T`. -/
theorem nagumo_viability {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {S : Set E} (hS : IsClosed S) {L : ℝ≥0} {f : E → E} (hf : LipschitzWith L f)
    (htan : ∀ x ∈ S, f x ∈ tangentConeAt ℝ≥0 S x)
    {T : ℝ} {γ : ℝ → E} (hγ0 : γ 0 ∈ S)
    (hγ : ∀ t ∈ Set.Icc 0 T, HasDerivAt γ (f (γ t)) t) :
    ∀ t ∈ Set.Icc 0 T, γ t ∈ S := by
  have hSne : S.Nonempty := ⟨γ 0, hγ0⟩
  set φ : ℝ → ℝ := fun t ↦ Metric.infDist (γ t) S
  set g : ℝ → ℝ := fun t ↦ Real.exp (-(L : ℝ) * t) * φ t
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((Metric.continuous_infDist_pt S).comp_continuousOn fun t ht ↦
        (hγ t ht).continuousAt.continuousWithinAt)
  have hdini : ∀ t ∈ Set.Ico 0 T, ∀ ε > 0, ∀ δ > 0,
      ∃ h ∈ Set.Ioo 0 δ, g (t + h) ≤ g t + ε * h := by
    intro t ht ε hε δ hδ
    rcases hS.exists_infDist_eq_dist hSne (γ t) with ⟨p, hpS, hp_dist⟩
    rcases mem_tangentConeAt_nnreal_iff_seq.mp (htan p hpS) with
      ⟨h, q, hh_pos, hh0, hqS, hq_lim⟩
    have hγ_slope : Tendsto (fun k ↦ (h k)⁻¹ • (γ (t + h k) - γ t)) atTop (𝓝 (f (γ t))) :=
      (hγ t ⟨ht.1, ht.2.le⟩).tendsto_slope_zero_right.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh0 (.of_forall hh_pos))
    set r : ℕ → ℝ := fun k ↦
      ‖(h k)⁻¹ • (γ (t + h k) - γ t) - f (γ t)‖ + ‖(h k)⁻¹ • (q k - p) - f p‖
    have hr0 : Tendsto r atTop (𝓝 0) := by
      simpa only [add_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hγ_slope).add
        (tendsto_iff_norm_sub_tendsto_zero.mp hq_lim)
    rcases ((hh0.eventually (gt_mem_nhds hδ)).and (hr0.eventually (gt_mem_nhds hε))).exists with
      ⟨k, hhk_lt, hrk_lt⟩
    refine ⟨h k, ⟨hh_pos k, hhk_lt⟩, ?_⟩
    have hhk_pos : 0 < h k := hh_pos k
    have hsplit : γ (t + h k) - q k =
        (γ t - p) + h k • (f (γ t) - f p) +
          h k • (((h k)⁻¹ • (γ (t + h k) - γ t) - f (γ t)) -
            ((h k)⁻¹ • (q k - p) - f p)) := by
      simp only [smul_sub, smul_smul, mul_inv_cancel₀ hhk_pos.ne', one_smul]; abel
    have hφ_le : φ (t + h k) ≤ (1 + (L : ℝ) * h k) * φ t + h k * r k := by
      have h1 : φ (t + h k) ≤ ‖γ (t + h k) - q k‖ := by
        simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (hqS k)
      have htri2 : ‖h k • (((h k)⁻¹ • (γ (t + h k) - γ t) - f (γ t)) -
          ((h k)⁻¹ • (q k - p) - f p))‖ ≤ h k * r k := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hhk_pos]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hhk_pos.le
      have htri1 := (norm_add_le _ _).trans
        (add_le_add (norm_add_le (γ t - p) (h k • (f (γ t) - f p))) htri2)
      rw [← hsplit, norm_smul, Real.norm_eq_abs, abs_of_pos hhk_pos] at htri1
      have hnorm_p : ‖γ t - p‖ = φ t := by rw [← dist_eq_norm, ← hp_dist]
      have hlip : ‖f (γ t) - f p‖ ≤ (L : ℝ) * φ t := by
        simpa only [dist_eq_norm, φ, hp_dist] using hf.dist_le_mul (γ t) p
      have hmul_lip := mul_le_mul_of_nonneg_left hlip hhk_pos.le
      linarith
    have hexp_fac : Real.exp (-(L : ℝ) * h k) * (1 + (L : ℝ) * h k) ≤ 1 := by
      calc Real.exp (-(L : ℝ) * h k) * (1 + (L : ℝ) * h k)
          ≤ Real.exp (-(L : ℝ) * h k) * Real.exp ((L : ℝ) * h k) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((L : ℝ) * h k)])
              (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hterm1 : Real.exp (-(L : ℝ) * (t + h k)) * ((1 + (L : ℝ) * h k) * φ t) ≤ g t := by
      have hsplit_exp : Real.exp (-(L : ℝ) * (t + h k)) =
          Real.exp (-(L : ℝ) * t) * Real.exp (-(L : ℝ) * h k) := by rw [← Real.exp_add]; ring_nf
      calc Real.exp (-(L : ℝ) * (t + h k)) * ((1 + (L : ℝ) * h k) * φ t)
          = (Real.exp (-(L : ℝ) * h k) * (1 + (L : ℝ) * h k)) * g t := by
            rw [hsplit_exp]; dsimp only [g]; ring
        _ ≤ 1 * g t := mul_le_mul_of_nonneg_right hexp_fac
            (mul_nonneg (Real.exp_pos _).le Metric.infDist_nonneg)
        _ = g t := one_mul _
    have hterm2 : Real.exp (-(L : ℝ) * (t + h k)) * (h k * r k) ≤ ε * h k := by
      have hexp1 : Real.exp (-(L : ℝ) * (t + h k)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [L.coe_nonneg, ht.1, hhk_pos])
      calc Real.exp (-(L : ℝ) * (t + h k)) * (h k * r k)
          ≤ 1 * (h k * r k) := mul_le_mul_of_nonneg_right hexp1
            (mul_nonneg hhk_pos.le (add_nonneg (norm_nonneg _) (norm_nonneg _)))
        _ ≤ h k * ε := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hrk_lt.le hhk_pos.le
        _ = ε * h k := mul_comm _ _
    have hmul_φ := mul_le_mul_of_nonneg_left hφ_le (Real.exp_pos (-(L : ℝ) * (t + h k))).le
    dsimp only [g] at hterm1 ⊢
    linarith [mul_add (Real.exp (-(L : ℝ) * (t + h k))) ((1 + (L : ℝ) * h k) * φ t) (h k * r k)]
  have hg0 : g 0 = 0 := by simp only [g, φ, mul_zero, Real.exp_zero, Metric.infDist_zero_of_mem hγ0]
  intro t ht
  exact (hS.mem_iff_infDist_zero hSne).mpr (le_antisymm
    (nonpos_of_mul_nonpos_right (hg0 ▸ le_of_lower_dini_nonpos hg_cont hdini t ht) (Real.exp_pos _))
    Metric.infDist_nonneg)

private lemma hasDerivAt_exp_smul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L) x) (L (NormedSpace.exp (t • L) x)) t := by
  simpa only [mul_apply_eq_comp, map_zero, add_zero] using
    (hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t x)

/-- **Linear Nagumo theorem (bounded operators)**: in a finite-dimensional real normed space `E`,
a closed set `S : Set E` is positively invariant under `t ↦ NormedSpace.exp (t • L)` if and only
if `L x ∈ tangentConeAt ℝ≥0 S x` for every `x ∈ S`. -/
theorem exp_smul_apply_mem_iff_mem_tangentConeAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsClosed S) (L : E →L[ℝ] E) :
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ S, NormedSpace.exp (t • L) x ∈ S) ↔
      ∀ x ∈ S, L x ∈ tangentConeAt ℝ≥0 S x := by
  have : CompleteSpace E := inferInstance
  constructor
  · intro hinv x hx
    have hderiv0 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • L) x) (L x) 0 := by
      simpa only [zero_smul, NormedSpace.exp_zero, one_apply_eq_self] using
        hasDerivAt_exp_smul_apply L x 0
    refine hasDerivWithinAt_mem_tangentConeAt
      (by simp only [zero_smul, NormedSpace.exp_zero, one_apply_eq_self])
      hderiv0.hasDerivWithinAt ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hinv t (Set.mem_Ici.mp ht) x hx
  · intro htan t ht x hx
    have h0 : NormedSpace.exp ((0 : ℝ) • L) x ∈ S := by
      simpa only [zero_smul, NormedSpace.exp_zero, one_apply_eq_self] using hx
    exact nagumo_viability hS L.lipschitzWith htan h0
      (fun s _ ↦ hasDerivAt_exp_smul_apply L x s) t ⟨ht, le_rfl⟩

end NagumoViability

/-! ### Laplace-integral backward-Euler resolvent preservation -/

section LaplaceResolvent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma norm_exp_smul_apply_le (L : E →L[ℝ] E) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    ‖NormedSpace.exp (t • L) x‖ ≤ Real.exp (t * ‖L‖) * ‖x‖ := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  have h2 : ‖NormedSpace.exp (t • L)‖ ≤ Real.exp (t * ‖L‖) := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] using
      TauCeti.norm_exp_le_exp_norm ContinuousLinearMap.norm_id_le (t • L)
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg x))

private lemma rate_neg_of_mul_lt_one {τ r : ℝ} (hτ : 0 < τ) (h : τ * r < 1) :
    -(τ⁻¹ - r) < 0 := by
  have h1 : r < 1 / τ := (lt_div_iff₀ hτ).mpr (by linarith)
  rw [one_div] at h1; linarith

private lemma hasDerivAt_neg_exp_neg_div {τ : ℝ} (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -Real.exp (-s / τ)) (τ⁻¹ * Real.exp (-t / τ)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -s / τ) (-1 / τ) t :=
    ((hasDerivAt_id t).fun_neg).div_const τ
  convert h1.exp.fun_neg using 1
  ring

private lemma integrableOn_exp_weight_Ioi {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun t : ℝ ↦ τ⁻¹ * Real.exp (-t / τ)) (Set.Ioi 0) volume := by
  have h : IntegrableOn (fun t : ℝ ↦ τ⁻¹ * Real.exp (-τ⁻¹ * t)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hτ)) 0).const_mul τ⁻¹
  exact h.congr_fun (fun _ _ ↦ by dsimp only; congr 2; ring) measurableSet_Ioi

private lemma integrableOn_laplace_exp_smul (L : E →L[ℝ] E) {τ : ℝ} (hτ : 0 < τ)
    (hτL : τ * ‖L‖ < 1) (x : E) :
    IntegrableOn (fun t : ℝ ↦ (τ⁻¹ * Real.exp (-t / τ)) • NormedSpace.exp (t • L) x)
      (Set.Ioi 0) volume := by
  have hcont : Continuous (fun t : ℝ ↦ (τ⁻¹ * Real.exp (-t / τ)) • NormedSpace.exp (t • L) x) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_neg.div_const τ))).smul
      ((differentiable_exp_smul_const ℝ L).continuous.clm_apply continuous_const)
  refine ((integrableOn_exp_mul_Ioi (rate_neg_of_mul_lt_one hτ hτL) 0).const_mul (τ⁻¹ * ‖x‖)).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hw : 0 ≤ τ⁻¹ * Real.exp (-t / τ) := mul_nonneg (inv_nonneg.mpr hτ.le) (Real.exp_pos _).le
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
  calc τ⁻¹ * Real.exp (-t / τ) * ‖NormedSpace.exp (t • L) x‖
      ≤ τ⁻¹ * Real.exp (-t / τ) * (Real.exp (t * ‖L‖) * ‖x‖) :=
        mul_le_mul_of_nonneg_left (norm_exp_smul_apply_le L (Set.mem_Ioi.mp ht).le x) hw
    _ = (τ⁻¹ * ‖x‖) * (Real.exp (-t / τ) * Real.exp (t * ‖L‖)) := by ring
    _ = (τ⁻¹ * ‖x‖) * Real.exp (-(τ⁻¹ - ‖L‖) * t) := by rw [← Real.exp_add]; congr 2; ring

/-- **Laplace-transform resolvent identity**: on any real Banach space `E`, for `L : E →L[ℝ] E`
and `τ > 0` with `τ * ‖L‖ < 1`, `1 - τ • L` is a unit and
`(Ring.inverse (1 - τ • L)) x = ∫ t in Set.Ioi 0, (τ⁻¹ * Real.exp (-t / τ)) • exp (t • L) x`. -/
theorem resolvent_eq_laplace_integral (L : E →L[ℝ] E) {τ : ℝ} (hτ : 0 < τ)
    (hτL : τ * ‖L‖ < 1) (x : E) :
    IsUnit (1 - τ • L) ∧
      (Ring.inverse (1 - τ • L)) x =
        ∫ t in Set.Ioi (0 : ℝ), (τ⁻¹ * Real.exp (-t / τ)) • NormedSpace.exp (t • L) x := by
  have hunit : IsUnit (1 - τ • L) :=
    (Units.oneSub (τ • L) (by rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hτ])).isUnit
  refine ⟨hunit, ?_⟩
  set g : ℝ → E := fun t ↦ (τ⁻¹ * Real.exp (-t / τ)) • NormedSpace.exp (t • L) x
  have hg_int : IntegrableOn g (Set.Ioi 0) volume := integrableOn_laplace_exp_smul L hτ hτL x
  set F : ℝ → E := fun t ↦ (-Real.exp (-t / τ)) • NormedSpace.exp (t • L) x
  have hF_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F ((1 - τ • L) (g t)) t := fun t _ ↦ by
    refine ((hasDerivAt_neg_exp_neg_div (τ := τ) t).smul
      (hasDerivAt_exp_smul_apply L x t)).congr_deriv ?_
    simp only [g, sub_apply, one_apply_eq_self, smul_apply, map_smul, smul_sub, smul_smul, neg_smul]
    have hcancel : τ⁻¹ * Real.exp (-t / τ) * τ = Real.exp (-t / τ) := by
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
    rw [hcancel, sub_eq_add_neg, add_comm]
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -(τ⁻¹ - ‖L‖) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (rate_neg_of_mul_lt_one hτ hτL) tendsto_id
    have hdom : Tendsto (fun t : ℝ ↦ ‖x‖ * Real.exp (-(τ⁻¹ - ‖L‖) * t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul ‖x‖
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp only [F]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-t / τ) * ‖NormedSpace.exp (t • L) x‖
        ≤ Real.exp (-t / τ) * (Real.exp (t * ‖L‖) * ‖x‖) :=
          mul_le_mul_of_nonneg_left (norm_exp_smul_apply_le L ht x) (Real.exp_pos _).le
      _ = ‖x‖ * (Real.exp (-t / τ) * Real.exp (t * ‖L‖)) := by ring
      _ = ‖x‖ * Real.exp (-(τ⁻¹ - ‖L‖) * t) := by rw [← Real.exp_add]; congr 2; ring
  have hftc : ∫ t in Set.Ioi (0 : ℝ), (1 - τ • L) (g t) = x := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv
      ((1 - τ • L : E →L[ℝ] E).integrable_comp hg_int) hF_tendsto
    simpa only [F, neg_zero, zero_div, Real.exp_zero, zero_smul, NormedSpace.exp_zero,
      one_apply_eq_self, neg_smul, one_smul, sub_neg_eq_add, zero_add] using h
  have hcomm : (1 - τ • L) (∫ t in Set.Ioi (0 : ℝ), g t) = x := by
    rw [← (1 - τ • L : E →L[ℝ] E).integral_comp_comm hg_int, hftc]
  have hinv := congrArg (fun v : E ↦ (Ring.inverse (1 - τ • L : E →L[ℝ] E)) v) hcomm
  rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hunit, one_apply_eq_self] at hinv
  exact hinv.symm

private lemma integral_exp_weight_Ioi {τ : ℝ} (hτ : 0 < τ) :
    ∫ t in Set.Ioi (0 : ℝ), τ⁻¹ * Real.exp (-t / τ) = 1 := by
  have h1 : Tendsto (fun s : ℝ ↦ -τ⁻¹ * s) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (inv_pos.mpr hτ)) tendsto_id
  have htend : Tendsto (fun s : ℝ ↦ -Real.exp (-s / τ)) atTop (𝓝 0) :=
    (by simpa only [Function.comp_def, neg_zero] using (Real.tendsto_exp_atBot.comp h1).neg :
      Tendsto (fun s : ℝ ↦ -Real.exp (-τ⁻¹ * s)) atTop (𝓝 0)).congr fun _ ↦ by congr 2; ring
  simpa only [neg_zero, zero_div, Real.exp_zero, sub_neg_eq_add, zero_add] using
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hasDerivAt_neg_exp_neg_div (τ := τ) t)
      (integrableOn_exp_weight_Ioi hτ) htend

/-- **Backward-Euler resolvent preservation for closed convex sets**: if `S : Set E` is closed
and convex in a real Banach space `E` and positively invariant under `t ↦ NormedSpace.exp (t • L)`,
then for every `τ > 0` with `τ * ‖L‖ < 1`, `(Ring.inverse (1 - τ • L)) x ∈ S` for all `x ∈ S`. -/
theorem resolvent_mem_of_exp_smul_mem {S : Set E} (hS : IsClosed S) (hconv : Convex ℝ S)
    {L : E →L[ℝ] E} (hinv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ S, NormedSpace.exp (t • L) x ∈ S)
    {τ : ℝ} (hτ : 0 < τ) (hτL : τ * ‖L‖ < 1) {x : E} (hx : x ∈ S) :
    (Ring.inverse (1 - τ • L)) x ∈ S := by
  by_contra hnot
  rcases geometric_hahn_banach_point_closed hconv hS hnot with ⟨f, u, hf_lt, hu_lt⟩
  set g : ℝ → E := fun t ↦ (τ⁻¹ * Real.exp (-t / τ)) • NormedSpace.exp (t • L) x
  have hg_int : IntegrableOn g (Set.Ioi 0) volume := integrableOn_laplace_exp_smul L hτ hτL x
  have hmono : ∫ t in Set.Ioi (0 : ℝ), (τ⁻¹ * Real.exp (-t / τ)) * u ≤
      ∫ t in Set.Ioi (0 : ℝ), f (g t) := by
    refine setIntegral_mono_on ((integrableOn_exp_weight_Ioi hτ).mul_const u)
      (f.integrable_comp hg_int) measurableSet_Ioi fun t ht ↦ ?_
    simpa only [g, map_smul, smul_eq_mul] using mul_le_mul_of_nonneg_left
      (hu_lt _ (hinv t (Set.mem_Ioi.mp ht).le x hx)).le
      (mul_nonneg (inv_nonneg.mpr hτ.le) (Real.exp_pos _).le)
  have hlhs : ∫ t in Set.Ioi (0 : ℝ), (τ⁻¹ * Real.exp (-t / τ)) * u = u := by
    rw [integral_mul_const, integral_exp_weight_Ioi hτ, one_mul]
  have hrhs : ∫ t in Set.Ioi (0 : ℝ), f (g t) = f ((Ring.inverse (1 - τ • L)) x) := by
    rw [(resolvent_eq_laplace_integral L hτ hτL x).2, f.integral_comp_comm hg_int]
  linarith

/-- Small-step backward-Euler resolvent invariance implies the Bouligand tangent-cone condition
`L x ∈ tangentConeAt ℝ≥0 S x` for every `x ∈ S`. -/
theorem mem_tangentConeAt_of_backwardEuler {S : Set E} {L : E →L[ℝ] E}
    (hbe : ∃ τ₀ > (0 : ℝ), ∀ τ ∈ Set.Ioo 0 τ₀,
      IsUnit (1 - τ • L) ∧ ∀ x ∈ S, (Ring.inverse (1 - τ • L)) x ∈ S) :
    ∀ x ∈ S, L x ∈ tangentConeAt ℝ≥0 S x := by
  rcases hbe with ⟨τ₀, hτ₀, hres⟩
  intro x hx
  rw [mem_tangentConeAt_nnreal_iff_seq]
  set h : ℕ → ℝ := fun k ↦ τ₀ / (k + 2 : ℝ)
  have hh_pos : ∀ k, 0 < h k := fun _ ↦ by positivity
  have hh_lt : ∀ k, h k < τ₀ := fun k ↦ div_lt_self hτ₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hh0 : Tendsto h atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 2 : ℝ)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]; ring
    simpa only [h, mul_zero, mul_one_div] using h1.const_mul τ₀
  set y : ℕ → E := fun k ↦ (Ring.inverse (1 - h k • L)) x
  refine ⟨h, y, hh_pos, hh0, fun k ↦ (hres (h k) ⟨hh_pos k, hh_lt k⟩).2 x hx, ?_⟩
  have hquot : ∀ k, (h k)⁻¹ • (y k - x) = L (y k) := fun k ↦ by
    have hmul : (1 - h k • L) (y k) = x := by
      dsimp only [y]
      rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (hres (h k) ⟨hh_pos k, hh_lt k⟩).1,
        one_apply_eq_self]
    have h1 : y k - h k • L (y k) = x := by
      simpa only [sub_apply, one_apply_eq_self, smul_apply] using hmul
    rw [sub_eq_of_eq_add' (eq_add_of_sub_eq h1), smul_smul, inv_mul_cancel₀ (hh_pos k).ne',
      one_smul]
  simp_rw [hquot]
  have h1_lim : Tendsto (fun k ↦ (1 : E →L[ℝ] E) - h k • L) atTop (𝓝 1) := by
    simpa only [zero_smul, sub_zero] using tendsto_const_nhds.sub (hh0.smul_const L)
  have hinv_lim : Tendsto (fun k ↦ Ring.inverse ((1 : E →L[ℝ] E) - h k • L)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Units.val_one, Ring.inverse_one] using
      (NormedRing.inverse_continuousAt (1 : (E →L[ℝ] E)ˣ)).tendsto.comp h1_lim
  have hy_lim : Tendsto y atTop (𝓝 x) := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, one_apply_eq_self] using
      (ContinuousLinearMap.apply ℝ E x).continuous.continuousAt.tendsto.comp hinv_lim
  exact L.continuous.continuousAt.tendsto.comp hy_lim

end LaplaceResolvent

/-! ### Three-way equivalence for linear operators and matrices -/

section LinearTFAE

/-- **Three-way equivalence for linear invariance of closed convex sets (bounded operators)**:
in a finite-dimensional real normed space `E`, for a closed convex set `S : Set E` and
`L : E →L[ℝ] E`, continuous-time forward invariance, the Bouligand tangent-cone condition, and
small-step backward-Euler resolvent invariance are equivalent. -/
theorem linear_invariance_tfae
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsClosed S) (hconv : Convex ℝ S) (L : E →L[ℝ] E) :
    List.TFAE
      [ ∀ t : ℝ, 0 ≤ t → ∀ x ∈ S, NormedSpace.exp (t • L) x ∈ S,
        ∀ x ∈ S, L x ∈ tangentConeAt ℝ≥0 S x,
        ∃ τ₀ > (0 : ℝ), ∀ τ ∈ Set.Ioo 0 τ₀,
          IsUnit (1 - τ • L) ∧ ∀ x ∈ S, (Ring.inverse (1 - τ • L)) x ∈ S ] := by
  have : CompleteSpace E := inferInstance
  tfae_have 1 → 2 := (exp_smul_apply_mem_iff_mem_tangentConeAt hS L).mp
  tfae_have 2 → 1 := (exp_smul_apply_mem_iff_mem_tangentConeAt hS L).mpr
  tfae_have 1 → 3 := fun hinv ↦ by
    refine ⟨(‖L‖ + 1)⁻¹, inv_pos.mpr (by positivity), fun τ hτ ↦ ?_⟩
    have hτL : τ * ‖L‖ < 1 := by
      have h1 : τ < 1 / (‖L‖ + 1) := by simpa only [one_div] using hτ.2
      have h2 : τ * (‖L‖ + 1) < 1 := (lt_div_iff₀ (by positivity)).mp h1
      nlinarith [hτ.1]
    exact ⟨(resolvent_eq_laplace_integral L hτ.1 hτL 0).1,
      fun x hx ↦ resolvent_mem_of_exp_smul_mem hS hconv hinv hτ.1 hτL hx⟩
  tfae_have 3 → 2 := mem_tangentConeAt_of_backwardEuler
  tfae_finish

/-- Pairwise equivalence between continuous-time linear invariance and small-step backward-Euler
resolvent invariance for a closed convex set `S` in a finite-dimensional real normed space. -/
theorem exp_smul_apply_mem_iff_backwardEuler
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsClosed S) (hconv : Convex ℝ S) (L : E →L[ℝ] E) :
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ S, NormedSpace.exp (t • L) x ∈ S) ↔
      ∃ τ₀ > (0 : ℝ), ∀ τ ∈ Set.Ioo 0 τ₀,
        IsUnit (1 - τ • L) ∧ ∀ x ∈ S, (Ring.inverse (1 - τ • L)) x ∈ S :=
  (linear_invariance_tfae hS hconv L).out 1 3

end LinearTFAE

section MatrixSpecialization

variable {n : Type*} [Fintype n] [DecidableEq n]

private noncomputable def matrixToCLMAlgEquiv :
    Matrix n n ℝ ≃ₐ[ℝ] ((n → ℝ) →L[ℝ] (n → ℝ)) where
  toFun M := (Matrix.toLin' M).toContinuousLinearMap
  invFun T := LinearMap.toMatrix' (T : (n → ℝ) →ₗ[ℝ] (n → ℝ))
  left_inv M := LinearMap.toMatrix'_toLin' M
  right_inv T := by
    ext x i
    change (Matrix.toLin' (LinearMap.toMatrix' (T : (n → ℝ) →ₗ[ℝ] (n → ℝ))) x) i = T x i
    rw [Matrix.toLin'_toMatrix']; rfl
  map_mul' A B := by ext x i; simp [Matrix.mulVec_mulVec]
  map_add' A B := by ext x i; simp
  commutes' r := by ext x i; simp [Algebra.algebraMap_eq_smul_one]

private lemma matrixToCLMAlgEquiv_apply (M : Matrix n n ℝ) (x : n → ℝ) :
    matrixToCLMAlgEquiv M x = M *ᵥ x := rfl

open scoped Matrix.Norms.Operator in
private lemma matrixToCLMAlgEquiv_exp (M : Matrix n n ℝ) :
    matrixToCLMAlgEquiv (NormedSpace.exp M) = NormedSpace.exp (matrixToCLMAlgEquiv M) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℝ) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix n n ℝ)
  exact NormedSpace.map_exp (matrixToCLMAlgEquiv (n := n)).toRingHom
    (matrixToCLMAlgEquiv (n := n)).toLinearMap.continuous_of_finiteDimensional M

private lemma exp_smul_mulVec_eq_clm (A : Matrix n n ℝ) (t : ℝ) (x : n → ℝ) :
    NormedSpace.exp (t • A) *ᵥ x = NormedSpace.exp (t • matrixToCLMAlgEquiv A) x := by
  rw [← matrixToCLMAlgEquiv_apply, matrixToCLMAlgEquiv_exp, map_smul]

private lemma isUnit_matrix_iff_clm (M : Matrix n n ℝ) :
    IsUnit M ↔ IsUnit (matrixToCLMAlgEquiv M) :=
  ⟨fun h ↦ h.map (matrixToCLMAlgEquiv (n := n)).toMonoidHom,
    fun h ↦ by simpa using h.map (matrixToCLMAlgEquiv (n := n)).symm.toMonoidHom⟩

private lemma matrix_inv_mulVec_eq_ringInverse (M : Matrix n n ℝ) (hM : IsUnit M) (x : n → ℝ) :
    M⁻¹ *ᵥ x = (Ring.inverse (matrixToCLMAlgEquiv M)) x := by
  have hclm_mul : matrixToCLMAlgEquiv M⁻¹ * matrixToCLMAlgEquiv M = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM), map_one]
  have hinv_eq : matrixToCLMAlgEquiv M⁻¹ = Ring.inverse (matrixToCLMAlgEquiv M) := by
    have h := congrArg (· * Ring.inverse (matrixToCLMAlgEquiv M)) hclm_mul
    simpa only [mul_assoc, Ring.mul_inverse_cancel _ ((isUnit_matrix_iff_clm M).mp hM),
      mul_one, one_mul] using h
  rw [← matrixToCLMAlgEquiv_apply, hinv_eq]

/-- **Linear Nagumo theorem (matrices)**: for a finite decidable index type `n`, a closed set
`S : Set (n → ℝ)`, and `A : Matrix n n ℝ`, `S` is positively invariant under
`t ↦ NormedSpace.exp (t • A) *ᵥ ·` if and only if `A *ᵥ x ∈ tangentConeAt ℝ≥0 S x` for all
`x ∈ S`. -/
theorem exp_smul_mulVec_mem_iff_mem_tangentConeAt
    {S : Set (n → ℝ)} (hS : IsClosed S) (A : Matrix n n ℝ) :
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ S, NormedSpace.exp (t • A) *ᵥ x ∈ S) ↔
      ∀ x ∈ S, A *ᵥ x ∈ tangentConeAt ℝ≥0 S x := by
  simpa only [exp_smul_mulVec_eq_clm, matrixToCLMAlgEquiv_apply] using
    exp_smul_apply_mem_iff_mem_tangentConeAt hS (matrixToCLMAlgEquiv A)

/-- **Three-way equivalence for matrix linear invariance of closed convex sets**: for a closed
convex set `S : Set (n → ℝ)` and `A : Matrix n n ℝ`, continuous-time forward invariance, the
Bouligand tangent-cone condition, and small-step backward-Euler invariance are equivalent. -/
theorem matrix_invariance_tfae
    {S : Set (n → ℝ)} (hS : IsClosed S) (hconv : Convex ℝ S) (A : Matrix n n ℝ) :
    List.TFAE
      [ ∀ t : ℝ, 0 ≤ t → ∀ x ∈ S, NormedSpace.exp (t • A) *ᵥ x ∈ S,
        ∀ x ∈ S, A *ᵥ x ∈ tangentConeAt ℝ≥0 S x,
        ∃ τ₀ > (0 : ℝ), ∀ τ ∈ Set.Ioo 0 τ₀,
          IsUnit (1 - τ • A) ∧ ∀ x ∈ S, (1 - τ • A)⁻¹ *ᵥ x ∈ S ] := by
  have htfae := linear_invariance_tfae hS hconv (matrixToCLMAlgEquiv A)
  have h1 : (∀ t : ℝ, 0 ≤ t → ∀ x ∈ S, NormedSpace.exp (t • A) *ᵥ x ∈ S) ↔
      (∀ t : ℝ, 0 ≤ t → ∀ x ∈ S, NormedSpace.exp (t • matrixToCLMAlgEquiv A) x ∈ S) := by
    simp only [exp_smul_mulVec_eq_clm]
  have h3 : (∃ τ₀ > (0 : ℝ), ∀ τ ∈ Set.Ioo 0 τ₀,
        IsUnit (1 - τ • A) ∧ ∀ x ∈ S, (1 - τ • A)⁻¹ *ᵥ x ∈ S) ↔
      (∃ τ₀ > (0 : ℝ), ∀ τ ∈ Set.Ioo 0 τ₀,
        IsUnit (1 - τ • matrixToCLMAlgEquiv A) ∧
          ∀ x ∈ S, (Ring.inverse (1 - τ • matrixToCLMAlgEquiv A)) x ∈ S) := by
    refine exists_congr fun τ₀ ↦ and_congr_right fun _ ↦ forall₂_congr fun τ _ ↦ ?_
    have hmap : matrixToCLMAlgEquiv (1 - τ • A) = 1 - τ • matrixToCLMAlgEquiv A := by
      simp only [map_sub, map_one, map_smul]
    rw [isUnit_matrix_iff_clm (1 - τ • A), hmap]
    refine and_congr_right fun hu ↦ forall₂_congr fun x _ ↦ ?_
    rw [matrix_inv_mulVec_eq_ringInverse (1 - τ • A)
      ((isUnit_matrix_iff_clm (1 - τ • A)).mpr (hmap ▸ hu)) x, hmap]
  tfae_have 1 ↔ 2 := exp_smul_mulVec_mem_iff_mem_tangentConeAt hS A
  tfae_have 1 ↔ 3 := h1.trans ((htfae.out 1 3).trans h3.symm)
  tfae_finish

/-- Pairwise equivalence between continuous-time matrix invariance and small-step backward-Euler
matrix invariance for a closed convex set `S : Set (n → ℝ)`. -/
theorem exp_smul_mulVec_mem_iff_backwardEuler
    {S : Set (n → ℝ)} (hS : IsClosed S) (hconv : Convex ℝ S) (A : Matrix n n ℝ) :
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ S, NormedSpace.exp (t • A) *ᵥ x ∈ S) ↔
      ∃ τ₀ > (0 : ℝ), ∀ τ ∈ Set.Ioo 0 τ₀,
        IsUnit (1 - τ • A) ∧ ∀ x ∈ S, (1 - τ • A)⁻¹ *ᵥ x ∈ S :=
  (matrix_invariance_tfae hS hconv A).out 1 3

end MatrixSpecialization

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Nontrivial planar witness**: the damped rotation `L (x₀, x₁) = (-x₀ - x₁, x₀ - x₁)` on
`EuclideanSpace ℝ (Fin 2)` is nonzero and leaves the closed unit ball `S = closedBall 0 1`
(a nonempty proper closed convex subset) positively invariant in continuous time, satisfies the
Bouligand tangent-cone condition on `S`, and admits small-step backward-Euler invariance on `S`. -/
theorem exists_nontrivial_linear_invariant_fin_two :
    ∃ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (S : Set (EuclideanSpace ℝ (Fin 2))),
      L ≠ 0 ∧ IsClosed S ∧ Convex ℝ S ∧ S.Nonempty ∧ S ≠ Set.univ ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x ∈ S, NormedSpace.exp (t • L) x ∈ S) ∧
      (∀ x ∈ S, L x ∈ tangentConeAt ℝ≥0 S x) ∧
      (∃ τ₀ > (0 : ℝ), ∀ τ ∈ Set.Ioo 0 τ₀,
        IsUnit (1 - τ • L) ∧ ∀ x ∈ S, (Ring.inverse (1 - τ • L)) x ∈ S) := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun | 0, 0 => (-1 : ℝ) | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => -1
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (e.toContinuousLinearMap.comp A.mulVecLin.toContinuousLinearMap).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hL_apply : ∀ (x : EuclideanSpace ℝ (Fin 2)),
      (L x).ofLp 0 = -x.ofLp 0 - x.ofLp 1 ∧ (L x).ofLp 1 = x.ofLp 0 - x.ofLp 1 := fun x ↦
    ⟨by change (A *ᵥ x.ofLp) 0 = _; simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring,
     by change (A *ᵥ x.ofLp) 1 = _; simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring⟩
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have hx := (hL_apply (e (fun | 0 => (1 : ℝ) | 1 => 0))).1
    rw [h0, zero_apply] at hx; change (0 : ℝ) = -(1 : ℝ) - 0 at hx; norm_num at hx
  have hS_ne_univ : S ≠ Set.univ := fun huniv ↦ by
    have hmem : e (fun _ ↦ (2 : ℝ)) ∈ S := huniv ▸ Set.mem_univ _
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have h2 : (2 : ℝ) ≤ ‖e (fun _ ↦ (2 : ℝ))‖ := by
      simpa [e] using PiLp.norm_apply_le (e (fun _ ↦ (2 : ℝ))) (0 : Fin 2)
    linarith
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪L x, x⟫_ℝ = -‖x‖ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, PiLp.norm_sq_eq_of_L2]
    simp only [dotProduct, Fin.sum_univ_two, star_trivial, Real.norm_eq_abs, sq_abs]
    have ⟨h0, h1⟩ := hL_apply x; rw [h0, h1]; ring
  have hinv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ S, NormedSpace.exp (t • L) x ∈ S := by
    intro t ht x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    set q : ℝ → ℝ := fun s ↦ ⟪NormedSpace.exp (s • L) x, NormedSpace.exp (s • L) x⟫_ℝ
    have hq_deriv : ∀ s : ℝ, HasDerivAt q (2 * ⟪L (NormedSpace.exp (s • L) x),
        NormedSpace.exp (s • L) x⟫_ℝ) s := fun s ↦ by
      have hd := (hasDerivAt_exp_smul_apply L x s).inner ℝ (hasDerivAt_exp_smul_apply L x s)
      convert hd using 1
      rw [real_inner_comm (NormedSpace.exp (s • L) x) (L (NormedSpace.exp (s • L) x))]
      ring
    have hle : q t ≤ q 0 := antitone_of_deriv_nonpos (fun s ↦ (hq_deriv s).differentiableAt)
      (fun s ↦ by
        rw [(hq_deriv s).deriv, hinner]
        nlinarith [sq_nonneg ‖NormedSpace.exp (s • L) x‖])
      ht
    have hqt : q t = ‖NormedSpace.exp (t • L) x‖ ^ 2 := real_inner_self_eq_norm_sq _
    have hq0 : q 0 = ‖x‖ ^ 2 := by
      change ⟪NormedSpace.exp ((0 : ℝ) • L) x, NormedSpace.exp ((0 : ℝ) • L) x⟫_ℝ = ‖x‖ ^ 2
      rw [zero_smul ℝ L, NormedSpace.exp_zero, ContinuousLinearMap.one_apply, real_inner_self_eq_norm_sq]
    rw [hqt, hq0] at hle
    nlinarith [norm_nonneg (NormedSpace.exp (t • L) x), norm_nonneg x]
  exact ⟨L, S, hL_ne, Metric.isClosed_closedBall, convex_closedBall 0 1, ⟨0, by simp [S]⟩,
    hS_ne_univ, hinv,
    (exp_smul_apply_mem_iff_mem_tangentConeAt Metric.isClosed_closedBall L).mp hinv,
    (exp_smul_apply_mem_iff_backwardEuler Metric.isClosed_closedBall (convex_closedBall 0 1) L).mp
      hinv⟩

/-- **Sharpness counterexample (closedness is essential for Nagumo sufficiency)**: on the open
interval `S = Set.Ioo (-1 : ℝ) 1`, the constant vector field `f x = 1` is `0`-Lipschitz and
satisfies `f x ∈ tangentConeAt ℝ≥0 S x` at every `x ∈ S`, yet the trajectory `γ t = t` starts at
`γ 0 = 0 ∈ S` and exits `S` at `t = 1`. -/
theorem nagumo_closedness_sharp :
    ∃ (S : Set ℝ) (f : ℝ → ℝ) (γ : ℝ → ℝ),
      ¬ IsClosed S ∧ LipschitzWith 0 f ∧
      (∀ x ∈ S, f x ∈ tangentConeAt ℝ≥0 S x) ∧
      γ 0 ∈ S ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (f (γ t)) t) ∧
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S := by
  refine ⟨Set.Ioo (-1 : ℝ) 1, fun _ ↦ 1, id, ?_, LipschitzWith.const 1, ?_,
    ⟨by norm_num, by norm_num⟩, fun t _ ↦ hasDerivAt_id t,
    fun h ↦ lt_irrefl (1 : ℝ) (h 1 ⟨zero_le_one, le_rfl⟩).2⟩
  · intro hcl
    have hmem : (1 : ℝ) ∈ closure (Set.Ioo (-1 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]; exact ⟨by norm_num, le_rfl⟩
    exact lt_irrefl (1 : ℝ) (hcl.closure_eq ▸ hmem).2
  · intro x hx
    have hxint : x ∈ interior (Set.Ioo (-1 : ℝ) 1) :=
      (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).interior_eq.symm ▸ hx
    rw [tangentConeAt_eq_univ_of_mem_interior hxint]; trivial

end Witnesses

end ODE
