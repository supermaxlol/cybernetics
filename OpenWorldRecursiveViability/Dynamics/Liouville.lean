/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Liouville for linear flows: `det (exp A) = exp (trace A)` (N2, continuous time)

The flow of the linear ODE `x' = A x` is `Φ_t = exp (t A)`.

* `line_deriv`: `d/dh det (1 + h A) = trace A` at `h = 0` (from `Matrix.det_one_add_smul`).
* `det_differentiable`: `det` is differentiable (a polynomial in the entries).
* `flow_det_deriv0`: `d/dt det (exp (t A)) = trace A` at `t = 0`: the curves `exp (t A)` and
  `1 + t A` have the same value and velocity at `0`, so `det` changes at the same rate along both.
* `flow_det_mul`, `flow_det_deriv`: `D(t) = det (exp (t A))` satisfies `D(s+t) = D(s) D(t)`,
  hence `D' = trace A · D`.
* `det_exp`: **`det (exp A) = exp (trace A)`** (Jacobi–Liouville formula).

Payoff (Liouville's theorem for linear flows, with any additive Haar measure `μ`):
* `flow_volume`: `μ (Φ_t s) = exp (t · trace A) · μ s`.
* `flow_preserves`: trace zero ⇒ every flow map preserves volume.
* `flow_squeezes`: trace negative ⇒ the volume of `Φ_t s` tends to `0` (finite `μ s`).
* `flow_invariant_null`: trace negative ⇒ a finite-volume set carried onto itself by some `Φ_t`,
  `t > 0`, has volume `0`.

Linear flows only; the nonlinear form (`div f`) is not proved. Statements about the model.
-/

namespace OWRV.Liouville

open scoped Matrix Matrix.Norms.Operator
open NormedSpace Matrix Filter Finset Topology MeasureTheory

variable {n : ℕ}

/-- **Rate of `det` along the line `1 + h A`.** -/
theorem line_deriv (A : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun h : ℝ => (1 + h • A).det) A.trace 0 := by
  set q := (det (1 + (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C)).divX.divX
  have e : (fun h : ℝ => (1 + h • A).det) = fun h => 1 + A.trace * h + q.eval h * h ^ 2 :=
    funext fun h => det_one_add_smul h A
  rw [e]
  have := (((hasDerivAt_id (0 : ℝ)).const_mul A.trace).const_add 1).add
    ((q.hasDerivAt 0).mul (hasDerivAt_pow 2 (0 : ℝ)))
  convert this using 1
  · funext h; rfl
  · simp

theorem entry_differentiable (i j : Fin n) :
    Differentiable ℝ (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) :=
  (LinearMap.toContinuousLinearMap
    (Matrix.entryLinearMap ℝ ℝ i j : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ)).differentiable

/-- **`det` is differentiable.** -/
theorem det_differentiable : Differentiable ℝ (fun M : Matrix (Fin n) (Fin n) ℝ => M.det) := by
  have e : (fun M : Matrix (Fin n) (Fin n) ℝ => M.det)
      = fun M => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i :=
    funext fun M => det_apply' M
  rw [e]
  exact Differentiable.fun_sum fun σ _ => fun M =>
    ((HasFDerivAt.finsetProd (u := univ) (g := fun i (M : Matrix (Fin n) (Fin n) ℝ) => M (σ i) i)
      fun i _ => (entry_differentiable _ _ M).hasFDerivAt).differentiableAt).const_mul _

/-- **Rate of `det` along the flow, at `t = 0`.** -/
theorem flow_det_deriv0 (A : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => (exp (t • A)).det) A.trace 0 := by
  have hd := (det_differentiable (n := n) 1).hasFDerivAt
  have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A (0 : ℝ)
  rw [zero_smul, exp_zero, mul_one] at h1
  have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const A).const_add (1 : Matrix (Fin n) (Fin n) ℝ)
  rw [one_smul] at h2
  have c1 := hd.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have c2 := hd.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp)
  have hu : fderiv ℝ (fun M : Matrix (Fin n) (Fin n) ℝ => M.det) 1 A = A.trace :=
    c2.unique (line_deriv A)
  convert c1 using 1
  all_goals first | rfl | exact hu.symm | (rw [hu])

theorem flow_det_mul (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    (exp ((s + t) • A)).det = (exp (s • A)).det * (exp (t • A)).det := by
  rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t),
    det_mul]

/-- **`D' = trace A · D`.** -/
theorem flow_det_deriv (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => (exp (u • A)).det) (A.trace * (exp (t • A)).det) t := by
  have h0 := flow_det_deriv0 A
  have hsub : HasDerivAt (fun u : ℝ => u - t) 1 t := (hasDerivAt_id t).sub_const t
  have hc : HasDerivAt (fun u : ℝ => (exp ((u - t) • A)).det) (A.trace * 1) t :=
    HasDerivAt.comp t (h₂ := fun s : ℝ => (exp (s • A)).det) (by simpa using h0) hsub
  have e : (fun u : ℝ => (exp (u • A)).det)
      = fun u => (exp (t • A)).det * (exp ((u - t) • A)).det := by
    funext u; rw [← flow_det_mul, add_sub_cancel]
  rw [e]
  convert hc.const_mul ((exp (t • A)).det) using 1
  ring

/-- **Jacobi–Liouville formula: `det (exp A) = exp (trace A)`.** -/
theorem det_exp (A : Matrix (Fin n) (Fin n) ℝ) : (exp A).det = Real.exp A.trace := by
  set f : ℝ → ℝ := fun u => (exp (u • A)).det * Real.exp (-(u * A.trace)) with hf
  have hderiv : ∀ u, HasDerivAt f 0 u := by
    intro u
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-(u * A.trace)))
        (Real.exp (-(u * A.trace)) * -(1 * A.trace)) u :=
      (((hasDerivAt_id u).mul_const A.trace).neg).exp
    convert (flow_det_deriv A u).mul h2 using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun u => (hderiv u).differentiableAt)
    (fun u => (hderiv u).deriv) 1 0
  simp only [hf, one_smul, one_mul, zero_smul, exp_zero, det_one, zero_mul, neg_zero,
    Real.exp_zero, mul_one] at hc
  calc (exp A).det = (exp A).det * Real.exp (-A.trace) * Real.exp A.trace := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = Real.exp A.trace := by rw [hc, one_mul]

/-- **Liouville: the flow scales volume by `exp (t · trace A)`.** -/
theorem flow_volume (μ : Measure (Fin n → ℝ)) [μ.IsAddHaarMeasure] (A : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (s : Set (Fin n → ℝ)) :
    μ (Matrix.toLin' (exp (t • A)) '' s) = ENNReal.ofReal (Real.exp (t * A.trace)) * μ s := by
  rw [Measure.addHaar_image_linearMap, LinearMap.det_toLin', det_exp, trace_smul, smul_eq_mul,
    abs_of_pos (Real.exp_pos _)]

/-- **Trace zero: volume is preserved.** -/
theorem flow_preserves (μ : Measure (Fin n → ℝ)) [μ.IsAddHaarMeasure]
    {A : Matrix (Fin n) (Fin n) ℝ} (htr : A.trace = 0) (t : ℝ) (s : Set (Fin n → ℝ)) :
    μ (Matrix.toLin' (exp (t • A)) '' s) = μ s := by
  rw [flow_volume, htr, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]

/-- **Negative trace: volume is squeezed to zero.** -/
theorem flow_squeezes (μ : Measure (Fin n → ℝ)) [μ.IsAddHaarMeasure]
    {A : Matrix (Fin n) (Fin n) ℝ} (htr : A.trace < 0) {s : Set (Fin n → ℝ)} (hfin : μ s ≠ ⊤) :
    Tendsto (fun t : ℝ => μ (Matrix.toLin' (exp (t • A)) '' s)) atTop (𝓝 0) := by
  simp only [flow_volume]
  have h1 : Tendsto (fun t : ℝ => Real.exp (t * A.trace)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg htr)
  have h2 : Tendsto (fun t : ℝ => ENNReal.ofReal (Real.exp (t * A.trace))) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_ofReal h1)
  simpa using ENNReal.Tendsto.mul_const h2 (Or.inr hfin)

/-- **Negative trace: an invariant finite-volume set is null.** -/
theorem flow_invariant_null (μ : Measure (Fin n → ℝ)) [μ.IsAddHaarMeasure]
    {A : Matrix (Fin n) (Fin n) ℝ} (htr : A.trace < 0) {t : ℝ} (ht : 0 < t)
    {s : Set (Fin n → ℝ)} (hfin : μ s ≠ ⊤) (hinv : Matrix.toLin' (exp (t • A)) '' s = s) :
    μ s = 0 := by
  have h := flow_volume μ A t s
  rw [hinv] at h
  by_contra h0
  have hlt : ENNReal.ofReal (Real.exp (t * A.trace)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2
      (Real.exp_lt_one_iff.2 (mul_neg_of_pos_of_neg ht htr))
  have : ENNReal.ofReal (Real.exp (t * A.trace)) * μ s < 1 * μ s :=
    (ENNReal.mul_lt_mul_iff_left h0 hfin).2 hlt
  rw [one_mul, ← h] at this
  exact lt_irrefl _ this

end OWRV.Liouville
