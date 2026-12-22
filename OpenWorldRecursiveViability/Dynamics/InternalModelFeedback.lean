/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Dynamics.ControllerModel

/-!
# Closed-loop Francis–Wonham internal model principle and structural stability

Closes the internal-model item in Open Question 7 (`README.md`). `InternalModel` proved exact
open-loop tracking and `ControllerModel` assumed the controller output itself converged to
`a ^ n * u₀`. This file closes the feedback loop with a finite-dimensional linear plant and proves
both necessity (under asymptotic error vanishing `eₙ → 0` alone, with no assumption on plant
stability or control convergence) and constructive robust sufficiency:

* **`shift_mul`**: shift operators compose as polynomial multiplication,
  `shift (p * q) s = shift p (shift q s)`.
* **`plant_iter`** & **`plant_shift_eq`**: eliminating the plant state via its minimal polynomial
  `qp = minpoly 𝕜 Ap` yields the exact input-output polynomial relation
    `shift qp (Cp ∘ x) = shift (plantNum qp Ap Cp Bp) u + shift (plantNum qp Ap Cp Ep) d`.
* **`closed_loop_internal_model`** (Francis–Wonham necessity, general plant + error feedback):
  if the closed-loop error `eₙ = Cp (xₙ) - aⁿ d₀` vanishes (`eₙ → 0`) for a non-decaying mode
  `1 ≤ ‖a‖`, `d₀ ≠ 0`, and the uncontrolled plant does not already match mode `a`
  (`qp.eval a ≠ (plantNum qp Ap Cp Ep).eval a`), then `a` is an eigenvalue of the controller `Ac`.
* **`closed_loop_output_disturbance`**: when `Ep = 0` (reference tracking / output disturbance),
  the non-degeneracy condition is simply `¬ Module.End.HasEigenvalue Ap a`.
* **`feedback_deadbeat_tracking`**: constructive 1D internal-model controller (`z_{n+1} = a z_n + kI e_n`,
  `u_n = z_n + kP e_n`) achieving exact deadbeat tracking `eₙ = 0` for all `n ≥ 2` for any scalar
  plant `x_{n+1} = α x_n + β u_n` (`β ≠ 0`) and any disturbance `d_{n+1} = a d_n`.
* **`feedback_robust_tracking`** (structural stability): keeping the exact same internal-model
  controller while perturbing the plant `(α, β) ↦ (α', β')` preserves geometric asymptotic tracking
  `eₙ → 0` across an explicit open neighborhood of `(α, β)` (because the nominal 2-step error matrix
  is `0`, so the perturbed 2-step matrix stays a contraction).

Statements about discrete-time linear feedback models only.
-/

namespace OWRV.InternalModelFeedback

open Polynomial Filter Topology Finset OWRV.ShiftAnnihilator OWRV.ControllerModel

/-! ### Algebraic properties of polynomial shift operators -/

section ShiftAlg

variable {K : Type*} [Field K]

theorem shift_eq_sum_of_ge {q : K[X]} {N : ℕ} (hN : q.natDegree ≤ N) (s : ℕ → K) (n : ℕ) :
    shift q s n = ∑ i ∈ range (N + 1), q.coeff i * s (n + i) := by
  unfold shift
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
  have hgt : q.natDegree < i := by
    rw [Finset.mem_range] at hi; omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]

theorem shift_zero (s : ℕ → K) (n : ℕ) : shift (0 : K[X]) s n = 0 := by
  simp [shift]

theorem shift_add (p q : K[X]) (s : ℕ → K) (n : ℕ) :
    shift (p + q) s n = shift p s n + shift q s n := by
  set N := max p.natDegree q.natDegree
  have h1 : (p + q).natDegree ≤ N := Polynomial.natDegree_add_le p q
  rw [shift_eq_sum_of_ge h1, shift_eq_sum_of_ge (le_max_left _ _),
    shift_eq_sum_of_ge (le_max_right _ _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_add, add_mul]

theorem shift_finset_sum {ι : Type*} (t : Finset ι) (f : ι → K[X]) (s : ℕ → K) (n : ℕ) :
    shift (∑ i ∈ t, f i) s n = ∑ i ∈ t, shift (f i) s n := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [shift_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, shift_add, ih, Finset.sum_insert ha]

theorem shift_monomial (j : ℕ) (c : K) (s : ℕ → K) (n : ℕ) :
    shift (Polynomial.monomial j c) s n = c * s (n + j) := by
  rw [shift_eq_sum_of_ge (Polynomial.natDegree_monomial_le c)]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp only [Polynomial.coeff_monomial, hij.symm, ↓reduceIte, zero_mul]
  · intro hj
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hj

theorem shift_mul (p q : K[X]) (s : ℕ → K) (n : ℕ) :
    shift (p * q) s n = shift p (shift q s) n := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h1 h2 =>
    rw [add_mul, shift_add, shift_add, h1, h2]
  | monomial j c =>
    have hmq : Polynomial.monomial j c * q =
        ∑ i ∈ range (q.natDegree + 1), Polynomial.monomial (j + i) (c * q.coeff i) := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow q]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.monomial_mul_monomial]
    rw [hmq, shift_finset_sum, shift_monomial]
    conv_rhs => unfold shift
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [shift_monomial, add_assoc]
    ring

end ShiftAlg

/-! ### Plant polynomial elimination and closed-loop Francis–Wonham necessity -/

section ClosedLoop

variable {𝕜 X Z : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [FiniteDimensional 𝕜 Z]

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 X] in
/-- Forced state expansion of `x (n + 1) = Ap (x n) + u n • Bp + d n • Ep`. -/
theorem plant_iter {Ap : X →ₗ[𝕜] X} {Bp Ep : X} {x : ℕ → X} {u d : ℕ → 𝕜}
    (hx : ∀ n, x (n + 1) = Ap (x n) + u n • Bp + d n • Ep) (n : ℕ) :
    ∀ i : ℕ, x (n + i) = (Ap ^ i) (x n) +
      (∑ j ∈ range i, u (n + j) • (Ap ^ (i - 1 - j)) Bp) +
      (∑ j ∈ range i, d (n + j) • (Ap ^ (i - 1 - j)) Ep) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← add_assoc, hx, ih]
    simp only [map_add, map_sum, LinearMap.map_smul]
    have hAp : Ap ((Ap ^ i) (x n)) = (Ap ^ (i + 1)) (x n) := by
      rw [pow_succ', Module.End.mul_apply]
    have hsumB : (∑ j ∈ range i, u (n + j) • Ap ((Ap ^ (i - 1 - j)) Bp)) + u (n + i) • Bp =
        ∑ j ∈ range (i + 1), u (n + j) • (Ap ^ (i + 1 - 1 - j)) Bp := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j < i := Finset.mem_range.mp hj
        have hexp : i + 1 - 1 - j = (i - 1 - j) + 1 := by omega
        rw [hexp, pow_succ', Module.End.mul_apply]
      · simp
    have hsumE : (∑ j ∈ range i, d (n + j) • Ap ((Ap ^ (i - 1 - j)) Ep)) + d (n + i) • Ep =
        ∑ j ∈ range (i + 1), d (n + j) • (Ap ^ (i + 1 - 1 - j)) Ep := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j < i := Finset.mem_range.mp hj
        have hexp : i + 1 - 1 - j = (i - 1 - j) + 1 := by omega
        rw [hexp, pow_succ', Module.End.mul_apply]
      · simp
    rw [hAp, ← hsumB, ← hsumE]
    abel

/-- Numerator polynomial associating an input channel `B` to plant readout `Cp` via `q`. -/
noncomputable def plantNum (q : 𝕜[X]) (Ap : X →ₗ[𝕜] X) (Cp : X →ₗ[𝕜] 𝕜) (B : X) : 𝕜[X] :=
  ∑ i ∈ range (q.natDegree + 1),
    ∑ j ∈ range i, Polynomial.monomial j (q.coeff i * Cp ((Ap ^ (i - 1 - j)) B))

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 X] in
theorem plantNum_zero (q : 𝕜[X]) (Ap : X →ₗ[𝕜] X) (Cp : X →ₗ[𝕜] 𝕜) :
    plantNum q Ap Cp 0 = 0 := by
  unfold plantNum
  simp

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 X] in
theorem shift_plantNum (q : 𝕜[X]) (Ap : X →ₗ[𝕜] X) (Cp : X →ₗ[𝕜] 𝕜) (B : X)
    (s : ℕ → 𝕜) (n : ℕ) :
    shift (plantNum q Ap Cp B) s n =
      ∑ i ∈ range (q.natDegree + 1),
        q.coeff i * ∑ j ∈ range i, s (n + j) * Cp ((Ap ^ (i - 1 - j)) B) := by
  unfold plantNum
  rw [shift_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [shift_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [shift_monomial]
  ring

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 X] in
/-- Eliminating the plant state `x` via its minimal polynomial `qp = minpoly 𝕜 Ap`. -/
theorem plant_shift_eq {Ap : X →ₗ[𝕜] X} {Bp Ep : X} {Cp : X →ₗ[𝕜] 𝕜}
    {x : ℕ → X} {u d : ℕ → 𝕜}
    (hx : ∀ n, x (n + 1) = Ap (x n) + u n • Bp + d n • Ep) (n : ℕ) :
    shift (minpoly 𝕜 Ap) (fun m => Cp (x m)) n =
      shift (plantNum (minpoly 𝕜 Ap) Ap Cp Bp) u n +
        shift (plantNum (minpoly 𝕜 Ap) Ap Cp Ep) d n := by
  set qp := minpoly 𝕜 Ap
  have hkill : ∑ i ∈ range (qp.natDegree + 1), qp.coeff i * Cp ((Ap ^ i) (x n)) = 0 := by
    have := shift_kills (minpoly.aeval 𝕜 Ap) Cp (x n) 0
    simpa [shift, qp] using this
  rw [shift_plantNum, shift_plantNum, ← Finset.sum_add_distrib]
  unfold shift
  have hsplit : ∀ i ∈ range (qp.natDegree + 1),
      qp.coeff i * Cp (x (n + i)) =
        qp.coeff i * Cp ((Ap ^ i) (x n)) +
          (qp.coeff i * ∑ j ∈ range i, u (n + j) * Cp ((Ap ^ (i - 1 - j)) Bp) +
            qp.coeff i * ∑ j ∈ range i, d (n + j) * Cp ((Ap ^ (i - 1 - j)) Ep)) := by
    intro i _
    rw [plant_iter hx n i, map_add, map_add, map_sum, map_sum]
    simp only [LinearMap.map_smul, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hkill, zero_add]

/-- **Closed-loop Francis–Wonham internal model theorem.**
Suppose a finite-dimensional linear plant `(Ap, Bp, Ep, Cp)` and error-driven controller
`(Ac, Bc, Cc)` operate in feedback with disturbance `dₙ = aⁿ d₀` (`1 ≤ ‖a‖`, `d₀ ≠ 0`) and
vanishing tracking error `eₙ = Cp (xₙ) - dₙ → 0`. If the uncontrolled plant does not already
reproduce mode `a` (`(minpoly 𝕜 Ap).eval a ≠ (plantNum (minpoly 𝕜 Ap) Ap Cp Ep).eval a`), then
`a` is an eigenvalue of the controller `Ac`. -/
theorem closed_loop_internal_model
    {Ap : X →ₗ[𝕜] X} {Bp Ep : X} {Cp : X →ₗ[𝕜] 𝕜}
    {Ac : Z →ₗ[𝕜] Z} {Bc : Z} {Cc : Z →ₗ[𝕜] 𝕜}
    {x : ℕ → X} {z : ℕ → Z} {e : ℕ → 𝕜} {a d₀ : 𝕜}
    (hx : ∀ n, x (n + 1) = Ap (x n) + Cc (z n) • Bp + (a ^ n * d₀) • Ep)
    (hz : ∀ n, z (n + 1) = Ac (z n) + e n • Bc)
    (he_eq : ∀ n, e n = Cp (x n) - a ^ n * d₀)
    (he_lim : Tendsto e atTop (𝓝 0))
    (ha : 1 ≤ ‖a‖) (hd₀ : d₀ ≠ 0)
    (hnondeg : (minpoly 𝕜 Ap).eval a ≠ (plantNum (minpoly 𝕜 Ap) Ap Cp Ep).eval a) :
    Module.End.HasEigenvalue Ac a := by
  rw [Module.End.hasEigenvalue_iff_isRoot]
  set qp := minpoly 𝕜 Ap
  set qc := minpoly 𝕜 Ac
  set rB := plantNum qp Ap Cp Bp
  set rE := plantNum qp Ap Cp Ep
  set u : ℕ → 𝕜 := fun n => Cc (z n)
  set d : ℕ → 𝕜 := fun n => a ^ n * d₀
  -- Step 1: controller's minimal polynomial annihilates u asymptotically (from driven_null)
  have hCc := LinearMap.continuous_of_finiteDimensional Cc
  have hsplit_u : ∀ n, shift qc u n =
      ∑ i ∈ range (qc.natDegree + 1), qc.coeff i * Cc (z (n + i) - (Ac ^ i) (z n)) := by
    intro n
    have h0 : ∑ i ∈ range (qc.natDegree + 1), qc.coeff i * Cc ((Ac ^ i) (z n)) = 0 := by
      have := shift_kills (minpoly.aeval 𝕜 Ac) Cc (z n) 0
      simpa [shift, qc] using this
    simp only [shift, u, map_sub, mul_sub, sum_sub_distrib, h0, sub_zero]
  have hu_null : Tendsto (shift qc u) atTop (𝓝 0) := by
    rw [show shift qc u = _ from funext hsplit_u]
    have : Tendsto (fun n => ∑ i ∈ range (qc.natDegree + 1),
        qc.coeff i * Cc (z (n + i) - (Ac ^ i) (z n))) atTop
        (𝓝 (∑ i ∈ range (qc.natDegree + 1), qc.coeff i * 0)) :=
      tendsto_finsetSum _ fun i _ =>
        (by have := (hCc.tendsto 0).comp (driven_null hz he_lim i)
            rw [map_zero] at this; exact this :
          Tendsto (fun n => Cc (z (n + i) - (Ac ^ i) (z n))) atTop (𝓝 0)).const_mul _
    simpa using this
  -- Step 2: plant polynomial elimination expresses shift (qp - rE) d in terms of u and e
  have hrel : ∀ n, shift (qp - rE) d n = shift rB u n - shift qp e n := by
    intro n
    have hy : (fun m => Cp (x m)) = (fun m => d m + e m) := funext fun m => by
      have := he_eq m; dsimp only [d]; linear_combination -this
    have hp := plant_shift_eq (Cp := Cp) hx n
    rw [hy] at hp
    have hadd : shift qp (fun m => d m + e m) n = shift qp d n + shift qp e n := by
      simp only [shift, mul_add, sum_add_distrib]
    rw [hadd] at hp
    change shift qp d n + shift qp e n = shift rB u n + shift rE d n at hp
    have hsub : shift (qp - rE) d n = shift qp d n - shift rE d n := by
      have : qp - rE = qp + (-rE) := sub_eq_add_neg qp rE
      rw [this, shift_add]
      have hneg : shift (-rE) d n = -shift rE d n := by
        have h0 := shift_add rE (-rE) d n
        rw [add_neg_cancel, shift_zero] at h0
        linear_combination -h0
      rw [hneg]; ring
    rw [hsub]
    linear_combination hp
  -- Step 3: apply shift qc to both sides; RHS vanishes by commutativity of shift
  have hgeom : Tendsto (fun n => a ^ n * ((qc * (qp - rE)).eval a * d₀)) atTop (𝓝 0) := by
    have heq : ∀ n, a ^ n * ((qc * (qp - rE)).eval a * d₀) =
        shift rB (shift qc u) n - shift qc (shift qp e) n := by
      intro n
      rw [← shift_geom (qc * (qp - rE)) a d₀ n, shift_mul]
      change shift qc (shift (qp - rE) d) n = _
      rw [show shift (qp - rE) d = fun m => shift rB u m - shift qp e m from funext hrel]
      rw [shift_sub, ← shift_mul qc rB u n, mul_comm qc rB, shift_mul rB qc u n]
    simp_rw [heq]
    have h1 : Tendsto (shift rB (shift qc u)) atTop (𝓝 0) := shift_null rB hu_null
    have h2 : Tendsto (shift qc (shift qp e)) atTop (𝓝 0) := shift_null qc (shift_null qp he_lim)
    simpa using h1.sub h2
  have hprod0 : (qc * (qp - rE)).eval a * d₀ = 0 := geom_null ha hgeom
  have hpoly0 : qc.eval a * (qp.eval a - rE.eval a) = 0 := by
    have := (mul_eq_zero.mp hprod0).resolve_right hd₀
    simpa [Polynomial.eval_mul, Polynomial.eval_sub] using this
  exact (mul_eq_zero.mp hpoly0).resolve_right (sub_ne_zero.mpr hnondeg)

/-- **Closed-loop reference tracking / pure output disturbance (`Ep = 0`):** if `a` is not already
an eigenvalue of the plant `Ap`, asymptotic tracking forces `a` to be an eigenvalue of `Ac`. -/
theorem closed_loop_output_disturbance
    {Ap : X →ₗ[𝕜] X} {Bp : X} {Cp : X →ₗ[𝕜] 𝕜}
    {Ac : Z →ₗ[𝕜] Z} {Bc : Z} {Cc : Z →ₗ[𝕜] 𝕜}
    {x : ℕ → X} {z : ℕ → Z} {e : ℕ → 𝕜} {a d₀ : 𝕜}
    (hx : ∀ n, x (n + 1) = Ap (x n) + Cc (z n) • Bp)
    (hz : ∀ n, z (n + 1) = Ac (z n) + e n • Bc)
    (he_eq : ∀ n, e n = Cp (x n) - a ^ n * d₀)
    (he_lim : Tendsto e atTop (𝓝 0))
    (ha : 1 ≤ ‖a‖) (hd₀ : d₀ ≠ 0)
    (hnot_plant : ¬ Module.End.HasEigenvalue Ap a) :
    Module.End.HasEigenvalue Ac a := by
  have hx' : ∀ n, x (n + 1) = Ap (x n) + Cc (z n) • Bp + (a ^ n * d₀) • (0 : X) := fun n => by
    simp [hx n]
  have hnondeg : (minpoly 𝕜 Ap).eval a ≠ (plantNum (minpoly 𝕜 Ap) Ap Cp 0).eval a := by
    rw [plantNum_zero, Polynomial.eval_zero]
    intro hroot
    exact hnot_plant ((Module.End.hasEigenvalue_iff_isRoot).mpr hroot)
  exact closed_loop_internal_model hx' hz he_eq he_lim ha hd₀ hnondeg

end ClosedLoop

/-! ### Constructive closed-loop sufficiency and structural stability -/

section FeedbackDesign

/-- Closed-loop scalar plant `x_{n+1} = α x_n + β u_n` with 1D internal-model controller
`z_{n+1} = a z_n + kI e_n`, `u_n = z_n + kP e_n`, tracking `d_n = a^n d₀`. -/
def clState (α β a kP kI d₀ x₀ z₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀, z₀)
  | n + 1 =>
      let st := clState α β a kP kI d₀ x₀ z₀ n
      let e := st.1 - a ^ n * d₀
      let u := st.2 + kP * e
      (α * st.1 + β * u, a * st.2 + kI * e)

def clErr (α β a kP kI d₀ x₀ z₀ : ℝ) (n : ℕ) : ℝ :=
  (clState α β a kP kI d₀ x₀ z₀ n).1 - a ^ n * d₀

/-- Disturbance-free error coordinates `(e_n, w_n)` where `w_n = z_n + ((α - a)/β) d_n`. -/
noncomputable def clDev (α β a kP kI d₀ x₀ z₀ : ℝ) (n : ℕ) : ℝ :=
  (clState α β a kP kI d₀ x₀ z₀ n).2 + (α - a) / β * (a ^ n * d₀)

/-- Exact disturbance cancellation in `(e_n, w_n)` coordinates for ANY plant `(α, β)` with `β ≠ 0`
as long as the controller contains the disturbance generator `a`. -/
theorem cl_error_system {α β a kP kI d₀ x₀ z₀ : ℝ} (hβ : β ≠ 0) (n : ℕ) :
    clErr α β a kP kI d₀ x₀ z₀ (n + 1) =
      (α + β * kP) * clErr α β a kP kI d₀ x₀ z₀ n + β * clDev α β a kP kI d₀ x₀ z₀ n ∧
    clDev α β a kP kI d₀ x₀ z₀ (n + 1) =
      kI * clErr α β a kP kI d₀ x₀ z₀ n + a * clDev α β a kP kI d₀ x₀ z₀ n := by
  simp only [clErr, clDev]
  rw [clState]
  dsimp only
  constructor
  · field_simp [hβ]; ring
  · field_simp [hβ]; ring

/-- **Constructive sufficiency (exact deadbeat tracking):** for any plant `x_{n+1} = α x_n + β u_n`
(`β ≠ 0`) and any disturbance `d_n = a^n d₀`, choosing `kP = -(α + a) / β` and `kI = -a^2 / β`
drives the closed-loop tracking error to `0` in 2 steps from every initial state `(x₀, z₀)`. -/
theorem feedback_deadbeat_tracking {α β a d₀ x₀ z₀ : ℝ} (hβ : β ≠ 0) :
    (∀ n, 2 ≤ n → clErr α β a (-(α + a) / β) (-(a ^ 2) / β) d₀ x₀ z₀ n = 0) ∧
    Tendsto (clErr α β a (-(α + a) / β) (-(a ^ 2) / β) d₀ x₀ z₀) atTop (𝓝 0) := by
  set kP := -(α + a) / β
  set kI := -(a ^ 2) / β
  have htwo : ∀ n, clErr α β a kP kI d₀ x₀ z₀ (n + 2) = 0 := by
    intro n
    have h1 := cl_error_system (α := α) (β := β) (a := a) (kP := kP) (kI := kI)
      (d₀ := d₀) (x₀ := x₀) (z₀ := z₀) hβ (n + 1)
    have h0 := cl_error_system (α := α) (β := β) (a := a) (kP := kP) (kI := kI)
      (d₀ := d₀) (x₀ := x₀) (z₀ := z₀) hβ n
    rw [h1.1, h0.1, h0.2]
    unfold kP kI
    field_simp [hβ]
    ring
  have hge2 : ∀ n, 2 ≤ n → clErr α β a kP kI d₀ x₀ z₀ n = 0 := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact htwo m
  refine ⟨hge2, ?_⟩
  refine tendsto_atTop_of_eventually_const (i₀ := 2) fun n hn => hge2 n hn

/-- **Structural stability of the internal-model controller (Francis–Wonham robustness):**
For any nominal plant `(α, β)` (`β ≠ 0`) and disturbance generator `a`, the deadbeat internal-model
controller `(kP, kI) = (-(α+a)/β, -a²/β)` preserves geometric asymptotic tracking `eₙ → 0` for
EVERY perturbed plant `(α', β')` whose 2-step closed-loop error matrix has max row sum `≤ 1/2`
(a nonempty open neighborhood of `(α, β)` where the nominal 2-step matrix is identically `0`). -/
theorem feedback_robust_tracking {α' β' a kP kI d₀ x₀ z₀ r : ℝ} (hβ' : β' ≠ 0)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hrow1 : |(α' + β' * kP) ^ 2 + β' * kI| + |(α' + β' * kP + a) * β'| ≤ r)
    (hrow2 : |(α' + β' * kP + a) * kI| + |kI * β' + a ^ 2| ≤ r) :
    Tendsto (clErr α' β' a kP kI d₀ x₀ z₀) atTop (𝓝 0) := by
  set e := clErr α' β' a kP kI d₀ x₀ z₀
  set w := clDev α' β' a kP kI d₀ x₀ z₀
  set c := α' + β' * kP
  have h2step : ∀ n, max |e (n + 2)| |w (n + 2)| ≤ r * max |e n| |w n| := by
    intro n
    have h1 := cl_error_system (α := α') (β := β') (a := a) (kP := kP) (kI := kI)
      (d₀ := d₀) (x₀ := x₀) (z₀ := z₀) hβ' (n + 1)
    have h0 := cl_error_system (α := α') (β := β') (a := a) (kP := kP) (kI := kI)
      (d₀ := d₀) (x₀ := x₀) (z₀ := z₀) hβ' n
    have he2 : e (n + 2) = (c ^ 2 + β' * kI) * e n + ((c + a) * β') * w n := by
      change clErr α' β' a kP kI d₀ x₀ z₀ (n + 1 + 1) = _
      rw [h1.1, h0.1, h0.2]; unfold c e w; ring
    have hw2 : w (n + 2) = ((c + a) * kI) * e n + (kI * β' + a ^ 2) * w n := by
      change clDev α' β' a kP kI d₀ x₀ z₀ (n + 1 + 1) = _
      rw [h1.2, h0.1, h0.2]; unfold c e w; ring
    set M := max |e n| |w n|
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
    have heM : |e n| ≤ M := le_max_left _ _
    have hwM : |w n| ≤ M := le_max_right _ _
    refine max_le ?_ ?_
    · calc |e (n + 2)| = |(c ^ 2 + β' * kI) * e n + ((c + a) * β') * w n| := by rw [he2]
        _ ≤ |(c ^ 2 + β' * kI) * e n| + |((c + a) * β') * w n| := abs_add_le _ _
        _ = |c ^ 2 + β' * kI| * |e n| + |(c + a) * β'| * |w n| := by
              rw [abs_mul (c ^ 2 + β' * kI) (e n), abs_mul ((c + a) * β') (w n)]
        _ ≤ |c ^ 2 + β' * kI| * M + |(c + a) * β'| * M := by
              gcongr
        _ = (|c ^ 2 + β' * kI| + |(c + a) * β'|) * M := by ring
        _ ≤ r * M := mul_le_mul_of_nonneg_right hrow1 hM0
    · calc |w (n + 2)| = |((c + a) * kI) * e n + (kI * β' + a ^ 2) * w n| := by rw [hw2]
        _ ≤ |((c + a) * kI) * e n| + |(kI * β' + a ^ 2) * w n| := abs_add_le _ _
        _ = |(c + a) * kI| * |e n| + |kI * β' + a ^ 2| * |w n| := by
              rw [abs_mul ((c + a) * kI) (e n), abs_mul (kI * β' + a ^ 2) (w n)]
        _ ≤ |(c + a) * kI| * M + |kI * β' + a ^ 2| * M := by
              gcongr
        _ = (|(c + a) * kI| + |kI * β' + a ^ 2|) * M := by ring
        _ ≤ r * M := mul_le_mul_of_nonneg_right hrow2 hM0
  set C := max (max |e 0| |w 0|) (max |e 1| |w 1|)
  have hC0 : 0 ≤ C := le_trans (le_trans (abs_nonneg _) (le_max_left _ _)) (le_max_left _ _)
  have hbound : ∀ m, max |e (2 * m)| |w (2 * m)| ≤ r ^ m * C ∧
      max |e (2 * m + 1)| |w (2 * m + 1)| ≤ r ^ m * C := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.mul_zero, zero_add, pow_zero, one_mul]
      exact ⟨le_max_left _ _, le_max_right _ _⟩
    | succ m ih =>
      constructor
      · calc max |e (2 * (m + 1))| |w (2 * (m + 1))|
            = max |e (2 * m + 2)| |w (2 * m + 2)| := by ring_nf
          _ ≤ r * max |e (2 * m)| |w (2 * m)| := h2step (2 * m)
          _ ≤ r * (r ^ m * C) := mul_le_mul_of_nonneg_left ih.1 hr0
          _ = r ^ (m + 1) * C := by rw [pow_succ']; ring
      · calc max |e (2 * (m + 1) + 1)| |w (2 * (m + 1) + 1)|
            = max |e ((2 * m + 1) + 2)| |w ((2 * m + 1) + 2)| := by ring_nf
          _ ≤ r * max |e (2 * m + 1)| |w (2 * m + 1)| := h2step (2 * m + 1)
          _ ≤ r * (r ^ m * C) := mul_le_mul_of_nonneg_left ih.2 hr0
          _ = r ^ (m + 1) * C := by rw [pow_succ']; ring
  have hlim_abs : Tendsto (fun n => |e n|) atTop (𝓝 0) := by
    have hupper : ∀ n, |e n| ≤ r ^ (n / 2) * C := fun n => by
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hdiv : n / 2 = m := by omega
        have hn : n = 2 * m := by omega
        rw [hdiv, hn]
        exact (le_max_left _ _).trans (hbound m).1
      · have hdiv : n / 2 = m := by omega
        rw [hdiv, hm]
        exact (le_max_left _ _).trans (hbound m).2
    have hdiv_top : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
      Filter.tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨2 * b, fun n hn => by omega⟩
    have hrpow : Tendsto (fun n : ℕ => r ^ (n / 2) * C) atTop (𝓝 (0 * C)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp hdiv_top).mul_const C
    rw [zero_mul] at hrpow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow
      (Filter.Eventually.of_forall fun n => abs_nonneg (e n))
      (Filter.Eventually.of_forall hupper)
  exact squeeze_zero_norm (fun n => by simp [Real.norm_eq_abs]) hlim_abs

end FeedbackDesign

end OWRV.InternalModelFeedback
