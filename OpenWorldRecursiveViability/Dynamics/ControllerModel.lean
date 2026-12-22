/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Dynamics.ShiftAnnihilator

/-!
# The internal model sits in the controller (D3, Francis–Wonham, error-driven form)

A finite-dimensional linear controller is driven only by the tracking error `eₙ`:

  `zₙ₊₁ = A_c zₙ + eₙ • b`,   control output `uₙ = C_c zₙ`.

* `driven_null`: if `eₙ → 0`, then for every fixed `i` the part of `zₙ₊ᵢ` not explained by
  `A_cⁱ zₙ` vanishes as `n → ∞`.
* `controller_internal_model`: if the error vanishes (`eₙ → 0`) and the control output must
  asymptotically supply a non-decaying mode (`uₙ − aⁿ u₀ → 0`, `|a| ≥ 1`, `u₀ ≠ 0`), then `a`
  is an eigenvalue of the controller's own map `A_c`.

The hypothesis `u₀ ≠ 0` says the controller's output has to carry the mode: this is the case
whenever the plant alone does not reject the disturbance. Given that, the copy of the
disturbance generator must sit in the controller, whatever the plant. Nothing is assumed about
closed-loop stability. Discrete time, linear, scalar error and output. A statement about the
model.
-/

namespace OWRV.ControllerModel

open Polynomial Filter Topology Finset OWRV.ShiftAnnihilator

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/-- **The error-driven part of the controller state vanishes.** -/
theorem driven_null {Ac : V →ₗ[𝕜] V} {b : V} {z : ℕ → V} {e : ℕ → 𝕜}
    (hz : ∀ n, z (n + 1) = Ac (z n) + e n • b) (he : Tendsto e atTop (𝓝 0)) (i : ℕ) :
    Tendsto (fun n => z (n + i) - (Ac ^ i) (z n)) atTop (𝓝 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e1 : ∀ n, z (n + (i + 1)) - (Ac ^ (i + 1)) (z n)
        = Ac (z (n + i) - (Ac ^ i) (z n)) + e (n + i) • b := by
      intro n
      rw [← add_assoc, hz, pow_succ', Module.End.mul_apply, map_sub]
      abel
    simp_rw [e1]
    have h1 : Tendsto (fun n => Ac (z (n + i) - (Ac ^ i) (z n))) atTop (𝓝 0) := by
      have := ((LinearMap.continuous_of_finiteDimensional Ac).tendsto 0).comp ih
      rw [map_zero] at this; exact this
    have h2 : Tendsto (fun n => e (n + i) • b) atTop (𝓝 0) := by
      simpa using (he.comp (tendsto_add_atTop_nat i)).smul_const b
    simpa using h1.add h2

/-- **Francis–Wonham, error-driven form: the controller carries the mode.** -/
theorem controller_internal_model {Ac : V →ₗ[𝕜] V} {b : V} {Cc : V →ₗ[𝕜] 𝕜} {z : ℕ → V}
    {e : ℕ → 𝕜} (hz : ∀ n, z (n + 1) = Ac (z n) + e n • b) (he : Tendsto e atTop (𝓝 0))
    {a u₀ : 𝕜} (ha : 1 ≤ ‖a‖) (hu₀ : u₀ ≠ 0)
    (hu : Tendsto (fun n => Cc (z n) - a ^ n * u₀) atTop (𝓝 0)) :
    Module.End.HasEigenvalue Ac a := by
  rw [Module.End.hasEigenvalue_iff_isRoot]
  set q := minpoly 𝕜 Ac
  have hCc := LinearMap.continuous_of_finiteDimensional Cc
  -- the shifted output is a vanishing combination of the driven parts
  have hsplit : ∀ n, shift q (fun m => Cc (z m)) n
      = ∑ i ∈ range (q.natDegree + 1), q.coeff i * Cc (z (n + i) - (Ac ^ i) (z n)) := by
    intro n
    have h0 : ∑ i ∈ range (q.natDegree + 1), q.coeff i * Cc ((Ac ^ i) (z n)) = 0 := by
      have := shift_kills (minpoly.aeval 𝕜 Ac) Cc (z n) 0
      simpa [shift] using this
    simp only [shift, map_sub, mul_sub, sum_sub_distrib, h0, sub_zero]
  have hout : Tendsto (shift q (fun m => Cc (z m))) atTop (𝓝 0) := by
    rw [show shift q (fun m => Cc (z m)) = _ from funext hsplit]
    have : Tendsto (fun n => ∑ i ∈ range (q.natDegree + 1),
        q.coeff i * Cc (z (n + i) - (Ac ^ i) (z n))) atTop
        (𝓝 (∑ i ∈ range (q.natDegree + 1), q.coeff i * 0)) :=
      tendsto_finsetSum _ fun i _ =>
        (by have := (hCc.tendsto 0).comp (driven_null hz he i)
            rw [map_zero] at this; exact this :
          Tendsto (fun n => Cc (z (n + i) - (Ac ^ i) (z n))) atTop (𝓝 0)).const_mul _
    simpa using this
  have hdiff := shift_null q hu
  have hgeom : Tendsto (fun n => a ^ n * (q.eval a * u₀)) atTop (𝓝 0) := by
    have e2 : ∀ n, a ^ n * (q.eval a * u₀) = shift q (fun m => Cc (z m)) n
        - shift q (fun m => Cc (z m) - a ^ m * u₀) n := by
      intro n
      rw [shift_sub, ← shift_geom]; ring
    simp_rw [e2]
    simpa using hout.sub hdiff
  exact (mul_eq_zero.mp (geom_null ha hgeom)).resolve_right hu₀

end OWRV.ControllerModel
