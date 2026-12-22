/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Dynamics.InternalModel

/-!
# Shift annihilators and the asymptotic internal model principle (U1 → D3)

A polynomial `q` acts on sequences as a shift operator: `shift q s n = ∑ᵢ qᵢ · s (n + i)`.

* `shift_output`: on the readout `y n = C (fⁿ x₀)` of a linear system it gives the readout of
  `q(f) x₀`. So `shift_kills`: any `q` with `q(f) = 0` (the minimal polynomial) kills every output
  sequence of the system, whatever the initial state.
* `shift_geom`: on a geometric sequence `aⁿ d₀` it multiplies by `q(a)`.
* `shift_null`: it maps sequences tending to `0` to sequences tending to `0` (a finite sum of
  shifted copies).
* `geom_null`: if `|a| ≥ 1` and `aⁿ c → 0` then `c = 0`.

Payoff.
* `asymptotic_internal_model`: if the readout of a linear system tracks the disturbance `aⁿ d₀`
  *asymptotically* (`C (fⁿ x₀) − aⁿ d₀ → 0`) with `|a| ≥ 1` and `d₀ ≠ 0`, then `a` is an eigenvalue
  of `f`. Exact tracking is not needed; the error only has to vanish.
* `asymptotic_family`: distinct non-decaying generators that are all tracked asymptotically number
  at most `dim V`.

A feedback loop of a plant and a controller is itself a linear system on the joint state, so the
results apply to the closed-loop map: the loop must carry the disturbance's mode. Where the mode
sits (in the controller, as Francis and Wonham show under their structural assumptions) is not
proved here. A statement about the model only.
-/

namespace OWRV.ShiftAnnihilator

open Polynomial Filter Topology Finset

section Alg
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The polynomial `q` acting as a shift operator on a sequence. -/
def shift (q : K[X]) (s : ℕ → K) (n : ℕ) : K :=
  ∑ i ∈ range (q.natDegree + 1), q.coeff i * s (n + i)

theorem shift_sub (q : K[X]) (s t : ℕ → K) (n : ℕ) :
    shift q (fun m => s m - t m) n = shift q s n - shift q t n := by
  simp only [shift, mul_sub, sum_sub_distrib]

/-- **On a geometric sequence the shift multiplies by `q(a)`.** -/
theorem shift_geom (q : K[X]) (a d₀ : K) (n : ℕ) :
    shift q (fun m => a ^ m * d₀) n = a ^ n * (q.eval a * d₀) := by
  rw [shift, eval_eq_sum_range, sum_mul, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- **On a system's readout the shift gives the readout of `q(f) x₀`.** -/
theorem shift_output (q : K[X]) (f : V →ₗ[K] V) (C : V →ₗ[K] K) (x₀ : V) (n : ℕ) :
    shift q (fun m => C ((f ^ m) x₀)) n = C ((f ^ n) (aeval f q x₀)) := by
  rw [shift, aeval_eq_sum_range, LinearMap.sum_apply, map_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, map_smul, map_smul, smul_eq_mul, pow_add, Module.End.mul_apply]

/-- **The minimal polynomial kills every output sequence.** -/
theorem shift_kills {q : K[X]} {f : V →ₗ[K] V} (hq : aeval f q = 0) (C : V →ₗ[K] K) (x₀ : V)
    (n : ℕ) : shift q (fun m => C ((f ^ m) x₀)) n = 0 := by
  rw [shift_output, hq, LinearMap.zero_apply, map_zero, map_zero]

end Alg

section Norm
variable {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]

/-- **Shifting preserves vanishing.** -/
theorem shift_null (q : K[X]) {s : ℕ → K} (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (shift q s) atTop (𝓝 0) := by
  have : Tendsto (fun n => ∑ i ∈ range (q.natDegree + 1), q.coeff i * s (n + i)) atTop
      (𝓝 (∑ i ∈ range (q.natDegree + 1), q.coeff i * 0)) :=
    tendsto_finsetSum _ fun i _ => (hs.comp (tendsto_add_atTop_nat i)).const_mul _
  change Tendsto (fun n => ∑ i ∈ range (q.natDegree + 1), q.coeff i * s (n + i)) atTop (𝓝 0)
  simpa using this

/-- **A non-decaying geometric sequence vanishes only if it is zero.** -/
theorem geom_null {a c : K} (ha : 1 ≤ ‖a‖) (h : Tendsto (fun n : ℕ => a ^ n * c) atTop (𝓝 0)) :
    c = 0 := by
  have hn := h.norm
  rw [norm_zero] at hn
  have hle : ∀ n : ℕ, ‖c‖ ≤ ‖a ^ n * c‖ := fun n => by
    rw [norm_mul, norm_pow]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ ha)
  exact norm_le_zero_iff.1 (ge_of_tendsto' hn hle)

/-- **Asymptotic internal model principle.** If a linear system's readout tracks the
non-decaying disturbance `aⁿ d₀` up to an error that vanishes, then `a` is an eigenvalue. -/
theorem asymptotic_internal_model [FiniteDimensional K V] {f : V →ₗ[K] V} {C : V →ₗ[K] K}
    {x₀ : V} {a d₀ : K} (ha : 1 ≤ ‖a‖) (hd : d₀ ≠ 0)
    (h : Tendsto (fun n => C ((f ^ n) x₀) - a ^ n * d₀) atTop (𝓝 0)) :
    Module.End.HasEigenvalue f a := by
  rw [Module.End.hasEigenvalue_iff_isRoot]
  have h1 := shift_null (minpoly K f) h
  have e : ∀ n, shift (minpoly K f) (fun m => C ((f ^ m) x₀) - a ^ m * d₀) n
      = -(a ^ n * ((minpoly K f).eval a * d₀)) := fun n => by
    rw [shift_sub, shift_kills (minpoly.aeval K f), shift_geom, zero_sub]
  have h1' : Tendsto (fun n => -(a ^ n * ((minpoly K f).eval a * d₀))) atTop (𝓝 0) :=
    (tendsto_congr e).1 h1
  have h2 : Tendsto (fun n => a ^ n * ((minpoly K f).eval a * d₀)) atTop (𝓝 0) := by
    simpa using h1'.neg
  exact (mul_eq_zero.mp (geom_null ha h2)).resolve_right hd

/-- **More non-decaying disturbances need more state**, asymptotic version. -/
theorem asymptotic_family [FiniteDimensional K V] {f : V →ₗ[K] V} {C : V →ₗ[K] K}
    (s : Finset K) (h : ∀ a ∈ s, 1 ≤ ‖a‖ ∧ ∃ x₀ d₀, d₀ ≠ 0 ∧
      Tendsto (fun n => C ((f ^ n) x₀) - a ^ n * d₀) atTop (𝓝 0)) :
    s.card ≤ Module.finrank K V := by
  classical
  have hne : f.charpoly ≠ 0 := (LinearMap.charpoly_monic f).ne_zero
  have hsub : s ⊆ f.charpoly.roots.toFinset := by
    intro a ha
    obtain ⟨h1, x₀, d₀, hd, ht⟩ := h a ha
    have := (Module.End.hasEigenvalue_iff_isRoot_charpoly f a).1
      (asymptotic_internal_model h1 hd ht)
    simpa [Multiset.mem_toFinset, mem_roots hne] using this
  calc s.card ≤ f.charpoly.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card f.charpoly.roots := Multiset.toFinset_card_le _
    _ ≤ f.charpoly.natDegree := card_roots' _
    _ = Module.finrank K V := LinearMap.charpoly_natDegree f

/-- **Exact tracking is a special case.** -/
theorem tracks_asymptotic {f : V →ₗ[K] V} {C : V →ₗ[K] K} {x₀ : V} {a d₀ : K}
    (h : InternalModel.Tracks f C x₀ a d₀) :
    Tendsto (fun n => C ((f ^ n) x₀) - a ^ n * d₀) atTop (𝓝 0) := by
  have e : ∀ n, C ((f ^ n) x₀) - a ^ n * d₀ = 0 := fun n => by rw [h n, sub_self]
  simp only [e]; exact tendsto_const_nhds

end Norm

end OWRV.ShiftAnnihilator
