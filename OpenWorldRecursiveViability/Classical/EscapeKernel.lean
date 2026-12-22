/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Core.RecursiveViability
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The filled Julia set is a viability kernel (OWRV-1d)

A worked instance of `RecursiveViability.Kern` from complex dynamics.

* `kern_auto`: for a closed system (one action, no world moves), the kernel of `K` under `f` is the
  set of points whose whole orbit stays in `K`.
* `filled_eq_kern`: for `z ↦ z² + c` with `‖c‖ ≤ 2`, the filled Julia set (points with bounded orbit)
  is exactly the kernel of the closed disc of radius `2`. This is the classical escape criterion:
  once `‖z‖ > 2 ≥ ‖c‖` the norm grows by at least `‖z‖ − 2` every step (`orbit_grow`).
* `filled_zero`: for `c = 0` the kernel is the closed unit disc.
* `noisy_sub_filled`: if the world may add any perturbation of size at most `ε` at each step, the
  kernel can only shrink, and stays inside the filled Julia set.

So "bounded forever" and "never leaves the safe set" are the same thing here, and a world that is
allowed to push can only remove viable starting points. This is a mathematical example, not a model
of any real system.
-/

namespace OWRV.EscapeKernel

open OWRV.RecursiveViability Metric

/-! ## Closed systems -/

section Auto

variable {X : Type*}

/-- A closed system: one action, one world move. -/
def auto (f : X → X) (K : Set X) : Sys X Unit Unit := ⟨fun x _ _ => f x, fun _ => Set.univ, K⟩

/-- **The kernel of a closed system is the set of orbits that stay in `K`.** -/
theorem kern_auto (f : X → X) (K : Set X) :
    Kern (auto f K) = {x | ∀ n, f^[n] x ∈ K} := by
  ext x
  constructor
  · rintro ⟨C, hC, hx⟩ n
    have hall : ∀ n, f^[n] x ∈ C := by
      intro n
      induction n with
      | zero => exact hx
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨a, ha⟩ := hC.2 _ ih
        exact ha () (Set.mem_univ _)
    exact hC.1 (hall n)
  · intro hx
    refine ⟨{y | ∀ n, f^[n] y ∈ K}, ⟨fun y hy => hy 0, fun y hy => ⟨(), fun _ _ => ?_⟩⟩, hx⟩
    show ∀ n, f^[n] (f y) ∈ K
    intro n
    have := hy (n + 1)
    rwa [Function.iterate_succ_apply] at this

end Auto

/-! ## The quadratic family -/

/-- `z ↦ z² + c`. -/
def quad (c : ℂ) (z : ℂ) : ℂ := z ^ 2 + c

/-- The filled Julia set: starting points with a bounded orbit. -/
def Filled (c : ℂ) : Set ℂ := {z | ∃ R, ∀ n, ‖(quad c)^[n] z‖ ≤ R}

lemma escape_step {c z : ℂ} (hz : 2 < ‖z‖) (hc : ‖c‖ ≤ ‖z‖) :
    ‖z‖ + (‖z‖ - 2) ≤ ‖quad c z‖ := by
  have h1 : ‖z ^ 2‖ ≤ ‖quad c z‖ + ‖c‖ := by
    have := norm_sub_le (quad c z) c
    simpa [quad] using this
  rw [norm_pow] at h1
  nlinarith

/-- **Escape.** Past radius `2` (and past `‖c‖`) the norm grows by at least `‖z‖ − 2` per step. -/
theorem orbit_grow {c z : ℂ} (hz : 2 < ‖z‖) (hc : ‖c‖ ≤ ‖z‖) (n : ℕ) :
    ‖z‖ + n * (‖z‖ - 2) ≤ ‖(quad c)^[n] z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hδ : 0 ≤ ‖z‖ - 2 := by linarith
    have hy : ‖z‖ ≤ ‖(quad c)^[n] z‖ := by nlinarith [show (0 : ℝ) ≤ n from n.cast_nonneg]
    have := escape_step (c := c) (by linarith : 2 < ‖(quad c)^[n] z‖) (hc.trans hy)
    push_cast
    nlinarith

/-- **The filled Julia set is the viability kernel of the radius-2 disc.** -/
theorem filled_eq_kern {c : ℂ} (hc : ‖c‖ ≤ 2) :
    Filled c = Kern (auto (quad c) (closedBall 0 2)) := by
  rw [kern_auto]
  ext z
  simp only [Set.mem_setOf_eq, mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨R, hR⟩ n
    by_contra hn
    push_neg at hn
    set y := (quad c)^[n] z
    obtain ⟨m, hm⟩ := exists_nat_gt (R / (‖y‖ - 2))
    have hδ : 0 < ‖y‖ - 2 := by linarith
    have hg := orbit_grow (c := c) hn (by linarith) m
    have hRm := hR (m + n)
    rw [Function.iterate_add_apply] at hRm
    have : R < m * (‖y‖ - 2) := (div_lt_iff₀ hδ).mp hm
    linarith
  · intro h
    exact ⟨2, h⟩

lemma quad_zero_iter (z : ℂ) (n : ℕ) : (quad 0)^[n] z = z ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, quad, add_zero, ← pow_mul, pow_succ]

/-- **For `c = 0` the kernel is the closed unit disc.** -/
theorem filled_zero : Kern (auto (quad 0) (closedBall 0 2)) = closedBall 0 1 := by
  rw [kern_auto]
  ext z
  simp only [Set.mem_setOf_eq, mem_closedBall, dist_zero_right, quad_zero_iter, norm_pow]
  constructor
  · intro h
    by_contra hz
    push_neg at hz
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (‖z‖ - 1))
    have hδ : 0 < ‖z‖ - 1 := by linarith
    have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ‖z‖ - 1) (2 ^ n)
    have h2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
    have hn' : 1 < n * (‖z‖ - 1) := by rwa [div_lt_iff₀ hδ] at hn
    have := h n
    push_cast at hb
    rw [show (1 : ℝ) + (‖z‖ - 1) = ‖z‖ by ring] at hb
    have h3 := mul_le_mul_of_nonneg_right h2 hδ.le
    linarith
  · intro hz n
    have : ‖z‖ ^ (2 ^ n) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
    linarith

/-! ## A world that can push -/

/-- The world adds a perturbation of size at most `ε` at every step. -/
def noisy (c : ℂ) (ε : ℝ) : Sys ℂ Unit ℂ :=
  ⟨fun z _ w => quad c z + w, fun _ => closedBall 0 ε, closedBall 0 2⟩

/-- **Noise only removes viable starting points.** -/
theorem noisy_sub_filled {c : ℂ} (hc : ‖c‖ ≤ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    Kern (noisy c ε) ⊆ Filled c := by
  rw [filled_eq_kern hc, kern_auto]
  rintro z ⟨C, hC, hz⟩ n
  have hall : ∀ n, (quad c)^[n] z ∈ C := by
    intro n
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨a, ha⟩ := hC.2 _ ih
      have := ha 0 (mem_closedBall_self hε)
      simpa [noisy] using this
  exact hC.1 (hall n)

/-- The orbit of `1` when the world always pushes by `+ε`. -/
noncomputable def pushed (ε : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => pushed ε n ^ 2 + ε

lemma pushed_grow {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) : 1 + n * ε ≤ pushed ε n := by
  induction n with
  | zero => simp [pushed]
  | succ n ih =>
    simp only [pushed]
    have h1 : 1 ≤ pushed ε n := by nlinarith [show (0 : ℝ) ≤ n from n.cast_nonneg]
    push_cast
    nlinarith

/-- **Any amount of noise strictly shrinks the kernel.** For `c = 0` the point `1` has a bounded
orbit, but a world that adds `ε > 0` at every step drives it out of the disc. -/
theorem noisy_strict {ε : ℝ} (hε : 0 < ε) :
    (1 : ℂ) ∈ Filled 0 ∧ (1 : ℂ) ∉ Kern (noisy 0 ε) := by
  constructor
  · exact ⟨1, fun n => by simp [quad_zero_iter]⟩
  · rintro ⟨C, hC, h1⟩
    have hall : ∀ n, ((pushed ε n : ℝ) : ℂ) ∈ C := by
      intro n
      induction n with
      | zero => simpa [pushed] using h1
      | succ n ih =>
        obtain ⟨a, ha⟩ := hC.2 _ ih
        have hw : ((ε : ℝ) : ℂ) ∈ closedBall (0 : ℂ) ε := by
          simp [mem_closedBall, abs_of_pos hε]
        have := ha _ hw
        simp only [noisy, quad, add_zero] at this
        simp only [pushed]
        push_cast
        exact this
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hb := hC.1 (hall n)
    simp only [noisy, Set.mem_setOf_eq, mem_closedBall, dist_zero_right] at hb
    have hg := pushed_grow hε.le n
    have hpos : 0 ≤ pushed ε n := by nlinarith [show (0 : ℝ) ≤ n from n.cast_nonneg]
    rw [Complex.norm_real, Real.norm_of_nonneg hpos] at hb
    have : 1 < n * ε := by rwa [div_lt_iff₀ hε] at hn
    linarith

end OWRV.EscapeKernel
