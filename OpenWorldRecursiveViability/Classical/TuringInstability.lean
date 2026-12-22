/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Turing instability: stable when well mixed, unstable when coupled in space

Two interacting quantities `u, v` linearised at a uniform steady state, `J = [[a, b], [c, d]]`
(`a = f_u`, `b = f_v`, `c = g_u`, `d = g_v`), with diffusion rates `Du, Dv > 0`. A spatial mode of
wavenumber `k` evolves by the matrix `J − q·diag(Du, Dv)` with `q = k² ≥ 0`.

The well-mixed system is taken to be stable: `a + d < 0` and `a d − b c > 0` (the standard 2×2
Routh–Hurwitz condition, assumed here, not proved). We prove:

* `modeTr_neg`: every mode keeps negative trace, so a mode can only destabilise through its
  determinant `modeDet`.
* `pos_eigen_of_det_neg`: a mode with negative determinant has a positive real eigenvalue
  (it grows).
* `turing_iff`: some mode `q > 0` has negative determinant **iff**
  `Dv a + Du d > 0` and `(Dv a + Du d)² > 4 Du Dv (a d − b c)`.
* `equal_diffusion_stable`: with `Du = Dv` no mode is ever destabilised. Coupling a single
  quantity, or quantities that spread equally fast, only smooths (compare `Consensus`).
* `activator_inhibitor`: an instability needs `a d < 0`. One quantity enhances itself, the other
  damps itself.
* `inhibitor_faster`: if `u` is the self-enhancing one (`a > 0`) then `a < −d`, `Du (−d) < Dv a`
  and `Du < Dv`. The damping quantity must spread faster.
* `most_unstable`: the most unstable mode is `q* = (Dv a + Du d)/(2 Du Dv)`.
* `example_turing`: a concrete stable-when-mixed system that coupling destabilises.

These are statements about the linear model. Saying that any real pattern-forming or
organisational system works this way is a separate empirical claim.
-/

namespace OWRV.TuringInstability

/-- Determinant of the mode-`q` matrix `J − q·diag(Du, Dv)` for `J = [[a, b], [c, d]]`. -/
def modeDet (a b c d Du Dv q : ℝ) : ℝ := (a - Du * q) * (d - Dv * q) - b * c

/-- Trace of the mode-`q` matrix. -/
def modeTr (a d Du Dv q : ℝ) : ℝ := (a - Du * q) + (d - Dv * q)

theorem modeDet_eq (a b c d Du Dv q : ℝ) :
    modeDet a b c d Du Dv q = Du * Dv * q ^ 2 - (Dv * a + Du * d) * q + (a * d - b * c) := by
  unfold modeDet; ring

theorem modeTr_neg {a d Du Dv q : ℝ} (htr : a + d < 0) (hDu : 0 ≤ Du) (hDv : 0 ≤ Dv)
    (hq : 0 ≤ q) : modeTr a d Du Dv q < 0 := by
  unfold modeTr; nlinarith [mul_nonneg hDu hq, mul_nonneg hDv hq]

/-- A real 2×2 matrix `[[p, b], [c, s]]` with negative determinant has a positive real
eigenvalue `l`: `det (M − l I) = 0`. -/
theorem pos_eigen_of_det_neg {p b c s : ℝ} (h : p * s - b * c < 0) :
    ∃ l : ℝ, 0 < l ∧ (p - l) * (s - l) - b * c = 0 := by
  have hdisc : 0 ≤ (p + s) ^ 2 - 4 * (p * s - b * c) := by nlinarith [sq_nonneg (p + s)]
  obtain ⟨w, hw0, hw⟩ : ∃ w : ℝ, 0 ≤ w ∧ w ^ 2 = (p + s) ^ 2 - 4 * (p * s - b * c) :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt hdisc⟩
  refine ⟨(p + s + w) / 2, ?_, ?_⟩
  · by_contra hneg
    push Not at hneg
    have h1 : 0 ≤ -(p + s) - w := by linarith
    have h2 : 0 ≤ -(p + s) + w := by linarith
    nlinarith [mul_nonneg h1 h2]
  · linear_combination (1 / 4 : ℝ) * hw

theorem turing_iff {a b c d Du Dv : ℝ} (hDu : 0 < Du) (hDv : 0 < Dv)
    (hdet : 0 < a * d - b * c) :
    (∃ q, 0 < q ∧ modeDet a b c d Du Dv q < 0) ↔
      0 < Dv * a + Du * d ∧ 4 * Du * Dv * (a * d - b * c) < (Dv * a + Du * d) ^ 2 := by
  have hP : 0 < Du * Dv := mul_pos hDu hDv
  constructor
  · rintro ⟨q, hq, hneg⟩
    rw [modeDet_eq] at hneg
    have hS : 0 < Dv * a + Du * d := by
      by_contra hS
      push Not at hS
      nlinarith [mul_pos hP (pow_pos hq 2), mul_nonneg (neg_nonneg.mpr hS) hq.le]
    refine ⟨hS, ?_⟩
    nlinarith [mul_neg_of_pos_of_neg hP hneg,
      sq_nonneg (2 * Du * Dv * q - (Dv * a + Du * d))]
  · rintro ⟨hS, hD⟩
    have hq : 0 < (Dv * a + Du * d) / (2 * Du * Dv) := by positivity
    refine ⟨_, hq, ?_⟩
    have hq2 : 2 * Du * Dv * ((Dv * a + Du * d) / (2 * Du * Dv)) = Dv * a + Du * d := by
      field_simp
    have key : 4 * (Du * Dv) * modeDet a b c d Du Dv ((Dv * a + Du * d) / (2 * Du * Dv)) =
        4 * Du * Dv * (a * d - b * c) - (Dv * a + Du * d) ^ 2 := by
      rw [modeDet_eq]
      linear_combination
        (2 * Du * Dv * ((Dv * a + Du * d) / (2 * Du * Dv)) - (Dv * a + Du * d)) * hq2
    by_contra hge
    push Not at hge
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * (Du * Dv)) hge]

theorem equal_diffusion_stable {a b c d D q : ℝ} (hD : 0 ≤ D) (htr : a + d < 0)
    (hdet : 0 < a * d - b * c) (hq : 0 ≤ q) : 0 < modeDet a b c d D D q := by
  rw [modeDet_eq]
  nlinarith [mul_nonneg (mul_nonneg hD hD) (sq_nonneg q),
    mul_nonneg (mul_nonneg hD hq) (by linarith : (0 : ℝ) ≤ -(a + d))]

theorem activator_inhibitor {a b c d Du Dv : ℝ} (hDu : 0 < Du) (hDv : 0 < Dv)
    (htr : a + d < 0) (hdet : 0 < a * d - b * c)
    (hunst : ∃ q, 0 < q ∧ modeDet a b c d Du Dv q < 0) : a * d < 0 := by
  have hS := ((turing_iff hDu hDv hdet).mp hunst).1
  rcases lt_or_ge 0 a with ha | ha
  · exact mul_neg_of_pos_of_neg ha (by linarith)
  · have hd : 0 < d := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hDv.le ha]
    exact mul_neg_of_neg_of_pos (by linarith) hd

theorem inhibitor_faster {a b c d Du Dv : ℝ} (hDu : 0 < Du) (hDv : 0 < Dv)
    (htr : a + d < 0) (hdet : 0 < a * d - b * c) (ha : 0 < a)
    (hunst : ∃ q, 0 < q ∧ modeDet a b c d Du Dv q < 0) :
    a < -d ∧ Du * (-d) < Dv * a ∧ Du < Dv := by
  have hS := ((turing_iff hDu hDv hdet).mp hunst).1
  have h1 : a < -d := by linarith
  have h2 : Du * (-d) < Dv * a := by linarith
  refine ⟨h1, h2, ?_⟩
  have h3 : Du * a < Du * (-d) := mul_lt_mul_of_pos_left h1 hDu
  exact lt_of_mul_lt_mul_right (by linarith : Du * a < Dv * a) ha.le

theorem most_unstable {a b c d Du Dv : ℝ} (hDu : 0 < Du) (hDv : 0 < Dv) (q : ℝ) :
    modeDet a b c d Du Dv ((Dv * a + Du * d) / (2 * Du * Dv)) ≤ modeDet a b c d Du Dv q := by
  have hq2 : 2 * Du * Dv * ((Dv * a + Du * d) / (2 * Du * Dv)) = Dv * a + Du * d := by
    field_simp
  have key : modeDet a b c d Du Dv q - modeDet a b c d Du Dv ((Dv * a + Du * d) / (2 * Du * Dv))
      = Du * Dv * (q - (Dv * a + Du * d) / (2 * Du * Dv)) ^ 2 := by
    rw [modeDet_eq, modeDet_eq]
    linear_combination
      (q - (Dv * a + Du * d) / (2 * Du * Dv)) * hq2
  nlinarith [mul_nonneg (mul_pos hDu hDv).le (sq_nonneg (q - (Dv * a + Du * d) / (2 * Du * Dv)))]

/-- Every unstable mode grows: under the Turing conditions some mode has a positive real
eigenvalue. -/
theorem turing_growth {a b c d Du Dv : ℝ} (hDu : 0 < Du) (hDv : 0 < Dv)
    (hdet : 0 < a * d - b * c) (hS : 0 < Dv * a + Du * d)
    (hD : 4 * Du * Dv * (a * d - b * c) < (Dv * a + Du * d) ^ 2) :
    ∃ q, 0 < q ∧ ∃ l, 0 < l ∧ (a - Du * q - l) * (d - Dv * q - l) - b * c = 0 := by
  obtain ⟨q, hq, hneg⟩ := (turing_iff hDu hDv hdet).mpr ⟨hS, hD⟩
  obtain ⟨l, hl, hl'⟩ := pos_eigen_of_det_neg (p := a - Du * q) (s := d - Dv * q) (b := b) (c := c)
    (by simpa [modeDet] using hneg)
  exact ⟨q, hq, l, hl, hl'⟩

/-- `J = [[1, -1], [3, -2]]` is stable when well mixed (trace −1, determinant 1). With
`Du = 1, Dv = 10` the mode `q = 2/5` has determinant `−3/5`; with `Du = Dv` it would not. -/
theorem example_turing :
    (1 : ℝ) + (-2) < 0 ∧ 0 < (1 : ℝ) * (-2) - (-1) * 3 ∧
      modeDet 1 (-1) 3 (-2) 1 10 (2 / 5) < 0 ∧
      ∀ q : ℝ, 0 ≤ q → 0 < modeDet 1 (-1) 3 (-2) 1 1 q := by
  refine ⟨by norm_num, by norm_num, by unfold modeDet; norm_num, fun q hq => ?_⟩
  exact equal_diffusion_stable (by norm_num) (by norm_num) (by norm_num) hq

end OWRV.TuringInstability
