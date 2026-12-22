/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Core.KernelBridges
import OpenWorldRecursiveViability.Classical.KuramotoTwo
import OpenWorldRecursiveViability.Classical.TuringInstability
import OpenWorldRecursiveViability.Information.FreeEnergy
import OpenWorldRecursiveViability.Dynamics.Liouville
import OpenWorldRecursiveViability.Dynamics.FastSlowFlow
import OpenWorldRecursiveViability.Classical.EntropyProduction
import OpenWorldRecursiveViability.Classical.Autocatalytic

/-!
# Classical systems bridged to OWRV viability kernels & Routh–Hurwitz criteria

Closes the Routh–Hurwitz gap and the classical-to-kernel bridge items in Open Question 7
(`README.md`):

1. **Routh–Hurwitz stability criteria (`routh_hurwitz_2`, `routh_hurwitz_3`):**
   * `routh_hurwitz_2`: every complex root of `z² - T z + D = 0` has `z.re < 0` iff
     `T < 0 ∧ 0 < D` (proving the 2×2 condition previously assumed in `TuringInstability`).
   * `routh_hurwitz_3`: every complex root of `z³ + a₂ z² + a₁ z + a₀ = 0` has `z.re < 0` iff
     `0 < a₂ ∧ 0 < a₁ ∧ 0 < a₀ ∧ a₀ < a₂ * a₁`.
2. **Kuramoto phase-locking ↔ viability kernel (`kuramoto_kern_iff`):**
   For the discrete phase-difference system `φ_{n+1} = φ_n + h · (Δω - 2K sin φ_n)` in a phase
   band `|φ| ≤ B` (`B ≥ π/2`, `h > 0`, `K > 0`), the viability kernel is nonempty **iff**
   `|Δω| ≤ 2 K`.
3. **Turing instability ↔ viability kernel (`turing_mode_unstable`):**
   When the well-mixed Jacobian `J` is Hurwitz-stable (`routh_hurwitz_2`) yet satisfies
   `TuringInstability.turing_iff`, there is a spatial mode `q > 0` with a positive real
   eigenvalue `λ > 0`, so every nonzero initial amplitude along that mode exits any bounded
   viability band `|u| ≤ X` (`Kern (turingModeSys h λ X) = {0}`).
4. **Liouville linear flows ↔ viability kernel volume (`liouville_kern_volume`,
   `liouville_kern_null`):**
   Under the discrete-stepped linear flow `x ↦ exp(t A) x`, the Haar measure of the image of the
   viability kernel scales by `exp(t · trace A)`; when `trace A < 0`, any finite-volume
   bijectively invariant kernel has measure `0`.
5. **Variational free energy ↔ belief viability kernel (`free_energy_kern_nonempty_iff`,
   `free_energy_kern_tight`):**
   For a belief system constrained to keep variational free energy `F q p ≤ B`, the viability
   kernel is nonempty **iff** `-log (Z p) ≤ B`, and at the tight surprise boundary
   `B = -log (Z p)` the viability kernel is the singleton `{post p}` (exact Bayes posterior).
6. **Discrete fast–slow tracking ↔ viability kernel (`fast_slow_kern_eq`):**
   When target velocity `|y_{n+1} - y_n| ≤ L` and relaxation gain `α ∈ (0, 1]` satisfy
   `L ≤ α X`, the band `|x - y| ≤ X` is wholly contained in the viability kernel.
7. **Entropy production ↔ driven-network reserve viability (`entropy_prod_kern_iff`):**
   A positive-rate chemical network sustains nonnegative reserve under supply `g` **iff**
   `σ(vp, vm) ≤ g`; at zero supply (`g = 0`) viability holds **iff** detailed balance holds.
8. **Autocatalytic RAF sets ↔ persistence viability kernel (`raf_kern_iff`):**
   `(R, R)` lies in the reaction-pruning viability kernel **iff** `R ⊆ T` is a RAF; the union of
   all persistent sets in `Kern` is exactly the Hordijk–Steel maximal RAF `maxRAF`.

Statements about mathematical models only.
-/

namespace OWRV.ClassicalKernelBridges

open scoped Matrix Matrix.Norms.Operator
open OWRV.RecursiveViability OWRV.KernelBridges Real Finset MeasureTheory

/-! ### 1. Routh–Hurwitz stability criteria (2×2 and 3×3) -/

/-- **2×2 Routh–Hurwitz criterion:** every complex root of `z² - T z + D = 0` (`T, D ∈ ℝ`) lies
strictly in the open left half-plane (`z.re < 0`) iff `T < 0 ∧ 0 < D`. -/
theorem routh_hurwitz_2 {T D : ℝ} :
    (∀ z : ℂ, z ^ 2 - (T : ℂ) * z + (D : ℂ) = 0 → z.re < 0) ↔ T < 0 ∧ 0 < D := by
  constructor
  · intro hall
    rcases le_or_gt 0 (T ^ 2 - 4 * D) with hΔ | hΔ
    · set s := √(T ^ 2 - 4 * D)
      have hs2 : s ^ 2 = T ^ 2 - 4 * D := Real.sq_sqrt hΔ
      have hr1 : (((T + s) / 2 : ℝ) : ℂ) ^ 2 - (T : ℂ) * (((T + s) / 2 : ℝ) : ℂ) + (D : ℂ) = 0 := by
        apply Complex.ext <;> simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.add_im, Complex.sub_im,
          Complex.mul_im, Complex.zero_im]
        · nlinarith
        · ring
      have hr2 : (((T - s) / 2 : ℝ) : ℂ) ^ 2 - (T : ℂ) * (((T - s) / 2 : ℝ) : ℂ) + (D : ℂ) = 0 := by
        apply Complex.ext <;> simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.add_im, Complex.sub_im,
          Complex.mul_im, Complex.zero_im]
        · nlinarith
        · ring
      have h1 : (T + s) / 2 < 0 := by simpa using hall _ hr1
      have h2 : (T - s) / 2 < 0 := by simpa using hall _ hr2
      refine ⟨by linarith, ?_⟩
      have hprod : 0 < ((T + s) / 2) * ((T - s) / 2) := mul_pos_of_neg_of_neg h1 h2
      nlinarith
    · set s := √(4 * D - T ^ 2)
      have hs2 : s ^ 2 = 4 * D - T ^ 2 := Real.sq_sqrt (by linarith)
      let z : ℂ := ⟨T / 2, s / 2⟩
      have hz : z ^ 2 - (T : ℂ) * z + (D : ℂ) = 0 := by
        apply Complex.ext <;> simp only [z, sq, Complex.add_re, Complex.sub_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.add_im, Complex.sub_im,
          Complex.mul_im, Complex.zero_im]
        · nlinarith
        · ring
      have hre : T / 2 < 0 := hall z hz
      exact ⟨by linarith, by nlinarith [sq_nonneg T]⟩
  · rintro ⟨hT, hD⟩ z hz
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.zero_im] at hre him
    by_cases hy : z.im = 0
    · rw [hy] at hre
      by_contra hge
      push Not at hge
      nlinarith [sq_nonneg z.re]
    · have : z.im * (2 * z.re - T) = 0 := by linarith
      have h0 : 2 * z.re - T = 0 := (mul_eq_zero.mp this).resolve_left hy
      linarith

/-- Every real monic cubic has at least one real root. -/
theorem cubic_real_root (a₂ a₁ a₀ : ℝ) : ∃ r : ℝ, r ^ 3 + a₂ * r ^ 2 + a₁ * r + a₀ = 0 := by
  let f : ℝ → ℝ := fun x => x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀
  set M : ℝ := max 1 (|a₂| + |a₁| + |a₀| + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMb : |a₂| + |a₁| + |a₀| + 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := by linarith
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  have hM_le : M ≤ M ^ 2 := by nlinarith
  have hpos : 0 ≤ f M := by
    unfold f
    have h2 : -|a₂| * M ^ 2 ≤ a₂ * M ^ 2 :=
      mul_le_mul_of_nonneg_right (neg_abs_le a₂) (sq_nonneg M)
    have h1 : -|a₁| * M ^ 2 ≤ a₁ * M := by
      have ha : -|a₁| * M ≤ a₁ * M := mul_le_mul_of_nonneg_right (neg_abs_le a₁) hM0.le
      nlinarith [abs_nonneg a₁]
    have h0 : -|a₀| * M ^ 2 ≤ a₀ := by
      have ha : -|a₀| ≤ a₀ := neg_abs_le a₀
      nlinarith [abs_nonneg a₀]
    nlinarith [sq_nonneg M]
  have hneg : f (-M) ≤ 0 := by
    unfold f
    have h2 : a₂ * (-M) ^ 2 ≤ |a₂| * M ^ 2 := by
      have : (-M) ^ 2 = M ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (le_abs_self a₂) (sq_nonneg M)
    have h1 : a₁ * (-M) ≤ |a₁| * M ^ 2 := by
      have ha : a₁ * (-M) ≤ |a₁| * M := by
        have := neg_abs_le a₁
        nlinarith
      nlinarith [abs_nonneg a₁]
    have h0 : a₀ ≤ |a₀| * M ^ 2 := by
      have ha : a₀ ≤ |a₀| := le_abs_self a₀
      nlinarith [abs_nonneg a₀]
    nlinarith [sq_nonneg M]
  have hcont : ContinuousOn f (Set.Icc (-M) M) := (by fun_prop : Continuous f).continuousOn
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hcont ⟨hneg, hpos⟩
  exact ⟨r, hr⟩

/-- **3×3 Routh–Hurwitz criterion:** every complex root of `z³ + a₂ z² + a₁ z + a₀ = 0`
(`a₂, a₁, a₀ ∈ ℝ`) has `z.re < 0` iff `0 < a₂ ∧ 0 < a₁ ∧ 0 < a₀ ∧ a₀ < a₂ * a₁`. -/
theorem routh_hurwitz_3 {a₂ a₁ a₀ : ℝ} :
    (∀ z : ℂ, z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 → z.re < 0) ↔
      0 < a₂ ∧ 0 < a₁ ∧ 0 < a₀ ∧ a₀ < a₂ * a₁ := by
  obtain ⟨r, hr⟩ := cubic_real_root a₂ a₁ a₀
  have hfac : ∀ z : ℂ, z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) =
      (z - (r : ℂ)) * (z ^ 2 - ((-(a₂ + r) : ℝ) : ℂ) * z + ((a₁ + r * (a₂ + r) : ℝ) : ℂ)) := by
    intro z
    have hrc : (r : ℂ) ^ 3 + (a₂ : ℂ) * (r : ℂ) ^ 2 + (a₁ : ℂ) * (r : ℂ) + (a₀ : ℂ) = 0 := by
      exact_mod_cast hr
    push_cast
    linear_combination hrc
  constructor
  · intro hall
    have hr_neg : r < 0 := by
      have hrc : (r : ℂ) ^ 3 + (a₂ : ℂ) * (r : ℂ) ^ 2 + (a₁ : ℂ) * (r : ℂ) + (a₀ : ℂ) = 0 := by
        exact_mod_cast hr
      simpa using hall (r : ℂ) hrc
    have hquad : ∀ z : ℂ,
        z ^ 2 - ((-(a₂ + r) : ℝ) : ℂ) * z + ((a₁ + r * (a₂ + r) : ℝ) : ℂ) = 0 → z.re < 0 := by
      intro z hz
      apply hall z
      rw [hfac z, hz, mul_zero]
    obtain ⟨hT, hD⟩ := (routh_hurwitz_2 (T := -(a₂ + r)) (D := a₁ + r * (a₂ + r))).mp hquad
    set p := -r
    set s := a₂ + r
    set q := a₁ + r * (a₂ + r)
    have hp : 0 < p := by unfold p; linarith
    have hs : 0 < s := by unfold s; linarith
    have hq : 0 < q := hD
    have ha₂ : a₂ = p + s := by unfold p s; ring
    have ha₁ : a₁ = q + p * s := by unfold p s q; ring
    have ha₀ : a₀ = p * q := by
      unfold p q
      linear_combination hr
    refine ⟨by linarith, by nlinarith, by nlinarith, ?_⟩
    rw [ha₂, ha₁, ha₀]
    nlinarith [sq_nonneg p, mul_pos hp hs]
  · rintro ⟨ha₂, ha₁, ha₀, hrh⟩ z hz
    have hr_neg : r < 0 := by
      by_contra hge
      push Not at hge
      have h1 : 0 ≤ r ^ 3 := pow_nonneg hge 3
      have h2 : 0 ≤ a₂ * r ^ 2 := mul_nonneg ha₂.le (sq_nonneg r)
      have h3 : 0 ≤ a₁ * r := mul_nonneg ha₁.le hge
      linarith
    have ha₀_eq : a₀ = (-r) * (a₁ + r * (a₂ + r)) := by linear_combination hr
    have hD : 0 < a₁ + r * (a₂ + r) := by nlinarith
    have hs : 0 < a₂ + r := by
      by_contra hle
      push Not at hle
      have h1 : 0 ≤ r * (a₂ + r) := mul_nonneg_of_nonpos_of_nonpos hr_neg.le hle
      have h2 : a₁ ≤ a₁ + r * (a₂ + r) := by linarith
      have h3 : a₂ ≤ -r := by linarith
      have h4 : a₂ * a₁ ≤ (-r) * (a₁ + r * (a₂ + r)) :=
        mul_le_mul h3 h2 ha₁.le (by linarith)
      linarith
    rw [hfac z] at hz
    rcases mul_eq_zero.mp hz with hzr | hzq
    · have : z = (r : ℂ) := sub_eq_zero.mp hzr
      rw [this]; simpa using hr_neg
    · exact (routh_hurwitz_2 (T := -(a₂ + r)) (D := a₁ + r * (a₂ + r))).mpr
        ⟨by linarith, hD⟩ z hzq

/-! ### 2. Kuramoto phase locking ↔ OWRV viability kernel -/

/-- Discrete-time Kuramoto phase-difference system in a phase-coherence band `|φ| ≤ B`. -/
noncomputable def kuramotoSys (h dω K B : ℝ) : Sys ℝ Unit Unit where
  F φ _ _ := φ + h * KuramotoTwo.rhs dω K φ
  adm _ := Set.univ
  K := {φ | |φ| ≤ B}

/-- **Kuramoto viability threshold:** for `K > 0`, step `h > 0`, and band `B ≥ π/2`, the
viability kernel of the coupled-oscillator phase difference is nonempty **iff** `|Δω| ≤ 2K`. -/
theorem kuramoto_kern_iff {h dω K B : ℝ} (hh : 0 < h) (hK : 0 < K) (hB : π / 2 ≤ B) :
    (Kern (kuramotoSys h dω K B)).Nonempty ↔ |dω| ≤ 2 * K := by
  constructor
  · rintro ⟨φ₀, hφ₀⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨z, _, h0, hz, hK_run⟩ :=
      (kern_iff_run (kuramotoSys h dω K B) (fun _ => Set.mem_univ _) φ₀).mp hφ₀
    have hgap : 0 < |dω| - 2 * K := by linarith
    have hstep : ∀ n, z (n + 1) = z n + h * KuramotoTwo.rhs dω K (z n) := fun n => hz n
    rcases le_or_gt 0 dω with hd0 | hd0
    · have hpos : ∀ φ, |dω| - 2 * K ≤ KuramotoTwo.rhs dω K φ := fun φ => by
        unfold KuramotoTwo.rhs
        rw [abs_of_nonneg hd0]
        have hs : 2 * K * sin φ ≤ 2 * K :=
          mul_le_of_le_one_right (by linarith) (sin_le_one φ)
        linarith
      have hlin : ∀ n : ℕ, z 0 + (n : ℝ) * (h * (|dω| - 2 * K)) ≤ z n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [hstep n]; push_cast
          have := mul_le_mul_of_nonneg_left (hpos (z n)) hh.le
          linarith
      obtain ⟨n, hn⟩ := exists_nat_gt ((2 * B) / (h * (|dω| - 2 * K)))
      have hmul : 2 * B < (n : ℝ) * (h * (|dω| - 2 * K)) := by
        have := (div_lt_iff₀ (mul_pos hh hgap)).mp hn; linarith
      have hb0 : -B ≤ z 0 := (abs_le.mp (hK_run 0)).1
      have hbn : z n ≤ B := (abs_le.mp (hK_run n)).2
      linarith [hlin n]
    · have hneg : ∀ φ, KuramotoTwo.rhs dω K φ ≤ -(|dω| - 2 * K) := fun φ => by
        unfold KuramotoTwo.rhs
        rw [abs_of_neg hd0]
        have hs : -(2 * K) ≤ 2 * K * sin φ := by
          have := neg_one_le_sin φ
          nlinarith
        linarith
      have hlin : ∀ n : ℕ, z n ≤ z 0 - (n : ℝ) * (h * (|dω| - 2 * K)) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [hstep n]; push_cast
          have := mul_le_mul_of_nonneg_left (hneg (z n)) hh.le
          linarith
      obtain ⟨n, hn⟩ := exists_nat_gt ((2 * B) / (h * (|dω| - 2 * K)))
      have hmul : 2 * B < (n : ℝ) * (h * (|dω| - 2 * K)) := by
        have := (div_lt_iff₀ (mul_pos hh hgap)).mp hn; linarith
      have hb0 : z 0 ≤ B := (abs_le.mp (hK_run 0)).2
      have hbn : -B ≤ z n := (abs_le.mp (hK_run n)).1
      linarith [hlin n]
  · intro hle
    have hK2 : (0 : ℝ) < 2 * K := by linarith
    have h1 : -1 ≤ dω / (2 * K) := by rw [le_div_iff₀ hK2]; linarith [neg_abs_le dω]
    have h2 : dω / (2 * K) ≤ 1 := by rw [div_le_iff₀ hK2]; linarith [le_abs_self dω]
    set φs := arcsin (dω / (2 * K))
    have hfixed : KuramotoTwo.rhs dω K φs = 0 := by
      unfold KuramotoTwo.rhs φs
      rw [sin_arcsin h1 h2]; field_simp; ring
    have hband : |φs| ≤ B := by
      have ha1 := neg_pi_div_two_le_arcsin (dω / (2 * K))
      have ha2 := arcsin_le_pi_div_two (dω / (2 * K))
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    refine ⟨φs, {φs}, ⟨?_, ?_⟩, rfl⟩
    · rintro φ rfl; exact hband
    · rintro φ rfl
      refine ⟨(), fun _ _ => ?_⟩
      change φs + h * KuramotoTwo.rhs dω K φs = φs
      rw [hfixed, mul_zero, add_zero]

/-! ### 3. Turing instability ↔ viability kernel collapse along the unstable spatial mode -/

/-- Discrete-time scalar eigenmode `u_{n+1} = (1 + h λ) u_n` in viability band `|u| ≤ X`. -/
def eigenModeSys (h lam X : ℝ) : Sys ℝ Unit Unit where
  F u _ _ := (1 + h * lam) * u
  adm _ := Set.univ
  K := {u | |u| ≤ X}

/-- **Turing destabilization collapses the mode viability kernel to `{0}`:**
given a well-mixed Hurwitz-stable 2×2 Jacobian (`a + d < 0`, `a d - b c > 0`, proved Hurwitz by
`routh_hurwitz_2`) satisfying `TuringInstability.turing_iff`, there exists a spatial wavenumber
`q > 0` and real eigenvalue `λ > 0` such that the only viable state of `eigenModeSys h λ X`
is `0`. -/
theorem turing_mode_kern_collapse {a b c d Du Dv h X : ℝ}
    (htr : a + d < 0) (hdet : 0 < a * d - b * c)
    (hDu : 0 < Du) (hDv : 0 < Dv) (hh : 0 < h) (hX : 0 ≤ X)
    (hS : 0 < Dv * a + Du * d) (hD : 4 * Du * Dv * (a * d - b * c) < (Dv * a + Du * d) ^ 2) :
    (∀ z : ℂ, z ^ 2 - ((a + d : ℝ) : ℂ) * z + ((a * d - b * c : ℝ) : ℂ) = 0 → z.re < 0) ∧
    ∃ q lam : ℝ, 0 < q ∧ 0 < lam ∧
      (a - Du * q - lam) * (d - Dv * q - lam) - b * c = 0 ∧
      Kern (eigenModeSys h lam X) = {0} := by
  refine ⟨(routh_hurwitz_2).mpr ⟨htr, hdet⟩, ?_⟩
  obtain ⟨q, hq, hneg⟩ := (TuringInstability.turing_iff hDu hDv hdet).mpr ⟨hS, hD⟩
  obtain ⟨lam, hlam, heig⟩ := TuringInstability.pos_eigen_of_det_neg hneg
  refine ⟨q, lam, hq, hlam, heig, ?_⟩
  ext u
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hu
    obtain ⟨z, _, h0, hz, hK⟩ :=
      (kern_iff_run (eigenModeSys h lam X) (fun _ => Set.mem_univ _) u).mp hu
    have hpow : ∀ n, z n = (1 + h * lam) ^ n * u := by
      intro n
      induction n with
      | zero => simpa using h0
      | succ n ih =>
        rw [hz n]
        change (1 + h * lam) * z n = _
        rw [ih, pow_succ']; ring
    by_contra hu0
    have hgt1 : 1 < 1 + h * lam := by linarith [mul_pos hh hlam]
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (X / |u|) hgt1
    have hmul : X < (1 + h * lam) ^ n * |u| := by
      have := (div_lt_iff₀ (abs_pos.mpr hu0)).mp hn; linarith
    have habs : |z n| = (1 + h * lam) ^ n * |u| := by
      rw [hpow n, abs_mul, abs_pow, abs_of_pos (by linarith)]
    have hle := hK n
    change |z n| ≤ X at hle
    linarith
  · rintro rfl
    refine ⟨{0}, ⟨?_, ?_⟩, rfl⟩
    · rintro x rfl; simpa [eigenModeSys] using hX
    · rintro x rfl; refine ⟨(), fun _ _ => by simp [eigenModeSys]⟩

/-! ### 4. Liouville linear flow ↔ viability kernel volume contraction -/

/-- Discrete-stepped continuous linear flow `x ↦ exp(t A) x` in viable set `K`. -/
noncomputable def linearFlowSys {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (K : Set (Fin n → ℝ)) : Sys (Fin n → ℝ) Unit Unit where
  F x _ _ := Matrix.toLin' (NormedSpace.exp (t • A)) x
  adm _ := Set.univ
  K := K

/-- **Liouville kernel volume scaling:** one step of the linear flow scales the Haar volume of
`Kern (linearFlowSys A t K)` by `exp (t * A.trace)`, and if `A.trace < 0` and `Kern` is
surjectively invariant with finite volume, then `μ (Kern) = 0`. -/
theorem liouville_kern_volume {n : ℕ} (μ : Measure (Fin n → ℝ)) [μ.IsAddHaarMeasure]
    (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (K : Set (Fin n → ℝ)) :
    μ (Matrix.toLin' (NormedSpace.exp (t • A)) '' Kern (linearFlowSys A t K)) =
      ENNReal.ofReal (Real.exp (t * A.trace)) * μ (Kern (linearFlowSys A t K)) :=
  Liouville.flow_volume μ A t (Kern (linearFlowSys A t K))

theorem liouville_kern_null {n : ℕ} (μ : Measure (Fin n → ℝ)) [μ.IsAddHaarMeasure]
    {A : Matrix (Fin n) (Fin n) ℝ} (htr : A.trace < 0) {t : ℝ} (ht : 0 < t)
    {K : Set (Fin n → ℝ)} (hfin : μ (Kern (linearFlowSys A t K)) ≠ ⊤)
    (hsurj : Matrix.toLin' (NormedSpace.exp (t • A)) '' Kern (linearFlowSys A t K) =
      Kern (linearFlowSys A t K)) :
    μ (Kern (linearFlowSys A t K)) = 0 :=
  Liouville.flow_invariant_null μ htr ht hfin hsurj

/-! ### 5. Variational free energy ↔ belief viability kernel -/

/-- State type of positive probability distributions on finite hidden states `X`. -/
abbrev PosDist (X : Type*) [Fintype X] := {q : X → ℝ // (∀ x, 0 < q x) ∧ ∑ x, q x = 1}

/-- Belief-updating system viable while variational free energy `F q p ≤ B`. -/
noncomputable def freeEnergySys {X : Type*} [Fintype X] (p : X → ℝ) (B : ℝ) :
    Sys (PosDist X) (PosDist X) Unit where
  F _ q' _ := q'
  adm _ := Set.univ
  K := {q | FreeEnergy.F q.1 p ≤ B}

/-- **Free-energy viability kernel:** for positive joint `p(·, y)`, the belief viability kernel
under free-energy budget `B` is nonempty **iff** `B` covers surprise `-log (Z p)`; at the exact
surprise boundary `B = -log (Z p)`, the viability kernel is the singleton `{post p}`. -/
theorem free_energy_kern_iff {X : Type*} [Fintype X] [Nonempty X] {p : X → ℝ}
    (hp : ∀ x, 0 < p x) (B : ℝ) :
    ((Kern (freeEnergySys p B)).Nonempty ↔ -log (FreeEnergy.Z p) ≤ B) ∧
    (∀ q : PosDist X, q ∈ Kern (freeEnergySys p (-log (FreeEnergy.Z p))) ↔
      q.1 = FreeEnergy.post p) := by
  have hpost_mem : ∀ q' : PosDist X, q'.1 = FreeEnergy.post p →
      q' ∈ Kern (freeEnergySys p (-log (FreeEnergy.Z p))) := by
    intro q' hq'
    refine ⟨{q'}, ⟨?_, ?_⟩, rfl⟩
    · rintro r hr
      rw [Set.mem_singleton_iff.mp hr]
      change FreeEnergy.F q'.1 p ≤ -log (FreeEnergy.Z p)
      rw [(FreeEnergy.F_eq_iff q'.2.1 hp q'.2.2).mpr hq']
    · rintro r hr
      rw [Set.mem_singleton_iff.mp hr]
      exact ⟨q', fun _ _ => rfl⟩
  let qpost : PosDist X := ⟨FreeEnergy.post p, FreeEnergy.post_pos hp, FreeEnergy.post_sum hp⟩
  constructor
  · constructor
    · rintro ⟨q, hq⟩
      have hK := (kern_inv _).1 hq
      change FreeEnergy.F q.1 p ≤ B at hK
      exact (FreeEnergy.F_ge q.2.1 hp q.2.2).trans hK
    · intro hB
      refine ⟨qpost, {qpost}, ⟨?_, ?_⟩, rfl⟩
      · rintro r rfl
        change FreeEnergy.F (FreeEnergy.post p) p ≤ B
        rw [(FreeEnergy.F_eq_iff qpost.2.1 hp qpost.2.2).mpr rfl]
        exact hB
      · rintro r rfl
        exact ⟨qpost, fun _ _ => rfl⟩
  · intro q
    constructor
    · intro hq
      have hK := (kern_inv _).1 hq
      change FreeEnergy.F q.1 p ≤ -log (FreeEnergy.Z p) at hK
      have hge := FreeEnergy.F_ge q.2.1 hp q.2.2
      exact (FreeEnergy.F_eq_iff q.2.1 hp q.2.2).mp (le_antisymm hK hge)
    · exact hpost_mem q

/-! ### 6. Fast–slow tracking ↔ viability kernel -/

/-- Discrete fast–slow tracking system: fast variable `x` relaxes toward slow target `y` at rate
`α`, while world perturbation `w ∈ [-L, L]` moves `y`; viable while `|x - y| ≤ X`. -/
def fastSlowSys (α L X : ℝ) : Sys (ℝ × ℝ) Unit ℝ where
  F s _ w := (s.1 + α * (s.2 - s.1), s.2 + w)
  adm _ := {w | |w| ≤ L}
  K := {s | |s.1 - s.2| ≤ X}

/-- **Fast–slow tracking viability kernel:** for `α ∈ (0, 1]` and `L ≤ α * X`, the entire
tracking band `|x - y| ≤ X` is viable (matching `FastSlowFlow.track_bound`'s `ε L ≤ X`). -/
theorem fast_slow_kern_eq {α L X : ℝ} (_hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hLX : L ≤ α * X) :
    Kern (fastSlowSys α L X) = {s | |s.1 - s.2| ≤ X} := by
  apply Set.Subset.antisymm (kern_inv _).1
  refine fun s hs => ⟨{s | |s.1 - s.2| ≤ X}, ⟨Set.Subset.rfl, ?_⟩, hs⟩
  intro st hst
  refine ⟨(), fun w hw => ?_⟩
  change |(st.1 + α * (st.2 - st.1)) - (st.2 + w)| ≤ X
  have heq : (st.1 + α * (st.2 - st.1)) - (st.2 + w) = (1 - α) * (st.1 - st.2) - w := by ring
  rw [heq]
  calc |(1 - α) * (st.1 - st.2) - w|
      ≤ |(1 - α) * (st.1 - st.2)| + |w| := abs_sub _ _
    _ = (1 - α) * |st.1 - st.2| + |w| := by rw [abs_mul, abs_of_nonneg (by linarith)]
    _ ≤ (1 - α) * X + L := add_le_add (mul_le_mul_of_nonneg_left hst (by linarith)) hw
    _ ≤ X := by linarith

/-! ### 7. Entropy production ↔ driven-network reserve viability kernel -/

/-- Driven chemical network with reserve `r` supplied at rate `g` and dissipated by entropy
production `σ(vp, vm)`; viable while `0 ≤ r`. -/
noncomputable def chemSupplySys {R : Type*} [Fintype R] (vp vm : R → ℝ) (g : ℝ) :
    Sys ℝ Unit Unit where
  F r _ _ := r + g - EntropyProduction.sigma vp vm
  adm _ := Set.univ
  K := {r | 0 ≤ r}

/-- **Entropy production viability threshold:** a positive-rate chemical network can sustain a
nonnegative reserve under supply `g` iff `σ(vp, vm) ≤ g`; at zero supply (`g = 0`) viability
holds iff the network is in detailed balance (`∀ r, vp r = vm r`). -/
theorem entropy_prod_kern_iff {R : Type*} [Fintype R] {vp vm : R → ℝ}
    (hp : ∀ r, 0 < vp r) (hm : ∀ r, 0 < vm r) (g : ℝ) :
    ((Kern (chemSupplySys vp vm g)).Nonempty ↔ EntropyProduction.sigma vp vm ≤ g) ∧
    ((Kern (chemSupplySys vp vm 0)).Nonempty ↔ ∀ r, vp r = vm r) := by
  have hmain : ∀ g' : ℝ, (Kern (chemSupplySys vp vm g')).Nonempty ↔
      EntropyProduction.sigma vp vm ≤ g' := by
    intro g'
    constructor
    · rintro ⟨r₀, hr₀⟩
      obtain ⟨z, _, h0, hz, hK⟩ :=
        (kern_iff_run (chemSupplySys vp vm g') (fun _ => Set.mem_univ _) r₀).mp hr₀
      by_contra hgt
      push Not at hgt
      have hgap : 0 < EntropyProduction.sigma vp vm - g' := by linarith
      have hlin : ∀ n : ℕ, z n = r₀ - (n : ℝ) * (EntropyProduction.sigma vp vm - g') := by
        intro n
        induction n with
        | zero => simpa using h0
        | succ n ih =>
          rw [hz n]
          change z n + g' - EntropyProduction.sigma vp vm = _
          rw [ih]; push_cast; ring
      obtain ⟨n, hn⟩ := exists_nat_gt (r₀ / (EntropyProduction.sigma vp vm - g'))
      have hmul : r₀ < (n : ℝ) * (EntropyProduction.sigma vp vm - g') := by
        have := (div_lt_iff₀ hgap).mp hn; linarith
      have hnn : 0 ≤ z n := hK n
      rw [hlin n] at hnn
      linarith
    · intro hle
      refine ⟨0, {r | 0 ≤ r}, ⟨Set.Subset.rfl, ?_⟩, (le_rfl : (0 : ℝ) ≤ 0)⟩
      intro r hr
      have hr0 : 0 ≤ r := hr
      refine ⟨(), fun _ _ => ?_⟩
      change 0 ≤ r + g' - EntropyProduction.sigma vp vm
      linarith
  refine ⟨hmain g, ?_⟩
  rw [hmain 0]
  constructor
  · intro hle
    exact (EntropyProduction.sigma_eq_zero hp hm).mp
      (le_antisymm hle (EntropyProduction.sigma_nonneg hp hm))
  · intro heq
    rw [(EntropyProduction.sigma_eq_zero hp hm).mpr heq]

/-! ### 8. Autocatalytic RAF sets ↔ persistence viability kernel -/

/-- One pruning step retaining only reactions whose reactants and at least one catalyst are
generated from food `F` by `R`. -/
def rafPrune {M ρ : Type*} (F : Set M) (reac prod cat : ρ → Set M) (R : Set ρ) : Set ρ :=
  {r ∈ R | reac r ⊆ Autocatalytic.cl F reac prod R ∧
    ∃ c ∈ cat r, c ∈ Autocatalytic.cl F reac prod R}

/-- Persistence system on reaction subsets `R ⊆ T` paired with target `R₀`: state `(R, R₀)`
evolves by pruning unsupported reactions while keeping `R₀ ⊆ R ⊆ T`. -/
def rafSys {M ρ : Type*} (F : Set M) (reac prod cat : ρ → Set M) (T : Set ρ) :
    Sys (Set ρ × Set ρ) Unit Unit where
  F s _ _ := (rafPrune F reac prod cat s.1, s.2)
  adm _ := Set.univ
  K := {s | s.2 ⊆ s.1 ∧ s.1 ⊆ T}

/-- **Autocatalytic RAF = persistent viability kernel:** `(R, R)` lies in `Kern (rafSys F ... T)`
**iff** `R ⊆ T` and `R` is a RAF; consequently, the union of all persistent reaction sets in `Kern`
is exactly the Hordijk–Steel maximal RAF `maxRAF F reac prod cat T`. -/
theorem raf_kern_iff {M ρ : Type*} (F : Set M) (reac prod cat : ρ → Set M) (T : Set ρ) :
    (∀ R : Set ρ, (R, R) ∈ Kern (rafSys F reac prod cat T) ↔
      R ⊆ T ∧ Autocatalytic.RAF F reac prod cat R) ∧
    ⋃₀ {R : Set ρ | (R, R) ∈ Kern (rafSys F reac prod cat T)} =
      Autocatalytic.maxRAF F reac prod cat T := by
  have hiff : ∀ R : Set ρ, (R, R) ∈ Kern (rafSys F reac prod cat T) ↔
      R ⊆ T ∧ Autocatalytic.RAF F reac prod cat R := by
    intro R
    constructor
    · intro hK
      have h0 := (kern_inv _).1 hK
      obtain ⟨_, hstep⟩ := (kern_inv _).2 (R, R) hK
      have h1 := (kern_inv _).1 (hstep () (Set.mem_univ _))
      refine ⟨h0.2, fun r hr => ?_⟩
      have hmem : r ∈ rafPrune F reac prod cat R := h1.1 hr
      exact hmem.2
    · rintro ⟨hRT, hRAF⟩
      have hfix : rafPrune F reac prod cat R = R := by
        ext r
        simp only [rafPrune, Set.mem_ofPred_eq, and_iff_left_iff_imp]
        exact hRAF r
      refine ⟨{(R, R)}, ⟨?_, ?_⟩, rfl⟩
      · rintro _ rfl; exact ⟨Set.Subset.rfl, hRT⟩
      · rintro _ rfl
        refine ⟨(), fun _ _ => ?_⟩
        show (rafPrune F reac prod cat R, R) = (R, R)
        rw [hfix]
  refine ⟨hiff, ?_⟩
  unfold Autocatalytic.maxRAF
  congr 1
  ext R
  exact hiff R

end OWRV.ClassicalKernelBridges
