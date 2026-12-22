/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Dynamics/Flow/Kuramoto/Continuum.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Continuum Kuramoto Mean-Field Theory and Critical Coupling

This module develops the continuum mean-field synchronization theory for the Kuramoto model with
natural frequency distribution $g : \mathbb{R} \to \mathbb{R}$ under standard Lean axioms:

1. **Phase-locked oscillator branches**: the locking condition
   $\omega - K r \sin\theta = 0$ on $\theta \in [-\pi / 2, \pi / 2]$
   (`PaperLib.Dynamics.IsContinuumLocked`), existence and uniqueness of the locked phase
   $\theta^*(\omega) = \arcsin(\omega / (Kr))$ on $|\omega| \le K r$ for $K > 0$ and $r > 0$,
   and the radical representation of $\cos(\theta^*)$.
2. **Self-consistency equation and locked-population order parameter**: the continuum
   self-consistency map `PaperLib.Dynamics.kuramotoSelfConsistency` and reduced kernel
   `PaperLib.Dynamics.kuramotoReducedKernel`, continuity and nonnegativity properties, and the
   exact complex locked-population order-parameter integral identity
   $$
     \int_{-Kr}^{Kr} e^{i \arcsin(\omega / (Kr))} g(\omega)\,d\omega
     = K r \int_{-\pi/2}^{\pi/2} \cos^2\theta \, g(K r \sin\theta)\,d\theta
   $$
   for continuous even frequency densities $g$, proved via oddness cancellation of the imaginary
   part and trigonometric change of variables $\omega = K r \sin\theta$.
3. **Critical coupling and $r \to 0$ bifurcation limit**: the critical coupling
   $K_c = 2 / (\pi g(0))$ (`PaperLib.Dynamics.kuramotoCriticalCoupling`), evaluation of the
   reduced kernel at $r = 0$, and the rigorous $r \to 0$ bifurcation limit showing that any
   sequence of nonzero solutions $r_n \to 0$ of $r_n = \Psi(K, r_n)$ forces $K = K_c$.
4. **Uniform frequency distribution**: `PaperLib.Dynamics.uniformFreqDensity` on
   $[-w_{\max}, w_{\max}]$, evenness, unit mass, exact linear self-consistency formula
   $\Psi(K, r) = \frac{\pi K}{4 w_{\max}} r$ for $0 \le K r \le w_{\max}$, and critical coupling
   $K_c = 4 w_{\max} / \pi$.
5. **Centered truncated Gaussian distribution**: `PaperLib.Dynamics.truncatedGaussianNorm` and
   `PaperLib.Dynamics.truncatedGaussianDensity` on $[-w_{\max}, w_{\max}]$, normalization
   positivity, evenness, unit mass, continuity at $0$, strict central-density comparison
   $g_{\mathrm{unif}}(0) < g_{\mathrm{trunc}}(0)$, and strict critical-coupling comparison
   $K_c(g_{\mathrm{trunc}}) < K_c(g_{\mathrm{unif}})$ for all $s > 0$ and $w_{\max} > 0$.

## Main definitions

- `PaperLib.Dynamics.IsContinuumLocked`: phase-locking condition $\omega - K r \sin\theta = 0$ on
  $[-\pi / 2, \pi / 2]$.
- `PaperLib.Dynamics.kuramotoSelfConsistency`: continuum Kuramoto self-consistency operator
  $\Psi(g, K, r)$.
- `PaperLib.Dynamics.kuramotoReducedKernel`: reduced bifurcation kernel $\Phi(g, K, r)$.
- `PaperLib.Dynamics.kuramotoCriticalCoupling`: critical coupling threshold
  $K_c(g) = 2 / (\pi g(0))$.
- `PaperLib.Dynamics.uniformFreqDensity`: centered uniform frequency density on
  $[-w_{\max}, w_{\max}]$.
- `PaperLib.Dynamics.truncatedGaussianNorm` and `PaperLib.Dynamics.truncatedGaussianDensity`:
  normalization constant and centered truncated Gaussian frequency density on
  $[-w_{\max}, w_{\max}]$.

## Main results

- `PaperLib.Dynamics.existsUnique_isContinuumLocked_iff`,
  `PaperLib.Dynamics.cos_arcsin_div_eq_sqrt`: existence, uniqueness, and cosine radical formula
  for locked phases.
- `PaperLib.Dynamics.continuous_kuramotoReducedKernel`,
  `PaperLib.Dynamics.continuous_kuramotoSelfConsistency`,
  `PaperLib.Dynamics.continuumOrderIntegral_eq_selfConsistency`: continuity and complex
  order-parameter integral representation.
- `PaperLib.Dynamics.kuramotoReducedKernel_zero`,
  `PaperLib.Dynamics.kuramotoReducedKernel_zero_eq_one_iff`,
  `PaperLib.Dynamics.one_lt_kuramotoReducedKernel_zero_iff`,
  `PaperLib.Dynamics.kuramotoReducedKernel_zero_lt_one_iff`,
  `PaperLib.Dynamics.eq_kuramotoCriticalCoupling_of_tendsto`: reduced-kernel threshold
  characterizations and rigorous $r \to 0$ bifurcation limit.
- `PaperLib.Dynamics.integral_uniformFreqDensity_eq_one`,
  `PaperLib.Dynamics.kuramotoCriticalCoupling_uniformFreqDensity`,
  `PaperLib.Dynamics.kuramotoReducedKernel_uniformFreqDensity`,
  `PaperLib.Dynamics.kuramotoSelfConsistency_uniformFreqDensity`,
  `PaperLib.Dynamics.exists_continuum_bifurcation_branch_uniform`: exact formulas and nontrivial
  bifurcation branch for the uniform density.
- `PaperLib.Dynamics.integral_truncatedGaussianDensity_eq_one`,
  `PaperLib.Dynamics.uniformFreqDensity_zero_lt_truncatedGaussianDensity_zero`,
  `PaperLib.Dynamics.kuramotoCriticalCoupling_truncatedGaussian_lt_uniform`: normalization and
  strict critical-coupling comparison between centered truncated Gaussian and uniform densities.

## References

- Yoshiki Kuramoto, *Chemical Oscillations, Waves, and Turbulence*, Springer, 1984.
  doi:10.1007/978-3-642-69689-3
- Steven H. Strogatz, *Nonlinear Dynamics and Chaos*, CRC Press, 2018.
  doi:10.1201/9780429492563
- Steven H. Strogatz and Renato E. Mirollo, "Stability of incoherence in a population of coupled
  oscillators", *Journal of Statistical Physics*, 1991. doi:10.1007/bf01029202
- Steven H. Strogatz, "From Kuramoto to Crawford: exploring the onset of synchronization in
  populations of coupled oscillators", *Physica D: Nonlinear Phenomena*, 2000.
  doi:10.1016/s0167-2789(00)00094-4
- Hayato Chiba, "A proof of the Kuramoto conjecture for a bifurcation structure of the
  infinite-dimensional Kuramoto model", *Ergodic Theory and Dynamical Systems*, 2013.
  doi:10.1017/etds.2013.68
-/


open MeasureTheory

namespace PaperLib.Dynamics

/-! ### Phase-locked oscillator branches -/

section LockedPhases

/-- Continuum Kuramoto phase-locking condition $\omega - K r \sin\theta = 0$ on the stable
phase branch $\theta \in [-\pi / 2, \pi / 2]$ for natural frequency $\omega$, coupling strength
$K$, and order-parameter amplitude $r$. -/
def IsContinuumLocked (ω K r θ : ℝ) : Prop :=
  ω - K * r * Real.sin θ = 0 ∧ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)

/-- Unfolding characterization of `PaperLib.Dynamics.IsContinuumLocked`. -/
theorem isContinuumLocked_iff (ω K r θ : ℝ) :
    IsContinuumLocked ω K r θ ↔
      ω - K * r * Real.sin θ = 0 ∧ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
  Iff.rfl

/-- Zero detuning ($\omega = 0$) is always phase-locked at $\theta = 0$. -/
theorem isContinuumLocked_zero_freq (K r : ℝ) :
    IsContinuumLocked 0 K r 0 := by
  refine ⟨by simp, ?_⟩
  exact ⟨neg_nonpos.mpr Real.pi_div_two_pos.le, Real.pi_div_two_pos.le⟩

/-- For $K > 0$, $r > 0$, and $|\omega| \le K r$, the principal inverse-sine phase
$\theta^* = \arcsin(\omega / (K r))$ satisfies `PaperLib.Dynamics.IsContinuumLocked`. -/
theorem isContinuumLocked_arcsin_div {ω K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hω : |ω| ≤ K * r) :
    IsContinuumLocked ω K r (Real.arcsin (ω / (K * r))) := by
  refine ⟨?_, Real.arcsin_mem_Icc _⟩
  have hKr : 0 < K * r := mul_pos hK hr
  have hdiv : |ω / (K * r)| ≤ 1 := by
    rw [abs_div, abs_of_pos hKr]
    exact (div_le_one hKr).mpr hω
  obtain ⟨hlo, hhi⟩ := abs_le.mp hdiv
  rw [Real.sin_arcsin hlo hhi]
  field_simp [hKr.ne']
  ring

/-- For $K > 0$ and $r > 0$, any phase $\theta$ satisfying `PaperLib.Dynamics.IsContinuumLocked`
equals $\arcsin(\omega / (K r))$. -/
theorem eq_arcsin_div_of_isContinuumLocked {ω K r θ : ℝ} (hK : 0 < K) (hr : 0 < r)
    (h : IsContinuumLocked ω K r θ) :
    θ = Real.arcsin (ω / (K * r)) := by
  rw [isContinuumLocked_iff] at h
  have hKr : 0 < K * r := mul_pos hK hr
  have hsin : Real.sin θ = ω / (K * r) := by
    rw [eq_div_iff hKr.ne']
    linarith [h.1]
  exact (Real.arcsin_eq_of_sin_eq hsin h.2).symm

/-- Existence and uniqueness of a phase-locked angle $\theta \in [-\pi / 2, \pi / 2]$: for $K > 0$
and $r > 0$, a unique locked phase exists if and only if $|\omega| \le K r$, with unique witness
$\theta^* = \arcsin(\omega / (K r))$. -/
theorem existsUnique_isContinuumLocked_iff {ω K r : ℝ} (hK : 0 < K) (hr : 0 < r) :
    (∃! θ, IsContinuumLocked ω K r θ) ↔ |ω| ≤ K * r := by
  constructor
  · rintro ⟨θ, hlock, _⟩
    rw [isContinuumLocked_iff] at hlock
    have hω : ω = K * r * Real.sin θ := by linarith [hlock.1]
    rw [hω, abs_mul, abs_of_pos (mul_pos hK hr)]
    exact mul_le_of_le_one_right (mul_pos hK hr).le (Real.abs_sin_le_one θ)
  · intro hω
    exact ⟨Real.arcsin (ω / (K * r)), isContinuumLocked_arcsin_div hK hr hω,
      fun θ hθ ↦ eq_arcsin_div_of_isContinuumLocked hK hr hθ⟩

/-- Radical expression for $\cos(\arcsin(\omega / (K r)))$ when $K > 0$ and $r > 0$:
$$
  \cos\left(\arcsin\left(\frac{\omega}{K r}\right)\right)
  = \frac{\sqrt{(K r)^2 - \omega^2}}{K r}.
$$ -/
theorem cos_arcsin_div_eq_sqrt {ω K r : ℝ} (hK : 0 < K) (hr : 0 < r) :
    Real.cos (Real.arcsin (ω / (K * r))) = Real.sqrt ((K * r) ^ 2 - ω ^ 2) / (K * r) := by
  have hKr : 0 < K * r := mul_pos hK hr
  have hsub : 1 - (ω / (K * r)) ^ 2 = ((K * r) ^ 2 - ω ^ 2) / (K * r) ^ 2 := by
    field_simp [hKr.ne']
  rw [Real.cos_arcsin, hsub, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hKr.le]

end LockedPhases

/-! ### Self-consistency equation and locked-population order-parameter integral -/

section SelfConsistency

/-- Continuum Kuramoto self-consistency operator
$$
  \Psi(g, K, r) = K r \int_{-\pi / 2}^{\pi / 2} \cos^2\theta \, g(K r \sin\theta)\,d\theta
$$
for natural frequency distribution $g$, coupling strength $K$, and order-parameter amplitude $r$. -/
noncomputable def kuramotoSelfConsistency (g : ℝ → ℝ) (K r : ℝ) : ℝ :=
  K * r * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos θ ^ 2 * g (K * r * Real.sin θ)

/-- Unfolding identity for `PaperLib.Dynamics.kuramotoSelfConsistency`. -/
theorem kuramotoSelfConsistency_def (g : ℝ → ℝ) (K r : ℝ) :
    kuramotoSelfConsistency g K r =
      K * r * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos θ ^ 2 * g (K * r * Real.sin θ) := by
  unfold kuramotoSelfConsistency
  rfl

/-- Reduced continuum Kuramoto bifurcation kernel
$$
  \Phi(g, K, r) = K \int_{-\pi / 2}^{\pi / 2} \cos^2\theta \, g(K r \sin\theta)\,d\theta,
$$
satisfying $\Psi(g, K, r) = r \, \Phi(g, K, r)$. -/
noncomputable def kuramotoReducedKernel (g : ℝ → ℝ) (K r : ℝ) : ℝ :=
  K * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos θ ^ 2 * g (K * r * Real.sin θ)

/-- Unfolding identity for `PaperLib.Dynamics.kuramotoReducedKernel`. -/
theorem kuramotoReducedKernel_def (g : ℝ → ℝ) (K r : ℝ) :
    kuramotoReducedKernel g K r =
      K * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos θ ^ 2 * g (K * r * Real.sin θ) := by
  unfold kuramotoReducedKernel
  rfl

/-- At zero coupling ($K = 0$), `PaperLib.Dynamics.kuramotoSelfConsistency` vanishes. -/
@[simp]
theorem kuramotoSelfConsistency_zero_coupling (g : ℝ → ℝ) (r : ℝ) :
    kuramotoSelfConsistency g 0 r = 0 := by
  simp [kuramotoSelfConsistency_def]

/-- At zero order parameter ($r = 0$), `PaperLib.Dynamics.kuramotoSelfConsistency` vanishes. -/
@[simp]
theorem kuramotoSelfConsistency_zero_order (g : ℝ → ℝ) (K : ℝ) :
    kuramotoSelfConsistency g K 0 = 0 := by
  simp [kuramotoSelfConsistency_def]

/-- At zero coupling ($K = 0$), `PaperLib.Dynamics.kuramotoReducedKernel` vanishes. -/
@[simp]
theorem kuramotoReducedKernel_zero_coupling (g : ℝ → ℝ) (r : ℝ) :
    kuramotoReducedKernel g 0 r = 0 := by
  simp [kuramotoReducedKernel_def]

/-- Factorization $\Psi(g, K, r) = r \, \Phi(g, K, r)$ separating the trivial $r = 0$ branch
from the nontrivial bifurcation branch $\Phi(g, K, r) = 1$. -/
theorem kuramotoSelfConsistency_eq_mul_reducedKernel (g : ℝ → ℝ) (K r : ℝ) :
    kuramotoSelfConsistency g K r = r * kuramotoReducedKernel g K r := by
  rw [kuramotoSelfConsistency_def, kuramotoReducedKernel_def]
  ring

/-- Nonnegativity of `PaperLib.Dynamics.kuramotoReducedKernel` when $g \ge 0$ and $K \ge 0$. -/
theorem kuramotoReducedKernel_nonneg {g : ℝ → ℝ} (hg : ∀ ω, 0 ≤ g ω) {K : ℝ} (hK : 0 ≤ K)
    (r : ℝ) :
    0 ≤ kuramotoReducedKernel g K r := by
  rw [kuramotoReducedKernel_def]
  refine mul_nonneg hK (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦ ?_)
  exact mul_nonneg (sq_nonneg _) (hg _)

/-- Nonnegativity of `PaperLib.Dynamics.kuramotoSelfConsistency` when $g \ge 0$, $K \ge 0$, and
$r \ge 0$. -/
theorem kuramotoSelfConsistency_nonneg {g : ℝ → ℝ} (hg : ∀ ω, 0 ≤ g ω) {K r : ℝ} (hK : 0 ≤ K)
    (hr : 0 ≤ r) :
    0 ≤ kuramotoSelfConsistency g K r := by
  rw [kuramotoSelfConsistency_eq_mul_reducedKernel]
  exact mul_nonneg hr (kuramotoReducedKernel_nonneg hg hK r)

/-- For a continuous frequency density $g$, the reduced kernel $r \mapsto \Phi(g, K, r)$ is
continuous on $\mathbb{R}$. -/
theorem continuous_kuramotoReducedKernel {g : ℝ → ℝ} (hg : Continuous g) (K : ℝ) :
    Continuous (fun r ↦ kuramotoReducedKernel g K r) := by
  rw [continuous_iff_continuousAt]
  intro r₀
  let R : ℝ := |K| * (|r₀| + 1)
  have hR : 0 ≤ R := by positivity
  have hne : (Set.Icc (-R) R).Nonempty := ⟨0, neg_nonpos.mpr hR, hR⟩
  obtain ⟨M, _, hM⟩ := isCompact_Icc.exists_isMaxOn hne hg.norm.continuousOn
  let F : ℝ → ℝ → ℝ := fun r θ ↦ Real.cos θ ^ 2 * g (K * r * Real.sin θ)
  have hF_meas : ∀ r, AEStronglyMeasurable (F r)
      (volume.restrict (Set.uIoc (-(Real.pi / 2)) (Real.pi / 2))) :=
    fun r ↦ (by fun_prop : Continuous (F r)).aestronglyMeasurable
  have h_bound : ∀ᶠ r in nhds r₀, ∀ᵐ θ ∂volume,
      θ ∈ Set.uIoc (-(Real.pi / 2)) (Real.pi / 2) → ‖F r θ‖ ≤ ‖g M‖ := by
    filter_upwards [Metric.ball_mem_nhds r₀ zero_lt_one] with r hr
    refine Filter.Eventually.of_forall fun θ _ ↦ ?_
    have hr_abs : |r| ≤ |r₀| + 1 := by
      have h1 : |r| - |r₀| ≤ |r - r₀| := abs_sub_abs_le_abs_sub r r₀
      have h2 : |r - r₀| < 1 := by simpa [Real.dist_eq] using hr
      linarith
    have harg : |K * r * Real.sin θ| ≤ R := by
      calc
        |K * r * Real.sin θ| = |K| * |r| * |Real.sin θ| := by simp [abs_mul]
        _ ≤ |K| * (|r₀| + 1) * 1 := by
          gcongr
          exact Real.abs_sin_le_one θ
        _ = R := mul_one R
    have hleM : ‖g (K * r * Real.sin θ)‖ ≤ ‖g M‖ := hM (abs_le.mp harg)
    calc
      ‖F r θ‖ = Real.cos θ ^ 2 * ‖g (K * r * Real.sin θ)‖ := by
        dsimp [F]
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      _ ≤ 1 * ‖g M‖ := by
        gcongr
        exact Real.cos_sq_le_one θ
      _ = ‖g M‖ := one_mul _
  have h_cont : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (-(Real.pi / 2)) (Real.pi / 2) →
      ContinuousAt (fun r ↦ F r θ) r₀ :=
    Filter.Eventually.of_forall fun θ _ ↦ (by fun_prop : Continuous fun r ↦ F r θ).continuousAt
  have hint := intervalIntegral.continuousAt_of_dominated_interval
    (Filter.Eventually.of_forall hF_meas) h_bound intervalIntegrable_const h_cont
  change ContinuousAt (fun r ↦ K * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), F r θ) r₀
  exact (continuousAt_const (y := K)).mul hint

/-- For a continuous frequency density $g$, the self-consistency map
$r \mapsto \Psi(g, K, r)$ is continuous on $\mathbb{R}$. -/
theorem continuous_kuramotoSelfConsistency {g : ℝ → ℝ} (hg : Continuous g) (K : ℝ) :
    Continuous (fun r ↦ kuramotoSelfConsistency g K r) := by
  simp_rw [kuramotoSelfConsistency_eq_mul_reducedKernel]
  exact continuous_id.mul (continuous_kuramotoReducedKernel hg K)

private lemma integral_neg_to_self_of_odd {f : ℝ → ℝ} (hf : ∀ x, f (-x) = -f x) (a : ℝ) :
    ∫ x in (-a)..a, f x = 0 := by
  have h1 : (∫ x in (-a)..a, f x) = -∫ x in (-a)..a, f x := by
    calc
      (∫ x in (-a)..a, f x) = ∫ x in (-a)..a, -f (-x) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [hf, neg_neg]
      _ = -∫ x in (-a)..a, f (-x) := intervalIntegral.integral_neg
      _ = -∫ x in (-a)..(-(-a)), f x := by rw [intervalIntegral.integral_comp_neg]
      _ = -∫ x in (-a)..a, f x := by rw [neg_neg]
  linarith

/-- Complex locked-population order-parameter integral identity: for an even, continuous
frequency density $g$ and $K > 0$, $r > 0$, the integral over locked frequencies
$\omega \in [-K r, K r]$ equals the real self-consistency value
`PaperLib.Dynamics.kuramotoSelfConsistency g K r`:
$$
  \int_{-K r}^{K r} e^{i \arcsin(\omega / (K r))} g(\omega)\,d\omega
  = K r \int_{-\pi / 2}^{\pi / 2} \cos^2\theta \, g(K r \sin\theta)\,d\theta.
$$ -/
theorem continuumOrderIntegral_eq_selfConsistency {g : ℝ → ℝ}
    (hg_even : Function.Even g) (hg_cont : Continuous g) {K r : ℝ} (hK : 0 < K) (hr : 0 < r) :
    (∫ ω in (-(K * r))..(K * r),
      Complex.exp (Complex.I * (Real.arcsin (ω / (K * r)) : ℂ)) * (g ω : ℂ)) =
      (kuramotoSelfConsistency g K r : ℂ) := by
  have hKr : 0 < K * r := mul_pos hK hr
  let c : ℝ → ℝ := fun ω ↦ Real.cos (Real.arcsin (ω / (K * r))) * g ω
  let s : ℝ → ℝ := fun ω ↦ Real.sin (Real.arcsin (ω / (K * r))) * g ω
  have hc_cont : Continuous c := by fun_prop
  have hs_cont : Continuous s := by fun_prop
  have heq : (fun ω : ℝ ↦
      Complex.exp (Complex.I * (Real.arcsin (ω / (K * r)) : ℂ)) * (g ω : ℂ)) =
      fun ω : ℝ ↦ (c ω : ℂ) + (s ω : ℂ) * Complex.I := by
    funext ω
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast [c, s]
    ring
  have him_zero : ∫ ω in (-(K * r))..(K * r), s ω = 0 := by
    refine integral_neg_to_self_of_odd (fun ω ↦ ?_) (K * r)
    simp only [s, neg_div, Real.arcsin_neg, Real.sin_neg, hg_even.eq ω]
    ring
  have hre_eq : ∫ ω in (-(K * r))..(K * r), c ω = kuramotoSelfConsistency g K r := by
    have hsub := intervalIntegral.integral_comp_mul_deriv
      (a := -(Real.pi / 2)) (b := Real.pi / 2)
      (f := fun θ ↦ K * r * Real.sin θ) (f' := fun θ ↦ K * r * Real.cos θ)
      (fun θ _ ↦ (Real.hasDerivAt_sin θ).const_mul (K * r))
      (by fun_prop) hc_cont
    simp only [Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one] at hsub
    rw [← hsub, kuramotoSelfConsistency_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hdiv : (K * r * Real.sin θ) / (K * r) = Real.sin θ := by
      field_simp [hKr.ne']
    simp only [Function.comp_apply, c, hdiv, Real.arcsin_sin' hθ]
    ring
  have hre_int : IntervalIntegrable (fun ω ↦ (c ω : ℂ)) volume (-(K * r)) (K * r) :=
    (Complex.continuous_ofReal.comp hc_cont).intervalIntegrable _ _
  have him_int : IntervalIntegrable (fun ω ↦ (s ω : ℂ) * Complex.I)
      volume (-(K * r)) (K * r) :=
    ((Complex.continuous_ofReal.comp hs_cont).mul continuous_const).intervalIntegrable _ _
  rw [heq, intervalIntegral.integral_add hre_int him_int,
    intervalIntegral.integral_mul_const Complex.I (fun ω ↦ (s ω : ℂ)),
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    hre_eq, him_zero, Complex.ofReal_zero, zero_mul, add_zero]

end SelfConsistency

/-! ### Critical coupling and bifurcation limit -/

section CriticalCoupling

/-- Continuum Kuramoto critical coupling strength
$$
  K_c(g) = \frac{2}{\pi g(0)}
$$
for a symmetric unimodal frequency distribution $g$. -/
noncomputable def kuramotoCriticalCoupling (g : ℝ → ℝ) : ℝ :=
  2 / (Real.pi * g 0)

/-- Unfolding identity for `PaperLib.Dynamics.kuramotoCriticalCoupling`. -/
theorem kuramotoCriticalCoupling_def (g : ℝ → ℝ) :
    kuramotoCriticalCoupling g = 2 / (Real.pi * g 0) := by
  unfold kuramotoCriticalCoupling
  rfl

/-- Positivity of `PaperLib.Dynamics.kuramotoCriticalCoupling g` when $g(0) > 0$. -/
theorem kuramotoCriticalCoupling_pos {g : ℝ → ℝ} (hg : 0 < g 0) :
    0 < kuramotoCriticalCoupling g :=
  div_pos zero_lt_two (mul_pos Real.pi_pos hg)

/-- Evaluation of `PaperLib.Dynamics.kuramotoReducedKernel` at $r = 0$:
$\Phi(g, K, 0) = \frac{\pi}{2} K g(0)$. -/
@[simp]
theorem kuramotoReducedKernel_zero (g : ℝ → ℝ) (K : ℝ) :
    kuramotoReducedKernel g K 0 = (Real.pi / 2) * K * g 0 := by
  rw [kuramotoReducedKernel_def]
  simp only [mul_zero, zero_mul, intervalIntegral.integral_mul_const, integral_cos_sq,
    Real.cos_pi_div_two, Real.cos_neg]
  ring

/-- Critical-coupling threshold characterization at $r = 0$: when $g(0) \ne 0$,
$\Phi(g, K, 0) = 1$ if and only if $K = K_c(g)$. -/
theorem kuramotoReducedKernel_zero_eq_one_iff {g : ℝ → ℝ} (hg : g 0 ≠ 0) (K : ℝ) :
    kuramotoReducedKernel g K 0 = 1 ↔ K = kuramotoCriticalCoupling g := by
  rw [kuramotoReducedKernel_zero, kuramotoCriticalCoupling_def]
  constructor <;> intro h
  · rw [eq_div_iff (mul_ne_zero Real.pi_ne_zero hg)]
    calc
      K * (Real.pi * g 0) = 2 * ((Real.pi / 2) * K * g 0) := by ring
      _ = 2 * 1 := by rw [h]
      _ = 2 := mul_one 2
  · rw [h]
    field_simp [Real.pi_ne_zero, hg]

/-- Supercritical instability condition at $r = 0$: when $g(0) > 0$,
$1 < \Phi(g, K, 0)$ if and only if $K_c(g) < K$. -/
theorem one_lt_kuramotoReducedKernel_zero_iff {g : ℝ → ℝ} (hg : 0 < g 0) (K : ℝ) :
    1 < kuramotoReducedKernel g K 0 ↔ kuramotoCriticalCoupling g < K := by
  rw [kuramotoReducedKernel_zero, kuramotoCriticalCoupling_def]
  have hpi : 0 < Real.pi * g 0 := mul_pos Real.pi_pos hg
  rw [div_lt_iff₀ hpi]
  constructor <;> intro h <;> linarith

/-- Subcritical stability condition at $r = 0$: when $g(0) > 0$,
$\Phi(g, K, 0) < 1$ if and only if $K < K_c(g)$. -/
theorem kuramotoReducedKernel_zero_lt_one_iff {g : ℝ → ℝ} (hg : 0 < g 0) (K : ℝ) :
    kuramotoReducedKernel g K 0 < 1 ↔ K < kuramotoCriticalCoupling g := by
  rw [kuramotoReducedKernel_zero, kuramotoCriticalCoupling_def]
  have hpi : 0 < Real.pi * g 0 := mul_pos Real.pi_pos hg
  rw [lt_div_iff₀ hpi]
  constructor <;> intro h <;> linarith

/-- Rigorous $r \to 0$ bifurcation limit: if $g$ is continuous at $0$ with $g(0) \ne 0$ and
$r : \mathbb{N} \to \mathbb{R}$ is a sequence of nonzero solutions to the self-consistency equation
$r_n = \Psi(g, K, r_n)$ converging to $0$, then $K = K_c(g)$. -/
theorem eq_kuramotoCriticalCoupling_of_tendsto {g : ℝ → ℝ}
    (hg : ContinuousAt g 0) (hg0 : g 0 ≠ 0) {K : ℝ} {r : ℕ → ℝ}
    (hr_ne : ∀ n, r n ≠ 0) (hr_lim : Filter.Tendsto r Filter.atTop (nhds 0))
    (hfix : ∀ n, r n = kuramotoSelfConsistency g K (r n)) :
    K = kuramotoCriticalCoupling g := by
  have hker : ∀ n, kuramotoReducedKernel g K (r n) = 1 := by
    intro n
    have h := hfix n
    rw [kuramotoSelfConsistency_eq_mul_reducedKernel] at h
    exact (mul_left_cancel₀ (hr_ne n) (by simpa using h)).symm
  let F : ℕ → ℝ → ℝ := fun n θ ↦ Real.cos θ ^ 2 * g (K * r n * Real.sin θ)
  have hF_int_ne : ∀ n, (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), F n θ) ≠ 0 := by
    intro n h0
    have h1 := hker n
    rw [kuramotoReducedKernel_def] at h1
    change K * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), F n θ = 1 at h1
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  have hF_meas : ∀ n, AEStronglyMeasurable (F n)
      (volume.restrict (Set.uIoc (-(Real.pi / 2)) (Real.pi / 2))) :=
    fun n ↦ (intervalIntegral.intervalIntegrable_of_integral_ne_zero
      (hF_int_ne n)).aestronglyMeasurable_restrict_uIoc
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg 1 zero_lt_one
  have hKr_lim : Filter.Tendsto (fun n ↦ K * r n) Filter.atTop (nhds 0) := by
    simpa using hr_lim.const_mul K
  have h_bound : ∀ᶠ n in Filter.atTop, ∀ᵐ θ ∂volume,
      θ ∈ Set.uIoc (-(Real.pi / 2)) (Real.pi / 2) → ‖F n θ‖ ≤ |g 0| + 1 := by
    filter_upwards [hKr_lim.eventually (Metric.ball_mem_nhds 0 hδ_pos)] with n hn
    refine Filter.Eventually.of_forall fun θ _ ↦ ?_
    have hdist : dist (K * r n * Real.sin θ) 0 < δ := by
      calc
        dist (K * r n * Real.sin θ) 0 = |K * r n| * |Real.sin θ| := by
          simp [abs_mul]
        _ ≤ |K * r n| * 1 := by
          gcongr
          exact Real.abs_sin_le_one θ
        _ = dist (K * r n) 0 := by simp
        _ < δ := hn
    have hg_bound : |g (K * r n * Real.sin θ)| ≤ |g 0| + 1 := by
      have h1 : |g (K * r n * Real.sin θ) - g 0| < 1 := by
        simpa [Real.dist_eq] using hδ hdist
      have h2 : |g (K * r n * Real.sin θ)| - |g 0| ≤ |g (K * r n * Real.sin θ) - g 0| :=
        abs_sub_abs_le_abs_sub _ _
      linarith
    calc
      ‖F n θ‖ = Real.cos θ ^ 2 * |g (K * r n * Real.sin θ)| := by
        dsimp [F]
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      _ ≤ 1 * (|g 0| + 1) := by
        gcongr
        exact Real.cos_sq_le_one θ
      _ = |g 0| + 1 := one_mul _
  have h_lim : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (-(Real.pi / 2)) (Real.pi / 2) →
      Filter.Tendsto (fun n ↦ F n θ) Filter.atTop (nhds (Real.cos θ ^ 2 * g 0)) := by
    refine Filter.Eventually.of_forall fun θ _ ↦ ?_
    have harg : Filter.Tendsto (fun n ↦ K * r n * Real.sin θ) Filter.atTop (nhds 0) := by
      simpa using hKr_lim.mul_const (Real.sin θ)
    exact tendsto_const_nhds.mul (hg.tendsto.comp harg)
  have hint_lim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ |g 0| + 1) (Filter.Eventually.of_forall hF_meas) h_bound
    intervalIntegrable_const h_lim
  have hker_lim : Filter.Tendsto (fun n ↦ kuramotoReducedKernel g K (r n)) Filter.atTop
      (nhds (kuramotoReducedKernel g K 0)) := by
    have h := (tendsto_const_nhds (x := K)).mul hint_lim
    simpa [kuramotoReducedKernel_def, F] using h
  have hker_zero : kuramotoReducedKernel g K 0 = 1 :=
    tendsto_nhds_unique hker_lim (by simp [hker])
  exact (kuramotoReducedKernel_zero_eq_one_iff hg0 K).mp hker_zero

end CriticalCoupling

/-! ### Uniform frequency distribution -/

section UniformDensity

/-- Centered uniform natural frequency density on $[-w_{\max}, w_{\max}]$:
$$
  g_{\mathrm{unif}}(\omega) =
  \begin{cases}
    (2 w_{\max})^{-1} & \text{if } \omega \in [-w_{\max}, w_{\max}], \\
    0 & \text{otherwise.}
  \end{cases}
$$ -/
noncomputable def uniformFreqDensity (wMax ω : ℝ) : ℝ :=
  if ω ∈ Set.Icc (-wMax) wMax then (2 * wMax)⁻¹ else 0

/-- Unfolding identity for `PaperLib.Dynamics.uniformFreqDensity`. -/
theorem uniformFreqDensity_def (wMax ω : ℝ) :
    uniformFreqDensity wMax ω =
      if ω ∈ Set.Icc (-wMax) wMax then (2 * wMax)⁻¹ else 0 := by
  unfold uniformFreqDensity
  rfl

/-- Evaluation of `PaperLib.Dynamics.uniformFreqDensity` inside $[-w_{\max}, w_{\max}]$. -/
@[simp]
theorem uniformFreqDensity_of_mem_Icc {wMax ω : ℝ} (hω : ω ∈ Set.Icc (-wMax) wMax) :
    uniformFreqDensity wMax ω = (2 * wMax)⁻¹ := by
  simp [uniformFreqDensity_def, hω]

/-- Evaluation of `PaperLib.Dynamics.uniformFreqDensity` outside $[-w_{\max}, w_{\max}]$. -/
@[simp]
theorem uniformFreqDensity_of_notMem_Icc {wMax ω : ℝ} (hω : ω ∉ Set.Icc (-wMax) wMax) :
    uniformFreqDensity wMax ω = 0 := by
  simp [uniformFreqDensity_def, hω]

private lemma neg_mem_Icc_iff (wMax ω : ℝ) :
    -ω ∈ Set.Icc (-wMax) wMax ↔ ω ∈ Set.Icc (-wMax) wMax := by
  simp only [Set.mem_Icc]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Symmetry: `PaperLib.Dynamics.uniformFreqDensity wMax` is an even function of $\omega$. -/
theorem even_uniformFreqDensity (wMax : ℝ) :
    Function.Even (uniformFreqDensity wMax) := by
  intro ω
  simp only [uniformFreqDensity_def, neg_mem_Icc_iff]

/-- Central value $g_{\mathrm{unif}}(0) = (2 w_{\max})^{-1}$ for $w_{\max} \ge 0$. -/
theorem uniformFreqDensity_zero {wMax : ℝ} (hw : 0 ≤ wMax) :
    uniformFreqDensity wMax 0 = (2 * wMax)⁻¹ :=
  uniformFreqDensity_of_mem_Icc ⟨neg_nonpos.mpr hw, hw⟩

/-- Nonnegativity of `PaperLib.Dynamics.uniformFreqDensity wMax` for $w_{\max} \ge 0$. -/
theorem uniformFreqDensity_nonneg {wMax : ℝ} (hw : 0 ≤ wMax) (ω : ℝ) :
    0 ≤ uniformFreqDensity wMax ω := by
  rw [uniformFreqDensity_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- Continuity of `PaperLib.Dynamics.uniformFreqDensity wMax` at $\omega = 0$ for $w_{\max} > 0$. -/
theorem continuousAt_uniformFreqDensity_zero {wMax : ℝ} (hw : 0 < wMax) :
    ContinuousAt (uniformFreqDensity wMax) 0 := by
  have hev : uniformFreqDensity wMax =ᶠ[nhds 0] fun _ ↦ (2 * wMax)⁻¹ := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hw) hw] with ω hω
    exact uniformFreqDensity_of_mem_Icc (Set.Ioo_subset_Icc_self hω)
  exact continuousAt_const.congr_of_eventuallyEq hev

/-- Normalization: $\int_{-\infty}^{\infty} g_{\mathrm{unif}}(\omega)\,d\omega = 1$ for
$w_{\max} > 0$. -/
theorem integral_uniformFreqDensity_eq_one {wMax : ℝ} (hw : 0 < wMax) :
    ∫ ω, uniformFreqDensity wMax ω = 1 := by
  have hind : uniformFreqDensity wMax =
      Set.indicator (Set.Icc (-wMax) wMax) (fun _ ↦ (2 * wMax)⁻¹) := by
    funext ω
    simp [uniformFreqDensity_def, Set.indicator]
  rw [hind, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
  field_simp [hw.ne']
  ring

/-- Exact critical coupling $K_c = 4 w_{\max} / \pi$ for the uniform frequency distribution on
$[-w_{\max}, w_{\max}]$ with $w_{\max} > 0$. -/
theorem kuramotoCriticalCoupling_uniformFreqDensity {wMax : ℝ} (hw : 0 < wMax) :
    kuramotoCriticalCoupling (uniformFreqDensity wMax) = 4 * wMax / Real.pi := by
  rw [kuramotoCriticalCoupling_def, uniformFreqDensity_zero hw.le]
  field_simp [Real.pi_ne_zero, hw.ne']
  norm_num

/-- Exact reduced kernel $\Phi(g_{\mathrm{unif}}, K, r) = \frac{\pi K}{4 w_{\max}}$ on the
partial-locking (support-interior) regime $0 \le K r \le w_{\max}$. -/
theorem kuramotoReducedKernel_uniformFreqDensity {wMax K r : ℝ} (hw : 0 < wMax)
    (hKr0 : 0 ≤ K * r) (hKrw : K * r ≤ wMax) :
    kuramotoReducedKernel (uniformFreqDensity wMax) K r = Real.pi * K / (4 * wMax) := by
  rw [kuramotoReducedKernel_def]
  have hcongr : (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      Real.cos θ ^ 2 * uniformFreqDensity wMax (K * r * Real.sin θ)) =
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos θ ^ 2 * (2 * wMax)⁻¹ := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have habs : |K * r * Real.sin θ| ≤ wMax := by
      calc
        |K * r * Real.sin θ| = (K * r) * |Real.sin θ| := by
          rw [abs_mul, abs_of_nonneg hKr0]
        _ ≤ (K * r) * 1 := by
          gcongr
          exact Real.abs_sin_le_one θ
        _ = K * r := mul_one _
        _ ≤ wMax := hKrw
    rw [uniformFreqDensity_of_mem_Icc (abs_le.mp habs)]
  rw [hcongr, intervalIntegral.integral_mul_const, integral_cos_sq]
  simp only [Real.cos_pi_div_two, Real.cos_neg]
  field_simp [hw.ne']
  ring

/-- Exact linear self-consistency formula on the partial-locking (support-interior) regime
$0 \le K r \le w_{\max}$:
$$
  \Psi(g_{\mathrm{unif}}, K, r) = \frac{\pi K}{4 w_{\max}} r.
$$ -/
theorem kuramotoSelfConsistency_uniformFreqDensity {wMax K r : ℝ} (hw : 0 < wMax)
    (hKr0 : 0 ≤ K * r) (hKrw : K * r ≤ wMax) :
    kuramotoSelfConsistency (uniformFreqDensity wMax) K r = (Real.pi * K / (4 * wMax)) * r := by
  rw [kuramotoSelfConsistency_eq_mul_reducedKernel,
    kuramotoReducedKernel_uniformFreqDensity hw hKr0 hKrw]
  ring

end UniformDensity

/-! ### Centered truncated Gaussian distribution and critical-coupling comparison -/

section TruncatedGaussian

/-- Normalization constant
$$
  Z(s, w_{\max}) = \int_{-w_{\max}}^{w_{\max}} \exp\!\left(-\frac{\omega^2}{2 s^2}\right) d\omega
$$
for the centered truncated Gaussian frequency distribution on $[-w_{\max}, w_{\max}]$. -/
noncomputable def truncatedGaussianNorm (s wMax : ℝ) : ℝ :=
  ∫ ω in (-wMax)..wMax, Real.exp (-(ω ^ 2 / (2 * s ^ 2)))

/-- Unfolding identity for `PaperLib.Dynamics.truncatedGaussianNorm`. -/
theorem truncatedGaussianNorm_def (s wMax : ℝ) :
    truncatedGaussianNorm s wMax =
      ∫ ω in (-wMax)..wMax, Real.exp (-(ω ^ 2 / (2 * s ^ 2))) := by
  unfold truncatedGaussianNorm
  rfl

/-- Centered truncated Gaussian frequency density on $[-w_{\max}, w_{\max}]$:
$$
  g_{\mathrm{trunc}}(\omega) =
  \begin{cases}
    Z(s, w_{\max})^{-1} \exp\!\left(-\frac{\omega^2}{2 s^2}\right)
      & \text{if } \omega \in [-w_{\max}, w_{\max}], \\
    0 & \text{otherwise.}
  \end{cases}
$$ -/
noncomputable def truncatedGaussianDensity (s wMax ω : ℝ) : ℝ :=
  if ω ∈ Set.Icc (-wMax) wMax then
    Real.exp (-(ω ^ 2 / (2 * s ^ 2))) / truncatedGaussianNorm s wMax
  else 0

/-- Unfolding identity for `PaperLib.Dynamics.truncatedGaussianDensity`. -/
theorem truncatedGaussianDensity_def (s wMax ω : ℝ) :
    truncatedGaussianDensity s wMax ω =
      if ω ∈ Set.Icc (-wMax) wMax then
        Real.exp (-(ω ^ 2 / (2 * s ^ 2))) / truncatedGaussianNorm s wMax
      else 0 := by
  unfold truncatedGaussianDensity
  rfl

/-- Evaluation of `PaperLib.Dynamics.truncatedGaussianDensity` inside $[-w_{\max}, w_{\max}]$. -/
@[simp]
theorem truncatedGaussianDensity_of_mem_Icc {s wMax ω : ℝ}
    (hω : ω ∈ Set.Icc (-wMax) wMax) :
    truncatedGaussianDensity s wMax ω =
      Real.exp (-(ω ^ 2 / (2 * s ^ 2))) / truncatedGaussianNorm s wMax := by
  simp [truncatedGaussianDensity_def, hω]

/-- Evaluation of `PaperLib.Dynamics.truncatedGaussianDensity` outside $[-w_{\max}, w_{\max}]$. -/
@[simp]
theorem truncatedGaussianDensity_of_notMem_Icc {s wMax ω : ℝ}
    (hω : ω ∉ Set.Icc (-wMax) wMax) :
    truncatedGaussianDensity s wMax ω = 0 := by
  simp [truncatedGaussianDensity_def, hω]

/-- Positivity of the normalization constant `PaperLib.Dynamics.truncatedGaussianNorm s wMax` for
$w_{\max} > 0$. -/
theorem truncatedGaussianNorm_pos (s : ℝ) {wMax : ℝ} (hw : 0 < wMax) :
    0 < truncatedGaussianNorm s wMax := by
  rw [truncatedGaussianNorm_def]
  have hint : IntervalIntegrable (fun ω : ℝ ↦ Real.exp (-(ω ^ 2 / (2 * s ^ 2))))
      volume (-wMax) wMax :=
    (by fun_prop : Continuous fun ω : ℝ ↦ Real.exp (-(ω ^ 2 / (2 * s ^ 2)))).intervalIntegrable
      _ _
  exact intervalIntegral.intervalIntegral_pos_of_pos hint (fun ω ↦ Real.exp_pos _) (by linarith)

/-- Symmetry: `PaperLib.Dynamics.truncatedGaussianDensity s wMax` is an even function of
$\omega$. -/
theorem even_truncatedGaussianDensity (s wMax : ℝ) :
    Function.Even (truncatedGaussianDensity s wMax) := by
  intro ω
  simp only [truncatedGaussianDensity_def, neg_mem_Icc_iff, neg_sq]

/-- Nonnegativity of `PaperLib.Dynamics.truncatedGaussianDensity s wMax` for $w_{\max} > 0$. -/
theorem truncatedGaussianDensity_nonneg (s : ℝ) {wMax : ℝ} (hw : 0 < wMax) (ω : ℝ) :
    0 ≤ truncatedGaussianDensity s wMax ω := by
  rw [truncatedGaussianDensity_def]
  split_ifs
  · exact div_nonneg (Real.exp_pos _).le (truncatedGaussianNorm_pos s hw).le
  · exact le_rfl

/-- Central value $g_{\mathrm{trunc}}(0) = Z(s, w_{\max})^{-1}$ for $w_{\max} \ge 0$. -/
theorem truncatedGaussianDensity_zero (s : ℝ) {wMax : ℝ} (hw : 0 ≤ wMax) :
    truncatedGaussianDensity s wMax 0 = (truncatedGaussianNorm s wMax)⁻¹ := by
  rw [truncatedGaussianDensity_of_mem_Icc ⟨neg_nonpos.mpr hw, hw⟩]
  simp [one_div]

/-- Normalization: $\int_{-\infty}^{\infty} g_{\mathrm{trunc}}(\omega)\,d\omega = 1$ for
$w_{\max} > 0$. -/
theorem integral_truncatedGaussianDensity_eq_one (s : ℝ) {wMax : ℝ} (hw : 0 < wMax) :
    ∫ ω, truncatedGaussianDensity s wMax ω = 1 := by
  let f : ℝ → ℝ := fun ω ↦ Real.exp (-(ω ^ 2 / (2 * s ^ 2))) / truncatedGaussianNorm s wMax
  have hind : truncatedGaussianDensity s wMax = Set.indicator (Set.Icc (-wMax) wMax) f := by
    funext ω
    simp [truncatedGaussianDensity_def, f, Set.indicator]
  rw [hind, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -wMax ≤ wMax)]
  simp only [f, intervalIntegral.integral_div, ← truncatedGaussianNorm_def]
  exact div_self (truncatedGaussianNorm_pos s hw).ne'

/-- Continuity of `PaperLib.Dynamics.truncatedGaussianDensity s wMax` at $\omega = 0$ for
$w_{\max} > 0$. -/
theorem continuousAt_truncatedGaussianDensity_zero (s : ℝ) {wMax : ℝ} (hw : 0 < wMax) :
    ContinuousAt (truncatedGaussianDensity s wMax) 0 := by
  let f : ℝ → ℝ := fun ω ↦ Real.exp (-(ω ^ 2 / (2 * s ^ 2))) / truncatedGaussianNorm s wMax
  have hf_cont : Continuous f := by fun_prop
  have hev : truncatedGaussianDensity s wMax =ᶠ[nhds 0] f := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hw) hw] with ω hω
    exact truncatedGaussianDensity_of_mem_Icc (Set.Ioo_subset_Icc_self hω)
  exact hf_cont.continuousAt.congr_of_eventuallyEq hev

/-- Strict normalization comparison $Z(s, w_{\max}) < 2 w_{\max}$ for $s > 0$ and
$w_{\max} > 0$, since the Gaussian weight is at most $1$ everywhere and strictly less than $1$ away
from $0$. -/
theorem truncatedGaussianNorm_lt_two_mul {s wMax : ℝ} (hs : 0 < s) (hw : 0 < wMax) :
    truncatedGaussianNorm s wMax < 2 * wMax := by
  let f : ℝ → ℝ := fun ω ↦ Real.exp (-(ω ^ 2 / (2 * s ^ 2)))
  have hfc : ContinuousOn f (Set.Icc (-wMax) wMax) := (by fun_prop : Continuous f).continuousOn
  have hgc : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-wMax) wMax) := continuousOn_const
  have hle : ∀ ω ∈ Set.Ioc (-wMax) wMax, f ω ≤ 1 := by
    intro ω _
    rw [Real.exp_le_one_iff, neg_nonpos]
    positivity
  have hlt : ∃ c ∈ Set.Icc (-wMax) wMax, f c < 1 := by
    refine ⟨wMax, ⟨by linarith, le_rfl⟩, ?_⟩
    rw [Real.exp_lt_one_iff, neg_lt_zero]
    positivity
  have hint := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by linarith : -wMax < wMax) hfc hgc hle hlt
  rw [← truncatedGaussianNorm_def] at hint
  have hone : (∫ _ in (-wMax)..wMax, (1 : ℝ)) = 2 * wMax := by
    simp
    ring
  rwa [hone] at hint

/-- Strict central-density comparison $g_{\mathrm{unif}}(0) < g_{\mathrm{trunc}}(0)$ for
$s > 0$ and $w_{\max} > 0$. -/
theorem uniformFreqDensity_zero_lt_truncatedGaussianDensity_zero
    {s wMax : ℝ} (hs : 0 < s) (hw : 0 < wMax) :
    uniformFreqDensity wMax 0 < truncatedGaussianDensity s wMax 0 := by
  rw [uniformFreqDensity_zero hw.le, truncatedGaussianDensity_zero s hw.le]
  exact inv_strictAnti₀ (truncatedGaussianNorm_pos s hw) (truncatedGaussianNorm_lt_two_mul hs hw)

/-- Strict critical-coupling comparison $K_c(g_{\mathrm{trunc}}) < K_c(g_{\mathrm{unif}})$ for
$s > 0$ and $w_{\max} > 0$: concentrating frequency mass near $\omega = 0$ strictly lowers the
synchronization threshold relative to the uniform distribution on $[-w_{\max}, w_{\max}]$. -/
theorem kuramotoCriticalCoupling_truncatedGaussian_lt_uniform
    {s wMax : ℝ} (hs : 0 < s) (hw : 0 < wMax) :
    kuramotoCriticalCoupling (truncatedGaussianDensity s wMax) <
      kuramotoCriticalCoupling (uniformFreqDensity wMax) := by
  rw [kuramotoCriticalCoupling_def, kuramotoCriticalCoupling_def]
  have hunif_pos : 0 < uniformFreqDensity wMax 0 := by
    rw [uniformFreqDensity_zero hw.le]
    positivity
  have h0_lt := uniformFreqDensity_zero_lt_truncatedGaussianDensity_zero hs hw
  exact div_lt_div_of_pos_left zero_lt_two (mul_pos Real.pi_pos hunif_pos)
    (mul_lt_mul_of_pos_left h0_lt Real.pi_pos)

/-- Non-vacuity witness for the $r \to 0$ bifurcation limit on the uniform frequency density:
at $K = K_c(g_{\mathrm{unif}}) = 4 w_{\max} / \pi$, the sequence
$r_n = w_{\max} / (K (n + 1))$ consists of strictly positive solutions to $r_n = \Psi(g, K, r_n)$
converging to $0$, and `PaperLib.Dynamics.eq_kuramotoCriticalCoupling_of_tendsto` recovers
$K = K_c$. -/
theorem exists_continuum_bifurcation_branch_uniform {wMax : ℝ} (hw : 0 < wMax) :
    ∃ (K : ℝ) (r : ℕ → ℝ),
      (∀ n, 0 < r n) ∧
      Filter.Tendsto r Filter.atTop (nhds 0) ∧
      (∀ n, r n = kuramotoSelfConsistency (uniformFreqDensity wMax) K (r n)) ∧
      K = kuramotoCriticalCoupling (uniformFreqDensity wMax) := by
  let K : ℝ := kuramotoCriticalCoupling (uniformFreqDensity wMax)
  have hK_eq : K = 4 * wMax / Real.pi := kuramotoCriticalCoupling_uniformFreqDensity hw
  have hK_pos : 0 < K := by
    rw [hK_eq]
    positivity
  let r : ℕ → ℝ := fun n ↦ wMax / (K * ((n : ℝ) + 1))
  refine ⟨K, r, ?_, ?_, ?_, rfl⟩
  · intro n
    positivity
  · have hlim : Filter.Tendsto (fun n : ℕ ↦ K * ((n : ℝ) + 1)) Filter.atTop Filter.atTop := by
      have hn : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
      exact hn.const_mul_atTop hK_pos
    simpa [r] using tendsto_const_nhds.div_atTop hlim
  · intro n
    have hKr0 : 0 ≤ K * r n := by
      have hrn : 0 < r n := by positivity
      exact mul_nonneg hK_pos.le hrn.le
    have hKrw : K * r n ≤ wMax := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : wMax / ((n : ℝ) + 1) ≤ wMax := div_le_self hw.le hn1
      have hmul : K * r n = wMax / ((n : ℝ) + 1) := by
        simp only [r]
        field_simp [hK_pos.ne']
      linarith
    rw [kuramotoSelfConsistency_uniformFreqDensity hw hKr0 hKrw, hK_eq]
    field_simp [Real.pi_ne_zero, hw.ne']

end TruncatedGaussian

end PaperLib.Dynamics
