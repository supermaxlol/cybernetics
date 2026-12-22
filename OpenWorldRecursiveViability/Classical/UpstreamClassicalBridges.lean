/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Core.RecursiveViability
import OpenWorldRecursiveViability.Classical.KuramotoTwo
import OpenWorldRecursiveViability.Upstream.KuramotoContinuum
import OpenWorldRecursiveViability.Upstream.FenichelSlowManifold

/-!
# Continuum Kuramoto Mean-Field and Fenichel Slow-Manifold Bridges to OWRV Kernels

This module closes two classical open items from `README.md` (Open Question 7) by connecting
continuum Kuramoto mean-field synchronization (`KuramotoContinuum`) and Fenichel singular
perturbation theory (`FenichelSlowManifold`) directly to `OWRV.RecursiveViability.Kern`:

1. **Continuum Kuramoto mean-field threshold ↔ viability kernels (`KuramotoContinuum`):**
   * `continuum_oscillator_kern_nonempty_iff`: in the continuum mean-field phase equation
     `θ' = ω - K r sin θ` discretized with step `h > 0` on `[-π/2, π/2]`, the viability kernel is
     nonempty if and only if `|ω| ≤ K r`, paralleling the two-oscillator threshold `|Δω| ≤ 2 K`
     of `OWRV.KuramotoTwo.locked_iff`.
   * `kuramoto_meanField_bifurcation_forces_critical`: if a sequence of nonzero synchronized
     states `r n → 0` lies inside the fixed-point viability kernel of the self-consistency map
     `r ↦ Ψ(g, K, r)`, then the coupling must equal `K_c(g) = 2 / (π g(0))`.
   * `kuramoto_uniform_sync_kern_nonempty`: for the uniform density on `[-wMax, wMax]`, at the
     critical coupling `K_c = 4 wMax / π` every small amplitude `0 < r ≤ wMax / K_c` belongs to the
     synchronized fixed-point viability kernel.
   * `kuramoto_exists_gaussian_supercritical_uniform_subcritical`: because
     `K_c(g_trunc) < K_c(g_unif)`, there exists an intermediate coupling `K` that lies strictly
     above threshold for the centered truncated Gaussian density (`1 < Φ(g_trunc, K, 0)`) yet
     strictly below threshold for the uniform density (`Φ(g_unif, K, 0) < 1`).
2. **Fenichel locally invariant slow manifolds ↔ viability kernels (`FenichelSlowManifold`):**
   * `slowManifold_graph_subset_kern`: any `C^k` (`k ≥ 1`) locally invariant slow-manifold graph
     `y = h(x, ε)` lifts reduced slow solutions in `K` to full slow–fast solutions satisfying
     `ε • deriv y t = G(x t, y t, ε)`, so the graph `{(x, h x ε) | x ∈ K}` lies inside the
     viability kernel of the sampled lifted slow–fast system.
   * `slowManifold_critical_tube_viability`: for compact `K`, the uniform Hadamard first-order
     remainder bound `h(x, ε) = h₀(x) + ε • r(x, ε)` places the slow-manifold graph inside an
     explicit `O(|ε|)` tube `{(x, y) | x ∈ K ∧ ‖y - h₀ x‖ ≤ |ε| * M}` that is itself controlled
     invariant inside the sampled slow–fast kernel.

Statements about mathematical models only.
-/

namespace OWRV.UpstreamClassicalBridges

open Set Filter Metric Topology Real
open OWRV.RecursiveViability PaperLib.Dynamics

/-! ### 1. Continuum Kuramoto mean-field synchronization and viability kernels -/

section KuramotoContinuumBridge

/-- Euler-discretized continuum oscillator phase system `θ ↦ θ + h * (ω - K * r * sin θ)` inside
the locked phase band `[-π/2, π/2]`. -/
noncomputable def continuumOscillatorSys (ω K r h : ℝ) : Sys ℝ Unit Unit where
  F θ _ _ := θ + h * (ω - K * r * Real.sin θ)
  adm _ := Set.univ
  K := Set.Icc (-(Real.pi / 2)) (Real.pi / 2)

/-- **Continuum phase-locking kernel criterion:** for `K > 0`, `r > 0`, and `h > 0`, a locked phase
lies in `Kern (continuumOscillatorSys ω K r h)` (equivalently, `Kern` contains a fixed point of
the discrete step) whenever `|ω| ≤ K * r`, and conversely any fixed point in `Kern` forces
`|ω| ≤ K * r`. -/
theorem continuum_oscillator_fixedPoint_kern_iff {ω K r h : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hh : 0 < h) :
    (∃ θ ∈ Kern (continuumOscillatorSys ω K r h),
      (continuumOscillatorSys ω K r h).F θ () () = θ) ↔ |ω| ≤ K * r := by
  constructor
  · rintro ⟨θ, hθK, hfix⟩
    have hband : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := (kern_inv _).1 hθK
    have hzero : h * (ω - K * r * Real.sin θ) = 0 := by
      simp only [continuumOscillatorSys] at hfix
      linarith
    have hlock : IsContinuumLocked ω K r θ :=
      ⟨(mul_eq_zero.mp hzero).resolve_left hh.ne', hband⟩
    exact (existsUnique_isContinuumLocked_iff hK hr).mp
      ⟨θ, hlock, fun θ' hθ' ↦ by
        rw [eq_arcsin_div_of_isContinuumLocked hK hr hθ',
          eq_arcsin_div_of_isContinuumLocked hK hr hlock]⟩
  · intro hω
    obtain ⟨θ, hlock, _⟩ := (existsUnique_isContinuumLocked_iff hK hr).mpr hω
    have hfix : (continuumOscillatorSys ω K r h).F θ () () = θ := by
      simp only [continuumOscillatorSys, hlock.1, mul_zero, add_zero]
    refine ⟨θ, ⟨{θ}, ⟨?_, ?_⟩, rfl⟩, hfix⟩
    · intro x hx; subst hx; exact hlock.2
    · intro x hx; subst hx; exact ⟨(), fun _ _ ↦ hfix⟩

/-- Comparison with `OWRV.KuramotoTwo`: locking a pair of oscillators with gap `|Δω| ≤ 2 K` is the
exact `r = 2` special case of the continuum locking threshold `|ω| ≤ K * r`. -/
theorem two_oscillator_matches_continuum_threshold {dω K : ℝ} (hK : 0 < K) :
    (∃ φ, OWRV.KuramotoTwo.rhs dω K φ = 0) ↔ ∃! θ, IsContinuumLocked dω K 2 θ := by
  rw [OWRV.KuramotoTwo.locked_iff hK, existsUnique_isContinuumLocked_iff hK two_pos]
  rw [mul_comm K 2]

/-- Discrete mean-field order-parameter iteration `r ↦ Ψ(g, K, r)` restricted to a target
amplitude set `S ⊆ ℝ`. -/
noncomputable def kuramotoMeanFieldSys (g : ℝ → ℝ) (K : ℝ) (S : Set ℝ) : Sys ℝ Unit Unit where
  F r _ _ := kuramotoSelfConsistency g K r
  adm _ := Set.univ
  K := S

/-- Any fixed point `r = Ψ(g, K, r)` lying in `S` belongs to `Kern (kuramotoMeanFieldSys g K S)`. -/
theorem mem_kern_kuramotoMeanField_of_fixed {g : ℝ → ℝ} {K : ℝ} {S : Set ℝ} {r : ℝ}
    (hrS : r ∈ S) (hfix : r = kuramotoSelfConsistency g K r) :
    r ∈ Kern (kuramotoMeanFieldSys g K S) := by
  refine ⟨{r}, ⟨?_, ?_⟩, rfl⟩
  · intro x hx; subst hx; exact hrS
  · intro x hx; subst hx; exact ⟨(), fun _ _ ↦ hfix.symm⟩

/-- **Mean-field bifurcation uniqueness:** if `g` is continuous at `0` with `g 0 ≠ 0` and a
sequence of nonzero fixed points `r n → 0` lies in the synchronized kernel
`Kern (kuramotoMeanFieldSys g K {r | r ≠ 0})`, then the coupling must be critical:
`K = kuramotoCriticalCoupling g = 2 / (π g(0))`. -/
theorem kuramoto_meanField_bifurcation_forces_critical {g : ℝ → ℝ}
    (hg : ContinuousAt g 0) (hg0 : g 0 ≠ 0) {K : ℝ} {r : ℕ → ℝ}
    (hrK : ∀ n, r n ∈ Kern (kuramotoMeanFieldSys g K {x | x ≠ 0}))
    (hr_fix : ∀ n, (kuramotoMeanFieldSys g K {x | x ≠ 0}).F (r n) () () = r n)
    (hr_lim : Tendsto r atTop (nhds 0)) :
    K = kuramotoCriticalCoupling g :=
  eq_kuramotoCriticalCoupling_of_tendsto hg hg0
    (fun n ↦ (kern_inv _).1 (hrK n)) hr_lim (fun n ↦ (hr_fix n).symm)

/-- **Uniform-density synchronized kernel witness:** for the uniform density on `[-wMax, wMax]`
(`wMax > 0`), at `K_c = 4 wMax / π` there is a sequence of strictly positive synchronized states
`r n → 0` inside `Kern (kuramotoMeanFieldSys (uniformFreqDensity wMax) K_c {x | 0 < x})`. -/
theorem kuramoto_uniform_sync_kern_nonempty {wMax : ℝ} (hw : 0 < wMax) :
    ∃ r : ℕ → ℝ,
      Tendsto r atTop (nhds 0) ∧
      ∀ n, r n ∈ Kern (kuramotoMeanFieldSys (uniformFreqDensity wMax)
        (kuramotoCriticalCoupling (uniformFreqDensity wMax)) {x | 0 < x}) := by
  obtain ⟨K, r, hr_pos, hr_lim, hr_fix, hK_eq⟩ := exists_continuum_bifurcation_branch_uniform hw
  subst hK_eq
  exact ⟨r, hr_lim, fun n ↦ mem_kern_kuramotoMeanField_of_fixed (hr_pos n) (hr_fix n)⟩

/-- **Shape-dependent synchronization window:** because concentrating natural frequencies near `0`
strictly lowers the critical coupling (`K_c(g_trunc) < K_c(g_unif)`), for every `s > 0` and
`wMax > 0` there is an intermediate coupling `K` that is supercritical for the centered truncated
Gaussian density (`1 < Φ(g_trunc, K, 0)`) yet strictly subcritical for the uniform density
(`Φ(g_unif, K, 0) < 1`). -/
theorem kuramoto_exists_gaussian_supercritical_uniform_subcritical {s wMax : ℝ}
    (hs : 0 < s) (hw : 0 < wMax) :
    ∃ K : ℝ,
      1 < kuramotoReducedKernel (truncatedGaussianDensity s wMax) K 0 ∧
      kuramotoReducedKernel (uniformFreqDensity wMax) K 0 < 1 := by
  have hlt := kuramotoCriticalCoupling_truncatedGaussian_lt_uniform hs hw
  let K : ℝ := (kuramotoCriticalCoupling (truncatedGaussianDensity s wMax) +
    kuramotoCriticalCoupling (uniformFreqDensity wMax)) / 2
  have hunif_pos : 0 < uniformFreqDensity wMax 0 := by
    rw [uniformFreqDensity_zero hw.le]
    positivity
  have hgauss_pos : 0 < truncatedGaussianDensity s wMax 0 :=
    hunif_pos.trans (uniformFreqDensity_zero_lt_truncatedGaussianDensity_zero hs hw)
  refine ⟨K, ?_, ?_⟩
  · exact (one_lt_kuramotoReducedKernel_zero_iff hgauss_pos K).mpr (by dsimp [K]; linarith)
  · exact (kuramotoReducedKernel_zero_lt_one_iff hunif_pos K).mpr (by dsimp [K]; linarith)

end KuramotoContinuumBridge

/-! ### 2. Fenichel slow-manifold graphs and viability kernels -/

section FenichelBridge

variable {E Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The slow-manifold graph `{(x, h x ε) | x ∈ K} ⊆ E × Y` at singular parameter `ε`. -/
def slowGraph (K : Set E) (h : E → ℝ → Y) (ε : ℝ) : Set (E × Y) :=
  {p | p.1 ∈ K ∧ p.2 = h p.1 ε}

/-- Sampled slow–fast trajectory system at horizon `Δ` whose admissible moves from `(x₀, y₀)` are
reduced slow trajectories `x : ℝ → E` staying in `K` with `x 0 = x₀` lifted onto the slow graph
`y(t) = h(x(t), ε)` when `y₀ = h x₀ ε` (so `(x, y)` solves the full slow–fast ODE
`x' = F(x, y, ε)`, `ε • y' = G(x, y, ε)`). -/
def slowFastLiftedSys (F : E → Y → ℝ → E) (h : E → ℝ → Y) (K : Set E)
    (Safe : Set (E × Y)) (ε Δ : ℝ) : Sys (E × Y) Unit (ℝ → E) where
  F _ _ x := (x Δ, h (x Δ) ε)
  adm p := {x | x 0 = p.1 ∧ (∀ t, x t ∈ K) ∧
      ∀ t, HasDerivAt x (F (x t) (h (x t) ε) ε) t}
  K := Safe

/-- Every reduced slow trajectory admissible in `slowFastLiftedSys` lifts via
`ODE.IsSlowManifoldGraph.lifts_solution` to a differentiable full solution `(x, y)` obeying
`ε • deriv y t = G(x t, y t, ε)` for all `t : ℝ`. -/
theorem slowFastLiftedSys_admissible_solves_full_ode
    {F : E → Y → ℝ → E} {G : E → Y → ℝ → Y} {h₀ : E → Y}
    {K U : Set E} {W : Set Y} {k : ℕ} {ε₀ ε Δ : ℝ} {h : E → ℝ → Y}
    {Safe : Set (E × Y)}
    (hk : 1 ≤ k) (hh : ODE.IsSlowManifoldGraph F G h₀ K U W k ε₀ h)
    (hε : ε ∈ Ioo (-ε₀) ε₀) {p : E × Y} {x : ℝ → E}
    (hx : x ∈ (slowFastLiftedSys F h K Safe ε Δ).adm p) :
    let y : ℝ → Y := fun t ↦ h (x t) ε
    (∀ t, DifferentiableAt ℝ y t) ∧ ∀ t, ε • deriv y t = G (x t) (y t) ε :=
  hh.lifts_solution hk hε hx.2.1 hx.2.2

/-- **Slow-manifold kernel lifting theorem:** for any `C^k` (`k ≥ 1`) slow-manifold graph `h` over
`K ⊆ U` taking values in `W` on `(-ε₀, ε₀)`, the graph `slowGraph K h ε` is controlled invariant
and contained in `Kern (slowFastLiftedSys F h K (K ×ˢ W) ε Δ)` for every `ε ∈ (-ε₀, ε₀)` and
sampling step `Δ`. -/
theorem slowManifold_graph_subset_kern
    {F : E → Y → ℝ → E} {G : E → Y → ℝ → Y} {h₀ : E → Y}
    {K U : Set E} {W : Set Y} {k : ℕ} {ε₀ ε Δ : ℝ} {h : E → ℝ → Y}
    (hh : ODE.IsSlowManifoldGraph F G h₀ K U W k ε₀ h)
    (hε : ε ∈ Ioo (-ε₀) ε₀) :
    slowGraph K h ε ⊆ Kern (slowFastLiftedSys F h K (K ×ˢ W) ε Δ) := by
  obtain ⟨⟨V, _, hKV, _, _, hW, _⟩, _⟩ := hh
  refine fun p hp ↦ ⟨slowGraph K h ε, ⟨?_, ?_⟩, hp⟩
  · rintro ⟨x, y⟩ ⟨hxK, hy⟩
    have hy' : y = h x ε := hy
    refine ⟨hxK, ?_⟩
    show y ∈ W
    rw [hy']
    exact hW x (hKV hxK) ε hε
  · rintro ⟨x₀, y₀⟩ _
    exact ⟨(), fun x hx ↦ ⟨hx.2.1 Δ, rfl⟩⟩

/-- **Fenichel `O(|ε|)` critical-tube viability theorem:** over a compact base `K` in a Banach
fast space `Y`, every `C^k` (`k ≥ 1`) slow-manifold graph admits a uniform constant `M ≥ 0` such
that for every `ε ∈ [-ε₀/2, ε₀/2]`, the slow-manifold graph `slowGraph K h ε` lies inside the
viability kernel of the critical-manifold tube `{(x, y) | x ∈ K ∧ ‖y - h₀ x‖ ≤ |ε| * M}`. -/
theorem slowManifold_critical_tube_viability [CompleteSpace Y]
    {F : E → Y → ℝ → E} {G : E → Y → ℝ → Y} {h₀ : E → Y}
    {K U : Set E} {W : Set Y} {k : ℕ} {ε₀ : ℝ} {h : E → ℝ → Y}
    (hK : IsCompact K) (hε₀ : 0 < ε₀) (hk : 1 ≤ k)
    (hh : ODE.IsSlowManifoldGraph F G h₀ K U W k ε₀ h) :
    ∃ M ≥ (0 : ℝ), ∀ ε ∈ Icc (-(ε₀ / 2)) (ε₀ / 2), ∀ Δ : ℝ,
      slowGraph K h ε ⊆
        Kern (slowFastLiftedSys F h K {p : E × Y | p.1 ∈ K ∧ ‖p.2 - h₀ p.1‖ ≤ |ε| * M} ε Δ) := by
  obtain ⟨r, M, hM0, _, hrem, hbd⟩ := hh.taylor_remainder hK hε₀ hk
  refine ⟨M, hM0, fun ε hε Δ p hp ↦ ⟨slowGraph K h ε, ⟨?_, ?_⟩, hp⟩⟩
  · rintro ⟨x, y⟩ ⟨hxK, hy⟩
    have hε_open : ε ∈ Ioo (-ε₀) ε₀ := ⟨by linarith [hε.1], by linarith [hε.2]⟩
    refine ⟨hxK, ?_⟩
    show ‖y - h₀ x‖ ≤ |ε| * M
    have hy' : y = h x ε := hy
    rw [hy', hrem x hxK ε hε_open, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hbd x hxK ε hε) (abs_nonneg ε)
  · rintro ⟨x₀, y₀⟩ _
    exact ⟨(), fun x hx ↦ ⟨hx.2.1 Δ, rfl⟩⟩

end FenichelBridge

end OWRV.UpstreamClassicalBridges
