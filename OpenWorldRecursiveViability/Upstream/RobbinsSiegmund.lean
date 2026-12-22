/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Probability/StochasticApproximation/RobbinsSiegmund.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.LimitProcess

import Mathlib.Probability.Martingale.Convergence

/-!
# Nonnegative Almost-Supermartingales and the Robbins–Siegmund Theorem

This module formalizes Doob's almost-everywhere convergence of nonnegative real-valued
supermartingales, the Robbins–Siegmund almost-supermartingale quadruple predicate
`MeasureTheory.IsAlmostSupermartingale`, the stochastic Robbins–Siegmund convergence theorem
(eventwise, global almost-sure, and integrable-series specializations), and non-vacuity and
sharpness witnesses on the two-point fair-coin probability space over `Bool`:

1. **Nonnegative supermartingale convergence**
   (`MeasureTheory.Supermartingale.ae_tendsto_limitProcess_of_nonneg`,
   `MeasureTheory.Supermartingale.exists_nonneg_ae_tendsto`): any nonnegative real-valued
   supermartingale on a finite measure space is bounded in $L^1(\mu)$ by $\int Z_0\,d\mu$ and
   converges $\mu$-almost everywhere to its nonnegative limit process `ℱ.limitProcess Z μ`.
2. **Robbins–Siegmund almost-supermartingale quadruples**
   (`MeasureTheory.IsAlmostSupermartingale`, `MeasureTheory.isAlmostSupermartingale_iff`,
   projection and congruence lemmas, and
   `MeasureTheory.Supermartingale.isAlmostSupermartingale_zero`): four strongly adapted processes
   $(V, \beta, D, \xi)$ with $V_n \in L^1(\mu)$, $V_n, \beta_n, D_n, \xi_n \ge 0$ $\mu$-a.e., and
   $\mathbb{E}_\mu[V_{n+1} \mid \mathcal{F}_n] \le (1 + \beta_n) V_n - D_n + \xi_n$ $\mu$-a.e.
3. **Robbins–Siegmund almost-supermartingale convergence theorem**
   (`MeasureTheory.IsAlmostSupermartingale.ae_summable_and_exists_tendsto_on_event`,
   `MeasureTheory.IsAlmostSupermartingale.ae_summable_and_exists_tendsto`,
   `MeasureTheory.ae_summable_of_nonneg_of_summable_integral`,
   `MeasureTheory.IsAlmostSupermartingale.ae_summable_and_exists_tendsto_of_summable_integral`):
   via integrating-factor rescaling and predictable stopping-time localization at threshold $K$,
   for $\mu$-almost every $\omega$ with $\sum_n \beta_n(\omega) < \infty$ and
   $\sum_n \xi_n(\omega) < \infty$, the dissipation series $\sum_n D_n(\omega) < \infty$ is
   summable and $V_n(\omega)$ converges to a finite nonnegative limit—without any $L^1(\mu)$
   integrability assumption on $\beta$, $D$, or $\xi$.
4. **Non-vacuity and sharpness witnesses**
   (`MeasureTheory.exists_nontrivial_isAlmostSupermartingale_tendsto_zero`,
   `MeasureTheory.exists_isAlmostSupermartingale_tendsto_atTop_of_not_summable`,
   `MeasureTheory.not_isAlmostSupermartingale_three_pow`,
   `MeasureTheory.exists_isAlmostSupermartingale_and_not_isAlmostSupermartingale`) on `Bool`.

## Main declarations

* `MeasureTheory.Supermartingale.ae_tendsto_limitProcess_of_nonneg`,
  `MeasureTheory.Supermartingale.exists_nonneg_ae_tendsto`: almost-everywhere convergence of a
  nonnegative supermartingale on a finite measure space to its nonnegative `ℱ.limitProcess`.
* `MeasureTheory.IsAlmostSupermartingale`, `MeasureTheory.isAlmostSupermartingale_iff`:
  Robbins–Siegmund almost-supermartingale quadruple predicate and its characterization.
* `MeasureTheory.IsAlmostSupermartingale.stronglyAdapted_V`,
  `MeasureTheory.IsAlmostSupermartingale.stronglyAdapted_β`,
  `MeasureTheory.IsAlmostSupermartingale.stronglyAdapted_D`,
  `MeasureTheory.IsAlmostSupermartingale.stronglyAdapted_ξ`,
  `MeasureTheory.IsAlmostSupermartingale.integrable_V`,
  `MeasureTheory.IsAlmostSupermartingale.ae_nonneg_V`,
  `MeasureTheory.IsAlmostSupermartingale.ae_nonneg_β`,
  `MeasureTheory.IsAlmostSupermartingale.ae_nonneg_D`,
  `MeasureTheory.IsAlmostSupermartingale.ae_nonneg_ξ`,
  `MeasureTheory.IsAlmostSupermartingale.condExp_le`,
  `MeasureTheory.IsAlmostSupermartingale.congr`,
  `MeasureTheory.Supermartingale.isAlmostSupermartingale_zero`: API projections, a.e. congruence,
  and supermartingale embedding for `MeasureTheory.IsAlmostSupermartingale`.
* `MeasureTheory.IsAlmostSupermartingale.ae_summable_and_exists_tendsto_on_event`,
  `MeasureTheory.IsAlmostSupermartingale.ae_summable_and_exists_tendsto`,
  `MeasureTheory.ae_summable_of_nonneg_of_summable_integral`,
  `MeasureTheory.IsAlmostSupermartingale.ae_summable_and_exists_tendsto_of_summable_integral`:
  eventwise, global almost-sure, and integrable-series forms of the Robbins–Siegmund theorem.
* `MeasureTheory.exists_nontrivial_isAlmostSupermartingale_tendsto_zero`,
  `MeasureTheory.exists_isAlmostSupermartingale_tendsto_atTop_of_not_summable`,
  `MeasureTheory.not_isAlmostSupermartingale_three_pow`,
  `MeasureTheory.exists_isAlmostSupermartingale_and_not_isAlmostSupermartingale`: non-vacuity and
  sharpness witnesses on `Bool`.
-/

public section

open Filter Finset Set
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### Almost-everywhere convergence of nonnegative supermartingales -/

section NonnegSupermartingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {Z : ℕ → Ω → ℝ}

private lemma eLpNorm_one_neg_le_of_supermartingale_of_nonneg [IsFiniteMeasure μ]
    (hZ : Supermartingale Z ℱ μ) (hZ_nonneg : ∀ n, 0 ≤ᵐ[μ] Z n) (n : ℕ) :
    eLpNorm ((-Z) n) 1 μ ≤ (Real.toNNReal (∫ ω, Z 0 ω ∂μ) : ℝ≥0∞) := by
  rw [Pi.neg_apply, eLpNorm_neg,
    eLpNorm_one_eq_lintegral_enorm (hZ.integrable n).aestronglyMeasurable]
  have h_enorm : (∫⁻ ω, ‖Z n ω‖ₑ ∂μ) = ENNReal.ofReal (∫ ω, Z n ω ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hZ.integrable n) (hZ_nonneg n)]
    refine lintegral_congr_ae ?_
    filter_upwards [hZ_nonneg n] with ω hω using Real.enorm_eq_ofReal hω
  rw [h_enorm, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle : ∫ ω in Set.univ, Z n ω ∂μ ≤ ∫ ω in Set.univ, Z 0 ω ∂μ :=
    hZ.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hle
  exact hle.trans (Real.le_coe_toNNReal (∫ ω, Z 0 ω ∂μ))

/-- **Almost-everywhere convergence of nonnegative supermartingales**: a real-valued
supermartingale `Z` on a finite measure space satisfying `∀ n, 0 ≤ᵐ[μ] Z n` converges
`μ`-almost everywhere to its `⨆ n, ℱ n`-strongly measurable limit process `ℱ.limitProcess Z μ`,
which is itself `μ`-almost everywhere nonnegative. -/
theorem Supermartingale.ae_tendsto_limitProcess_of_nonneg [IsFiniteMeasure μ]
    (hZ : Supermartingale Z ℱ μ) (hZ_nonneg : ∀ n, 0 ≤ᵐ[μ] Z n) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (ℱ.limitProcess Z μ ω))) ∧
      0 ≤ᵐ[μ] ℱ.limitProcess Z μ := by
  have hbdd : ∀ n, eLpNorm ((-Z) n) 1 μ ≤ Real.toNNReal (∫ ω, Z 0 ω ∂μ) :=
    eLpNorm_one_neg_le_of_supermartingale_of_nonneg hZ hZ_nonneg
  have htendsto : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (ℱ.limitProcess Z μ ω)) := by
    filter_upwards [hZ.neg.ae_tendsto_limitProcess hbdd,
      ℱ.limitProcess_neg Z] with ω h_lim h_neg
    have h_lim' : Tendsto (fun n ↦ -Z n ω) atTop (𝓝 (-ℱ.limitProcess Z μ ω)) := by
      simpa only [Pi.neg_apply, h_neg] using h_lim
    simpa only [neg_neg] using h_lim'.neg
  refine ⟨htendsto, ?_⟩
  filter_upwards [htendsto, ae_all_iff.mpr hZ_nonneg] with ω h_lim h_nonneg
  exact ge_of_tendsto' h_lim h_nonneg

/-- **Doob's nonnegative supermartingale convergence theorem**: if `Z` is a real-valued
supermartingale on a finite measure space with `0 ≤ᵐ[μ] Z n` for every `n : ℕ`, then for
`μ`-almost every `ω`, the sample path `n ↦ Z n ω` converges in `ℝ` to a finite nonnegative limit
`z ≥ 0`. -/
theorem Supermartingale.exists_nonneg_ae_tendsto [IsFiniteMeasure μ]
    (hZ : Supermartingale Z ℱ μ) (hZ_nonneg : ∀ n, 0 ≤ᵐ[μ] Z n) :
    ∀ᵐ ω ∂μ, ∃ z ≥ 0, Tendsto (fun n ↦ Z n ω) atTop (𝓝 z) := by
  obtain ⟨htendsto, hlim_nonneg⟩ := hZ.ae_tendsto_limitProcess_of_nonneg hZ_nonneg
  filter_upwards [htendsto, hlim_nonneg] with ω h_tendsto h_nonneg
  exact ⟨ℱ.limitProcess Z μ ω, h_nonneg, h_tendsto⟩

end NonnegSupermartingale

/-! ### Robbins–Siegmund almost-supermartingale quadruples -/

section AlmostSupermartingaleDef

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Four real-valued discrete-time processes `V, β, D, ξ : ℕ → Ω → ℝ` form a
**Robbins–Siegmund almost-supermartingale quadruple** with respect to a filtration `ℱ` and a
measure `μ` if all four processes are strongly adapted to `ℱ`, each `V n` is `μ`-integrable,
`V n`, `β n`, `D n`, and `ξ n` are `μ`-almost everywhere nonnegative for every `n : ℕ`, and
`μ[V (n + 1) | ℱ n] ≤ᵐ[μ] (1 + β n) * V n - D n + ξ n` for every `n : ℕ`. -/
def IsAlmostSupermartingale (V β D ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) : Prop :=
  StronglyAdapted ℱ V ∧ StronglyAdapted ℱ β ∧ StronglyAdapted ℱ D ∧ StronglyAdapted ℱ ξ ∧
    (∀ n, Integrable (V n) μ) ∧ (∀ n, 0 ≤ᵐ[μ] V n) ∧ (∀ n, 0 ≤ᵐ[μ] β n) ∧
    (∀ n, 0 ≤ᵐ[μ] D n) ∧ (∀ n, 0 ≤ᵐ[μ] ξ n) ∧
    ∀ n, μ[V (n + 1) | ℱ n] ≤ᵐ[μ] fun ω ↦ (1 + β n ω) * V n ω - D n ω + ξ n ω

/-- Characterization of `MeasureTheory.IsAlmostSupermartingale` in terms of strong adaptedness of
`V`, `β`, `D`, and `ξ`, `μ`-integrability of each `V n`, `μ`-almost everywhere nonnegativity of
all four processes, and the one-step Robbins–Siegmund conditional expectation inequality. -/
@[simp, grind =]
theorem isAlmostSupermartingale_iff {V β D ξ : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} :
    IsAlmostSupermartingale V β D ξ ℱ μ ↔
      StronglyAdapted ℱ V ∧ StronglyAdapted ℱ β ∧ StronglyAdapted ℱ D ∧ StronglyAdapted ℱ ξ ∧
        (∀ n, Integrable (V n) μ) ∧ (∀ n, 0 ≤ᵐ[μ] V n) ∧ (∀ n, 0 ≤ᵐ[μ] β n) ∧
        (∀ n, 0 ≤ᵐ[μ] D n) ∧ (∀ n, 0 ≤ᵐ[μ] ξ n) ∧
        ∀ n, μ[V (n + 1) | ℱ n] ≤ᵐ[μ] fun ω ↦ (1 + β n ω) * V n ω - D n ω + ξ n ω := by
  rfl

namespace IsAlmostSupermartingale

variable {V β D ξ V' β' D' ξ' : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}

/-- The main process `V` in an `IsAlmostSupermartingale` quadruple is strongly adapted to `ℱ`. -/
theorem stronglyAdapted_V (h : IsAlmostSupermartingale V β D ξ ℱ μ) : StronglyAdapted ℱ V := h.1

/-- The multiplicative growth process `β` in an `IsAlmostSupermartingale` quadruple is strongly
adapted to `ℱ`. -/
theorem stronglyAdapted_β (h : IsAlmostSupermartingale V β D ξ ℱ μ) : StronglyAdapted ℱ β := h.2.1

/-- The dissipation process `D` in an `IsAlmostSupermartingale` quadruple is strongly adapted to
`ℱ`. -/
theorem stronglyAdapted_D (h : IsAlmostSupermartingale V β D ξ ℱ μ) : StronglyAdapted ℱ D :=
  h.2.2.1

/-- The additive perturbation process `ξ` in an `IsAlmostSupermartingale` quadruple is strongly
adapted to `ℱ`. -/
theorem stronglyAdapted_ξ (h : IsAlmostSupermartingale V β D ξ ℱ μ) : StronglyAdapted ℱ ξ :=
  h.2.2.2.1

/-- Every slice `V n` in an `IsAlmostSupermartingale` quadruple is `μ`-integrable. -/
theorem integrable_V (h : IsAlmostSupermartingale V β D ξ ℱ μ) (n : ℕ) : Integrable (V n) μ :=
  h.2.2.2.2.1 n

/-- Every slice `V n` in an `IsAlmostSupermartingale` quadruple is `μ`-a.e. nonnegative. -/
theorem ae_nonneg_V (h : IsAlmostSupermartingale V β D ξ ℱ μ) (n : ℕ) : 0 ≤ᵐ[μ] V n :=
  h.2.2.2.2.2.1 n

/-- Every slice `β n` in an `IsAlmostSupermartingale` quadruple is `μ`-a.e. nonnegative. -/
theorem ae_nonneg_β (h : IsAlmostSupermartingale V β D ξ ℱ μ) (n : ℕ) : 0 ≤ᵐ[μ] β n :=
  h.2.2.2.2.2.2.1 n

/-- Every slice `D n` in an `IsAlmostSupermartingale` quadruple is `μ`-a.e. nonnegative. -/
theorem ae_nonneg_D (h : IsAlmostSupermartingale V β D ξ ℱ μ) (n : ℕ) : 0 ≤ᵐ[μ] D n :=
  h.2.2.2.2.2.2.2.1 n

/-- Every slice `ξ n` in an `IsAlmostSupermartingale` quadruple is `μ`-a.e. nonnegative. -/
theorem ae_nonneg_ξ (h : IsAlmostSupermartingale V β D ξ ℱ μ) (n : ℕ) : 0 ≤ᵐ[μ] ξ n :=
  h.2.2.2.2.2.2.2.2.1 n

/-- One-step Robbins–Siegmund conditional expectation inequality for an `IsAlmostSupermartingale`
quadruple. -/
theorem condExp_le (h : IsAlmostSupermartingale V β D ξ ℱ μ) (n : ℕ) :
    μ[V (n + 1) | ℱ n] ≤ᵐ[μ] fun ω ↦ (1 + β n ω) * V n ω - D n ω + ξ n ω :=
  h.2.2.2.2.2.2.2.2.2 n

/-- Almost-everywhere modification of strongly adapted processes preserves the
`IsAlmostSupermartingale` property. -/
theorem congr (h : IsAlmostSupermartingale V β D ξ ℱ μ)
    (hV_adp : StronglyAdapted ℱ V') (hβ_adp : StronglyAdapted ℱ β')
    (hD_adp : StronglyAdapted ℱ D') (hξ_adp : StronglyAdapted ℱ ξ')
    (hV_eq : ∀ n, V n =ᵐ[μ] V' n) (hβ_eq : ∀ n, β n =ᵐ[μ] β' n)
    (hD_eq : ∀ n, D n =ᵐ[μ] D' n) (hξ_eq : ∀ n, ξ n =ᵐ[μ] ξ' n) :
    IsAlmostSupermartingale V' β' D' ξ' ℱ μ := by
  refine ⟨hV_adp, hβ_adp, hD_adp, hξ_adp,
    fun n ↦ (integrable_congr (hV_eq n)).mp (h.integrable_V n),
    fun n ↦ (h.ae_nonneg_V n).trans_eq (hV_eq n),
    fun n ↦ (h.ae_nonneg_β n).trans_eq (hβ_eq n),
    fun n ↦ (h.ae_nonneg_D n).trans_eq (hD_eq n),
    fun n ↦ (h.ae_nonneg_ξ n).trans_eq (hξ_eq n), fun n ↦ ?_⟩
  filter_upwards [condExp_congr_ae (hV_eq (n + 1)), h.condExp_le n, hV_eq n, hβ_eq n, hD_eq n,
    hξ_eq n] with ω hcond hle hVn hβn hDn hξn
  rw [← hcond, ← hVn, ← hβn, ← hDn, ← hξn]
  exact hle

end IsAlmostSupermartingale

/-- Every nonnegative supermartingale `Z` forms a Robbins–Siegmund almost-supermartingale
quadruple with zero coefficients `β = 0`, `D = 0`, and `ξ = 0`. -/
theorem Supermartingale.isAlmostSupermartingale_zero {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {μ : Measure Ω} (hZ : Supermartingale Z ℱ μ) (hZ_nonneg : ∀ n, 0 ≤ᵐ[μ] Z n) :
    IsAlmostSupermartingale Z 0 0 0 ℱ μ := by
  refine ⟨hZ.stronglyAdapted, stronglyAdapted_zero ℝ ℱ, stronglyAdapted_zero ℝ ℱ,
    stronglyAdapted_zero ℝ ℱ, hZ.integrable, hZ_nonneg,
    fun _ ↦ EventuallyLE.rfl, fun _ ↦ EventuallyLE.rfl, fun _ ↦ EventuallyLE.rfl, fun n ↦ ?_⟩
  filter_upwards [hZ.condExp_ae_le n.le_succ] with ω hω
  simpa using hω

end AlmostSupermartingaleDef

/-! ### The Robbins–Siegmund almost-supermartingale convergence theorem -/

section RobbinsSiegmundTheorem

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {V β D ξ : ℕ → Ω → ℝ}

/-- Integrating factor $P_n(\omega) = \prod_{k=0}^{n-1} (1 + \beta_k(\omega))^{-1}$. -/
private noncomputable def rsIntegratingFactor (β : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ k ∈ range n, (1 + β k ω)⁻¹

private lemma rsIntegratingFactor_zero (β : ℕ → Ω → ℝ) (ω : Ω) :
    rsIntegratingFactor β 0 ω = 1 :=
  prod_range_zero _

private lemma rsIntegratingFactor_succ (β : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    rsIntegratingFactor β (n + 1) ω = rsIntegratingFactor β n ω * (1 + β n ω)⁻¹ :=
  prod_range_succ _ n

private lemma rsIntegratingFactor_pos (hβ0 : ∀ n ω, 0 ≤ β n ω) (n : ℕ) (ω : Ω) :
    0 < rsIntegratingFactor β n ω :=
  Finset.prod_pos fun k _ ↦ inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (hβ0 k ω))

private lemma rsIntegratingFactor_nonneg (hβ0 : ∀ n ω, 0 ≤ β n ω) (n : ℕ) (ω : Ω) :
    0 ≤ rsIntegratingFactor β n ω :=
  (rsIntegratingFactor_pos hβ0 n ω).le

private lemma rsIntegratingFactor_le_one (hβ0 : ∀ n ω, 0 ≤ β n ω) (n : ℕ) (ω : Ω) :
    rsIntegratingFactor β n ω ≤ 1 :=
  Finset.prod_le_one₀ (fun k _ ↦ inv_nonneg.mpr (add_nonneg zero_le_one (hβ0 k ω)))
    fun k _ ↦ inv_le_one_of_one_le₀ (le_add_of_nonneg_right (hβ0 k ω))

private lemma rsIntegratingFactor_succ_mul (hβ0 : ∀ n ω, 0 ≤ β n ω) (n : ℕ) (ω : Ω) :
    rsIntegratingFactor β (n + 1) ω * (1 + β n ω) = rsIntegratingFactor β n ω := by
  have hpos : 1 + β n ω ≠ 0 := by linarith [hβ0 n ω]
  rw [rsIntegratingFactor_succ, mul_assoc, inv_mul_cancel₀ hpos, mul_one]

private lemma stronglyMeasurable_rsIntegratingFactor_succ (hβ : StronglyAdapted ℱ β) (n : ℕ) :
    StronglyMeasurable[ℱ n] (rsIntegratingFactor β (n + 1)) := by
  induction n with
  | zero =>
    have h1 : rsIntegratingFactor β 1 = fun ω ↦ 1 * (1 + β 0 ω)⁻¹ :=
      funext (rsIntegratingFactor_succ β 0)
    have hβ0_meas : StronglyMeasurable[ℱ 0] (β 0) := hβ 0
    exact h1 ▸ stronglyMeasurable_const.mul (stronglyMeasurable_const.add hβ0_meas).inv₀
  | succ k ih =>
    have hsucc : rsIntegratingFactor β (k + 2) =
        fun ω ↦ rsIntegratingFactor β (k + 1) ω * (1 + β (k + 1) ω)⁻¹ :=
      funext (rsIntegratingFactor_succ β (k + 1))
    have hβk_meas : StronglyMeasurable[ℱ (k + 1)] (β (k + 1)) := hβ (k + 1)
    exact hsucc ▸ (ih.mono (ℱ.mono k.le_succ)).mul (stronglyMeasurable_const.add hβk_meas).inv₀

private lemma stronglyMeasurable_rsIntegratingFactor (hβ : StronglyAdapted ℱ β) (n : ℕ) :
    StronglyMeasurable[ℱ n] (rsIntegratingFactor β n) := by
  cases n with
  | zero => exact funext (rsIntegratingFactor_zero β) ▸ stronglyMeasurable_const
  | succ k => exact (stronglyMeasurable_rsIntegratingFactor_succ hβ k).mono (ℱ.mono k.le_succ)

private lemma integrable_rsIntegratingFactor_mul_V
    (h : IsAlmostSupermartingale V β D ξ ℱ μ) (hβ0 : ∀ n ω, 0 ≤ β n ω) (n : ℕ) :
    Integrable (fun ω ↦ rsIntegratingFactor β n ω * V n ω) μ := by
  refine (h.integrable_V n).bdd_mul (c := 1)
    ((stronglyMeasurable_rsIntegratingFactor h.stronglyAdapted_β n).mono
      (ℱ.le n)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (rsIntegratingFactor_nonneg hβ0 n ω)]
  exact rsIntegratingFactor_le_one hβ0 n ω

private lemma condExp_rsIntegratingFactor_succ_mul_V_le
    (h : IsAlmostSupermartingale V β D ξ ℱ μ) (hβ0 : ∀ n ω, 0 ≤ β n ω) (n : ℕ) :
    μ[fun ω ↦ rsIntegratingFactor β (n + 1) ω * V (n + 1) ω | ℱ n] ≤ᵐ[μ]
      fun ω ↦ rsIntegratingFactor β n ω * V n ω -
        rsIntegratingFactor β (n + 1) ω * D n ω +
        rsIntegratingFactor β (n + 1) ω * ξ n ω := by
  have hpull : μ[fun ω ↦ rsIntegratingFactor β (n + 1) ω * V (n + 1) ω | ℱ n] =ᵐ[μ]
      fun ω ↦ rsIntegratingFactor β (n + 1) ω * μ[V (n + 1) | ℱ n] ω :=
    condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_rsIntegratingFactor_succ h.stronglyAdapted_β n)
      (integrable_rsIntegratingFactor_mul_V h hβ0 (n + 1)) (h.integrable_V (n + 1))
  filter_upwards [hpull, h.condExp_le n] with ω hω hle
  rw [hω]
  calc rsIntegratingFactor β (n + 1) ω * μ[V (n + 1) | ℱ n] ω
      ≤ rsIntegratingFactor β (n + 1) ω * ((1 + β n ω) * V n ω - D n ω + ξ n ω) :=
        mul_le_mul_of_nonneg_left hle (rsIntegratingFactor_nonneg hβ0 (n + 1) ω)
    _ = (rsIntegratingFactor β (n + 1) ω * (1 + β n ω)) * V n ω -
          rsIntegratingFactor β (n + 1) ω * D n ω +
          rsIntegratingFactor β (n + 1) ω * ξ n ω := by ring
    _ = rsIntegratingFactor β n ω * V n ω -
          rsIntegratingFactor β (n + 1) ω * D n ω +
          rsIntegratingFactor β (n + 1) ω * ξ n ω := by
        rw [rsIntegratingFactor_succ_mul hβ0 n ω]

/-- Predictable cumulative rescaled noise $A_n(\omega) = \sum_{k=0}^{n-1} P_{k+1}(\omega)
\xi_k(\omega)$. -/
private noncomputable def rsCumNoise (β ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, rsIntegratingFactor β (k + 1) ω * ξ k ω

private lemma rsCumNoise_zero (β ξ : ℕ → Ω → ℝ) (ω : Ω) :
    rsCumNoise β ξ 0 ω = 0 :=
  sum_range_zero _

private lemma rsCumNoise_succ (β ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    rsCumNoise β ξ (n + 1) ω =
      rsCumNoise β ξ n ω + rsIntegratingFactor β (n + 1) ω * ξ n ω :=
  sum_range_succ _ n

private lemma rsCumNoise_nonneg (hβ0 : ∀ n ω, 0 ≤ β n ω) (hξ0 : ∀ n ω, 0 ≤ ξ n ω)
    (n : ℕ) (ω : Ω) :
    0 ≤ rsCumNoise β ξ n ω :=
  sum_nonneg fun k _ ↦ mul_nonneg (rsIntegratingFactor_nonneg hβ0 (k + 1) ω) (hξ0 k ω)

private lemma rsCumNoise_mono (hβ0 : ∀ n ω, 0 ≤ β n ω) (hξ0 : ∀ n ω, 0 ≤ ξ n ω)
    (ω : Ω) :
    Monotone (fun n ↦ rsCumNoise β ξ n ω) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [rsCumNoise_succ]
    exact le_add_of_nonneg_right
      (mul_nonneg (rsIntegratingFactor_nonneg hβ0 (n + 1) ω) (hξ0 n ω))

private lemma stronglyMeasurable_rsCumNoise_succ
    (hβ : StronglyAdapted ℱ β) (hξ : StronglyAdapted ℱ ξ) (n : ℕ) :
    StronglyMeasurable[ℱ n] (rsCumNoise β ξ (n + 1)) := by
  induction n with
  | zero =>
    exact funext (rsCumNoise_succ β ξ 0) ▸ stronglyMeasurable_const.add
      ((stronglyMeasurable_rsIntegratingFactor_succ hβ 0).mul (hξ 0))
  | succ k ih =>
    exact funext (rsCumNoise_succ β ξ (k + 1)) ▸ (ih.mono (ℱ.mono k.le_succ)).add
      ((stronglyMeasurable_rsIntegratingFactor_succ hβ (k + 1)).mul (hξ (k + 1)))

/-- Active threshold event $E_{K,n} = \{\omega : A_{n+1}(\omega) \le K\}$. -/
private def rsActiveEvent (β ξ : ℕ → Ω → ℝ) (K : ℕ) (n : ℕ) : Set Ω :=
  {ω | rsCumNoise β ξ (n + 1) ω ≤ K}

private lemma measurableSet_rsActiveEvent
    (hβ : StronglyAdapted ℱ β) (hξ : StronglyAdapted ℱ ξ) (K n : ℕ) :
    MeasurableSet[ℱ n] (rsActiveEvent β ξ K n) :=
  measurableSet_le (stronglyMeasurable_rsCumNoise_succ hβ hξ n).measurable measurable_const

private lemma integrable_indicator_rsCumNoise_term [IsFiniteMeasure μ]
    (h : IsAlmostSupermartingale V β D ξ ℱ μ)
    (hβ0 : ∀ n ω, 0 ≤ β n ω) (hξ0 : ∀ n ω, 0 ≤ ξ n ω) (K n : ℕ) :
    Integrable ((rsActiveEvent β ξ K n).indicator
      (fun ω ↦ rsIntegratingFactor β (n + 1) ω * ξ n ω)) μ := by
  have hmeas_E : MeasurableSet[ℱ n] (rsActiveEvent β ξ K n) :=
    measurableSet_rsActiveEvent h.stronglyAdapted_β h.stronglyAdapted_ξ K n
  have hmeas : StronglyMeasurable[ℱ n] ((rsActiveEvent β ξ K n).indicator
      (fun ω ↦ rsIntegratingFactor β (n + 1) ω * ξ n ω)) :=
    ((stronglyMeasurable_rsIntegratingFactor_succ h.stronglyAdapted_β n).mul
      (h.stronglyAdapted_ξ n)).indicator hmeas_E
  refine (integrable_const (K : ℝ)).mono' (hmeas.mono (ℱ.le n)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : ω ∈ rsActiveEvent β ξ K n
  · rw [indicator_of_mem hω, Real.norm_of_nonneg
      (mul_nonneg (rsIntegratingFactor_nonneg hβ0 (n + 1) ω) (hξ0 n ω))]
    have hA_le : rsCumNoise β ξ (n + 1) ω ≤ K := hω
    rw [rsCumNoise_succ] at hA_le
    linarith [rsCumNoise_nonneg hβ0 hξ0 n ω]
  · rw [indicator_of_notMem hω, norm_zero]
    positivity

private lemma integrable_indicator_rsDissipation_term [IsFiniteMeasure μ]
    (h : IsAlmostSupermartingale V β D ξ ℱ μ)
    (hβ0 : ∀ n ω, 0 ≤ β n ω) (hD0 : ∀ n ω, 0 ≤ D n ω) (hξ0 : ∀ n ω, 0 ≤ ξ n ω) (K n : ℕ) :
    Integrable ((rsActiveEvent β ξ K n).indicator
      (fun ω ↦ rsIntegratingFactor β (n + 1) ω * D n ω)) μ := by
  have hmeas_E : MeasurableSet[ℱ n] (rsActiveEvent β ξ K n) :=
    measurableSet_rsActiveEvent h.stronglyAdapted_β h.stronglyAdapted_ξ K n
  have hmeas : StronglyMeasurable[ℱ n] ((rsActiveEvent β ξ K n).indicator
      (fun ω ↦ rsIntegratingFactor β (n + 1) ω * D n ω)) :=
    ((stronglyMeasurable_rsIntegratingFactor_succ h.stronglyAdapted_β n).mul
      (h.stronglyAdapted_D n)).indicator hmeas_E
  have hPV_int : Integrable ((rsActiveEvent β ξ K n).indicator
      (fun ω ↦ rsIntegratingFactor β n ω * V n ω)) μ :=
    (integrable_rsIntegratingFactor_mul_V h hβ0 n).indicator (ℱ.le n _ hmeas_E)
  have hPξ_int : Integrable ((rsActiveEvent β ξ K n).indicator
      (fun ω ↦ rsIntegratingFactor β (n + 1) ω * ξ n ω)) μ :=
    integrable_indicator_rsCumNoise_term h hβ0 hξ0 K n
  have hcond_nonneg : 0 ≤ᵐ[μ]
      μ[fun ω ↦ rsIntegratingFactor β (n + 1) ω * V (n + 1) ω | ℱ n] := by
    refine condExp_nonneg ?_
    filter_upwards [h.ae_nonneg_V (n + 1)] with ω hω
    exact mul_nonneg (rsIntegratingFactor_nonneg hβ0 (n + 1) ω) hω
  refine (hPV_int.add hPξ_int).mono' (hmeas.mono (ℱ.le n)).aestronglyMeasurable ?_
  filter_upwards [hcond_nonneg, condExp_rsIntegratingFactor_succ_mul_V_le h hβ0 n] with ω h0 hle
  by_cases hω : ω ∈ rsActiveEvent β ξ K n
  · simp only [Pi.add_apply, indicator_of_mem hω, Real.norm_of_nonneg
      (mul_nonneg (rsIntegratingFactor_nonneg hβ0 (n + 1) ω) (hD0 n ω))]
    simp only [Pi.zero_apply] at h0
    linarith
  · simp [hω]

/-- Localized supermartingale $Z^{(K)}_n(\omega)$ stopped at the first exit of $A_{n+1}$ above
$K$. -/
private noncomputable def rsLocalizedProcess (V β D ξ : ℕ → Ω → ℝ) (K : ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  V 0 ω + K + ∑ k ∈ range n, (rsActiveEvent β ξ K k).indicator
    (fun ω' ↦ rsIntegratingFactor β (k + 1) ω' * V (k + 1) ω' -
      rsIntegratingFactor β k ω' * V k ω' +
      rsIntegratingFactor β (k + 1) ω' * D k ω' -
      rsIntegratingFactor β (k + 1) ω' * ξ k ω') ω

private lemma rsLocalizedProcess_zero (V β D ξ : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) :
    rsLocalizedProcess V β D ξ K 0 ω = V 0 ω + K := by
  simp [rsLocalizedProcess]

private lemma rsLocalizedProcess_succ (V β D ξ : ℕ → Ω → ℝ) (K n : ℕ) (ω : Ω) :
    rsLocalizedProcess V β D ξ K (n + 1) ω =
      rsLocalizedProcess V β D ξ K n ω +
        (rsActiveEvent β ξ K n).indicator
          (fun ω' ↦ rsIntegratingFactor β (n + 1) ω' * V (n + 1) ω' -
            rsIntegratingFactor β n ω' * V n ω' +
            rsIntegratingFactor β (n + 1) ω' * D n ω' -
            rsIntegratingFactor β (n + 1) ω' * ξ n ω') ω := by
  rw [rsLocalizedProcess, sum_range_succ, ← add_assoc, ← rsLocalizedProcess]

private lemma rsLocalizedProcess_eq_of_forall_mem
    (K n : ℕ) (ω : Ω) (hmem : ∀ k < n, ω ∈ rsActiveEvent β ξ K k) :
    rsLocalizedProcess V β D ξ K n ω =
      rsIntegratingFactor β n ω * V n ω +
        (∑ k ∈ range n, rsIntegratingFactor β (k + 1) ω * D k ω) +
        ((K : ℝ) - rsCumNoise β ξ n ω) := by
  induction n with
  | zero =>
    rw [rsLocalizedProcess_zero, rsIntegratingFactor_zero, one_mul, sum_range_zero,
      rsCumNoise_zero, add_zero, sub_zero]
  | succ m ih =>
    rw [rsLocalizedProcess_succ, ih (fun k hk ↦ hmem k (Nat.lt_succ_of_lt hk)),
      indicator_of_mem (hmem m (Nat.lt_succ_self m)), sum_range_succ, rsCumNoise_succ]
    ring

private lemma exists_stopped_index_rsLocalizedProcess
    (hβ0 : ∀ n ω, 0 ≤ β n ω) (hξ0 : ∀ n ω, 0 ≤ ξ n ω) (K n : ℕ) (ω : Ω) :
    ∃ r ≤ n,
      rsLocalizedProcess V β D ξ K n ω =
        rsIntegratingFactor β r ω * V r ω +
          (∑ k ∈ range r, rsIntegratingFactor β (k + 1) ω * D k ω) +
          ((K : ℝ) - rsCumNoise β ξ r ω) ∧
      rsCumNoise β ξ r ω ≤ K ∧
      (r < n → ω ∉ rsActiveEvent β ξ K r) := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, ?_, ?_, fun hlt ↦ (Nat.not_lt_zero 0 hlt).elim⟩
    · rw [rsLocalizedProcess_zero, rsIntegratingFactor_zero, one_mul, sum_range_zero,
        rsCumNoise_zero, add_zero, sub_zero]
    · rw [rsCumNoise_zero]
      positivity
  | succ m ih =>
    obtain ⟨r, hrm, heq, hAr, hstop⟩ := ih
    rcases lt_or_eq_of_le hrm with hlt | rfl
    · have hnot_r : ω ∉ rsActiveEvent β ξ K r := hstop hlt
      have hnot_m : ω ∉ rsActiveEvent β ξ K m := fun hm ↦
        hnot_r ((rsCumNoise_mono hβ0 hξ0 ω (Nat.succ_le_succ hlt.le)).trans hm)
      refine ⟨r, hrm.trans m.le_succ, ?_, hAr, fun _ ↦ hnot_r⟩
      rw [rsLocalizedProcess_succ, indicator_of_notMem hnot_m, add_zero, heq]
    · by_cases hm : ω ∈ rsActiveEvent β ξ K r
      · refine ⟨r + 1, le_rfl, ?_, hm, fun hlt ↦ (Nat.lt_irrefl (r + 1) hlt).elim⟩
        rw [rsLocalizedProcess_succ, indicator_of_mem hm, heq, sum_range_succ, rsCumNoise_succ]
        ring
      · refine ⟨r, r.le_succ, ?_, hAr, fun _ ↦ hm⟩
        rw [rsLocalizedProcess_succ, indicator_of_notMem hm, add_zero, heq]

private lemma ae_nonneg_rsLocalizedProcess
    (h : IsAlmostSupermartingale V β D ξ ℱ μ)
    (hβ0 : ∀ n ω, 0 ≤ β n ω) (hD0 : ∀ n ω, 0 ≤ D n ω) (hξ0 : ∀ n ω, 0 ≤ ξ n ω) (K n : ℕ) :
    0 ≤ᵐ[μ] rsLocalizedProcess V β D ξ K n := by
  filter_upwards [ae_all_iff.mpr h.ae_nonneg_V] with ω hVω
  simp only [Pi.zero_apply] at hVω ⊢
  obtain ⟨r, _, heq, hAr, _⟩ := exists_stopped_index_rsLocalizedProcess hβ0 hξ0 K n ω
  rw [heq]
  have h1 : 0 ≤ rsIntegratingFactor β r ω * V r ω :=
    mul_nonneg (rsIntegratingFactor_nonneg hβ0 r ω) (hVω r)
  have h2 : 0 ≤ ∑ k ∈ range r, rsIntegratingFactor β (k + 1) ω * D k ω :=
    sum_nonneg fun k _ ↦ mul_nonneg (rsIntegratingFactor_nonneg hβ0 (k + 1) ω) (hD0 k ω)
  linarith [sub_nonneg.mpr hAr]

private lemma supermartingale_rsLocalizedProcess [IsFiniteMeasure μ]
    (h : IsAlmostSupermartingale V β D ξ ℱ μ)
    (hβ0 : ∀ n ω, 0 ≤ β n ω) (hD0 : ∀ n ω, 0 ≤ D n ω) (hξ0 : ∀ n ω, 0 ≤ ξ n ω) (K : ℕ) :
    Supermartingale (rsLocalizedProcess V β D ξ K) ℱ μ := by
  let R : ℕ → Ω → ℝ := fun k ↦ (rsActiveEvent β ξ K k).indicator
    (fun ω ↦ rsIntegratingFactor β k ω * V k ω -
      rsIntegratingFactor β (k + 1) ω * D k ω +
      rsIntegratingFactor β (k + 1) ω * ξ k ω)
  have hR_meas : ∀ k, StronglyMeasurable[ℱ k] (R k) := fun k ↦
    (((stronglyMeasurable_rsIntegratingFactor h.stronglyAdapted_β k).mul
      (h.stronglyAdapted_V k)).sub
      ((stronglyMeasurable_rsIntegratingFactor_succ h.stronglyAdapted_β k).mul
        (h.stronglyAdapted_D k)) |>.add
      ((stronglyMeasurable_rsIntegratingFactor_succ h.stronglyAdapted_β k).mul
        (h.stronglyAdapted_ξ k))).indicator
      (measurableSet_rsActiveEvent h.stronglyAdapted_β h.stronglyAdapted_ξ K k)
  have hR_int : ∀ k, Integrable (R k) μ := fun k ↦ by
    have hE := measurableSet_rsActiveEvent h.stronglyAdapted_β h.stronglyAdapted_ξ K k
    have h1 := (integrable_rsIntegratingFactor_mul_V h hβ0 k).indicator (ℱ.le k _ hE)
    have h2 := integrable_indicator_rsDissipation_term h hβ0 hD0 hξ0 K k
    have h3 := integrable_indicator_rsCumNoise_term h hβ0 hξ0 K k
    refine (h1.sub h2 |>.add h3).congr (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : ω ∈ rsActiveEvent β ξ K k <;> simp [R, hω]
  have hPV_succ_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)]
      ((rsActiveEvent β ξ K k).indicator
        (fun ω ↦ rsIntegratingFactor β (k + 1) ω * V (k + 1) ω)) := fun k ↦
    ((stronglyMeasurable_rsIntegratingFactor h.stronglyAdapted_β (k + 1)).mul
      (h.stronglyAdapted_V (k + 1))).indicator
      (ℱ.mono k.le_succ _ (measurableSet_rsActiveEvent h.stronglyAdapted_β h.stronglyAdapted_ξ K k))
  have hPV_succ_int : ∀ k, Integrable ((rsActiveEvent β ξ K k).indicator
      (fun ω ↦ rsIntegratingFactor β (k + 1) ω * V (k + 1) ω)) μ := fun k ↦
    (integrable_rsIntegratingFactor_mul_V h hβ0 (k + 1)).indicator
      (ℱ.le k _ (measurableSet_rsActiveEvent h.stronglyAdapted_β h.stronglyAdapted_ξ K k))
  have hstep_eq : ∀ k ω, rsLocalizedProcess V β D ξ K (k + 1) ω -
      rsLocalizedProcess V β D ξ K k ω =
      (rsActiveEvent β ξ K k).indicator
        (fun ω' ↦ rsIntegratingFactor β (k + 1) ω' * V (k + 1) ω') ω - R k ω := fun k ω ↦ by
    rw [rsLocalizedProcess_succ, add_sub_cancel_left]
    by_cases hω : ω ∈ rsActiveEvent β ξ K k
    · simp only [R, indicator_of_mem hω]; ring
    · simp [R, hω]
  have hadp : StronglyAdapted ℱ (rsLocalizedProcess V β D ξ K) := by
    intro n
    induction n with
    | zero =>
      exact funext (rsLocalizedProcess_zero V β D ξ K) ▸
        (h.stronglyAdapted_V 0).add stronglyMeasurable_const
    | succ k ih =>
      have hsucc : rsLocalizedProcess V β D ξ K (k + 1) =
          fun ω ↦ rsLocalizedProcess V β D ξ K k ω +
            ((rsActiveEvent β ξ K k).indicator
              (fun ω' ↦ rsIntegratingFactor β (k + 1) ω' * V (k + 1) ω') ω - R k ω) :=
        funext fun ω ↦ by linarith [hstep_eq k ω]
      exact hsucc ▸ (ih.mono (ℱ.mono k.le_succ)).add
        ((hPV_succ_meas k).sub ((hR_meas k).mono (ℱ.mono k.le_succ)))
  have hint : ∀ n, Integrable (rsLocalizedProcess V β D ξ K n) μ := by
    intro n
    induction n with
    | zero =>
      exact funext (rsLocalizedProcess_zero V β D ξ K) ▸
        (h.integrable_V 0).add (integrable_const (K : ℝ))
    | succ k ih =>
      have hsucc : rsLocalizedProcess V β D ξ K (k + 1) =
          fun ω ↦ rsLocalizedProcess V β D ξ K k ω +
            ((rsActiveEvent β ξ K k).indicator
              (fun ω' ↦ rsIntegratingFactor β (k + 1) ω' * V (k + 1) ω') ω - R k ω) :=
        funext fun ω ↦ by linarith [hstep_eq k ω]
      exact hsucc ▸ ih.add ((hPV_succ_int k).sub (hR_int k))
  refine supermartingale_of_condExp_sub_nonneg_nat hadp hint fun k ↦ ?_
  have hsub_eq : rsLocalizedProcess V β D ξ K k - rsLocalizedProcess V β D ξ K (k + 1) =
      R k - (rsActiveEvent β ξ K k).indicator
        (fun ω ↦ rsIntegratingFactor β (k + 1) ω * V (k + 1) ω) :=
    funext fun ω ↦ by simp only [Pi.sub_apply]; linarith [hstep_eq k ω]
  rw [hsub_eq]
  have hE := measurableSet_rsActiveEvent h.stronglyAdapted_β h.stronglyAdapted_ξ K k
  have hR_cond : μ[R k | ℱ k] = R k :=
    condExp_of_stronglyMeasurable (ℱ.le k) (hR_meas k) (hR_int k)
  filter_upwards [condExp_sub (hR_int k) (hPV_succ_int k) (ℱ k),
    condExp_indicator (integrable_rsIntegratingFactor_mul_V h hβ0 (k + 1)) hE,
    condExp_rsIntegratingFactor_succ_mul_V_le h hβ0 k] with ω hsub h_ind hle
  simp only [Pi.zero_apply, Pi.sub_apply] at hsub h_ind ⊢
  rw [hsub, hR_cond, h_ind]
  by_cases hω : ω ∈ rsActiveEvent β ξ K k
  · simp only [R, indicator_of_mem hω]; linarith
  · simp [R, hω]

private lemma exists_ge_one_and_tendsto_prod_one_add
    {α : ℕ → ℝ} (hα0 : ∀ k, 0 ≤ α k) (hα_sum : Summable α) :
    ∃ B ≥ 1, (∀ n, (∏ k ∈ range n, (1 + α k)) ≤ B) ∧
      Tendsto (fun n ↦ ∏ k ∈ range n, (1 + α k)) atTop (𝓝 B) := by
  let Q : ℕ → ℝ := fun n ↦ ∏ k ∈ range n, (1 + α k)
  have hQ_pos : ∀ n, 0 < Q n := fun n ↦
    Finset.prod_pos fun k _ ↦ add_pos_of_pos_of_nonneg zero_lt_one (hα0 k)
  have hQ_mono : Monotone Q := monotone_nat_of_le_succ fun n ↦ by
    dsimp [Q]
    rw [prod_range_succ]
    exact le_mul_of_one_le_right (hQ_pos n).le (le_add_of_nonneg_right (hα0 n))
  have hQ_bdd : BddAbove (Set.range Q) := by
    refine ⟨Real.exp (∑' k, α k), ?_⟩
    rintro _ ⟨n, rfl⟩
    calc Q n = ∏ k ∈ range n, (1 + α k) := rfl
      _ ≤ ∏ k ∈ range n, Real.exp (α k) :=
          Finset.prod_le_prod₀ (fun k _ ↦ add_nonneg zero_le_one (hα0 k))
            fun k _ ↦ by linarith [Real.add_one_le_exp (α k)]
      _ = Real.exp (∑ k ∈ range n, α k) := (Real.exp_sum (range n) α).symm
      _ ≤ Real.exp (∑' k, α k) :=
          Real.exp_le_exp.mpr (hα_sum.sum_le_tsum (range n) fun k _ ↦ hα0 k)
  refine ⟨⨆ n, Q n, ?_, fun n ↦ le_ciSup hQ_bdd n, tendsto_atTop_ciSup hQ_mono hQ_bdd⟩
  have h0 : Q 0 = 1 := prod_range_zero _
  exact h0 ▸ le_ciSup hQ_bdd 0

private lemma ae_summable_and_exists_tendsto_on_event_of_nonneg [IsFiniteMeasure μ]
    (h : IsAlmostSupermartingale V β D ξ ℱ μ)
    (hβ0 : ∀ n ω, 0 ≤ β n ω) (hD0 : ∀ n ω, 0 ≤ D n ω) (hξ0 : ∀ n ω, 0 ≤ ξ n ω) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ β n ω) → Summable (fun n ↦ ξ n ω) →
      Summable (fun n ↦ D n ω) ∧ ∃ v ≥ 0, Tendsto (fun n ↦ V n ω) atTop (𝓝 v) := by
  have hZ_conv : ∀ K : ℕ, ∀ᵐ ω ∂μ, ∃ z ≥ 0,
      Tendsto (fun n ↦ rsLocalizedProcess V β D ξ K n ω) atTop (𝓝 z) := fun K ↦
    (supermartingale_rsLocalizedProcess h hβ0 hD0 hξ0 K).exists_nonneg_ae_tendsto
      (ae_nonneg_rsLocalizedProcess h hβ0 hD0 hξ0 K)
  filter_upwards [ae_all_iff.mpr h.ae_nonneg_V, ae_all_iff.mpr hZ_conv] with ω hVω hZω
    hβ_sum hξ_sum
  simp only [Pi.zero_apply] at hVω
  have hPξ_sum : Summable (fun k ↦ rsIntegratingFactor β (k + 1) ω * ξ k ω) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (rsIntegratingFactor_nonneg hβ0 (k + 1) ω) (hξ0 k ω))
      (fun k ↦ mul_le_of_le_one_left (hξ0 k ω) (rsIntegratingFactor_le_one hβ0 (k + 1) ω))
      hξ_sum
  obtain ⟨K, hK⟩ := exists_nat_ge (∑' k, rsIntegratingFactor β (k + 1) ω * ξ k ω)
  have hmem_all : ∀ k, ω ∈ rsActiveEvent β ξ K k := fun k ↦
    (hPξ_sum.sum_le_tsum (range (k + 1)) fun i _ ↦
      mul_nonneg (rsIntegratingFactor_nonneg hβ0 (i + 1) ω) (hξ0 i ω)).trans hK
  obtain ⟨z, _, hz⟩ := hZω K
  let W : ℕ → ℝ := fun n ↦ rsIntegratingFactor β n ω * V n ω +
    ∑ k ∈ range n, rsIntegratingFactor β (k + 1) ω * D k ω
  have hW_eq : W = fun n ↦ rsLocalizedProcess V β D ξ K n ω -
      ((K : ℝ) - rsCumNoise β ξ n ω) := funext fun n ↦ by
    rw [rsLocalizedProcess_eq_of_forall_mem K n ω (fun k _ ↦ hmem_all k)]
    dsimp [W]; ring
  have hW_tendsto : Tendsto W atTop
      (𝓝 (z - ((K : ℝ) - ∑' k, rsIntegratingFactor β (k + 1) ω * ξ k ω))) :=
    hW_eq ▸ hz.sub (tendsto_const_nhds.sub hPξ_sum.hasSum.tendsto_sum_nat)
  obtain ⟨M, hM⟩ := hW_tendsto.bddAbove_range
  have hPD_sum : Summable (fun k ↦ rsIntegratingFactor β (k + 1) ω * D k ω) := by
    refine summable_of_sum_range_le
      (fun k ↦ mul_nonneg (rsIntegratingFactor_nonneg hβ0 (k + 1) ω) (hD0 k ω)) (c := M)
      fun n ↦ ?_
    have hWn : W n ≤ M := hM (Set.mem_range_self n)
    dsimp [W] at hWn
    linarith [mul_nonneg (rsIntegratingFactor_nonneg hβ0 n ω) (hVω n)]
  have hPV_tendsto : Tendsto (fun n ↦ rsIntegratingFactor β n ω * V n ω) atTop
      (𝓝 (z - ((K : ℝ) - ∑' k, rsIntegratingFactor β (k + 1) ω * ξ k ω) -
        ∑' k, rsIntegratingFactor β (k + 1) ω * D k ω)) := by
    have hsub : (fun n ↦ rsIntegratingFactor β n ω * V n ω) =
        fun n ↦ W n - ∑ k ∈ range n, rsIntegratingFactor β (k + 1) ω * D k ω :=
      funext fun n ↦ by dsimp [W]; ring
    exact hsub ▸ hW_tendsto.sub hPD_sum.hasSum.tendsto_sum_nat
  obtain ⟨B, _, hQ_le, hQ_tendsto⟩ :=
    exists_ge_one_and_tendsto_prod_one_add (fun k ↦ hβ0 k ω) hβ_sum
  have hQP : ∀ n, (∏ k ∈ range n, (1 + β k ω)) * rsIntegratingFactor β n ω = 1 := fun n ↦ by
    rw [rsIntegratingFactor, prod_inv_distrib, mul_inv_cancel₀]
    exact prod_ne_zero_iff.mpr fun k _ ↦ by linarith [hβ0 k ω]
  have hD_sum : Summable (fun k ↦ D k ω) := by
    refine Summable.of_nonneg_of_le (fun k ↦ hD0 k ω) (fun k ↦ ?_) (hPD_sum.mul_left B)
    calc D k ω = (∏ i ∈ range (k + 1), (1 + β i ω)) *
        (rsIntegratingFactor β (k + 1) ω * D k ω) := by
          rw [← mul_assoc, hQP (k + 1), one_mul]
      _ ≤ B * (rsIntegratingFactor β (k + 1) ω * D k ω) :=
          mul_le_mul_of_nonneg_right (hQ_le (k + 1))
            (mul_nonneg (rsIntegratingFactor_nonneg hβ0 (k + 1) ω) (hD0 k ω))
  have hV_tendsto : Tendsto (fun n ↦ V n ω) atTop
      (𝓝 (B * (z - ((K : ℝ) - ∑' k, rsIntegratingFactor β (k + 1) ω * ξ k ω) -
        ∑' k, rsIntegratingFactor β (k + 1) ω * D k ω))) := by
    have hV_eq : (fun n ↦ V n ω) =
        fun n ↦ (∏ k ∈ range n, (1 + β k ω)) * (rsIntegratingFactor β n ω * V n ω) :=
      funext fun n ↦ by rw [← mul_assoc, hQP n, one_mul]
    exact hV_eq ▸ hQ_tendsto.mul hPV_tendsto
  exact ⟨hD_sum, _, ge_of_tendsto' hV_tendsto hVω, hV_tendsto⟩

/-- **Robbins–Siegmund almost-supermartingale convergence theorem (eventwise form)**: for any
Robbins–Siegmund almost-supermartingale quadruple `(V, β, D, ξ)` on a finite measure space,
for `μ`-almost every `ω`, if `∑ n, β n ω < ∞` and `∑ n, ξ n ω < ∞`, then `∑ n, D n ω < ∞` and
`V n ω` converges as `n → ∞` to a finite nonnegative limit `v ≥ 0`. No `L¹(μ)` integrability
is assumed on `β`, `D`, or `ξ`. -/
theorem IsAlmostSupermartingale.ae_summable_and_exists_tendsto_on_event [IsFiniteMeasure μ]
    (h : IsAlmostSupermartingale V β D ξ ℱ μ) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ β n ω) → Summable (fun n ↦ ξ n ω) →
      Summable (fun n ↦ D n ω) ∧ ∃ v ≥ 0, Tendsto (fun n ↦ V n ω) atTop (𝓝 v) := by
  let β' : ℕ → Ω → ℝ := fun n ω ↦ max (β n ω) 0
  let D' : ℕ → Ω → ℝ := fun n ω ↦ max (D n ω) 0
  let ξ' : ℕ → Ω → ℝ := fun n ω ↦ max (ξ n ω) 0
  have hβ_eq : ∀ n, β n =ᵐ[μ] β' n := fun n ↦ by
    filter_upwards [h.ae_nonneg_β n] with ω hω using (max_eq_left hω).symm
  have hD_eq : ∀ n, D n =ᵐ[μ] D' n := fun n ↦ by
    filter_upwards [h.ae_nonneg_D n] with ω hω using (max_eq_left hω).symm
  have hξ_eq : ∀ n, ξ n =ᵐ[μ] ξ' n := fun n ↦ by
    filter_upwards [h.ae_nonneg_ξ n] with ω hω using (max_eq_left hω).symm
  have h' : IsAlmostSupermartingale V β' D' ξ' ℱ μ :=
    h.congr h.stronglyAdapted_V
      (fun n ↦ @StronglyMeasurable.sup _ _ _ _ (ℱ n) _ _ _
        (h.stronglyAdapted_β n) stronglyMeasurable_const)
      (fun n ↦ @StronglyMeasurable.sup _ _ _ _ (ℱ n) _ _ _
        (h.stronglyAdapted_D n) stronglyMeasurable_const)
      (fun n ↦ @StronglyMeasurable.sup _ _ _ _ (ℱ n) _ _ _
        (h.stronglyAdapted_ξ n) stronglyMeasurable_const)
      (fun _ ↦ EventuallyEq.rfl) hβ_eq hD_eq hξ_eq
  filter_upwards [ae_summable_and_exists_tendsto_on_event_of_nonneg h'
      (fun _ _ ↦ le_max_right _ _) (fun _ _ ↦ le_max_right _ _) (fun _ _ ↦ le_max_right _ _),
    ae_all_iff.mpr hβ_eq, ae_all_iff.mpr hD_eq, ae_all_iff.mpr hξ_eq] with ω hω hβω hDω hξω
    hβ_sum hξ_sum
  obtain ⟨hD'_sum, hV_conv⟩ :=
    hω (by simpa only [← hβω] using hβ_sum) (by simpa only [← hξω] using hξ_sum)
  exact ⟨by simpa only [hDω] using hD'_sum, hV_conv⟩

/-- **Robbins–Siegmund almost-supermartingale convergence theorem (global almost-sure form)**:
if `(V, β, D, ξ)` is a Robbins–Siegmund almost-supermartingale quadruple on a finite measure space
and `∑ n, β n ω < ∞` and `∑ n, ξ n ω < ∞` hold for `μ`-almost every `ω`, then `∑ n, D n ω < ∞`
holds for `μ`-almost every `ω` and `V n` converges `μ`-almost everywhere to a finite nonnegative
limit. -/
theorem IsAlmostSupermartingale.ae_summable_and_exists_tendsto [IsFiniteMeasure μ]
    (h : IsAlmostSupermartingale V β D ξ ℱ μ)
    (hβ : ∀ᵐ ω ∂μ, Summable (fun n ↦ β n ω)) (hξ : ∀ᵐ ω ∂μ, Summable (fun n ↦ ξ n ω)) :
    (∀ᵐ ω ∂μ, Summable (fun n ↦ D n ω)) ∧
      ∀ᵐ ω ∂μ, ∃ v ≥ 0, Tendsto (fun n ↦ V n ω) atTop (𝓝 v) := by
  refine eventually_and.mp ?_
  filter_upwards [h.ae_summable_and_exists_tendsto_on_event, hβ, hξ] with ω hω hβω hξω
  exact hω hβω hξω

/-- **Tonelli almost-everywhere summability lemma**: if `g : ℕ → Ω → ℝ` is a sequence of
`μ`-integrable, `μ`-almost everywhere nonnegative functions whose expectations have a finite sum
`Summable (fun n ↦ ∫ ω, g n ω ∂μ)`, then `Summable (fun n ↦ g n ω)` holds for `μ`-almost every
`ω`. -/
theorem ae_summable_of_nonneg_of_summable_integral {g : ℕ → Ω → ℝ}
    (hg_int : ∀ n, Integrable (g n) μ) (hg_nonneg : ∀ n, 0 ≤ᵐ[μ] g n)
    (hsum : Summable (fun n ↦ ∫ ω, g n ω ∂μ)) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ g n ω) := by
  have hmeas : ∀ n, AEMeasurable (fun ω ↦ ENNReal.ofReal (g n ω)) μ :=
    fun n ↦ (hg_int n).aemeasurable.ennreal_ofReal
  have hlint_lt : (∫⁻ ω, (∑' n, ENNReal.ofReal (g n ω)) ∂μ) < ⊤ := by
    rw [lintegral_tsum hmeas]
    have heq : (fun n ↦ ∫⁻ ω, ENNReal.ofReal (g n ω) ∂μ) =
        fun n ↦ ENNReal.ofReal (∫ ω, g n ω ∂μ) :=
      funext fun n ↦ (ofReal_integral_eq_lintegral_ofReal (hg_int n) (hg_nonneg n)).symm
    exact heq ▸ hsum.tsum_ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hlint_lt.ne,
    ae_all_iff.mpr hg_nonneg] with ω hlt h0
  simpa only [ENNReal.toReal_ofReal (h0 _)] using ENNReal.summable_toReal hlt.ne

/-- **Robbins–Siegmund almost-supermartingale convergence theorem (integrable-series form)**:
if `(V, β, D, ξ)` is a Robbins–Siegmund almost-supermartingale quadruple on a finite measure space
such that `β n` and `ξ n` are `μ`-integrable for all `n : ℕ` and
`Summable (fun n ↦ ∫ ω, β n ω ∂μ)` and `Summable (fun n ↦ ∫ ω, ξ n ω ∂μ)` hold, then
`Summable (fun n ↦ β n ω)`, `Summable (fun n ↦ ξ n ω)`, and `Summable (fun n ↦ D n ω)` hold for
`μ`-almost every `ω`, and `V n` converges `μ`-almost everywhere to a finite nonnegative limit. -/
theorem IsAlmostSupermartingale.ae_summable_and_exists_tendsto_of_summable_integral
    [IsFiniteMeasure μ] (h : IsAlmostSupermartingale V β D ξ ℱ μ)
    (hβ_int : ∀ n, Integrable (β n) μ) (hξ_int : ∀ n, Integrable (ξ n) μ)
    (hβ_sum : Summable (fun n ↦ ∫ ω, β n ω ∂μ))
    (hξ_sum : Summable (fun n ↦ ∫ ω, ξ n ω ∂μ)) :
    (∀ᵐ ω ∂μ, Summable (fun n ↦ β n ω)) ∧
      (∀ᵐ ω ∂μ, Summable (fun n ↦ ξ n ω)) ∧
      (∀ᵐ ω ∂μ, Summable (fun n ↦ D n ω)) ∧
      ∀ᵐ ω ∂μ, ∃ v ≥ 0, Tendsto (fun n ↦ V n ω) atTop (𝓝 v) := by
  have hβ_ae := ae_summable_of_nonneg_of_summable_integral hβ_int h.ae_nonneg_β hβ_sum
  have hξ_ae := ae_summable_of_nonneg_of_summable_integral hξ_int h.ae_nonneg_ξ hξ_sum
  exact ⟨hβ_ae, hξ_ae, h.ae_summable_and_exists_tendsto hβ_ae hξ_ae⟩

end RobbinsSiegmundTheorem

/-! ### Non-vacuity and sharpness witnesses on a nontrivial probability space -/

section Witnesses

private noncomputable def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private instance isProbabilityMeasure_fairCoinMeasure :
    IsProbabilityMeasure fairCoinMeasure := by
  constructor
  simp only [fairCoinMeasure, one_div, Measure.smul_apply, Measure.add_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private lemma isAlmostSupermartingale_fairCoin_geometric :
    IsAlmostSupermartingale
      (fun n ω ↦ (if ω then (2 : ℝ) else 1) * (2⁻¹ : ℝ) ^ n) 0
      (fun n ω ↦ (if ω then (2 : ℝ) else 1) * (2⁻¹ : ℝ) ^ (n + 1)) 0
      (Filtration.const ℕ (⊤ : MeasurableSpace Bool) le_rfl) fairCoinMeasure := by
  have hsm : ∀ f : Bool → ℝ, StronglyMeasurable[(⊤ : MeasurableSpace Bool)] f :=
    fun _ ↦ (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable
  refine ⟨fun _ ↦ hsm _, fun _ ↦ hsm _, fun _ ↦ hsm _, fun _ ↦ hsm _,
    fun _ ↦ Integrable.of_finite,
    fun _ ↦ ae_of_all _ fun ω ↦ by cases ω <;> positivity,
    fun _ ↦ EventuallyLE.rfl,
    fun _ ↦ ae_of_all _ fun ω ↦ by cases ω <;> positivity,
    fun _ ↦ EventuallyLE.rfl, fun n ↦ ?_⟩
  rw [condExp_of_stronglyMeasurable ((Filtration.const ℕ ⊤ le_rfl).le n) (hsm _)
    Integrable.of_finite]
  exact ae_of_all _ fun _ ↦ le_of_eq (by dsimp; ring)

/-- Active non-vacuity witness on the nontrivial two-point space `Bool` equipped with the
fair-coin probability measure and constant full filtration `Filtration.const ℕ ⊤ le_rfl`: the
geometric processes `V n ω = (if ω then 2 else 1) * (2⁻¹ : ℝ) ^ n`, `β = 0`,
`D n ω = (if ω then 2 else 1) * (2⁻¹ : ℝ) ^ (n + 1)`, and `ξ = 0` form a non-constant
Robbins–Siegmund almost-supermartingale quadruple with `∑' n, D n ω = if ω then 2 else 1` and
`Tendsto (fun n ↦ V n ω) atTop (𝓝 0)`. -/
theorem exists_nontrivial_isAlmostSupermartingale_tendsto_zero :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (V β D ξ : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      IsAlmostSupermartingale V β D ξ ℱ μ ∧
      V 0 true ≠ V 0 false ∧
      (∀ ω, Summable (fun n ↦ β n ω)) ∧
      (∀ ω, Summable (fun n ↦ ξ n ω)) ∧
      (∀ ω, Summable (fun n ↦ D n ω) ∧ (∑' n, D n ω) = if ω then 2 else 1) ∧
      ∀ ω, Tendsto (fun n ↦ V n ω) atTop (𝓝 0) := by
  let V : ℕ → Bool → ℝ := fun n ω ↦ (if ω then (2 : ℝ) else 1) * (2⁻¹ : ℝ) ^ n
  let D : ℕ → Bool → ℝ := fun n ω ↦ (if ω then (2 : ℝ) else 1) * (2⁻¹ : ℝ) ^ (n + 1)
  refine ⟨fairCoinMeasure, Filtration.const ℕ ⊤ le_rfl, V, 0, D, 0, inferInstance,
    isAlmostSupermartingale_fairCoin_geometric, by simp [V],
    fun _ ↦ summable_zero, fun _ ↦ summable_zero, ?_, ?_⟩
  · intro ω
    have hD_eq : (fun n : ℕ ↦ D n ω) =
        fun n : ℕ ↦ ((if ω then (2 : ℝ) else 1) * 2⁻¹) * (1 / 2 : ℝ) ^ n :=
      funext fun n ↦ by dsimp [D]; ring
    rw [hD_eq]
    refine ⟨summable_geometric_two.mul_left _, ?_⟩
    rw [tsum_mul_left, tsum_geometric_two]; ring
  · intro ω
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by positivity)
        (by norm_num)).const_mul (if ω then (2 : ℝ) else 1)

/-- Sharpness witness for the Robbins–Siegmund theorem on `Bool`: the processes
`V n ω = n + if ω then 2 else 1`, `β = 0`, `D = 0`, and `ξ = 1` form a valid
`IsAlmostSupermartingale` quadruple with `Summable (fun n ↦ β n ω)` whose non-summable additive
noise `ξ = 1` drives `Tendsto (fun n ↦ V n ω) atTop atTop` for every `ω : Bool`, so `V n ω` fails
to converge in `ℝ`. -/
theorem exists_isAlmostSupermartingale_tendsto_atTop_of_not_summable :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (V β D ξ : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      IsAlmostSupermartingale V β D ξ ℱ μ ∧
      (∀ ω, Summable (fun n ↦ β n ω)) ∧
      (∀ ω, ¬ Summable (fun n ↦ ξ n ω)) ∧
      (∀ ω, Tendsto (fun n ↦ V n ω) atTop atTop) ∧
      ∀ ω, ¬ ∃ v : ℝ, Tendsto (fun n ↦ V n ω) atTop (𝓝 v) := by
  let V : ℕ → Bool → ℝ := fun n ω ↦ (n : ℝ) + if ω then 2 else 1
  let ξ : ℕ → Bool → ℝ := fun _ _ ↦ 1
  have hnot_sum : ∀ ω : Bool, ¬ Summable (fun n ↦ ξ n ω) := fun _ hsum ↦
    one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)
  refine ⟨fairCoinMeasure, Filtration.const ℕ ⊤ le_rfl, V, 0, 0, ξ, inferInstance, ?_,
    fun _ ↦ summable_zero, hnot_sum,
    fun _ ↦ tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds,
    fun _ ⟨v, hv⟩ ↦ not_tendsto_nhds_of_tendsto_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) v hv⟩
  have hsm : ∀ f : Bool → ℝ, StronglyMeasurable[(⊤ : MeasurableSpace Bool)] f :=
    fun _ ↦ (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable
  refine ⟨fun _ ↦ hsm _, fun _ ↦ hsm _, fun _ ↦ hsm _, fun _ ↦ hsm _,
    fun _ ↦ Integrable.of_finite,
    fun _ ↦ ae_of_all _ fun ω ↦ by cases ω <;> positivity,
    fun _ ↦ EventuallyLE.rfl, fun _ ↦ EventuallyLE.rfl,
    fun _ ↦ ae_of_all _ fun _ ↦ zero_le_one, fun n ↦ ?_⟩
  rw [condExp_of_stronglyMeasurable ((Filtration.const ℕ ⊤ le_rfl).le n) (hsm _)
    Integrable.of_finite]
  exact ae_of_all _ fun _ ↦ by dsimp [V, ξ]; push_cast; linarith

/-- Negative witness on any nontrivial probability space: the exponentially growing process
`V' n ω = (3 : ℝ) ^ n` with `β' = D' = ξ' = 0` fails `IsAlmostSupermartingale`. -/
theorem not_isAlmostSupermartingale_three_pow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ¬ IsAlmostSupermartingale (fun n _ ↦ (3 : ℝ) ^ n) 0 0 0 ℱ μ := by
  intro h
  have hle := h.condExp_le 0
  rw [condExp_const (ℱ.le 0) ((3 : ℝ) ^ 1)] at hle
  have hfalse : ∀ᵐ _ ∂μ, False := by
    filter_upwards [hle] with _ hω
    norm_num at hω
  exact NeZero.ne μ (by simpa using hfalse)

/-- Non-vacuity and non-tautology separation on the nontrivial probability space `Bool`: there
exist a probability measure `μ`, a filtration `ℱ`, and nonnegatively valued processes `V⁺, D⁺` and
`V⁻` such that `IsAlmostSupermartingale V⁺ 0 D⁺ 0 ℱ μ` holds while
`¬ IsAlmostSupermartingale V⁻ 0 0 0 ℱ μ`. -/
theorem exists_isAlmostSupermartingale_and_not_isAlmostSupermartingale :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (Vpos Dpos Vneg : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      IsAlmostSupermartingale Vpos 0 Dpos 0 ℱ μ ∧
      ¬ IsAlmostSupermartingale Vneg 0 0 0 ℱ μ :=
  ⟨fairCoinMeasure, Filtration.const ℕ ⊤ le_rfl,
    fun n ω ↦ (if ω then (2 : ℝ) else 1) * (2⁻¹ : ℝ) ^ n,
    fun n ω ↦ (if ω then (2 : ℝ) else 1) * (2⁻¹ : ℝ) ^ (n + 1),
    fun n _ ↦ (3 : ℝ) ^ n,
    inferInstance, isAlmostSupermartingale_fairCoin_geometric,
    not_isAlmostSupermartingale_three_pow _ _⟩

end Witnesses

end MeasureTheory
