/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Statistics/Sequential/ConfidenceSequence.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import OpenWorldRecursiveViability.Upstream.EProcess

import Mathlib.Probability.Distributions.Bernoulli
import OpenWorldRecursiveViability.Upstream.TauStoppedValue

/-!
# Predictable Betting, Sub-Gaussian Tilting, and Time-Uniform Confidence Sequences

Building on `PaperLib.Statistics.Sequential.EProcess`, this module develops predictable betting
wealth processes, sub-Gaussian exponential e-processes and linear boundary crossing bounds, and
time-uniform confidence sequences by e-process inversion:

- **Predictable betting wealth processes**: `bettingWealthProcess X lam μ₀`, proved by two-sided
  predictable truncation `A_k = s ∩ {|K_n| ≤ k ∧ |λ_n| ≤ k}` and monotone convergence to form a
  test supermartingale (hence an e-process) under conditional sub-mean observations and nonnegative
  stakes, and a test martingale of unit expectation under conditionally centered observations and
  arbitrary signed stakes, with zero factor-boundedness assumptions.
- **Sub-Gaussian exponential e-processes and linear boundary crossing**:
  `subgaussianExpProcess X c lam`, its strict positivity, test-supermartingale and e-process
  properties under conditional `c`-sub-Gaussian moment-generating bounds, and the infinite-horizon
  one-sided linear boundary crossing inequality
  `P.real {ω | ∃ n, a + b * n ≤ ∑ k ∈ range n, X k ω} ≤ exp (-2 * a * b / c)`.
- **Time-uniform confidence sequences and running intersections**: `IsConfidenceSequence`,
  `eProcessConfidenceSeq` via e-process inversion, stopped coverage at arbitrary stopping times,
  nested tightening via `runningIntersection` without union-bound loss, and nontrivial positive and
  negative witnesses on `Bool`.

## Main declarations

- `ProbabilityTheory.bettingWealthProcess`,
  `ProbabilityTheory.bettingWealthProcess_eq_prod`,
  `ProbabilityTheory.isTestSupermartingale_bettingWealthProcess`,
  `ProbabilityTheory.isEProcess_bettingWealthProcess`,
  `ProbabilityTheory.isTestMartingale_bettingWealthProcess`,
  `ProbabilityTheory.integral_bettingWealthProcess_eq_one`.
- `ProbabilityTheory.subgaussianExpProcess`,
  `ProbabilityTheory.subgaussianExpProcess_pos`,
  `ProbabilityTheory.isTestSupermartingale_subgaussianExpProcess`,
  `ProbabilityTheory.isEProcess_subgaussianExpProcess`,
  `ProbabilityTheory.measureReal_exists_sum_ge_le_of_condExp_exp_le_at`,
  `ProbabilityTheory.measureReal_exists_sum_ge_le_of_condExp_exp_le`.
- `ProbabilityTheory.IsConfidenceSequence`, `ProbabilityTheory.eProcessConfidenceSeq`,
  `ProbabilityTheory.isConfidenceSequence_eProcessConfidenceSeq`,
  `ProbabilityTheory.IsConfidenceSequence.measureReal_stoppedValue_notMem_le`,
  `ProbabilityTheory.measureReal_stoppedValue_notMem_eProcessConfidenceSeq_le`,
  `ProbabilityTheory.runningIntersection`,
  `ProbabilityTheory.runningIntersection_antitone`,
  `ProbabilityTheory.exists_notMem_runningIntersection_iff`,
  `ProbabilityTheory.IsConfidenceSequence.runningIntersection`.
- `ProbabilityTheory.exists_nontrivial_isConfidenceSequence_and_not`.
-/


open Filter Function Set Topology MeasureTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Predictable betting wealth supermartingale and martingale -/

section PredictableBetting

/-- The predictable betting wealth process starting from unit initial capital `K 0 ω = 1` and
evolving via `K (n + 1) ω = K n ω * (1 + lam n ω * (X n ω - μ₀))`. -/
def bettingWealthProcess {Ω : Type*} (X lam : ℕ → Ω → ℝ) (μ₀ : ℝ) : ℕ → Ω → ℝ
  | 0, _ => 1
  | n + 1, ω => bettingWealthProcess X lam μ₀ n ω * (1 + lam n ω * (X n ω - μ₀))

/-- Definitional recursion for `bettingWealthProcess`. -/
lemma bettingWealthProcess_def {Ω : Type*} (X lam : ℕ → Ω → ℝ) (μ₀ : ℝ) (n : ℕ) (ω : Ω) :
    bettingWealthProcess X lam μ₀ n ω = match n with
      | 0 => 1
      | k + 1 => bettingWealthProcess X lam μ₀ k ω * (1 + lam k ω * (X k ω - μ₀)) := by
  cases n <;> rfl

/-- At time `0`, `bettingWealthProcess X lam μ₀ 0` equals the constant function `1`. -/
@[simp, grind =]
lemma bettingWealthProcess_zero {Ω : Type*} (X lam : ℕ → Ω → ℝ) (μ₀ : ℝ) :
    bettingWealthProcess X lam μ₀ 0 = 1 :=
  rfl

/-- One-step multiplicative update for `bettingWealthProcess`. -/
@[simp, grind =]
lemma bettingWealthProcess_succ {Ω : Type*} (X lam : ℕ → Ω → ℝ) (μ₀ : ℝ) (n : ℕ) (ω : Ω) :
    bettingWealthProcess X lam μ₀ (n + 1) ω =
      bettingWealthProcess X lam μ₀ n ω * (1 + lam n ω * (X n ω - μ₀)) :=
  rfl

/-- Explicit product formula `∏ k ∈ Finset.range n, (1 + lam k ω * (X k ω - μ₀))` for
`bettingWealthProcess`. -/
theorem bettingWealthProcess_eq_prod {Ω : Type*} (X lam : ℕ → Ω → ℝ) (μ₀ : ℝ) (n : ℕ) (ω : Ω) :
    bettingWealthProcess X lam μ₀ n ω =
      ∏ k ∈ Finset.range n, (1 + lam k ω * (X k ω - μ₀)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [bettingWealthProcess_succ, ih, Finset.prod_range_succ]

section Filtered

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}

/-- Strong `ℱ`-adaptedness of `bettingWealthProcess` when `X n` is `ℱ (n + 1)`-measurable and
`lam n` is `ℱ n`-measurable. -/
theorem stronglyAdapted_bettingWealthProcess {X lam : ℕ → Ω → ℝ} {μ₀ : ℝ}
    (hX : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hlam : ∀ n, StronglyMeasurable[ℱ n] (lam n)) :
    StronglyAdapted ℱ (bettingWealthProcess X lam μ₀) := fun n ↦ by
  induction n with
  | zero => exact stronglyMeasurable_const
  | succ n ih =>
    exact (ih.mono (ℱ.mono n.le_succ)).mul (stronglyMeasurable_const.add
      (((hlam n).mono (ℱ.mono n.le_succ)).mul ((hX n).sub stronglyMeasurable_const)))

/-- Coordinatewise `P`-almost-everywhere nonnegativity of `bettingWealthProcess` when each factor
`1 + lam n ω * (X n ω - μ₀)` is `P`-a.e. nonnegative. -/
theorem ae_nonneg_bettingWealthProcess {X lam : ℕ → Ω → ℝ} {μ₀ : ℝ}
    (hfac : ∀ n, 0 ≤ᵐ[P] fun ω ↦ 1 + lam n ω * (X n ω - μ₀)) (n : ℕ) :
    0 ≤ᵐ[P] bettingWealthProcess X lam μ₀ n := by
  induction n with
  | zero => exact Eventually.of_forall fun _ ↦ zero_le_one
  | succ n ih => filter_upwards [ih, hfac n] with ω h1 h2 using mul_nonneg h1 h2

private lemma lintegral_ofReal_indicator_eq_iSup_trunc {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {K lam F : Ω → ℝ} (hK : StronglyMeasurable[m] K) (hlam : StronglyMeasurable[m] lam)
    (hF : StronglyMeasurable[mΩ] F) {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫⁻ ω, ENNReal.ofReal (s.indicator F ω) ∂P =
      ⨆ k : ℕ, ∫⁻ ω,
        ENNReal.ofReal ((s ∩ {x | |K x| ≤ k ∧ |lam x| ≤ k}).indicator F ω) ∂P := by
  let A : ℕ → Set Ω := fun k ↦ s ∩ {x | |K x| ≤ k ∧ |lam x| ≤ k}
  have hA_m (k : ℕ) : MeasurableSet[m] (A k) :=
    hs.inter ((measurableSet_le hK.norm.measurable measurable_const).inter
      (measurableSet_le hlam.norm.measurable measurable_const))
  have hmeas (k : ℕ) : Measurable[mΩ] fun ω ↦ ENNReal.ofReal ((A k).indicator F ω) :=
    (hF.indicator (hm (A k) (hA_m k))).measurable.ennreal_ofReal
  have hmono : Monotone fun (k : ℕ) ω ↦ ENNReal.ofReal ((A k).indicator F ω) := by
    intro i j hij ω; dsimp only
    have hsub : A i ⊆ A j := fun x hx ↦
      ⟨hx.1, hx.2.1.trans (Nat.cast_le.2 hij), hx.2.2.trans (Nat.cast_le.2 hij)⟩
    by_cases hxi : ω ∈ A i
    · rw [Set.indicator_of_mem hxi, Set.indicator_of_mem (hsub hxi)]
    · rw [Set.indicator_of_notMem hxi, ENNReal.ofReal_zero]; exact bot_le
  have hsup : (fun ω ↦ ENNReal.ofReal (s.indicator F ω)) =
      fun ω ↦ ⨆ k : ℕ, ENNReal.ofReal ((A k).indicator F ω) := by
    ext ω; by_cases hω : ω ∈ s
    · obtain ⟨k₀, hk₀⟩ := exists_nat_ge (max |K ω| |lam ω|)
      have hmem₀ : ω ∈ A k₀ := ⟨hω, (le_max_left _ _).trans hk₀, (le_max_right _ _).trans hk₀⟩
      rw [Set.indicator_of_mem hω]
      refine le_antisymm (Set.indicator_of_mem hmem₀ F ▸
        le_iSup (fun k : ℕ ↦ ENNReal.ofReal ((A k).indicator F ω)) k₀) (iSup_le fun k ↦ ?_)
      by_cases hxk : ω ∈ A k
      · rw [Set.indicator_of_mem hxk]
      · rw [Set.indicator_of_notMem hxk, ENNReal.ofReal_zero]; exact bot_le
    · simp [hω, show ∀ k, ω ∉ A k from fun _ hk ↦ hω hk.1]
  rw [hsup, lintegral_iSup hmeas hmono]

private lemma trunc_betting_step [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {K lam X : Ω → ℝ} {μ₀ : ℝ} (hK_m : StronglyMeasurable[m] K) (hK_int : Integrable K P)
    (hlam_m : StronglyMeasurable[m] lam) (hX_int : Integrable X P)
    {s : Set Ω} (hs : MeasurableSet[m] s) (k : ℕ) :
    let A := s ∩ {x | |K x| ≤ k ∧ |lam x| ≤ k}
    let K' := fun ω ↦ K ω * (1 + lam ω * (X ω - μ₀))
    Integrable (A.indicator K') P ∧ ∫ ω, A.indicator K' ω ∂P =
      ∫ ω, A.indicator K ω ∂P + ∫ ω, A.indicator (K * lam) ω * (P[X | m] ω - μ₀) ∂P := by
  intro A K'
  have hA_m : MeasurableSet[m] A :=
    hs.inter ((measurableSet_le hK_m.norm.measurable measurable_const).inter
      (measurableSet_le hlam_m.norm.measurable measurable_const))
  let g : Ω → ℝ := A.indicator (K * lam)
  let Y : Ω → ℝ := X - fun _ ↦ μ₀
  have hg_m : StronglyMeasurable[m] g := (hK_m.mul hlam_m).indicator hA_m
  have hY_int : Integrable Y P := hX_int.sub (integrable_const μ₀)
  have hgY_int : Integrable (g * Y) P := by
    refine (hY_int.norm.const_mul ((k : ℝ) * k)).mono'
      ((hg_m.mono hm).aestronglyMeasurable.mul hY_int.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.mul_apply, norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hω : ω ∈ A
    · simp only [g, Set.indicator_of_mem hω, Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hω.2.1 hω.2.2 (abs_nonneg _) (Nat.cast_nonneg k)
    · simp only [g, Set.indicator_of_notMem hω, norm_zero]; positivity
  have hdecomp : ∀ ω, A.indicator K' ω = A.indicator K ω + (g * Y) ω := fun ω ↦ by
    by_cases hω : ω ∈ A
    · simp only [A, K', g, Y, Set.indicator_of_mem hω, Pi.mul_apply, Pi.sub_apply]; ring
    · simp [g, hω]
  refine ⟨funext hdecomp ▸ (hK_int.indicator (hm A hA_m)).add hgY_int, ?_⟩
  simp_rw [hdecomp]
  rw [integral_add (hK_int.indicator (hm A hA_m)) hgY_int, ← integral_condExp hm (f := g * Y)]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hg_m hgY_int hY_int,
    condExp_sub hX_int (integrable_const μ₀) m] with ω h1 h2
  rw [h1, Pi.mul_apply, h2, Pi.sub_apply, condExp_const hm μ₀]

private lemma betting_step_le_and_eq [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {K lam X : Ω → ℝ} {μ₀ : ℝ} (hK_m : StronglyMeasurable[m] K) (hK_int : Integrable K P)
    (hK_nn : 0 ≤ᵐ[P] K) (hlam_m : StronglyMeasurable[m] lam)
    (hX_m : StronglyMeasurable[mΩ] X) (hX_int : Integrable X P)
    (hfac_nn : 0 ≤ᵐ[P] fun ω ↦ 1 + lam ω * (X ω - μ₀))
    (hdrift_nonpos : ∀ k : ℕ, ∀ t : Set Ω, MeasurableSet[m] t →
      ∫ ω, (t ∩ {x | |K x| ≤ k ∧ |lam x| ≤ k}).indicator (K * lam) ω *
        (P[X | m] ω - μ₀) ∂P ≤ 0) :
    let K' := fun ω ↦ K ω * (1 + lam ω * (X ω - μ₀))
    Integrable K' P ∧
      (∀ s : Set Ω, MeasurableSet[m] s → ∫ ω in s, K' ω ∂P ≤ ∫ ω in s, K ω ∂P) ∧
      ((∀ k : ℕ, ∀ t : Set Ω, MeasurableSet[m] t →
          ∫ ω, (t ∩ {x | |K x| ≤ k ∧ |lam x| ≤ k}).indicator (K * lam) ω *
            (P[X | m] ω - μ₀) ∂P = 0) →
        ∀ s : Set Ω, MeasurableSet[m] s → ∫ ω in s, K ω ∂P = ∫ ω in s, K' ω ∂P) := by
  intro K'
  have hK'_m : StronglyMeasurable[mΩ] K' := (hK_m.mono hm).mul (stronglyMeasurable_const.add
    ((hlam_m.mono hm).mul (hX_m.sub stronglyMeasurable_const)))
  have hK'_nn : 0 ≤ᵐ[P] K' := by filter_upwards [hK_nn, hfac_nn] with ω h1 h2 using mul_nonneg h1 h2
  have hA_meas (k : ℕ) {t : Set Ω} (ht : MeasurableSet[m] t) :
      MeasurableSet[mΩ] (t ∩ {x | |K x| ≤ k ∧ |lam x| ≤ k}) :=
    hm _ (ht.inter ((measurableSet_le hK_m.norm.measurable measurable_const).inter
      (measurableSet_le hlam_m.norm.measurable measurable_const)))
  have hnn_ind {G : Ω → ℝ} (hG : 0 ≤ᵐ[P] G) (S : Set Ω) : 0 ≤ᵐ[P] S.indicator G := by
    filter_upwards [hG] with ω hω using Set.indicator_nonneg (fun _ _ ↦ hω) ω
  have hbound : ∀ t : Set Ω, MeasurableSet[m] t →
      ∫⁻ ω, ENNReal.ofReal (t.indicator K' ω) ∂P ≤ ENNReal.ofReal (∫ ω, t.indicator K ω ∂P) := by
    intro t ht
    rw [lintegral_ofReal_indicator_eq_iSup_trunc hm hK_m hlam_m hK'_m ht]
    refine iSup_le fun k ↦ ?_
    obtain ⟨hk_int, hk_eq⟩ := trunc_betting_step (μ₀ := μ₀) hm hK_m hK_int hlam_m hX_int ht k
    rw [← ofReal_integral_eq_lintegral_ofReal hk_int (hnn_ind hK'_nn _)]
    refine ENNReal.ofReal_le_ofReal (hk_eq.trans_le ?_)
    have hind_le : ∫ ω, (t ∩ {x | |K x| ≤ k ∧ |lam x| ≤ k}).indicator K ω ∂P ≤
        ∫ ω, t.indicator K ω ∂P := by
      refine integral_mono_ae (hK_int.indicator (hA_meas k ht)) (hK_int.indicator (hm t ht)) ?_
      filter_upwards [hK_nn] with ω hKω
      by_cases hω : ω ∈ t ∩ {x | |K x| ≤ k ∧ |lam x| ≤ k}
      · simp [hω, hω.1]
      · rw [Set.indicator_of_notMem hω]; exact Set.indicator_nonneg (fun _ _ ↦ hKω) ω
    linarith [hdrift_nonpos k t ht]
  have hK'_int : Integrable K' P :=
    ⟨hK'_m.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hK'_nn).mpr <| by
      simpa only [Set.indicator_univ] using
        (hbound Set.univ MeasurableSet.univ).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hK'_int, fun s hs ↦ ?_, fun hzero s hs ↦ ?_⟩
  · have hof := hbound s hs
    rw [← ofReal_integral_eq_lintegral_ofReal (hK'_int.indicator (hm s hs)) (hnn_ind hK'_nn s),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae (hnn_ind hK_nn s)),
      integral_indicator (hm s hs), integral_indicator (hm s hs)] at hof
    exact hof
  · have hl_eq : ∫⁻ ω, ENNReal.ofReal (s.indicator K' ω) ∂P =
        ∫⁻ ω, ENNReal.ofReal (s.indicator K ω) ∂P := by
      rw [lintegral_ofReal_indicator_eq_iSup_trunc hm hK_m hlam_m hK'_m hs,
        lintegral_ofReal_indicator_eq_iSup_trunc hm hK_m hlam_m (hK_m.mono hm) hs]
      congr 1 with k
      obtain ⟨hk_int, hk_eq⟩ := trunc_betting_step (μ₀ := μ₀) hm hK_m hK_int hlam_m hX_int hs k
      rw [← ofReal_integral_eq_lintegral_ofReal hk_int (hnn_ind hK'_nn _),
        ← ofReal_integral_eq_lintegral_ofReal (hK_int.indicator (hA_meas k hs)) (hnn_ind hK_nn _),
        hk_eq, hzero k s hs, add_zero]
    rw [← ofReal_integral_eq_lintegral_ofReal (hK'_int.indicator (hm s hs)) (hnn_ind hK'_nn s),
      ← ofReal_integral_eq_lintegral_ofReal (hK_int.indicator (hm s hs)) (hnn_ind hK_nn s)]
      at hl_eq
    have hreal := congrArg ENNReal.toReal hl_eq
    rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae (hnn_ind hK'_nn s)),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae (hnn_ind hK_nn s)),
      integral_indicator (hm s hs), integral_indicator (hm s hs)] at hreal
    exact hreal.symm

/-- **Predictable betting wealth supermartingale**: under a probability measure `P`, if each
observation `X n` is `ℱ (n + 1)`-measurable and `P`-integrable with `P[X n | ℱ n] ≤ᵐ[P] μ₀` and
each predictable stake `lam n` is `ℱ n`-measurable and `P`-a.e. nonnegative with
`1 + lam n * (X n - μ₀) ≥ 0` `P`-a.e., then `bettingWealthProcess X lam μ₀` is a test
supermartingale (requiring no boundedness assumptions on `X n` or `lam n`). -/
theorem isTestSupermartingale_bettingWealthProcess [IsProbabilityMeasure P] {X lam : ℕ → Ω → ℝ}
    {μ₀ : ℝ} (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_int : ∀ n, Integrable (X n) P) (hlam_meas : ∀ n, StronglyMeasurable[ℱ n] (lam n))
    (hfac_nn : ∀ n, 0 ≤ᵐ[P] fun ω ↦ 1 + lam n ω * (X n ω - μ₀))
    (hlam_nn : ∀ n, 0 ≤ᵐ[P] lam n) (hcond : ∀ n, P[X n | ℱ n] ≤ᵐ[P] fun _ ↦ μ₀) :
    IsTestSupermartingale (bettingWealthProcess X lam μ₀) ℱ P := by
  have hadp := stronglyAdapted_bettingWealthProcess (μ₀ := μ₀) hX_meas hlam_meas
  have hnn := ae_nonneg_bettingWealthProcess (P := P) hfac_nn
  have hXm (n : ℕ) : StronglyMeasurable[mΩ] (X n) := (hX_meas n).mono (ℱ.le (n + 1))
  have hdrift (n k : ℕ) (t : Set Ω) (_ : MeasurableSet[ℱ n] t) :
      ∫ ω, (t ∩ {x | |bettingWealthProcess X lam μ₀ n x| ≤ k ∧ |lam n x| ≤ k}).indicator
          (bettingWealthProcess X lam μ₀ n * lam n) ω * (P[X n | ℱ n] ω - μ₀) ∂P ≤ 0 :=
    integral_nonpos_of_ae (by
      filter_upwards [hnn n, hlam_nn n, hcond n] with ω hKω hlamω hcω
      exact mul_nonpos_of_nonneg_of_nonpos
        (Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hKω hlamω) ω) (sub_nonpos.mpr hcω))
  have hint : ∀ n, Integrable (bettingWealthProcess X lam μ₀ n) P := fun n ↦ by
    induction n with
    | zero => exact integrable_const 1
    | succ n ih => exact (betting_step_le_and_eq (ℱ.le n) (hadp n) ih (hnn n) (hlam_meas n)
        (hXm n) (hX_int n) (hfac_nn n) (hdrift n)).1
  exact ⟨supermartingale_of_setIntegral_succ_le hadp hint fun n s hs ↦
    (betting_step_le_and_eq (ℱ.le n) (hadp n) (hint n) (hnn n) (hlam_meas n)
      (hXm n) (hX_int n) (hfac_nn n) (hdrift n)).2.1 s hs, hnn, by simp⟩

/-- Under the hypotheses of `isTestSupermartingale_bettingWealthProcess`,
`bettingWealthProcess X lam μ₀` is an e-process. -/
theorem isEProcess_bettingWealthProcess [IsProbabilityMeasure P] {X lam : ℕ → Ω → ℝ} {μ₀ : ℝ}
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_int : ∀ n, Integrable (X n) P) (hlam_meas : ∀ n, StronglyMeasurable[ℱ n] (lam n))
    (hfac_nn : ∀ n, 0 ≤ᵐ[P] fun ω ↦ 1 + lam n ω * (X n ω - μ₀))
    (hlam_nn : ∀ n, 0 ≤ᵐ[P] lam n) (hcond : ∀ n, P[X n | ℱ n] ≤ᵐ[P] fun _ ↦ μ₀) :
    IsEProcess (bettingWealthProcess X lam μ₀) ℱ P :=
  (isTestSupermartingale_bettingWealthProcess hX_meas hX_int hlam_meas hfac_nn hlam_nn
    hcond).isEProcess

/-- **Predictable betting wealth martingale**: under a probability measure `P`, if each observation
`X n` is `ℱ (n + 1)`-measurable and `P`-integrable with `P[X n | ℱ n] =ᵐ[P] μ₀` and each
predictable signed stake `lam n` is `ℱ n`-measurable with `1 + lam n * (X n - μ₀) ≥ 0` `P`-a.e.,
then `bettingWealthProcess X lam μ₀` is a test martingale (with no sign or boundedness restriction
on `lam n`). -/
theorem isTestMartingale_bettingWealthProcess [IsProbabilityMeasure P] {X lam : ℕ → Ω → ℝ}
    {μ₀ : ℝ} (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_int : ∀ n, Integrable (X n) P) (hlam_meas : ∀ n, StronglyMeasurable[ℱ n] (lam n))
    (hfac_nn : ∀ n, 0 ≤ᵐ[P] fun ω ↦ 1 + lam n ω * (X n ω - μ₀))
    (hcond : ∀ n, P[X n | ℱ n] =ᵐ[P] fun _ ↦ μ₀) :
    IsTestMartingale (bettingWealthProcess X lam μ₀) ℱ P := by
  let K := bettingWealthProcess X lam μ₀
  have hadp := stronglyAdapted_bettingWealthProcess (μ₀ := μ₀) hX_meas hlam_meas
  have hnn := ae_nonneg_bettingWealthProcess (P := P) hfac_nn
  have hXm (n : ℕ) : StronglyMeasurable[mΩ] (X n) := (hX_meas n).mono (ℱ.le (n + 1))
  have hzero (n k : ℕ) (t : Set Ω) (_ : MeasurableSet[ℱ n] t) :
      ∫ ω, (t ∩ {x | |K n x| ≤ k ∧ |lam n x| ≤ k}).indicator (K n * lam n) ω *
          (P[X n | ℱ n] ω - μ₀) ∂P = 0 := by
    have hae0 : (fun ω ↦ (t ∩ {x | |K n x| ≤ k ∧ |lam n x| ≤ k}).indicator (K n * lam n) ω *
        (P[X n | ℱ n] ω - μ₀)) =ᵐ[P] 0 := by filter_upwards [hcond n] with ω hcω; simp [hcω]
    rw [integral_congr_ae hae0]; simp
  have hdrift (n k : ℕ) (t : Set Ω) (ht : MeasurableSet[ℱ n] t) := (hzero n k t ht).le
  have hint : ∀ n, Integrable (K n) P := fun n ↦ by
    induction n with
    | zero => exact integrable_const 1
    | succ n ih => exact (betting_step_le_and_eq (ℱ.le n) (hadp n) ih (hnn n) (hlam_meas n)
        (hXm n) (hX_int n) (hfac_nn n) (hdrift n)).1
  exact ⟨martingale_of_setIntegral_eq_succ hadp hint fun n s hs ↦
    (betting_step_le_and_eq (ℱ.le n) (hadp n) (hint n) (hnn n) (hlam_meas n)
      (hXm n) (hX_int n) (hfac_nn n) (hdrift n)).2.2 (hzero n) s hs, hnn,
    by simp⟩

/-- Under `P[X n | ℱ n] =ᵐ[P] μ₀` and predictable signed stakes keeping wealth nonnegative, every
coordinate of `bettingWealthProcess X lam μ₀` has unit expectation `∫ ω, K n ω ∂P = 1`. -/
theorem integral_bettingWealthProcess_eq_one [IsProbabilityMeasure P] {X lam : ℕ → Ω → ℝ}
    {μ₀ : ℝ} (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_int : ∀ n, Integrable (X n) P) (hlam_meas : ∀ n, StronglyMeasurable[ℱ n] (lam n))
    (hfac_nn : ∀ n, 0 ≤ᵐ[P] fun ω ↦ 1 + lam n ω * (X n ω - μ₀))
    (hcond : ∀ n, P[X n | ℱ n] =ᵐ[P] fun _ ↦ μ₀) (n : ℕ) :
    ∫ ω, bettingWealthProcess X lam μ₀ n ω ∂P = 1 :=
  (isTestMartingale_bettingWealthProcess hX_meas hX_int hlam_meas hfac_nn hcond).integral_eq_one n

/-- Under `P[X n | ℱ n] =ᵐ[P] μ₀`, `bettingWealthProcess X lam μ₀` is an e-process for arbitrary
signed predictable stakes keeping wealth nonnegative. -/
theorem isEProcess_bettingWealthProcess_of_condExp_eq [IsProbabilityMeasure P]
    {X lam : ℕ → Ω → ℝ} {μ₀ : ℝ} (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_int : ∀ n, Integrable (X n) P) (hlam_meas : ∀ n, StronglyMeasurable[ℱ n] (lam n))
    (hfac_nn : ∀ n, 0 ≤ᵐ[P] fun ω ↦ 1 + lam n ω * (X n ω - μ₀))
    (hcond : ∀ n, P[X n | ℱ n] =ᵐ[P] fun _ ↦ μ₀) :
    IsEProcess (bettingWealthProcess X lam μ₀) ℱ P :=
  (isTestMartingale_bettingWealthProcess hX_meas hX_int hlam_meas hfac_nn hcond).isEProcess

end Filtered

end PredictableBetting

/-! ### Sub-Gaussian exponential test supermartingale and linear boundary crossing -/

section SubgaussianExponential

/-- The sub-Gaussian exponential tilting process
`M n ω = exp (lam * (∑ k ∈ Finset.range n, X k ω) - c * lam ^ 2 * n / 2)`. -/
noncomputable def subgaussianExpProcess {Ω : Type*} (X : ℕ → Ω → ℝ) (c lam : ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  Real.exp (lam * (∑ k ∈ Finset.range n, X k ω) - c * lam ^ 2 * n / 2)

/-- Definitional formula for `subgaussianExpProcess`. -/
lemma subgaussianExpProcess_def {Ω : Type*} (X : ℕ → Ω → ℝ) (c lam : ℝ) (n : ℕ) (ω : Ω) :
    subgaussianExpProcess X c lam n ω =
      Real.exp (lam * (∑ k ∈ Finset.range n, X k ω) - c * lam ^ 2 * n / 2) :=
  rfl

/-- At time `0`, `subgaussianExpProcess X c lam 0` equals the constant function `1`. -/
@[simp, grind =]
lemma subgaussianExpProcess_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (c lam : ℝ) :
    subgaussianExpProcess X c lam 0 = 1 := by
  ext ω; simp [subgaussianExpProcess]

/-- Multiplicative one-step recurrence for `subgaussianExpProcess`. -/
lemma subgaussianExpProcess_succ {Ω : Type*} (X : ℕ → Ω → ℝ) (c lam : ℝ) (n : ℕ) (ω : Ω) :
    subgaussianExpProcess X c lam (n + 1) ω =
      subgaussianExpProcess X c lam n ω * Real.exp (lam * X n ω - c * lam ^ 2 / 2) := by
  simp only [subgaussianExpProcess, ← Real.exp_add, Finset.sum_range_succ, Nat.cast_add,
    Nat.cast_one]
  congr 1; ring

/-- Every coordinate of `subgaussianExpProcess` is strictly positive everywhere. -/
theorem subgaussianExpProcess_pos {Ω : Type*} (X : ℕ → Ω → ℝ) (c lam : ℝ) (n : ℕ) (ω : Ω) :
    0 < subgaussianExpProcess X c lam n ω :=
  Real.exp_pos _

/-- Every coordinate of `subgaussianExpProcess` is nonnegative everywhere. -/
lemma subgaussianExpProcess_nonneg {Ω : Type*} (X : ℕ → Ω → ℝ) (c lam : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ subgaussianExpProcess X c lam n ω :=
  (subgaussianExpProcess_pos X c lam n ω).le

section Filtered

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}

/-- **Sub-Gaussian exponential test supermartingale**: under a probability measure `P`, if each
`X n` is `ℱ (n + 1)`-measurable with `exp (lam * X n)` integrable and
`P[fun ω ↦ exp (lam * X n ω) | ℱ n] ≤ᵐ[P] exp (c * lam ^ 2 / 2)`, then
`subgaussianExpProcess X c lam` is a test supermartingale. -/
theorem isTestSupermartingale_subgaussianExpProcess [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {c lam : ℝ} (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_int : ∀ n, Integrable (fun ω ↦ Real.exp (lam * X n ω)) P)
    (hmgf : ∀ n, P[fun ω ↦ Real.exp (lam * X n ω) | ℱ n] ≤ᵐ[P]
      fun _ ↦ Real.exp (c * lam ^ 2 / 2)) :
    IsTestSupermartingale (subgaussianExpProcess X c lam) ℱ P := by
  let Y : ℕ → Ω → ℝ := fun n ω ↦ Real.exp (lam * X n ω - c * lam ^ 2 / 2)
  have h_eq : subgaussianExpProcess X c lam = bettingWealthProcess Y 1 1 := by
    ext n ω; induction n with
    | zero => simp
    | succ n ih => rw [subgaussianExpProcess_succ, bettingWealthProcess_succ, ih]; simp [Y]
  have hY_meas (n : ℕ) : StronglyMeasurable[ℱ (n + 1)] (Y n) :=
    Real.continuous_exp.comp_stronglyMeasurable
      (((hX_meas n).const_mul lam).sub stronglyMeasurable_const)
  have hY_fac (n : ℕ) : Y n = fun ω ↦ Real.exp (-c * lam ^ 2 / 2) * Real.exp (lam * X n ω) := by
    ext ω; simp only [Y, ← Real.exp_add]; congr 1; ring
  have hY_cond (n : ℕ) : P[Y n | ℱ n] ≤ᵐ[P] fun _ ↦ 1 := by
    have hsmul : P[Y n | ℱ n] =ᵐ[P]
        Real.exp (-c * lam ^ 2 / 2) • P[fun ω ↦ Real.exp (lam * X n ω) | ℱ n] := by
      rw [hY_fac n]
      exact condExp_smul (Real.exp (-c * lam ^ 2 / 2)) (fun ω ↦ Real.exp (lam * X n ω)) (ℱ n)
    filter_upwards [hsmul, hmgf n] with ω h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul]
    calc Real.exp (-c * lam ^ 2 / 2) * P[fun x ↦ Real.exp (lam * X n x) | ℱ n] ω
        ≤ Real.exp (-c * lam ^ 2 / 2) * Real.exp (c * lam ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  exact h_eq ▸ isTestSupermartingale_bettingWealthProcess hY_meas
    (fun n ↦ hY_fac n ▸ (hX_int n).const_mul _) (fun _ ↦ stronglyMeasurable_const)
    (fun n ↦ Eventually.of_forall fun ω ↦ by simp [Y, Real.exp_nonneg])
    (fun _ ↦ Eventually.of_forall fun _ ↦ zero_le_one) hY_cond

/-- Under the hypotheses of `isTestSupermartingale_subgaussianExpProcess`,
`subgaussianExpProcess X c lam` is an e-process. -/
theorem isEProcess_subgaussianExpProcess [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {c lam : ℝ}
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_int : ∀ n, Integrable (fun ω ↦ Real.exp (lam * X n ω)) P)
    (hmgf : ∀ n, P[fun ω ↦ Real.exp (lam * X n ω) | ℱ n] ≤ᵐ[P]
      fun _ ↦ Real.exp (c * lam ^ 2 / 2)) :
    IsEProcess (subgaussianExpProcess X c lam) ℱ P :=
  (isTestSupermartingale_subgaussianExpProcess hX_meas hX_int hmgf).isEProcess

/-- **One-sided linear boundary crossing at optimal tilt `2 * b / c`**: for `0 < c`, arbitrary
intercept `a : ℝ`, and slope `0 ≤ b`, if `X n` satisfies the conditional `c`-sub-Gaussian MGF bound
at `lam = 2 * b / c`, then
`P.real {ω | ∃ n : ℕ, a + b * n ≤ ∑ k ∈ Finset.range n, X k ω} ≤ Real.exp (-2 * a * b / c)`. -/
theorem measureReal_exists_sum_ge_le_of_condExp_exp_le_at [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {c a b : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_int : ∀ n, Integrable (fun ω ↦ Real.exp ((2 * b / c) * X n ω)) P)
    (hmgf : ∀ n, P[fun ω ↦ Real.exp ((2 * b / c) * X n ω) | ℱ n] ≤ᵐ[P]
      fun _ ↦ Real.exp (c * (2 * b / c) ^ 2 / 2)) :
    P.real {ω | ∃ n : ℕ, a + b * n ≤ ∑ k ∈ Finset.range n, X k ω} ≤
      Real.exp (-2 * a * b / c) := by
  by_cases hb0 : b = 0
  · subst hb0
    simpa only [mul_zero, zero_div, Real.exp_zero] using
      (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ
  · let lam : ℝ := 2 * b / c
    have hlam_pos : 0 < lam := div_pos (mul_pos zero_lt_two (lt_of_le_of_ne hb (Ne.symm hb0))) hc
    let α : ℝ := Real.exp (-2 * a * b / c)
    have hsub : {ω | ∃ n : ℕ, a + b * n ≤ ∑ k ∈ Finset.range n, X k ω} ⊆
        {ω | ∃ n : ℕ, 1 / α ≤ subgaussianExpProcess X c lam n ω} := by
      rintro ω ⟨n, hn⟩; refine ⟨n, ?_⟩
      have h1div : 1 / α = Real.exp (2 * a * b / c) := by
        dsimp only [α]; rw [one_div, show -2 * a * b / c = -(2 * a * b / c) by ring,
          Real.exp_neg, inv_inv]
      rw [h1div, subgaussianExpProcess_def, Real.exp_le_exp]
      have hmul := mul_le_mul_of_nonneg_left hn hlam_pos.le
      have halg : 2 * a * b / c = lam * (a + b * n) - c * lam ^ 2 * n / 2 := by
        have hc_ne : c ≠ 0 := hc.ne'; dsimp only [lam]; field_simp; ring
      linarith
    exact (measureReal_mono hsub (measure_ne_top P _)).trans
      ((isEProcess_subgaussianExpProcess hX_meas hX_int hmgf).measureReal_exists_one_div_le
        (Real.exp_pos _))

/-- **One-sided linear boundary crossing for conditionally `c`-sub-Gaussian increments**: for
`0 < c`, `a : ℝ`, and `0 ≤ b`, if `X n` satisfies the conditional `c`-sub-Gaussian MGF bound for
all `lam : ℝ`, then
`P.real {ω | ∃ n : ℕ, a + b * n ≤ ∑ k ∈ Finset.range n, X k ω} ≤ Real.exp (-2 * a * b / c)`. -/
theorem measureReal_exists_sum_ge_le_of_condExp_exp_le [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {c a b : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_int : ∀ (lam : ℝ) (n : ℕ), Integrable (fun ω ↦ Real.exp (lam * X n ω)) P)
    (hmgf : ∀ (lam : ℝ) (n : ℕ), P[fun ω ↦ Real.exp (lam * X n ω) | ℱ n] ≤ᵐ[P]
      fun _ ↦ Real.exp (c * lam ^ 2 / 2)) :
    P.real {ω | ∃ n : ℕ, a + b * n ≤ ∑ k ∈ Finset.range n, X k ω} ≤
      Real.exp (-2 * a * b / c) :=
  measureReal_exists_sum_ge_le_of_condExp_exp_le_at hc hb hX_meas (hX_int (2 * b / c))
    (hmgf (2 * b / c))

end Filtered

end SubgaussianExponential

/-! ### Time-uniform confidence sequences and running intersections -/

section ConfidenceSequences

variable {Ω Θ : Type*} {mΩ : MeasurableSpace Ω}

/-- A sequence of random parameter sets `C : ℕ → Ω → Set Θ` is a *time-uniform `(1 - α)`-confidence
sequence* on `(Ω, ℱ)` for `P : Θ → Measure Ω` if each `{ω | θ ∈ C n ω}` is `ℱ n`-measurable and
`(P θ).real {ω | ∃ n : ℕ, θ ∉ C n ω} ≤ α` for every `θ : Θ`. -/
def IsConfidenceSequence (ℱ : Filtration ℕ mΩ) (P : Θ → Measure Ω) (C : ℕ → Ω → Set Θ)
    (α : ℝ) : Prop :=
  (∀ θ n, MeasurableSet[ℱ n] {ω | θ ∈ C n ω}) ∧ ∀ θ, (P θ).real {ω | ∃ n : ℕ, θ ∉ C n ω} ≤ α

/-- Definitional expansion of `IsConfidenceSequence`. -/
lemma isConfidenceSequence_def (ℱ : Filtration ℕ mΩ) (P : Θ → Measure Ω) (C : ℕ → Ω → Set Θ)
    (α : ℝ) : IsConfidenceSequence ℱ P C α =
      ((∀ θ n, MeasurableSet[ℱ n] {ω | θ ∈ C n ω}) ∧
        ∀ θ, (P θ).real {ω | ∃ n : ℕ, θ ∉ C n ω} ≤ α) :=
  rfl

/-- Characterization of `IsConfidenceSequence` by adaptedness of coverage events and uniform
miscoverage bound `≤ α`. -/
lemma isConfidenceSequence_iff {ℱ : Filtration ℕ mΩ} {P : Θ → Measure Ω} {C : ℕ → Ω → Set Θ}
    {α : ℝ} : IsConfidenceSequence ℱ P C α ↔
      (∀ θ n, MeasurableSet[ℱ n] {ω | θ ∈ C n ω}) ∧
        ∀ θ, (P θ).real {ω | ∃ n : ℕ, θ ∉ C n ω} ≤ α :=
  Iff.rfl

/-- For a confidence sequence `C`, the coverage event `{ω | θ ∈ C n ω}` is `ℱ n`-measurable. -/
lemma IsConfidenceSequence.measurableSet_mem {ℱ : Filtration ℕ mΩ} {P : Θ → Measure Ω}
    {C : ℕ → Ω → Set Θ} {α : ℝ} (h : IsConfidenceSequence ℱ P C α) (θ : Θ) (n : ℕ) :
    MeasurableSet[ℱ n] {ω | θ ∈ C n ω} := h.1 θ n

/-- For a confidence sequence `C`, the miscoverage event `{ω | θ ∉ C n ω}` is `ℱ n`-measurable. -/
lemma IsConfidenceSequence.measurableSet_notMem {ℱ : Filtration ℕ mΩ} {P : Θ → Measure Ω}
    {C : ℕ → Ω → Set Θ} {α : ℝ} (h : IsConfidenceSequence ℱ P C α) (θ : Θ) (n : ℕ) :
    MeasurableSet[ℱ n] {ω | θ ∉ C n ω} := (h.measurableSet_mem θ n).compl

/-- For a confidence sequence `C`, the cumulative miscoverage probability under `P θ` is at most
`α`. -/
lemma IsConfidenceSequence.measureReal_exists_notMem_le {ℱ : Filtration ℕ mΩ}
    {P : Θ → Measure Ω} {C : ℕ → Ω → Set Θ} {α : ℝ} (h : IsConfidenceSequence ℱ P C α)
    (θ : Θ) : (P θ).real {ω | ∃ n : ℕ, θ ∉ C n ω} ≤ α := h.2 θ

/-- For any stopping time `τ`, `{ω | τ ω ≠ ⊤ ∧ θ ∉ stoppedValue C τ ω}` belongs to the stopped
σ-algebra `hτ.measurableSpace`. -/
theorem IsConfidenceSequence.measurableSet_stoppedValue_notMem {ℱ : Filtration ℕ mΩ}
    {P : Θ → Measure Ω} {C : ℕ → Ω → Set Θ} {α : ℝ} (h : IsConfidenceSequence ℱ P C α)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (θ : Θ) :
    MeasurableSet[hτ.measurableSpace] {ω | τ ω ≠ ⊤ ∧ θ ∉ stoppedValue C τ ω} := by
  have heq : {ω | τ ω ≠ ⊤ ∧ θ ∉ stoppedValue C τ ω} =
      ⋃ k : ℕ, ({ω | θ ∉ C k ω} ∩ {ω | τ ω = k}) := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    refine ⟨fun ⟨htop, hnot⟩ ↦ ?_, fun ⟨k, hnot, hτk⟩ ↦ ?_⟩
    · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
      exact ⟨k, by rwa [stoppedValue_of_eq hk.symm] at hnot, hk.symm⟩
    · exact ⟨by simp [hτk], by rwa [stoppedValue_of_eq hτk]⟩
  exact heq ▸ MeasurableSet.iUnion fun k ↦
    (hτ.measurableSet_inter_eq_iff {ω | θ ∉ C k ω} k).mpr
      ((h.measurableSet_notMem θ k).inter (hτ.measurableSet_eq k))

/-- **Anytime-valid stopped coverage for confidence sequences**: for any confidence sequence `C`,
any `θ` with finite measure `P θ`, and any random time `τ : Ω → WithTop ℕ`,
`(P θ).real {ω | τ ω ≠ ⊤ ∧ θ ∉ stoppedValue C τ ω} ≤ α`. -/
theorem IsConfidenceSequence.measureReal_stoppedValue_notMem_le {ℱ : Filtration ℕ mΩ}
    {P : Θ → Measure Ω} {C : ℕ → Ω → Set Θ} {α : ℝ} (h : IsConfidenceSequence ℱ P C α)
    (θ : Θ) [IsFiniteMeasure (P θ)] (τ : Ω → WithTop ℕ) :
    (P θ).real {ω | τ ω ≠ ⊤ ∧ θ ∉ stoppedValue C τ ω} ≤ α := by
  have hsub : {ω | τ ω ≠ ⊤ ∧ θ ∉ stoppedValue C τ ω} ⊆ {ω | ∃ n : ℕ, θ ∉ C n ω} := by
    rintro ω ⟨htop, hnot⟩; obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
    exact ⟨k, by rwa [stoppedValue_of_eq hk.symm] at hnot⟩
  exact (measureReal_mono hsub (measure_ne_top (P θ) _)).trans (h.measureReal_exists_notMem_le θ)

/-- The confidence sequence obtained by inverting a parameter-indexed family of e-processes `E θ`
at threshold `1 / α`: `eProcessConfidenceSeq E α n ω = {θ | E θ n ω < 1 / α}`. -/
def eProcessConfidenceSeq (E : Θ → ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) : Set Θ :=
  {θ | E θ n ω < 1 / α}

/-- Definitional formula for `eProcessConfidenceSeq`. -/
lemma eProcessConfidenceSeq_def (E : Θ → ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) :
    eProcessConfidenceSeq E α n ω = {θ | E θ n ω < 1 / α} :=
  rfl

/-- Membership characterization of `eProcessConfidenceSeq`: `θ` belongs to the confidence set at
time `n` iff `E θ n ω < 1 / α`. -/
@[simp, grind =]
lemma mem_eProcessConfidenceSeq_iff {E : Θ → ℕ → Ω → ℝ} {α : ℝ} {n : ℕ} {ω : Ω} {θ : Θ} :
    θ ∈ eProcessConfidenceSeq E α n ω ↔ E θ n ω < 1 / α :=
  Iff.rfl

/-- **Time-uniform confidence sequence by e-process inversion**: if `E θ` is an e-process under
`P θ` for every `θ : Θ` and `0 < α`, then `eProcessConfidenceSeq E α` is a time-uniform
`(1 - α)`-confidence sequence. -/
theorem isConfidenceSequence_eProcessConfidenceSeq {ℱ : Filtration ℕ mΩ} {P : Θ → Measure Ω}
    {E : Θ → ℕ → Ω → ℝ} {α : ℝ} (hα : 0 < α) (hE : ∀ θ, IsEProcess (E θ) ℱ (P θ)) :
    IsConfidenceSequence ℱ P (eProcessConfidenceSeq E α) α := by
  refine ⟨fun θ n ↦ measurableSet_lt ((hE θ).stronglyAdapted n).measurable measurable_const,
    fun θ ↦ ?_⟩
  have hset : {ω | ∃ n : ℕ, θ ∉ eProcessConfidenceSeq E α n ω} =
      {ω | ∃ n : ℕ, 1 / α ≤ E θ n ω} := by ext ω; simp [not_lt]
  exact hset ▸ (hE θ).measureReal_exists_one_div_le hα

/-- **Stopped miscoverage bound for `eProcessConfidenceSeq`** at any `ℱ`-stopping time `τ`. -/
theorem measureReal_stoppedValue_notMem_eProcessConfidenceSeq_le {ℱ : Filtration ℕ mΩ}
    {P : Θ → Measure Ω} {E : Θ → ℕ → Ω → ℝ} {α : ℝ} (hα : 0 < α) {θ : Θ}
    (hE : IsEProcess (E θ) ℱ (P θ)) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    (P θ).real {ω | τ ω ≠ ⊤ ∧ θ ∉ stoppedValue (eProcessConfidenceSeq E α) τ ω} ≤ α := by
  have heq : {ω | τ ω ≠ ⊤ ∧ θ ∉ stoppedValue (eProcessConfidenceSeq E α) τ ω} =
      {ω | 1 / α ≤ {x | τ x ≠ ⊤}.indicator (stoppedValue (E θ) τ) ω} := by
    ext ω; by_cases htop : τ ω = ⊤
    · have hnot : ω ∉ {x | τ x ≠ ⊤} := by simp [htop]
      simp only [mem_ofPred_eq, htop, ne_eq, not_true_eq_false, false_and,
        Set.indicator_of_notMem hnot]
      exact iff_of_false id (not_le_of_gt (one_div_pos.mpr hα))
    · have hmem : ω ∈ {x | τ x ≠ ⊤} := htop
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
      change (τ ω ≠ ⊤ ∧ θ ∉ stoppedValue (eProcessConfidenceSeq E α) τ ω) ↔
        1 / α ≤ {x | τ x ≠ ⊤}.indicator (stoppedValue (E θ) τ) ω
      rw [Set.indicator_of_mem hmem, stoppedValue_of_eq hk.symm, stoppedValue_of_eq hk.symm,
        mem_eProcessConfidenceSeq_iff, not_lt]
      exact and_iff_right htop
  exact heq ▸ (hE.isEVariable_stoppedValue_indicator hτ).measureReal_one_div_le hα

/-- The running intersection `runningIntersection C n ω = ⋂ k ≤ n, C k ω`, tightening confidence
sets into nested sets without increasing cumulative miscoverage. -/
def runningIntersection (C : ℕ → Ω → Set Θ) (n : ℕ) (ω : Ω) : Set Θ :=
  ⋂ k ≤ n, C k ω

/-- Definitional formula for `runningIntersection`. -/
lemma runningIntersection_def (C : ℕ → Ω → Set Θ) (n : ℕ) (ω : Ω) :
    runningIntersection C n ω = ⋂ k ≤ n, C k ω :=
  rfl

/-- Membership characterization of `runningIntersection`. -/
@[simp, grind =]
lemma mem_runningIntersection_iff {C : ℕ → Ω → Set Θ} {n : ℕ} {ω : Ω} {θ : Θ} :
    θ ∈ runningIntersection C n ω ↔ ∀ k ≤ n, θ ∈ C k ω := by
  simp [runningIntersection]

/-- At time `0`, `runningIntersection C 0 ω` equals `C 0 ω`. -/
@[simp, grind =]
lemma runningIntersection_zero (C : ℕ → Ω → Set Θ) (ω : Ω) :
    runningIntersection C 0 ω = C 0 ω := by
  ext θ; simp

/-- One-step intersection recurrence for `runningIntersection`. -/
@[simp, grind =]
lemma runningIntersection_succ (C : ℕ → Ω → Set Θ) (n : ℕ) (ω : Ω) :
    runningIntersection C (n + 1) ω = runningIntersection C n ω ∩ C (n + 1) ω := by
  ext θ; simp only [mem_runningIntersection_iff, mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun k hk ↦ h k (hk.trans n.le_succ), h (n + 1) le_rfl⟩,
    fun ⟨h₁, h₂⟩ k hk ↦ (Nat.of_le_succ hk).elim (h₁ k) (fun h ↦ h ▸ h₂)⟩

/-- At every time `n`, `runningIntersection C n ω` is a subset of `C n ω`. -/
lemma runningIntersection_subset (C : ℕ → Ω → Set Θ) (n : ℕ) (ω : Ω) :
    runningIntersection C n ω ⊆ C n ω :=
  fun _ h ↦ (mem_runningIntersection_iff.mp h) n le_rfl

/-- `runningIntersection C` is antitone in `n : ℕ`. -/
theorem runningIntersection_antitone (C : ℕ → Ω → Set Θ) : Antitone (runningIntersection C) :=
  fun _ _ hmn _ _ hθ ↦ mem_runningIntersection_iff.mpr fun k hk ↦
    (mem_runningIntersection_iff.mp hθ) k (hk.trans hmn)

/-- For each sample path `ω`, `n ↦ runningIntersection C n ω` is antitone in `n : ℕ`. -/
lemma runningIntersection_antitone_apply (C : ℕ → Ω → Set Θ) (ω : Ω) :
    Antitone (fun n ↦ runningIntersection C n ω) :=
  fun _ _ hmn ↦ runningIntersection_antitone C hmn ω

/-- Cumulative miscoverage of `runningIntersection C` coincides pathwise with that of `C`. -/
theorem exists_notMem_runningIntersection_iff {C : ℕ → Ω → Set Θ} {ω : Ω} {θ : Θ} :
    (∃ n : ℕ, θ ∉ runningIntersection C n ω) ↔ ∃ n : ℕ, θ ∉ C n ω := by
  refine ⟨?_, fun ⟨n, hn⟩ ↦ ⟨n, fun hmem ↦ hn (runningIntersection_subset C n ω hmem)⟩⟩
  rintro ⟨n, hn⟩; rw [mem_runningIntersection_iff] at hn; push Not at hn
  obtain ⟨k, _, hk⟩ := hn; exact ⟨k, hk⟩

/-- **Running intersection tightening preserves confidence sequences**. -/
protected theorem IsConfidenceSequence.runningIntersection {ℱ : Filtration ℕ mΩ}
    {P : Θ → Measure Ω} {C : ℕ → Ω → Set Θ} {α : ℝ} (h : IsConfidenceSequence ℱ P C α) :
    IsConfidenceSequence ℱ P (ProbabilityTheory.runningIntersection C) α := by
  refine ⟨fun θ n ↦ ?_, fun θ ↦ ?_⟩
  · have heq : {ω | θ ∈ ProbabilityTheory.runningIntersection C n ω} =
        ⋂ k ∈ Set.Iic n, {ω | θ ∈ C k ω} := by ext ω; simp
    exact heq ▸ MeasurableSet.biInter (Set.to_countable _) fun k hk ↦
      ℱ.mono hk _ (h.measurableSet_mem θ k)
  · simpa only [exists_notMem_runningIntersection_iff] using h.measureReal_exists_notMem_le θ

end ConfidenceSequences

/-! ### Nontrivial positive and negative witnesses on `Bool` -/

section Witnesses

/-- Nontrivial positive and negative witnesses for `IsConfidenceSequence` on `Bool`: an e-process
confidence sequence `C₁` with non-universal confidence sets attaining `(1 - 2⁻¹)` time-uniform
coverage, and an adapted set sequence `C₂` failing `(1 - 4⁻¹)` coverage. -/
theorem exists_nontrivial_isConfidenceSequence_and_not :
    Nontrivial Bool ∧
      ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
        (P : Bool → Measure Bool) (C₁ C₂ : ℕ → Bool → Set Bool),
        (∀ θ, IsProbabilityMeasure (P θ)) ∧ C₁ 1 true ≠ Set.univ ∧
        IsConfidenceSequence ℱ P C₁ (2⁻¹ : ℝ) ∧
        (∀ θ n, MeasurableSet[ℱ n] {b | θ ∈ C₂ n b}) ∧
        ¬ IsConfidenceSequence ℱ P C₂ (4⁻¹ : ℝ) := by
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) := ⊤
  let P : Bool → Measure Bool := fun _ ↦
    bernoulliMeasure true false ⟨2⁻¹, by constructor <;> norm_num⟩
  let E_fam : Bool → ℕ → Bool → ℝ := fun θ _ b ↦ if b == θ then 2 else 0
  have hE_fam (θ : Bool) : IsEProcess (E_fam θ) ℱ (P θ) := by
    refine IsTestMartingale.isEProcess
      ⟨martingale_of_setIntegral_eq_succ (fun _ ↦ Measurable.stronglyMeasurable fun _ _ ↦ trivial)
        (fun _ ↦ Integrable.of_finite) (fun _ _ _ ↦ rfl),
        fun _ ↦ Eventually.of_forall fun b ↦ by cases b <;> cases θ <;> norm_num [E_fam], ?_⟩
    simp only [P, integral_bernoulliMeasure, E_fam, smul_eq_mul]
    cases θ <;> norm_num
  let C₁ : ℕ → Bool → Set Bool := eProcessConfidenceSeq E_fam (2⁻¹ : ℝ)
  let C₂ : ℕ → Bool → Set Bool := fun _ _ ↦ ∅
  have hC₁ : IsConfidenceSequence ℱ P C₁ (2⁻¹ : ℝ) :=
    isConfidenceSequence_eProcessConfidenceSeq (by norm_num) hE_fam
  have hC₁_ne : C₁ 1 true ≠ Set.univ := fun huniv ↦ by
    have hmem : true ∈ C₁ 1 true := huniv ▸ Set.mem_univ true
    simp only [C₁, mem_eProcessConfidenceSeq_iff, E_fam] at hmem
    norm_num at hmem
  have hnot_C₂ : ¬ IsConfidenceSequence ℱ P C₂ (4⁻¹ : ℝ) := fun hcs ↦ by
    have hle := hcs.measureReal_exists_notMem_le true
    have hset : {b : Bool | ∃ n : ℕ, true ∉ C₂ n b} = Set.univ := by ext b; simp [C₂]
    rw [hset, show (P true).real Set.univ = 1 from probReal_univ] at hle; norm_num at hle
  exact ⟨inferInstance, ℱ, P, C₁, C₂, fun _ ↦ inferInstance, hC₁_ne, hC₁,
    fun _ n ↦ @MeasurableSet.empty Bool (ℱ n), hnot_C₂⟩

end Witnesses

end ProbabilityTheory
