/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Probability/StochasticApproximation/Pseudotrajectory.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import OpenWorldRecursiveViability.Upstream.MartingaleDifference
import OpenWorldRecursiveViability.Upstream.StepSize
import Mathlib.Analysis.Calculus.Deriv.Basic

import OpenWorldRecursiveViability.Upstream.MartingaleNoise
import OpenWorldRecursiveViability.Upstream.RobbinsSiegmund
import OpenWorldRecursiveViability.Upstream.TauGronwallTwoSided

/-!
# Asymptotic Pseudotrajectories and Kushner–Clark ODE Tracking

Piecewise-linear interpolation along algorithmic step-size clocks, the Kushner–Clark tail-window
noise condition, Benaïm–Hirsch asymptotic pseudotrajectories, sequential continuous-time
$\omega$-limit sets, almost-sure Kushner–Clark negligibility for $L^2$ Hilbert
martingale-difference noise, and the Benaïm–Kushner–Clark Grönwall ODE tracking theorem.

## Main declarations

* `ProbabilityTheory.stepClockIndex`, `ProbabilityTheory.interpolatedPath`: cell index and
  piecewise-linear time-scaled interpolation $\bar{X}_{a, x}$.
* `ProbabilityTheory.IsKushnerClarkNoise`, `ProbabilityTheory.isKushnerClarkNoise_iff_tendsto_sSup`,
  `ProbabilityTheory.isKushnerClarkNoise_iff_tendsto_sSup_of_not_summable`: Kushner–Clark noise and
  guarded/unguarded `sSup` characterizations.
* `ProbabilityTheory.IsAsymptoticPseudotrajectory`,
  `ProbabilityTheory.isAsymptoticPseudotrajectory_iff_tendsto_sSup`,
  `ProbabilityTheory.isAsymptoticPseudotrajectory_iff_tendsto_sSup_of_continuous`,
  `ProbabilityTheory.aptOmegaLimit`: asymptotic pseudotrajectories and $\omega$-limit sets.
* `ProbabilityTheory.interpolatedPath_stepClock`, `ProbabilityTheory.continuous_interpolatedPath`,
  `ProbabilityTheory.hasDerivWithinAt_interpolatedPath_Ici`: regularity of `interpolatedPath`.
* `ProbabilityTheory.isKushnerClarkNoise_of_cauchySeq`,
  `ProbabilityTheory.ae_isKushnerClarkNoise_on_event`,
  `ProbabilityTheory.ae_isKushnerClarkNoise_of_bdd_second_moment`: Cauchy and martingale criteria.
* `ProbabilityTheory.isAsymptoticPseudotrajectory_interpolatedPath`,
  `ProbabilityTheory.isAsymptoticPseudotrajectory_interpolatedPath_of_hasDerivAt`:
  Benaïm–Kushner–Clark Grönwall ODE tracking theorem.
* `ProbabilityTheory.exists_isAsymptoticPseudotrajectory_and_not`,
  `ProbabilityTheory.exists_isKushnerClarkNoise_and_not`: `[Nontrivial]` witnesses.
-/

public section

open Filter Finset Set
open scoped NNReal ENNReal Topology MeasureTheory InnerProductSpace

namespace ProbabilityTheory

/-! ### Time-scaled piecewise-linear interpolation -/

/-- Algorithmic cell index `n(a, t)` for `a : ℕ → ℝ` at time `t : ℝ`: when `0 < t` and
`t < stepClock a (m + 1)` for some `m : ℕ`, this is the least such `m`, and `0` otherwise. -/
noncomputable def stepClockIndex (a : ℕ → ℝ) (t : ℝ) : ℕ := by
  classical exact if h : 0 < t ∧ ∃ m : ℕ, t < stepClock a (m + 1) then Nat.find h.2 else 0

/-- Definitional characterization of `ProbabilityTheory.stepClockIndex` via `Nat.find`. -/
lemma stepClockIndex_def (a : ℕ → ℝ) (t : ℝ) : stepClockIndex a t =
    (by classical
      exact if h : 0 < t ∧ ∃ m : ℕ, t < stepClock a (m + 1) then Nat.find h.2 else 0) := by rfl

/-- For any nonpositive time `t ≤ 0`, `ProbabilityTheory.stepClockIndex a t` equals `0`. -/
@[simp, grind =]
lemma stepClockIndex_of_nonpos {a : ℕ → ℝ} {t : ℝ} (ht : t ≤ 0) : stepClockIndex a t = 0 := by
  classical rw [stepClockIndex_def, dite_eq_right]; exact fun h ↦ not_lt_of_ge ht h.1

/-- At time `t = 0`, `ProbabilityTheory.stepClockIndex a 0` equals `0`. -/
@[simp high, grind =]
lemma stepClockIndex_zero (a : ℕ → ℝ) : stepClockIndex a 0 = 0 := stepClockIndex_of_nonpos le_rfl

section InterpolationAlgebraic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Continuous-time piecewise-linear interpolation `X̄_{a, x} : ℝ → E` of `x : ℕ → E` along the
cumulative algorithmic clock `stepClock a`. -/
noncomputable def interpolatedPath (a : ℕ → ℝ) (x : ℕ → E) (t : ℝ) : E :=
  if t ≤ 0 then x 0
  else
    let n := stepClockIndex a t
    x n + ((t - stepClock a n) / a n) • (x (n + 1) - x n)

/-- Definitional piecewise-affine formula for `ProbabilityTheory.interpolatedPath`. -/
lemma interpolatedPath_def (a : ℕ → ℝ) (x : ℕ → E) (t : ℝ) :
    interpolatedPath a x t = if t ≤ 0 then x 0 else
      let n := stepClockIndex a t
      x n + ((t - stepClock a n) / a n) • (x (n + 1) - x n) := by rfl

/-- For any nonpositive time `t ≤ 0`, `ProbabilityTheory.interpolatedPath a x t` equals `x 0`. -/
@[simp, grind =]
lemma interpolatedPath_of_nonpos {a : ℕ → ℝ} {x : ℕ → E} {t : ℝ} (ht : t ≤ 0) :
    interpolatedPath a x t = x 0 := by rw [interpolatedPath_def, ite_eq_left ht]

/-- At time `t = 0`, `ProbabilityTheory.interpolatedPath a x 0` equals `x 0`. -/
@[simp high, grind =]
lemma interpolatedPath_zero (a : ℕ → ℝ) (x : ℕ → E) : interpolatedPath a x 0 = x 0 :=
  interpolatedPath_of_nonpos le_rfl

/-- Piecewise-linear time-scaled interpolation is additive in `x`. -/
theorem interpolatedPath_add (a : ℕ → ℝ) (x y : ℕ → E) (t : ℝ) :
    interpolatedPath a (fun n ↦ x n + y n) t =
      interpolatedPath a x t + interpolatedPath a y t := by
  rw [interpolatedPath_def, interpolatedPath_def, interpolatedPath_def]; split_ifs
  · rfl
  · dsimp only; rw [add_sub_add_comm, smul_add]; abel

/-- Piecewise-linear time-scaled interpolation is homogeneous with respect to real scalars. -/
theorem interpolatedPath_smul (a : ℕ → ℝ) (c : ℝ) (x : ℕ → E) (t : ℝ) :
    interpolatedPath a (fun n ↦ c • x n) t = c • interpolatedPath a x t := by
  rw [interpolatedPath_def, interpolatedPath_def]; split_ifs
  · rfl
  · dsimp only; rw [← smul_sub, smul_comm _ c, ← smul_add]

/-- Piecewise-linear time-scaled interpolation preserves subtraction in `x`. -/
theorem interpolatedPath_sub (a : ℕ → ℝ) (x y : ℕ → E) (t : ℝ) :
    interpolatedPath a (fun n ↦ x n - y n) t =
      interpolatedPath a x t - interpolatedPath a y t := by
  have hneg : interpolatedPath a (fun n ↦ -y n) t = -interpolatedPath a y t := by
    simpa only [neg_one_smul] using interpolatedPath_smul a (-1 : ℝ) y t
  rw [show (fun n ↦ x n - y n) = fun n ↦ x n + (-y n) from funext fun _ ↦ sub_eq_add_neg _ _,
    interpolatedPath_add, hneg, ← sub_eq_add_neg]

end InterpolationAlgebraic

/-! ### Kushner–Clark tail-window noise and asymptotic pseudotrajectories -/

private lemma forall_lt_iff_bddAbove_and_tendsto_sSup {α : Type*} [SemilatticeSup α] [Nonempty α]
    {A : α → Set ℝ} (h0 : ∀ i, ∃ x ∈ A i, 0 ≤ x) :
    (∀ ε > 0, ∃ N : α, ∀ i ≥ N, ∀ x ∈ A i, x < ε) ↔
      (∀ᶠ i in atTop, BddAbove (A i)) ∧ Tendsto (fun i ↦ sSup (A i)) atTop (𝓝 0) := by
  constructor
  · intro h; refine ⟨?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    · obtain ⟨N, hN⟩ := h 1 zero_lt_one
      exact eventually_atTop.mpr ⟨N, fun i hi ↦ ⟨1, fun x hx ↦ (hN i hi x hx).le⟩⟩
    · obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε); refine ⟨N, fun i hi ↦ ?_⟩
      obtain ⟨x₀, hx₀, hx₀_nn⟩ := h0 i
      have h0_le := hx₀_nn.trans (le_csSup ⟨ε / 2, fun x hx ↦ (hN i hi x hx).le⟩ hx₀)
      have hle : sSup (A i) ≤ ε / 2 := csSup_le ⟨x₀, hx₀⟩ fun x hx ↦ (hN i hi x hx).le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h0_le]; linarith
  · rintro ⟨hbdd_ev, htend⟩ ε hε
    obtain ⟨N, hN⟩ := (hbdd_ev.and (htend.eventually (gt_mem_nhds hε))).exists_forall_of_atTop
    exact ⟨N, fun i hi x hx ↦ (le_csSup (hN i hi).1 hx).trans_lt (hN i hi).2⟩

section KushnerClarkNoise

variable {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]

/-- Kushner–Clark tail-window noise condition for `a : ℕ → ℝ` and `ζ : ℕ → E`: for every `T > 0`
and `ε > 0`, eventually in `n`, all sums `∑ k ∈ Finset.Ico n m, a k • ζ k` over windows
`stepClock a m ≤ stepClock a n + T` (`m ≥ n`) have norm strictly less than `ε`. -/
def IsKushnerClarkNoise (a : ℕ → ℝ) (ζ : ℕ → E) : Prop :=
  ∀ T > 0, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ n,
    stepClock a m ≤ stepClock a n + T → ‖∑ k ∈ Finset.Ico n m, a k • ζ k‖ < ε

/-- Characterization of `ProbabilityTheory.IsKushnerClarkNoise` via uniform `ε`-bounds on
weighted noise increments over `T`-windows along `ProbabilityTheory.stepClock a`. -/
@[simp, grind =]
lemma isKushnerClarkNoise_iff {a : ℕ → ℝ} {ζ : ℕ → E} :
    IsKushnerClarkNoise a ζ ↔ ∀ T > 0, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ n,
      stepClock a m ≤ stepClock a n + T → ‖∑ k ∈ Finset.Ico n m, a k • ζ k‖ < ε := by rfl

/-- `Filter.Eventually` characterization of `ProbabilityTheory.IsKushnerClarkNoise`. -/
theorem isKushnerClarkNoise_iff_eventually {a : ℕ → ℝ} {ζ : ℕ → E} :
    IsKushnerClarkNoise a ζ ↔ ∀ T > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ m ≥ n,
      stepClock a m ≤ stepClock a n + T → ‖∑ k ∈ Finset.Ico n m, a k • ζ k‖ < ε := by
  simp_rw [isKushnerClarkNoise_iff, eventually_atTop]

/-- Guarded `sSup` characterization of `ProbabilityTheory.IsKushnerClarkNoise`. -/
theorem isKushnerClarkNoise_iff_tendsto_sSup {a : ℕ → ℝ} {ζ : ℕ → E} :
    IsKushnerClarkNoise a ζ ↔ ∀ T > 0,
      (∀ᶠ n in atTop, BddAbove ((fun m : ℕ ↦ ‖∑ k ∈ Finset.Ico n m, a k • ζ k‖) ''
        {m : ℕ | n ≤ m ∧ stepClock a m ≤ stepClock a n + T})) ∧
      Tendsto (fun n ↦ sSup ((fun m : ℕ ↦ ‖∑ k ∈ Finset.Ico n m, a k • ζ k‖) ''
        {m : ℕ | n ≤ m ∧ stepClock a m ≤ stepClock a n + T})) atTop (𝓝 0) := by
  rw [isKushnerClarkNoise_iff]; refine forall₂_congr fun T hT ↦ ?_
  let A : ℕ → Set ℝ := fun n ↦ (fun m : ℕ ↦ ‖∑ k ∈ Finset.Ico n m, a k • ζ k‖) ''
    {m : ℕ | n ≤ m ∧ stepClock a m ≤ stepClock a n + T}
  rw [← forall_lt_iff_bddAbove_and_tendsto_sSup
    (A := A) (fun n ↦ ⟨0, ⟨n, ⟨le_rfl, by linarith⟩, by simp⟩, le_rfl⟩)]
  exact forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ forall₂_congr fun _ _ ↦
    ⟨fun h _ ⟨m, ⟨hnm, hmT⟩, hx⟩ ↦ hx ▸ h m hnm hmT, fun h m hnm hmT ↦ h _ ⟨m, ⟨hnm, hmT⟩, rfl⟩⟩

/-- Unguarded `sSup` characterization of `ProbabilityTheory.IsKushnerClarkNoise` for nonnegative
non-summable step sizes (where every `T`-window is finite, hence `BddAbove`). -/
theorem isKushnerClarkNoise_iff_tendsto_sSup_of_not_summable {a : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (ha_div : ¬ Summable a) {ζ : ℕ → E} :
    IsKushnerClarkNoise a ζ ↔ ∀ T > 0, Tendsto
      (fun n ↦ sSup ((fun m : ℕ ↦ ‖∑ k ∈ Finset.Ico n m, a k • ζ k‖) ''
        {m : ℕ | n ≤ m ∧ stepClock a m ≤ stepClock a n + T})) atTop (𝓝 0) := by
  rw [isKushnerClarkNoise_iff_tendsto_sSup]
  refine forall₂_congr fun T _ ↦ and_iff_right (Eventually.of_forall fun n ↦ ?_)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (((tendsto_stepClock_atTop_iff_not_summable ha_nn).mpr ha_div).eventually_gt_atTop
      (stepClock a n + T))
  have hfin : {m : ℕ | n ≤ m ∧ stepClock a m ≤ stepClock a n + T}.Finite :=
    (Set.finite_Iio M).subset fun m hm ↦ by_contra fun hge ↦
      not_lt_of_ge hm.2 (hM m (not_lt.mp hge))
  exact (hfin.image _).bddAbove

/-- If the partial sums `∑ k ∈ Finset.range n, a k • ζ k` form a Cauchy sequence in `E`, then `ζ`
satisfies `IsKushnerClarkNoise a`. -/
theorem isKushnerClarkNoise_of_cauchySeq {a : ℕ → ℝ} {ζ : ℕ → E}
    (hc : CauchySeq (fun n ↦ ∑ k ∈ Finset.range n, a k • ζ k)) : IsKushnerClarkNoise a ζ := by
  intro _ _ ε hε; obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc ε hε
  refine ⟨N, fun n hn m hnm _ ↦ ?_⟩
  have hsub : ∑ k ∈ Finset.Ico n m, a k • ζ k =
      (∑ k ∈ Finset.range m, a k • ζ k) - ∑ k ∈ Finset.range n, a k • ζ k := by
    rw [← Finset.sum_range_add_sum_Ico (fun k ↦ a k • ζ k) hnm, add_sub_cancel_left]
  rw [hsub, ← dist_eq_norm]; exact hN m (hn.trans hnm) n hn

/-- If the partial sums `∑ k ∈ Finset.range n, a k • ζ k` converge in `E`, then `ζ` satisfies
`IsKushnerClarkNoise a`. -/
theorem isKushnerClarkNoise_of_tendsto {a : ℕ → ℝ} {ζ : ℕ → E} {s : E}
    (ht : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a k • ζ k) atTop (𝓝 s)) :
    IsKushnerClarkNoise a ζ :=
  isKushnerClarkNoise_of_cauchySeq ht.cauchySeq

end KushnerClarkNoise

section AsymptoticPseudotrajectory

variable {M : Type*} [PseudoMetricSpace M]

/-- A curve `X : ℝ → M` in a pseudometric space `M` is an *asymptotic pseudotrajectory* of
`S : ℝ → M → M` if for every `T > 0` and `ε > 0` there exists `t₀ : ℝ` such that
`dist (X (t + s)) (S s (X t)) < ε` for all `t ≥ t₀` and `s ∈ Set.Icc 0 T`. -/
def IsAsymptoticPseudotrajectory (S : ℝ → M → M) (X : ℝ → M) : Prop :=
  ∀ T > 0, ∀ ε > 0, ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ s ∈ Set.Icc 0 T, dist (X (t + s)) (S s (X t)) < ε

/-- Characterization of `ProbabilityTheory.IsAsymptoticPseudotrajectory` via uniform `ε`-tracking
of `S s (X t)` by `X (t + s)` over `s ∈ Set.Icc 0 T` for all sufficiently large `t`. -/
@[simp, grind =]
lemma isAsymptoticPseudotrajectory_iff {S : ℝ → M → M} {X : ℝ → M} :
    IsAsymptoticPseudotrajectory S X ↔ ∀ T > 0, ∀ ε > 0, ∃ t₀ : ℝ, ∀ t ≥ t₀,
      ∀ s ∈ Set.Icc 0 T, dist (X (t + s)) (S s (X t)) < ε := by rfl

/-- `Filter.Eventually` characterization of `ProbabilityTheory.IsAsymptoticPseudotrajectory`. -/
theorem isAsymptoticPseudotrajectory_iff_eventually {S : ℝ → M → M} {X : ℝ → M} :
    IsAsymptoticPseudotrajectory S X ↔
      ∀ T > 0, ∀ ε > 0, ∀ᶠ t in atTop, ∀ s ∈ Set.Icc 0 T, dist (X (t + s)) (S s (X t)) < ε := by
  simp_rw [isAsymptoticPseudotrajectory_iff, eventually_atTop]

/-- Guarded `sSup` characterization of `ProbabilityTheory.IsAsymptoticPseudotrajectory`. -/
theorem isAsymptoticPseudotrajectory_iff_tendsto_sSup {S : ℝ → M → M} {X : ℝ → M} :
    IsAsymptoticPseudotrajectory S X ↔ ∀ T > 0,
      (∀ᶠ t in atTop, BddAbove ((fun s : ℝ ↦ dist (X (t + s)) (S s (X t))) '' Set.Icc 0 T)) ∧
      Tendsto (fun t ↦ sSup ((fun s : ℝ ↦ dist (X (t + s)) (S s (X t))) '' Set.Icc 0 T))
        atTop (𝓝 0) := by
  rw [isAsymptoticPseudotrajectory_iff]; refine forall₂_congr fun T hT ↦ ?_
  let A : ℝ → Set ℝ := fun t ↦ (fun s : ℝ ↦ dist (X (t + s)) (S s (X t))) '' Set.Icc 0 T
  rw [← forall_lt_iff_bddAbove_and_tendsto_sSup (A := A)
    (fun t ↦ ⟨dist (X (t + 0)) (S 0 (X t)), ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩, dist_nonneg⟩)]
  exact forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ forall₂_congr fun _ _ ↦
    ⟨fun h _ ⟨s, hs, hx⟩ ↦ hx ▸ h s hs, fun h s hs ↦ h _ ⟨s, hs, rfl⟩⟩

/-- Unguarded `sSup` characterization of `ProbabilityTheory.IsAsymptoticPseudotrajectory` when `X`
is continuous on `ℝ` and `s ↦ S s y` is continuous on `[0, ∞)` for every `y : M`. -/
theorem isAsymptoticPseudotrajectory_iff_tendsto_sSup_of_continuous {S : ℝ → M → M} {X : ℝ → M}
    (hX : Continuous X) (hS : ∀ y : M, ContinuousOn (fun s ↦ S s y) (Set.Ici 0)) :
    IsAsymptoticPseudotrajectory S X ↔ ∀ T > 0,
      Tendsto (fun t ↦ sSup ((fun s : ℝ ↦ dist (X (t + s)) (S s (X t))) '' Set.Icc 0 T))
        atTop (𝓝 0) := by
  rw [isAsymptoticPseudotrajectory_iff_tendsto_sSup]
  refine forall₂_congr fun T _ ↦ and_iff_right (Eventually.of_forall fun t ↦ ?_)
  have hcont : ContinuousOn (fun s : ℝ ↦ dist (X (t + s)) (S s (X t))) (Set.Icc 0 T) :=
    continuous_dist.comp_continuousOn
      (((hX.comp (continuous_const.add continuous_id)).continuousOn).prodMk
        ((hS (X t)).mono Set.Icc_subset_Ici_self))
  exact (isCompact_Icc.image_of_continuousOn hcont).bddAbove

end AsymptoticPseudotrajectory

/-- Sequential continuous-time `ω`-limit set `ω_APT(X)` of `X : ℝ → M`, consisting of all limits
`lim_{k → ∞} X(τ_k)` along sequences `τ_k → +∞` in `ℝ`. -/
def aptOmegaLimit {M : Type*} [TopologicalSpace M] (X : ℝ → M) : Set M :=
  {z : M | ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧ Tendsto (fun k ↦ X (τ k)) atTop (𝓝 z)}

/-- Definitional set-comprehension characterization of `ProbabilityTheory.aptOmegaLimit`. -/
lemma aptOmegaLimit_def {M : Type*} [TopologicalSpace M] (X : ℝ → M) : aptOmegaLimit X =
    {z : M | ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧ Tendsto (fun k ↦ X (τ k)) atTop (𝓝 z)} := by rfl

/-- Membership criterion for `ProbabilityTheory.aptOmegaLimit X`: `z ∈ aptOmegaLimit X` if and
only if `X (τ k) → z` along some sequence `τ : ℕ → ℝ` tending to `+∞`. -/
@[simp, grind =]
lemma mem_aptOmegaLimit_iff {M : Type*} [TopologicalSpace M] {X : ℝ → M} {z : M} :
    z ∈ aptOmegaLimit X ↔
      ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧ Tendsto (fun k ↦ X (τ k)) atTop (𝓝 z) := by rfl

/-! ### Interpolation regularity and Kushner–Clark martingale noise -/

/-- For positive non-summable step sizes `a` and `t > 0`, `stepClockIndex a t` satisfies
`stepClock a (stepClockIndex a t) ≤ t < stepClock a (stepClockIndex a t + 1)`. -/
theorem stepClockIndex_spec {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a)
    {t : ℝ} (ht : 0 < t) :
    stepClock a (stepClockIndex a t) ≤ t ∧ t < stepClock a (stepClockIndex a t + 1) := by
  classical
  obtain ⟨m₀, hm₀⟩ := (((tendsto_stepClock_atTop_iff_not_summable fun n ↦ (ha_pos n).le).mpr
    ha_div).eventually_gt_atTop t).exists
  have hex : ∃ m : ℕ, t < stepClock a (m + 1) :=
    ⟨m₀, hm₀.trans (stepClock_strictMono ha_pos (Nat.lt_succ_self m₀))⟩
  have heq : stepClockIndex a t = Nat.find hex := by rw [stepClockIndex_def, dite_eq_left ⟨ht, hex⟩]
  rw [heq]; refine ⟨?_, Nat.find_spec hex⟩
  rcases hfind : Nat.find hex with _ | k
  · simp [ht.le]
  · exact not_lt.mp (Nat.find_min hex (hfind ▸ Nat.lt_succ_self k))

/-- If `a` is strictly positive and `t ∈ [stepClock a n, stepClock a (n + 1))`, then
`stepClockIndex a t = n`. -/
theorem stepClockIndex_eq_of_mem_Ico {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) {n : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ico (stepClock a n) (stepClock a (n + 1))) : stepClockIndex a t = n := by
  have hmono := stepClock_strictMono ha_pos
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [stepClockIndex_of_nonpos ht0]
    exact (hmono.injective (le_antisymm (ht.1.trans ht0 |>.trans_eq (stepClock_zero a).symm)
      (hmono.monotone (Nat.zero_le n)))).symm
  · classical
    rw [stepClockIndex_def, dite_eq_left ⟨ht0, ⟨n, ht.2⟩⟩, Nat.find_eq_iff]
    exact ⟨ht.2, fun _ hm ↦ not_lt_of_ge ((hmono.monotone (Nat.succ_le_of_lt hm)).trans ht.1)⟩

/-- For positive non-summable step sizes `a`, `stepClockIndex a t → ∞` as `t → +∞`. -/
theorem tendsto_stepClockIndex_atTop {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a) :
    Tendsto (stepClockIndex a) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro N; refine ⟨max 1 (stepClock a N), fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  have hlt := ((le_max_right _ _).trans ht).trans_lt (stepClockIndex_spec ha_pos ha_div ht_pos).2
  exact Nat.lt_succ_iff.mp ((stepClock_strictMono ha_pos).lt_iff_lt.mp hlt)

section VectorSpaceCells

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- At each clock node `t_n = stepClock a n` of a positive step-size schedule, the piecewise-linear
interpolation recovers `x n`. -/
theorem interpolatedPath_stepClock {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (x : ℕ → E) (n : ℕ) :
    interpolatedPath a x (stepClock a n) = x n := by
  cases n with
  | zero => simp
  | succ k =>
    have hk_pos : 0 < stepClock a (k + 1) := by
      simpa only [stepClock_zero] using stepClock_strictMono ha_pos (Nat.succ_pos k)
    have hmem : stepClock a (k + 1) ∈ Set.Ico (stepClock a (k + 1)) (stepClock a (k + 2)) :=
      ⟨le_rfl, stepClock_strictMono ha_pos (Nat.lt_succ_self (k + 1))⟩
    rw [interpolatedPath_def, ite_eq_right (not_le_of_gt hk_pos)]; dsimp only
    rw [stepClockIndex_eq_of_mem_Ico ha_pos hmem, sub_self, zero_div, zero_smul, add_zero]

/-- On `[stepClock a n, stepClock a (n + 1)]` (including the right endpoint), `interpolatedPath a x`
agrees with the affine interpolant between `x n` and `x (n + 1)`. -/
theorem interpolatedPath_eq_on_Icc {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (x : ℕ → E)
    {n : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (stepClock a n) (stepClock a (n + 1))) :
    interpolatedPath a x t = x n + ((t - stepClock a n) / a n) • (x (n + 1) - x n) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [interpolatedPath_stepClock ha_pos, stepClock_succ, add_sub_cancel_left,
      div_self (ha_pos n).ne', one_smul, add_sub_cancel]
  · rcases le_or_gt t 0 with ht0 | ht0
    · have hmono := stepClock_strictMono ha_pos
      have h0n : stepClock a 0 ≤ stepClock a n := hmono.monotone (Nat.zero_le n)
      have ht_eq0 : t = 0 := le_antisymm ht0 ((stepClock_zero a).symm.trans_le (h0n.trans ht.1))
      have hn0 : n = 0 := hmono.injective (le_antisymm
        (ht.1.trans ht0 |>.trans_eq (stepClock_zero a).symm) h0n)
      subst ht_eq0 hn0; simp
    · rw [interpolatedPath_def, ite_eq_right (not_le_of_gt ht0)]; dsimp only
      rw [stepClockIndex_eq_of_mem_Ico ha_pos ⟨ht.1, hlt⟩]

end VectorSpaceCells

section SeminormedCells

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- On `[stepClock a n, stepClock a (n + 1)]`, `‖interpolatedPath a x t - x n‖ ≤ ‖x (n + 1) - x n‖`.
-/
theorem norm_interpolatedPath_sub_le {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (x : ℕ → E)
    {n : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (stepClock a n) (stepClock a (n + 1))) :
    ‖interpolatedPath a x t - x n‖ ≤ ‖x (n + 1) - x n‖ := by
  rw [interpolatedPath_eq_on_Icc ha_pos x ht, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr ht.1) (ha_pos n).le)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((div_le_one (ha_pos n)).mpr (by linarith [ht.2, stepClock_succ a n]))

private lemma norm_interpolatedPath_le_max {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (x : ℕ → E)
    {n : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (stepClock a n) (stepClock a (n + 1))) :
    ‖interpolatedPath a x t‖ ≤ max ‖x n‖ ‖x (n + 1)‖ := by
  let θ := (t - stepClock a n) / a n
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) (ha_pos n).le
  have hθ1 : θ ≤ 1 := (div_le_one (ha_pos n)).mpr (by linarith [ht.2, stepClock_succ a n])
  rw [interpolatedPath_eq_on_Icc ha_pos x ht,
    show x n + θ • (x (n + 1) - x n) = (1 - θ) • x n + θ • x (n + 1) by
      rw [sub_smul, smul_sub, one_smul]; abel]
  calc ‖(1 - θ) • x n + θ • x (n + 1)‖
      ≤ (1 - θ) * ‖x n‖ + θ * ‖x (n + 1)‖ := by
        simpa only [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ1), Real.norm_of_nonneg hθ0]
          using norm_add_le ((1 - θ) • x n) (θ • x (n + 1))
    _ ≤ (1 - θ) * max ‖x n‖ ‖x (n + 1)‖ + θ * max ‖x n‖ ‖x (n + 1)‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hθ1))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0)
    _ = max ‖x n‖ ‖x (n + 1)‖ := by ring

end SeminormedCells

section NormedRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma continuous_cellAffine (a : ℕ → ℝ) (x : ℕ → E) (n : ℕ) :
    Continuous (fun u : ℝ ↦ x n + ((u - stepClock a n) / a n) • (x (n + 1) - x n)) := by fun_prop

private lemma continuousWithinAt_interpolatedPath_Ici_stepClock {a : ℕ → ℝ}
    (ha_pos : ∀ k, 0 < a k) (x : ℕ → E) (n : ℕ) :
    ContinuousWithinAt (interpolatedPath a x) (Set.Ici (stepClock a n)) (stepClock a n) := by
  have hn := stepClock_strictMono ha_pos (Nat.lt_succ_self n)
  refine (continuous_cellAffine a x n).continuousWithinAt.congr_of_eventuallyEq ?_
    (interpolatedPath_eq_on_Icc ha_pos x ⟨le_rfl, hn.le⟩)
  filter_upwards [Icc_mem_nhdsGE hn] with u hu using interpolatedPath_eq_on_Icc ha_pos x hu

/-- For positive non-summable step sizes `a`, `interpolatedPath a x : ℝ → E` is continuous on `ℝ`.
-/
theorem continuous_interpolatedPath {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_div : ¬ Summable a) (x : ℕ → E) : Continuous (interpolatedPath a x) := by
  rw [continuous_iff_continuousAt]; intro t₀
  rcases lt_trichotomy t₀ 0 with ht_neg | rfl | ht_pos
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ x 0) t₀).congr ?_
    filter_upwards [Iio_mem_nhds ht_neg] with u hu using (interpolatedPath_of_nonpos hu.le).symm
  · rw [continuousAt_iff_continuous_left_right]
    refine ⟨continuousWithinAt_const.congr (fun _ hu ↦ interpolatedPath_of_nonpos hu)
      (interpolatedPath_zero a x), ?_⟩
    simpa only [stepClock_zero] using continuousWithinAt_interpolatedPath_Ici_stepClock ha_pos x 0
  · have hspec := stepClockIndex_spec ha_pos ha_div ht_pos
    rcases eq_or_lt_of_le hspec.1 with ht_eq | ht_gt
    · rcases hn : stepClockIndex a t₀ with _ | m
      · rw [hn, stepClock_zero] at ht_eq; linarith
      · rw [hn] at ht_eq; rw [← ht_eq, continuousAt_iff_continuous_left_right]
        have hm1 := stepClock_strictMono ha_pos (Nat.lt_succ_self m)
        refine ⟨(continuous_cellAffine a x m).continuousWithinAt.congr_of_eventuallyEq ?_
            (interpolatedPath_eq_on_Icc ha_pos x ⟨hm1.le, le_rfl⟩),
          continuousWithinAt_interpolatedPath_Ici_stepClock ha_pos x (m + 1)⟩
        filter_upwards [Icc_mem_nhdsLE hm1] with u hu using interpolatedPath_eq_on_Icc ha_pos x hu
    · refine ((continuous_cellAffine a x (stepClockIndex a t₀)).continuousAt).congr ?_
      filter_upwards [Ioo_mem_nhds ht_gt hspec.2] with u hu
      exact (interpolatedPath_eq_on_Icc ha_pos x ⟨hu.1.le, hu.2.le⟩).symm

/-- At every `t ∈ [stepClock a n, stepClock a (n + 1))`, the right derivative of
`interpolatedPath a x` on `Set.Ici t` equals `(a n)⁻¹ • (x (n + 1) - x n)`. -/
theorem hasDerivWithinAt_interpolatedPath_Ici {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (x : ℕ → E)
    {n : ℕ} {t : ℝ} (ht : t ∈ Set.Ico (stepClock a n) (stepClock a (n + 1))) :
    HasDerivWithinAt (interpolatedPath a x) ((a n)⁻¹ • (x (n + 1) - x n)) (Set.Ici t) t := by
  have hdiv_d := ((hasDerivAt_id' t).sub_const (stepClock a n)).div_const (a n)
  rw [one_div] at hdiv_d
  refine ((hdiv_d.smul_const (x (n + 1) - x n)).const_add (x n)).hasDerivWithinAt
    |>.congr_of_eventuallyEq ?_ (interpolatedPath_eq_on_Icc ha_pos x ⟨ht.1, ht.2.le⟩)
  filter_upwards [Icc_mem_nhdsGE ht.2] with u hu
  exact interpolatedPath_eq_on_Icc ha_pos x ⟨ht.1.trans hu.1, hu.2⟩

end NormedRegularity

section MartingaleCriterion

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : MeasureTheory.Filtration ℕ mΩ} {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsFiniteMeasure μ]

/-- **Eventwise Kushner–Clark noise theorem for Hilbert martingale differences**: on a finite
measure space, in any complete real inner product space `E`, if `d` is an `L²(μ; E)`
martingale-difference sequence, then for `μ`-almost every `ω` with
`Summable (fun n ↦ a n ^ 2 * μ[‖d n‖² | ℱ n] ω)`, `k ↦ d k ω` satisfies `IsKushnerClarkNoise a`. -/
theorem ae_isKushnerClarkNoise_on_event {d : ℕ → Ω → E}
    (hd : MeasureTheory.IsMartingaleDifference d ℱ μ)
    (hd_L2 : ∀ n, MeasureTheory.MemLp (d n) 2 μ) (a : ℕ → ℝ) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ a n ^ 2 * μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω) →
      IsKushnerClarkNoise a (fun k ↦ d k ω) := by
  filter_upwards [hd.ae_exists_tendsto_deterministic_weightedNoiseSum_on_event hd_L2 a]
    with ω hω hsum
  obtain ⟨s, hs⟩ := hω hsum
  exact isKushnerClarkNoise_of_tendsto
    (hs.congr fun n ↦ MeasureTheory.weightedNoiseSum_def (fun k _ ↦ a k) d n ω)

/-- **Global almost-sure Kushner–Clark noise theorem under bounded second moments**: if `a` is a
Robbins–Monro step-size schedule and `d` is an `L²(μ; E)` martingale-difference sequence with
`∃ C, ∀ n, ∫ ω, ‖d n ω‖ ^ 2 ∂μ ≤ C`, then `IsKushnerClarkNoise a (fun k ↦ d k ω)` holds `μ`-a.e. -/
theorem ae_isKushnerClarkNoise_of_bdd_second_moment {d : ℕ → Ω → E}
    (hd : MeasureTheory.IsMartingaleDifference d ℱ μ)
    (hd_L2 : ∀ n, MeasureTheory.MemLp (d n) 2 μ) {a : ℕ → ℝ}
    (ha : IsRobbinsMonroStepSize a) (hbdd : ∃ C : ℝ, ∀ n, ∫ ω, ‖d n ω‖ ^ 2 ∂μ ≤ C) :
    ∀ᵐ ω ∂μ, IsKushnerClarkNoise a (fun k ↦ d k ω) := by
  obtain ⟨C, hC⟩ := hbdd
  let g : ℕ → Ω → ℝ := fun n ω ↦ a n ^ 2 * μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω
  have hg_int : ∀ n, MeasureTheory.Integrable (g n) μ :=
    fun n ↦ MeasureTheory.integrable_condExp.const_mul (a n ^ 2)
  have hg_nn : ∀ n, 0 ≤ᵐ[μ] g n := fun n ↦
    (MeasureTheory.condExp_nonneg (m := ℱ n)
      (MeasureTheory.ae_of_all _ fun ω' ↦ sq_nonneg ‖d n ω'‖)).mono
      fun _ hω ↦ mul_nonneg (sq_nonneg (a n)) hω
  have hsum_int : Summable (fun n ↦ ∫ ω, g n ω ∂μ) :=
    Summable.of_nonneg_of_le (fun n ↦ MeasureTheory.integral_nonneg_of_ae (hg_nn n))
      (fun n ↦ by
        dsimp only [g]
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_condExp (ℱ.le n)]
        exact mul_le_mul_of_nonneg_left (hC n) (sq_nonneg (a n)))
      (ha.summable_sq.mul_right C)
  filter_upwards [ae_isKushnerClarkNoise_on_event hd hd_L2 a,
    MeasureTheory.ae_summable_of_nonneg_of_summable_integral hg_int hg_nn hsum_int]
    with _ hkc hsum using hkc hsum

end MartingaleCriterion

/-! ### Benaïm–Kushner–Clark Grönwall ODE tracking theorem -/

section GronwallTracking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_semiflow_sub_le {h : E → E} {L : ℝ}
    (hh_lip : ∀ x y : E, ‖h x - h y‖ ≤ L * ‖x - y‖) {S : ℝ → E → E} (hS_zero : ∀ y : E, S 0 y = y)
    (hS_cont : ∀ y : E, ContinuousOn (fun u ↦ S u y) (Set.Ici 0))
    (hS_deriv : ∀ y : E, ∀ s ≥ 0, HasDerivWithinAt (fun u ↦ S u y) (h (S s y)) (Set.Ici s) s)
    (y₁ y₂ : E) {s : ℝ} (hs : 0 ≤ s) : ‖S s y₁ - S s y₂‖ ≤ Real.exp (L * s) * ‖y₁ - y₂‖ := by
  let g : ℝ → E := fun u ↦ S u y₁ - S u y₂
  have hg_cont : ContinuousOn g (Set.Icc 0 s) :=
    ((hS_cont y₁).mono Set.Icc_subset_Ici_self).sub ((hS_cont y₂).mono Set.Icc_subset_Ici_self)
  have hg_bound : ∀ u ∈ Set.Ico 0 s, ‖h (S u y₁) - h (S u y₂)‖ ≤ L * ‖g u‖ + 0 :=
    fun u _ ↦ by simpa only [add_zero] using hh_lip (S u y₁) (S u y₂)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hg_cont
    (fun u hu ↦ (hS_deriv y₁ u hu.1).sub (hS_deriv y₂ u hu.1))
    (by dsimp only [g]; rw [hS_zero, hS_zero]) hg_bound s ⟨hs, le_rfl⟩
  rwa [sub_zero, gronwallBound_ε0, mul_comm] at hgron

private noncomputable def shiftedCellIndex (a : ℕ → ℝ) (n : ℕ) (s : ℝ) : ℕ :=
  if stepClock a n + s ≤ 0 then 0 else stepClockIndex a (stepClock a n + s)

private lemma shiftedCellIndex_spec {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_div : ¬ Summable a)
    (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : n ≤ shiftedCellIndex a n s ∧ stepClock a n + s ∈
      Ico (stepClock a (shiftedCellIndex a n s)) (stepClock a (shiftedCellIndex a n s + 1)) := by
  have hmono := stepClock_strictMono ha_pos; dsimp only [shiftedCellIndex]; split_ifs with hle
  · have hn_nn := stepClock_nonneg (fun k ↦ (ha_pos k).le) n
    have hns0 := le_antisymm hle (add_nonneg hn_nn hs)
    have hn0 : n = 0 := hmono.injective (by rw [stepClock_zero]; linarith)
    subst hn0; rw [hns0, stepClock_zero]
    exact ⟨le_rfl, le_rfl, stepClock_zero a ▸ hmono zero_lt_one⟩
  · have hspec := stepClockIndex_spec ha_pos ha_div (not_le.mp hle)
    exact ⟨Nat.lt_succ_iff.mp (hmono.lt_iff_lt.mp ((le_add_of_nonneg_right hs).trans_lt hspec.2)),
      hspec.1, hspec.2⟩

private lemma norm_interpolatedPath_sub_semiflow_node_le
    {h : E → E} {L M_h T' η : ℝ} (hL : 0 ≤ L) (hM_h_nn : 0 ≤ M_h)
    (hη_nn : 0 ≤ η) (hh_lip : ∀ x y : E, ‖h x - h y‖ ≤ L * ‖x - y‖)
    {S : ℝ → E → E} (hS_zero : ∀ y : E, S 0 y = y)
    (hS_cont : ∀ y : E, ContinuousOn (fun u ↦ S u y) (Set.Ici 0))
    (hS_deriv : ∀ y : E, ∀ s ≥ 0, HasDerivWithinAt (fun u ↦ S u y) (h (S s y)) (Set.Ici s) s)
    {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_div : ¬ Summable a)
    {x ζ b : ℕ → E} (hrec : ∀ k, x (k + 1) = x k + a k • (h (x k) + ζ k + b k))
    (hh_bdd : ∀ k, ‖h (x k)‖ ≤ M_h) {n : ℕ}
    (ha_small : ∀ k ≥ n, a k ≤ 1 ∧ a k * (M_h + ‖b k‖) + ‖b k‖ ≤ η)
    (hζ_small : ∀ m ≥ n, stepClock a m ≤ stepClock a n + (T' + 1) →
      ‖∑ j ∈ Finset.Ico n m, a j • ζ j‖ ≤ η)
    {u : ℝ} (hu : u ∈ Set.Icc 0 T') :
    ‖interpolatedPath a x (stepClock a n + u) - S u (x n)‖ ≤
      ((2 * L + 1) * T' * Real.exp (L * T') + 1) * η := by
  let W : ℕ → E := fun k ↦ if n ≤ k then ∑ j ∈ Finset.Ico n k, a j • ζ j else 0
  let Y : ℕ → E := fun k ↦ x k - W k
  have hx_split : ∀ v : ℝ, interpolatedPath a x v =
      interpolatedPath a Y v + interpolatedPath a W v := fun v ↦ by
    rw [show x = fun k ↦ Y k + W k from funext fun k ↦ (sub_add_cancel _ _).symm,
      interpolatedPath_add]
  have hY_inc : ∀ k ≥ n, Y (k + 1) - Y k = a k • (h (x k) + b k) := fun k hk ↦ by
    have hW_diff : W (k + 1) - W k = a k • ζ k := by
      dsimp only [W]; rw [ite_eq_left (hk.trans (Nat.le_succ k)), ite_eq_left hk,
        Finset.sum_Ico_succ_top hk, add_sub_cancel_left]
    rw [show Y (k + 1) - Y k = (x (k + 1) - x k) - (W (k + 1) - W k) by dsimp [Y]; abel,
      hrec k, add_sub_cancel_left, hW_diff, smul_add, smul_add, smul_add]; abel
  have hcell_bounds : ∀ s ∈ Set.Icc 0 T',
      ‖interpolatedPath a W (stepClock a n + s)‖ ≤ η ∧
        ‖interpolatedPath a Y (stepClock a n + s) - x (shiftedCellIndex a n s)‖ ≤ 2 * η := by
    intro s hs; let k := shiftedCellIndex a n s
    obtain ⟨hnk, hmem_Ico⟩ := shiftedCellIndex_spec ha_pos ha_div n hs.1
    have hmem_Icc : stepClock a n + s ∈ Set.Icc (stepClock a k) (stepClock a (k + 1)) :=
      ⟨hmem_Ico.1, hmem_Ico.2.le⟩
    have hWk_le : ‖W k‖ ≤ η := by
      dsimp only [W]; rw [ite_eq_left hnk]; exact hζ_small k hnk (by linarith [hmem_Ico.1, hs.2])
    have hWk1_le : ‖W (k + 1)‖ ≤ η := by
      dsimp only [W]; rw [ite_eq_left (hnk.trans (Nat.le_succ k))]
      exact hζ_small (k + 1) (hnk.trans (Nat.le_succ k))
        (by linarith [(ha_small k hnk).1, stepClock_succ a k, hmem_Ico.1, hs.2])
    have htri := (norm_add_le (h (x k)) (b k)).trans (add_le_add_left (hh_bdd k) _)
    have hY_sub_Yk : ‖interpolatedPath a Y (stepClock a n + s) - Y k‖ ≤ η :=
      (norm_interpolatedPath_sub_le ha_pos Y hmem_Icc).trans (by
        rw [hY_inc k hnk, norm_smul, Real.norm_of_nonneg (ha_pos k).le]
        linarith [mul_le_mul_of_nonneg_left htri (ha_pos k).le, norm_nonneg (b k),
          (ha_small k hnk).2])
    refine ⟨(norm_interpolatedPath_le_max ha_pos W hmem_Icc).trans (max_le hWk_le hWk1_le), ?_⟩
    rw [show interpolatedPath a Y (stepClock a n + s) - x k =
      (interpolatedPath a Y (stepClock a n + s) - Y k) - W k by dsimp [Y]; abel]
    linarith [norm_sub_le (interpolatedPath a Y (stepClock a n + s) - Y k) (W k)]
  let f : ℝ → E := fun s ↦ interpolatedPath a Y (stepClock a n + s) - S s (x n)
  have hf_cont : ContinuousOn f (Set.Icc 0 T') :=
    ((continuous_interpolatedPath ha_pos ha_div Y).comp
      (continuous_const.add continuous_id)).continuousOn.sub
      ((hS_cont (x n)).mono Set.Icc_subset_Ici_self)
  have hf0 : ‖f 0‖ ≤ 0 := by
    dsimp only [f]; rw [add_zero, interpolatedPath_stepClock ha_pos,
      show Y n = x n by simp [Y, W], hS_zero, sub_self, norm_zero]
  let f' : ℝ → E := fun s ↦ h (x (shiftedCellIndex a n s)) + b (shiftedCellIndex a n s) -
    h (S s (x n))
  have hf_deriv : ∀ s ∈ Set.Ico 0 T', HasDerivWithinAt f (f' s) (Set.Ici s) s := by
    intro s hs; obtain ⟨hnk, hmem_Ico⟩ := shiftedCellIndex_spec ha_pos ha_div n hs.1
    have hshift : HasDerivWithinAt (fun v : ℝ ↦ stepClock a n + v) 1 (Set.Ici s) s :=
      ((hasDerivAt_id' s).const_add (stepClock a n)).hasDerivWithinAt
    have hcomp := (hasDerivWithinAt_interpolatedPath_Ici ha_pos Y hmem_Ico).scomp s hshift
      (fun _ hv ↦ add_le_add_right hv (stepClock a n))
    rw [one_smul, hY_inc _ hnk, inv_smul_smul₀ (ha_pos _).ne'] at hcomp
    exact hcomp.sub (hS_deriv (x n) s hs.1)
  have hf'_bound : ∀ s ∈ Set.Ico 0 T', ‖f' s‖ ≤ L * ‖f s‖ + (2 * L + 1) * η := by
    intro s hs; let k := shiftedCellIndex a n s
    obtain ⟨hnk, _⟩ := shiftedCellIndex_spec ha_pos ha_div n hs.1
    have hbk_le : ‖b k‖ ≤ η := by
      linarith [mul_nonneg (ha_pos k).le (add_nonneg hM_h_nn (norm_nonneg (b k))),
        (ha_small k hnk).2]
    have hxk_S : ‖x k - S s (x n)‖ ≤ ‖f s‖ + 2 * η := by
      rw [show x k - S s (x n) = f s - (interpolatedPath a Y (stepClock a n + s) - x k) by
        dsimp [f]; abel]
      linarith [norm_sub_le (f s) (interpolatedPath a Y (stepClock a n + s) - x k),
        (hcell_bounds s ⟨hs.1, hs.2.le⟩).2]
    calc ‖f' s‖ = ‖(h (x k) - h (S s (x n))) + b k‖ := by dsimp [f', k]; congr 1; abel
      _ ≤ L * (‖f s‖ + 2 * η) + η := ((norm_add_le _ _).trans
          (add_le_add_left (hh_lip _ _) _)).trans
          (add_le_add (mul_le_mul_of_nonneg_left hxk_S hL) hbk_le)
      _ = L * ‖f s‖ + (2 * L + 1) * η := by ring
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hf_cont hf_deriv hf0 hf'_bound u hu
  rw [sub_zero] at hgron
  have hε_nn : 0 ≤ (2 * L + 1) * η := by positivity
  have hf_u_le := hgron.trans ((gronwallBound_mono le_rfl hε_nn hL hu.2).trans
    (TauCeti.gronwallBound_zero_le_mul_exp hL hε_nn))
  rw [show interpolatedPath a x (stepClock a n + u) - S u (x n) =
    f u + interpolatedPath a W (stepClock a n + u) by rw [hx_split]; dsimp [f]; abel]
  linarith [norm_add_le (f u) (interpolatedPath a W (stepClock a n + u)), (hcell_bounds u hu).1]

/-- **Benaïm–Kushner–Clark Grönwall ODE tracking theorem**: let `h : E → E` be `L`-Lipschitz
(`0 ≤ L`) on a real normed space `E`, and let `S : ℝ → E → E` be a continuous semiflow whose
forward orbits `u ↦ S u y` have right derivative `h (S s y)` on `[s, ∞)` for every `s ≥ 0`. If
`a : ℕ → ℝ` satisfies `0 < a n`, `¬ Summable a`, and `a n → 0`, and `x, ζ, b : ℕ → E` satisfy
`x (n + 1) = x n + a n • (h (x n) + ζ n + b n)` with bounded `(x n)`, `IsKushnerClarkNoise a ζ`,
and `b n → 0`, then `interpolatedPath a x` is an asymptotic pseudotrajectory of `S`. -/
theorem isAsymptoticPseudotrajectory_interpolatedPath
    {h : E → E} {L : ℝ} (hL : 0 ≤ L) (hh_lip : ∀ x y : E, ‖h x - h y‖ ≤ L * ‖x - y‖)
    {S : ℝ → E → E} (hS_zero : ∀ y : E, S 0 y = y)
    (hS_add : ∀ y : E, ∀ r ≥ 0, ∀ s ≥ 0, S (r + s) y = S s (S r y))
    (hS_cont : ∀ y : E, ContinuousOn (fun u ↦ S u y) (Set.Ici 0))
    (hS_deriv : ∀ y : E, ∀ s ≥ 0, HasDerivWithinAt (fun u ↦ S u y) (h (S s y)) (Set.Ici s) s)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a) (ha_zero : Tendsto a atTop (𝓝 0))
    {x ζ b : ℕ → E} (hrec : ∀ n, x (n + 1) = x n + a n • (h (x n) + ζ n + b n))
    (hx_bdd : Bornology.IsBounded (Set.range x)) (hζ : IsKushnerClarkNoise a ζ)
    (hb : Tendsto b atTop (𝓝 0)) : IsAsymptoticPseudotrajectory S (interpolatedPath a x) := by
  obtain ⟨C_x, hC_x⟩ := Metric.isBounded_iff.mp hx_bdd
  let M_h : ℝ := L * max C_x 0 + ‖h (x 0)‖
  have hM_h_nn : 0 ≤ M_h := by positivity
  have hh_bdd : ∀ k, ‖h (x k)‖ ≤ M_h := fun k ↦ by
    have hdist : ‖x k - x 0‖ ≤ max C_x 0 := dist_eq_norm (x k) (x 0) ▸
      (hC_x (Set.mem_range_self k) (Set.mem_range_self 0)).trans (le_max_left _ _)
    have htri : ‖h (x k)‖ ≤ ‖h (x k) - h (x 0)‖ + ‖h (x 0)‖ := by
      simpa only [sub_add_cancel] using norm_add_le (h (x k) - h (x 0)) (h (x 0))
    exact htri.trans ((add_le_add_left (hh_lip (x k) (x 0)) _).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hdist hL) _))
  intro T hT ε hε
  let T' : ℝ := T + 1
  have hT'_pos : 0 < T' := by positivity
  let C_tot : ℝ := (1 + Real.exp (L * T)) * ((2 * L + 1) * T' * Real.exp (L * T') + 1)
  have hC_tot_pos : 0 < C_tot := by positivity
  let η : ℝ := ε / (2 * C_tot)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hb_norm : Tendsto (fun j ↦ ‖b j‖) atTop (𝓝 0) := by simpa only [norm_zero] using hb.norm
  have hδ_seq_zero : Tendsto (fun j ↦ a j * (M_h + ‖b j‖) + ‖b j‖) atTop (𝓝 0) := by
    simpa using (ha_zero.mul (tendsto_const_nhds.add hb_norm)).add hb_norm
  obtain ⟨N₁, hN₁⟩ := (((ha_zero.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hj ↦ hj.le).and
    ((hδ_seq_zero.eventually (gt_mem_nhds hη_pos)).mono fun _ hj ↦ hj.le)).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := hζ (T' + 1) (by positivity) η hη_pos
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp
    ((tendsto_stepClockIndex_atTop ha_pos ha_div).eventually_ge_atTop (max N₁ N₂))
  refine ⟨max 1 t₁, fun t ht s hs ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  let n := stepClockIndex a t
  have hnN : max N₁ N₂ ≤ n := ht₁ t ((le_max_right _ _).trans ht)
  have hspec := stepClockIndex_spec ha_pos ha_div ht_pos
  let r : ℝ := t - stepClock a n
  have hr0 : 0 ≤ r := sub_nonneg.mpr hspec.1
  have hr1 : r ≤ 1 := by
    linarith [(hN₁ n ((le_max_left _ _).trans hnN)).1, hspec.2, stepClock_succ a n]
  have ha_small : ∀ k ≥ n, a k ≤ 1 ∧ a k * (M_h + ‖b k‖) + ‖b k‖ ≤ η :=
    fun k hk ↦ hN₁ k ((le_max_left _ _).trans (hnN.trans hk))
  have hζ_small : ∀ m ≥ n, stepClock a m ≤ stepClock a n + (T' + 1) →
      ‖∑ j ∈ Finset.Ico n m, a j • ζ j‖ ≤ η :=
    fun m hm hmT ↦ (hN₂ n ((le_max_right _ _).trans hnN) m hm hmT).le
  have h1 := norm_interpolatedPath_sub_semiflow_node_le hL hM_h_nn hη_pos.le hh_lip
    hS_zero hS_cont hS_deriv ha_pos ha_div hrec hh_bdd ha_small hζ_small
    ⟨add_nonneg hr0 hs.1, by linarith [hr1, hs.2, show T' = T + 1 from rfl]⟩
  have h2 := norm_interpolatedPath_sub_semiflow_node_le hL hM_h_nn hη_pos.le hh_lip
    hS_zero hS_cont hS_deriv ha_pos ha_div hrec hh_bdd ha_small hζ_small
    ⟨hr0, hr1.trans (by linarith [hT] : 1 ≤ T')⟩
  have hS_lip := norm_semiflow_sub_le hh_lip hS_zero hS_cont hS_deriv
    (S r (x n)) (interpolatedPath a x (stepClock a n + r)) hs.1
  rw [norm_sub_rev (S r (x n))] at hS_lip
  have hexp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hL)
  have hS_bound := hS_lip.trans (mul_le_mul hexp_le h2 (norm_nonneg _) (Real.exp_pos _).le)
  rw [dist_eq_norm, show t + s = stepClock a n + (r + s) by dsimp [r]; ring,
    show t = stepClock a n + r by dsimp [r]; ring,
    show interpolatedPath a x (stepClock a n + (r + s)) -
      S s (interpolatedPath a x (stepClock a n + r)) =
      (interpolatedPath a x (stepClock a n + (r + s)) - S (r + s) (x n)) +
      (S s (S r (x n)) - S s (interpolatedPath a x (stepClock a n + r))) by
      rw [hS_add (x n) r hr0 s hs.1]; abel]
  have htot : ((2 * L + 1) * T' * Real.exp (L * T') + 1) * η +
      Real.exp (L * T) * (((2 * L + 1) * T' * Real.exp (L * T') + 1) * η) = ε / 2 := by
    calc _ = C_tot * η := by dsimp [C_tot]; ring
      _ = ε / 2 := by dsimp [η]; field_simp [hC_tot_pos.ne']
  linarith [norm_add_le (interpolatedPath a x (stepClock a n + (r + s)) - S (r + s) (x n))
    (S s (S r (x n)) - S s (interpolatedPath a x (stepClock a n + r))), half_lt_self hε]

/-- Two-sided derivative specialization of
`ProbabilityTheory.isAsymptoticPseudotrajectory_interpolatedPath` when `τ ↦ S τ y` satisfies
`HasDerivAt (fun τ ↦ S τ y) (h (S u y)) u` for all `y : E` and `u : ℝ`. -/
theorem isAsymptoticPseudotrajectory_interpolatedPath_of_hasDerivAt
    {h : E → E} {L : ℝ} (hL : 0 ≤ L) (hh_lip : ∀ x y : E, ‖h x - h y‖ ≤ L * ‖x - y‖)
    {S : ℝ → E → E} (hS_zero : ∀ y : E, S 0 y = y)
    (hS_add : ∀ y : E, ∀ r ≥ 0, ∀ s ≥ 0, S (r + s) y = S s (S r y))
    (hS_deriv : ∀ y : E, ∀ u : ℝ, HasDerivAt (fun τ ↦ S τ y) (h (S u y)) u)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a) (ha_zero : Tendsto a atTop (𝓝 0))
    {x ζ b : ℕ → E} (hrec : ∀ n, x (n + 1) = x n + a n • (h (x n) + ζ n + b n))
    (hx_bdd : Bornology.IsBounded (Set.range x)) (hζ : IsKushnerClarkNoise a ζ)
    (hb : Tendsto b atTop (𝓝 0)) : IsAsymptoticPseudotrajectory S (interpolatedPath a x) :=
  isAsymptoticPseudotrajectory_interpolatedPath hL hh_lip hS_zero hS_add
    (fun y _ _ ↦ (hS_deriv y _).continuousAt.continuousWithinAt)
    (fun y s _ ↦ (hS_deriv y s).hasDerivWithinAt) ha_pos ha_div ha_zero hrec hx_bdd hζ hb

/-! ### Nontrivial witnesses for asymptotic pseudotrajectories and Kushner–Clark noise -/

/-- Forward trajectory `t ↦ Real.exp (-max t 0) • v` is an asymptotic pseudotrajectory of the
linear exponential contraction semiflow `t y ↦ Real.exp (-t) • y`. -/
theorem isAsymptoticPseudotrajectory_exp_neg_max_zero_smul (v : E) :
    IsAsymptoticPseudotrajectory (fun t (y : E) ↦ Real.exp (-t) • y)
      (fun t ↦ Real.exp (-max t 0) • v) := by
  intro _ _ ε hε; refine ⟨0, fun t ht s hs ↦ ?_⟩; dsimp only
  rw [max_eq_left ht, max_eq_left (add_nonneg ht hs.1), smul_smul, ← Real.exp_add,
    show -s + -t = -(t + s) by ring, dist_self]; exact hε

/-- The continuous-time `ω`-limit set of `t ↦ Real.exp (-max t 0) • v` equals `{0}`. -/
theorem aptOmegaLimit_exp_neg_max_zero_smul (v : E) :
    aptOmegaLimit (fun t : ℝ ↦ Real.exp (-max t 0) • v) = {0} := by
  have htend : Tendsto (fun t : ℝ ↦ Real.exp (-max t 0) • v) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-t) • v) atTop (𝓝 0) := by
      simpa only [zero_smul] using Real.tendsto_exp_neg_atTop_nhds_zero.smul_const v
    refine h0.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    dsimp only; rw [max_eq_left ht]
  ext w; rw [mem_aptOmegaLimit_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨τ, hτ, hw⟩ ↦ tendsto_nhds_unique hw (htend.comp hτ),
    fun hw ↦ hw ▸ ⟨fun k : ℕ ↦ (k : ℝ), tendsto_natCast_atTop_atTop,
      htend.comp tendsto_natCast_atTop_atTop⟩⟩

/-- Norm identity `‖v - Real.exp (-1) • v‖ = (1 - Real.exp (-1)) * ‖v‖` and positivity for `v ≠ 0`
along the constant curve `t ↦ v` at unit horizon `s = 1` under `t y ↦ Real.exp (-t) • y`. -/
theorem norm_sub_exp_neg_one_smul_and_pos {v : E} (hv : v ≠ 0) :
    (∀ _ : ℝ, ‖v - Real.exp (-1) • v‖ = (1 - Real.exp (-1)) * ‖v‖) ∧
      0 < (1 - Real.exp (-1)) * ‖v‖ := by
  have hpos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨fun _ ↦ ?_, mul_pos hpos (norm_pos_iff.mpr hv)⟩
  rw [show v - Real.exp (-1) • v = (1 - Real.exp (-1)) • v by rw [sub_smul, one_smul],
    norm_smul, Real.norm_of_nonneg hpos.le]

/-- A nonzero constant curve `fun _ ↦ v` (`v ≠ 0`) is *not* an asymptotic pseudotrajectory of
`t y ↦ Real.exp (-t) • y`. -/
theorem not_isAsymptoticPseudotrajectory_const_exp_neg {v : E} (hv : v ≠ 0) :
    ¬ IsAsymptoticPseudotrajectory (fun t (y : E) ↦ Real.exp (-t) • y) (fun _ ↦ v) := by
  obtain ⟨hnorm, hpos⟩ := norm_sub_exp_neg_one_smul_and_pos hv
  intro h; obtain ⟨t₀, ht₀⟩ := h 1 zero_lt_one _ hpos
  have hlt := ht₀ t₀ le_rfl 1 ⟨zero_le_one, le_rfl⟩
  rw [dist_eq_norm, hnorm t₀] at hlt; exact lt_irrefl _ hlt

/-- Non-vacuity and non-tautology witness on any nontrivial real normed space `E`: for
`t y ↦ Real.exp (-t) • y`, there exist both a nonzero asymptotic pseudotrajectory with `ω`-limit
`{0}` and a curve that is not an asymptotic pseudotrajectory. -/
theorem exists_isAsymptoticPseudotrajectory_and_not [Nontrivial E] :
    (∃ X : ℝ → E, X 0 ≠ 0 ∧
      IsAsymptoticPseudotrajectory (fun t (y : E) ↦ Real.exp (-t) • y) X ∧
      aptOmegaLimit X = {0}) ∧
    (∃ Y : ℝ → E, ¬ IsAsymptoticPseudotrajectory (fun t (y : E) ↦ Real.exp (-t) • y) Y) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨⟨fun t ↦ Real.exp (-max t 0) • v, by simpa using hv,
      isAsymptoticPseudotrajectory_exp_neg_max_zero_smul v,
      aptOmegaLimit_exp_neg_max_zero_smul v⟩,
    ⟨fun _ ↦ v, not_isAsymptoticPseudotrajectory_const_exp_neg hv⟩⟩

/-- For any Robbins–Monro step-size schedule `a` and `v : E`, `k ↦ a k • v` satisfies
`IsKushnerClarkNoise a`. -/
theorem isKushnerClarkNoise_smul_of_isRobbinsMonroStepSize {a : ℕ → ℝ}
    (ha : IsRobbinsMonroStepSize a) (v : E) : IsKushnerClarkNoise a (fun k ↦ a k • v) := by
  refine isKushnerClarkNoise_of_tendsto
    ((ha.summable_sq.hasSum.tendsto_sum_nat.smul_const v).congr fun n ↦ ?_)
  rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, ← sq]

/-- For any nonnegative, non-summable, vanishing step-size schedule `a` and `v ≠ 0`, the constant
perturbation `fun _ ↦ v` does *not* satisfy `IsKushnerClarkNoise a`. -/
theorem not_isKushnerClarkNoise_const {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n)
    (ha_div : ¬ Summable a) (ha_zero : Tendsto a atTop (𝓝 0)) {v : E} (hv : v ≠ 0) :
    ¬ IsKushnerClarkNoise a (fun _ ↦ v) := by
  classical
  intro hkc
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (ha_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨N₂, hN₂⟩ := hkc 1 zero_lt_one ((1 / 2) * ‖v‖)
    (mul_pos (by norm_num) (norm_pos_iff.mpr hv))
  let n := max N₁ N₂
  have hex : ∃ m : ℕ, stepClock a n + 1 < stepClock a m :=
    (((tendsto_stepClock_atTop_iff_not_summable ha_nn).mpr ha_div).eventually_gt_atTop
      (stepClock a n + 1)).exists
  have hm_spec : stepClock a n + 1 < stepClock a (Nat.find hex) := Nat.find_spec hex
  have hn_lt : n < Nat.find hex := by_contra fun hle ↦
    not_lt_of_ge (stepClock_mono ha_nn (not_lt.mp hle))
      (lt_trans (lt_add_one (stepClock a n)) hm_spec)
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, Nat.find hex = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le n |>.trans_lt hn_lt))
  have hnm : n ≤ m := by omega
  have hm_le : stepClock a m ≤ stepClock a n + 1 := not_lt.mp (Nat.find_min hex (by omega))
  have hm1_gt : stepClock a n + 1 < stepClock a (m + 1) := hm_eq ▸ hm_spec
  have hdiff_gt : 1 / 2 < stepClock a m - stepClock a n := by
    linarith [hN₁ m ((le_max_left _ _).trans hnm), stepClock_succ a m]
  have hkc_lt := hN₂ n (le_max_right _ _) m hnm hm_le
  rw [← Finset.sum_smul, ← stepClock_sub_of_le hnm, norm_smul,
    Real.norm_of_nonneg (by linarith : 0 ≤ stepClock a m - stepClock a n)] at hkc_lt
  exact not_lt_of_ge (mul_le_mul_of_nonneg_right hdiff_gt.le (norm_nonneg v)) hkc_lt

/-- Non-vacuity and non-tautology witness on any nontrivial real normed space `E`: for the
canonical Robbins–Monro schedule `a_n = 1 / (n + 1)`, there exist both a nonzero sequence
satisfying `IsKushnerClarkNoise a` and a sequence failing `IsKushnerClarkNoise a`. -/
theorem exists_isKushnerClarkNoise_and_not [Nontrivial E] :
    ∃ a : ℕ → ℝ, IsRobbinsMonroStepSize a ∧
      (∃ ζ : ℕ → E, ζ 0 ≠ 0 ∧ IsKushnerClarkNoise a ζ) ∧
      (∃ η : ℕ → E, ¬ IsKushnerClarkNoise a η) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ha := isRobbinsMonroStepSize_one_div_succ
  exact ⟨a, ha, ⟨fun k ↦ a k • v, by simpa [a] using hv,
      isKushnerClarkNoise_smul_of_isRobbinsMonroStepSize ha v⟩,
    ⟨fun _ ↦ v, not_isKushnerClarkNoise_const ha.nonneg ha.not_summable ha.tendsto_zero hv⟩⟩

end GronwallTracking

end ProbabilityTheory
