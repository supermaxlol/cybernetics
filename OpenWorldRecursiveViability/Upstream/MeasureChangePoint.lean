/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Statistics/Sequential/ChangePoint.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.HittingTime

import OpenWorldRecursiveViability.Upstream.MeasureVille
import OpenWorldRecursiveViability.Upstream.TauMarkovProperty

/-!
# Page's CUSUM and Shiryaev–Roberts Sequential Change-Point Procedures

This module formalizes discrete-time quickest change-point detection via Page's cumulative sum
(CUSUM) and Shiryaev–Roberts (SR) procedures: additive and multiplicative CUSUM recursions
`cusumProcess` and `mulCusumProcess` with alarm time `cusumStoppingTime`, the head-started
Shiryaev–Roberts recursion `shiryaevRobertsProcess` with alarm time `shiryaevRobertsStoppingTime`,
pathwise suffix identities and stopping-time dominance, Shiryaev–Roberts drift compensation and the
Pollak–Tartakovsky ARL lower bound, Lorden's CUSUM pre-change ARL lower bound and post-change
overshoot delay upper bound, logarithmic minimax calibration `h = Real.log γ` (`1 < γ`), and a
nontrivial infinite-horizon Bernoulli witness on `ℕ → Bool`.

## Main declarations

- `ProbabilityTheory.cusumProcess`, `ProbabilityTheory.mulCusumProcess`,
  `ProbabilityTheory.cusumStoppingTime`, `ProbabilityTheory.shiryaevRobertsProcess`,
  `ProbabilityTheory.shiryaevRobertsStoppingTime`.
- `ProbabilityTheory.cusumProcess_eq_sum_sub_inf'`,
  `ProbabilityTheory.cusumProcess_eq_sup'_sum_Ico`,
  `ProbabilityTheory.exp_cusumProcess_eq_mulCusumProcess`,
  `ProbabilityTheory.mulCusumProcess_eq_sup'_prod_Ico`,
  `ProbabilityTheory.shiryaevRobertsProcess_eq_add_sum_prod_Ico`,
  `ProbabilityTheory.mulCusumProcess_le_one_add_shiryaevRobertsProcess`,
  `ProbabilityTheory.shiryaevRobertsStoppingTime_le_cusumStoppingTime`.
- `ProbabilityTheory.integrable_shiryaevRobertsProcess`,
  `ProbabilityTheory.supermartingale_shiryaevRobertsProcess_sub_drift`,
  `ProbabilityTheory.martingale_shiryaevRobertsProcess_sub_drift`,
  `ProbabilityTheory.ofReal_sub_le_lintegral_shiryaevRobertsStoppingTime`.
- `ProbabilityTheory.ofReal_exp_le_lintegral_cusumStoppingTime`,
  `ProbabilityTheory.supermartingale_mul_sub_cusumProcess`,
  `ProbabilityTheory.lintegral_cusumStoppingTime_le_ofReal_div`,
  `ProbabilityTheory.integral_untopA_cusumStoppingTime_le`,
  `ProbabilityTheory.exists_nontrivial_cusum_arl_and_delay`.
-/


open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Page's CUSUM and Shiryaev–Roberts recursions and stopping times -/

section Definitions
variable {Ω : Type*}
private lemma sm_const (m : MeasurableSpace Ω) (c : ℝ) : StronglyMeasurable[m] (fun _ : Ω ↦ c) :=
  @stronglyMeasurable_const _ _ m _ c

private lemma sm_sup {m : MeasurableSpace Ω} {f g : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    (hg : StronglyMeasurable[m] g) : StronglyMeasurable[m] (fun ω ↦ max (f ω) (g ω)) := by
  let _ : MeasurableSpace Ω := m; exact hf.sup hg

private lemma sm_inf {m : MeasurableSpace Ω} {f g : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    (hg : StronglyMeasurable[m] g) : StronglyMeasurable[m] (fun ω ↦ min (f ω) (g ω)) := by
  let _ : MeasurableSpace Ω := m; exact hf.inf hg

private lemma natCast_eq_some : ∀ m : ℕ, (m : WithTop ℕ) = WithTop.some m
  | 0 => rfl
  | m + 1 => by rw [Nat.cast_succ, natCast_eq_some m]; rfl

private lemma stoppedValue_eq_of_some (u : ℕ → Ω → ℝ) {τ : Ω → WithTop ℕ} {k : ℕ} {ω : Ω}
    (h : τ ω = WithTop.some k) : stoppedValue u τ ω = u k ω := by rw [stoppedValue, h]; rfl

/-- Page's additive CUSUM process `W_0(ω) = 0`, `W_{n + 1}(ω) = max (W_n(ω) + Z_n(ω)) 0`. -/
noncomputable def cusumProcess (Z : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | n + 1, ω => max (cusumProcess Z n ω + Z n ω) 0

/-- Definitional recursion for `cusumProcess`. -/
theorem cusumProcess_def (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    cusumProcess Z n ω = match n with | 0 => 0 | k + 1 => max (cusumProcess Z k ω + Z k ω) 0 := by
  cases n <;> rfl

/-- At time `0`, `cusumProcess Z 0 ω` equals `0`. -/
@[simp, grind =] theorem cusumProcess_zero (Z : ℕ → Ω → ℝ) (ω : Ω) : cusumProcess Z 0 ω = 0 := rfl

/-- One-step recursion `W_{n + 1}(ω) = max (W_n(ω) + Z_n(ω)) 0` for `cusumProcess`. -/
@[simp, grind =] theorem cusumProcess_succ (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    cusumProcess Z (n + 1) ω = max (cusumProcess Z n ω + Z n ω) 0 := rfl

/-- `cusumProcess` is everywhere nonnegative. -/
theorem cusumProcess_nonneg (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : 0 ≤ cusumProcess Z n ω := by
  cases n <;> [exact le_rfl; exact le_max_right _ _]

/-- `cusumProcess` dominates `W_n(ω) + Z_n(ω)` at step `n + 1`. -/
theorem add_le_cusumProcess_succ (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    cusumProcess Z n ω + Z n ω ≤ cusumProcess Z (n + 1) ω := le_max_left _ _

/-- If each `Z n` is `ℱ (n + 1)`-strongly measurable, `cusumProcess Z` is strongly adapted. -/
theorem stronglyAdapted_cusumProcess {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {Z : ℕ → Ω → ℝ} (hZ : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n)) :
    StronglyAdapted ℱ (cusumProcess Z)
  | 0 => sm_const (ℱ 0) 0
  | n + 1 => sm_sup (((stronglyAdapted_cusumProcess hZ n).mono (ℱ.mono (Nat.le_succ n))).add (hZ n))
      (sm_const (ℱ (n + 1)) 0)

/-- Page's multiplicative CUSUM process `C_0(ω) = 1`, `C_{n + 1}(ω) = max (C_n(ω) * L_n(ω)) 1`. -/
noncomputable def mulCusumProcess (L : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 1
  | n + 1, ω => max (mulCusumProcess L n ω * L n ω) 1

/-- Definitional recursion for `mulCusumProcess`. -/
theorem mulCusumProcess_def (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : mulCusumProcess L n ω =
      match n with | 0 => 1 | k + 1 => max (mulCusumProcess L k ω * L k ω) 1 := by
  cases n <;> rfl

/-- At time `0`, `mulCusumProcess L 0 ω` equals `1`. -/
@[simp, grind =] theorem mulCusumProcess_zero (L : ℕ → Ω → ℝ) (ω : Ω) :
    mulCusumProcess L 0 ω = 1 := rfl

/-- One-step recursion `C_{n + 1}(ω) = max (C_n(ω) * L_n(ω)) 1` for `mulCusumProcess`. -/
@[simp, grind =] theorem mulCusumProcess_succ (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    mulCusumProcess L (n + 1) ω = max (mulCusumProcess L n ω * L n ω) 1 := rfl

/-- `mulCusumProcess` is everywhere at least `1`. -/
theorem one_le_mulCusumProcess (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : 1 ≤ mulCusumProcess L n ω := by
  cases n <;> [exact le_rfl; exact le_max_right _ _]

/-- `mulCusumProcess` is everywhere nonnegative. -/
theorem mulCusumProcess_nonneg (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : 0 ≤ mulCusumProcess L n ω :=
  zero_le_one.trans (one_le_mulCusumProcess L n ω)

/-- `mulCusumProcess` dominates `C_n(ω) * L_n(ω)` at step `n + 1`. -/
theorem mul_le_mulCusumProcess_succ (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    mulCusumProcess L n ω * L n ω ≤ mulCusumProcess L (n + 1) ω := le_max_left _ _

/-- If each `L n` is `ℱ (n + 1)`-strongly measurable, `mulCusumProcess L` is strongly adapted. -/
theorem stronglyAdapted_mulCusumProcess {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {L : ℕ → Ω → ℝ} (hL : ∀ n, StronglyMeasurable[ℱ (n + 1)] (L n)) :
    StronglyAdapted ℱ (mulCusumProcess L)
  | 0 => sm_const (ℱ 0) 1
  | n + 1 => sm_sup (((stronglyAdapted_mulCusumProcess hL n).mono (ℱ.mono (Nat.le_succ n))).mul
      (hL n)) (sm_const (ℱ (n + 1)) 1)

private lemma sInf_image_coe_ge_eq_hittingAfter (u : ℕ → Ω → ℝ) (B : ℝ) (ω : Ω) :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | B ≤ u n ω}) = hittingAfter u (Set.Ici B) 0 ω := by
  classical
  rw [hittingAfter_def]; simp only [Nat.zero_le, true_and, mem_Ici]
  split_ifs with h
  · refine le_antisymm (natCast_eq_some _ ▸
      sInf_le (Set.mem_image_of_mem (Nat.cast : ℕ → WithTop ℕ) (Nat.sInf_mem h))) (le_sInf ?_)
    rintro _ ⟨k, hk, rfl⟩; exact natCast_eq_some k ▸ WithTop.coe_le_coe.mpr (Nat.sInf_le hk)
  · have hemp : {n : ℕ | B ≤ u n ω} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦ h ⟨n, hn⟩
    simp [hemp]

private lemma sInf_image_coe_ge_le_iff {u : ℕ → Ω → ℝ} {B : ℝ} {n : ℕ} {ω : Ω} :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' {k : ℕ | B ≤ u k ω}) ≤ (n : WithTop ℕ) ↔
      ∃ k ≤ n, B ≤ u k ω := by
  rw [sInf_image_coe_ge_eq_hittingAfter, natCast_eq_some, hittingAfter_le_iff]; simp

/-- Page's CUSUM stopping time `τ_CUSUM(h)(ω) = inf {n ∈ ℕ | h ≤ W_n(ω)}` in `WithTop ℕ`. -/
noncomputable def cusumStoppingTime (Z : ℕ → Ω → ℝ) (h : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | h ≤ cusumProcess Z n ω})

/-- Definitional formula for `cusumStoppingTime`. -/
theorem cusumStoppingTime_def (Z : ℕ → Ω → ℝ) (h : ℝ) (ω : Ω) : cusumStoppingTime Z h ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | h ≤ cusumProcess Z n ω}) := rfl

/-- `cusumStoppingTime Z h` equals `MeasureTheory.hittingAfter (cusumProcess Z) (Set.Ici h) 0`. -/
theorem cusumStoppingTime_eq_hittingAfter (Z : ℕ → Ω → ℝ) (h : ℝ) :
    cusumStoppingTime Z h = hittingAfter (cusumProcess Z) (Set.Ici h) 0 :=
  funext (sInf_image_coe_ge_eq_hittingAfter (cusumProcess Z) h)

/-- `cusumStoppingTime Z h ω ≤ n` iff `cusumProcess Z` reaches threshold `h` by time `n`. -/
theorem cusumStoppingTime_le_iff {Z : ℕ → Ω → ℝ} {h : ℝ} {n : ℕ} {ω : Ω} :
    cusumStoppingTime Z h ω ≤ (n : WithTop ℕ) ↔ ∃ k ≤ n, h ≤ cusumProcess Z k ω :=
  sInf_image_coe_ge_le_iff

/-- `cusumStoppingTime Z h ω = ⊤` iff `cusumProcess Z n ω < h` for all `n : ℕ`. -/
theorem cusumStoppingTime_eq_top_iff {Z : ℕ → Ω → ℝ} {h : ℝ} {ω : Ω} :
    cusumStoppingTime Z h ω = ⊤ ↔ ∀ n, cusumProcess Z n ω < h := by
  rw [cusumStoppingTime_eq_hittingAfter, hittingAfter_eq_top_iff]; simp

/-- `cusumStoppingTime Z h` is an `ℱ`-stopping time when `Z n` is `ℱ (n + 1)`-measurable. -/
theorem isStoppingTime_cusumStoppingTime {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {Z : ℕ → Ω → ℝ} (hZ : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n)) (h : ℝ) :
    IsStoppingTime ℱ (cusumStoppingTime Z h) :=
  cusumStoppingTime_eq_hittingAfter Z h ▸
    (stronglyAdapted_cusumProcess hZ).adapted.isStoppingTime_hittingAfter measurableSet_Ici

/-- When `0 < h`, `1 ≤ cusumStoppingTime Z h ω` since `W_0 = 0 < h`. -/
theorem one_le_cusumStoppingTime {Z : ℕ → Ω → ℝ} {h : ℝ} (hh : 0 < h) (ω : Ω) :
    (1 : WithTop ℕ) ≤ cusumStoppingTime Z h ω := by
  cases hτ : cusumStoppingTime Z h ω with
  | top => exact le_top | coe k =>
    obtain _ | k := k
    · have hle0 : cusumStoppingTime Z h ω ≤ ((0 : ℕ) : WithTop ℕ) := by rw [hτ]; rfl
      obtain ⟨j, hj0, hge⟩ := cusumStoppingTime_le_iff.mp hle0
      obtain rfl : j = 0 := Nat.le_zero.mp hj0; exact absurd hge hh.not_ge
    · exact WithTop.coe_le_coe.mpr (Nat.succ_pos k)

/-- On `{cusumStoppingTime Z h ≠ ⊤}`, the stopped CUSUM process is at least `h`. -/
theorem stoppedValue_cusumProcess_ge_of_ne_top {Z : ℕ → Ω → ℝ} {h : ℝ} {ω : Ω}
    (hne : cusumStoppingTime Z h ω ≠ ⊤) :
    h ≤ stoppedValue (cusumProcess Z) (cusumStoppingTime Z h) ω := by
  rw [cusumStoppingTime_eq_hittingAfter] at hne ⊢; exact hittingAfter_mem_set_of_ne_top hne

/-- Before `cusumStoppingTime Z h ω`, `cusumProcess Z k ω < h`. -/
theorem cusumProcess_lt_of_lt_cusumStoppingTime {Z : ℕ → Ω → ℝ} {h : ℝ} {k : ℕ} {ω : Ω}
    (hk : (k : WithTop ℕ) < cusumStoppingTime Z h ω) : cusumProcess Z k ω < h := by
  rw [cusumStoppingTime_eq_hittingAfter, natCast_eq_some] at hk
  exact not_le.mp (notMem_of_lt_hittingAfter hk (Nat.zero_le k))

/-- Shiryaev–Roberts process `R_0(r)(ω) = r`, `R_{n + 1}(r)(ω) = (1 + R_n(r)(ω)) * L_n(ω)`. -/
noncomputable def shiryaevRobertsProcess (L : ℕ → Ω → ℝ) (r : ℝ) : ℕ → Ω → ℝ
  | 0, _ => r
  | n + 1, ω => (1 + shiryaevRobertsProcess L r n ω) * L n ω

/-- Definitional recursion for `shiryaevRobertsProcess`. -/
theorem shiryaevRobertsProcess_def (L : ℕ → Ω → ℝ) (r : ℝ) (n : ℕ) (ω : Ω) :
    shiryaevRobertsProcess L r n ω =
      match n with | 0 => r | k + 1 => (1 + shiryaevRobertsProcess L r k ω) * L k ω := by
  cases n <;> rfl

/-- At time `0`, `shiryaevRobertsProcess L r 0 ω` equals the head-start value `r`. -/
@[simp, grind =] theorem shiryaevRobertsProcess_zero (L : ℕ → Ω → ℝ) (r : ℝ) (ω : Ω) :
    shiryaevRobertsProcess L r 0 ω = r := rfl

/-- One-step recursion `R_{n + 1}(r)(ω) = (1 + R_n(r)(ω)) * L_n(ω)` for
`shiryaevRobertsProcess`. -/
@[simp, grind =] theorem shiryaevRobertsProcess_succ (L : ℕ → Ω → ℝ) (r : ℝ) (n : ℕ) (ω : Ω) :
    shiryaevRobertsProcess L r (n + 1) ω = (1 + shiryaevRobertsProcess L r n ω) * L n ω := rfl

/-- For `0 ≤ r` and `0 ≤ L k ω`, `shiryaevRobertsProcess L r n ω` is nonnegative. -/
theorem shiryaevRobertsProcess_nonneg {L : ℕ → Ω → ℝ} {r : ℝ} {ω : Ω} (hr : 0 ≤ r)
    (hL : ∀ k, 0 ≤ L k ω) (n : ℕ) : 0 ≤ shiryaevRobertsProcess L r n ω := by
  induction n with | zero => exact hr | succ k ih => exact mul_nonneg (by linarith) (hL k)

/-- If each `L n` is `ℱ (n + 1)`-strongly measurable, `shiryaevRobertsProcess L r` is strongly
adapted. -/
theorem stronglyAdapted_shiryaevRobertsProcess {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {L : ℕ → Ω → ℝ} (hL : ∀ n, StronglyMeasurable[ℱ (n + 1)] (L n)) (r : ℝ) :
    StronglyAdapted ℱ (shiryaevRobertsProcess L r)
  | 0 => sm_const (ℱ 0) r
  | n + 1 => ((sm_const (ℱ (n + 1)) 1).add
      ((stronglyAdapted_shiryaevRobertsProcess hL r n).mono (ℱ.mono (Nat.le_succ n)))).mul (hL n)

/-- Shiryaev–Roberts stopping time `τ_SR(r, B)(ω) = inf {n ∈ ℕ | B ≤ R_n(r)(ω)}` in `WithTop ℕ`. -/
noncomputable def shiryaevRobertsStoppingTime (L : ℕ → Ω → ℝ) (r B : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | B ≤ shiryaevRobertsProcess L r n ω})

/-- Definitional formula for `shiryaevRobertsStoppingTime`. -/
theorem shiryaevRobertsStoppingTime_def (L : ℕ → Ω → ℝ) (r B : ℝ) (ω : Ω) :
    shiryaevRobertsStoppingTime L r B ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | B ≤ shiryaevRobertsProcess L r n ω}) := rfl

/-- `shiryaevRobertsStoppingTime L r B` equals
`MeasureTheory.hittingAfter (shiryaevRobertsProcess L r) (Set.Ici B) 0`. -/
theorem shiryaevRobertsStoppingTime_eq_hittingAfter (L : ℕ → Ω → ℝ) (r B : ℝ) :
    shiryaevRobertsStoppingTime L r B = hittingAfter (shiryaevRobertsProcess L r) (Set.Ici B) 0 :=
  funext (sInf_image_coe_ge_eq_hittingAfter (shiryaevRobertsProcess L r) B)

/-- `shiryaevRobertsStoppingTime L r B ω ≤ n` iff `shiryaevRobertsProcess L r` reaches `B` by
time `n`. -/
theorem shiryaevRobertsStoppingTime_le_iff {L : ℕ → Ω → ℝ} {r B : ℝ} {n : ℕ} {ω : Ω} :
    shiryaevRobertsStoppingTime L r B ω ≤ (n : WithTop ℕ) ↔
      ∃ k ≤ n, B ≤ shiryaevRobertsProcess L r k ω := sInf_image_coe_ge_le_iff

/-- `shiryaevRobertsStoppingTime L r B ω = ⊤` iff `shiryaevRobertsProcess L r n ω < B` for all
`n : ℕ`. -/
theorem shiryaevRobertsStoppingTime_eq_top_iff {L : ℕ → Ω → ℝ} {r B : ℝ} {ω : Ω} :
    shiryaevRobertsStoppingTime L r B ω = ⊤ ↔ ∀ n, shiryaevRobertsProcess L r n ω < B := by
  rw [shiryaevRobertsStoppingTime_eq_hittingAfter, hittingAfter_eq_top_iff]; simp

/-- `shiryaevRobertsStoppingTime L r B` is an `ℱ`-stopping time when `L n` is
`ℱ (n + 1)`-measurable. -/
theorem isStoppingTime_shiryaevRobertsStoppingTime {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {L : ℕ → Ω → ℝ} (hL : ∀ n, StronglyMeasurable[ℱ (n + 1)] (L n)) (r B : ℝ) :
    IsStoppingTime ℱ (shiryaevRobertsStoppingTime L r B) :=
  shiryaevRobertsStoppingTime_eq_hittingAfter L r B ▸
    (stronglyAdapted_shiryaevRobertsProcess hL r).adapted.isStoppingTime_hittingAfter
      measurableSet_Ici

/-- On `{shiryaevRobertsStoppingTime L r B ≠ ⊤}`, the stopped SR process is at least `B`. -/
theorem stoppedValue_shiryaevRobertsProcess_ge_of_ne_top {L : ℕ → Ω → ℝ} {r B : ℝ} {ω : Ω}
    (hne : shiryaevRobertsStoppingTime L r B ω ≠ ⊤) :
    B ≤ stoppedValue (shiryaevRobertsProcess L r) (shiryaevRobertsStoppingTime L r B) ω := by
  rw [shiryaevRobertsStoppingTime_eq_hittingAfter] at hne ⊢
  exact hittingAfter_mem_set_of_ne_top hne

/-- Before `shiryaevRobertsStoppingTime L r B ω`, `shiryaevRobertsProcess L r k ω < B`. -/
theorem shiryaevRobertsProcess_lt_of_lt_shiryaevRobertsStoppingTime {L : ℕ → Ω → ℝ} {r B : ℝ}
    {k : ℕ} {ω : Ω} (hk : (k : WithTop ℕ) < shiryaevRobertsStoppingTime L r B ω) :
    shiryaevRobertsProcess L r k ω < B := by
  rw [shiryaevRobertsStoppingTime_eq_hittingAfter, natCast_eq_some] at hk
  exact not_le.mp (notMem_of_lt_hittingAfter hk (Nat.zero_le k))
end Definitions

/-! ### Pathwise suffix representations and stopping-time dominance -/

section PathwiseIdentities
variable {Ω : Type*}
private lemma sup'_add_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) (c : ℝ) :
    s.sup' hs (fun i ↦ f i + c) = s.sup' hs f + c := by
  refine le_antisymm (Finset.sup'_le hs _ fun i hi ↦ add_le_add_left (Finset.le_sup' f hi) c) ?_
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup' hs f; exact h ▸ Finset.le_sup' (fun j ↦ f j + c) hi

private lemma sup'_sub_eq_sub_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (c : ℝ)
    (f : ι → ℝ) : s.sup' hs (fun i ↦ c - f i) = c - s.inf' hs f := by
  refine le_antisymm (Finset.sup'_le hs _ fun i hi ↦ sub_le_sub_left (Finset.inf'_le f hi) c) ?_
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_inf' hs f; exact h ▸ Finset.le_sup' (fun j ↦ c - f j) hi

private lemma sup'_mul_nonneg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) {c : ℝ}
    (hc : 0 ≤ c) : s.sup' hs (fun i ↦ f i * c) = s.sup' hs f * c := by
  refine le_antisymm
    (Finset.sup'_le hs _ fun i hi ↦ mul_le_mul_of_nonneg_right (Finset.le_sup' f hi) hc) ?_
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup' hs f; exact h ▸ Finset.le_sup' (fun j ↦ f j * c) hi

/-- **Suffix-sum maximum representation**: `W_n(ω) = max_{0 ≤ k ≤ n} ∑_{j = k}^{n - 1} Z_j(ω)`. -/
theorem cusumProcess_eq_sup'_sum_Ico (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    cusumProcess Z n ω = (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k ↦ ∑ j ∈ Finset.Ico k n, Z j ω) := by
  induction n with
  | zero => simp | succ n ih =>
    let hne := Finset.nonempty_range_add_one (n := n)
    have hcongr : (Finset.range (n + 1)).sup' hne (fun k ↦ ∑ j ∈ Finset.Ico k (n + 1), Z j ω) =
        (Finset.range (n + 1)).sup' hne (fun k ↦ (∑ j ∈ Finset.Ico k n, Z j ω) + Z n ω) :=
      Finset.sup'_congr hne rfl fun k hk ↦
        Finset.sum_Ico_succ_top (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (fun j ↦ Z j ω)
    have hins := Finset.sup'_insert hne (fun k ↦ ∑ j ∈ Finset.Ico k (n + 1), Z j ω) (b := n + 1)
    rw [cusumProcess_succ, max_comm, ih, ← sup'_add_const, ← hcongr]
    simpa only [Finset.range_add_one (n := n + 1), Finset.Ico_self, Finset.sum_empty] using
      hins.symm

/-- **Running-minimum partial-sum representation**: `W_n(ω) = S_n(ω) - min_{0 ≤ k ≤ n} S_k(ω)`. -/
theorem cusumProcess_eq_sum_sub_inf' (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    cusumProcess Z n ω = (∑ j ∈ Finset.range n, Z j ω) -
      (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one
        (fun k ↦ ∑ j ∈ Finset.range k, Z j ω) := by
  rw [cusumProcess_eq_sup'_sum_Ico, ← sup'_sub_eq_sub_inf']
  exact Finset.sup'_congr Finset.nonempty_range_add_one rfl fun k hk ↦ eq_sub_of_add_eq'
    (Finset.sum_range_add_sum_Ico (fun j ↦ Z j ω) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

/-- Page's additive CUSUM process dominates the full partial sum `∑_{j < n} Z_j(ω)`. -/
theorem sum_range_le_cusumProcess (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ∑ j ∈ Finset.range n, Z j ω ≤ cusumProcess Z n ω := by
  rw [cusumProcess_eq_sup'_sum_Ico]
  simpa only [Nat.Ico_zero_eq_range] using
    Finset.le_sup' (fun k ↦ ∑ j ∈ Finset.Ico k n, Z j ω) (Finset.mem_range.mpr (Nat.zero_lt_succ n))

/-- **Exponential bridge**: when `L k ω = Real.exp (Z k ω)`, `exp(W_n(ω)) = C_n(ω)`. -/
theorem exp_cusumProcess_eq_mulCusumProcess {Z L : ℕ → Ω → ℝ} {ω : Ω}
    (hL : ∀ k, L k ω = Real.exp (Z k ω)) (n : ℕ) :
    Real.exp (cusumProcess Z n ω) = mulCusumProcess L n ω := by
  induction n with
  | zero => simp
  | succ n ih => rw [cusumProcess_succ, Real.exp_monotone.map_max, Real.exp_add, Real.exp_zero, ih,
      ← hL n, mulCusumProcess_succ]

/-- The exponential of `cusumProcess Z` equals `mulCusumProcess` with exponentiated increments. -/
@[simp, grind =] theorem exp_cusumProcess (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Real.exp (cusumProcess Z n ω) = mulCusumProcess (fun k x ↦ Real.exp (Z k x)) n ω :=
  exp_cusumProcess_eq_mulCusumProcess (fun _ ↦ rfl) n

/-- **Suffix-product maximum representation**: for `0 ≤ L k ω`,
`C_n(ω) = max_{0 ≤ k ≤ n} ∏_{j = k}^{n - 1} L_j(ω)`. -/
theorem mulCusumProcess_eq_sup'_prod_Ico {L : ℕ → Ω → ℝ} {ω : Ω} (hL : ∀ k, 0 ≤ L k ω) (n : ℕ) :
    mulCusumProcess L n ω = (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k ↦ ∏ j ∈ Finset.Ico k n, L j ω) := by
  induction n with
  | zero => simp | succ n ih =>
    let hne := Finset.nonempty_range_add_one (n := n)
    have hcongr : (Finset.range (n + 1)).sup' hne (fun k ↦ ∏ j ∈ Finset.Ico k (n + 1), L j ω) =
        (Finset.range (n + 1)).sup' hne (fun k ↦ (∏ j ∈ Finset.Ico k n, L j ω) * L n ω) :=
      Finset.sup'_congr hne rfl fun k hk ↦
        Finset.prod_Ico_succ_top (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (fun j ↦ L j ω)
    have hins := Finset.sup'_insert hne (fun k ↦ ∏ j ∈ Finset.Ico k (n + 1), L j ω) (b := n + 1)
    rw [mulCusumProcess_succ, max_comm, ih, ← sup'_mul_nonneg _ _ (hL n), ← hcongr]
    simpa only [Finset.range_add_one (n := n + 1), Finset.Ico_self, Finset.prod_empty] using
      hins.symm

/-- When `L k ω = Real.exp (Z k ω)`, `exp(W_n(ω)) = max_{0 ≤ k ≤ n} ∏_{j = k}^{n - 1} L_j(ω)`. -/
theorem exp_cusumProcess_eq_sup'_prod_Ico {Z L : ℕ → Ω → ℝ} {ω : Ω}
    (hL : ∀ k, L k ω = Real.exp (Z k ω)) (n : ℕ) :
    Real.exp (cusumProcess Z n ω) = (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k ↦ ∏ j ∈ Finset.Ico k n, L j ω) := by
  rw [exp_cusumProcess_eq_mulCusumProcess hL,
    mulCusumProcess_eq_sup'_prod_Ico fun k ↦ hL k ▸ (Real.exp_pos _).le]

/-- **Explicit suffix-product expansion of `shiryaevRobertsProcess`**:
`R_n(r)(ω) = r * ∏_{j = 0}^{n - 1} L_j(ω) + ∑_{k = 0}^{n - 1} ∏_{j = k}^{n - 1} L_j(ω)`. -/
theorem shiryaevRobertsProcess_eq_add_sum_prod_Ico (L : ℕ → Ω → ℝ) (r : ℝ) (n : ℕ) (ω : Ω) :
    shiryaevRobertsProcess L r n ω =
      r * (∏ j ∈ Finset.range n, L j ω) + ∑ k ∈ Finset.range n, ∏ j ∈ Finset.Ico k n, L j ω := by
  induction n with
  | zero => simp | succ n ih =>
    have hsum : ∑ k ∈ Finset.range (n + 1), ∏ j ∈ Finset.Ico k (n + 1), L j ω =
        (∑ k ∈ Finset.range n, ∏ j ∈ Finset.Ico k n, L j ω) * L n ω + L n ω := by
      rw [Finset.sum_range_succ, Nat.Ico_succ_singleton, Finset.prod_singleton, Finset.sum_mul]
      exact congrArg (· + L n ω) (Finset.sum_congr rfl fun k hk ↦
        Finset.prod_Ico_succ_top (Nat.le_of_lt (Finset.mem_range.mp hk)) (fun j ↦ L j ω))
    rw [shiryaevRobertsProcess_succ, ih, Finset.prod_range_succ, hsum]; ring

/-- At zero head-start `r = 0`, `R_n(0)(ω) = ∑_{k = 0}^{n - 1} ∏_{j = k}^{n - 1} L_j(ω)`. -/
theorem shiryaevRobertsProcess_zero_headStart_eq_sum_prod_Ico (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    shiryaevRobertsProcess L 0 n ω = ∑ k ∈ Finset.range n, ∏ j ∈ Finset.Ico k n, L j ω := by
  simp [shiryaevRobertsProcess_eq_add_sum_prod_Ico]

/-- For nonnegative factors `0 ≤ L k ω`, `C_n(ω) ≤ max 1 (R_n(0)(ω))`. -/
theorem mulCusumProcess_le_max_one_shiryaevRobertsProcess {L : ℕ → Ω → ℝ} {ω : Ω}
    (hL : ∀ k, 0 ≤ L k ω) (n : ℕ) :
    mulCusumProcess L n ω ≤ max 1 (shiryaevRobertsProcess L 0 n ω) := by
  rw [mulCusumProcess_eq_sup'_prod_Ico hL]
  refine Finset.sup'_le Finset.nonempty_range_add_one _ fun k hk ↦ ?_
  rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hk) with hlt | rfl
  · refine (?_ : ∏ j ∈ Finset.Ico k n, L j ω ≤ shiryaevRobertsProcess L 0 n ω).trans
      (le_max_right _ _)
    rw [shiryaevRobertsProcess_zero_headStart_eq_sum_prod_Ico]
    exact Finset.single_le_sum (f := fun m ↦ ∏ j ∈ Finset.Ico m n, L j ω)
      (fun m _ ↦ Finset.prod_nonneg fun j _ ↦ hL j) (Finset.mem_range.mpr hlt)
  · simp

/-- **Head-start-zero dominance**: for `0 ≤ L k ω`, `C_n(ω) ≤ 1 + R_n(0)(ω)`. -/
theorem mulCusumProcess_le_one_add_shiryaevRobertsProcess {L : ℕ → Ω → ℝ} {ω : Ω}
    (hL : ∀ k, 0 ≤ L k ω) (n : ℕ) :
    mulCusumProcess L n ω ≤ 1 + shiryaevRobertsProcess L 0 n ω :=
  (mulCusumProcess_le_max_one_shiryaevRobertsProcess hL n).trans
    (max_le (le_add_of_nonneg_right (shiryaevRobertsProcess_nonneg le_rfl hL n))
      (le_add_of_nonneg_left zero_le_one))

/-- **Strict-excursion dominance**: for `0 ≤ L k ω`, `1 < C_n(ω)` implies `C_n(ω) ≤ R_n(0)(ω)`. -/
theorem mulCusumProcess_le_shiryaevRobertsProcess_of_one_lt {L : ℕ → Ω → ℝ} {ω : Ω}
    (hL : ∀ k, 0 ≤ L k ω) {n : ℕ} (hgt : 1 < mulCusumProcess L n ω) :
    mulCusumProcess L n ω ≤ shiryaevRobertsProcess L 0 n ω :=
  (le_max_iff.mp (mulCusumProcess_le_max_one_shiryaevRobertsProcess hL n)).resolve_left hgt.not_ge

/-- **Pathwise stopping-time dominance**: when `L k ω = Real.exp (Z k ω)` and `0 < h`,
`shiryaevRobertsStoppingTime L 0 (Real.exp h) ω ≤ cusumStoppingTime Z h ω`. -/
theorem shiryaevRobertsStoppingTime_le_cusumStoppingTime {Z L : ℕ → Ω → ℝ} {h : ℝ} {ω : Ω}
    (hL : ∀ k, L k ω = Real.exp (Z k ω)) (hh : 0 < h) :
    shiryaevRobertsStoppingTime L 0 (Real.exp h) ω ≤ cusumStoppingTime Z h ω := by
  by_cases htop : cusumStoppingTime Z h ω = ⊤
  · simp [htop]
  · have hge := stoppedValue_cusumProcess_ge_of_ne_top htop
    lift cusumStoppingTime Z h ω to ℕ using htop with n hn
    rw [stoppedValue_eq_of_some (cusumProcess Z) hn.symm] at hge
    have hexp_le : Real.exp h ≤ mulCusumProcess L n ω :=
      exp_cusumProcess_eq_mulCusumProcess hL n ▸ Real.exp_le_exp.mpr hge
    rw [← natCast_eq_some]
    exact shiryaevRobertsStoppingTime_le_iff.mpr ⟨n, le_rfl, hexp_le.trans
      (mulCusumProcess_le_shiryaevRobertsProcess_of_one_lt (fun k ↦ hL k ▸ (Real.exp_pos _).le)
        ((Real.one_lt_exp_iff.mpr hh).trans_le hexp_le))⟩

/-- Global exponential specialization of `shiryaevRobertsStoppingTime_le_cusumStoppingTime`. -/
theorem shiryaevRobertsStoppingTime_exp_le_cusumStoppingTime (Z : ℕ → Ω → ℝ) {h : ℝ} (hh : 0 < h)
    (ω : Ω) :
    shiryaevRobertsStoppingTime (fun k x ↦ Real.exp (Z k x)) 0 (Real.exp h) ω ≤
      cusumStoppingTime Z h ω :=
  shiryaevRobertsStoppingTime_le_cusumStoppingTime (fun _ ↦ rfl) hh
end PathwiseIdentities

/-! ### Shiryaev–Roberts drift compensation and Pollak–Tartakovsky ARL lower bound -/

section ShiryaevRobertsARL
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P₀ : Measure Ω} {ℱ : Filtration ℕ m0}
/-- Under `0 ≤ r` and `0 ≤ᵐ[P₀] L n`, `shiryaevRobertsProcess L r n` is `P₀`-a.e. nonnegative. -/
theorem ae_nonneg_shiryaevRobertsProcess {L : ℕ → Ω → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hL_nn : ∀ n, 0 ≤ᵐ[P₀] L n) (n : ℕ) : 0 ≤ᵐ[P₀] shiryaevRobertsProcess L r n := by
  filter_upwards [ae_all_iff.mpr hL_nn] with ω hω using shiryaevRobertsProcess_nonneg hr hω n

/-- Conditional expectation pull-out for `shiryaevRobertsProcess` once `R_{n + 1}(r)` and `L_n`
are integrable. -/
theorem condExp_shiryaevRobertsProcess_succ_eq {L : ℕ → Ω → ℝ} {r : ℝ}
    (hL_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (L k)) {n : ℕ}
    (hR_int : Integrable (shiryaevRobertsProcess L r (n + 1)) P₀) (hLn_int : Integrable (L n) P₀) :
    P₀[shiryaevRobertsProcess L r (n + 1) | ℱ n] =ᵐ[P₀]
      (fun ω ↦ 1 + shiryaevRobertsProcess L r n ω) * P₀[L n | ℱ n] :=
  condExp_mul_of_stronglyMeasurable_left
    ((sm_const (ℱ n) 1).add (stronglyAdapted_shiryaevRobertsProcess hL_meas r n)) hR_int hLn_int

private lemma ofReal_untopA_eq_toENNReal_of_ne_top {t : WithTop ℕ} (ht : t ≠ ⊤) :
    ENNReal.ofReal (((t.untopA : ℕ) : ℝ)) = ENat.toENNReal t := by
  cases t with
  | top => exact absurd rfl ht
  | coe k => exact (ENNReal.ofReal_natCast k).trans (ENat.toENNReal_coe k).symm

private lemma ofReal_untopA_min_le_toENNReal (t : WithTop ℕ) (N : ℕ) :
    ENNReal.ofReal (((min t (WithTop.some N)).untopA : ℕ) : ℝ) ≤ ENat.toENNReal t :=
  (ofReal_untopA_eq_toENNReal_of_ne_top
    (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := N)) (min_le_right _ _))).trans_le
    (ENat.toENNReal_mono (min_le_left _ _))

section ProbabilityPreChange
variable [IsProbabilityMeasure P₀]
private lemma integrable_untopA_min_some {τ : Ω → WithTop ℕ} (hτ : Measurable τ) (N : ℕ) :
    Integrable (fun ω ↦ (((min (τ ω) (WithTop.some N)).untopA : ℕ) : ℝ)) P₀ := by
  have hm : Measurable (fun ω ↦ (((min (τ ω) (WithTop.some N)).untopA : ℕ) : ℝ)) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ((t.untopA : ℕ) : ℝ))).comp
      (hτ.min measurable_const)
  refine Integrable.of_bound hm.aestronglyMeasurable (N : ℝ) (Eventually.of_forall fun ω ↦ ?_)
  have hle : (min (τ ω) (WithTop.some N)).untopA ≤ N :=
    (WithTop.untopA_le_iff (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := N))
      (min_le_right _ _))).mpr (min_le_right _ _)
  exact (Real.norm_of_nonneg (Nat.cast_nonneg _)).trans_le (Nat.cast_le.mpr hle)

private lemma setIntegral_sr_drift_sub_eq {L : ℕ → Ω → ℝ} {r : ℝ} {n : ℕ} {s : Set Ω}
    (hRn : Integrable (shiryaevRobertsProcess L r n) P₀)
    (hRn1 : Integrable (shiryaevRobertsProcess L r (n + 1)) P₀) :
    (∫ ω in s, (shiryaevRobertsProcess L r (n + 1) ω - (r + ((n + 1 : ℕ) : ℝ))) ∂P₀) =
      (∫ ω in s, shiryaevRobertsProcess L r (n + 1) ω ∂P₀) -
        (∫ ω in s, (1 + shiryaevRobertsProcess L r n ω) ∂P₀) +
        ∫ ω in s, (shiryaevRobertsProcess L r n ω - (r + (n : ℝ))) ∂P₀ := by
  have h1Rn : IntegrableOn (fun ω ↦ 1 + shiryaevRobertsProcess L r n ω) s P₀ :=
    ((integrable_const (1 : ℝ)).add hRn).integrableOn
  have hid (ω : Ω) : shiryaevRobertsProcess L r n ω - (r + (n : ℝ)) =
      (1 + shiryaevRobertsProcess L r n ω) - (r + ((n + 1 : ℕ) : ℝ)) := by push_cast; ring
  simp_rw [hid]
  rw [integral_sub hRn1.integrableOn (integrable_const _).integrableOn,
    integral_sub h1Rn (integrable_const _).integrableOn]; ring

section PreChangeFactors
variable {L : ℕ → Ω → ℝ} {r : ℝ} (hr : 0 ≤ r)
  (hL_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (L n))
  (hL_int : ∀ n, Integrable (L n) P₀) (hL_nn : ∀ n, 0 ≤ᵐ[P₀] L n)
include hr hL_meas hL_int hL_nn

/-- **Pre-change `L¹` integrability of `shiryaevRobertsProcess`**: under `0 ≤ r`, `L n ∈ L¹(P₀)`,
`0 ≤ᵐ[P₀] L n`, and `P₀[L n | ℱ n] ≤ᵐ[P₀] 1`, every `shiryaevRobertsProcess L r n` is integrable. -/
theorem integrable_shiryaevRobertsProcess (hL_cond : ∀ n, P₀[L n | ℱ n] ≤ᵐ[P₀] 1) (n : ℕ) :
    Integrable (shiryaevRobertsProcess L r n) P₀ := by
  induction n with
  | zero => exact integrable_const r
  | succ n ih =>
    let g : Ω → ℝ := fun ω ↦ 1 + shiryaevRobertsProcess L r n ω
    have hg_meas : StronglyMeasurable[ℱ n] g :=
      (sm_const (ℱ n) 1).add (stronglyAdapted_shiryaevRobertsProcess hL_meas r n)
    have hg_int : Integrable g P₀ := (integrable_const 1).add ih
    have hg_nn : ∀ᵐ ω ∂P₀, 0 ≤ g ω := by
      filter_upwards [ae_nonneg_shiryaevRobertsProcess hr hL_nn n] with ω hω
      have h0 : 0 ≤ shiryaevRobertsProcess L r n ω := hω; linarith
    let gm : ℕ → Ω → ℝ := fun m ω ↦ min (max (g ω) 0) (m : ℝ)
    have hgm_meas (m : ℕ) : StronglyMeasurable[ℱ n] (gm m) :=
      sm_inf (sm_sup hg_meas (sm_const (ℱ n) 0)) (sm_const (ℱ n) (m : ℝ))
    have hgm_nn (m : ℕ) (ω : Ω) : 0 ≤ gm m ω := le_min (le_max_right _ _) (Nat.cast_nonneg m)
    have hgmL_int (m : ℕ) : Integrable (gm m * L n) P₀ :=
      (hL_int n).bdd_mul ((hgm_meas m).mono (ℱ.le n)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦
          (Real.norm_of_nonneg (hgm_nn m ω)).trans_le (min_le_right _ _))
    have hgm_lint_le (m : ℕ) :
        ∫⁻ ω, ENNReal.ofReal ((gm m * L n) ω) ∂P₀ ≤ ENNReal.ofReal (∫ ω, g ω ∂P₀) := by
      have hpull := condExp_mul_of_stronglyMeasurable_left (hgm_meas m) (hgmL_int m) (hL_int n)
      have hae_le : P₀[gm m * L n | ℱ n] ≤ᵐ[P₀] g := by
        filter_upwards [hpull, hL_cond n, hg_nn] with ω hω hLω hgω
        rw [hω, Pi.mul_apply]
        have hgm_le : gm m ω ≤ g ω := (min_le_left _ _).trans (max_eq_left hgω).le
        exact (mul_le_mul_of_nonneg_left hLω (hgm_nn m ω)).trans ((mul_one _).le.trans hgm_le)
      have hprod_nn : 0 ≤ᵐ[P₀] gm m * L n := by
        filter_upwards [hL_nn n] with ω hLω using mul_nonneg (hgm_nn m ω) hLω
      rw [← ofReal_integral_eq_lintegral_ofReal (hgmL_int m) hprod_nn]
      refine ENNReal.ofReal_le_ofReal ?_; rw [← integral_condExp (ℱ.le n)]
      exact integral_mono_ae integrable_condExp hg_int hae_le
    have hmono : Monotone (fun m : ℕ ↦ fun ω : Ω ↦ ENNReal.ofReal ((gm m * L n) ω)) := by
      intro i j hij ω
      by_cases hLω : 0 ≤ L n ω
      · exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (min_le_min_left _ (Nat.cast_le.mpr hij)) hLω)
      · exact (ENNReal.ofReal_eq_zero.mpr
          (mul_nonpos_of_nonneg_of_nonpos (hgm_nn i ω) (not_le.mp hLω).le)).trans_le zero_le
    have hae_le_iSup : ∀ᵐ ω ∂P₀, ENNReal.ofReal (shiryaevRobertsProcess L r (n + 1) ω) ≤
        ⨆ m : ℕ, ENNReal.ofReal ((gm m * L n) ω) := by
      filter_upwards [hg_nn] with ω hgω
      obtain ⟨m, hm⟩ := exists_nat_ge (g ω)
      exact le_iSup_of_le m (by simp [gm, max_eq_left hgω, min_eq_left hm, g])
    have hm_meas (m : ℕ) : Measurable (fun ω ↦ ENNReal.ofReal ((gm m * L n) ω)) :=
      (((hgm_meas m).mono (ℱ.le n)).mul
        ((hL_meas n).mono (ℱ.le (n + 1)))).measurable.ennreal_ofReal
    refine ⟨((stronglyAdapted_shiryaevRobertsProcess hL_meas r (n + 1)).mono
      (ℱ.le (n + 1))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_nonneg_shiryaevRobertsProcess hr hL_nn (n + 1))]
    exact (lintegral_mono_ae hae_le_iSup).trans_lt ((lintegral_iSup hm_meas hmono).trans_le
      (iSup_le hgm_lint_le) |>.trans_lt ENNReal.ofReal_lt_top)

/-- **Shiryaev–Roberts drift supermartingale**: under `0 ≤ r`, `L_n ∈ L¹(P₀)`, `0 ≤ᵐ[P₀] L_n`, and
`P₀[L_n | ℱ n] ≤ᵐ[P₀] 1`, `D_n(ω) = R_n(r)(ω) - (r + n)` is a `P₀`-supermartingale. -/
theorem supermartingale_shiryaevRobertsProcess_sub_drift (hL_cond : ∀ n, P₀[L n | ℱ n] ≤ᵐ[P₀] 1) :
    Supermartingale (fun n ω ↦ shiryaevRobertsProcess L r n ω - (r + n)) ℱ P₀ := by
  have hR_int := integrable_shiryaevRobertsProcess hr hL_meas hL_int hL_nn hL_cond
  refine supermartingale_of_setIntegral_succ_le
    (fun n ↦ (stronglyAdapted_shiryaevRobertsProcess hL_meas r n).sub (sm_const (ℱ n) _))
    (fun n ↦ (hR_int n).sub (integrable_const _)) fun n s hs ↦ ?_
  have hpull := condExp_shiryaevRobertsProcess_succ_eq hL_meas (hR_int (n + 1)) (hL_int n)
  have hR_le : P₀[shiryaevRobertsProcess L r (n + 1) | ℱ n] ≤ᵐ[P₀]
      fun ω ↦ 1 + shiryaevRobertsProcess L r n ω := by
    filter_upwards [hpull, hL_cond n, ae_nonneg_shiryaevRobertsProcess hr hL_nn n] with ω hω hLω hRω
    have hR0 : 0 ≤ shiryaevRobertsProcess L r n ω := hRω
    rw [hω, Pi.mul_apply]; exact (mul_le_mul_of_nonneg_left hLω (by linarith)).trans_eq (mul_one _)
  have hint_le : ∫ ω in s, shiryaevRobertsProcess L r (n + 1) ω ∂P₀ ≤
      ∫ ω in s, (1 + shiryaevRobertsProcess L r n ω) ∂P₀ := by
    rw [← setIntegral_condExp (ℱ.le n) (hR_int (n + 1)) hs]
    exact setIntegral_mono_ae_restrict integrable_condExp.integrableOn
      ((integrable_const (1 : ℝ)).add (hR_int n)).integrableOn (ae_restrict_of_ae hR_le)
  linarith [setIntegral_sr_drift_sub_eq (s := s) (hR_int n) (hR_int (n + 1))]

/-- **Shiryaev–Roberts exact drift martingale**: under `0 ≤ r`, `L_n ∈ L¹(P₀)`, `0 ≤ᵐ[P₀] L_n`,
and `P₀[L_n | ℱ n] =ᵐ[P₀] 1`, `D_n(ω) = R_n(r)(ω) - (r + n)` is a `P₀`-martingale. -/
theorem martingale_shiryaevRobertsProcess_sub_drift (hL_cond : ∀ n, P₀[L n | ℱ n] =ᵐ[P₀] 1) :
    Martingale (fun n ω ↦ shiryaevRobertsProcess L r n ω - (r + n)) ℱ P₀ := by
  have hR_int := integrable_shiryaevRobertsProcess hr hL_meas hL_int hL_nn fun n ↦ (hL_cond n).le
  refine martingale_of_setIntegral_eq_succ
    (fun n ↦ (stronglyAdapted_shiryaevRobertsProcess hL_meas r n).sub (sm_const (ℱ n) _))
    (fun n ↦ (hR_int n).sub (integrable_const _)) fun n s hs ↦ ?_
  have hpull := condExp_shiryaevRobertsProcess_succ_eq hL_meas (hR_int (n + 1)) (hL_int n)
  have hR_eq : P₀[shiryaevRobertsProcess L r (n + 1) | ℱ n] =ᵐ[P₀]
      fun ω ↦ 1 + shiryaevRobertsProcess L r n ω := by
    filter_upwards [hpull, hL_cond n] with ω hω hLω
    rw [hω, Pi.mul_apply, hLω, Pi.one_apply, mul_one]
  have hint_eq : ∫ ω in s, shiryaevRobertsProcess L r (n + 1) ω ∂P₀ =
      ∫ ω in s, (1 + shiryaevRobertsProcess L r n ω) ∂P₀ := by
    rw [← setIntegral_condExp (ℱ.le n) (hR_int (n + 1)) hs]
    exact setIntegral_congr_ae (ℱ.le n s hs) (hR_eq.mono fun _ h _ ↦ h)
  linarith [setIntegral_sr_drift_sub_eq (s := s) (hR_int n) (hR_int (n + 1))]

/-- Under `P₀[L_n | ℱ n] =ᵐ[P₀] 1`, `∫ ω, shiryaevRobertsProcess L r n ω ∂P₀ = r + n`. -/
theorem integral_shiryaevRobertsProcess (hL_cond : ∀ n, P₀[L n | ℱ n] =ᵐ[P₀] 1) (n : ℕ) :
    ∫ ω, shiryaevRobertsProcess L r n ω ∂P₀ = r + n := by
  have hmart := martingale_shiryaevRobertsProcess_sub_drift hr hL_meas hL_int hL_nn hL_cond
  have hR_int := integrable_shiryaevRobertsProcess hr hL_meas hL_int hL_nn
    (fun k ↦ (hL_cond k).le) n
  have heq := hmart.expected_stoppedValue_eq_zero (isStoppingTime_const ℱ n) (fun _ ↦ le_rfl)
  simp only [stoppedValue_const, shiryaevRobertsProcess_zero, Nat.cast_zero, add_zero, sub_self,
    integral_zero] at heq
  rw [integral_sub hR_int (integrable_const _), integral_const, probReal_univ, one_smul] at heq
  exact sub_eq_zero.mp heq

/-- **Pollak–Tartakovsky pre-change ARL lower bound**: under `0 ≤ r ≤ B`, `L_n ∈ L¹(P₀)`,
`0 ≤ᵐ[P₀] L_n`, and `P₀[L_n | ℱ n] ≤ᵐ[P₀] 1`,
`ENNReal.ofReal (B - r) ≤ ∫⁻ ω, ENat.toENNReal (shiryaevRobertsStoppingTime L r B ω) ∂P₀`. -/
theorem ofReal_sub_le_lintegral_shiryaevRobertsStoppingTime {B : ℝ} (hrB : r ≤ B)
    (hL_cond : ∀ n, P₀[L n | ℱ n] ≤ᵐ[P₀] 1) :
    ENNReal.ofReal (B - r) ≤ ∫⁻ ω, ENat.toENNReal (shiryaevRobertsStoppingTime L r B ω) ∂P₀ := by
  let τ : Ω → WithTop ℕ := shiryaevRobertsStoppingTime L r B
  by_cases htop : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ = ⊤
  · simp [τ, htop]
  · have hτ : IsStoppingTime ℱ τ := isStoppingTime_shiryaevRobertsStoppingTime hL_meas r B
    let D (n : ℕ) (ω : Ω) : ℝ := shiryaevRobertsProcess L r n ω - (r + n)
    let τN (N : ℕ) (ω : Ω) := min (τ ω) (WithTop.some N)
    have hD := supermartingale_shiryaevRobertsProcess_sub_drift hr hL_meas hL_int hL_nn hL_cond
    have hRN_int (N : ℕ) : Integrable (stoppedValue (shiryaevRobertsProcess L r) (τN N)) P₀ :=
      integrable_stoppedValue ℕ (hτ.min_const N)
        (integrable_shiryaevRobertsProcess hr hL_meas hL_int hL_nn hL_cond)
        (fun _ ↦ min_le_right _ _)
    have hRN_nn (N : ℕ) : 0 ≤ᵐ[P₀] stoppedValue (shiryaevRobertsProcess L r) (τN N) := by
      filter_upwards [ae_all_iff.mpr (ae_nonneg_shiryaevRobertsProcess hr hL_nn)] with ω hω
        using hω _
    have hstep (N : ℕ) : ∫⁻ ω, ENNReal.ofReal (stoppedValue (shiryaevRobertsProcess L r) (τN N) ω)
        ∂P₀ ≤ (∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀) + ENNReal.ofReal r := by
      have hopt : ∫ ω, stoppedValue D (τN N) ω ∂P₀ ≤ ∫ ω, D 0 ω ∂P₀ :=
        hD.expected_stoppedValue_le (hτ.min_const N) (fun _ ↦ min_le_right _ _)
      have hut_int : Integrable (fun ω ↦ (((τN N ω).untopA : ℕ) : ℝ)) P₀ :=
        integrable_untopA_min_some hτ.measurable' N
      have hr_ut : Integrable (fun ω ↦ r + (((τN N ω).untopA : ℕ) : ℝ)) P₀ :=
        (integrable_const r).add hut_int
      simp_rw [show ∀ ω, stoppedValue D (τN N) ω =
        stoppedValue (shiryaevRobertsProcess L r) (τN N) ω - (r + (((τN N ω).untopA : ℕ) : ℝ))
        from fun _ ↦ by simp [stoppedValue, D]] at hopt
      rw [show ∫ ω, D 0 ω ∂P₀ = 0 by simp [D], integral_sub (hRN_int N) hr_ut,
        integral_add (integrable_const r) hut_int, integral_const, probReal_univ, one_smul] at hopt
      rw [← ofReal_integral_eq_lintegral_ofReal (hRN_int N) (hRN_nn N)]
      refine (ENNReal.ofReal_le_ofReal (by linarith : _ ≤ (∫ ω, _ ∂P₀) + r)).trans ?_
      rw [ENNReal.ofReal_add (integral_nonneg fun _ ↦ Nat.cast_nonneg _) hr,
        ofReal_integral_eq_lintegral_ofReal hut_int
          (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
      exact add_le_add_left (lintegral_mono fun ω ↦ ofReal_untopA_min_le_toENNReal (τ ω) N) _
    have hae_B : ∀ᵐ ω ∂P₀, ENNReal.ofReal B ≤ Filter.liminf (fun N : ℕ ↦
        ENNReal.ofReal (stoppedValue (shiryaevRobertsProcess L r) (τN N) ω)) atTop := by
      filter_upwards [ae_lt_top (f := fun ω ↦ ENat.toENNReal (τ ω))
        ((measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hτ.measurable')
        htop] with ω hlt
      have hω : τ ω ≠ ⊤ := fun hτtop ↦
        hlt.ne ((congrArg ENat.toENNReal hτtop).trans ENat.toENNReal_top)
      have hB_le := stoppedValue_shiryaevRobertsProcess_ge_of_ne_top hω
      lift τ ω to ℕ using hω with k hk
      have hev : ∀ᶠ N : ℕ in atTop,
          ENNReal.ofReal (stoppedValue (shiryaevRobertsProcess L r) (τN N) ω) =
            ENNReal.ofReal (stoppedValue (shiryaevRobertsProcess L r) τ ω) := by
        filter_upwards [eventually_ge_atTop k] with N hN
        have hmin : τN N ω = τ ω := by
          change min (τ ω) (WithTop.some N) = τ ω; rw [← hk]
          exact min_eq_left (WithTop.coe_le_coe.mpr hN)
        simp [stoppedValue, hmin]
      rw [Filter.liminf_congr hev, Filter.liminf_const]; exact ENNReal.ofReal_le_ofReal hB_le
    have hB_bound : ENNReal.ofReal B ≤ (∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀) + ENNReal.ofReal r := by
      calc ENNReal.ofReal B = ∫⁻ _, ENNReal.ofReal B ∂P₀ := by simp
        _ ≤ Filter.liminf (fun N : ℕ ↦ ∫⁻ ω, ENNReal.ofReal
              (stoppedValue (shiryaevRobertsProcess L r) (τN N) ω) ∂P₀) atTop :=
            (lintegral_mono_ae hae_B).trans
              (lintegral_liminf_le' fun N ↦ (hRN_int N).aemeasurable.ennreal_ofReal)
        _ ≤ (∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀) + ENNReal.ofReal r :=
            (Filter.liminf_le_liminf (Eventually.of_forall hstep)).trans_eq (Filter.liminf_const _)
    rw [← sub_add_cancel B r, ENNReal.ofReal_add (sub_nonneg.mpr hrB) hr] at hB_bound
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hB_bound

/-- Real-valued Pollak–Tartakovsky ARL lower bound when the Lebesgue ARL integral is finite. -/
theorem sub_le_toReal_lintegral_shiryaevRobertsStoppingTime {B : ℝ} (hrB : r ≤ B)
    (hL_cond : ∀ n, P₀[L n | ℱ n] ≤ᵐ[P₀] 1)
    (hfin : ∫⁻ ω, ENat.toENNReal (shiryaevRobertsStoppingTime L r B ω) ∂P₀ ≠ ⊤) :
    B - r ≤ (∫⁻ ω, ENat.toENNReal (shiryaevRobertsStoppingTime L r B ω) ∂P₀).toReal := by
  simpa only [ENNReal.toReal_ofReal (sub_nonneg.mpr hrB)] using ENNReal.toReal_mono hfin
    (ofReal_sub_le_lintegral_shiryaevRobertsStoppingTime hr hL_meas hL_int hL_nn hrB hL_cond)
end PreChangeFactors
end ProbabilityPreChange
end ShiryaevRobertsARL

/-! ### Lorden's CUSUM pre-change ARL lower bound and post-change detection delay upper bound -/

section LordenCUSUMBounds
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
/-- **Lorden's CUSUM pre-change ARL lower bound**: under `exp(Z_n) ∈ L¹(P₀)` and
`P₀[exp(Z_n) | ℱ n] ≤ᵐ[P₀] 1`, for `0 < h`,
`ENNReal.ofReal (Real.exp h) ≤ ∫⁻ ω, ENat.toENNReal (cusumStoppingTime Z h ω) ∂P₀`. -/
theorem ofReal_exp_le_lintegral_cusumStoppingTime {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {Z : ℕ → Ω → ℝ} {h : ℝ} (hh : 0 < h) (hZ_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n))
    (hZ_int : ∀ n, Integrable (fun ω ↦ Real.exp (Z n ω)) P₀)
    (hZ_cond : ∀ n, P₀[fun ω ↦ Real.exp (Z n ω) | ℱ n] ≤ᵐ[P₀] 1) :
    ENNReal.ofReal (Real.exp h) ≤ ∫⁻ ω, ENat.toENNReal (cusumStoppingTime Z h ω) ∂P₀ := by
  have hsr := ofReal_sub_le_lintegral_shiryaevRobertsStoppingTime (B := Real.exp h) le_rfl
    (fun n ↦ Real.continuous_exp.comp_stronglyMeasurable (hZ_meas n)) hZ_int
    (fun _ ↦ Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos h).le hZ_cond
  rw [sub_zero] at hsr
  exact hsr.trans (lintegral_mono fun ω ↦ ENat.toENNReal_mono
    (shiryaevRobertsStoppingTime_exp_le_cusumStoppingTime Z hh ω))

/-- Real-valued form of Lorden's CUSUM pre-change ARL lower bound when the ARL integral is
finite. -/
theorem exp_le_toReal_lintegral_cusumStoppingTime {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {Z : ℕ → Ω → ℝ} {h : ℝ} (hh : 0 < h) (hZ_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n))
    (hZ_int : ∀ n, Integrable (fun ω ↦ Real.exp (Z n ω)) P₀)
    (hZ_cond : ∀ n, P₀[fun ω ↦ Real.exp (Z n ω) | ℱ n] ≤ᵐ[P₀] 1)
    (hfin : ∫⁻ ω, ENat.toENNReal (cusumStoppingTime Z h ω) ∂P₀ ≠ ⊤) :
    Real.exp h ≤ (∫⁻ ω, ENat.toENNReal (cusumStoppingTime Z h ω) ∂P₀).toReal := by
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos h).le] using ENNReal.toReal_mono hfin
    (ofReal_exp_le_lintegral_cusumStoppingTime hh hZ_meas hZ_int hZ_cond)

/-- If every increment `Z n` is integrable, then `cusumProcess Z n` is integrable for every `n`. -/
theorem integrable_cusumProcess {P₁ : Measure Ω} {Z : ℕ → Ω → ℝ}
    (hZ_int : ∀ n, Integrable (Z n) P₁) (n : ℕ) : Integrable (cusumProcess Z n) P₁ := by
  induction n with
  | zero => exact integrable_zero _ _ _
  | succ _ ih => exact (ih.add (hZ_int _)).sup (integrable_zero _ _ _)

/-- **Post-change CUSUM drift supermartingale**: under `Z_n ∈ L¹(P₁)` and
`(fun _ ↦ μ) ≤ᵐ[P₁] P₁[Z_n | ℱ n]`, `U_n(ω) = μ * n - cusumProcess Z n ω` is a
`P₁`-supermartingale. -/
theorem supermartingale_mul_sub_cusumProcess {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {Z : ℕ → Ω → ℝ} {μ : ℝ} (hZ_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n))
    (hZ_int : ∀ n, Integrable (Z n) P₁)
    (hZ_drift : ∀ n, (fun _ : Ω ↦ μ) ≤ᵐ[P₁] P₁[Z n | ℱ n]) :
    Supermartingale (fun n ω ↦ μ * n - cusumProcess Z n ω) ℱ P₁ := by
  let U (n : ℕ) (ω : Ω) : ℝ := μ * n - cusumProcess Z n ω
  have hW_int := integrable_cusumProcess hZ_int
  have hU_int (n : ℕ) : Integrable (U n) P₁ := (integrable_const _).sub (hW_int n)
  refine supermartingale_of_setIntegral_succ_le
    (fun n ↦ (sm_const (ℱ n) _).sub (stronglyAdapted_cusumProcess hZ_meas n)) hU_int fun n s hs ↦ ?_
  let Wdiff : Ω → ℝ := fun ω ↦ cusumProcess Z (n + 1) ω - cusumProcess Z n ω
  have hWdiff_int : Integrable Wdiff P₁ := (hW_int (n + 1)).sub (hW_int n)
  have hcond_ge : (fun _ : Ω ↦ μ) ≤ᵐ[P₁] P₁[Wdiff | ℱ n] :=
    (hZ_drift n).trans (condExp_mono (hZ_int n) hWdiff_int
      (Eventually.of_forall fun ω ↦ le_sub_iff_add_le'.mpr (add_le_cusumProcess_succ Z n ω)))
  have hint_diff : ∫ _ in s, μ ∂P₁ ≤ ∫ ω in s, Wdiff ω ∂P₁ := by
    rw [← setIntegral_condExp (ℱ.le n) hWdiff_int hs]
    exact setIntegral_mono_ae_restrict (integrable_const μ).integrableOn
      integrable_condExp.integrableOn (ae_restrict_of_ae hcond_ge)
  have hU_pt (ω : Ω) : μ * ((n + 1 : ℕ) : ℝ) - cusumProcess Z (n + 1) ω = (U n ω + μ) - Wdiff ω :=
    by dsimp only [U, Wdiff]; push_cast; ring
  change ∫ ω in s, (μ * ((n + 1 : ℕ) : ℝ) - cusumProcess Z (n + 1) ω) ∂P₁ ≤ ∫ ω in s, U n ω ∂P₁
  simp_rw [hU_pt]
  have hUμ : IntegrableOn (fun ω ↦ U n ω + μ) s P₁ :=
    ((hU_int n).add (integrable_const μ)).integrableOn
  rw [integral_sub hUμ hWdiff_int.integrableOn,
    integral_add (hU_int n).integrableOn (integrable_const μ).integrableOn]; linarith

private lemma iSup_min_toENNReal (t : ℝ≥0∞) : (⨆ N : ℕ, min t (N : ℝ≥0∞)) = t := by
  refine le_antisymm (iSup_le fun _ ↦ min_le_left t _) ?_
  rcases eq_or_ne t ⊤ with rfl | ht
  · rw [top_le_iff, iSup_eq_top]; intro b hb
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hb.ne; exact ⟨N, by rwa [min_eq_right le_top]⟩
  · obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt ht; exact le_iSup_of_le N (min_eq_left hN.le).ge

private lemma toENNReal_min_some (t : WithTop ℕ) (N : ℕ) :
    ENat.toENNReal (min t (WithTop.some N)) = min (ENat.toENNReal t) (N : ℝ≥0∞) :=
  (ENat.toENNReal_mono.map_min).trans (congrArg _ (ENat.toENNReal_coe N))

section PostChangeDelay
variable {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {Z : ℕ → Ω → ℝ} {h μ M : ℝ}
  (hh : 0 < h) (hμ : 0 < μ) (hM : 0 ≤ M)
  (hZ_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n)) (hZ_int : ∀ n, Integrable (Z n) P₁)
  (hZ_drift : ∀ n, (fun _ : Ω ↦ μ) ≤ᵐ[P₁] P₁[Z n | ℱ n])
  (hZ_bdd : ∀ n, Z n ≤ᵐ[P₁] fun _ ↦ M)
include hh hμ hM hZ_meas hZ_int hZ_drift hZ_bdd

/-- **Lorden's CUSUM post-change detection delay upper bound (`ℝ≥0∞` form)**: under
`Z_n ∈ L¹(P₁)`, `P₁[Z_n | ℱ n] ≥ᵐ[P₁] μ > 0`, and `Z_n ≤ᵐ[P₁] M` (`0 ≤ M`), for `0 < h`,
`∫⁻ ω, ENat.toENNReal (cusumStoppingTime Z h ω) ∂P₁ ≤ ENNReal.ofReal ((h + M) / μ)`. -/
theorem lintegral_cusumStoppingTime_le_ofReal_div :
    ∫⁻ ω, ENat.toENNReal (cusumStoppingTime Z h ω) ∂P₁ ≤ ENNReal.ofReal ((h + M) / μ) := by
  let τ := cusumStoppingTime Z h; let τN (N : ℕ) (ω : Ω) := min (τ ω) (WithTop.some N)
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_cusumStoppingTime hZ_meas h
  let U (n : ℕ) (ω : Ω) : ℝ := μ * n - cusumProcess Z n ω
  have hU := supermartingale_mul_sub_cusumProcess hZ_meas hZ_int hZ_drift
  have hstep (N : ℕ) : ∫⁻ ω, ENat.toENNReal (τN N ω) ∂P₁ ≤ ENNReal.ofReal ((h + M) / μ) := by
    have hae_over : stoppedValue (cusumProcess Z) (τN N) ≤ᵐ[P₁] fun _ ↦ h + M := by
      filter_upwards [ae_all_iff.mpr hZ_bdd] with ω hω
      rcases le_or_gt (τ ω) (WithTop.some N) with hle | hgt
      · have hmin : τN N ω = τ ω := min_eq_left hle
        have h1 : (1 : WithTop ℕ) ≤ τ ω := one_le_cusumStoppingTime hh ω
        lift τ ω to ℕ using ne_top_of_le_ne_top (WithTop.coe_ne_top (a := N)) hle with k hk
        have hk1 : 1 ≤ k := WithTop.coe_le_coe.mp (hk ▸ h1)
        have hpred_lt : (((k - 1 : ℕ) : WithTop ℕ)) < τ ω := by
          rw [natCast_eq_some, ← hk]; exact WithTop.coe_lt_coe.mpr (Nat.sub_lt hk1 Nat.zero_lt_one)
        have hW_lt := cusumProcess_lt_of_lt_cusumStoppingTime hpred_lt
        rw [stoppedValue_eq_of_some (cusumProcess Z) hmin, (Nat.sub_add_cancel hk1).symm,
          cusumProcess_succ]
        exact max_le (add_le_add hW_lt.le (hω (k - 1))) (by linarith)
      · rw [stoppedValue_eq_of_some (cusumProcess Z) (min_eq_right hgt.le)]
        linarith [cusumProcess_lt_of_lt_cusumStoppingTime (natCast_eq_some N ▸ hgt)]
    have hopt : ∫ ω, stoppedValue U (τN N) ω ∂P₁ ≤ ∫ ω, U 0 ω ∂P₁ :=
      hU.expected_stoppedValue_le (hτ.min_const N) (fun _ ↦ min_le_right _ _)
    have hut_int : Integrable (fun ω ↦ (((τN N ω).untopA : ℕ) : ℝ)) P₁ :=
      integrable_untopA_min_some hτ.measurable' N
    have hWN_int : Integrable (stoppedValue (cusumProcess Z) (τN N)) P₁ :=
      integrable_stoppedValue ℕ (hτ.min_const N) (integrable_cusumProcess hZ_int)
        (fun _ ↦ min_le_right _ _)
    simp_rw [show ∀ ω, stoppedValue U (τN N) ω =
      μ * (((τN N ω).untopA : ℕ) : ℝ) - stoppedValue (cusumProcess Z) (τN N) ω
      from fun _ ↦ by simp [stoppedValue, U]] at hopt
    rw [show ∫ ω, U 0 ω ∂P₁ = 0 by simp [U], integral_sub (hut_int.const_mul μ) hWN_int,
      integral_const_mul] at hopt
    have hW_le : ∫ ω, stoppedValue (cusumProcess Z) (τN N) ω ∂P₁ ≤ h + M := by
      simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono_ae hWN_int (integrable_const (h + M)) hae_over
    rw [lintegral_congr fun ω ↦ (ofReal_untopA_eq_toENNReal_of_ne_top
        (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := N)) (min_le_right (τ ω) _))).symm,
      ← ofReal_integral_eq_lintegral_ofReal hut_int
        (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hμ).mpr (by linarith))
  have hmeas_min (N : ℕ) : Measurable (fun ω ↦ min (ENat.toENNReal (τ ω)) (N : ℝ≥0∞)) :=
    ((measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hτ.measurable').min
      measurable_const
  calc ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₁
      = ⨆ N : ℕ, ∫⁻ ω, min (ENat.toENNReal (τ ω)) (N : ℝ≥0∞) ∂P₁ := by
        rw [lintegral_congr fun _ ↦ (iSup_min_toENNReal _).symm,
          lintegral_iSup hmeas_min fun _ _ hij _ ↦ min_le_min_left _ (Nat.cast_le.mpr hij)]
    _ = ⨆ N : ℕ, ∫⁻ ω, ENat.toENNReal (τN N ω) ∂P₁ :=
        iSup_congr fun N ↦ lintegral_congr fun ω ↦ (toENNReal_min_some (τ ω) N).symm
    _ ≤ ENNReal.ofReal ((h + M) / μ) := iSup_le hstep

/-- Under the post-change drift and upper-bound assumptions,
`∫⁻ ω, ENat.toENNReal (cusumStoppingTime Z h ω) ∂P₁ ≠ ⊤`. -/
theorem lintegral_cusumStoppingTime_ne_top :
    ∫⁻ ω, ENat.toENNReal (cusumStoppingTime Z h ω) ∂P₁ ≠ ⊤ :=
  ((lintegral_cusumStoppingTime_le_ofReal_div hh hμ hM hZ_meas hZ_int hZ_drift hZ_bdd).trans_lt
    ENNReal.ofReal_lt_top).ne

/-- Under the post-change drift and upper-bound assumptions, `cusumStoppingTime Z h` is
`P₁`-almost surely finite. -/
theorem ae_cusumStoppingTime_ne_top : ∀ᵐ ω ∂P₁, cusumStoppingTime Z h ω ≠ ⊤ := by
  filter_upwards [ae_lt_top (f := fun ω ↦ ENat.toENNReal (cusumStoppingTime Z h ω))
      ((measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
        (isStoppingTime_cusumStoppingTime hZ_meas h).measurable')
      (lintegral_cusumStoppingTime_ne_top hh hμ hM hZ_meas hZ_int hZ_drift hZ_bdd)]
    with ω hω hτtop using hω.ne ((congrArg ENat.toENNReal hτtop).trans ENat.toENNReal_top)

/-- Under the post-change drift and upper-bound assumptions,
`fun ω ↦ ((cusumStoppingTime Z h ω).untopA : ℝ)` belongs to `L¹(P₁)`. -/
theorem integrable_untopA_cusumStoppingTime :
    Integrable (fun ω ↦ (((cusumStoppingTime Z h ω).untopA : ℕ) : ℝ)) P₁ := by
  have hm : Measurable (fun ω ↦ (((cusumStoppingTime Z h ω).untopA : ℕ) : ℝ)) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ((t.untopA : ℕ) : ℝ))).comp
      (isStoppingTime_cusumStoppingTime hZ_meas h).measurable'
  refine ⟨hm.stronglyMeasurable.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)).mpr ?_⟩
  rw [lintegral_congr_ae ((ae_cusumStoppingTime_ne_top hh hμ hM hZ_meas hZ_int hZ_drift hZ_bdd).mono
    fun _ ↦ ofReal_untopA_eq_toENNReal_of_ne_top)]
  exact (lintegral_cusumStoppingTime_le_ofReal_div hh hμ hM hZ_meas hZ_int hZ_drift
    hZ_bdd).trans_lt ENNReal.ofReal_lt_top

/-- **Lorden's CUSUM post-change detection delay upper bound (`L¹` expectation)**:
`∫ ω, ((cusumStoppingTime Z h ω).untopA : ℝ) ∂P₁ ≤ (h + M) / μ`. -/
theorem integral_untopA_cusumStoppingTime_le :
    ∫ ω, (((cusumStoppingTime Z h ω).untopA : ℕ) : ℝ) ∂P₁ ≤ (h + M) / μ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (div_nonneg (by linarith) hμ.le),
    ofReal_integral_eq_lintegral_ofReal
      (integrable_untopA_cusumStoppingTime hh hμ hM hZ_meas hZ_int hZ_drift hZ_bdd)
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),
    lintegral_congr_ae ((ae_cusumStoppingTime_ne_top hh hμ hM hZ_meas hZ_int hZ_drift hZ_bdd).mono
      fun _ ↦ ofReal_untopA_eq_toENNReal_of_ne_top)]
  exact lintegral_cusumStoppingTime_le_ofReal_div hh hμ hM hZ_meas hZ_int hZ_drift hZ_bdd

/-- `toReal` form of Lorden's CUSUM post-change detection delay upper bound. -/
theorem toReal_lintegral_cusumStoppingTime_le :
    (∫⁻ ω, ENat.toENNReal (cusumStoppingTime Z h ω) ∂P₁).toReal ≤ (h + M) / μ := by
  have hpos : 0 ≤ (h + M) / μ := div_nonneg (by linarith) hμ.le
  simpa only [ENNReal.toReal_ofReal hpos] using ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (lintegral_cusumStoppingTime_le_ofReal_div hh hμ hM hZ_meas hZ_int hZ_drift hZ_bdd)
end PostChangeDelay

/-! ### Logarithmic ARL calibration `h = Real.log γ` (`1 < γ`) -/
/-- **Logarithmic ARL calibration (pre-change bound)** at `h = Real.log γ` (`1 < γ`). -/
theorem ofReal_le_lintegral_cusumStoppingTime_log {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {Z : ℕ → Ω → ℝ} {γ : ℝ} (hγ : 1 < γ) (hZ_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n))
    (hZ_int : ∀ n, Integrable (fun ω ↦ Real.exp (Z n ω)) P₀)
    (hZ_cond : ∀ n, P₀[fun ω ↦ Real.exp (Z n ω) | ℱ n] ≤ᵐ[P₀] 1) :
    ENNReal.ofReal γ ≤ ∫⁻ ω, ENat.toENNReal (cusumStoppingTime Z (Real.log γ) ω) ∂P₀ := by
  simpa only [Real.exp_log (zero_lt_one.trans hγ)] using
    ofReal_exp_le_lintegral_cusumStoppingTime (Real.log_pos hγ) hZ_meas hZ_int hZ_cond

section LogPostChange
variable {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {Z : ℕ → Ω → ℝ} {γ μ M : ℝ}
  (hγ : 1 < γ) (hμ : 0 < μ) (hM : 0 ≤ M)
  (hZ_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n)) (hZ_int : ∀ n, Integrable (Z n) P₁)
  (hZ_drift : ∀ n, (fun _ : Ω ↦ μ) ≤ᵐ[P₁] P₁[Z n | ℱ n])
  (hZ_bdd : ∀ n, Z n ≤ᵐ[P₁] fun _ ↦ M)
include hγ hμ hM hZ_meas hZ_int hZ_drift hZ_bdd

/-- **Logarithmic ARL calibration (post-change `ℝ≥0∞` delay bound)** for `1 < γ`. -/
theorem lintegral_cusumStoppingTime_log_le_ofReal_div :
    ∫⁻ ω, ENat.toENNReal (cusumStoppingTime Z (Real.log γ) ω) ∂P₁ ≤
      ENNReal.ofReal ((Real.log γ + M) / μ) :=
  lintegral_cusumStoppingTime_le_ofReal_div (Real.log_pos hγ) hμ hM hZ_meas hZ_int hZ_drift hZ_bdd

/-- **Logarithmic ARL calibration (`L¹` integrability)** for `1 < γ`. -/
theorem integrable_untopA_cusumStoppingTime_log :
    Integrable (fun ω ↦ (((cusumStoppingTime Z (Real.log γ) ω).untopA : ℕ) : ℝ)) P₁ :=
  integrable_untopA_cusumStoppingTime (Real.log_pos hγ) hμ hM hZ_meas hZ_int hZ_drift hZ_bdd

/-- **Logarithmic ARL calibration (post-change real delay bound)** for `1 < γ`. -/
theorem integral_untopA_cusumStoppingTime_log_le :
    ∫ ω, (((cusumStoppingTime Z (Real.log γ) ω).untopA : ℕ) : ℝ) ∂P₁ ≤ (Real.log γ + M) / μ :=
  integral_untopA_cusumStoppingTime_le (Real.log_pos hγ) hμ hM hZ_meas hZ_int hZ_drift hZ_bdd
end LogPostChange
end LordenCUSUMBounds

/-! ### Nontrivial Bernoulli witness for CUSUM pre-change ARL and post-change delay -/

section Witness
private noncomputable def bernoulliMeasurePQ (p q : ℝ≥0) : Measure Bool :=
  (p : ℝ≥0∞) • Measure.dirac true + (q : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_bernoulliMeasurePQ {p q : ℝ≥0} (hpq : p + q = 1) :
    IsProbabilityMeasure (bernoulliMeasurePQ p q) :=
  ⟨by simp [bernoulliMeasurePQ, ← ENNReal.coe_add, hpq]⟩

private lemma integral_bernoulliMeasurePQ (p q : ℝ≥0) (g : Bool → ℝ) :
    ∫ b, g b ∂bernoulliMeasurePQ p q = (p : ℝ) * g true + (q : ℝ) * g false := by
  rw [bernoulliMeasurePQ, integral_add_measure (Integrable.of_finite.smul_measure ENNReal.coe_ne_top)
      (Integrable.of_finite.smul_measure ENNReal.coe_ne_top), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.coe_toReal, ENNReal.coe_toReal,
    smul_eq_mul, smul_eq_mul]

private lemma condExp_next_coord_iidBool {ν : Measure Bool} [IsProbabilityMeasure ν] (g : Bool → ℝ)
    (n : ℕ) :
    (TauCeti.Probability.markovChainLaw ν (Kernel.const Bool ν))[fun ω : ℕ → Bool ↦ g (ω (n + 1)) |
        Filtration.piLE n] =ᵐ[TauCeti.Probability.markovChainLaw ν (Kernel.const Bool ν)]
      fun _ ↦ ∫ b, g b ∂ν := by
  let κ := Kernel.const Bool ν; let f (y : ℕ → Bool) : ℝ := g (y 1)
  have hf_meas : Measurable f := (measurable_of_countable g).comp (measurable_pi_apply 1)
  have hf_int (μ : Measure (ℕ → Bool)) [IsFiniteMeasure μ] : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable (max ‖g true‖ ‖g false‖)
      (Eventually.of_forall fun y ↦ by cases h : y 1 <;> simp [f, h])
  have _ : IsFiniteMeasure (TauCeti.Probability.markovChainLaw (ν.bind ⇑(κ ^ n)) κ) := by
    rw [← Measure.markovChainLaw_map_shift_iterate]; infer_instance
  have hshift_fn : (fun ω : ℕ → Bool ↦ g (ω (n + 1))) =
      fun ω ↦ f ((TauCeti.Probability.shift Bool)^[n] ω) := by
    ext ω; simp only [f, TauCeti.Probability.shift_iterate_apply, Nat.add_comm 1 n]
  have heval (b : Bool) : ∫ y, f y
      ∂TauCeti.Probability.markovChainLaw (Measure.dirac b) κ = ∫ a, g a ∂ν := by
    have hmap : Measure.map (fun y : ℕ → Bool ↦ y 1)
        (TauCeti.Probability.markovChainLaw (Measure.dirac b) κ) = ν := by
      rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind κ.measurable]; simp [κ]
    exact (integral_map (measurable_pi_apply 1).aemeasurable
      (measurable_of_countable g).stronglyMeasurable.aestronglyMeasurable).symm.trans (by rw [hmap])
  rw [hshift_fn]; filter_upwards [Measure.condExp_shift_iterate_markovChainLaw ν κ n (hf_int _)]
    with ω hω; rw [hω, heval]

/-- **Nontrivial infinite-horizon Bernoulli witness** on `Ω = ℕ → Bool`: under pre-change i.i.d.
Bernoulli `(1/4)` law `P₀` and post-change i.i.d. Bernoulli `(3/4)` law `P₁` with exact
log-likelihood increments `Z_n(ω) = ± Real.log 3` and threshold `h = Real.log 3`, all pre-change
and post-change hypotheses hold simultaneously, `cusumStoppingTime Z (Real.log 3)` takes distinct
finite values (`1` and `2`), has pre-change ARL at least `3`, and is `P₁`-almost surely finite and
integrable with post-change expected delay at most `4`. -/
theorem exists_nontrivial_cusum_arl_and_delay :
    Nontrivial (ℕ → Bool) ∧ ∃ (P₀ P₁ : Measure (ℕ → Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool))) (Z : ℕ → (ℕ → Bool) → ℝ),
      IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
      (∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n)) ∧ (∀ n, Integrable (fun ω ↦ Real.exp (Z n ω)) P₀) ∧
      (∀ n, P₀[fun ω ↦ Real.exp (Z n ω) | ℱ n] =ᵐ[P₀] 1) ∧ (∀ n, Integrable (Z n) P₁) ∧
      (∀ n, (fun _ : ℕ → Bool ↦ Real.log 3 / 2) ≤ᵐ[P₁] P₁[Z n | ℱ n]) ∧
      (∀ n, Z n ≤ᵐ[P₁] fun _ ↦ Real.log 3) ∧
      (∃ ω₁ ω₂, cusumStoppingTime Z (Real.log 3) ω₁ = 1 ∧ cusumStoppingTime Z (Real.log 3) ω₂ = 2) ∧
      ENNReal.ofReal 3 ≤ ∫⁻ ω, ENat.toENNReal (cusumStoppingTime Z (Real.log 3) ω) ∂P₀ ∧
      (∀ᵐ ω ∂P₁, cusumStoppingTime Z (Real.log 3) ω ≠ ⊤) ∧
      Integrable (fun ω ↦ (((cusumStoppingTime Z (Real.log 3) ω).untopA : ℕ) : ℝ)) P₁ ∧
      ∫ ω, (((cusumStoppingTime Z (Real.log 3) ω).untopA : ℕ) : ℝ) ∂P₁ ≤ 4 := by
  let ν₀ := bernoulliMeasurePQ (1 / 4) (3 / 4); let ν₁ := bernoulliMeasurePQ (3 / 4) (1 / 4)
  let _ := isProbabilityMeasure_bernoulliMeasurePQ (p := 1 / 4) (q := 3 / 4) (by ext; norm_num)
  let _ := isProbabilityMeasure_bernoulliMeasurePQ (p := 3 / 4) (q := 1 / 4) (by ext; norm_num)
  let P₀ := TauCeti.Probability.markovChainLaw ν₀ (Kernel.const Bool ν₀)
  let P₁ := TauCeti.Probability.markovChainLaw ν₁ (Kernel.const Bool ν₁)
  let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ Bool)
  let gZ (b : Bool) : ℝ := if b then Real.log 3 else -Real.log 3
  let Z (n : ℕ) (ω : ℕ → Bool) : ℝ := gZ (ω (n + 1))
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hZ_meas (n : ℕ) : StronglyMeasurable[ℱ (n + 1)] (Z n) := ((measurable_of_countable gZ).comp
    (Filtration.adapted_piLE (X := fun _ : ℕ ↦ Bool) (n + 1))).stronglyMeasurable
  have hbdd (g : Bool → ℝ) (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] (n : ℕ) :
      Integrable (fun ω : ℕ → Bool ↦ g (ω (n + 1))) μ := Integrable.of_bound
    (((measurable_of_countable g).comp (measurable_pi_apply (n + 1))).aestronglyMeasurable)
    (max ‖g true‖ ‖g false‖) (Eventually.of_forall fun ω ↦ by cases ω (n + 1) <;> simp)
  have hZ_exp_int (n : ℕ) := hbdd (fun b ↦ Real.exp (gZ b)) P₀ n
  have hZ_int (n : ℕ) := hbdd gZ P₁ n
  have hcond₀ (n : ℕ) : P₀[fun ω ↦ Real.exp (Z n ω) | ℱ n] =ᵐ[P₀] 1 := by
    filter_upwards [condExp_next_coord_iidBool (fun b ↦ Real.exp (gZ b)) n] with ω hω
    rw [hω, integral_bernoulliMeasurePQ]
    simp only [gZ, ↓reduceIte, Bool.false_eq_true, Real.exp_neg,
      Real.exp_log (by positivity : (0 : ℝ) < 3), Pi.one_apply, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]; norm_num
  have hdrift₁ (n : ℕ) : (fun _ : ℕ → Bool ↦ Real.log 3 / 2) ≤ᵐ[P₁] P₁[Z n | ℱ n] := by
    filter_upwards [condExp_next_coord_iidBool gZ n] with ω hω
    rw [hω, integral_bernoulliMeasurePQ]
    simp only [gZ, ↓reduceIte, Bool.false_eq_true, NNReal.coe_div, NNReal.coe_ofNat,
      NNReal.coe_one]; linarith
  have hZ_bdd (n : ℕ) : Z n ≤ᵐ[P₁] fun _ ↦ Real.log 3 := Eventually.of_forall fun ω ↦ by
    cases h : ω (n + 1) <;> simp only [Z, gZ, h, Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hwit_vals : ∃ ω₁ ω₂ : ℕ → Bool, cusumStoppingTime Z (Real.log 3) ω₁ = 1 ∧
      cusumStoppingTime Z (Real.log 3) ω₂ = 2 := by
    refine ⟨fun _ ↦ true, fun k ↦ decide (k = 2), le_antisymm (cusumStoppingTime_le_iff.mpr
      ⟨1, le_rfl, by simp [cusumProcess, Z, gZ, max_eq_left hlog3_pos.le]⟩)
      (one_le_cusumStoppingTime hlog3_pos _), ?_⟩
    have hW1 : cusumProcess Z 1 (fun k ↦ decide (k = 2)) = 0 := by
      simp [cusumProcess, Z, gZ]; linarith
    refine le_antisymm (cusumStoppingTime_le_iff.mpr ⟨2, le_rfl, by
      rw [cusumProcess_succ, hW1]; simp [Z, gZ]⟩) (le_sInf ?_)
    rintro _ ⟨k, hk, rfl⟩; refine Nat.cast_le.mpr ?_
    by_contra hlt; push Not at hlt
    interval_cases k <;> [simp only [mem_ofPred_eq, cusumProcess_zero] at hk;
      (simp only [mem_ofPred_eq] at hk; rw [hW1] at hk)] <;> linarith
  have hμ : 0 < Real.log 3 / 2 := by linarith
  have hfour : (Real.log 3 + Real.log 3) / (Real.log 3 / 2) = 4 := by
    have : Real.log 3 ≠ 0 := hlog3_pos.ne'; field_simp; ring
  exact ⟨⟨⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ by simpa using congrFun h 0⟩⟩,
    P₀, P₁, ℱ, Z, inferInstance, inferInstance, hZ_meas, hZ_exp_int, hcond₀, hZ_int, hdrift₁,
    hZ_bdd, hwit_vals, ofReal_le_lintegral_cusumStoppingTime_log (by norm_num) hZ_meas hZ_exp_int
      (fun n ↦ (hcond₀ n).le),
    ae_cusumStoppingTime_ne_top hlog3_pos hμ hlog3_pos.le hZ_meas hZ_int hdrift₁ hZ_bdd,
    integrable_untopA_cusumStoppingTime_log (by norm_num) hμ hlog3_pos.le hZ_meas hZ_int
      hdrift₁ hZ_bdd,
    hfour ▸ integral_untopA_cusumStoppingTime_log_le (by norm_num) hμ hlog3_pos.le hZ_meas
      hZ_int hdrift₁ hZ_bdd⟩
end Witness
end ProbabilityTheory
