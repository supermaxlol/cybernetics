/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Consensus: balance among coupled parts (discrete averaging)

Parts `i` hold values `x i` and each step replaces its value by a weighted average of all parts:
`x' i = Σ_j W i j * x j`, with `W` row-stochastic. This is the linearised Kuramoto / consensus protocol.

* `hi_step_le`, `lo_le_lo_step`: the range never widens (no part leaves the current band: balance is kept).
* `spread_step`: if every weight is at least `δ`, the spread shrinks by the factor `1 - 2δ` each step.
* `spread_iter`, `consensus`: the spread decays geometrically to 0, so all parts converge together.

Statements about the model (fixed weights, synchronous updates, no noise, no delay).
-/

namespace OWRV.Consensus
open Finset Filter Topology

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def Stoch (W : ι → ι → ℝ) : Prop := (∀ i j, 0 ≤ W i j) ∧ ∀ i, ∑ j, W i j = 1

noncomputable def step (W : ι → ι → ℝ) (x : ι → ℝ) : ι → ℝ := fun i => ∑ j, W i j * x j
noncomputable def hi (x : ι → ℝ) : ℝ := univ.sup' univ_nonempty x
noncomputable def lo (x : ι → ℝ) : ℝ := univ.inf' univ_nonempty x
noncomputable def spread (x : ι → ℝ) : ℝ := hi x - lo x

lemma le_hi (x : ι → ℝ) (j : ι) : x j ≤ hi x := le_sup' x (mem_univ j)
lemma lo_le (x : ι → ℝ) (j : ι) : lo x ≤ x j := inf'_le x (mem_univ j)
lemma spread_nonneg (x : ι → ℝ) : 0 ≤ spread x := by
  have := (lo_le x (Classical.arbitrary ι)).trans (le_hi x _); unfold spread; linarith

variable {W : ι → ι → ℝ}

lemma sum_gap_hi (hW : Stoch W) (x : ι → ℝ) (i : ι) :
    ∑ j, W i j * (hi x - x j) = hi x - step W x i := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hW.2 i, one_mul, step]

lemma sum_gap_lo (hW : Stoch W) (x : ι → ℝ) (i : ι) :
    ∑ j, W i j * (x j - lo x) = step W x i - lo x := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hW.2 i, one_mul, step]

theorem step_le_hi (hW : Stoch W) (x : ι → ℝ) (i : ι) : step W x i ≤ hi x := by
  have := Finset.sum_nonneg (s := univ) fun j (_ : j ∈ univ) =>
    mul_nonneg (hW.1 i j) (sub_nonneg.2 (le_hi x j))
  rw [sum_gap_hi hW] at this; linarith

theorem lo_le_step (hW : Stoch W) (x : ι → ℝ) (i : ι) : lo x ≤ step W x i := by
  have := Finset.sum_nonneg (s := univ) fun j (_ : j ∈ univ) =>
    mul_nonneg (hW.1 i j) (sub_nonneg.2 (lo_le x j))
  rw [sum_gap_lo hW] at this; linarith

theorem hi_step_le (hW : Stoch W) (x : ι → ℝ) : hi (step W x) ≤ hi x :=
  sup'_le _ _ fun i _ => step_le_hi hW x i

theorem lo_le_lo_step (hW : Stoch W) (x : ι → ℝ) : lo x ≤ lo (step W x) :=
  le_inf' _ _ fun i _ => lo_le_step hW x i

theorem step_le_mix (hW : Stoch W) {δ : ℝ} (hδ : ∀ i j, δ ≤ W i j) (x : ι → ℝ) (i : ι) :
    step W x i ≤ δ * lo x + (1 - δ) * hi x := by
  obtain ⟨jm, -, hjm⟩ := exists_mem_eq_inf' (univ_nonempty (α := ι)) x
  have hs := Finset.single_le_sum (s := univ) (f := fun j => W i j * (hi x - x j))
    (fun j _ => mul_nonneg (hW.1 i j) (sub_nonneg.2 (le_hi x j))) (mem_univ jm)
  have hjm' : lo x = x jm := hjm
  rw [sum_gap_hi hW, ← hjm'] at hs
  have : δ * (hi x - lo x) ≤ W i jm * (hi x - lo x) :=
    mul_le_mul_of_nonneg_right (hδ i jm) (sub_nonneg.2 ((lo_le x jm).trans (le_hi x jm)))
  nlinarith [this, hs]

theorem mix_le_step (hW : Stoch W) {δ : ℝ} (hδ : ∀ i j, δ ≤ W i j) (x : ι → ℝ) (i : ι) :
    δ * hi x + (1 - δ) * lo x ≤ step W x i := by
  obtain ⟨jM, -, hjM⟩ := exists_mem_eq_sup' (univ_nonempty (α := ι)) x
  have hs := Finset.single_le_sum (s := univ) (f := fun j => W i j * (x j - lo x))
    (fun j _ => mul_nonneg (hW.1 i j) (sub_nonneg.2 (lo_le x j))) (mem_univ jM)
  have hjM' : hi x = x jM := hjM
  rw [sum_gap_lo hW, ← hjM'] at hs
  have : δ * (hi x - lo x) ≤ W i jM * (hi x - lo x) :=
    mul_le_mul_of_nonneg_right (hδ i jM) (sub_nonneg.2 ((lo_le x jM).trans (le_hi x jM)))
  nlinarith [this, hs]

/-- One step shrinks the spread by `1 - 2δ`. -/
theorem spread_step (hW : Stoch W) {δ : ℝ} (hδ : ∀ i j, δ ≤ W i j) (x : ι → ℝ) :
    spread (step W x) ≤ (1 - 2 * δ) * spread x := by
  have h1 : hi (step W x) ≤ δ * lo x + (1 - δ) * hi x := sup'_le _ _ fun i _ => step_le_mix hW hδ x i
  have h2 : δ * hi x + (1 - δ) * lo x ≤ lo (step W x) := le_inf' _ _ fun i _ => mix_le_step hW hδ x i
  unfold spread; nlinarith

theorem spread_iter (hW : Stoch W) {δ : ℝ} (hδ : ∀ i j, δ ≤ W i j) (h2 : 2 * δ ≤ 1) (x : ι → ℝ)
    (t : ℕ) : spread ((step W)^[t] x) ≤ (1 - 2 * δ) ^ t * spread x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    calc spread (step W ((step W)^[t] x)) ≤ (1 - 2 * δ) * spread ((step W)^[t] x) := spread_step hW hδ _
      _ ≤ (1 - 2 * δ) * ((1 - 2 * δ) ^ t * spread x) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = _ := by ring

/-- **Consensus:** with all weights at least `δ > 0`, every part converges to the same value
(the spread goes to 0). -/
theorem consensus (hW : Stoch W) {δ : ℝ} (hδ0 : 0 < δ) (hδ : ∀ i j, δ ≤ W i j) (h2 : 2 * δ ≤ 1)
    (x : ι → ℝ) : Tendsto (fun t => spread ((step W)^[t] x)) atTop (𝓝 0) := by
  have hg : Tendsto (fun t : ℕ => (1 - 2 * δ) ^ t * spread x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const (spread x)
  exact squeeze_zero (fun t => spread_nonneg _) (fun t => spread_iter hW hδ h2 x t) hg

end OWRV.Consensus
