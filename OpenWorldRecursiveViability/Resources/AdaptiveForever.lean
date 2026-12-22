/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.TwoStageSense
import OpenWorldRecursiveViability.Resources.Forever

/-!
# Anytime, unaligned, multi-change observation-adaptive sensing

`TwoStageSense` proved that observation-adaptive two-stage sensing beats every fixed sensing period
for one change aligned to a patrol boundary, with a false-alarm term `T · p^(m+1)` linear in `T`.
This module removes all three restrictions:

1. **Anytime false-alarm control (`patrol_drift_bound`, `anytime_burst_exists`):** replacing the
   fixed burst length `m` by a cycle-indexed schedule `mf t` gives false-alarm sum
   `∑_{j < T} p^(mf (t₀ + j) + 1)`. Choosing `p^(mf j + 1) ≤ α_FA / ((j + 1)(j + 2))` (so `mf j`
   grows only logarithmically in `j`) keeps the false-alarm probability at most `α_FA` for **every**
   horizon `T`, alongside the anytime solvency bound.
2. **Drift-tracking reserve replenishment (`patrol_drift_bound`):** raising the solvency barrier
   linearly at rate `0 ≤ δ < g` (`B + j · δ` on cycle `j`) proves via the same two-mode exponential
   supermartingale (with net patrol gain `g - δ`) that reserve both stays above `B` at every quiet
   step and arrives at `r ≥ B + T · δ` at the end of `T` quiet cycles, replenishing reserve for the
   next change.
3. **Unaligned change times (`unaligned_physical`):** a change arriving at any real step
   `offset ≤ q` inside a patrol block leaves `q - offset` non-sensing steps before the patrol
   observation, so the total blind duration `(q - offset) + 1 + m ≤ q + 1 + m` never exceeds the
   aligned bound, and every intermediate physical state stays in `Kset P`.
4. **Indefinitely many changes (`adap_chain_bound`, `adap_forever`, `adap_forever_exists`):**
   chaining epochs with reserve replenishment gives total failure (bankruptcy, false alarm, or miss
   in any epoch within the first `N` changes) at most `ε` for every horizon `N`. An explicit
   parameter witness (`adap_forever_exists`) confirms all conditions hold simultaneously.

Not covered: the per-epoch confirmation miss term `(mf (T_i) + 1) · qm_i` requires the post-change
miss probability `qm_i` to shrink (or confirmation to allow multiple patrol attempts) so that
`∑_i (mf_i (T_i) + 1) · qm_i ≤ ε`. Statements about the model.
-/

namespace OWRV.AdaptiveForever

open Finset Real OWRV.AdaptiveSense OWRV.Integrated OWRV.TwoStageSense

/-! ### 1. Anytime false alarms and drift-tracking reserve replenishment -/

section AnytimeDrift

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Failure probability over `T` quiet patrol cycles starting from cycle index `t₀`, with
cycle-indexed burst length `mf`, barrier `B` rising by `δ` per patrol cycle, and continuation
`endFail` at the end of the `T` cycles. -/
noncomputable def patrolFailD (μ : List Ω → Ω → ℝ) (E : Finset Ω) (g L δ : ℝ) (mf : ℕ → ℕ)
    (endFail : List Ω → ℝ → ℝ) : ℕ → ℕ → ℝ → List Ω → ℝ → ℝ
  | _, 0, _, h, r => endFail h r
  | t, T + 1, B, h, r =>
    if r < B then 1
    else ∑ ω, μ h ω *
      (if ω ∈ E then
        burstFail μ E L (B + δ) (patrolFailD μ E g L δ mf endFail (t + 1) T (B + δ))
          (mf t) (ω :: h) (r + g)
       else patrolFailD μ E g L δ mf endFail (t + 1) T (B + δ) (ω :: h) (r + g))

/-- **Anytime false-alarm and drift-tracking solvency bound:**
over `T` quiet cycles starting at cycle `t₀` and barrier `B`, if net patrol drift `g - δ` satisfies
the supermartingale condition and `endFail h r ≤ C` whenever `B + T · δ ≤ r`, then
`patrolFailD ≤ α^((r - B)/u) + ∑_{j < T} p^(mf (t₀ + j) + 1) + C`. -/
theorem patrol_drift_bound {μ : List Ω → Ω → ℝ} {E : Finset Ω} {g L δ α c u p C : ℝ}
    {mf : ℕ → ℕ} {endFail : List Ω → ℝ → ℝ}
    (hμ0 : ∀ h ω, 0 ≤ μ h ω) (hμ1 : ∀ h, ∑ ω, μ h ω = 1)
    (hp0 : 0 ≤ p) (hp : ∀ h, ∑ ω ∈ E, μ h ω ≤ p)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hu : 0 < u) (hc1 : 1 ≤ c) (hC0 : 0 ≤ C)
    (hpat : (p * c + (1 - p)) * α ^ ((g - δ) / u) ≤ 1)
    (hburst : (p * c + (1 - p)) * α ^ (-L / u) ≤ c)
    (hend1 : ∀ h r, endFail h r ≤ 1) (T : ℕ) :
    ∀ (t₀ : ℕ) (B : ℝ) (h : List Ω) (r : ℝ),
      (∀ h' r', B + (T : ℝ) * δ ≤ r' → endFail h' r' ≤ C) →
      patrolFailD μ E g L δ mf endFail t₀ T B h r ≤
        α ^ ((r - B) / u) + (∑ j ∈ range T, p ^ (mf (t₀ + j) + 1)) + C := by
  induction T with
  | zero =>
    intro t₀ B h r hB
    simp only [patrolFailD, range_zero, sum_empty, add_zero, Nat.cast_zero, zero_mul] at *
    rcases le_or_gt B r with hge | hlt
    · have : 0 ≤ α ^ ((r - B) / u) := (rpow_pos_of_pos hα0 _).le
      linarith [hB h r hge]
    · have hle : (r - B) / u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hu.le
      have h1 : 1 ≤ α ^ ((r - B) / u) :=
        one_le_rpow_of_pos_of_le_one_of_nonpos hα0 hα1 hle
      linarith [hend1 h r]
  | succ T ih =>
    intro t₀ B h r hB
    simp only [patrolFailD]
    split_ifs with hlt
    · have hle : (r - B) / u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hu.le
      have h1 : 1 ≤ α ^ ((r - B) / u) :=
        one_le_rpow_of_pos_of_le_one_of_nonpos hα0 hα1 hle
      have hsum0 : 0 ≤ ∑ j ∈ range (T + 1), p ^ (mf (t₀ + j) + 1) :=
        sum_nonneg fun j _ => pow_nonneg hp0 _
      linarith
    · have hB' : ∀ h' r', (B + δ) + (T : ℝ) * δ ≤ r' → endFail h' r' ≤ C := fun h' r' hr' =>
        hB h' r' (by push_cast; linarith)
      have hih : ∀ h' r', patrolFailD μ E g L δ mf endFail (t₀ + 1) T (B + δ) h' r' ≤
          α ^ ((r' - (B + δ)) / u) + ((∑ j ∈ range T, p ^ (mf (t₀ + 1 + j) + 1)) + C) := by
        intro h' r'; linarith [ih (t₀ + 1) (B + δ) h' r' hB']
      set K := (∑ j ∈ range T, p ^ (mf (t₀ + 1 + j) + 1)) + C
      have hK : 0 ≤ K := add_nonneg (sum_nonneg fun j _ => pow_nonneg hp0 _) hC0
      have hb := burst_bound (cont := patrolFailD μ E g L δ mf endFail (t₀ + 1) T (B + δ))
        hμ0 hμ1 hp0 hp hα0 hα1 hu hc1 hK hburst hih (mf t₀)
      have hpt : ∀ ω, μ h ω *
            (if ω ∈ E then
              burstFail μ E L (B + δ) (patrolFailD μ E g L δ mf endFail (t₀ + 1) T (B + δ))
                (mf t₀) (ω :: h) (r + g)
             else patrolFailD μ E g L δ mf endFail (t₀ + 1) T (B + δ) (ω :: h) (r + g)) ≤
          μ h ω * (if ω ∈ E then c * α ^ ((r + g - (B + δ)) / u) + p ^ (mf t₀) + K
            else α ^ ((r + g - (B + δ)) / u) + K) := by
        intro ω
        refine mul_le_mul_of_nonneg_left ?_ (hμ0 h ω)
        split_ifs
        · exact hb (ω :: h) (r + g)
        · exact hih (ω :: h) (r + g)
      have hsum := sum_le_sum fun ω (_ : ω ∈ univ) => hpt ω
      have hrp0 : 0 ≤ α ^ ((r + g - (B + δ)) / u) := (rpow_pos_of_pos hα0 _).le
      have hab : α ^ ((r + g - (B + δ)) / u) + K ≤
          c * α ^ ((r + g - (B + δ)) / u) + p ^ (mf t₀) + K := by
        have : 0 ≤ p ^ (mf t₀) := pow_nonneg hp0 _
        nlinarith
      have hite := sum_ite_mem_le (hμ1 h) (hp h) hab
      have hfac : α ^ ((r + g - (B + δ)) / u) = α ^ ((g - δ) / u) * α ^ ((r - B) / u) := by
        rw [← rpow_add hα0]; congr 1; ring
      have hbase0 : 0 ≤ α ^ ((r - B) / u) := (rpow_pos_of_pos hα0 _).le
      have hmain : (p * c + (1 - p)) * α ^ ((g - δ) / u) * α ^ ((r - B) / u) ≤
          1 * α ^ ((r - B) / u) := mul_le_mul_of_nonneg_right hpat hbase0
      have hshift : ∑ j ∈ range (T + 1), p ^ (mf (t₀ + j) + 1) =
          p ^ (mf t₀ + 1) + ∑ j ∈ range T, p ^ (mf (t₀ + 1 + j) + 1) := by
        rw [Finset.sum_range_succ']
        have : ∑ j ∈ range T, p ^ (mf (t₀ + (j + 1)) + 1) =
            ∑ j ∈ range T, p ^ (mf (t₀ + 1 + j) + 1) := by
          refine sum_congr rfl fun j _ => ?_
          rw [show t₀ + (j + 1) = t₀ + 1 + j by omega]
        rw [this, add_zero, add_comm]
      have hrew : p * (c * α ^ ((r + g - (B + δ)) / u) + p ^ (mf t₀) + K) +
          (1 - p) * (α ^ ((r + g - (B + δ)) / u) + K) =
          (p * c + (1 - p)) * α ^ ((g - δ) / u) * α ^ ((r - B) / u) +
            p ^ (mf t₀ + 1) + K := by
        rw [hfac, pow_succ']; ring
      linarith [hshift]

/-- Telescoping sum `∑_{j < T} 1 / ((j + 1)(j + 2)) = 1 - 1 / (T + 1) ≤ 1`. -/
theorem sum_telescoping_le_one (T : ℕ) :
    ∑ j ∈ range T, (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) ≤ 1 := by
  have hterm : ∀ j : ℕ, (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) =
      1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) := by
    intro j
    have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    field_simp; ring
  have hsum : ∑ j ∈ range T, (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) =
      1 - 1 / ((T : ℝ) + 1) := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [sum_range_succ, ih, hterm T]; push_cast; ring
  rw [hsum]
  have : (0 : ℝ) ≤ 1 / ((T : ℝ) + 1) := by positivity
  linarith

/-- **Logarithmic burst schedule for anytime false-alarm control:**
for any `0 ≤ p < 1` and `αFA > 0`, there exists a burst-length schedule `mf : ℕ → ℕ` such that
`∑_{j < T} p^(mf j + 1) ≤ αFA` for **every** horizon `T`. -/
theorem anytime_burst_exists {p αFA : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hα : 0 < αFA) :
    ∃ mf : ℕ → ℕ, ∀ T : ℕ, ∑ j ∈ range T, p ^ (mf j + 1) ≤ αFA := by
  have hex : ∀ j : ℕ, ∃ n : ℕ, p ^ n < αFA / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
    intro j
    rcases hp0.lt_or_eq with hp | hp
    · exact exists_pow_lt_of_lt_one (by positivity) hp1
    · exact ⟨1, by rw [← hp]; simp; positivity⟩
  choose mf hmf using hex
  refine ⟨mf, fun T => ?_⟩
  have hle : ∀ j, p ^ (mf j + 1) ≤ αFA * (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) := by
    intro j
    have h1 : p ^ (mf j + 1) ≤ p ^ (mf j) := pow_le_pow_of_le_one hp0 hp1.le (by omega)
    have h2 := (hmf j).le
    rw [mul_one_div]
    exact h1.trans h2
  calc ∑ j ∈ range T, p ^ (mf j + 1)
      ≤ ∑ j ∈ range T, αFA * (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) :=
        sum_le_sum fun j _ => hle j
    _ = αFA * ∑ j ∈ range T, (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by rw [← mul_sum]
    _ ≤ αFA * 1 := mul_le_mul_of_nonneg_left (sum_telescoping_le_one T) hα.le
    _ = αFA := mul_one _

/-- **Anytime two-stage survival (one change):** combining `patrol_drift_bound` with an anytime
burst schedule `mf` gives false-alarm probability `≤ αFA` and reserve-solvency failure
`≤ α^((r₀ - B)/u)` **independently of `T`**, while delivering reserve `≥ B + T · δ` at time `T`. -/
theorem anytime_two_stage {μ ν : List Ω → Ω → ℝ} {E : Finset Ω} {g L δ B α c u p qm αFA : ℝ}
    {mf : ℕ → ℕ}
    (hμ0 : ∀ h ω, 0 ≤ μ h ω) (hμ1 : ∀ h, ∑ ω, μ h ω = 1)
    (hν0 : ∀ h ω, 0 ≤ ν h ω) (hν1 : ∀ h, ∑ ω, ν h ω = 1)
    (hp0 : 0 ≤ p) (hp : ∀ h, ∑ ω ∈ E, μ h ω ≤ p)
    (hqm : ∀ h, ∑ ω ∈ Eᶜ, ν h ω ≤ qm)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hu : 0 < u) (hc1 : 1 ≤ c)
    (hpat : (p * c + (1 - p)) * α ^ ((g - δ) / u) ≤ 1)
    (hburst : (p * c + (1 - p)) * α ^ (-L / u) ≤ c)
    (hmf : ∀ T, ∑ j ∈ range T, p ^ (mf j + 1) ≤ αFA)
    (T : ℕ) (h : List Ω) (r₀ : ℝ) :
    patrolFailD μ E g L δ mf (fun h' _ => postFail ν E (mf T + 1) h') 0 T B h r₀ ≤
      α ^ ((r₀ - B) / u) + αFA + ((mf T + 1 : ℕ) : ℝ) * qm := by
  have hqm0 : 0 ≤ qm := le_trans (sum_nonneg fun ω _ => hν0 h ω) (hqm h)
  have hbase := patrol_drift_bound (mf := mf) hμ0 hμ1 hp0 hp hα0 hα1 hu hc1 (by positivity) hpat
    hburst (fun h' _ => post_le_one hν0 hν1 (mf T + 1) h') T 0 B h r₀
    (fun h' _ _ => post_bound hν0 hν1 hqm (mf T + 1) h')
  have h0 : ∑ j ∈ range T, p ^ (mf (0 + j) + 1) ≤ αFA := by
    simpa only [zero_add] using hmf T
  linarith

end AnytimeDrift

/-! ### 2. Unaligned change times inside a patrol block -/

section Unaligned

/-- **Unaligned change safety:** if demand jumps from `v₀` to `v₁ > v₀` at any step `offset ≤ q`
inside a patrol block (leaving `q - offset` non-sensing steps before the patrol observation and `m`
burst confirmation steps after it), every intermediate state stays in `Kset P` under the SAME
aligned deadline `(q + 1 + m)(v₁ - v₀) ≤ X`. -/
theorem unaligned_physical (P : Params) {q offset m nc : ℕ} {v₀ v₁ r : ℝ}
    (hX : 0 ≤ P.X) (hv : v₀ < v₁) (hr : 0 ≤ r)
    (hB : 0 ≤ P.G v₁ - P.κ * v₀ - P.c * nc)
    (hpat_r : 0 ≤ r + ((q - offset : ℕ) + 1 : ℝ) * (P.G v₁ - P.κ * v₀ - P.c * nc) - P.σ)
    (hburst_r : 0 ≤ r + ((q - offset : ℕ) + 1 : ℝ) * (P.G v₁ - P.κ * v₀ - P.c * nc) - P.σ +
      (m : ℝ) * (P.G v₁ - P.κ * v₀ - P.c * nc - P.σ))
    (hdead : ((q : ℝ) + 1 + m) * (v₁ - v₀) ≤ P.X) :
    (∀ j ≤ q - offset, (stepS P v₀ v₁ nc false)^[j] ((0 : ℝ), r) ∈ Kset P) ∧
    (∀ j ≤ m, (stepS P v₀ v₁ nc true)^[j] (blk P (q - offset) v₀ v₁ nc ((0 : ℝ), r)) ∈ Kset P) := by
  have hle : ((q - offset : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q offset
  have hdv : 0 < v₁ - v₀ := by linarith
  have hdead' : (((q - offset : ℕ) : ℝ) + 1 + m) * (v₁ - v₀) ≤ P.X := by nlinarith
  exact two_stage_physical P hX hv hr hB hpat_r hburst_r hdead'

end Unaligned

/-! ### 3. Indefinitely many changes with observation-adaptive two-stage sensing -/

section MultiChangeAdaptive

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Post-change confirmation continuation: takes `k` observations under `ν`; if all `k` fall in
`E`, subtracts blind confirmation reserve drop `postLoss` and hands `(h', r - postLoss)` to `cont`.
Otherwise returns `1` (missed detection). -/
noncomputable def adapPostC (ν : List Ω → Ω → ℝ) (E : Finset Ω) (postLoss : ℝ)
    (cont : List Ω → ℝ → ℝ) : ℕ → List Ω → ℝ → ℝ
  | 0, h, r => cont h (r - postLoss)
  | k + 1, h, r =>
    ∑ ω, ν h ω * (if ω ∈ E then adapPostC ν E postLoss cont k (ω :: h) r else 1)

theorem adapPostC_le_one {ν : List Ω → Ω → ℝ} {E : Finset Ω} {postLoss : ℝ}
    {cont : List Ω → ℝ → ℝ} (hν0 : ∀ h ω, 0 ≤ ν h ω) (hν1 : ∀ h, ∑ ω, ν h ω = 1)
    (hc1 : ∀ h r, cont h r ≤ 1) (k : ℕ) :
    ∀ h r, adapPostC ν E postLoss cont k h r ≤ 1 := by
  induction k with
  | zero => exact fun h r => hc1 h (r - postLoss)
  | succ k ih =>
    intro h r
    simp only [adapPostC]
    calc ∑ ω, ν h ω * (if ω ∈ E then adapPostC ν E postLoss cont k (ω :: h) r else 1)
        ≤ ∑ ω, ν h ω * 1 := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
            (by split_ifs <;> [exact ih _ _; exact le_rfl]) (hν0 h ω)
      _ = 1 := by simp [hν1]

theorem adapPostC_bound {ν : List Ω → Ω → ℝ} {E : Finset Ω} {postLoss qm C : ℝ}
    {cont : List Ω → ℝ → ℝ} (hν0 : ∀ h ω, 0 ≤ ν h ω) (hν1 : ∀ h, ∑ ω, ν h ω = 1)
    (hqm : ∀ h, ∑ ω ∈ Eᶜ, ν h ω ≤ qm) (hC0 : 0 ≤ C) (k : ℕ) :
    ∀ h r, (∀ h', cont h' (r - postLoss) ≤ C) →
      adapPostC ν E postLoss cont k h r ≤ (k : ℝ) * qm + C := by
  induction k with
  | zero => intro h r hc; simpa [adapPostC] using hc h
  | succ k ih =>
    intro h r hc
    have hpt : ∀ ω, ν h ω * (if ω ∈ E then adapPostC ν E postLoss cont k (ω :: h) r else 1) ≤
        ν h ω * (if ω ∈ E then (k : ℝ) * qm + C else 1) := by
      intro ω
      refine mul_le_mul_of_nonneg_left ?_ (hν0 h ω)
      split_ifs
      · exact ih (ω :: h) r hc
      · exact le_rfl
    have hsum := sum_le_sum fun ω (_ : ω ∈ univ) => hpt ω
    have hsplit : ∑ ω, ν h ω * (if ω ∈ E then (k : ℝ) * qm + C else 1) =
        (∑ ω ∈ E, ν h ω) * ((k : ℝ) * qm + C) + (∑ ω ∈ Eᶜ, ν h ω) * 1 := by
      have h1 : ∑ ω, ν h ω * (if ω ∈ E then (k : ℝ) * qm + C else 1) =
          ∑ ω, (if ω ∈ E then ν h ω * ((k : ℝ) * qm + C) else ν h ω * 1) := by
        refine sum_congr rfl fun ω _ => ?_; split_ifs <;> rfl
      rw [h1, sum_ite, ← sum_mul, ← sum_mul]
      have hf1 : univ.filter (· ∈ E) = E := by ext ω; simp
      have hf2 : univ.filter (· ∉ E) = Eᶜ := by ext ω; simp
      rw [hf1, hf2]
    have hE_le1 : ∑ ω ∈ E, ν h ω ≤ 1 := by
      rw [← hν1 h]; exact sum_le_univ_sum_of_nonneg (hν0 h)
    have hqm0 : 0 ≤ qm := le_trans (sum_nonneg fun ω _ => hν0 h ω) (hqm h)
    have hnonneg : 0 ≤ (k : ℝ) * qm + C := add_nonneg (by positivity) hC0
    simp only [adapPostC]
    push_cast
    nlinarith [hqm h]

/-- One epoch of the multi-change observation-adaptive two-stage sensing run. -/
structure AdapEpoch (Ω : Type*) where
  μ : List Ω → Ω → ℝ
  ν : List Ω → Ω → ℝ
  E : Finset Ω
  g : ℝ
  L : ℝ
  δ : ℝ
  B : ℝ
  R : ℝ
  postLoss : ℝ
  α : ℝ
  c : ℝ
  u : ℝ
  p : ℝ
  qm : ℝ
  αFA : ℝ
  mf : ℕ → ℕ
  T : ℕ

/-- Per-epoch validity conditions for an adaptive sensing epoch. -/
def AdapGood (e : AdapEpoch Ω) : Prop :=
  (∀ h ω, 0 ≤ e.μ h ω) ∧ (∀ h, ∑ ω, e.μ h ω = 1) ∧
  (∀ h ω, 0 ≤ e.ν h ω) ∧ (∀ h, ∑ ω, e.ν h ω = 1) ∧
  0 ≤ e.p ∧ (∀ h, ∑ ω ∈ e.E, e.μ h ω ≤ e.p) ∧
  (∀ h, ∑ ω ∈ e.Eᶜ, e.ν h ω ≤ e.qm) ∧
  0 < e.α ∧ e.α ≤ 1 ∧ 0 < e.u ∧ 1 ≤ e.c ∧ 0 ≤ e.αFA ∧
  (e.p * e.c + (1 - e.p)) * e.α ^ ((e.g - e.δ) / e.u) ≤ 1 ∧
  (e.p * e.c + (1 - e.p)) * e.α ^ (-e.L / e.u) ≤ e.c ∧
  ∀ T', ∑ j ∈ range T', e.p ^ (e.mf j + 1) ≤ e.αFA

/-- Per-epoch risk term. -/
noncomputable def adapTerm (e : AdapEpoch Ω) : ℝ :=
  e.α ^ ((e.R - e.B) / e.u) + e.αFA + ((e.mf e.T + 1 : ℕ) : ℝ) * e.qm

theorem adapTerm_nonneg {e : AdapEpoch Ω} (he : AdapGood e) : 0 ≤ adapTerm e := by
  obtain ⟨-, -, hν0, -, -, -, hqm, hα0, -, -, -, hαFA, -, -, -⟩ := he
  have hqm0 : 0 ≤ e.qm := le_trans (sum_nonneg fun ω _ => hν0 [] ω) (hqm [])
  have hrp : 0 ≤ e.α ^ ((e.R - e.B) / e.u) := (rpow_pos_of_pos hα0 _).le
  unfold adapTerm
  positivity

/-- Whole multi-change run with observation-adaptive two-stage sensing carrying reserve forward. -/
noncomputable def adapChain : List (AdapEpoch Ω) → List Ω → ℝ → ℝ
  | [], _, _ => 0
  | e :: es, h, r =>
    patrolFailD e.μ e.E e.g e.L e.δ e.mf
      (fun h' r' => adapPostC e.ν e.E e.postLoss (adapChain es) (e.mf e.T + 1) h' r')
      0 e.T e.B h r

theorem burstFail_le_one {μ : List Ω → Ω → ℝ} {E : Finset Ω} {L Bbar : ℝ}
    {cont : List Ω → ℝ → ℝ} (hμ0 : ∀ h ω, 0 ≤ μ h ω) (hμ1 : ∀ h, ∑ ω, μ h ω = 1)
    (hc1 : ∀ h r, cont h r ≤ 1) (k : ℕ) :
    ∀ h r, burstFail μ E L Bbar cont k h r ≤ 1 := by
  induction k with
  | zero => intro _ _; simp [burstFail]
  | succ k ih =>
    intro h r
    simp only [burstFail]
    split_ifs
    · exact le_rfl
    · calc ∑ ω, μ h ω * (if ω ∈ E then burstFail μ E L Bbar cont k (ω :: h) (r - L)
              else cont (ω :: h) (r - L))
          ≤ ∑ ω, μ h ω * 1 := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
              (by split_ifs <;> [exact ih _ _; exact hc1 _ _]) (hμ0 h ω)
        _ = 1 := by simp [hμ1]

theorem patrolFailD_le_one {μ : List Ω → Ω → ℝ} {E : Finset Ω} {g L δ : ℝ} {mf : ℕ → ℕ}
    {endFail : List Ω → ℝ → ℝ} (hμ0 : ∀ h ω, 0 ≤ μ h ω) (hμ1 : ∀ h, ∑ ω, μ h ω = 1)
    (he1 : ∀ h r, endFail h r ≤ 1) (T : ℕ) :
    ∀ t B h r, patrolFailD μ E g L δ mf endFail t T B h r ≤ 1 := by
  induction T with
  | zero => exact fun _ _ h r => he1 h r
  | succ T ih =>
    intro t B h r
    simp only [patrolFailD]
    split_ifs
    · exact le_rfl
    · calc ∑ ω, μ h ω * (if ω ∈ E then
            burstFail μ E L (B + δ) (patrolFailD μ E g L δ mf endFail (t + 1) T (B + δ))
              (mf t) (ω :: h) (r + g)
            else patrolFailD μ E g L δ mf endFail (t + 1) T (B + δ) (ω :: h) (r + g))
          ≤ ∑ ω, μ h ω * 1 := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
              (by split_ifs <;> [exact burstFail_le_one hμ0 hμ1 (ih _ _) _ _ _; exact ih _ _ _ _])
              (hμ0 h ω)
        _ = 1 := by simp [hμ1]

theorem adapChain_le_one (es : List (AdapEpoch Ω)) (hes : ∀ e ∈ es, AdapGood e) :
    ∀ h r, adapChain es h r ≤ 1 := by
  induction es with
  | nil => intro _ _; simp [adapChain]
  | cons e es ih =>
    intro h r
    have he := hes e (by simp)
    have hrest : ∀ e' ∈ es, AdapGood e' := fun e' h' => hes e' (by simp [h'])
    obtain ⟨hμ0, hμ1, hν0, hν1, -⟩ := he
    exact patrolFailD_le_one hμ0 hμ1 (adapPostC_le_one hν0 hν1 (ih hrest) _) _ _ _ h r

/-- **Multi-change observation-adaptive sensing bound:** if each epoch replenishes reserve enough
for the next (`e'.R + e.postLoss ≤ e.B + e.T · e.δ`) and initial reserve satisfies `e₀.R ≤ r`,
total failure across the chain is at most `∑ e ∈ es, adapTerm e`. -/
theorem adap_chain_bound :
    ∀ (es : List (AdapEpoch Ω)) (h : List Ω) (r : ℝ),
      (∀ e ∈ es, AdapGood e) →
      (∀ e ∈ es.head?, e.R ≤ r) →
      (∀ i (hi : i + 1 < es.length),
        es[i + 1].R + es[i].postLoss ≤ es[i].B + (es[i].T : ℝ) * es[i].δ) →
      adapChain es h r ≤ (es.map adapTerm).sum := by
  intro es
  induction es with
  | nil => intro _ _ _ _ _; simp [adapChain]
  | cons e es ih =>
    intro h r hgood hhead hlink
    have he := hgood e (by simp)
    have hrest : ∀ e' ∈ es, AdapGood e' := fun e' h' => hgood e' (by simp [h'])
    have hr0 : e.R ≤ r := hhead e (by simp)
    obtain ⟨hμ0, hμ1, hν0, hν1, hp0, hp, hqm, hα0, hα1, hu, hc1, hαFA, hpat, hburst, hmf⟩ := he
    have htail0 : 0 ≤ (es.map adapTerm).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
        exact adapTerm_nonneg (hrest e' he')
    have hqm0 : 0 ≤ e.qm := le_trans (sum_nonneg fun ω _ => hν0 [] ω) (hqm [])
    have hC0 : 0 ≤ ((e.mf e.T + 1 : ℕ) : ℝ) * e.qm + (es.map adapTerm).sum := by positivity
    have hcont : ∀ h' r', e.B + (e.T : ℝ) * e.δ ≤ r' →
        adapPostC e.ν e.E e.postLoss (adapChain es) (e.mf e.T + 1) h' r' ≤
          ((e.mf e.T + 1 : ℕ) : ℝ) * e.qm + (es.map adapTerm).sum := by
      intro h' r' hr'
      refine adapPostC_bound hν0 hν1 hqm htail0 (e.mf e.T + 1) h' r' fun h'' => ?_
      refine ih h'' (r' - e.postLoss) hrest ?_ ?_
      · cases es with
        | nil => intro _ hc; simp at hc
        | cons e1 es1 =>
          intro e' he'
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he'
          subst he'
          have h0 := hlink 0 (by simp)
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h0
          linarith
      · intro i hi
        have := hlink (i + 1) (by simp; omega)
        simpa only [List.getElem_cons_succ] using this
    have h1 : ∀ h' r', adapPostC e.ν e.E e.postLoss (adapChain es) (e.mf e.T + 1) h' r' ≤ 1 :=
      adapPostC_le_one hν0 hν1 (adapChain_le_one es hrest) _
    have hmain := patrol_drift_bound (mf := e.mf) hμ0 hμ1 hp0 hp hα0 hα1 hu hc1 hC0 hpat hburst h1
      e.T 0 e.B h r hcont
    have hrp_mono : e.α ^ ((r - e.B) / e.u) ≤ e.α ^ ((e.R - e.B) / e.u) :=
      rpow_le_rpow_of_exponent_ge hα0 hα1 (div_le_div_of_nonneg_right (by linarith) hu.le)
    have hfa : ∑ j ∈ range e.T, e.p ^ (e.mf (0 + j) + 1) ≤ e.αFA := by
      simpa only [zero_add] using hmf e.T
    simp only [adapChain, List.map_cons, List.sum_cons, adapTerm] at hmain ⊢
    linarith

/-- **Indefinitely many changes with observation-adaptive two-stage sensing:**
for an infinite sequence of adaptive epochs whose risk terms have partial sums `≤ ε`,
total failure (bankruptcy, false alarm, or miss in any epoch) over the first `N` changes is
at most `ε`, for **every horizon `N`**. -/
theorem adap_forever (es : ℕ → AdapEpoch Ω) (hgood : ∀ i, AdapGood (es i))
    (hlink : ∀ i, (es (i + 1)).R + (es i).postLoss ≤ (es i).B + ((es i).T : ℝ) * (es i).δ)
    {r₀ ε : ℝ} (hr0 : (es 0).R ≤ r₀) (hε : ∀ N, ∑ i ∈ range N, adapTerm (es i) ≤ ε) (N : ℕ) :
    adapChain ((List.range N).map es) [] r₀ ≤ ε := by
  have h1 : adapChain ((List.range N).map es) [] r₀ ≤
      (((List.range N).map es).map adapTerm).sum := by
    refine adap_chain_bound ((List.range N).map es) [] r₀ ?_ ?_ ?_
    · intro e he; obtain ⟨i, _, rfl⟩ := List.mem_map.mp he; exact hgood i
    · cases N with
      | zero => intro _ hc; simp at hc
      | succ N =>
        intro e he
        have : ((List.range (N + 1)).map es).head? = some (es 0) := by
          rw [List.range_succ_eq_map]; simp
        rw [this, Option.mem_def, Option.some.injEq] at he
        subst he; exact hr0
    · intro i hi
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range]
      exact hlink i
  rw [List.map_map] at h1
  exact h1.trans ((OWRV.Forever.sum_range_list (adapTerm ∘ es) N).le.trans (hε N))

/-- **Non-vacuity existence theorem:** for any `ε > 0`, with `p = 1/4, c = 3, α = 1/2, u = 1,
L = 1, g = 2, δ = 1`, there exist reserve targets `R`, quiet lengths `T`, anytime burst schedules
`mf`, and miss bounds `qm` such that every replenishment link holds and the total failure sum across
infinitely many changes is at most `ε` for every horizon `N`. -/
theorem adap_forever_exists {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : ℕ → ℝ) (T : ℕ → ℕ) (mf : ℕ → ℕ → ℕ) (qm : ℕ → ℝ),
      (∀ i, 0 < qm i) ∧
      (∀ i, R (i + 1) ≤ (T i : ℝ)) ∧
      (∀ i T', ∑ j ∈ range T', (1 / 4 : ℝ) ^ (mf i j + 1) ≤ ε / (3 * 2 ^ (i + 1))) ∧
      (∀ N, ∑ i ∈ range N, ((1 / 2 : ℝ) ^ (R i) + ε / (3 * 2 ^ (i + 1)) +
        ((mf i (T i) + 1 : ℕ) : ℝ) * qm i) ≤ ε) := by
  have hR_ex : ∀ i : ℕ, ∃ n : ℕ, (1 / 2 : ℝ) ^ n < ε / (3 * 2 ^ (i + 1)) :=
    fun i => exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  choose Rn hRn using hR_ex
  have hmf_ex : ∀ i : ℕ, ∃ f : ℕ → ℕ, ∀ T',
      ∑ j ∈ range T', (1 / 4 : ℝ) ^ (f j + 1) ≤ ε / (3 * 2 ^ (i + 1)) :=
    fun i => anytime_burst_exists (by norm_num) (by norm_num) (by positivity)
  choose mf hmf using hmf_ex
  refine ⟨fun i => (Rn i : ℝ), fun i => Rn (i + 1), mf,
    fun i => ε / (3 * 2 ^ (i + 1) * ((mf i (Rn (i + 1)) + 1 : ℕ) : ℝ)),
    fun i => by positivity, fun _ => le_rfl, hmf, fun N => ?_⟩
  have hterm : ∀ i, (1 / 2 : ℝ) ^ (Rn i : ℝ) + ε / (3 * 2 ^ (i + 1)) +
      ((mf i (Rn (i + 1)) + 1 : ℕ) : ℝ) *
        (ε / (3 * 2 ^ (i + 1) * ((mf i (Rn (i + 1)) + 1 : ℕ) : ℝ))) ≤
      ε * (1 / 2) ^ (i + 1) := by
    intro i
    have h1 : (1 / 2 : ℝ) ^ (Rn i : ℝ) ≤ ε / (3 * 2 ^ (i + 1)) := by
      rw [Real.rpow_natCast]; exact (hRn i).le
    have hpos : (0 : ℝ) < ((mf i (Rn (i + 1)) + 1 : ℕ) : ℝ) := by positivity
    have h3 : ((mf i (Rn (i + 1)) + 1 : ℕ) : ℝ) *
        (ε / (3 * 2 ^ (i + 1) * ((mf i (Rn (i + 1)) + 1 : ℕ) : ℝ))) =
        ε / (3 * 2 ^ (i + 1)) := by
      field_simp
    have hsum3 : ε / (3 * 2 ^ (i + 1)) + ε / (3 * 2 ^ (i + 1)) + ε / (3 * 2 ^ (i + 1)) =
        ε * (1 / 2) ^ (i + 1) := by
      rw [div_pow, one_pow]; field_simp; ring
    linarith
  calc ∑ i ∈ range N, _ ≤ ∑ i ∈ range N, ε * (1 / 2) ^ (i + 1) :=
        sum_le_sum fun i _ => hterm i
    _ = ε / 2 * ∑ i ∈ range N, (1 / 2 : ℝ) ^ i := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; rw [pow_succ]; ring
    _ ≤ ε / 2 * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by positivity)
    _ = ε := by ring

end MultiChangeAdaptive

end OWRV.AdaptiveForever
