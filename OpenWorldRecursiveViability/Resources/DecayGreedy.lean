/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.SlackDecay

/-!
# With decay, the greedy plan is not optimal (C1)

`SlackFormula` shows that without decay the greedy plan (answer fully, spend the whole reserve on
capacity every step) is optimal, and that gives a closed formula for the kernel. This file shows
that the argument does not carry over to decay `η > 0`.

Instance: decay `η = 1/4`, drift `v = 3/4`, band `X = 1`, cost `κ = 1`, price `p = 4`, slack
`s = 1/20` (so `d = v − ηX = 1/2` and the income is `κ d + s = 11/20`). Start at `e = −1/2`,
empty reserve, capacity `ρ = 1/4`.

* `start_viable` — the start is viable: answer `0` and buy `11/80`, then answer `1/20` and buy
  `9/80`. Capacity reaches `d` with error `157/160`, and the state is held from then on.
* `greedy_exits` — the greedy plan leaves the safe set at step 7 (error `163877/163840 > 1`).

Why: with decay, climbing early is partly undone later, so holding back the answer early to save
reserve for capacity can beat answering fully. Numerically (scratch LP), the minimum reserve of the
greedy plan exceeds the true minimum in 10 of 67 random cases, and a two-phase family (hold back
for some steps, then greedy) still loses in 3 of 67. Greedy alone is therefore not enough, but the
decay kernel is now exact: `DecayValue.decay_exact` gives it by an explicit optimal plan with a dual
certificate (the finite-horizon kernel of `SlackDecay` made explicit). Statements about the model.
-/

namespace OWRV.DecayGreedy

open OWRV.RecursiveViability OWRV.KernelBridges OWRV.CapacityCost OWRV.SlackHover

/-- The instance. -/
noncomputable abbrev S := reconfSys (1 / 4) (3 / 4) 1 1 (1 * (3 / 4 - 1 / 4 * 1) + 1 / 20) 4

/-- The greedy step: answer fully, then buy as much capacity as the reserve allows (up to `d`). -/
noncomputable def gstep (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  S.F x (x.2.2, ⟨max 0 (min (1 / 2 - x.2.2) ((x.2.1 + (1 / 2 - x.2.2) + 1 / 20) / 4)),
    le_max_left _ _⟩) ()

lemma gstep_eq (e R ρ : ℝ) (hρ : 0 ≤ ρ) :
    gstep (e, R, ρ) = ((1 - 1 / 4) * e + 3 / 4 - ρ,
      R + (1 * (3 / 4 - 1 / 4 * 1) + 1 / 20) - 1 * ρ -
        4 * max 0 (min (1 / 2 - ρ) ((R + (1 / 2 - ρ) + 1 / 20) / 4)),
      ρ + max 0 (min (1 / 2 - ρ) ((R + (1 / 2 - ρ) + 1 / 20) / 4))) := by
  simp only [gstep, reconfSys, clip_of_mem hρ le_rfl, abs_of_nonneg hρ]

private lemma g (e R ρ e' R' ρ' : ℝ) (hρ : 0 ≤ ρ)
    (h : ((1 - 1 / 4) * e + 3 / 4 - ρ,
      R + (1 * (3 / 4 - 1 / 4 * 1) + 1 / 20) - 1 * ρ -
        4 * max 0 (min (1 / 2 - ρ) ((R + (1 / 2 - ρ) + 1 / 20) / 4)),
      ρ + max 0 (min (1 / 2 - ρ) ((R + (1 / 2 - ρ) + 1 / 20) / 4))) = (e', R', ρ')) :
    gstep (e, R, ρ) = (e', R', ρ') := by rw [gstep_eq e R ρ hρ, h]

/-- **The greedy plan leaves the safe set at step 7.** -/
theorem greedy_exits :
    gstep^[7] (-1 / 2, 0, 1 / 4) = (163877 / 163840, 1631 / 40960, 1 / 2) ∧
      (gstep^[7] (-1 / 2, 0, 1 / 4)) ∉ S.K := by
  have h1 : gstep (-1 / 2, 0, 1 / 4) = (1 / 8, 0, 13 / 40) := g _ _ _ _ _ _ (by norm_num) (by norm_num)
  have h2 : gstep (1 / 8, 0, 13 / 40) = (83 / 160, 0, 61 / 160) :=
    g _ _ _ _ _ _ (by norm_num) (by norm_num)
  have h3 : gstep (83 / 160, 0, 61 / 160) = (97 / 128, 0, 271 / 640) :=
    g _ _ _ _ _ _ (by norm_num) (by norm_num)
  have h4 : gstep (97 / 128, 0, 271 / 640) = (2291 / 2560, 0, 233 / 512) :=
    g _ _ _ _ _ _ (by norm_num) (by norm_num)
  have h5 : gstep (2291 / 2560, 0, 233 / 512) = (9893 / 10240, 0, 4903 / 10240) :=
    g _ _ _ _ _ _ (by norm_num) (by norm_num)
  have h6 : gstep (9893 / 10240, 0, 4903 / 10240) = (40787 / 40960, 0, 20341 / 40960) :=
    g _ _ _ _ _ _ (by norm_num) (by norm_num)
  have h7 : gstep (40787 / 40960, 0, 20341 / 40960) = (163877 / 163840, 1631 / 40960, 1 / 2) :=
    g _ _ _ _ _ _ (by norm_num) (by norm_num)
  have ht : gstep^[7] (-1 / 2, 0, 1 / 4) = (163877 / 163840, 1631 / 40960, 1 / 2) := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [h1, h2, h3, h4, h5, h6, h7]
  refine ⟨ht, ?_⟩
  rw [ht]
  rintro ⟨h, -⟩
  rw [abs_le] at h
  norm_num at h

/-- **Yet the start is viable** (hold back the answer at first). -/
theorem start_viable : ((-1 / 2 : ℝ), (0 : ℝ), (1 / 4 : ℝ)) ∈ Kern S := by
  refine mem_of_step (by norm_num [S, reconfSys, abs_le]) ⟨(0, ⟨11 / 80, by norm_num⟩), fun _ _ => ?_⟩
  have hc0 : CoupledEndogenous.clip (1 / 4 : ℝ) 0 = 0 := clip_of_mem (by norm_num) (by norm_num)
  show ((1 - 1 / 4) * (-1 / 2) + 3 / 4 - CoupledEndogenous.clip (1 / 4) 0,
    0 + (1 * (3 / 4 - 1 / 4 * 1) + 1 / 20) - 1 * |CoupledEndogenous.clip (1 / 4) 0| - 4 * (11 / 80),
    1 / 4 + 11 / 80) ∈ Kern S
  rw [hc0]
  norm_num
  refine mem_of_step (by norm_num [S, reconfSys, abs_le]) ⟨(1 / 20, ⟨9 / 80, by norm_num⟩), fun _ _ => ?_⟩
  have hc1 : CoupledEndogenous.clip (31 / 80 : ℝ) (1 / 20) = 1 / 20 :=
    clip_of_mem (by norm_num) (by norm_num)
  show ((1 - 1 / 4) * (3 / 8) + 3 / 4 - CoupledEndogenous.clip (31 / 80) (1 / 20),
    0 + (1 * (3 / 4 - 1 / 4 * 1) + 1 / 20) - 1 * |CoupledEndogenous.clip (31 / 80) (1 / 20)| -
      4 * (9 / 80), 31 / 80 + 9 / 80) ∈ Kern S
  rw [hc1]
  exact SlackDecay.hold_all (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [abs_le]) (by norm_num) (by norm_num)

/-- **With decay, the greedy plan is not optimal.** -/
theorem greedy_not_optimal :
    ((-1 / 2 : ℝ), (0 : ℝ), (1 / 4 : ℝ)) ∈ Kern S ∧ (gstep^[7] (-1 / 2, 0, 1 / 4)) ∉ S.K :=
  ⟨start_viable, greedy_exits.2⟩

end OWRV.DecayGreedy
