/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.InfiniteSurvival
import OpenWorldRecursiveViability.Resources.ChernoffLower

/-!
# Sharpness, Reactive Post-Change Adversaries, and Non-Vacuity for Infinite Survival

`InfiniteSurvival.lean` proved an infinite-horizon survival theorem on the Ionescu–Tulcea
measure space `ℕ → Ω` for environments whose post-change regime `θs i : Θ` is fixed by epoch.
This file strengthens that theorem and proves selected sharp boundaries where its guarantees fail:

1. **History-reactive post-change adversary (`exists_policy_forall_fully_reactive_env_infinite_survival`):**
   At the exact moment each change occurs, the environment inspects the full observation history
   collected so far and picks the post-change regime `θ₀ = advPost i h_chg : Θ`. Because the
   envelope-mixture Shiryaev–Roberts detector updates every candidate hypothesis in parallel and
   its miss bound depends only on the uniform prior floor `pmin` and separation `β`, the same
   policy achieves infinite-horizon survival probability at least `1 - ε` against every
   history-reactive adversary in the class.
2. **Concrete non-vacuous instance (`concrete_infinite_survival_instance`):**
   We instantiate every hypothesis simultaneously with explicit numbers (`Ω = Bool`, `Θ = Fin 2`,
   envelope `q = 9/16` covering `μ h true ∈ [7/16, 9/16]`, separation `β = 15/16` at `s = 1/2`,
   coupled to the boom/bust physical agent `instO` with 2-step hidden-type inference and
   component retirement). For every `ε ∈ (0, 1]`, the theorem produces a concrete policy and
   physical schedule without any unspecified model parameters. The environment class remains
   restricted by the displayed observation and arrival conditions; it is nonempty (for example,
   constant pre-change probability `1/2`, constant post-change regime `0`, and no arrivals).
3. **Sharp failure boundaries:**
   * *Zero or vanishing separation (`β → 1⁻`)*: `zero_separation_floor`,
     `vanishing_separation_window_lower`, `vanishing_separation_blowup`.
   * *No positive prior floor on countable `Θ = ℕ`*: `countable_prior_floor_vanishes`,
     `countable_prior_window_unbounded`.
   * *Resource deficit or excessive demand jump*: `reserve_deficit_breaks_viability`,
     `jump_exceeds_tolerance_breaks_viability`.
4. **Countable observation alphabets (`ℕ`):**
   * *Positive reduction (`pushLaw_nonneg`, `pushLaw_sum`, `pushLaw_mono`, `binned_infinite_survival`):*
     any finite binning `φ : ℕ → Fin K` preserves probability mass and envelope domination, so
     infinite survival extends to `ℕ`-valued observations whenever the binned laws stay separated.
   * *Exact obstruction (`finite_binning_blind_pair`):* every fixed finite binning `φ : ℕ → Fin K`
     collapses at least two distinct positive laws `μ ≠ ν` on `ℕ` into the exact same binned law,
     forcing error at least `1/2` for every sequential detector reading through `φ`.

Statements about the mathematical models only.
-/

namespace OWRV.InfiniteSurvivalSharp

open Finset Real MeasureTheory ProbabilityTheory Preorder
  OWRV.AnytimeDetect OWRV.Forever OWRV.OpenWorldUnified OWRV.CompositeNoisy
  OWRV.InfiniteSurvival OWRV.TwoStageSense OWRV.ChernoffLower

/-! ### 1. History-reactive post-change adversary on `ℕ → Ω` -/

section ReactivePostAdversary

variable {Ω Θ : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype Θ]

/-- Observation history collected up to the change instant `epochStart Tf Wf i + Tf i` of epoch `i`. -/
def histAtChange (Tf Wf : ℕ → ℕ) (i : ℕ) (h : List Ω) : List Ω :=
  (h.reverse.take (epochStart Tf Wf i + Tf i)).reverse

omit [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Θ] in
private theorem histAtChange_cons {Tf Wf : ℕ → ℕ} {i : ℕ} {l : List Ω} (a : Ω)
    (hl : epochStart Tf Wf i + Tf i ≤ l.length) :
    histAtChange Tf Wf i (a :: l) = histAtChange Tf Wf i l := by
  unfold histAtChange
  simp only [List.reverse_cons]
  rw [List.take_append_of_le_length (by simp [hl])]

/-- Step-by-step transition law with a history-reactive post-change adversary `advPost`.
Before step `Tf i` of epoch `i`, observations follow `μs i h`. From step `Tf i` onward,
`advPost i` reads the complete realized history up to the change instant and chooses the
post-change regime `θ₀ : Θ` governing the `Wf i + 1` post-change steps of epoch `i`. -/
def epochLawReactive (Tf Wf : ℕ → ℕ) (μs : ℕ → List Ω → Ω → ℝ)
    (νs : ℕ → Θ → List Ω → Ω → ℝ) (advPost : ℕ → List Ω → Θ) (h : List Ω) (ω : Ω) : ℝ :=
  let pos := epochPos Tf Wf h.length
  if pos.2 < Tf pos.1 then μs pos.1 h ω
  else νs pos.1 (advPost pos.1 (histAtChange Tf Wf pos.1 h)) h ω

omit [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Θ] in
theorem epochLawReactive_nonneg {Tf Wf : ℕ → ℕ} {μs : ℕ → List Ω → Ω → ℝ}
    {νs : ℕ → Θ → List Ω → Ω → ℝ} {advPost : ℕ → List Ω → Θ}
    (hμ0 : ∀ i h ω, 0 ≤ μs i h ω) (hν0 : ∀ i θ h ω, 0 ≤ νs i θ h ω) :
    ∀ h ω, 0 ≤ epochLawReactive Tf Wf μs νs advPost h ω := by
  intro h ω
  unfold epochLawReactive; dsimp only
  split_ifs
  · exact hμ0 _ h ω
  · exact hν0 _ _ h ω

omit [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Θ] in
theorem epochLawReactive_sum {Tf Wf : ℕ → ℕ} {μs : ℕ → List Ω → Ω → ℝ}
    {νs : ℕ → Θ → List Ω → Ω → ℝ} {advPost : ℕ → List Ω → Θ}
    (hμ1 : ∀ i h, ∑ ω, μs i h ω = 1) (hν1 : ∀ i θ h, ∑ ω, νs i θ h ω = 1) :
    ∀ h, ∑ ω, epochLawReactive Tf Wf μs νs advPost h ω = 1 := by
  intro h
  unfold epochLawReactive; dsimp only
  split_ifs
  · exact hμ1 _ h
  · exact hν1 _ _ h

omit [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Θ] in
private theorem evalHist_const_zero (P : List Ω → Ω → ℝ) :
    ∀ m l, evalHist P (fun _ => (0 : ℝ)) m l = 0 := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih => intro l; rw [evalHist]; simp [ih]

omit [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Θ] in
private theorem evalHist_const_one {P : List Ω → Ω → ℝ} (hP1 : ∀ h, ∑ ω, P h ω = 1) :
    ∀ m l, evalHist P (fun _ => (1 : ℝ)) m l = 1 := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih => intro l; rw [evalHist]; simp [ih, hP1]

omit [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Θ] in
private theorem evalHist_congr_prefix (P : List Ω → Ω → ℝ) :
    ∀ (m : ℕ) (l : List Ω) (f₁ f₂ : List Ω → ℝ),
      (∀ l', l'.length = l.length + m → l'.reverse.take l.length = l.reverse → f₁ l' = f₂ l') →
      evalHist P f₁ m l = evalHist P f₂ m l := by
  intro m
  induction m with
  | zero => intro l f₁ f₂ hf; exact hf l (by omega) (by simp)
  | succ m ih =>
    intro l f₁ f₂ hf
    rw [evalHist, evalHist]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    refine ih (b :: l) f₁ f₂ fun l' hl' htake => hf l' (by simp at hl'; omega) ?_
    have h1' : l'.reverse.take l.length = (l'.reverse.take (b :: l).length).take l.length := by
      rw [List.take_take, Nat.min_eq_left (by simp)]
    rw [h1', htake]
    simp

omit [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Θ] in
private theorem drop_step_of_prefix {g h l' : List Ω} {a : Ω} {m : ℕ}
    (hl' : l'.length = (a :: (h ++ g)).length + m)
    (htake : l'.reverse.take (a :: (h ++ g)).length = (a :: (h ++ g)).reverse) :
    l'.reverse.drop (g.length + h.length) = a :: l'.reverse.drop (g.length + (a :: h).length) := by
  have hlen_gh : g.length + h.length < l'.reverse.length := by simp at hl' ⊢; omega
  have hrev : (a :: (h ++ g)).reverse = (h ++ g).reverse ++ [a] := by simp
  have hget : l'.reverse[g.length + h.length]'hlen_gh = a := by
    have ht : (l'.reverse.take (a :: (h ++ g)).length)[g.length + h.length]'(by
        rw [List.length_take]; simp at hl' ⊢; omega) =
        l'.reverse[g.length + h.length]'hlen_gh := List.getElem_take
    rw [← ht]
    have hidx : (a :: (h ++ g)).reverse[g.length + h.length]'(by simp) = a := by
      simp [hrev, List.getElem_append_right]
    simp only [htake, hidx]
  rw [List.drop_eq_getElem_cons hlen_gh, hget]
  congr 2

omit [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Θ] in
private theorem evalHist_add_local (P : List Ω → Ω → ℝ) (f : List Ω → ℝ) :
    ∀ m n h, evalHist P f (m + n) h = evalHist P (fun g => evalHist P f n g) m h := by
  intro m
  induction m with
  | zero => intro n h; simp [evalHist]
  | succ m ih =>
    intro n h
    rw [Nat.succ_add, evalHist, evalHist]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [ih n (ω :: h)]

omit [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Θ] in
private theorem evalHist_le_const_local {P : List Ω → Ω → ℝ} {f : List Ω → ℝ} {C : ℝ}
    (hP0 : ∀ h ω, 0 ≤ P h ω) (hP1 : ∀ h, ∑ ω, P h ω = 1) :
    ∀ n h, (∀ g, g.length = h.length + n → f g ≤ C) → evalHist P f n h ≤ C := by
  intro n
  induction n with
  | zero => intro h hf; exact hf h (by omega)
  | succ n ih =>
    intro h hf
    rw [evalHist]
    calc ∑ ω, P h ω * evalHist P f n (ω :: h)
        ≤ ∑ ω, P h ω * C := Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (ih (ω :: h) fun g hg => hf g (by simp at hg; omega)) (hP0 h ω)
      _ = C := by rw [← sum_mul, hP1 h, one_mul]

omit [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
private theorem evalHist_detPostH_reactive {Tf Wf : ℕ → ℕ} {μs : ℕ → List Ω → Ω → ℝ}
    {qs : ℕ → List Ω → Ω → ℝ} {νs : ℕ → Θ → List Ω → Ω → ℝ} {prs : ℕ → Θ → ℝ}
    {As : ℕ → ℝ} {advPost : ℕ → List Ω → Θ} (i : ℕ) (θ₀ : Θ) :
    ∀ (n : ℕ) (g h : List Ω) (M : Θ → ℝ),
      g.length = epochStart Tf Wf i →
      Tf i ≤ h.length → h.length + n = Tf i + Wf i + 1 →
      advPost i (histAtChange Tf Wf i (h ++ g)) = θ₀ →
      evalHist (epochLawReactive Tf Wf μs νs advPost)
        (fun hfull => if detPostH (qs i) (νs i) (prs i) (As i) g n h M
            (hfull.reverse.drop (g.length + h.length)) = true then 1 else 0)
        n (h ++ g) =
      envMissP (fun h' => qs i (h' ++ g)) (fun θ h' => νs i θ (h' ++ g))
        (prs i) (As i) θ₀ n h M := by
  intro n
  induction n with
  | zero =>
    intro g h M _ _ _ _
    by_cases h1 : 1 ≤ mixStat (prs i) M <;> simp [evalHist, detPostH, envMissP, h1]
  | succ n ih =>
    intro g h M hg hge htot hθ
    rw [evalHist, envMissP]
    have hpos : epochPos Tf Wf (h ++ g).length = (i, h.length) := by
      have hlen : (h ++ g).length = epochStart Tf Wf i + h.length := by
        rw [List.length_append, hg]; omega
      rw [hlen]
      exact epochPos_at Tf Wf i h.length (by omega)
    have hlaw : ∀ a, epochLawReactive Tf Wf μs νs advPost (h ++ g) a = νs i θ₀ (h ++ g) a :=
      fun a => by
        unfold epochLawReactive; rw [hpos]; dsimp only
        have hnot : ¬ h.length < Tf i := by omega
        simp only [hnot, ↓reduceIte, hθ]
    simp_rw [hlaw]
    by_cases h1 : 1 ≤ mixStat (prs i) M
    · have hzero : ∀ a, evalHist (epochLawReactive Tf Wf μs νs advPost)
          (fun hfull => if detPostH (qs i) (νs i) (prs i) (As i) g (n + 1) h M
              (hfull.reverse.drop (g.length + h.length)) = true then 1 else 0)
          n (a :: (h ++ g)) = 0 := by
        intro a
        have hf : (fun hfull : List Ω => if detPostH (qs i) (νs i) (prs i) (As i) g (n + 1) h M
            (hfull.reverse.drop (g.length + h.length)) = true then (1 : ℝ) else 0) = fun _ => 0 := by
          funext hfull; simp [detPostH, h1]
        rw [hf, evalHist_const_zero]
      simp [h1, hzero]
    · simp only [h1, ↓reduceIte]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      have heq1 := evalHist_congr_prefix (epochLawReactive Tf Wf μs νs advPost) n (a :: (h ++ g))
        (fun hfull => if detPostH (qs i) (νs i) (prs i) (As i) g (n + 1) h M
            (hfull.reverse.drop (g.length + h.length)) = true then 1 else 0)
        (fun hfull => if detPostH (qs i) (νs i) (prs i) (As i) g n (a :: h)
            (updEnv (fun h' => qs i (h' ++ g)) (fun θ h' => νs i θ (h' ++ g)) (As i) h M a)
            (hfull.reverse.drop (g.length + (a :: h).length)) = true then 1 else 0)
        (fun l' hl' htake => by
          rw [drop_step_of_prefix hl' htake]
          simp [detPostH, h1])
      rw [heq1]
      have hθ' : advPost i (histAtChange Tf Wf i ((a :: h) ++ g)) = θ₀ := by
        rw [List.cons_append, histAtChange_cons a (by rw [List.length_append, hg]; omega)]
        exact hθ
      exact ih g (a :: h) _ hg (by simp; omega) (by simp; omega) hθ'

omit [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
private theorem evalHist_detPreH_reactive_le {Tf Wf : ℕ → ℕ} {μs qs : ℕ → List Ω → Ω → ℝ}
    {νs : ℕ → Θ → List Ω → Ω → ℝ} {prs : ℕ → Θ → ℝ} {As βs ss : ℕ → ℝ} {pmin : ℝ}
    {advPost : ℕ → List Ω → Θ} (i : ℕ)
    (hA : 0 < As i)
    (hμ0 : ∀ h ω, 0 ≤ μs i h ω) (hμ1 : ∀ h, ∑ ω, μs i h ω = 1)
    (hq : ∀ h ω, 0 < qs i h ω) (hdom : ∀ h ω, μs i h ω ≤ qs i h ω)
    (hν0 : ∀ θ h ω, 0 < νs i θ h ω) (hν1 : ∀ θ h, ∑ ω, νs i θ h ω = 1)
    (hLaw1 : ∀ h, ∑ ω, epochLawReactive Tf Wf μs νs advPost h ω = 1)
    (hpr0 : ∀ θ, 0 ≤ prs i θ) (hpr1 : ∑ θ, prs i θ ≤ 1)
    (hpmin : 0 < pmin) (hpr_lo : ∀ θ, pmin ≤ prs i θ)
    (hs0 : 0 < ss i) (hβ0 : 0 ≤ βs i)
    (hβ : ∀ θ h, ∑ ω, (qs i h ω) ^ (ss i) * (νs i θ h ω) ^ (1 - ss i) ≤ βs i) :
    ∀ (T : ℕ) (g h : List Ω) (M : Θ → ℝ),
      g.length = epochStart Tf Wf i →
      h.length + T = Tf i →
      (∀ θ, 0 ≤ M θ) →
      evalHist (epochLawReactive Tf Wf μs νs advPost)
        (fun hfull => if detPreH (qs i) (νs i) (prs i) (As i) (Wf i) g T h M
            (hfull.reverse.drop (g.length + h.length)) = true then 1 else 0)
        (T + (Wf i + 1)) (h ++ g) ≤
      mixStat (prs i) M + tail (As i) h.length +
        (βs i) ^ (Wf i + 1) / (pmin * wt (As i) (h.length + T)) ^ (ss i) := by
  intro T
  induction T with
  | zero =>
    intro g h M hg hlen hM
    simp only [Nat.zero_add, add_zero]
    have hm0 : 0 ≤ mixStat (prs i) M := sum_nonneg fun θ _ => mul_nonneg (hpr0 θ) (hM θ)
    have ht0 : 0 ≤ tail (As i) h.length := tail_nonneg hA h.length
    have hw : 0 < wt (As i) h.length := wt_pos hA h.length
    have hS0 : 0 ≤ (βs i) ^ (Wf i + 1) / (pmin * wt (As i) h.length) ^ (ss i) :=
      div_nonneg (pow_nonneg hβ0 _) (rpow_pos_of_pos (mul_pos hpmin hw) _).le
    by_cases h1 : 1 ≤ mixStat (prs i) M
    · have hf : (fun hfull : List Ω => if detPreH (qs i) (νs i) (prs i) (As i) (Wf i) g 0 h M
          (hfull.reverse.drop (g.length + h.length)) = true then (1 : ℝ) else 0) = fun _ => 1 := by
        funext hfull; simp [detPreH, h1]
      rw [hf, evalHist_const_one hLaw1]
      linarith
    · have hf : (fun hfull : List Ω => if detPreH (qs i) (νs i) (prs i) (As i) (Wf i) g 0 h M
          (hfull.reverse.drop (g.length + h.length)) = true then (1 : ℝ) else 0) =
          (fun hfull => if detPostH (qs i) (νs i) (prs i) (As i) g (Wf i + 1) h M
            (hfull.reverse.drop (g.length + h.length)) = true then (1 : ℝ) else 0) := by
        funext hfull; simp [detPreH, h1]
      rw [hf]
      set θ₀ := advPost i (histAtChange Tf Wf i (h ++ g))
      rw [evalHist_detPostH_reactive (Tf := Tf) (Wf := Wf) (μs := μs) (qs := qs) (νs := νs)
        (prs := prs) (As := As) (advPost := advPost) i θ₀ (Wf i + 1) g h M hg (by omega)
        (by omega) rfl]
      have hprθ : 0 < prs i θ₀ := lt_of_lt_of_le hpmin (hpr_lo θ₀)
      have hmiss := env_miss_first hA (fun h' ω => hq (h' ++ g) ω) (fun θ h' ω => hν0 θ (h' ++ g) ω)
        hpr0 hprθ hs0 hβ0 (fun h' => hβ θ₀ (h' ++ g)) (Wf i) h hM
      have hden : (pmin * wt (As i) h.length) ^ (ss i) ≤ (prs i θ₀ * wt (As i) h.length) ^ (ss i) :=
        rpow_le_rpow (mul_pos hpmin hw).le
          (mul_le_mul_of_nonneg_right (hpr_lo θ₀) hw.le) hs0.le
      have hmono : (βs i) ^ (Wf i + 1) / (prs i θ₀ * wt (As i) h.length) ^ (ss i) ≤
          (βs i) ^ (Wf i + 1) / (pmin * wt (As i) h.length) ^ (ss i) :=
        div_le_div_of_nonneg_left (pow_nonneg hβ0 _)
          (rpow_pos_of_pos (mul_pos hpmin hw) _) hden
      linarith
  | succ T ih =>
    intro g h M hg hlen hM
    rw [show (T + 1) + (Wf i + 1) = (T + (Wf i + 1)) + 1 by omega]
    rw [evalHist]
    have ht0 : 0 ≤ tail (As i) h.length := tail_nonneg hA h.length
    have hw_tot : 0 < wt (As i) (h.length + (T + 1)) := wt_pos hA _
    have hS0 : 0 ≤ (βs i) ^ (Wf i + 1) / (pmin * wt (As i) (h.length + (T + 1))) ^ (ss i) :=
      div_nonneg (pow_nonneg hβ0 _) (rpow_pos_of_pos (mul_pos hpmin hw_tot) _).le
    have hpos : epochPos Tf Wf (h ++ g).length = (i, h.length) := by
      have hl : (h ++ g).length = epochStart Tf Wf i + h.length := by
        rw [List.length_append, hg]; omega
      rw [hl]
      exact epochPos_at Tf Wf i h.length (by omega)
    have hlaw : ∀ a, epochLawReactive Tf Wf μs νs advPost (h ++ g) a = μs i (h ++ g) a := fun a => by
      unfold epochLawReactive; rw [hpos]; dsimp only
      have hlt : h.length < Tf i := by omega
      simp only [hlt, ↓reduceIte]
    simp_rw [hlaw]
    by_cases h1 : 1 ≤ mixStat (prs i) M
    · have hf : (fun hfull : List Ω => if detPreH (qs i) (νs i) (prs i) (As i) (Wf i) g (T + 1) h M
          (hfull.reverse.drop (g.length + h.length)) = true then (1 : ℝ) else 0) = fun _ => 1 := by
        funext hfull; simp [detPreH, h1]
      simp_rw [hf, evalHist_const_one hLaw1, mul_one]
      rw [hμ1 (h ++ g)]
      linarith
    · set S := (βs i) ^ (Wf i + 1) / (pmin * wt (As i) (h.length + (T + 1))) ^ (ss i)
      have hstep_le : ∀ a : Ω,
          evalHist (epochLawReactive Tf Wf μs νs advPost)
            (fun hfull => if detPreH (qs i) (νs i) (prs i) (As i) (Wf i) g (T + 1) h M
                (hfull.reverse.drop (g.length + h.length)) = true then 1 else 0)
            (T + (Wf i + 1)) (a :: (h ++ g)) ≤
          mixStat (prs i) (updEnv (fun h' => qs i (h' ++ g)) (fun θ h' => νs i θ (h' ++ g)) (As i) h M a) +
            tail (As i) (h.length + 1) + S := by
        intro a
        have heq1 := evalHist_congr_prefix (epochLawReactive Tf Wf μs νs advPost)
          (T + (Wf i + 1)) (a :: (h ++ g))
          (fun hfull => if detPreH (qs i) (νs i) (prs i) (As i) (Wf i) g (T + 1) h M
              (hfull.reverse.drop (g.length + h.length)) = true then 1 else 0)
          (fun hfull => if detPreH (qs i) (νs i) (prs i) (As i) (Wf i) g T (a :: h)
              (updEnv (fun h' => qs i (h' ++ g)) (fun θ h' => νs i θ (h' ++ g)) (As i) h M a)
              (hfull.reverse.drop (g.length + (a :: h).length)) = true then 1 else 0)
          (fun l' hl' htake => by
            rw [drop_step_of_prefix hl' htake]
            simp [detPreH, h1])
        rw [heq1]
        have hM' := updEnv_nonneg (h := h) (fun h' ω => hq (h' ++ g) ω)
          (fun θ h' ω => (hν0 θ (h' ++ g) ω).le) hA hM a
        have hih := ih g (a :: h) _ hg (by simp; omega) hM'
        simp only [List.length_cons] at hih
        rwa [show h.length + 1 + T = h.length + (T + 1) by omega] at hih
      have hstat := envStat_step hA (fun h' ω => hq (h' ++ g) ω) (fun h' ω => hdom (h' ++ g) ω)
        (fun θ h' ω => (hν0 θ (h' ++ g) ω).le) (fun θ h' => hν1 θ (h' ++ g)) hpr0 hpr1 h hM
      calc ∑ a, μs i (h ++ g) a *
            evalHist (epochLawReactive Tf Wf μs νs advPost)
              (fun hfull => if detPreH (qs i) (νs i) (prs i) (As i) (Wf i) g (T + 1) h M
                  (hfull.reverse.drop (g.length + h.length)) = true then 1 else 0)
              (T + (Wf i + 1)) (a :: (h ++ g))
          ≤ ∑ a, μs i (h ++ g) a *
              (mixStat (prs i) (updEnv (fun h' => qs i (h' ++ g)) (fun θ h' => νs i θ (h' ++ g)) (As i) h M a) +
                tail (As i) (h.length + 1) + S) :=
            sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hstep_le a) (hμ0 (h ++ g) a)
        _ = (∑ a, μs i (h ++ g) a *
              mixStat (prs i) (updEnv (fun h' => qs i (h' ++ g)) (fun θ h' => νs i θ (h' ++ g)) (As i) h M a)) +
              (tail (As i) (h.length + 1) + S) := by
            have hre : ∀ a, μs i (h ++ g) a *
                (mixStat (prs i) (updEnv (fun h' => qs i (h' ++ g)) (fun θ h' => νs i θ (h' ++ g)) (As i) h M a) +
                  tail (As i) (h.length + 1) + S) =
                μs i (h ++ g) a *
                  mixStat (prs i) (updEnv (fun h' => qs i (h' ++ g)) (fun θ h' => νs i θ (h' ++ g)) (As i) h M a) +
                  μs i (h ++ g) a * (tail (As i) (h.length + 1) + S) := fun a => by ring
            simp only [hre, sum_add_distrib, ← sum_mul, hμ1, one_mul]
        _ ≤ (mixStat (prs i) M + wt (As i) h.length) + (tail (As i) (h.length + 1) + S) :=
            add_le_add hstat le_rfl
        _ = mixStat (prs i) M + tail (As i) h.length + S := by rw [wt_eq hA]; ring

/-- **Per-epoch failure bound under a history-reactive post-change adversary:**
even when `advPost i` reads the entire history up to the change instant before picking `θ₀ : Θ`,
the probability of a false alarm or miss in epoch `i` under the Ionescu–Tulcea measure is bounded
by `1 / As i + (βs i)^(Wf i + 1) · ((As i / pmin)(Tf i + 1)(Tf i + 2))^(ss i)`. -/
theorem trajLaw_epochDetFail_reactive_le {Tf Wf : ℕ → ℕ} {μs qs : ℕ → List Ω → Ω → ℝ}
    {νs : ℕ → Θ → List Ω → Ω → ℝ} {prs : ℕ → Θ → ℝ} {As βs ss : ℕ → ℝ} {pmin : ℝ}
    {advPost : ℕ → List Ω → Θ}
    (hμ0 : ∀ i h ω, 0 ≤ μs i h ω) (hμ1 : ∀ i h, ∑ ω, μs i h ω = 1)
    (hν0 : ∀ i θ h ω, 0 < νs i θ h ω) (hν1 : ∀ i θ h, ∑ ω, νs i θ h ω = 1)
    (i : ℕ)
    (hA : 0 < As i) (hq : ∀ h ω, 0 < qs i h ω) (hdom : ∀ h ω, μs i h ω ≤ qs i h ω)
    (hpr0 : ∀ θ, 0 ≤ prs i θ) (hpr1 : ∑ θ, prs i θ ≤ 1)
    (hpmin : 0 < pmin) (hpr_lo : ∀ θ, pmin ≤ prs i θ)
    (hs0 : 0 < ss i) (hβ0 : 0 ≤ βs i)
    (hβ : ∀ θ h, ∑ ω, (qs i h ω) ^ (ss i) * (νs i θ h ω) ^ (1 - ss i) ≤ βs i) :
    (trajLaw (epochLawReactive Tf Wf μs νs advPost)
        (epochLawReactive_nonneg hμ0 (fun j θ h ω => (hν0 j θ h ω).le))
        (epochLawReactive_sum hμ1 hν1)
        {ω | epochDetFail Tf Wf qs νs prs As i ω}).toReal ≤
      1 / As i + (βs i) ^ (Wf i + 1) *
        ((As i / pmin) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) ^ (ss i) := by
  classical
  have hP0 := epochLawReactive_nonneg (Tf := Tf) (Wf := Wf) (advPost := advPost)
    hμ0 (fun j θ h ω => (hν0 j θ h ω).le)
  have hP1 := epochLawReactive_sum (Tf := Tf) (Wf := Wf) (advPost := advPost) hμ1 hν1
  have hset : {ω : ℕ → Ω | epochDetFail Tf Wf qs νs prs As i ω} =
      {ω : ℕ → Ω | epochDetFailPrefix Tf Wf qs νs prs As i
        (prefixList (epochStart Tf Wf (i + 1)) ω)} := by
    ext ω; exact epochDetFail_iff_prefix Tf Wf qs νs prs As i ω
  rw [hset, trajLaw_prefix_set hP0 hP1]
  have hlen_eq : epochStart Tf Wf (i + 1) = epochStart Tf Wf i + (Tf i + (Wf i + 1)) := by
    rw [epochStart]; omega
  rw [hlen_eq, evalHist_add_local]
  refine evalHist_le_const_local hP0 hP1 (epochStart Tf Wf i) [] fun g hg => ?_
  simp only [List.length_nil, zero_add] at hg
  have heq := evalHist_congr_prefix (epochLawReactive Tf Wf μs νs advPost) (Tf i + (Wf i + 1)) g
    (fun hfull => if epochDetFailPrefix Tf Wf qs νs prs As i hfull then 1 else 0)
    (fun hfull => if detPreH (qs i) (νs i) (prs i) (As i) (Wf i) g (Tf i) [] (fun _ => 0)
        (hfull.reverse.drop (g.length + ([] : List Ω).length)) = true then 1 else 0)
    (fun l' _ htake => by
      have hp1 : (extractEpoch Tf Wf i l').1 = g := by
        unfold extractEpoch; dsimp only; rw [← hg, htake, List.reverse_reverse]
      have hp2 : (extractEpoch Tf Wf i l').2 = l'.reverse.drop (g.length + ([] : List Ω).length) := by
        unfold extractEpoch; dsimp only; rw [← hg, List.length_nil, add_zero]
      simp only [epochDetFailPrefix, hp1, hp2])
  rw [heq]
  have hle := evalHist_detPreH_reactive_le (Tf := Tf) (Wf := Wf) (μs := μs) (qs := qs)
    (νs := νs) (prs := prs) (As := As) (βs := βs) (ss := ss) (pmin := pmin) (advPost := advPost)
    i hA (hμ0 i) (hμ1 i) hq hdom (hν0 i) (hν1 i) hP1 hpr0 hpr1 hpmin hpr_lo hs0 hβ0 hβ
    (Tf i) g [] (fun _ => 0) hg (by simp) (fun _ => le_rfl)
  simp only [List.nil_append, List.length_nil, zero_add] at hle
  have hmix0 : mixStat (prs i) (fun _ => (0 : ℝ)) = 0 := by simp [mixStat]
  have ht0 : tail (As i) 0 = 1 / As i := by simp [tail]
  have hposA : 0 < (As i / pmin) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2) := by positivity
  have hinv : pmin * wt (As i) (Tf i) =
      ((As i / pmin) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2))⁻¹ := by
    unfold wt; field_simp
  have hdiv : (βs i) ^ (Wf i + 1) / (pmin * wt (As i) (Tf i)) ^ (ss i) =
      (βs i) ^ (Wf i + 1) * ((As i / pmin) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) ^ (ss i) := by
    rw [hinv, div_eq_mul_one_div, inv_rpow hposA.le, one_div, inv_inv]
  rw [hmix0, ht0, zero_add, hdiv] at hle
  exact hle

/-- **Infinite-horizon survival probability against a history-reactive post-change adversary.** -/
theorem infinite_survival_prob_reactive {Tf Wf : ℕ → ℕ} {μs qs : ℕ → List Ω → Ω → ℝ}
    {νs : ℕ → Θ → List Ω → Ω → ℝ} {prs : ℕ → Θ → ℝ} {As βs ss : ℕ → ℝ} {pmin : ℝ}
    {advPost : ℕ → List Ω → Θ}
    (hμ0 : ∀ i h ω, 0 ≤ μs i h ω) (hμ1 : ∀ i h, ∑ ω, μs i h ω = 1)
    (hν0 : ∀ i θ h ω, 0 < νs i θ h ω) (hν1 : ∀ i θ h, ∑ ω, νs i θ h ω = 1)
    (hA : ∀ i, 0 < As i) (hq : ∀ i h ω, 0 < qs i h ω) (hdom : ∀ i h ω, μs i h ω ≤ qs i h ω)
    (hpr0 : ∀ i θ, 0 ≤ prs i θ) (hpr1 : ∀ i, ∑ θ, prs i θ ≤ 1)
    (hpmin : 0 < pmin) (hpr_lo : ∀ i θ, pmin ≤ prs i θ)
    (hs0 : ∀ i, 0 < ss i) (hβ0 : ∀ i, 0 ≤ βs i)
    (hβ : ∀ i θ h, ∑ ω, (qs i h ω) ^ (ss i) * (νs i θ h ω) ^ (1 - ss i) ≤ βs i)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hsum : ∀ N, ∑ i ∈ range N, (1 / As i + (βs i) ^ (Wf i + 1) *
      ((As i / pmin) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) ^ (ss i)) ≤ ε) :
    1 - ε ≤
      (trajLaw (epochLawReactive Tf Wf μs νs advPost)
        (epochLawReactive_nonneg hμ0 (fun j θ h ω => (hν0 j θ h ω).le))
        (epochLawReactive_sum hμ1 hν1)
        (SurviveForever Tf Wf qs νs prs As)).toReal := by
  set μP := trajLaw (epochLawReactive Tf Wf μs νs advPost)
    (epochLawReactive_nonneg hμ0 (fun j θ h ω => (hν0 j θ h ω).le))
    (epochLawReactive_sum hμ1 hν1)
  have : IsProbabilityMeasure μP := isProbabilityMeasure_trajLaw _ _
  let Fail : ℕ → Set (ℕ → Ω) := fun i => {ω | epochDetFail Tf Wf qs νs prs As i ω}
  let FailUpTo : ℕ → Set (ℕ → Ω) := fun N => ⋃ i ∈ Finset.range N, Fail i
  have hmFail : ∀ i, MeasurableSet (Fail i) := fun i => by
    classical
    have hset : Fail i = {ω | epochDetFailPrefix Tf Wf qs νs prs As i
        (prefixList (epochStart Tf Wf (i + 1)) ω)} := by
      ext ω; exact epochDetFail_iff_prefix Tf Wf qs νs prs As i ω
    rw [hset]
    have hpre : {ω : ℕ → Ω | epochDetFailPrefix Tf Wf qs νs prs As i
        (prefixList (epochStart Tf Wf (i + 1)) ω)} =
        (fun ω => if epochDetFailPrefix Tf Wf qs νs prs As i
          (prefixList (epochStart Tf Wf (i + 1)) ω) then (1 : ℝ) else 0) ⁻¹' {1} := by
      ext ω; simp
    rw [hpre]
    exact (measurable_prefixList_comp (epochStart Tf Wf (i + 1))
      (fun h => if epochDetFailPrefix Tf Wf qs νs prs As i h then (1 : ℝ) else 0))
      (measurableSet_singleton 1)
  have hmUpTo : ∀ N, MeasurableSet (FailUpTo N) := fun N =>
    Finset.measurableSet_biUnion (Finset.range N) fun i _ => hmFail i
  have hmono : Monotone FailUpTo := fun N₁ N₂ hN =>
    Set.biUnion_subset_biUnion_left (Finset.range_mono hN)
  have hpref : ∀ N, (μP (FailUpTo N)).toReal ≤ ε := fun N => by
    have hsub : μP (FailUpTo N) ≤ ∑ i ∈ Finset.range N, μP (Fail i) :=
      measure_biUnion_finset_le (Finset.range N) Fail
    have hfin_sum : (∑ i ∈ Finset.range N, μP (Fail i)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top μP (Fail i)
    have hreal : (μP (FailUpTo N)).toReal ≤ ∑ i ∈ Finset.range N, (μP (Fail i)).toReal := by
      calc (μP (FailUpTo N)).toReal
          ≤ (∑ i ∈ Finset.range N, μP (Fail i)).toReal := ENNReal.toReal_mono hfin_sum hsub
        _ = ∑ i ∈ Finset.range N, (μP (Fail i)).toReal :=
            ENNReal.toReal_sum fun i _ => measure_ne_top μP (Fail i)
    refine hreal.trans ((Finset.sum_le_sum fun i _ => ?_).trans (hsum N))
    exact trajLaw_epochDetFail_reactive_le hμ0 hμ1 hν0 hν1 i (hA i) (hq i) (hdom i)
      (hpr0 i) (hpr1 i) hpmin (hpr_lo i) (hs0 i) (hβ0 i) (hβ i)
  have hsurv_eq : SurviveForever Tf Wf qs νs prs As = ⋂ N : ℕ, (FailUpTo N)ᶜ := by
    ext ω
    simp only [SurviveForever, FailUpTo, Fail, Set.mem_iInter, Set.mem_compl_iff,
      Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, not_exists]
    exact ⟨fun h _ i _ => h i, fun h i => h (i + 1) i (Nat.lt_succ_self i)⟩
  rw [hsurv_eq]
  exact infinite_survival_of_prefix_bound μP hmUpTo hmono hε0 hε1 hpref

/-- A fully reactive open-world environment:
* `μ`: history-reactive pre-change observation law in every epoch;
* `advPost`: history-reactive post-change adversary choosing `θ₀ : Θ` at each change instant
  after seeing the complete trajectory history up to that change;
* `adv`: state- and clock-reacting component arrival adversary. -/
structure FullyReactiveEnv (Ω Θ Z : Type*) where
  μ : ℕ → List Ω → Ω → ℝ
  advPost : ℕ → List Ω → Θ
  adv : OSt Z → Option Z

/-- **Infinite-horizon survival against fully history-reactive adversaries:**
upgrades `InfiniteSurvival.exists_policy_forall_env_infinite_survival` from epoch-indexed
post-change sequences `θ₀ : ℕ → Θ` to arbitrary history-reactive post-change adversaries
`advPost : ℕ → List Ω → Θ`. One policy `π = (As, Wf)` achieves survival probability at least
`1 - ε` and eternal physical viability across every environment in the class. -/
theorem exists_policy_forall_fully_reactive_env_infinite_survival
    {Z Act U Θ_c Obs : Type*}
    {Tf : ℕ → ℕ} {qs : ℕ → List Ω → Ω → ℝ} {νs : ℕ → Θ → List Ω → Ω → ℝ} {prs : ℕ → Θ → ℝ}
    {s β pmin ε : ℝ}
    (hq : ∀ i h ω, 0 < qs i h ω)
    (hν0 : ∀ i θ h ω, 0 < νs i θ h ω) (hν1 : ∀ i θ h, ∑ ω, νs i θ h ω = 1)
    (hpr0 : ∀ i θ, 0 ≤ prs i θ) (hpr1 : ∀ i, ∑ θ, prs i θ ≤ 1)
    (hpmin : 0 < pmin) (hpr_lo : ∀ i θ, pmin ≤ prs i θ)
    (hs0 : 0 < s) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hβ : ∀ i θ h, ∑ ω, (qs i h ω) ^ s * (νs i θ h ω) ^ (1 - s) ≤ β)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (As : ℕ → ℝ) (Wf : ℕ → ℕ),
      (∀ i, 0 < As i) ∧
      ∀ (E : FullyReactiveEnv Ω Θ (Z × Θ_c × Set Θ_c))
        (hμ0 : ∀ i h ω, 0 ≤ E.μ i h ω) (hμ1 : ∀ i h, ∑ ω, E.μ i h ω = 1)
        (_hdom : ∀ i h ω, E.μ i h ω ≤ qs i h ω)
        (M : OModel (Z × Θ_c × Set Θ_c) Act U)
        {S : Θ_c → OWRV.RecursiveViability.Sys Z Act U} {obs : Θ_c → Z → Act → Obs}
        (_hS : M.S = beliefS S obs)
        {C : Set Θ_c → Θ_c → Set Z} {polB : Set Θ_c → Z → Act}
        (_hpol : M.pol = polFromBelief polB)
        (_hadv_eq : M.adv = E.adv)
        (_hK : ∀ B θ, θ ∈ B → C B θ ⊆ (S θ).K)
        (_hF : ∀ B θ, θ ∈ B → ∀ z ∈ C B θ, ∀ u ∈ (S θ).adm z,
          (S θ).F z (polB B z) u ∈ C (updB obs B z (polB B z) (obs θ z (polB B z))) θ)
        (_hret : ∀ idx xs, (M.retire idx xs).length ≤ M.m idx ∧ ∀ x ∈ M.retire idx xs, x ∈ xs)
        (_hinp : ∀ idx xs, (∀ x ∈ xs, x ∈ Cb C) → xs.length ≤ M.m idx →
          ∀ x ∈ xs, M.inp xs ∈ M.S.adm x)
        (_hadv : ∀ st, (∀ x ∈ st.xs, x ∈ Cb C) → ∀ x ∈ E.adv st, x ∈ Cb C)
        (_hc : 0 ≤ M.c) (_hT : ∀ i, 1 ≤ Tf i)
        (_hX : ∀ i, ((Wf i + 1 : ℕ) : ℝ) * ((M.q i + 1) * |M.v (i + 1) - M.v i|) ≤ M.X)
        (_ha : ∀ i, 0 ≤ ao M i)
        (_hab : ∀ i, ∀ k ≤ Wf i + 1, 0 ≤ (Tf i : ℝ) * ao M i + k * bo M i)
        {s₀ : OSt (Z × Θ_c × Set Θ_c)} (_h0 : s₀ ∈ Yo M (Cb C)),
        1 - ε ≤
          (trajLaw (epochLawReactive Tf Wf E.μ νs E.advPost)
            (epochLawReactive_nonneg hμ0 (fun j θ h ω => (hν0 j θ h ω).le))
            (epochLawReactive_sum hμ1 hν1)
            (SurviveForever Tf Wf qs νs prs As)).toReal ∧
        ∀ ω ∈ SurviveForever Tf Wf qs νs prs As,
          ∀ i : ℕ,
            OWRV.AgentChain.EpochSafe (oAgent M) (Tf i) (Wf i + 1) i
              (realizedDelay Tf Wf qs νs prs As ω i)
              (runV (oAgent M) Tf (fun j => Wf j + 1)
                (realizedDelay Tf Wf qs νs prs As ω) s₀ i) := by
  let As : ℕ → ℝ := fun i => 2 ^ (i + 2) / ε
  have hApos : ∀ i, 0 < As i := fun i => by unfold As; positivity
  have hW_ex : ∀ i : ℕ, ∃ W : ℕ,
      β ^ (W + 1) * ((As i / pmin) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) ^ s ≤
        ε / 2 ^ (i + 2) := by
    intro i
    set F : ℝ := ((As i / pmin) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) ^ s
    have hF : 0 < F := rpow_pos_of_pos (by have := hApos i; positivity) s
    rcases hβ0.lt_or_eq with hβp | hβz
    · obtain ⟨W, hW⟩ := exists_pow_lt_of_lt_one
        (show 0 < ε / 2 ^ (i + 2) / F by positivity) hβ1
      refine ⟨W, ?_⟩
      have hle : β ^ (W + 1) ≤ β ^ W := by
        rw [pow_succ]; nlinarith [pow_nonneg hβ0 W]
      have hmul : β ^ W * F < ε / 2 ^ (i + 2) := by
        have := (lt_div_iff₀ hF).mp hW; linarith
      nlinarith
    · refine ⟨0, ?_⟩
      rw [← hβz]; simp; positivity
  choose Wf hWf using hW_ex
  refine ⟨As, Wf, hApos, fun E hμ0 hμ1 hdom M S obs hS C polB hpol hadv_eq hK hF hret hinp hadv
      hc hT hX ha hab s₀ h0 => ?_⟩
  constructor
  · refine infinite_survival_prob_reactive hμ0 hμ1 hν0 hν1 hApos hq hdom hpr0 hpr1 hpmin hpr_lo
      (fun _ => hs0) (fun _ => hβ0) hβ hε0.le hε1 fun N => ?_
    have hterm : ∀ i, 1 / As i + β ^ (Wf i + 1) *
        ((As i / pmin) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) ^ s ≤
        ε * (1 / 2) ^ (i + 1) := by
      intro i
      have h1 : 1 / As i = ε / 2 ^ (i + 2) := by unfold As; field_simp
      have h2 := hWf i
      have hsum2 : ε / 2 ^ (i + 2) + ε / 2 ^ (i + 2) = ε * (1 / 2) ^ (i + 1) := by
        rw [div_pow, one_pow, pow_succ]; field_simp; ring
      linarith
    calc ∑ i ∈ range N, _ ≤ ∑ i ∈ range N, ε * (1 / 2) ^ (i + 1) :=
          sum_le_sum fun i _ => hterm i
      _ = ε / 2 * ∑ i ∈ range N, (1 / 2 : ℝ) ^ i := by
          rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; rw [pow_succ]; ring
      _ ≤ ε / 2 * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by positivity)
      _ = ε := by ring
  · intro ω hω i
    have hok := belief_ok hK hF (polB := polB)
    have hC : OCompOK M (Cb C) := by
      refine ⟨?_, ?_, hret, hinp, ?_⟩
      · rw [hS]; exact hok.1
      · rw [hS, hpol]; exact hok.2
      · rw [hadv_eq]; exact hadv
    have hcert : CertV (oAgent M) Tf (fun j => Wf j + 1) (fun _ => Yo M (Cb C)) :=
      certO hC hc hT hX ha hab
    have hd : ∀ j, realizedDelay Tf Wf qs νs prs As ω j ≤ Wf j + 1 := fun j => by
      have hj : ¬ epochDetFail Tf Wf qs νs prs As j ω := by
        simpa [SurviveForever] using Set.mem_iInter.mp hω j
      exact realizedDelay_le hj
    exact (runV_safe hcert h0 hd i).2

end ReactivePostAdversary

/-! ### 2. Concrete non-vacuous end-to-end instantiation -/

section ConcreteNonVacuous

/-- Constant binary pre-change envelope `9/16`, dominating every history-dependent pre-change
law whose probability of `true` stays inside `[7/16, 9/16]`. -/
noncomputable def concQ : ℕ → List Bool → Bool → ℝ := fun _ _ _ => 9 / 16

/-- Two candidate post-change binary channels: skewed strongly toward `false` (`θ = 0`)
or toward `true` (`θ = 1`). -/
noncomputable def concNu : ℕ → Fin 2 → List Bool → Bool → ℝ :=
  fun _ θ _ b => if θ = 0 then (if b then 1 / 16 else 15 / 16) else (if b then 15 / 16 else 1 / 16)

/-- Uniform prior over the two post-change regimes. -/
noncomputable def concPr : ℕ → Fin 2 → ℝ := fun _ _ => 1 / 2

private theorem conc_chernoff_le (i : ℕ) (θ : Fin 2) (h : List Bool) :
    ∑ b : Bool, (concQ i h b) ^ (1 / 2 : ℝ) * (concNu i θ h b) ^ (1 - (1 / 2 : ℝ)) ≤ 15 / 16 := by
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  simp only [Fintype.sum_bool, ← Real.sqrt_eq_rpow, concQ, concNu]
  have h9 : Real.sqrt (9 / 16 : ℝ) = 3 / 4 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have h1 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have h15 : Real.sqrt (15 / 16 : ℝ) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  fin_cases θ
  · simp only [Fin.zero_eta, Fin.isValue, Bool.false_eq_true, ↓reduceIte]
    rw [h9, h1]; linarith
  · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, Bool.false_eq_true, ↓reduceIte]
    rw [h9, h1]; linarith

private theorem pow_mul_le_decay (n : ℕ) :
    (15 / 16 : ℝ) ^ n * (n : ℝ) ≤ 31 * (30 / 31 : ℝ) ^ n := by
  have hbern : 1 + (n : ℝ) * (1 / 31 : ℝ) ≤ (1 + (1 / 31 : ℝ)) ^ n :=
    one_add_mul_le_pow (by norm_num) n
  have hn : (n : ℝ) ≤ 31 * (32 / 31 : ℝ) ^ n := by
    have h32 : (1 : ℝ) + 1 / 31 = 32 / 31 := by norm_num
    rw [h32] at hbern; linarith
  have hmul := mul_le_mul_of_nonneg_left hn (pow_nonneg (by norm_num : (0 : ℝ) ≤ 15 / 16) n)
  have hprod : (15 / 16 : ℝ) ^ n * (31 * (32 / 31 : ℝ) ^ n) = 31 * (30 / 31 : ℝ) ^ n := by
    have h1 : (15 / 16 : ℝ) * (32 / 31) = 30 / 31 := by norm_num
    rw [← h1, mul_pow]; ring
  linarith

/-- **Explicit restricted-class non-vacuity witness (only free scalar parameter `ε ∈ (0, 1]`):**
there exists a concrete policy `(As, Wf)` and boom/bust schedule `(Tf, δ)` such that for **every**
fully reactive environment `E` whose:
1. history-dependent pre-change law stays anywhere in `[7/16, 9/16]` (`uncountable family`),
2. history-reactive post-change adversary picks `advPost i h_chg ∈ Fin 2` at each change instant,
3. state- and clock-reacting arrival adversary offers 3-type hidden newcomers `((0, true), θ, univ)`:

the class is nonempty (e.g. constant pre-change probability `1/2`, constant post-change regime `0`,
and no arrivals), and the Ionescu–Tulcea measure on `ℕ → Bool` gives `SurviveForever` probability at least `1 - ε`,
and every surviving trajectory keeps the full boom/bust open-world agent (2-step belief inference,
cap shrinking `3 → 1` with retirement, reserve, unmet demand) viable at every step forever. -/
theorem concrete_infinite_survival_instance {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (As : ℕ → ℝ) (Wf Tf : ℕ → ℕ) (δ : ℕ → ℝ),
      (∀ i, 0 < As i) ∧ (∀ i, 0 < δ i) ∧
      ∀ (E : FullyReactiveEnv Bool (Fin 2) ((ℕ × Bool) × Fin 3 × Set (Fin 3)))
        (_hμ_lo : ∀ i h, 7 / 16 ≤ E.μ i h true)
        (_hμ_hi : ∀ i h, E.μ i h true ≤ 9 / 16)
        (_hμ_comp : ∀ i h, E.μ i h false = 1 - E.μ i h true)
        (_hadv : ∀ s x, x ∈ E.adv s → x.1 = (0, true) ∧ x.2.2 = Set.univ),
        ∃ (hP0 : ∀ h ω, 0 ≤ epochLawReactive Tf Wf E.μ concNu E.advPost h ω)
          (hP1 : ∀ h, ∑ ω, epochLawReactive Tf Wf E.μ concNu E.advPost h ω = 1),
          1 - ε ≤ (trajLaw (epochLawReactive Tf Wf E.μ concNu E.advPost) hP0 hP1
            (SurviveForever Tf Wf concQ concNu concPr As)).toReal ∧
          ∀ ω ∈ SurviveForever Tf Wf concQ concNu concPr As,
            ∀ i : ℕ,
              OWRV.AgentChain.EpochSafe (oAgent (instO (oscV δ) E.adv)) (Tf i) (Wf i + 1) i
                (realizedDelay Tf Wf concQ concNu concPr As ω i)
                (runV (oAgent (instO (oscV δ) E.adv)) Tf (fun j => Wf j + 1)
                  (realizedDelay Tf Wf concQ concNu concPr As ω) ⟨0, 0, [], 0⟩ i) := by
  let As : ℕ → ℝ := fun i => 2 ^ (i + 2) / ε
  have hApos : ∀ i, 0 < As i := fun i => by unfold As; positivity
  have hW_raw : ∀ i : ℕ, ∃ n : ℕ,
      (30 / 31 : ℝ) ^ n < (ε / 2 ^ (i + 2)) / (155 * Real.sqrt (2 * As i)) := fun i => by
    have hsqrt : 0 < Real.sqrt (2 * As i) := Real.sqrt_pos.mpr (by have := hApos i; positivity)
    exact exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  choose Wraw hWraw using hW_raw
  let Wf : ℕ → ℕ := Nat.rec (Wraw 0) (fun i prev => max prev (Wraw (i + 1)))
  have hW_ge : ∀ i, Wraw i ≤ Wf i := fun i => by
    cases i with
    | zero => exact le_rfl
    | succ i => exact le_max_right _ _
  have hW_mono : ∀ i, Wf i ≤ Wf (i + 1) := fun i => le_max_left _ _
  let Tf : ℕ → ℕ := fun i => 3 * (Wf i + 1)
  let δ : ℕ → ℝ := fun i => 1 / (10 * ((Wf i + 1 : ℕ) : ℝ))
  have hδ0 : ∀ i, 0 < δ i := fun i => by unfold δ; positivity
  have hδ1 : ∀ i, δ i ≤ 1 / 10 := fun i => by
    unfold δ
    have h1 : (1 : ℝ) ≤ ((Wf i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (Wf i)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hδdec : ∀ i, δ (i + 1) ≤ δ i := fun i => by
    unfold δ
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have hle : ((Wf i + 1 : ℕ) : ℝ) ≤ ((Wf (i + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (hW_mono i)
    linarith
  have hjump : ∀ i, 4 * ((Wf i + 1 : ℕ) : ℝ) * δ i ≤ 1 := fun i => by
    unfold δ
    have hne : ((Wf i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcalc : 4 * ((Wf i + 1 : ℕ) : ℝ) * (1 / (10 * ((Wf i + 1 : ℕ) : ℝ))) = 2 / 5 := by
      field_simp; ring
    rw [hcalc]; norm_num
  refine ⟨As, Wf, Tf, δ, hApos, hδ0, fun E hμ_lo hμ_hi hμ_comp hadv => ?_⟩
  have hμ0 : ∀ i h b, 0 ≤ E.μ i h b := fun i h b => by
    cases b
    · rw [hμ_comp i h]; linarith [hμ_hi i h]
    · linarith [hμ_lo i h]
  have hμ1 : ∀ i h, ∑ b : Bool, E.μ i h b = 1 := fun i h => by
    simp only [Fintype.sum_bool, hμ_comp i h]; ring
  have hdom : ∀ i h b, E.μ i h b ≤ concQ i h b := fun i h b => by
    unfold concQ
    cases b
    · rw [hμ_comp i h]; linarith [hμ_lo i h]
    · exact hμ_hi i h
  have hν0 : ∀ i θ h b, 0 < concNu i θ h b := fun i θ h b => by
    unfold concNu; fin_cases θ <;> cases b <;> norm_num
  have hν1 : ∀ i θ h, ∑ b : Bool, concNu i θ h b = 1 := fun i θ h => by
    simp only [Fintype.sum_bool, concNu]; fin_cases θ <;> norm_num
  have hP0 := epochLawReactive_nonneg (Tf := Tf) (Wf := Wf) (advPost := E.advPost)
    hμ0 (fun j θ h b => (hν0 j θ h b).le)
  have hP1 := epochLawReactive_sum (Tf := Tf) (Wf := Wf) (advPost := E.advPost) hμ1 hν1
  refine ⟨hP0, hP1, ?_, ?_⟩
  · refine infinite_survival_prob_reactive hμ0 hμ1 hν0 hν1 hApos
      (fun _ _ _ => by unfold concQ; norm_num) hdom
      (fun _ _ => by unfold concPr; norm_num)
      (fun _ => by simp [concPr])
      (by norm_num : (0 : ℝ) < 1 / 2)
      (fun _ _ => by unfold concPr; norm_num)
      (fun _ => (by norm_num : (0 : ℝ) < 1 / 2))
      (fun _ => (by norm_num : (0 : ℝ) ≤ 15 / 16))
      conc_chernoff_le hε0.le hε1 fun N => ?_
    have hterm : ∀ i, 1 / As i + (15 / 16 : ℝ) ^ (Wf i + 1) *
        ((As i / (1 / 2 : ℝ)) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) ^ (1 / 2 : ℝ) ≤
        ε * (1 / 2) ^ (i + 1) := by
      intro i
      set k : ℕ := Wf i + 1
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_pos (Wf i)
      have hTf_eq : (Tf i : ℝ) = 3 * (k : ℝ) := by unfold Tf k; push_cast; ring
      have hprod_le : (As i / (1 / 2 : ℝ)) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2) ≤
          (2 * As i) * (5 * (k : ℝ)) ^ 2 := by
        rw [hTf_eq]
        have hA2 : As i / (1 / 2 : ℝ) = 2 * As i := by ring
        rw [hA2]
        have hq : (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) ≤ (5 * (k : ℝ)) ^ 2 := by nlinarith
        nlinarith [hApos i]
      have hsqrt_le : ((As i / (1 / 2 : ℝ)) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) ^ (1 / 2 : ℝ) ≤
          Real.sqrt (2 * As i) * (5 * (k : ℝ)) := by
        rw [← Real.sqrt_eq_rpow]
        calc Real.sqrt ((As i / (1 / 2 : ℝ)) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2))
            ≤ Real.sqrt ((2 * As i) * (5 * (k : ℝ)) ^ 2) := Real.sqrt_le_sqrt hprod_le
          _ = Real.sqrt (2 * As i) * Real.sqrt ((5 * (k : ℝ)) ^ 2) :=
              Real.sqrt_mul (by have := hApos i; positivity) _
          _ = Real.sqrt (2 * As i) * (5 * (k : ℝ)) := by
              rw [Real.sqrt_sq (by positivity)]
      have hdec := pow_mul_le_decay k
      have hpow_mono : (30 / 31 : ℝ) ^ k ≤ (30 / 31 : ℝ) ^ (Wraw i) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := hW_ge i; omega)
      have hWlt := (lt_div_iff₀ (by
        have : 0 < Real.sqrt (2 * As i) := Real.sqrt_pos.mpr (by have := hApos i; positivity)
        positivity)).mp (hWraw i)
      have h2 : (15 / 16 : ℝ) ^ k *
          ((As i / (1 / 2 : ℝ)) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) ^ (1 / 2 : ℝ) ≤
          ε / 2 ^ (i + 2) := by
        calc (15 / 16 : ℝ) ^ k *
              ((As i / (1 / 2 : ℝ)) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) ^ (1 / 2 : ℝ)
            ≤ (15 / 16 : ℝ) ^ k * (Real.sqrt (2 * As i) * (5 * (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
          _ = 5 * Real.sqrt (2 * As i) * ((15 / 16 : ℝ) ^ k * (k : ℝ)) := by ring
          _ ≤ 5 * Real.sqrt (2 * As i) * (31 * (30 / 31 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left hdec (by positivity)
          _ = (30 / 31 : ℝ) ^ k * (155 * Real.sqrt (2 * As i)) := by ring
          _ ≤ (30 / 31 : ℝ) ^ (Wraw i) * (155 * Real.sqrt (2 * As i)) :=
              mul_le_mul_of_nonneg_right hpow_mono (by positivity)
          _ ≤ ε / 2 ^ (i + 2) := hWlt.le
      have h1 : 1 / As i = ε / 2 ^ (i + 2) := by unfold As; field_simp
      have hsum2 : ε / 2 ^ (i + 2) + ε / 2 ^ (i + 2) = ε * (1 / 2) ^ (i + 1) := by
        rw [div_pow, one_pow, pow_succ]; field_simp; ring
      linarith
    calc ∑ i ∈ range N, _ ≤ ∑ i ∈ range N, ε * (1 / 2) ^ (i + 1) :=
          sum_le_sum fun i _ => hterm i
      _ = ε / 2 * ∑ i ∈ range N, (1 / 2 : ℝ) ^ i := by
          rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; rw [pow_succ]; ring
      _ ≤ ε / 2 * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by positivity)
      _ = ε := by ring
  · -- Physical boom/bust agent stays inside Ko forever along every surviving trajectory
    have hok := multistep_beats_onestep.2
    have hao : ∀ i, (i % 2 = 0 → ao (instO (oscV δ) E.adv) i = 2 * δ i) ∧
        (i % 2 ≠ 0 → ao (instO (oscV δ) E.adv) i = 4 / 5 - 2 * δ i) := fun i => by
      constructor
      · intro hev; simp only [ao, Bo, instO, oscV, hev, ↓reduceIte]; ring
      · intro hodd; simp only [ao, Bo, instO, oscV, hodd, ↓reduceIte]; ring
    have hbo : ∀ i, (i % 2 = 0 → bo (instO (oscV δ) E.adv) i = -(4 * δ (i + 1) + 2 * δ i)) ∧
        (i % 2 ≠ 0 → bo (instO (oscV δ) E.adv) i = 4 / 5 + 4 * δ (i + 1) + 2 * δ i) := fun i => by
      constructor
      · intro hev
        have hodd : (i + 1) % 2 ≠ 0 := by omega
        simp only [bo, Bo, instO, oscV, hev, hodd, ↓reduceIte]; ring
      · intro hodd
        have hev : (i + 1) % 2 = 0 := by omega
        simp only [bo, Bo, instO, oscV, hev, hodd, ↓reduceIte]; ring
    have hC : OCompOK (instO (oscV δ) E.adv) (Cb threeC) := by
      refine ⟨hok.1, hok.2, fun idx xs => ⟨by simp [instO], fun x hx => List.mem_of_mem_take hx⟩,
        fun _ _ _ _ _ _ => trivial, fun s _ x hx => ?_⟩
      obtain ⟨h1, h2⟩ := hadv s x hx
      refine ⟨by rw [h2]; trivial, ?_, ?_, ?_⟩
      · simp [h1]
      · intro h; simp [h1] at h
      · intro h; simp [h1] at h
    have hcert : CertV (oAgent (instO (oscV δ) E.adv)) Tf (fun j => Wf j + 1)
        (fun _ => Yo (instO (oscV δ) E.adv) (Cb threeC)) := by
      refine certO hC (by simp [instO]) (fun i => by unfold Tf; omega)
        (fun i => ?_) (fun i => ?_) (fun i k hk => ?_)
      · have hdiff : |oscV δ (i + 1) - oscV δ i| = δ (i + 1) + δ i := by
          have hpos : 0 ≤ δ (i + 1) + δ i := by linarith [hδ0 i, hδ0 (i + 1)]
          by_cases hev : i % 2 = 0
          · have hodd : (i + 1) % 2 ≠ 0 := by omega
            simp only [oscV, hev, hodd, ↓reduceIte]
            rw [show (3 / 20 - δ (i + 1)) - (3 / 20 + δ i) = -(δ (i + 1) + δ i) by ring,
              abs_neg, abs_of_nonneg hpos]
          · have hev1 : (i + 1) % 2 = 0 := by omega
            simp only [oscV, hev, hev1, ↓reduceIte]
            rw [show (3 / 20 + δ (i + 1)) - (3 / 20 - δ i) = δ (i + 1) + δ i by ring,
              abs_of_nonneg hpos]
        simp only [instO, hdiff]
        have hle : δ (i + 1) + δ i ≤ 2 * δ i := by linarith [hδdec i]
        have hW0 : (0 : ℝ) ≤ ((Wf i + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hmul : ((Wf i + 1 : ℕ) : ℝ) * (2 * (δ (i + 1) + δ i)) ≤
            4 * ((Wf i + 1 : ℕ) : ℝ) * δ i := by nlinarith
        push_cast at hmul ⊢
        have hj := hjump i; push_cast at hj
        linarith
      · by_cases hev : i % 2 = 0
        · rw [(hao i).1 hev]; linarith [hδ0 i]
        · rw [(hao i).2 hev]; linarith [hδ1 i]
      · have hk' : (k : ℝ) ≤ ((Wf i + 1 : ℕ) : ℝ) := by exact_mod_cast hk
        have hT' : (3 : ℝ) * ((Wf i + 1 : ℕ) : ℝ) ≤ (Tf i : ℝ) := by unfold Tf; push_cast; linarith
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        by_cases hev : i % 2 = 0
        · rw [(hao i).1 hev, (hbo i).1 hev]
          have hd0 := hδ0 i; have hd1 := hδdec i
          have h1 : 6 * ((Wf i + 1 : ℕ) : ℝ) * δ i ≤ (Tf i : ℝ) * (2 * δ i) := by nlinarith
          have h2 : (k : ℝ) * (4 * δ (i + 1) + 2 * δ i) ≤ 6 * ((Wf i + 1 : ℕ) : ℝ) * δ i := by
            nlinarith
          linarith
        · rw [(hao i).2 hev, (hbo i).2 hev]
          have ha_pos : 0 ≤ 4 / 5 - 2 * δ i := by linarith [hδ1 i]
          have hb_pos : 0 ≤ 4 / 5 + 4 * δ (i + 1) + 2 * δ i := by linarith [hδ0 i, hδ0 (i + 1)]
          nlinarith
    intro ω hω i
    have hd : ∀ j, realizedDelay Tf Wf concQ concNu concPr As ω j ≤ Wf j + 1 := fun j => by
      have hj : ¬ epochDetFail Tf Wf concQ concNu concPr As j ω := by
        simpa [SurviveForever] using Set.mem_iInter.mp hω j
      exact realizedDelay_le hj
    exact (runV_safe hcert ⟨by simp [instO], le_rfl, by simp⟩ hd i).2

end ConcreteNonVacuous

/-! ### 3. Sharpness and failure-mode boundaries -/

section SharpnessBoundaries

variable {Ω : Type*} [Fintype Ω]

/-- **Zero separation (`μ = ν`, `β = 1`):** when pre- and post-change laws coincide, `chernZ μ μ s = 1`
for every `s`, and every sequential stopping rule has total error `1` (hence worst-case error
at least `1/2`) regardless of horizon `n`. -/
theorem zero_separation_floor {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hμ1 : ∑ ω, μ ω = 1) (s : ℝ) :
    chernZ μ μ s = 1 ∧
    ∀ (n : ℕ) (stop : List Ω → ℝ),
      seqFireP μ stop n [] + seqQuietP μ stop n [] = 1 ∧
      (1 / 2 : ℝ) ≤ max (seqFireP μ stop n []) (seqQuietP μ stop n []) := by
  refine ⟨?_, fun n stop => ?_⟩
  · unfold chernZ
    have hterm : ∀ ω, (μ ω) ^ (1 - s) * (μ ω) ^ s = μ ω := fun ω => by
      rw [← rpow_add (hμ ω), sub_add_cancel, rpow_one]
    simp_rw [hterm]
    exact hμ1
  · have hsum := seqFire_add_quiet hμ1 stop n []
    refine ⟨hsum, ?_⟩
    have h1 := le_max_left (seqFireP μ stop n []) (seqQuietP μ stop n [])
    have h2 := le_max_right (seqFireP μ stop n []) (seqQuietP μ stop n [])
    linarith

/-- **Required window scales as `1 / log(1/ρ)` as separation vanishes (`ρ → 1⁻`):**
for any history-dependent laws `(μ, ν)` with per-step Bhattacharyya overlap at least `ρ ∈ (0, 1)`,
any randomized adaptive sensing-and-switching policy using at most `W` observations with total
error at most `ε ∈ (0, 1/2)` must satisfy `log(1 / (2 ε)) / (2 log(1 / ρ)) ≤ W`. -/
theorem vanishing_separation_window_lower {μ ν : List Ω → Ω → ℝ}
    (hμ : ∀ h ω, 0 < μ h ω) (hν : ∀ h ω, 0 < ν h ω)
    (hμ1 : ∀ h, ∑ ω, μ h ω = 1) (hν1 : ∀ h, ∑ ω, ν h ω = 1)
    {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hρ : ∀ h, ρ ≤ ∑ ω, Real.sqrt (μ h ω * ν h ω))
    {pol : RandPolicy Ω} (hpol : ValidPolicy pol) (H W : ℕ)
    (herr : rFireP μ pol H W [] + rQuietP ν pol H W [] ≤ ε) :
    Real.log (1 / (2 * ε)) / (2 * Real.log (1 / ρ)) ≤ (W : ℝ) := by
  have hlow := rand_lower_w hμ hν hμ1 hν1 hρ0.le hρ1.le hρ hpol H W [] 1 1 zero_lt_one zero_lt_one
  have hpow_le : ρ ^ (2 * W) ≤ 2 * ε := by linarith
  have hlog : Real.log (ρ ^ (2 * W)) ≤ Real.log (2 * ε) :=
    Real.log_le_log (pow_pos hρ0 _) hpow_le
  rw [Real.log_pow] at hlog
  have hlog_inv_ρ : Real.log (1 / ρ) = -Real.log ρ := by rw [one_div, Real.log_inv]
  have hlog_inv_ε : Real.log (1 / (2 * ε)) = -Real.log (2 * ε) := by rw [one_div, Real.log_inv]
  have hlog_ρ_pos : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ0).mpr hρ1)
  rw [div_le_iff₀ (by positivity), hlog_inv_ρ, hlog_inv_ε]
  push_cast at hlog
  linarith

/-- **Window blow-up as `ρ → 1⁻`:** for every finite observation budget `M` and target total
error `ε ∈ (0, 1/2)`, there exists `ρ₀ ∈ (0, 1)` such that whenever `ρ ∈ (ρ₀, 1)`, no randomized
adaptive policy using at most `M` observations can achieve total error at most `ε`. -/
theorem vanishing_separation_blowup (M : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧
      ∀ {μ ν : List Ω → Ω → ℝ} {ρ : ℝ},
        (∀ h ω, 0 < μ h ω) → (∀ h ω, 0 < ν h ω) →
        (∀ h, ∑ ω, μ h ω = 1) → (∀ h, ∑ ω, ν h ω = 1) →
        ρ₀ < ρ → ρ < 1 →
        (∀ h, ρ ≤ ∑ ω, Real.sqrt (μ h ω * ν h ω)) →
        ∀ {pol : RandPolicy Ω}, ValidPolicy pol → ∀ H W, W ≤ M →
          ε < rFireP μ pol H W [] + rQuietP ν pol H W [] := by
  set e : ℝ := 1 / (2 * ((M : ℝ) + 1))
  have he : 0 < e := by unfold e; positivity
  have h2ε0 : 0 < 2 * ε := by linarith
  have h2ε1 : 2 * ε < 1 := by linarith
  set ρ₀ : ℝ := (2 * ε) ^ e
  have hρ₀0 : 0 < ρ₀ := rpow_pos_of_pos h2ε0 e
  have hρ₀1 : ρ₀ < 1 := rpow_lt_one h2ε0.le h2ε1 he
  refine ⟨ρ₀, hρ₀0, hρ₀1, fun {μ ν ρ} hμ hν hμ1 hν1 hρgt hρ1 hρ {pol} hpol H W hWM => ?_⟩
  have hρ0 : 0 < ρ := hρ₀0.trans hρgt
  have hpow_gt : ρ₀ ^ (2 * (M + 1)) < ρ ^ (2 * (M + 1)) :=
    pow_lt_pow_left₀ hρgt hρ₀0.le (by omega)
  have hρ₀_pow : ρ₀ ^ (2 * (M + 1)) = 2 * ε := by
    unfold ρ₀
    rw [← rpow_natCast, ← rpow_mul h2ε0.le]
    have hmul : e * ((2 * (M + 1) : ℕ) : ℝ) = 1 := by
      unfold e; push_cast; field_simp
    rw [hmul, rpow_one]
  have hmono : ρ ^ (2 * (M + 1)) ≤ ρ ^ (2 * W) :=
    pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
  have hlow := rand_lower_w hμ hν hμ1 hν1 hρ0.le hρ1.le hρ hpol H W [] 1 1 zero_lt_one zero_lt_one
  linarith

/-- **No positive prior floor on countable `Θ = ℕ`:** every non-negative summable prior `pr` on
`ℕ` with partial sums at most `1` takes values at most `1/N` among the first `N` hypotheses. -/
theorem countable_prior_floor_vanishes {pr : ℕ → ℝ}
    (hpr1 : ∀ N, ∑ θ ∈ range N, pr θ ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    ∃ θ < N, pr θ ≤ 1 / (N : ℝ) := by
  by_contra h
  push Not at h
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hlt : ∑ _θ ∈ range N, (1 / (N : ℝ)) < ∑ θ ∈ range N, pr θ :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
      fun θ hθ => h θ (Finset.mem_range.mp hθ)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div_cancel hNpos.ne'] at hlt
  linarith [hpr1 N]

/-- **Consequence for mixture detection on `Θ = ℕ`:** without a positive prior floor, for any
fixed window `W`, threshold `A > 0`, separation `β > 0`, and target `δ > 0`, there is a candidate
hypothesis `θ₀ : ℕ` whose miss-bound penalty `β^(W+1) · (A / pr θ₀)^s` exceeds `δ`. -/
theorem countable_prior_window_unbounded {pr : ℕ → ℝ}
    (hpr_pos : ∀ θ, 0 < pr θ) (hpr1 : ∀ N, ∑ θ ∈ range N, pr θ ≤ 1)
    {A β s δ : ℝ} (hA : 0 < A) (hβ : 0 < β) (hs : 0 < s) (hδ : 0 < δ) (W : ℕ) :
    ∃ θ₀ : ℕ, δ < β ^ (W + 1) * (A / pr θ₀) ^ s := by
  set target : ℝ := (δ / β ^ (W + 1)) ^ (1 / s)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (target / A)
  set N : ℕ := max 1 N0
  have hN1 : 1 ≤ N := le_max_left 1 N0
  obtain ⟨θ₀, -, hle⟩ := countable_prior_floor_vanishes hpr1 hN1
  refine ⟨θ₀, ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hN_gt : target / A < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast le_max_right 1 N0)
  have hAN : target < A * (N : ℝ) := by linarith [(div_lt_iff₀ hA).mp hN_gt]
  have hdiv_ge : A * (N : ℝ) ≤ A / pr θ₀ := by
    have h1 : 1 / (1 / (N : ℝ)) ≤ 1 / pr θ₀ :=
      div_le_div_of_nonneg_left zero_le_one (hpr_pos θ₀) hle
    rw [one_div_one_div] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hA.le
    simpa [div_eq_mul_inv] using h2
  have hlt_base : target < A / pr θ₀ := lt_of_lt_of_le hAN hdiv_ge
  have ht_nn : 0 ≤ target := by unfold target; positivity
  have hrpow_lt : target ^ s < (A / pr θ₀) ^ s := rpow_lt_rpow ht_nn hlt_base hs
  have ht_pow : target ^ s = δ / β ^ (W + 1) := by
    unfold target
    rw [← rpow_mul (by positivity), one_div_mul_cancel hs.ne', rpow_one]
  rw [ht_pow] at hrpow_lt
  have hmul := mul_lt_mul_of_pos_left hrpow_lt (pow_pos hβ (W + 1))
  rw [mul_div_cancel₀ _ (pow_pos hβ (W + 1)).ne'] at hmul
  exact hmul

/-- **Reserve deficit breaks viability even with zero detection delay (`d = 0`):**
if the matched block surplus is negative (`ao M i < 0`) and the agent holds `M.m i` components
without retirement, then holding regime `i` forever eventually exhausts the reserve. -/
theorem reserve_deficit_breaks_viability {Z Act U : Type*} {M : OModel Z Act U}
    (hc : 0 ≤ M.c) {i : ℕ} (hnoret : ∀ xs, M.retire i xs = xs)
    {s : OSt Z} (hlen : s.xs.length = M.m i) (hdef : ao M i < 0) :
    ∃ j : ℕ, ((oAgent M).hold i)^[j] s ∉ Ko M := by
  refine retire_necessary (M := M) hc hnoret ?_
  unfold ao Bo at hdef
  rw [hlen]
  exact hdef

/-- **Demand jump exceeding tolerance breaks physical viability even on a fixed blind delay `d`:**
if demand rises (`M.v i < M.v (i + 1)`) and `d` blind sensing blocks accumulate unmet demand
strictly above `M.X`, then the agent exits `Ko M` after `d` blind blocks regardless of its
detector or reserve. -/
theorem jump_exceeds_tolerance_breaks_viability {Z Act U : Type*} {M : OModel Z Act U}
    {i d : ℕ} (hrise : M.v i < M.v (i + 1)) {s : OSt Z} (he0 : 0 ≤ s.e)
    (hbig : M.X < (d : ℝ) * ((M.q i : ℝ) + 1) * (M.v (i + 1) - M.v i)) :
    ((oAgent M).blind i)^[d] s ∉ Ko M := by
  have hnot : ¬ M.v (i + 1) ≤ M.v i := not_le.mpr hrise
  have hstep_e : ∀ (sn : Bool) (u : OSt Z),
      (stepO M i sn (M.v i) (M.v (i + 1)) u).e = u.e + (M.v (i + 1) - M.v i) := fun sn u => by
    simp [stepO, hnot]
  have hquiet_e : ∀ (j : ℕ) (u : OSt Z),
      ((stepO M i false (M.v i) (M.v (i + 1)))^[j] u).e =
        u.e + (j : ℝ) * (M.v (i + 1) - M.v i) := by
    intro j
    induction j with
    | zero => intro u; simp
    | succ j ih =>
      intro u
      rw [Function.iterate_succ_apply', hstep_e, ih]
      push_cast; ring
  have hblk_e : ∀ u : OSt Z,
      (blkO M i (M.q i) (M.v i) (M.v (i + 1)) u).e =
        u.e + ((M.q i : ℝ) + 1) * (M.v (i + 1) - M.v i) := fun u => by
    unfold blkO
    rw [hstep_e, hquiet_e]
    ring
  have hiter_e : ∀ (j : ℕ) (u : OSt Z),
      ((blkO M i (M.q i) (M.v i) (M.v (i + 1)))^[j] u).e =
        u.e + (j : ℝ) * ((M.q i : ℝ) + 1) * (M.v (i + 1) - M.v i) := by
    intro j
    induction j with
    | zero => intro u; simp
    | succ j ih =>
      intro u
      rw [Function.iterate_succ_apply', hblk_e, ih]
      push_cast; ring
  intro hmem
  have habs : |(((oAgent M).blind i)^[d] s).e| ≤ M.X := hmem.1
  have heq : (((oAgent M).blind i)^[d] s).e =
      s.e + (d : ℝ) * ((M.q i : ℝ) + 1) * (M.v (i + 1) - M.v i) := hiter_e d s
  have hle := (abs_le.mp habs).2
  linarith

end SharpnessBoundaries

/-! ### 4. Countable observation alphabets (`ℕ`): finite binning vs. blind fibers -/

section CountableAlphabetBinning

/-- Pushforward of a countable-alphabet weight function `P : ℕ → ℝ` through a finite binning
`φ : ℕ → Fin K`. -/
noncomputable def pushLaw {K : ℕ} (φ : ℕ → Fin K) (P : ℕ → ℝ) (k : Fin K) : ℝ :=
  ∑' n : ℕ, if φ n = k then P n else 0

theorem pushLaw_nonneg {K : ℕ} (φ : ℕ → Fin K) {P : ℕ → ℝ} (hP0 : ∀ n, 0 ≤ P n) (k : Fin K) :
    0 ≤ pushLaw φ P k := by
  unfold pushLaw
  exact tsum_nonneg fun n => by split_ifs <;> [exact hP0 n; exact le_rfl]

theorem pushLaw_sum {K : ℕ} (φ : ℕ → Fin K) {P : ℕ → ℝ}
    (hP0 : ∀ n, 0 ≤ P n) (hP1 : HasSum P 1) :
    ∑ k : Fin K, pushLaw φ P k = 1 := by
  have hsum_k : ∀ k : Fin K, Summable (fun n : ℕ => if φ n = k then P n else 0) := fun k =>
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> [exact hP0 n; exact le_rfl])
      (fun n => by split_ifs <;> [exact le_rfl; exact hP0 n]) hP1.summable
  unfold pushLaw
  rw [← Summable.tsum_finsetSum (fun k _ => hsum_k k)]
  have hpt : ∀ n : ℕ, (∑ k : Fin K, if φ n = k then P n else 0) = P n := fun n => by
    simp [Finset.sum_ite_eq]
  simp_rw [hpt]
  exact hP1.tsum_eq

theorem pushLaw_mono {K : ℕ} (φ : ℕ → Fin K) {P Q : ℕ → ℝ}
    (hP0 : ∀ n, 0 ≤ P n) (hQsum : Summable Q) (hle : ∀ n, P n ≤ Q n) (k : Fin K) :
    pushLaw φ P k ≤ pushLaw φ Q k := by
  have hQ0 : ∀ n, 0 ≤ Q n := fun n => (hP0 n).trans (hle n)
  have hsumP : Summable (fun n : ℕ => if φ n = k then P n else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> [exact hP0 n; exact le_rfl])
      (fun n => by split_ifs <;> [exact hle n; exact hQ0 n]) hQsum
  have hsumQ : Summable (fun n : ℕ => if φ n = k then Q n else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> [exact hQ0 n; exact le_rfl])
      (fun n => by split_ifs <;> [exact le_rfl; exact hQ0 n]) hQsum
  unfold pushLaw
  exact hsumP.tsum_le_tsum (fun n => by split_ifs <;> [exact hle n; exact le_rfl]) hsumQ

/-- **Positive countable-alphabet reduction via finite binning:**
when raw observations live in `ℕ` with summable envelope `q_raw` and candidate laws `ν_raw`,
pushing forward through any finite binning `φ : ℕ → Fin K` that preserves positive binned support
and uniform Chernoff separation `β < 1` yields a single policy `(As, Wf)` achieving infinite-horizon
survival probability at least `1 - ε` and eternal physical viability across every dominated
reactive `ℕ`-alphabet environment. -/
theorem binned_infinite_survival {K : ℕ} {Θ Z Act U Θ_c Obs : Type*} [Fintype Θ]
    (φ : ℕ → Fin K)
    {Tf : ℕ → ℕ}
    {q_raw : ℕ → List (Fin K) → ℕ → ℝ}
    {ν_raw : ℕ → Θ → List (Fin K) → ℕ → ℝ}
    {prs : ℕ → Θ → ℝ}
    {s β pmin ε : ℝ}
    (hq_sum : ∀ i h, Summable (q_raw i h))
    (hq_pos : ∀ i h k, 0 < pushLaw φ (q_raw i h) k)
    (hν_nonneg : ∀ i θ h n, 0 ≤ ν_raw i θ h n)
    (hν_sum : ∀ i θ h, HasSum (ν_raw i θ h) 1)
    (hν_pos : ∀ i θ h k, 0 < pushLaw φ (ν_raw i θ h) k)
    (hpr0 : ∀ i θ, 0 ≤ prs i θ) (hpr1 : ∀ i, ∑ θ, prs i θ ≤ 1)
    (hpmin : 0 < pmin) (hpr_lo : ∀ i θ, pmin ≤ prs i θ)
    (hs0 : 0 < s) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hβ : ∀ i θ h, ∑ k : Fin K,
      (pushLaw φ (q_raw i h) k) ^ s * (pushLaw φ (ν_raw i θ h) k) ^ (1 - s) ≤ β)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (As : ℕ → ℝ) (Wf : ℕ → ℕ),
      (∀ i, 0 < As i) ∧
      ∀ (μ_raw : ℕ → List (Fin K) → ℕ → ℝ)
        (advPost : ℕ → List (Fin K) → Θ)
        (adv : OSt (Z × Θ_c × Set Θ_c) → Option (Z × Θ_c × Set Θ_c))
        (_hμ0 : ∀ i h n, 0 ≤ μ_raw i h n)
        (_hμ1 : ∀ i h, HasSum (μ_raw i h) 1)
        (_hdom : ∀ i h n, μ_raw i h n ≤ q_raw i h n)
        (M : OModel (Z × Θ_c × Set Θ_c) Act U)
        {S : Θ_c → OWRV.RecursiveViability.Sys Z Act U} {obs : Θ_c → Z → Act → Obs}
        (_hS : M.S = beliefS S obs)
        {C : Set Θ_c → Θ_c → Set Z} {polB : Set Θ_c → Z → Act}
        (_hpol : M.pol = polFromBelief polB)
        (_hadv_eq : M.adv = adv)
        (_hK : ∀ B θ, θ ∈ B → C B θ ⊆ (S θ).K)
        (_hF : ∀ B θ, θ ∈ B → ∀ z ∈ C B θ, ∀ u ∈ (S θ).adm z,
          (S θ).F z (polB B z) u ∈ C (updB obs B z (polB B z) (obs θ z (polB B z))) θ)
        (_hret : ∀ idx xs, (M.retire idx xs).length ≤ M.m idx ∧ ∀ x ∈ M.retire idx xs, x ∈ xs)
        (_hinp : ∀ idx xs, (∀ x ∈ xs, x ∈ Cb C) → xs.length ≤ M.m idx →
          ∀ x ∈ xs, M.inp xs ∈ M.S.adm x)
        (_hadv : ∀ st, (∀ x ∈ st.xs, x ∈ Cb C) → ∀ x ∈ adv st, x ∈ Cb C)
        (_hc : 0 ≤ M.c) (_hT : ∀ i, 1 ≤ Tf i)
        (_hX : ∀ i, ((Wf i + 1 : ℕ) : ℝ) * ((M.q i + 1) * |M.v (i + 1) - M.v i|) ≤ M.X)
        (_ha : ∀ i, 0 ≤ ao M i)
        (_hab : ∀ i, ∀ k ≤ Wf i + 1, 0 ≤ (Tf i : ℝ) * ao M i + k * bo M i)
        {s₀ : OSt (Z × Θ_c × Set Θ_c)} (_h0 : s₀ ∈ Yo M (Cb C)),
        ∃ (hP0 : ∀ h k, 0 ≤ epochLawReactive Tf Wf (fun i h => pushLaw φ (μ_raw i h))
              (fun i θ h => pushLaw φ (ν_raw i θ h)) advPost h k)
          (hP1 : ∀ h, ∑ k, epochLawReactive Tf Wf (fun i h => pushLaw φ (μ_raw i h))
              (fun i θ h => pushLaw φ (ν_raw i θ h)) advPost h k = 1),
          1 - ε ≤ (trajLaw (epochLawReactive Tf Wf (fun i h => pushLaw φ (μ_raw i h))
              (fun i θ h => pushLaw φ (ν_raw i θ h)) advPost) hP0 hP1
            (SurviveForever Tf Wf (fun i h => pushLaw φ (q_raw i h))
              (fun i θ h => pushLaw φ (ν_raw i θ h)) prs As)).toReal ∧
          ∀ ω ∈ SurviveForever Tf Wf (fun i h => pushLaw φ (q_raw i h))
              (fun i θ h => pushLaw φ (ν_raw i θ h)) prs As,
            ∀ i : ℕ,
              OWRV.AgentChain.EpochSafe (oAgent M) (Tf i) (Wf i + 1) i
                (realizedDelay Tf Wf (fun i h => pushLaw φ (q_raw i h))
                  (fun i θ h => pushLaw φ (ν_raw i θ h)) prs As ω i)
                (runV (oAgent M) Tf (fun j => Wf j + 1)
                  (realizedDelay Tf Wf (fun i h => pushLaw φ (q_raw i h))
                    (fun i θ h => pushLaw φ (ν_raw i θ h)) prs As ω) s₀ i) := by
  let qs := fun i h => pushLaw φ (q_raw i h)
  let νs := fun i θ h => pushLaw φ (ν_raw i θ h)
  have hν1 : ∀ i θ h, ∑ k : Fin K, νs i θ h k = 1 := fun i θ h =>
    pushLaw_sum φ (hν_nonneg i θ h) (hν_sum i θ h)
  obtain ⟨As, Wf, hApos, hmain⟩ :=
    exists_policy_forall_fully_reactive_env_infinite_survival (Ω := Fin K) (Θ := Θ)
      (Z := Z) (Act := Act) (U := U) (Θ_c := Θ_c) (Obs := Obs)
      (qs := qs) (νs := νs)
      hq_pos hν_pos hν1 hpr0 hpr1 hpmin hpr_lo hs0 hβ0 hβ1 hβ hε0 hε1
  refine ⟨As, Wf, hApos, fun μ_raw advPost adv hμ0 hμ1 hdom M S obs hS C polB hpol hadv_eq
      hK hF hret hinp hadv hc hT hX ha hab s₀ h0 => ?_⟩
  let μb := fun i h => pushLaw φ (μ_raw i h)
  have hμb0 : ∀ i h k, 0 ≤ μb i h k := fun i h k => pushLaw_nonneg φ (hμ0 i h) k
  have hμb1 : ∀ i h, ∑ k : Fin K, μb i h k = 1 := fun i h => pushLaw_sum φ (hμ0 i h) (hμ1 i h)
  have hdomb : ∀ i h k, μb i h k ≤ qs i h k := fun i h k =>
    pushLaw_mono φ (hμ0 i h) (hq_sum i h) (hdom i h) k
  let E : FullyReactiveEnv (Fin K) Θ (Z × Θ_c × Set Θ_c) := ⟨μb, advPost, adv⟩
  have hres := hmain E hμb0 hμb1 hdomb M hS hpol hadv_eq hK hF hret hinp hadv hc hT hX ha hab h0
  exact ⟨epochLawReactive_nonneg hμb0 (fun j θ h k => (hν_pos j θ h k).le),
    epochLawReactive_sum hμb1 hν1, hres.1, hres.2⟩

/-- **Exact obstruction for finite binning on `ℕ`:**
for every finite quantizer `φ : ℕ → Fin K`, there exist two strictly positive, distinct probability
laws `μ ≠ ν` on `ℕ` whose pushed-forward distributions on `Fin K` are identical. Consequently,
every sequential detector operating through `φ` sees zero Chernoff separation (`chernZ = 1`) and
suffers worst-case error at least `1/2` at every horizon `n`. -/
theorem finite_binning_blind_pair {K : ℕ} (φ : ℕ → Fin K) :
    ∃ (μ ν : ℕ → ℝ),
      (∀ n, 0 < μ n) ∧ (∀ n, 0 < ν n) ∧ HasSum μ 1 ∧ HasSum ν 1 ∧ μ ≠ ν ∧
      pushLaw φ μ = pushLaw φ ν ∧
      (∀ s : ℝ, 0 < s → s < 1 → chernZ (pushLaw φ μ) (pushLaw φ ν) s = 1) ∧
      ∀ (n : ℕ) (stop : List (Fin K) → ℝ),
        (1 / 2 : ℝ) ≤ max (seqFireP (pushLaw φ μ) stop n [])
          (seqQuietP (pushLaw φ ν) stop n []) := by
  have hcard : Fintype.card (Fin K) < Fintype.card (Fin (K + 1)) := by simp
  obtain ⟨i, j, hij, hφij⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun x : Fin (K + 1) => φ x.val) hcard
  set a : ℕ := i.val
  set b : ℕ := j.val
  have hab : a ≠ b := Fin.val_injective.ne hij
  let μ : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 1)
  let δ : ℝ := (1 / 2 : ℝ) * μ a
  let ν : ℕ → ℝ := fun n => μ n + (if n = b then δ else 0) - (if n = a then δ else 0)
  have hμ_pos : ∀ n, 0 < μ n := fun n => by unfold μ; positivity
  have hδ_pos : 0 < δ := by unfold δ; have := hμ_pos a; positivity
  have hν_pos : ∀ n, 0 < ν n := fun n => by
    unfold ν
    by_cases hna : n = a
    · subst hna
      have hne : a ≠ b := hab
      simp only [hne, ↓reduceIte, add_zero]
      unfold δ; linarith [hμ_pos a]
    · simp only [hna, ↓reduceIte, sub_zero]
      split_ifs <;> linarith [hμ_pos n, hδ_pos]
  have hμ_sum : HasSum μ 1 := by
    have hgeom : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) ((1 - (1 / 2 : ℝ))⁻¹) :=
      hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
    have hmul := hgeom.mul_left (1 / 2 : ℝ)
    have hfn : (fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) = μ := by
      funext n; unfold μ; rw [pow_succ']
    have hval : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹ = 1 := by norm_num
    rwa [hfn, hval] at hmul
  have hν_sum : HasSum ν 1 := by
    have ha_sum : HasSum (fun n : ℕ => if n = a then δ else 0) δ := hasSum_ite_eq a δ
    have hb_sum : HasSum (fun n : ℕ => if n = b then δ else 0) δ := hasSum_ite_eq b δ
    have h1 := (hμ_sum.add hb_sum).sub ha_sum
    have hval : (1 : ℝ) + δ - δ = 1 := by ring
    rwa [hval] at h1
  have hne : μ ≠ ν := by
    intro heq
    have ha := congrFun heq a
    simp only [ν, hab, ↓reduceIte, add_zero] at ha
    linarith
  have hpush_eq : pushLaw φ μ = pushLaw φ ν := by
    funext k
    unfold pushLaw
    have hsum_μk : Summable (fun n : ℕ => if φ n = k then μ n else 0) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> [exact (hμ_pos n).le; exact le_rfl])
        (fun n => by split_ifs <;> [exact le_rfl; exact (hμ_pos n).le]) hμ_sum.summable
    have hsum_bk : HasSum (fun n : ℕ => if n = b then (if φ b = k then δ else 0) else 0)
        (if φ b = k then δ else 0) := hasSum_ite_eq b _
    have hsum_ak : HasSum (fun n : ℕ => if n = a then (if φ a = k then δ else 0) else 0)
        (if φ a = k then δ else 0) := hasSum_ite_eq a _
    have hpt : (fun n : ℕ => if φ n = k then ν n else 0) =
        fun n => (if φ n = k then μ n else 0) +
          (if n = b then (if φ b = k then δ else 0) else 0) -
          (if n = a then (if φ a = k then δ else 0) else 0) := by
      funext n
      unfold ν
      by_cases hnb : n = b
      · subst hnb
        have hba : b ≠ a := hab.symm
        simp only [hba, ↓reduceIte, sub_zero]
        split_ifs <;> ring
      · by_cases hna : n = a
        · subst hna
          simp only [hnb, ↓reduceIte, add_zero]
          split_ifs <;> ring
        · simp only [hnb, hna, ↓reduceIte, add_zero, sub_zero]
    rw [hpt]
    have hsub := ((hsum_μk.hasSum.add hsum_bk).sub hsum_ak).tsum_eq
    rw [hsub, hφij]
    ring
  have hsum1 : ∑ k : Fin K, pushLaw φ μ k = 1 :=
    pushLaw_sum φ (fun n => (hμ_pos n).le) hμ_sum
  refine ⟨μ, ν, hμ_pos, hν_pos, hμ_sum, hν_sum, hne, hpush_eq, fun s hs0 hs1 => ?_, fun n stop => ?_⟩
  · rw [← hpush_eq]
    unfold chernZ
    have hterm : ∀ k : Fin K,
        (pushLaw φ μ k) ^ (1 - s) * (pushLaw φ μ k) ^ s = pushLaw φ μ k := fun k => by
      have hnn := pushLaw_nonneg φ (fun n => (hμ_pos n).le) k
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · rw [← h0, zero_rpow (by linarith), zero_rpow hs0.ne', mul_zero]
      · rw [← rpow_add hpos, sub_add_cancel, rpow_one]
    simp_rw [hterm]
    exact hsum1
  · rw [← hpush_eq]
    have htot := seqFire_add_quiet hsum1 stop n []
    have h1 := le_max_left (seqFireP (pushLaw φ μ) stop n []) (seqQuietP (pushLaw φ μ) stop n [])
    have h2 := le_max_right (seqFireP (pushLaw φ μ) stop n []) (seqQuietP (pushLaw φ μ) stop n [])
    linarith

end CountableAlphabetBinning

end OWRV.InfiniteSurvivalSharp
