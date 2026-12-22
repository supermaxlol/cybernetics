/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.World.HazardMixture
import OpenWorldRecursiveViability.World.Predict
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Countably many worlds (OWRV-4e)

`HazardMixture` and `Predict` assume a finite world class. Here `Ω` is any type and the prior `p`
is a summable, nonnegative weight with total mass `1`, which covers countably infinite classes.

* `cmix_budget`: a hazard budget `ε` that holds in every world gives survival `≥ 1 − ε`, as in the
  finite case. With infinitely many worlds the budget has to be uniform across them for this form.
* `cmix_set`: worlds in a set `F` with survival `≥ s` contribute at least `s · p(F)`.
* `clos_world`: a world in which the hazard stays above `c > 0` is lost in the long run, exactly as
  in `HazardMixture.lose_world`.
* `cmix_limit`: survival converges to `∑' ω, p ω · (long-run survival in ω)`. The plan (notes/20)
  expected a counterexample here when the per-world budgets are not uniform; there is none for the
  limit, because the prior itself dominates. What a non-uniform budget loses is only a rate: no
  single horizon need bring every world close to its limit (an example of this is not proved here).
* `identify_most`: identification can no longer be complete (`⌈log₂ |Ω|⌉` is infinite), but for
  every `δ > 0` some finite number `T` of noiseless binary probes identifies every world in a finite
  set `F` of prior mass `> 1 − δ`. The worlds outside `F` share one reserved outcome sequence.
* `informed_lower`: combining the two, probing for `T` steps at hazard `c₀`, then surviving with
  probability `≥ s` in every identified world, gives survival `≥ (1 − c₀)^T · s · (1 − δ)`.

So the finite results extend, with one change: in an infinite class identification is always
partial, and its value is limited by the prior mass left in the tail.
-/

namespace OWRV.CountableWorlds

noncomputable section

open Finset OWRV.ViabilityStochastic

variable {Ω : Type*}

/-- Survival to horizon `n` under prior `p` and per-world hazards `h`, over any world type. -/
def cmix (p : Ω → ℝ) (h : Ω → ℕ → ℝ) (n : ℕ) : ℝ := ∑' ω, p ω * surv (h ω) n

variable {p : Ω → ℝ} {h : Ω → ℕ → ℝ}

lemma term_summable (hp : ∀ ω, 0 ≤ p ω) (hs : Summable p) (hh : ∀ ω i, 0 ≤ h ω i ∧ h ω i ≤ 1)
    (n : ℕ) : Summable fun ω => p ω * surv (h ω) n :=
  Summable.of_nonneg_of_le (fun ω => mul_nonneg (hp ω) (surv_mem _ (hh ω) n).1)
    (fun ω => by nlinarith [(surv_mem _ (hh ω) n).2, (surv_mem _ (hh ω) n).1, hp ω]) hs

/-- **Uniform budget.** -/
theorem cmix_budget (hp : ∀ ω, 0 ≤ p ω) (hs : Summable p) (h1 : ∑' ω, p ω = 1)
    (hh : ∀ ω i, 0 ≤ h ω i ∧ h ω i ≤ 1) {ε : ℝ} (hb : ∀ ω n, ∑ i ∈ range n, h ω i ≤ ε)
    (n : ℕ) : 1 - ε ≤ cmix p h n := by
  have hle : ∀ ω, p ω * (1 - ε) ≤ p ω * surv (h ω) n := fun ω =>
    mul_le_mul_of_nonneg_left (budget_viable _ (hh ω) (hb ω) n) (hp ω)
  calc 1 - ε = ∑' ω, p ω * (1 - ε) := by rw [tsum_mul_right, h1, one_mul]
    _ ≤ cmix p h n := (hs.mul_right _).tsum_le_tsum hle (term_summable hp hs hh n)

/-- Worlds in `F` with survival at least `s` contribute at least `s · p(F)`. -/
theorem cmix_set (hp : ∀ ω, 0 ≤ p ω) (hs : Summable p) (hh : ∀ ω i, 0 ≤ h ω i ∧ h ω i ≤ 1)
    (F : Finset Ω) (n : ℕ) {s : ℝ} (hF : ∀ ω ∈ F, s ≤ surv (h ω) n) (hs0 : 0 ≤ s) :
    s * ∑ ω ∈ F, p ω ≤ cmix p h n := by
  rw [mul_sum]
  calc ∑ ω ∈ F, s * p ω ≤ ∑ ω ∈ F, p ω * surv (h ω) n :=
        sum_le_sum fun ω hω => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hF ω hω) (hp ω)
    _ ≤ cmix p h n := (term_summable hp hs hh n).sum_le_tsum F
        (fun ω _ => mul_nonneg (hp ω) (surv_mem _ (hh ω) n).1)

/-- **A world with non-vanishing hazard is lost, over any world type.** -/
theorem clos_world (hp : ∀ ω, 0 ≤ p ω) (hs : Summable p) (h1 : ∑' ω, p ω = 1)
    (hh : ∀ ω i, 0 ≤ h ω i ∧ h ω i ≤ 1) (ω₀ : Ω) {c : ℝ} (hc0 : 0 < c) (hc : ∀ i, c ≤ h ω₀ i)
    {δ : ℝ} (hδ : 0 < δ) : ∃ n, cmix p h n < 1 - p ω₀ + δ := by
  classical
  have hc1 : c ≤ 1 := le_trans (hc 0) (hh ω₀ 0).2
  have ht : Filter.Tendsto (fun n : ℕ => (1 - c) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  refine ⟨n, ?_⟩
  have hT := term_summable hp hs hh n
  have h0 : p ω₀ * surv (h ω₀) n ≤ p ω₀ * (1 - c) ^ n :=
    mul_le_mul_of_nonneg_left (HazardMixture.surv_le_pow (hh ω₀) hc n) (hp ω₀)
  have hq1 : p ω₀ ≤ 1 := by
    rw [← h1]; exact hs.le_tsum ω₀ (fun ω _ => hp ω)
  have hpow : 0 ≤ (1 - c) ^ n := pow_nonneg (by linarith) n
  -- remove from world `ω₀` the mass it loses
  set a := p ω₀ * (1 - (1 - c) ^ n) with ha
  have hg : ∀ ω, p ω * surv (h ω) n ≤ p ω - (if ω = ω₀ then a else 0) := by
    intro ω
    by_cases hw : ω = ω₀
    · subst hw; rw [if_pos rfl, ha]; linarith
    · rw [if_neg hw, sub_zero]
      nlinarith [(surv_mem _ (hh ω) n).2, hp ω]
  have hH : HasSum (fun ω => p ω - (if ω = ω₀ then a else 0)) (∑' ω, p ω - a) :=
    hs.hasSum.sub (hasSum_ite_eq ω₀ a)
  have hle : cmix p h n ≤ ∑' ω, p ω - a := by
    unfold cmix; rw [← hH.tsum_eq]; exact hT.tsum_le_tsum hg hH.summable
  have : p ω₀ * (1 - c) ^ n ≤ (1 - c) ^ n := mul_le_of_le_one_left hpow hq1
  rw [h1] at hle
  have hn' : (1 - c) ^ n < δ := hn
  nlinarith

/-- Long-run survival in one world. -/
def survLim (h : ℕ → ℝ) : ℝ := ⨅ n, surv h n

lemma surv_anti {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) : Antitone (surv g) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [surv_succ]
  have := (surv_mem g hg n).1
  nlinarith [(hg n).1]

lemma surv_tendsto {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
    Filter.Tendsto (surv g) Filter.atTop (nhds (survLim g)) :=
  tendsto_atTop_ciInf (surv_anti hg) ⟨0, by rintro _ ⟨n, rfl⟩; exact (surv_mem g hg n).1⟩

/-- **Long-run survival is bought world by world, over any world type.** The mixture's survival
converges to the prior-weighted sum of the per-world long-run survivals (Tannery / dominated
convergence, with the prior as the dominating sequence). In particular nothing extra is lost in the
limit by passing from finitely to countably many worlds. -/
theorem cmix_limit (hp : ∀ ω, 0 ≤ p ω) (hs : Summable p) (hh : ∀ ω i, 0 ≤ h ω i ∧ h ω i ≤ 1) :
    Filter.Tendsto (cmix p h) Filter.atTop (nhds (∑' ω, p ω * survLim (h ω))) := by
  have := tendsto_tsum_of_dominated_convergence (f := fun n ω => p ω * surv (h ω) n)
    (g := fun ω => p ω * survLim (h ω)) (bound := p) hs
    (fun ω => (surv_tendsto (hh ω)).const_mul (p ω))
    (Filter.Eventually.of_forall fun n ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp ω) (surv_mem _ (hh ω) n).1)]
      nlinarith [(surv_mem _ (hh ω) n).2, hp ω])
  exact this

/-- **Partial identification of an infinite class.** For every `δ > 0` there are a finite set `F`
of worlds with prior mass `> 1 − δ`, a number of probes `T`, and outcome sequences `f` such that
every world in `F` is the only world with its outcome sequence. -/
theorem identify_most (hp : ∀ ω, 0 ≤ p ω) (hs : Summable p) (h1 : ∑' ω, p ω = 1) {δ : ℝ}
    (hδ : 0 < δ) : ∃ (F : Finset Ω) (T : ℕ) (f : Ω → Fin T → Bool),
      1 - δ < ∑ ω ∈ F, p ω ∧ T = Nat.clog 2 (F.card + 1) ∧
      ∀ ω ∈ F, ∀ ω', f ω' = f ω → ω' = ω := by
  classical
  have hlim := hs.hasSum
  rw [h1] at hlim
  obtain ⟨F, hF⟩ := (hlim.eventually (Ioo_mem_nhds (by linarith : 1 - δ < 1)
    (by linarith : (1 : ℝ) < 1 + δ))).exists
  refine ⟨F, Nat.clog 2 (F.card + 1), ?_, hF.1, rfl, ?_⟩
  · -- `F.card + 1` codes: one per world in `F`, one reserved for the rest
    exact fun ω => (Classical.choice (Function.Embedding.nonempty_of_card_le (α := Option F)
      (β := Fin (Nat.clog 2 (F.card + 1)) → Bool) (by
        simp only [Fintype.card_option, Fintype.card_coe, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
        exact Nat.le_pow_clog (by norm_num) _)))
      (if hω : ω ∈ F then some ⟨ω, hω⟩ else none)
  · intro ω hω ω' heq
    have := (Classical.choice _ : Option F ↪ _).injective heq
    by_cases hω' : ω' ∈ F
    · simp only [hω, hω', dite_true, Option.some.injEq, Subtype.mk.injEq] at this
      exact this
    · simp [hω, hω'] at this

/-- **Probe, then act: survival over an infinite class.** If in every identified world the
post-identification strategy survives with probability `≥ s`, and the probing phase has hazard
`c₀` per step in every world, survival is at least `(1 − c₀)^T · s · p(F)`. -/
theorem informed_lower (hp : ∀ ω, 0 ≤ p ω) (hs : Summable p) (hh : ∀ ω i, 0 ≤ h ω i ∧ h ω i ≤ 1)
    (F : Finset Ω) {T : ℕ} {c₀ s : ℝ} (hc0 : 0 ≤ c₀) (hc1 : c₀ ≤ 1) (hs0 : 0 ≤ s)
    (hprobe : ∀ ω i, i < T → h ω i = c₀)
    (hafter : ∀ ω ∈ F, ∀ n, s ≤ surv (fun i => h ω (T + i)) n) (n : ℕ) :
    (1 - c₀) ^ T * s * ∑ ω ∈ F, p ω ≤ cmix p h (T + n) := by
  refine cmix_set hp hs hh F (T + n) (fun ω hω => ?_)
    (mul_nonneg (pow_nonneg (by linarith) T) hs0)
  have hsplit : surv (h ω) (T + n) = surv (h ω) T * surv (fun i => h ω (T + i)) n := by
    unfold surv; rw [prod_range_add]
  have hpre : surv (h ω) T = (1 - c₀) ^ T := by
    unfold surv; rw [prod_congr rfl fun i hi => by rw [hprobe ω i (mem_range.mp hi)]]; simp
  rw [hsplit, hpre]
  exact mul_le_mul_of_nonneg_left (hafter ω hω n) (pow_nonneg (by linarith) T)

/-! ## Only the rate can fail -/

/-- World `ω` is hit once, at step `ω`, with hazard `1/2`. -/
def lateHit (ω i : ℕ) : ℝ := if i = ω then 1 / 2 else 0

lemma surv_lateHit_le (ω n : ℕ) (hn : n ≤ ω) : surv (lateHit ω) n = 1 := by
  unfold surv
  refine prod_eq_one fun i hi => ?_
  have : i ≠ ω := by have := mem_range.mp hi; omega
  simp [lateHit, this]

lemma surv_lateHit_gt (ω n : ℕ) (hn : ω < n) : surv (lateHit ω) n = 1 / 2 := by
  unfold surv
  rw [prod_eq_single_of_mem ω (mem_range.mpr hn)]
  · simp [lateHit]; norm_num
  · intro i _ hi; simp [lateHit, hi]

lemma survLim_lateHit (ω : ℕ) : survLim (lateHit ω) = 1 / 2 := by
  unfold survLim
  apply le_antisymm
  · have hbdd : BddBelow (Set.range (surv (lateHit ω))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      unfold surv
      exact prod_nonneg fun i _ => by simp only [lateHit]; split_ifs <;> norm_num
    exact (ciInf_le hbdd (ω + 1)).trans_eq (surv_lateHit_gt ω _ (Nat.lt_succ_self ω))
  · refine le_ciInf fun n => ?_
    rcases le_or_gt n ω with h | h
    · rw [surv_lateHit_le ω n h]; norm_num
    · rw [surv_lateHit_gt ω n h]

/-- **Every world settles, but no horizon serves them all.** Each world has finite total hazard
and reaches its long-run survival `1/2`, yet at every horizon `N` world `N` is still `1/2` above it.
So the limit in `cmix_limit` holds, but there is no uniform rate. -/
theorem no_uniform_horizon (N : ℕ) :
    ∃ ω, surv (lateHit ω) N - survLim (lateHit ω) = 1 / 2 :=
  ⟨N, by rw [surv_lateHit_le N N le_rfl, survLim_lateHit]; norm_num⟩

end

end OWRV.CountableWorlds
