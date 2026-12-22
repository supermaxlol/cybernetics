/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.World.HazardMixture

/-!
# The value of identifying the world (OWRV-4c)

A finite menu `Σ` of strategies. In world `ω`, strategy `σ` has step hazards `h σ ω i ∈ [0, 1]`.
A **committed** agent picks one `σ` for every world; its survival is `mix p (h σ) n`. An
**informed** agent (told the world, or one that has identified it) picks `s ω` per world; its
survival is `mix p (fun ω => h (s ω) ω) n`.

* `mix_le_lose_set` — hazard `≥ c` on a set `L` of worlds caps survival at
  `1 − P(L) + P(L)(1 − c)ⁿ`.
* `committed_loses` — so eventually survival is below `1 − P(L) + δ` at **every** later horizon.
* `identify_value` — if the informed choice has hazard budget `ε` in every world, and the committed
  `σ` has non-vanishing hazard on `L`, then eventually informed − committed `> P(L) − ε − δ`.
* `identify_value_all` — uniformly over a finite menu: if every committed strategy loses a set of
  worlds of weight at least `q`, then eventually every committed strategy is beaten by more than
  `q − ε − δ`.
* `match_example` — two worlds, two strategies, each safe in its own world and hazard `c > 0` in the
  other, uniform prior: informed survival is `1` forever; every committed strategy eventually falls
  below `1/2 + δ`. Identification is worth `1/2`, matching `ProbSandwich.blind_gap`, now with noise.

The cost of identifying the world (hazard incurred while learning) is not modelled.
-/

namespace OWRV.IdentifyValue

open Finset OWRV.ViabilityStochastic OWRV.HazardMixture

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- **Losing a set of worlds.** -/
theorem mix_le_lose_set {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1) {h : Ω → ℕ → ℝ}
    (hh : ∀ ω i, 0 ≤ h ω i ∧ h ω i ≤ 1) (L : Finset Ω) {c : ℝ} (hc : ∀ ω ∈ L, ∀ i, c ≤ h ω i)
    (n : ℕ) : mix p h n ≤ 1 - ∑ ω ∈ L, p ω + (∑ ω ∈ L, p ω) * (1 - c) ^ n := by
  unfold mix
  rw [← sum_add_sum_compl L]
  have hL : ∑ ω ∈ L, p ω * surv (h ω) n ≤ ∑ ω ∈ L, p ω * (1 - c) ^ n :=
    sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (surv_le_pow (hh ω) (hc ω hω) n) (hp ω)
  have hLc : ∑ ω ∈ Lᶜ, p ω * surv (h ω) n ≤ ∑ ω ∈ Lᶜ, p ω :=
    sum_le_sum fun ω _ => by nlinarith [(surv_mem _ (hh ω) n).2, hp ω]
  have hsum : ∑ ω ∈ Lᶜ, p ω = 1 - ∑ ω ∈ L, p ω := by
    rw [← h1, ← sum_add_sum_compl L]; ring
  rw [← sum_mul] at hL
  linarith

lemma weight_le_one {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1) (L : Finset Ω) :
    ∑ ω ∈ L, p ω ≤ 1 := by
  rw [← h1]; exact sum_le_sum_of_subset_of_nonneg (subset_univ L) fun ω _ _ => hp ω

/-- **A committed strategy eventually loses its bad worlds at every horizon.** -/
theorem committed_loses {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1) {h : Ω → ℕ → ℝ}
    (hh : ∀ ω i, 0 ≤ h ω i ∧ h ω i ≤ 1) (L : Finset Ω) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ ω ∈ L, ∀ i, c ≤ h ω i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N, ∀ n ≥ N, mix p h n < 1 - ∑ ω ∈ L, p ω + δ := by
  have hc1 : c ≤ 1 ∨ L = ∅ := by
    by_cases hL : L = ∅
    · exact Or.inr hL
    · obtain ⟨ω, hω⟩ := nonempty_iff_ne_empty.mpr hL
      exact Or.inl ((hc ω hω 0).trans (hh ω 0).2)
  rcases hc1 with hc1 | hL
  · have ht : Filter.Tendsto (fun n : ℕ => (1 - c) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
    refine ⟨N, fun n hn => lt_of_le_of_lt (mix_le_lose_set hp h1 hh L hc n) ?_⟩
    have hw := weight_le_one hp h1 L
    have hw0 : 0 ≤ ∑ ω ∈ L, p ω := sum_nonneg fun ω _ => hp ω
    have hpow : 0 ≤ (1 - c) ^ n := pow_nonneg (by linarith) n
    have := hN n hn
    nlinarith
  · refine ⟨0, fun n _ => ?_⟩
    subst hL
    simp only [sum_empty, sub_zero]
    linarith [(mix_mem hp h1 hh n).2]

/-- **Value of identification.** -/
theorem identify_value {M : Type*} {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1)
    {h : M → Ω → ℕ → ℝ} (hh : ∀ σ ω i, 0 ≤ h σ ω i ∧ h σ ω i ≤ 1)
    (s : Ω → M) {ε : ℝ} (hs : ∀ ω n, ∑ i ∈ range n, h (s ω) ω i ≤ ε)
    (σ : M) (L : Finset Ω) {c : ℝ} (hc0 : 0 < c) (hc : ∀ ω ∈ L, ∀ i, c ≤ h σ ω i)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N, ∀ n ≥ N, ∑ ω ∈ L, p ω - ε - δ < mix p (fun ω => h (s ω) ω) n - mix p (h σ) n := by
  obtain ⟨N, hN⟩ := committed_loses hp h1 (hh σ) L hc0 hc hδ
  refine ⟨N, fun n hn => ?_⟩
  have := mix_budget hp h1 (fun ω i => hh (s ω) ω i) hs n
  linarith [hN n hn]

/-- **Value of identification, uniformly over a finite menu.** -/
theorem identify_value_all {M : Type*} [Fintype M] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (h1 : ∑ ω, p ω = 1) {h : M → Ω → ℕ → ℝ} (hh : ∀ σ ω i, 0 ≤ h σ ω i ∧ h σ ω i ≤ 1)
    (s : Ω → M) {ε : ℝ} (hs : ∀ ω n, ∑ i ∈ range n, h (s ω) ω i ≤ ε)
    (L : M → Finset Ω) {q c : ℝ} (hq : ∀ σ, q ≤ ∑ ω ∈ L σ, p ω) (hc0 : 0 < c)
    (hc : ∀ σ, ∀ ω ∈ L σ, ∀ i, c ≤ h σ ω i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N, ∀ n ≥ N, ∀ σ, q - ε - δ < mix p (fun ω => h (s ω) ω) n - mix p (h σ) n := by
  choose N hN using fun σ => identify_value hp h1 hh s hs σ (L σ) hc0 (hc σ) hδ
  refine ⟨univ.sup N, fun n hn σ => ?_⟩
  have := hN σ n (le_trans (le_sup (mem_univ σ)) hn)
  linarith [hq σ]

/-- Hazard `0` in the matching world, `c` otherwise. -/
noncomputable def matchHaz (c : ℝ) (σ ω : Bool) (_ : ℕ) : ℝ := if σ = ω then 0 else c

/-- **Two worlds, two strategies: identification is worth `1/2`, with noise.** -/
theorem match_example {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (∀ n, mix (fun _ => 1 / 2) (fun ω => matchHaz c ω ω) n = 1) ∧
      ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ σ, mix (fun _ => 1 / 2) (matchHaz c σ) n < 1 / 2 + δ := by
  have hh : ∀ σ ω i, 0 ≤ matchHaz c σ ω i ∧ matchHaz c σ ω i ≤ 1 := fun σ ω i => by
    unfold matchHaz; split_ifs <;> constructor <;> linarith
  have hp : ∀ ω : Bool, (0 : ℝ) ≤ 1 / 2 := fun _ => by norm_num
  have h1 : ∑ _ω : Bool, (1 / 2 : ℝ) = 1 := by simp
  constructor
  · intro n
    have : ∀ ω : Bool, surv (matchHaz c ω ω) n = 1 := fun ω => by
      have : matchHaz c ω ω = fun _ => 0 := by funext i; simp [matchHaz]
      rw [this, surv_const]; simp
    simp only [mix, this, mul_one, h1]
  · intro δ hδ
    obtain ⟨N, hN⟩ := identify_value_all hp h1 hh id (ε := 0)
      (fun ω n => by simp [matchHaz]) (fun σ => {!σ}) (q := 1 / 2) (fun σ => by simp)
      hc0 (fun σ ω hω i => by simp at hω; subst hω; simp [matchHaz]) hδ
    refine ⟨N, fun n hn σ => ?_⟩
    have hinf : mix (fun _ => 1 / 2) (fun ω => matchHaz c (id ω) ω) n = 1 := by
      have : ∀ ω : Bool, surv (matchHaz c (id ω) ω) n = 1 := fun ω => by
        have : matchHaz c (id ω) ω = fun _ => 0 := by funext i; simp [matchHaz]
        rw [this, surv_const]; simp
      simp only [mix, this, mul_one, h1]
    have := hN n hn σ
    linarith

end OWRV.IdentifyValue
