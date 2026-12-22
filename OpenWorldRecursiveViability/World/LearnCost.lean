/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.World.IdentifyValue

/-!
# The cost of identifying the world (OWRV-4d)

`IdentifyValue` compared an agent told the world with agents committed to one strategy. Here the
world must be *learned*: for the first `T` steps the agent probes, with hazard `ℓ ω i` in world `ω`,
and from then on it uses the matched strategy, with hazard `g ω i`:

  `learnHaz T ℓ g ω i = if i < T then ℓ ω i else g ω i`.

* `learn_budget`, `learn_mix` — learning loss at most `λ` per world plus a tail budget `ε` gives
  survival `≥ 1 − λ − ε` at every horizon.
* `learn_loss_real` — the loss is real: if the first probing step has hazard `≥ λ₀` in every world,
  survival never exceeds `1 − λ₀` after the first step.
* `learn_value` / `learn_beats` — if every committed strategy has non-vanishing hazard on worlds of
  weight `≥ q` and `λ + ε < q`, learning eventually beats every committed strategy.
* `commit_beats_learn` — conversely, a committed strategy with survival `≥ 1 − ε'` throughout beats
  learning at every horizon after the first step when `ε' < λ₀`.
* `match_threshold` — two worlds, two matched strategies (`IdentifyValue.match_example`), one probing
  step of hazard `c₀`: if `c₀ < 1/2` learning eventually beats both committed strategies; if
  `c₀ > 1/2` both committed strategies beat learning at every horizon `≥ 1`. The threshold `1/2` is
  exactly the weight a committed strategy gives up.
-/

namespace OWRV.LearnCost

open Finset OWRV.ViabilityStochastic OWRV.HazardMixture OWRV.IdentifyValue

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Probe for `T` steps, then use the matched strategy. -/
def learnHaz (T : ℕ) (ℓ g : Ω → ℕ → ℝ) (ω : Ω) (i : ℕ) : ℝ := if i < T then ℓ ω i else g ω i

lemma learnHaz_mem {T : ℕ} {ℓ g : Ω → ℕ → ℝ} (hℓ : ∀ ω i, 0 ≤ ℓ ω i ∧ ℓ ω i ≤ 1)
    (hg : ∀ ω i, 0 ≤ g ω i ∧ g ω i ≤ 1) (ω : Ω) (i : ℕ) :
    0 ≤ learnHaz T ℓ g ω i ∧ learnHaz T ℓ g ω i ≤ 1 := by
  unfold learnHaz; split_ifs; exacts [hℓ ω i, hg ω i]

/-- Hazard budget of the learning profile. -/
theorem learn_budget {T : ℕ} {ℓ g : Ω → ℕ → ℝ} (hℓ : ∀ ω i, 0 ≤ ℓ ω i ∧ ℓ ω i ≤ 1)
    (hg : ∀ ω i, 0 ≤ g ω i ∧ g ω i ≤ 1) {lam ε : ℝ} (hlam : ∀ ω, ∑ i ∈ range T, ℓ ω i ≤ lam)
    (hε : ∀ ω n, ∑ i ∈ range n, g ω i ≤ ε) (ω : Ω) (n : ℕ) :
    ∑ i ∈ range n, learnHaz T ℓ g ω i ≤ lam + ε := by
  set f : ℕ → ℝ := fun i => if i < T then ℓ ω i else 0 with hf
  have hf0 : ∀ i, 0 ≤ f i := fun i => by simp only [hf]; split_ifs; exacts [(hℓ ω i).1, le_rfl]
  have hsplit : ∀ i, learnHaz T ℓ g ω i ≤ f i + g ω i := fun i => by
    simp only [learnHaz, hf]; split_ifs <;> linarith [(hg ω i).1]
  have hfT : ∑ i ∈ range n, f i ≤ lam := by
    calc ∑ i ∈ range n, f i ≤ ∑ i ∈ range (T + n), f i :=
          sum_le_sum_of_subset_of_nonneg
            (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega)) fun i _ _ => hf0 i
      _ = ∑ i ∈ range T, ℓ ω i := by
          rw [sum_range_add]
          have h0 : ∑ k ∈ range n, f (T + k) = 0 :=
            sum_eq_zero fun k _ => by simp only [hf]; simp
          rw [h0, add_zero]
          exact sum_congr rfl fun i hi => by simp only [hf]; simp [mem_range.mp hi]
      _ ≤ lam := hlam ω
  calc ∑ i ∈ range n, learnHaz T ℓ g ω i ≤ ∑ i ∈ range n, (f i + g ω i) := sum_le_sum fun i _ => hsplit i
    _ = ∑ i ∈ range n, f i + ∑ i ∈ range n, g ω i := sum_add_distrib
    _ ≤ lam + ε := add_le_add hfT (hε ω n)

/-- **Survival with learning.** -/
theorem learn_mix {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1) {T : ℕ}
    {ℓ g : Ω → ℕ → ℝ} (hℓ : ∀ ω i, 0 ≤ ℓ ω i ∧ ℓ ω i ≤ 1) (hg : ∀ ω i, 0 ≤ g ω i ∧ g ω i ≤ 1)
    {lam ε : ℝ} (hlam : ∀ ω, ∑ i ∈ range T, ℓ ω i ≤ lam) (hε : ∀ ω n, ∑ i ∈ range n, g ω i ≤ ε)
    (n : ℕ) : 1 - (lam + ε) ≤ mix p (learnHaz T ℓ g) n :=
  mix_budget hp h1 (learnHaz_mem hℓ hg) (learn_budget hℓ hg hlam hε) n

/-- Survival after the first step is at most `1 − h 0`. -/
theorem surv_le_first (h : ℕ → ℝ) (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1) (n : ℕ) :
    surv h (n + 1) ≤ 1 - h 0 := by
  unfold surv
  rw [prod_range_succ']
  have h1 : ∏ i ∈ range n, (1 - h (i + 1)) ≤ 1 := by
    have := (surv_mem (fun i => h (i + 1)) (fun i => hh (i + 1)) n).2
    simpa [surv] using this
  have h2 : 0 ≤ 1 - h 0 := by linarith [(hh 0).2]
  nlinarith

/-- **The learning loss is real.** -/
theorem learn_loss_real {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1) {T : ℕ} (hT : 0 < T)
    {ℓ g : Ω → ℕ → ℝ} (hℓ : ∀ ω i, 0 ≤ ℓ ω i ∧ ℓ ω i ≤ 1) (hg : ∀ ω i, 0 ≤ g ω i ∧ g ω i ≤ 1)
    {lam0 : ℝ} (h0 : ∀ ω, lam0 ≤ ℓ ω 0) (n : ℕ) : mix p (learnHaz T ℓ g) (n + 1) ≤ 1 - lam0 := by
  unfold mix
  calc ∑ ω, p ω * surv (learnHaz T ℓ g ω) (n + 1) ≤ ∑ ω, p ω * (1 - lam0) := by
        refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hp ω)
        have := surv_le_first _ (learnHaz_mem (T := T) hℓ hg ω) n
        have hl : learnHaz T ℓ g ω 0 = ℓ ω 0 := by simp [learnHaz, hT]
        linarith [h0 ω]
    _ = 1 - lam0 := by rw [← sum_mul, h1, one_mul]

/-- **Learning versus every committed strategy.** -/
theorem learn_value {M : Type*} [Fintype M] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1)
    {h : M → Ω → ℕ → ℝ} (hh : ∀ σ ω i, 0 ≤ h σ ω i ∧ h σ ω i ≤ 1) {T : ℕ}
    {ℓ g : Ω → ℕ → ℝ} (hℓ : ∀ ω i, 0 ≤ ℓ ω i ∧ ℓ ω i ≤ 1) (hg : ∀ ω i, 0 ≤ g ω i ∧ g ω i ≤ 1)
    {lam ε : ℝ} (hlam : ∀ ω, ∑ i ∈ range T, ℓ ω i ≤ lam) (hε : ∀ ω n, ∑ i ∈ range n, g ω i ≤ ε)
    (L : M → Finset Ω) {q c : ℝ} (hq : ∀ σ, q ≤ ∑ ω ∈ L σ, p ω) (hc0 : 0 < c)
    (hc : ∀ σ, ∀ ω ∈ L σ, ∀ i, c ≤ h σ ω i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N, ∀ n ≥ N, ∀ σ, q - lam - ε - δ < mix p (learnHaz T ℓ g) n - mix p (h σ) n := by
  choose N hN using fun σ => committed_loses hp h1 (hh σ) (L σ) hc0 (hc σ) hδ
  refine ⟨univ.sup N, fun n hn σ => ?_⟩
  have := hN σ n (le_trans (le_sup (mem_univ σ)) hn)
  have := learn_mix hp h1 hℓ hg hlam hε n
  linarith [hq σ]

/-- **Learning pays when its loss is below the weight committing gives up.** -/
theorem learn_beats {M : Type*} [Fintype M] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1)
    {h : M → Ω → ℕ → ℝ} (hh : ∀ σ ω i, 0 ≤ h σ ω i ∧ h σ ω i ≤ 1) {T : ℕ}
    {ℓ g : Ω → ℕ → ℝ} (hℓ : ∀ ω i, 0 ≤ ℓ ω i ∧ ℓ ω i ≤ 1) (hg : ∀ ω i, 0 ≤ g ω i ∧ g ω i ≤ 1)
    {lam ε : ℝ} (hlam : ∀ ω, ∑ i ∈ range T, ℓ ω i ≤ lam) (hε : ∀ ω n, ∑ i ∈ range n, g ω i ≤ ε)
    (L : M → Finset Ω) {q c : ℝ} (hq : ∀ σ, q ≤ ∑ ω ∈ L σ, p ω) (hc0 : 0 < c)
    (hc : ∀ σ, ∀ ω ∈ L σ, ∀ i, c ≤ h σ ω i) (hlt : lam + ε < q) :
    ∃ N, ∀ n ≥ N, ∀ σ, mix p (h σ) n < mix p (learnHaz T ℓ g) n := by
  obtain ⟨N, hN⟩ := learn_value hp h1 hh hℓ hg hlam hε L hq hc0 hc
    (δ := (q - lam - ε) / 2) (by linarith)
  exact ⟨N, fun n hn σ => by linarith [hN n hn σ]⟩

/-- **Committing pays when learning costs more than a committed strategy loses.** -/
theorem commit_beats_learn {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1) {T : ℕ}
    (hT : 0 < T) {ℓ g : Ω → ℕ → ℝ} (hℓ : ∀ ω i, 0 ≤ ℓ ω i ∧ ℓ ω i ≤ 1)
    (hg : ∀ ω i, 0 ≤ g ω i ∧ g ω i ≤ 1) {lam0 : ℝ} (h0 : ∀ ω, lam0 ≤ ℓ ω 0)
    {k : Ω → ℕ → ℝ} {ε' : ℝ} (hk : ∀ n, 1 - ε' ≤ mix p k n) (hlt : ε' < lam0) (n : ℕ) :
    mix p (learnHaz T ℓ g) (n + 1) < mix p k (n + 1) := by
  linarith [learn_loss_real hp h1 hT hℓ hg h0 n, hk (n + 1)]

/-- **The exact threshold in the two-world example.** One probing step of hazard `c₀`, then the
matched strategy; committed strategies are `matchHaz c σ`. -/
theorem match_threshold {c c₀ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (h00 : 0 ≤ c₀) (h01 : c₀ ≤ 1) :
    (c₀ < 1 / 2 → ∃ N, ∀ n ≥ N, ∀ σ, mix (fun _ => 1 / 2) (matchHaz c σ) n <
        mix (fun _ => 1 / 2) (learnHaz 1 (fun _ _ => c₀) (fun ω => matchHaz c ω ω)) n) ∧
    (1 / 2 < c₀ → ∀ n σ, mix (fun _ => 1 / 2)
        (learnHaz 1 (fun _ _ => c₀) (fun ω => matchHaz c ω ω)) (n + 1) <
          mix (fun _ => 1 / 2) (matchHaz c σ) (n + 1)) := by
  have hp : ∀ ω : Bool, (0 : ℝ) ≤ 1 / 2 := fun _ => by norm_num
  have h1 : ∑ _ω : Bool, (1 / 2 : ℝ) = 1 := by simp
  have hh : ∀ σ ω i, 0 ≤ matchHaz c σ ω i ∧ matchHaz c σ ω i ≤ 1 := fun σ ω i => by
    unfold matchHaz; split_ifs <;> constructor <;> linarith
  have hℓ : ∀ (ω : Bool) (i : ℕ), 0 ≤ (fun _ _ => c₀ : Bool → ℕ → ℝ) ω i ∧
      (fun _ _ => c₀ : Bool → ℕ → ℝ) ω i ≤ 1 := fun _ _ => ⟨h00, h01⟩
  have hg : ∀ ω i, 0 ≤ matchHaz c ω ω i ∧ matchHaz c ω ω i ≤ 1 := fun ω i => hh ω ω i
  constructor
  · intro hlt
    exact learn_beats hp h1 hh hℓ hg (lam := c₀) (ε := 0) (fun ω => by simp)
      (fun ω n => by simp [matchHaz]) (fun σ => {!σ}) (q := 1 / 2) (fun σ => by simp) hc0
      (fun σ ω hω i => by simp at hω; subst hω; simp [matchHaz]) (by linarith)
  · intro hgt n σ
    -- a committed strategy survives surely in its own world
    have hk : ∀ m, 1 - 1 / 2 ≤ mix (fun _ => 1 / 2) (matchHaz c σ) m := fun m => by
      have hself : surv (matchHaz c σ σ) m = 1 := by
        have : matchHaz c σ σ = fun _ => 0 := by funext i; simp [matchHaz]
        rw [this, surv_const]; simp
      have hother := (surv_mem (matchHaz c σ (!σ)) (hh σ (!σ)) m).1
      unfold mix
      rw [Fintype.sum_bool]
      cases σ <;> simp only [Bool.not_true, Bool.not_false] at hself hother ⊢ <;>
        nlinarith [hself, hother]
    exact commit_beats_learn hp h1 Nat.one_pos hℓ hg (lam0 := c₀) (fun _ => le_rfl) hk
      (by linarith) n

/-- **At the threshold `c₀ = 1/2` committing weakly wins.** In the two-world example of
`match_threshold`, with one probing step of hazard exactly `1/2`, each committed strategy survives at
least as well as learning at every horizon `≥ 1`. (Equality can hold, e.g. at `c = 1`.) -/
theorem match_threshold_edge {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (n : ℕ) (σ : Bool) :
    mix (fun _ => 1 / 2) (learnHaz 1 (fun _ _ => (1 / 2 : ℝ)) (fun ω => matchHaz c ω ω)) (n + 1) ≤
      mix (fun _ => 1 / 2) (matchHaz c σ) (n + 1) := by
  have hp : ∀ ω : Bool, (0 : ℝ) ≤ 1 / 2 := fun _ => by norm_num
  have h1 : ∑ _ω : Bool, (1 / 2 : ℝ) = 1 := by simp
  have hh : ∀ σ ω i, 0 ≤ matchHaz c σ ω i ∧ matchHaz c σ ω i ≤ 1 := fun σ ω i => by
    unfold matchHaz; split_ifs <;> constructor <;> linarith
  have hℓ : ∀ (ω : Bool) (i : ℕ), 0 ≤ (fun _ _ => (1 / 2 : ℝ) : Bool → ℕ → ℝ) ω i ∧
      (fun _ _ => (1 / 2 : ℝ) : Bool → ℕ → ℝ) ω i ≤ 1 := fun _ _ => by norm_num
  have hg : ∀ ω i, 0 ≤ matchHaz c ω ω i ∧ matchHaz c ω ω i ≤ 1 := fun ω i => hh ω ω i
  have hL := learn_loss_real hp h1 Nat.one_pos hℓ hg (lam0 := 1 / 2) (fun _ => le_rfl) n
  have hk : 1 - 1 / 2 ≤ mix (fun _ => 1 / 2) (matchHaz c σ) (n + 1) := by
    have hself : surv (matchHaz c σ σ) (n + 1) = 1 := by
      have : matchHaz c σ σ = fun _ => 0 := by funext i; simp [matchHaz]
      rw [this, surv_const]; simp
    have hother := (surv_mem (matchHaz c σ (!σ)) (hh σ (!σ)) (n + 1)).1
    unfold mix
    rw [Fintype.sum_bool]
    cases σ <;> simp only [Bool.not_true, Bool.not_false] at hself hother ⊢ <;>
      nlinarith [hself, hother]
  linarith

end OWRV.LearnCost
