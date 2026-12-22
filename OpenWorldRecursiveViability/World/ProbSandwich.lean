/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Core.OpenWorldViability

/-!
# The sandwich in probability (OWRV-4)

The world class `ω` is drawn once from a finite class with prior weights `p` and then stays fixed.
A strategy `σ` (a function of the past world moves) either survives forever in `ω` or not. Its
**survival probability** is the prior weight of the worlds where it survives:

  `pStrat p σ x = ∑ ω, p ω · [σ survives in ω from x]`.

The benchmark is an agent told `ω` in advance: `pKnown p x = ∑ ω, p ω · [x ∈ Kern (known ω)]`.

* `pStrat_le_known` — no strategy beats knowing the world.
* `switching_one` — a state viable even when the world may switch class every step has a strategy
  with survival probability `1`.
* `pStrat_eq_known_iff` — a strategy attains the known-world benchmark **iff** it survives in every
  world of positive prior weight where survival is possible at all: no positive-probability world is
  given up.
* `blind_gap` — in the blind world (`OpenWorldViability.blind`) under a uniform prior, knowing the
  world gives survival `1`, while every strategy has survival at most `1/2`. The value of identifying
  the world before committing is `1/2`.

Survival here is all-or-nothing within a world (deterministic dynamics in each world). Noise inside
a world is the hazard model of `ViabilityStochastic`; combining the two is not done here.
-/

namespace OWRV.ProbSandwich

open OWRV.RecursiveViability OWRV.OpenWorldViability Classical

variable {Ω X A W : Type*} [Fintype Ω] (S : OWSys Ω X A W)

/-- `σ` keeps the state in `K` at every horizon in world `ω`. -/
def SafeIn (ω : Ω) (σ : Strat A W) (x : X) : Prop := ∀ n, SafeFor (known S ω) n x σ

/-- Survival probability of strategy `σ` from `x`. -/
noncomputable def pStrat (p : Ω → ℝ) (σ : Strat A W) (x : X) : ℝ :=
  ∑ ω, p ω * if SafeIn S ω σ x then 1 else 0

/-- Survival probability of an agent told the world in advance. -/
noncomputable def pKnown (p : Ω → ℝ) (x : X) : ℝ :=
  ∑ ω, p ω * if x ∈ Kern (known S ω) then 1 else 0

lemma ind_le {P Q : Prop} (h : P → Q) : (if P then (1 : ℝ) else 0) ≤ if Q then 1 else 0 := by
  by_cases hP : P
  · simp [hP, h hP]
  · by_cases hQ : Q <;> simp [hP, hQ]

/-- **No strategy beats knowing the world.** -/
theorem pStrat_le_known {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (σ : Strat A W) (x : X) :
    pStrat S p σ x ≤ pKnown S p x :=
  Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (ind_le fun h => recursive_sub_kern _ ⟨σ, h⟩) (hp ω)

theorem pKnown_le_one {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1) (x : X) :
    pKnown S p x ≤ 1 := by
  rw [← h1]
  refine Finset.sum_le_sum fun ω _ => ?_
  have : (if x ∈ Kern (known S ω) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  nlinarith [hp ω]

theorem pStrat_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (σ : Strat A W) (x : X) :
    0 ≤ pStrat S p σ x :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (by split_ifs <;> norm_num)

/-- Fewer admissible moves: a strategy safe against more moves is safe against fewer. -/
lemma safeFor_mono {F : X → A → W → X} {K : Set X} {adm adm' : X → Set W}
    (h : ∀ x, adm x ⊆ adm' x) :
    ∀ (n : ℕ) (x : X) (σ : Strat A W), SafeFor ⟨F, adm', K⟩ n x σ → SafeFor ⟨F, adm, K⟩ n x σ
  | 0, _, _, hs => hs
  | n + 1, x, σ, hs => ⟨hs.1, fun w hw => safeFor_mono h n _ _ (hs.2 w (h x hw))⟩

/-- **Switching-viable states survive with probability one.** -/
theorem switching_one [Nonempty A] {p : Ω → ℝ} (h1 : ∑ ω, p ω = 1) {x : X}
    (hx : x ∈ Kern (switching S Set.univ)) : ∃ σ, pStrat S p σ x = 1 := by
  obtain ⟨σ, hσ⟩ := (recursive_iff _ x).mpr hx
  refine ⟨σ, ?_⟩
  have hall : ∀ ω, SafeIn S ω σ x := fun ω n =>
    safeFor_mono (fun y w hw => Set.mem_biUnion (Set.mem_univ ω) hw) n x σ (hσ n)
  simp only [pStrat, hall, ite_true, mul_one, h1]

/-- **When a strategy matches the known-world benchmark.** -/
theorem pStrat_eq_known_iff {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (σ : Strat A W) (x : X) :
    pStrat S p σ x = pKnown S p x ↔
      ∀ ω, 0 < p ω → x ∈ Kern (known S ω) → SafeIn S ω σ x := by
  have hle : ∀ ω ∈ (Finset.univ : Finset Ω), p ω * (if SafeIn S ω σ x then (1 : ℝ) else 0) ≤
      p ω * (if x ∈ Kern (known S ω) then 1 else 0) := fun ω _ =>
    mul_le_mul_of_nonneg_left (ind_le fun h => recursive_sub_kern _ ⟨σ, h⟩) (hp ω)
  unfold pStrat pKnown
  rw [Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · intro h ω hpω hk
    by_contra hs
    have := h ω (Finset.mem_univ _)
    simp only [hs, hk, ite_false, ite_true, mul_zero, mul_one] at this
    linarith
  · intro h ω _
    rcases (hp ω).lt_or_eq with hpω | hpω
    · by_cases hk : x ∈ Kern (known S ω)
      · simp [h ω hpω hk, hk]
      · have : ¬ SafeIn S ω σ x := fun hs => hk (recursive_sub_kern _ ⟨σ, hs⟩)
        simp [this, hk]
    · simp [← hpω]

/-- **The value of identifying the world is `1/2` in the blind world.** -/
theorem blind_gap :
    pKnown blind (fun _ => 1 / 2) true = 1 ∧
      ∀ σ : Strat Bool Bool, pStrat blind (fun _ => 1 / 2) σ true ≤ 1 / 2 := by
  constructor
  · simp [pKnown, blind_known]
  · intro σ
    -- in the world that disagrees with the first action, the state leaves `K` at once
    have hfail : ¬ SafeIn blind (!(σ [])) σ true := by
      intro hs
      have h1 := (hs 1).2 (!(σ [])) rfl
      have : (true && (σ [] == !(σ []))) = true := h1
      cases σ [] <;> simp at this
    have hle : ∀ ω, (1 / 2 : ℝ) * (if SafeIn blind ω σ true then 1 else 0) ≤ 1 / 2 := fun ω => by
      split_ifs <;> norm_num
    unfold pStrat
    rw [Fintype.sum_bool]
    cases hb : σ [] with
    | false =>
      rw [hb] at hfail
      simp only [Bool.not_false] at hfail
      simp only [hfail, ite_false, mul_zero, zero_add]
      exact hle false
    | true =>
      rw [hb] at hfail
      simp only [Bool.not_true] at hfail
      simp only [hfail, ite_false, mul_zero, add_zero]
      exact hle true

end OWRV.ProbSandwich
