/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.World.Predict

/-!
# How long to probe (OWRV-5b)

A first step toward choosing the strategy and the identification phase together. The agent probes
for `T` steps, each with hazard `c₀`, then plays the strategy matched to the identified world.
Probes are noiseless and binary, so the world is identified after `T` steps exactly when some
assignment of outcome sequences to worlds is injective (`Feasible`).

* `feasible_iff`: `T` probes can identify the world iff `T ≥ ⌈log₂ |Ω|⌉`
  (necessity is `Predict.identify_steps`; sufficiency is a binary code).
* `optimal_length`: among lengths that identify the world, survival through the probing phase,
  `(1 − c₀)^T`, is largest at `T = ⌈log₂ |Ω|⌉`, and every longer phase is strictly worse when
  `0 < c₀ < 1`.
* `best_survival`: the best achievable survival through identification is exactly
  `(1 − c₀)^⌈log₂ |Ω|⌉`.

Limits: probes are noiseless, the hazard per probe is the same in every world, and the matched
strategy is assumed to survive after identification. Noisy probes, and stopping early on lucky
outcomes, are not covered.
-/

namespace OWRV.JointStrategy

open Finset

variable (Ω : Type*) [Fintype Ω]

/-- `T` binary probes can identify the world. -/
def Feasible (T : ℕ) : Prop := ∃ f : Ω → Fin T → Bool, Function.Injective f

variable {Ω}

theorem feasible_iff {T : ℕ} : Feasible Ω T ↔ Nat.clog 2 (Fintype.card Ω) ≤ T := by
  constructor
  · rintro ⟨f, hf⟩
    exact OWRV.Predict.identify_steps f hf
  · intro hT
    have h1 : Fintype.card Ω ≤ 2 ^ Nat.clog 2 (Fintype.card Ω) :=
      Nat.le_pow_clog (by norm_num) _
    have h2 : 2 ^ Nat.clog 2 (Fintype.card Ω) ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) hT
    have hc : Fintype.card Ω ≤ Fintype.card (Fin T → Bool) := by
      simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h1.trans h2
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    exact ⟨e, e.injective⟩

theorem feasible_clog : Feasible Ω (Nat.clog 2 (Fintype.card Ω)) := feasible_iff.mpr le_rfl

/-- **Probe no longer than necessary.** -/
theorem optimal_length {c₀ : ℝ} (h0 : 0 < c₀) (h1 : c₀ < 1) {T : ℕ} (hT : Feasible Ω T) :
    (1 - c₀) ^ T ≤ (1 - c₀) ^ Nat.clog 2 (Fintype.card Ω) ∧
      (Nat.clog 2 (Fintype.card Ω) < T →
        (1 - c₀) ^ T < (1 - c₀) ^ Nat.clog 2 (Fintype.card Ω)) := by
  refine ⟨pow_le_pow_of_le_one (by linarith) (by linarith) (feasible_iff.mp hT), fun hlt => ?_⟩
  exact pow_lt_pow_right_of_lt_one₀ (by linarith) (by linarith) hlt

/-- **The best survival through identification.** -/
theorem best_survival {c₀ : ℝ} (h0 : 0 < c₀) (h1 : c₀ < 1) :
    IsGreatest {s : ℝ | ∃ T, Feasible Ω T ∧ s = (1 - c₀) ^ T}
      ((1 - c₀) ^ Nat.clog 2 (Fintype.card Ω)) := by
  refine ⟨⟨_, feasible_clog, rfl⟩, ?_⟩
  rintro s ⟨T, hT, rfl⟩
  exact (optimal_length h0 h1 hT).1

end OWRV.JointStrategy
