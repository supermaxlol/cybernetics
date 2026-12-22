/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.CapacityCost

/-!
# The reserve is an accumulator: income and reserve are monotone; slack is pre-paid reserve
(U2 → C1)

In `reconfSys η v X κ g p` the reserve `R` enters only as a running balance (`R' = R + g − κ|u| − p b`)
and only through the constraint `R ≥ 0`. The response and the error path do not depend on it.

* `kernN_mono`, `kern_mono`: more income or more reserve never hurts: viable at `(g, R)` ⇒ viable at
  `(g', R')` for `g ≤ g'`, `R ≤ R'` (finite horizons and the full kernel).
* `slack_prepay`: over `n` steps, extra income `s ≥ 0` per step is worth at most `n s` of reserve up
  front: viable for `n` steps at income `g + s` from `R` ⇒ viable for `n` steps at income `g` from
  `R + n s`.
* `slack_sandwich`: together, `KernN g n` at `R` ⊆ `KernN (g+s) n` at `R` ⊆ `KernN g n` at `R + n s`.
* `kern_slack_necessary`: so every state viable at income `g + s` satisfies, for every horizon `n`,
  all the `n`-step necessary conditions of the income-`g` system with reserve `R + n s`.

So any finite-horizon necessary condition proved at zero slack (`g = κ d`, as in `ClimbKernel`)
transfers to positive slack `g = κ d + s` with `R` replaced by `R + n s`. A statement about the model.
-/

namespace OWRV.ReserveShift

open OWRV.RecursiveViability OWRV.CapacityCost

variable {η v X κ p : ℝ}

/-- **Finite horizon: more income and more reserve never hurt.** -/
theorem kernN_mono {g g' : ℝ} (hg : g ≤ g') :
    ∀ (n : ℕ) (e R R' ρ : ℝ), R ≤ R' → (e, R, ρ) ∈ KernN (reconfSys η v X κ g p) n →
      (e, R', ρ) ∈ KernN (reconfSys η v X κ g' p) n := by
  intro n
  induction n with
  | zero =>
    intro e R R' ρ hR h
    exact ⟨h.1, le_trans h.2 hR⟩
  | succ n ih =>
    intro e R R' ρ hR h
    obtain ⟨hK, a, ha⟩ := h
    refine ⟨⟨hK.1, le_trans hK.2 hR⟩, a, fun w _ => ?_⟩
    have h' := ha w (Set.mem_univ _)
    exact ih _ _ _ _ (by linarith) h'

/-- **More income and more reserve never hurt.** -/
theorem kern_mono {g g' e R R' ρ : ℝ} (hg : g ≤ g') (hR : R ≤ R')
    (h : (e, R, ρ) ∈ Kern (reconfSys η v X κ g p)) :
    (e, R', ρ) ∈ Kern (reconfSys η v X κ g' p) := by
  refine ⟨{x | ∃ R₀ ≤ x.2.1, (x.1, R₀, x.2.2) ∈ Kern (reconfSys η v X κ g p)}, ⟨?_, ?_⟩,
    R, hR, h⟩
  · rintro ⟨e, R, ρ⟩ ⟨R₀, hR₀, hk⟩
    have := (kern_inv _).1 hk
    exact ⟨this.1, le_trans this.2 hR₀⟩
  · rintro ⟨e, R, ρ⟩ ⟨R₀, hR₀, hk⟩
    obtain ⟨a, ha⟩ := (kern_inv _).2 _ hk
    refine ⟨a, fun w _ => ⟨_, ?_, ha w (Set.mem_univ _)⟩⟩
    show R₀ + g - _ - _ ≤ R + g' - _ - _
    linarith

/-- **Slack is worth at most `n s` of reserve up front.** -/
theorem slack_prepay {g s : ℝ} (hs : 0 ≤ s) :
    ∀ (n : ℕ) (e R ρ : ℝ), (e, R, ρ) ∈ KernN (reconfSys η v X κ (g + s) p) n →
      (e, R + n * s, ρ) ∈ KernN (reconfSys η v X κ g p) n := by
  intro n
  induction n with
  | zero =>
    intro e R ρ h
    obtain ⟨h1, h2⟩ := h
    exact ⟨h1, by simpa using h2⟩
  | succ n ih =>
    intro e R ρ h
    obtain ⟨hK, a, ha⟩ := h
    refine ⟨⟨hK.1, by have := hK.2; push_cast; nlinarith⟩, a, fun w _ => ?_⟩
    have h' := ih _ _ _ (ha w (Set.mem_univ _))
    convert h' using 1
    simp only [reconfSys, Prod.mk.injEq]
    refine ⟨trivial, ?_, trivial⟩
    push_cast; ring

/-- **The slack sandwich.** -/
theorem slack_sandwich {g s e R ρ : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    ((e, R, ρ) ∈ KernN (reconfSys η v X κ g p) n →
      (e, R, ρ) ∈ KernN (reconfSys η v X κ (g + s) p) n) ∧
    ((e, R, ρ) ∈ KernN (reconfSys η v X κ (g + s) p) n →
      (e, R + n * s, ρ) ∈ KernN (reconfSys η v X κ g p) n) :=
  ⟨fun h => kernN_mono (by linarith) n e R R ρ le_rfl h, slack_prepay hs n e R ρ⟩

/-- **Viable at positive slack ⇒ every zero-slack horizon condition with reserve `R + n s`.** -/
theorem kern_slack_necessary {g s e R ρ : ℝ} (hs : 0 ≤ s)
    (h : (e, R, ρ) ∈ Kern (reconfSys η v X κ (g + s) p)) (n : ℕ) :
    (e, R + n * s, ρ) ∈ KernN (reconfSys η v X κ g p) n :=
  slack_prepay hs n e R ρ (kern_sub_kernN _ n h)

end OWRV.ReserveShift
