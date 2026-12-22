/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.InfiniteSurvivalSharp

/-!
# Surplus-funded adaptive detector upgrades

An upgrade decision may depend on the realized history and the current reserve.  The induced
observation laws are therefore history-dependent kernels, which are already allowed by
`InfiniteSurvivalSharp`.  This file makes the funding rule explicit and proves that a reserve
buffer remains after any upgrade selected by the rule, while reusing the uniform infinite-horizon
detection theorem for the upgraded kernels.

The resource-path and component-safety certificate remains a model premise: it must charge both
the upgrade cost and any continuing sensor upkeep.
-/

namespace OWRV.SurplusFundedUpgrade

open Finset MeasureTheory ProbabilityTheory OWRV.InfiniteSurvivalSharp OWRV.InfiniteSurvival

noncomputable section

variable {Ω Θ : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω]
  [MeasurableSingletonClass Ω] [Fintype Θ]

/-- Upgrade when reserve exceeds the protected buffer by at least the upgrade cost. -/
def fundedDesign (reserve buffer cost : ℕ → List Ω → ℝ) : ℕ → List Ω → Bool :=
  fun i h => if buffer i h + cost i h ≤ reserve i h then true else false

/-- Cost charged by the history-contingent upgrade decision. -/
def chargedUpgradeCost (reserve buffer cost : ℕ → List Ω → ℝ) : ℕ → List Ω → ℝ :=
  fun i h => if fundedDesign reserve buffer cost i h then cost i h else 0

omit [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Θ] in
/-- If an upgrade is selected only when funded, reserve remaining after purchase still covers the
protected buffer.  This is the basic budget step used by the integrated certificate. -/
theorem funded_upgrade_preserves_buffer
    (reserve buffer cost : ℕ → List Ω → ℝ)
    (hbuffer : ∀ i h, buffer i h ≤ reserve i h) :
    ∀ i h, buffer i h ≤ reserve i h - chargedUpgradeCost reserve buffer cost i h := by
  intro i h
  by_cases hf : buffer i h + cost i h ≤ reserve i h
  · simp [chargedUpgradeCost, fundedDesign, hf]
    linarith
  · simp [chargedUpgradeCost, fundedDesign, hf]
    exact hbuffer i h

/-- History available at the beginning of epoch `i`, before its change can occur. -/
def histAtEpochStart (Tf Wf : ℕ → ℕ) (i : ℕ) (h : List Ω) : List Ω :=
  (h.reverse.take (epochStart Tf Wf i)).reverse

/-- Effective observation envelope for the design funded at the beginning of the epoch.
The design is then held fixed for that epoch, so an upgrade cannot be triggered by the very
storm it is supposed to detect. -/
def effectiveEnvelope (Tf Wf : ℕ → ℕ) (reserve buffer cost : ℕ → List Ω → ℝ)
    (q : ℕ → Bool → List Ω → Ω → ℝ) : ℕ → List Ω → Ω → ℝ :=
  fun i h ω => q i
    (fundedDesign reserve buffer cost i (histAtEpochStart Tf Wf i h)) h ω

/-- Effective post-change law for the same pre-funded, epoch-fixed detector design. -/
def effectivePostLaw (Tf Wf : ℕ → ℕ) (reserve buffer cost : ℕ → List Ω → ℝ)
    (ν : ℕ → Bool → Θ → List Ω → Ω → ℝ) : ℕ → Θ → List Ω → Ω → ℝ :=
  fun i θ h ω => ν i
    (fundedDesign reserve buffer cost i (histAtEpochStart Tf Wf i h)) θ h ω

/-- **Infinite-horizon detection with surplus-triggered sensor upgrades.**

The upgrade is chosen from the reserve and history at the beginning of each epoch, before any
change in that epoch; the chosen design remains in force throughout the epoch. For whichever
design is selected, the resulting history-dependent observation laws must satisfy the same
per-epoch envelope, prior-floor, and Chernoff bounds as the base theorem.  `hsum` allocates one
total risk budget over infinitely many epochs.  The conclusion gives the infinite-horizon
probability guarantee and the post-purchase reserve buffer.  A physical-safety conclusion follows
when the system's safety certificate uses these post-purchase reserves and charges ongoing sensor
upkeep in its net surpluses. -/
theorem surplus_triggered_upgrade_survival
    {Tf Wf : ℕ → ℕ}
    {μs : ℕ → List Ω → Ω → ℝ}
    {q : ℕ → Bool → List Ω → Ω → ℝ}
    {ν : ℕ → Bool → Θ → List Ω → Ω → ℝ}
    {prs : ℕ → Θ → ℝ} {As βs ss : ℕ → ℝ} {pmin ε : ℝ}
    {advPost : ℕ → List Ω → Θ}
    (reserve buffer cost : ℕ → List Ω → ℝ)
    (hcost0 : ∀ i h, 0 ≤ cost i h)
    (hμ0 : ∀ i h ω, 0 ≤ μs i h ω) (hμ1 : ∀ i h, ∑ ω, μs i h ω = 1)
    (hν0 : ∀ i b θ h ω, 0 < ν i b θ h ω)
    (hν1 : ∀ i b θ h, ∑ ω, ν i b θ h ω = 1)
    (hA : ∀ i, 0 < As i)
    (hq : ∀ i h ω, 0 < effectiveEnvelope Tf Wf reserve buffer cost q i h ω)
    (hdom : ∀ i h ω, μs i h ω ≤ effectiveEnvelope Tf Wf reserve buffer cost q i h ω)
    (hpr0 : ∀ i θ, 0 ≤ prs i θ) (hpr1 : ∀ i, ∑ θ, prs i θ ≤ 1)
    (hpmin : 0 < pmin) (hpr_lo : ∀ i θ, pmin ≤ prs i θ)
    (hs0 : ∀ i, 0 < ss i) (hβ0 : ∀ i, 0 ≤ βs i)
    (hβ : ∀ i θ h, ∑ ω,
      (effectiveEnvelope Tf Wf reserve buffer cost q i h ω) ^ (ss i) *
        (effectivePostLaw Tf Wf reserve buffer cost ν i θ h ω) ^ (1 - ss i) ≤ βs i)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hsum : ∀ N, ∑ i ∈ range N,
      (1 / As i + (βs i) ^ (Wf i + 1) *
        ((As i / pmin) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) ^ (ss i)) ≤ ε)
    (hbuffer : ∀ i h, buffer i h ≤ reserve i h) :
    (1 - ε ≤
      (trajLaw (epochLawReactive Tf Wf μs
        (effectivePostLaw Tf Wf reserve buffer cost ν) advPost)
        (epochLawReactive_nonneg hμ0
          (fun j θ h ω => (hν0 j
            (fundedDesign reserve buffer cost j (histAtEpochStart Tf Wf j h)) θ h ω).le))
        (epochLawReactive_sum hμ1
          (fun j θ h => hν1 j
            (fundedDesign reserve buffer cost j (histAtEpochStart Tf Wf j h)) θ h))
        (SurviveForever Tf Wf (effectiveEnvelope Tf Wf reserve buffer cost q)
          (effectivePostLaw Tf Wf reserve buffer cost ν) prs As)).toReal) ∧
    (∀ i h, buffer i h ≤
      reserve i h - chargedUpgradeCost reserve buffer cost i h) ∧
    (∀ i h, 0 ≤ chargedUpgradeCost reserve buffer cost i h) := by
  refine ⟨?_, ?_, ?_⟩
  · exact infinite_survival_prob_reactive hμ0 hμ1
      (fun i θ h ω => hν0 i
        (fundedDesign reserve buffer cost i (histAtEpochStart Tf Wf i h)) θ h ω)
      (fun i θ h => hν1 i
        (fundedDesign reserve buffer cost i (histAtEpochStart Tf Wf i h)) θ h)
      hA (by intro i h ω; exact hq i h ω)
      (by intro i h ω; exact hdom i h ω)
      hpr0 hpr1 hpmin hpr_lo hs0 hβ0 hβ hε0 hε1 hsum
  · exact funded_upgrade_preserves_buffer reserve buffer cost hbuffer
  · intro i h
    by_cases hf : buffer i h + cost i h ≤ reserve i h
    · simp [chargedUpgradeCost, fundedDesign, hf]
      exact hcost0 i h
    · simp [chargedUpgradeCost, fundedDesign, hf]

end -- noncomputable section

end OWRV.SurplusFundedUpgrade
