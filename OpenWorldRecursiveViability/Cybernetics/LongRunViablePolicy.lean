/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Cybernetics.DynamicAllocation
import OpenWorldRecursiveViability.Optimization.DiscountedRobust

/-!
# Long-run optimization inside the viability kernel

`DynamicAllocation` already filters actions by the greatest robust viability
kernel. This module adds the missing lifetime objective: among actions that
remain in that kernel under every modeled outcome, choose the stationary
policy minimizing worst-case discounted lifetime cost. A reward objective is
represented by negative cost.

The theorem applies to finite state/action/outcome models. The state type can
contain material condition, reserves, capabilities, evidence, ontology, model
version, governance, and a sufficient record of inherited decisions. A model
that omits a history item that affects future transitions is not Markov and
must enlarge its state before using this stationary result.
-/

namespace OWRV.LongRunViability

noncomputable section
open scoped Classical

variable {X A E : Type*} [Fintype X] [Fintype A] [Fintype E]
  (m : RDS.DynamicAllocation.Model X A E)

/-- States from which some policy can remain safe indefinitely. -/
abbrev ViableState :=
  {x : X // x ∈ RDS.DynamicAllocation.viabilityKernel m}

/-- Current decisions that preserve the viability kernel for every admissible
outcome. -/
abbrev ViableAction (x : ViableState m) :=
  {a : A // RDS.DynamicAllocation.kernelAction m x.1 a}

/-- Actual outcomes allowed by the model at this state. -/
abbrev ViableOutcome (x : ViableState m) (_a : ViableAction m x) :=
  {e : E // m.admissible x.1 e}

noncomputable instance viableStateFintype : Fintype (ViableState m) := by
  classical
  exact Fintype.ofFinite _

noncomputable instance viableActionFintype (x : ViableState m) :
    Fintype (ViableAction m x) := by
  classical
  exact Fintype.ofFinite _

instance viableActionNonempty (x : ViableState m) :
    Nonempty (ViableAction m x) := by
  obtain ⟨_, a, ha⟩ := RDS.DynamicAllocation.kernel_action_exists m x.2
  exact ⟨⟨a, ha⟩⟩

noncomputable instance viableOutcomeFintype (x : ViableState m)
    (_a : ViableAction m x) : Fintype (ViableOutcome m x _a) := by
  classical
  exact Fintype.ofFinite _

class AdmissibleOutcomesNonempty : Prop where
  exists_at : ∀ x : ViableState m, ∃ e : E, m.admissible x.1 e

instance [h : AdmissibleOutcomesNonempty m] (x : ViableState m)
    (a : ViableAction m x) : Nonempty (ViableOutcome m x a) := by
  obtain ⟨e, he⟩ := h.exists_at x
  exact ⟨⟨e, he⟩⟩

/-- The next viable state, with the kernel-preservation proof carried along. -/
def nextViable (x : ViableState m) (a : ViableAction m x)
    (e : ViableOutcome m x a) : ViableState m :=
  ⟨m.next x.1 a.1 e.1, a.2.2 e.1 e.2⟩

/-- Cost may include short-run operating expense, investment, maintenance,
model revision, damage, and any long-run objective supplied by the application. -/
def viableCost (cost : X → A → E → ℝ) (x : ViableState m)
    (a : ViableAction m x) (e : ViableOutcome m x a) : ℝ :=
  cost x.1 a.1 e.1

/-- Bellman policy restricted to viable actions. -/
noncomputable def policy [AdmissibleOutcomesNonempty m]
    (cost : X → A → E → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hβ' : β < 1)
    (x : ViableState m) :
    ViableAction m x := by
  exact OWRV.DiscountedRobust.optimalPolicy (ViableAction m)
    (ViableOutcome m) (nextViable m) (viableCost m cost) β hβ hβ' x

theorem policy_preserves_kernel [AdmissibleOutcomesNonempty m]
    (cost : X → A → E → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hβ' : β < 1)
    (x : ViableState m) (e : ViableOutcome m x (policy m cost β hβ hβ' x)) :
    m.next x.1 (policy m cost β hβ hβ' x).1 e.1 ∈
      RDS.DynamicAllocation.viabilityKernel m := by
  exact (policy m cost β hβ hβ' x).2.2 e.1 e.2

theorem policy_safe_at_every_step [AdmissibleOutcomesNonempty m]
    (cost : X → A → E → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hβ' : β < 1)
    (x₀ : ViableState m)
    (ω : OWRV.DiscountedRobust.Response (ViableAction m) (ViableOutcome m))
    (n : ℕ) :
    m.safe ((OWRV.DiscountedRobust.path (ViableAction m) (ViableOutcome m)
      (nextViable m) (OWRV.DiscountedRobust.stationary (ViableAction m)
        (ViableOutcome m) (nextViable m) (viableCost m cost) β hβ hβ')
      ω x₀ n).2).1 := by
  exact (RDS.DynamicAllocation.kernel_action_exists m
    ((OWRV.DiscountedRobust.path (ViableAction m) (ViableOutcome m)
      (nextViable m) (OWRV.DiscountedRobust.stationary (ViableAction m)
        (ViableOutcome m) (nextViable m) (viableCost m cost) β hβ hβ')
      ω x₀ n).2).2).1

/-- Global discounted minimax result on the viability kernel. The selected
stationary policy beats the value bound against every outcome sequence; for
any history-dependent policy, an adversarial modeled response attains at
least that cost. -/
theorem lifetime_minimax [AdmissibleOutcomesNonempty m]
    (cost : X → A → E → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hβ' : β < 1)
    (x₀ : ViableState m) :
    (∀ ω : OWRV.DiscountedRobust.Response (ViableAction m) (ViableOutcome m),
      OWRV.DiscountedRobust.lifetimeCost β
        (OWRV.DiscountedRobust.stageCost (ViableAction m) (ViableOutcome m)
          (nextViable m) (viableCost m cost)
          (OWRV.DiscountedRobust.stationary (ViableAction m) (ViableOutcome m)
            (nextViable m) (viableCost m cost) β hβ hβ') ω x₀) ≤
        OWRV.DiscountedRobust.optimalValue (ViableAction m) (ViableOutcome m)
          (nextViable m) (viableCost m cost) β hβ hβ' x₀) ∧
    (∀ π : OWRV.DiscountedRobust.Strategy (ViableAction m),
      ∃ ω : OWRV.DiscountedRobust.Response (ViableAction m) (ViableOutcome m),
        OWRV.DiscountedRobust.optimalValue (ViableAction m) (ViableOutcome m)
          (nextViable m) (viableCost m cost) β hβ hβ' x₀ ≤
          OWRV.DiscountedRobust.lifetimeCost β
            (OWRV.DiscountedRobust.stageCost (ViableAction m) (ViableOutcome m)
              (nextViable m) (viableCost m cost) π ω x₀)) := by
  exact ⟨
    OWRV.DiscountedRobust.stationary_upper (ViableAction m)
      (ViableOutcome m) (nextViable m) (viableCost m cost) β hβ hβ' x₀,
    OWRV.DiscountedRobust.adversarial_lower (ViableAction m)
      (ViableOutcome m) (nextViable m) (viableCost m cost) β hβ hβ' x₀⟩

end
end OWRV.LongRunViability
