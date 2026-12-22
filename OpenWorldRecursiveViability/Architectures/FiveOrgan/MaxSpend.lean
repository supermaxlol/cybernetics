/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Architectures.FiveOrgan.ReflexiveFive

/-!
# Spending more is not surviving better: maximum entropy production is not implied (G18)

A common gloss on self-sustaining systems is that they "maximise dissipation" (the maximum
entropy production principle, MEPP). MEPP is a contested hypothesis in physics, not a theorem,
so it cannot be a premise of the five-organ claim. This module shows the viability model does
not imply it.

* `spend_more_dies`: in `noDelay` the empty configuration is viable, the Brake is affordable,
  and adding it makes the configuration non-viable (the gain-4 Brake amplifies an undelayed
  loop that needed no damping).
* `more_is_not_better`: so there is an admissible world and a viable configuration that one
  affordable extra organ destroys. Viability asks for the right spending, not the most.
* `poor_max_unaffordable`: when income is below the price of all five, maximum spending is never
  affordable, while (`noDelayPoor`) a zero-cost configuration still survives.

Scope: one deterministic linear model. Whether real systems dissipate maximally is an empirical
question (EMP?).
-/

namespace OWRV.MaxSpend
open OWRV.Coupled OWRV.CoupledAblation OWRV.ReflexiveFive

/-- `noDelay` with income below the price of all five capacities. -/
noncomputable def noDelayPoor : Env := mk 1 (1 / 4) (7 / 4) 3 false true (2 / 5)

/-- **Adding an affordable Brake kills a viable configuration.** -/
theorem spend_more_dies :
    Viable (drop false false false false false) noDelay ∧
      cost (drop false false false true false) noDelay ≤ noDelay.income ∧
      ¬ Viable (drop false false false true false) noDelay := by
  have ok : noDelay.Ok := mk_ok (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by ev ok, by norm_num [cost, noDelay, mk, drop], ?_⟩
  rw [viable_closed ok]
  norm_num [cost, Stable, peakC, sfac, lat, L1, Hc, noDelay, mk, drop]

/-- **More spending is not monotonically better.** -/
theorem more_is_not_better :
    ∃ E : Env, E.Ok ∧ ∃ C C' : Cfg, Viable C E ∧ cost C' E ≤ E.income ∧ ¬ Viable C' E ∧
      cost C E < cost C' E :=
  ⟨noDelay, mk_ok (by norm_num) (by norm_num) (by norm_num), _, _, spend_more_dies.1,
    spend_more_dies.2.1, spend_more_dies.2.2, by norm_num [cost, noDelay, mk, drop]⟩

/-- All five capacities on. -/
def five : Cfg := drop true true true true true

/-- **Below the price of all five, maximum spending is never viable.** -/
theorem poor_max_unaffordable {E : Env} (h : E.income < cost five E) : ¬ Viable five E :=
  fun hv => absurd hv.1 (not_le.2 h)

/-- …while the zero-cost configuration survives the poor undelayed world. -/
theorem poor_empty_survives :
    ¬ Viable five noDelayPoor ∧ Viable (drop false false false false false) noDelayPoor := by
  have ok : noDelayPoor.Ok := mk_ok (by norm_num) (by norm_num) (by norm_num)
  refine ⟨poor_max_unaffordable (by norm_num [cost, five, noDelayPoor, mk, drop]), ?_⟩
  rw [viable_closed ok]
  norm_num [cost, Stable, peakC, sfac, lat, L1, Hc, noDelayPoor, mk, drop]

end OWRV.MaxSpend
