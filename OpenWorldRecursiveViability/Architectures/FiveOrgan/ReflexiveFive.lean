/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Architectures.FiveOrgan.CoupledAblation
import OpenWorldRecursiveViability.Core.RecursiveViability

/-!
# Reflexive five: five world features force five functions, or the system is exploitable (G13)

The design-principle form of the five-organ hypothesis
(`five-organ-theory/notes/23_reflexive_five_hypothesis.md`):

> A system that must stay inside its viable set, in a world with **exposure, hidden drift,
> overload, delayed feedback and change**, must carry out all five functions. If one is missing,
> the world has an admissible course that drives it out. Remove a feature and the matching
> function is no longer needed.

## Part 1: "or be exploited", for any system

For any `Sys` (any states, actions, world moves) and any feedback policy `π`, `Reach S π x` is the
set of states the world can push the system into from `x` while it follows `π`.

* `unexploitable_iff`: `x` is in the viability kernel **iff** some policy keeps every reachable
  state safe.
* `exploited`: outside the kernel, **every** policy has an admissible run that leaves `K`. There
  is no clever play left: whatever the system does, the world can break it.

## Part 2: the five rows, in one coupled model

The frame is `Coupled` (one shared state, five capacities, worst case), with the template
`CoupledAblation.mk`. The five world features are its settings: shock size `D` (exposure),
drift `Θ` (hidden state), channel count `K` (overload), `delay`, `shift` (change).

* `all_features_all_functions`: with all five features on (`hostile`), every configuration that
  lacks any function is not viable, and by `coupled_exploited` the world then has an admissible
  path that breaks the state bound or the resource budget.
* One row per feature, switching that feature off (or down) while keeping the rest:
  `change_row` (Watcher), `drift_row` (Memory), `exposure_row` (Skin), `delay_row` (Brake),
  `overload_row` (Spotlight).
* `rows_not_one_to_one`: the coupling. Turning delay off frees **all five** functions (the
  undelayed dead-beat loop cancels everything); turning drift off frees the Watcher too (it has
  nothing to watch). Functions are not independent parts.

Scope. Part 1 is general. Part 2 is one deterministic, linear, worst-case model with specific
numbers; it shows that the design principle is **consistent and non-vacuous**, not that real
systems obey it. Earlier modules prove the limits: no capacity is needed in every world
(`CoupledRoles.no_capacity_always_necessary`), one generalist part can serve every demand
(`OrganCount.generalist_survives`), and no finite list covers an open world
(`OpenWorld.open_world_incomplete`). Whether a business, market or nation has all five features is
an empirical question (EMP?).
-/

namespace OWRV.ReflexiveFive

/-! ## Part 1: exploitability for any system -/

section General
open OWRV.RecursiveViability

variable {X A W : Type*} (S : Sys X A W)

/-- States the world can push the system into from `x` while it follows policy `π`. -/
inductive Reach (π : X → A) (x : X) : X → Prop
  | base : Reach π x x
  | step {y : X} {w : W} : Reach π x y → w ∈ S.adm y → Reach π x (S.F y (π y) w)

/-- A policy that keeps every reachable state safe keeps `x` in the kernel. -/
theorem kern_of_safe_policy {π : X → A} {x : X} (h : ∀ y, Reach S π x y → y ∈ S.K) :
    x ∈ Kern S :=
  ⟨{y | Reach S π x y}, ⟨fun y hy => h y hy, fun y hy => ⟨π y, fun _ hw => Reach.step hy hw⟩⟩,
    Reach.base⟩

/-- **Kernel ⇔ some policy cannot be exploited.** -/
theorem unexploitable_iff [Nonempty A] (x : X) :
    x ∈ Kern S ↔ ∃ π : X → A, ∀ y, Reach S π x y → y ∈ S.K := by
  classical
  refine ⟨fun hx => ?_, fun ⟨π, h⟩ => kern_of_safe_policy S h⟩
  let π : X → A := fun y =>
    if h : ∃ a, ∀ w ∈ S.adm y, S.F y a w ∈ Kern S then h.choose else Classical.arbitrary A
  have hk : ∀ y, Reach S π x y → y ∈ Kern S := by
    intro y hy
    induction hy with
    | base => exact hx
    | step _ hw ih =>
      have hex := (kern_inv S).2 _ ih
      simp only [π]
      split
      · rename_i h; exact h.choose_spec _ hw
      · contradiction
  exact ⟨π, fun y hy => (kern_inv S).1 (hk y hy)⟩

/-- **Outside the kernel every policy is exploitable:** the world has an admissible run out of
`K`, whatever the system does. -/
theorem exploited {x : X} (hx : x ∉ Kern S) (π : X → A) : ∃ y, Reach S π x y ∧ y ∉ S.K := by
  by_contra h
  push Not at h
  exact hx (kern_of_safe_policy S h)

end General

/-! ## Part 2: the five rows in the coupled model -/

section Rows
open OWRV.Coupled OWRV.CoupledAblation

/-- **In the coupled model, not viable means exploitable:** some admissible environment path
breaks the state bound or runs the resources out. -/
theorem coupled_exploited {C : Cfg} {E : Env} (hE : E.Ok) {R0 : ℝ} (h0 : 0 ≤ R0)
    (hC : ¬ Viable C E) :
    ∃ r, Adm E r ∧ ∃ n : ℕ, ¬ (|traj C E r n| ≤ E.X ∧ 0 ≤ R0 + n * (E.income - cost C E)) := by
  rw [viable_iff hE h0] at hC
  push Not at hC
  obtain ⟨r, hr, n, hn⟩ := hC
  exact ⟨r, hr, n, fun h => absurd h.2 (not_le.2 (hn h.1))⟩

/-- Hostile with no regime shift. -/
noncomputable def noChange : Env := mk 1 (1 / 4) (7 / 4) 3 true false 1
/-- Hostile with no drift. -/
noncomputable def noDrift : Env := mk 1 0 (7 / 4) 3 true true 1
/-- Hostile with half the shock size. -/
noncomputable def lowExposure : Env := mk (1 / 2) (1 / 4) (7 / 4) 3 true true 1
/-- Hostile with no delay. -/
noncomputable def noDelay : Env := mk 1 (1 / 4) (7 / 4) 3 false true 1
/-- Low exposure with a single channel (no overload). -/
noncomputable def noOverload : Env := mk (1 / 2) (1 / 4) (7 / 4) 1 true true 1

/-- The full set with one function removed. -/
def drop (s m p b w : Bool) : Cfg := ⟨s, m, p, b, w⟩

macro "ev" ok:term : tactic => `(tactic| (
  rw [viable_closed $ok]
  norm_num [cost, Stable, peakC, sfac, lat, L1, Hc, noChange, noDrift, lowExposure, noDelay,
    noOverload, mk, drop]))

/-- **All five features on: all five functions needed, else exploitable.** -/
theorem all_features_all_functions (C : Cfg) (hC : Viable C hostile) :
    C.S = true ∧ C.M = true ∧ C.P = true ∧ C.B = true ∧ C.W = true :=
  (hostile_table C).1 hC

/-- **Change row.** With change, the Watcher is needed; without it, the other four suffice. -/
theorem change_row :
    (∀ C : Cfg, C.W = false → ¬ Viable C hostile) ∧ Viable (drop true true true true false) noChange :=
  ⟨fun C hW h => by simp [(all_features_all_functions C h).2.2.2.2] at hW,
    by ev (show noChange.Ok from mk_ok (by norm_num) (by norm_num) (by norm_num))⟩

/-- **Drift row.** With hidden drift, Memory is needed; without drift, it is not. -/
theorem drift_row :
    (∀ C : Cfg, C.M = false → ¬ Viable C hostile) ∧ Viable (drop true false true true true) noDrift :=
  ⟨fun C hM h => by simp [(all_features_all_functions C h).2.1] at hM,
    by ev (show noDrift.Ok from mk_ok (by norm_num) (by norm_num) (by norm_num))⟩

/-- **Exposure row.** With large shocks, Skin is needed; with smaller ones, it is not. -/
theorem exposure_row :
    (∀ C : Cfg, C.S = false → ¬ Viable C hostile) ∧
      Viable (drop false true true true true) lowExposure :=
  ⟨fun C hS h => by simp [(all_features_all_functions C h).1] at hS,
    by ev (show lowExposure.Ok from mk_ok (by norm_num) (by norm_num) (by norm_num))⟩

/-- **Delay row.** With delayed feedback, the Brake is needed; without delay, it is not. -/
theorem delay_row :
    (∀ C : Cfg, C.B = false → ¬ Viable C hostile) ∧ Viable (drop true true true false true) noDelay :=
  ⟨fun C hB h => by simp [(all_features_all_functions C h).2.2.2.1] at hB,
    by ev (show noDelay.Ok from mk_ok (by norm_num) (by norm_num) (by norm_num))⟩

/-- **Overload row.** With several channels to watch, the Spotlight is needed; with one channel,
it is not (in the moderate-exposure world, where the Spotlight is not also needed as a shock
filter). -/
theorem overload_row :
    (∀ C : Cfg, C.P = false → ¬ Viable C lowExposure) ∧
      Viable (drop true true false true true) noOverload := by
  refine ⟨fun C hP => ?_, by ev (show noOverload.Ok from mk_ok (by norm_num) (by norm_num) le_rfl)⟩
  rw [viable_closed (show lowExposure.Ok from mk_ok (by norm_num) (by norm_num) (by norm_num))]
  rcases C with ⟨s, m, p, b, w⟩
  cases hP
  cases s <;> cases m <;> cases b <;> cases w <;>
    norm_num [cost, Stable, peakC, sfac, lat, L1, Hc, lowExposure, mk]

/-- **The rows are coupled, not one-to-one.** Without delay, no function is needed at all;
without drift, neither Memory nor the Watcher is needed. -/
theorem rows_not_one_to_one :
    Viable (drop false false false false false) noDelay ∧
      Viable (drop true false true true false) noDrift :=
  ⟨by ev (show noDelay.Ok from mk_ok (by norm_num) (by norm_num) (by norm_num)),
    by ev (show noDrift.Ok from mk_ok (by norm_num) (by norm_num) (by norm_num))⟩

/-- **The design principle, in one statement.** All features on forces all functions; each
missing function is exploitable; switching each feature off frees its function. -/
theorem reflexive_five :
    (∀ C : Cfg, ¬ (C.S = true ∧ C.M = true ∧ C.P = true ∧ C.B = true ∧ C.W = true) →
      ∃ r, Adm hostile r ∧ ∃ n : ℕ,
        ¬ (|traj C hostile r n| ≤ hostile.X ∧ 0 ≤ 0 + n * (hostile.income - cost C hostile))) ∧
    Viable (drop true true true true false) noChange ∧
    Viable (drop true false true true true) noDrift ∧
    Viable (drop false true true true true) lowExposure ∧
    Viable (drop true true true false true) noDelay ∧
    ((∀ C : Cfg, C.P = false → ¬ Viable C lowExposure) ∧
      Viable (drop true true false true true) noOverload) :=
  ⟨fun C hC => coupled_exploited (mk_ok (by norm_num) (by norm_num) (by norm_num)) le_rfl
      (fun h => hC (all_features_all_functions C h)),
    change_row.2, drift_row.2, exposure_row.2, delay_row.2, overload_row⟩

end Rows

end OWRV.ReflexiveFive
