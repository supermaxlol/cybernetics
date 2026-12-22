/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Optimization/GameTheory/Basic.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Strategic-Form Games, Best Responses, Dominance, and Nikaido–Isoda Regret

This module develops foundational concepts for strategic-form games over arbitrary player index
types `ι`, player strategy types `X : ι → Type*`, feasible strategy sets `S : ∀ i, Set (X i)`, and
utility profiles `u : ι → (∀ j, X j) → β`:

- **Best responses and equilibria**: constrained and unconstrained best responses
  (`IsBestResponseOn`, `IsBestResponse`), $\varepsilon$-Nash equilibria (`IsEpsNashEquilibriumOn`),
  and pure Nash equilibria (`IsNashEquilibriumOn`, `IsNashEquilibrium`), together with
  characterizations via simultaneous best responses and unilateral deviations
  (`isNashEquilibriumOn_iff_forall_isBestResponseOn`,
  `isNashEquilibrium_iff_forall_isBestResponse`, `isNashEquilibriumOn_iff_forall_unilateral`).
- **Strict dominance**: strict dominance over `Set.pi Set.univ S` (`StrictlyDominatesOn`) and
  elimination of strictly dominated strategies from best responses and Nash equilibria
  (`not_isBestResponseOn_of_strictlyDominatesOn`,
  `ne_of_isNashEquilibriumOn_of_strictlyDominatesOn`).
- **Nikaido–Isoda bifunction and regret**: the Nikaido–Isoda bifunction (`nikaidoIsoda`),
  per-player unilateral regret (`playerRegretOn`), aggregate Nikaido–Isoda regret
  (`nikaidoIsodaRegretOn`), boundedness above and additive regret decomposition
  (`bddAbove_sub_self_image_iff`, `bddAbove_nikaidoIsoda`,
  `nikaidoIsodaRegretOn_eq_sum_playerRegretOn`), zero-regret Nash equilibrium characterization
  (`isNashEquilibriumOn_iff_nikaidoIsodaRegretOn_eq_zero`), individual and aggregate quantitative
  $\varepsilon$-equilibrium regret bounds (`playerRegretOn_le_of_isEpsNashEquilibriumOn`,
  `isEpsNashEquilibriumOn_iff_forall_playerRegretOn_le`,
  `isEpsNashEquilibriumOn_of_nikaidoIsodaRegretOn_le`,
  `nikaidoIsodaRegretOn_le_card_mul_of_isEpsNashEquilibriumOn`), joint continuity of aggregate
  regret (`continuousOn_nikaidoIsodaRegretOn`), and compactness of the Nash equilibrium set on
  compact strategy spaces without Hausdorff separation (`isCompact_setOf_isNashEquilibriumOn`).
- **Canonical game witnesses**: the Prisoner's Dilemma (`prisonersDilemmaPayoff`) and Matching
  Pennies (`matchingPenniesPayoff`), demonstrating strict dominance, unique pure Nash equilibrium,
  absence of pure Nash equilibria, and nontrivial separation witnesses for `IsNashEquilibriumOn`
  and `StrictlyDominatesOn`.

## Main declarations

- `GameTheory.IsBestResponseOn`, `GameTheory.IsBestResponse`,
  `GameTheory.IsEpsNashEquilibriumOn`, `GameTheory.IsNashEquilibriumOn`,
  `GameTheory.IsNashEquilibrium`: constrained and unconstrained best-response and Nash equilibrium
  predicates.
- `GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn`,
  `GameTheory.isNashEquilibrium_iff_forall_isBestResponse`,
  `GameTheory.isNashEquilibriumOn_iff_forall_unilateral`: fixed-point best-response and unilateral
  deviation characterizations of Nash equilibria.
- `GameTheory.StrictlyDominatesOn`, `GameTheory.not_isBestResponseOn_of_strictlyDominatesOn`,
  `GameTheory.ne_of_isNashEquilibriumOn_of_strictlyDominatesOn`: strict dominance and elimination
  from best responses and Nash equilibria.
- `GameTheory.nikaidoIsoda`, `GameTheory.playerRegretOn`, `GameTheory.nikaidoIsodaRegretOn`,
  `GameTheory.bddAbove_sub_self_image_iff`, `GameTheory.bddAbove_nikaidoIsoda`,
  `GameTheory.nikaidoIsodaRegretOn_eq_sum_playerRegretOn`,
  `GameTheory.isNashEquilibriumOn_iff_nikaidoIsodaRegretOn_eq_zero`,
  `GameTheory.playerRegretOn_le_of_isEpsNashEquilibriumOn`,
  `GameTheory.isEpsNashEquilibriumOn_iff_forall_playerRegretOn_le`,
  `GameTheory.continuousOn_nikaidoIsodaRegretOn`,
  `GameTheory.isCompact_setOf_isNashEquilibriumOn`: Nikaido–Isoda regret theory, continuity, and
  compactness of Nash equilibria.
- `GameTheory.prisonersDilemmaPayoff`, `GameTheory.matchingPenniesPayoff`,
  `GameTheory.strictlyDominatesOn_prisonersDilemma`,
  `GameTheory.isNashEquilibrium_prisonersDilemma_iff`,
  `GameTheory.not_exists_isNashEquilibrium_matchingPennies`: concrete two-player game witnesses.
-/


namespace GameTheory

section BestResponseAndEquilibrium

variable {ι : Type*} {X : ι → Type*} {β : Type*}

/-- Strategy $y \in S_i$ is a constrained best response for player $i$ against profile $x$ on
feasible sets $S$ if $y \in S_i$ and no unilateral replacement $z \in S_i$ strictly improves
player $i$'s utility in the preorder $\beta$ (requiring `u i (update x i z) ≤ u i (update x i y)`
for all $z \in S_i$). -/
def IsBestResponseOn [DecidableEq ι] [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (i : ι) (x : ∀ j, X j) (y : X i) : Prop :=
  y ∈ S i ∧ ∀ z ∈ S i, u i (Function.update x i z) ≤ u i (Function.update x i y)

/-- Definitional equality for `IsBestResponseOn`. -/
theorem isBestResponseOn_def [DecidableEq ι] [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (i : ι) (x : ∀ j, X j) (y : X i) :
    IsBestResponseOn S u i x y =
      (y ∈ S i ∧ ∀ z ∈ S i, u i (Function.update x i z) ≤ u i (Function.update x i y)) :=
  rfl

/-- Logical characterization of `IsBestResponseOn` via feasibility and optimality on $S_i$. -/
@[grind =]
theorem isBestResponseOn_iff [DecidableEq ι] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {i : ι} {x : ∀ j, X j} {y : X i} :
    IsBestResponseOn S u i x y ↔
      y ∈ S i ∧ ∀ z ∈ S i, u i (Function.update x i z) ≤ u i (Function.update x i y) :=
  Iff.rfl

/-- A constrained best response for player $i$ belongs to $S_i$. -/
theorem IsBestResponseOn.mem [DecidableEq ι] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {i : ι} {x : ∀ j, X j} {y : X i}
    (h : IsBestResponseOn S u i x y) : y ∈ S i :=
  h.1

/-- Optimality inequality for a constrained best response against an alternative $z \in S_i$. -/
theorem IsBestResponseOn.le [DecidableEq ι] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {i : ι} {x : ∀ j, X j} {y z : X i}
    (h : IsBestResponseOn S u i x y) (hz : z ∈ S i) :
    u i (Function.update x i z) ≤ u i (Function.update x i y) :=
  h.2 z hz

/-- Unconstrained best response for player $i$ against profile $x$ across the full action type
$X_i$. -/
def IsBestResponse [DecidableEq ι] [Preorder β]
    (u : ι → (∀ j, X j) → β) (i : ι) (x : ∀ j, X j) (y : X i) : Prop :=
  ∀ z : X i, u i (Function.update x i z) ≤ u i (Function.update x i y)

/-- Definitional equality for `IsBestResponse`. -/
theorem isBestResponse_def [DecidableEq ι] [Preorder β]
    (u : ι → (∀ j, X j) → β) (i : ι) (x : ∀ j, X j) (y : X i) :
    IsBestResponse u i x y =
      (∀ z : X i, u i (Function.update x i z) ≤ u i (Function.update x i y)) :=
  rfl

/-- Logical characterization of `IsBestResponse` across all actions $z : X_i$. -/
@[simp, grind =]
theorem isBestResponse_iff [DecidableEq ι] [Preorder β]
    {u : ι → (∀ j, X j) → β} {i : ι} {x : ∀ j, X j} {y : X i} :
    IsBestResponse u i x y ↔
      ∀ z : X i, u i (Function.update x i z) ≤ u i (Function.update x i y) :=
  Iff.rfl

/-- Constrained best response on `Set.univ` coincides with `IsBestResponse`. -/
@[simp]
theorem isBestResponseOn_univ_iff [DecidableEq ι] [Preorder β]
    {u : ι → (∀ j, X j) → β} {i : ι} {x : ∀ j, X j} {y : X i} :
    IsBestResponseOn (fun _ ↦ Set.univ) u i x y ↔ IsBestResponse u i x y := by
  simp only [isBestResponseOn_iff, Set.mem_univ, forall_const, true_and, isBestResponse_iff]

/-- Profile $x$ is a constrained $\varepsilon$-Nash equilibrium on $S$ if $x_i \in S_i$ for every
player $i$ and every unilateral deviation $y \in S_i$ satisfies
$u_i(x_{-i}, y) \le u_i(x) + \varepsilon$. -/
def IsEpsNashEquilibriumOn [DecidableEq ι] [Add β] [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (ε : β) (x : ∀ j, X j) : Prop :=
  (∀ i, x i ∈ S i) ∧ ∀ i, ∀ y ∈ S i, u i (Function.update x i y) ≤ u i x + ε

/-- Definitional equality for `IsEpsNashEquilibriumOn`. -/
theorem isEpsNashEquilibriumOn_def [DecidableEq ι] [Add β] [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (ε : β) (x : ∀ j, X j) :
    IsEpsNashEquilibriumOn S u ε x =
      ((∀ i, x i ∈ S i) ∧ ∀ i, ∀ y ∈ S i, u i (Function.update x i y) ≤ u i x + ε) :=
  rfl

/-- Logical characterization of `IsEpsNashEquilibriumOn`. -/
@[grind =]
theorem isEpsNashEquilibriumOn_iff [DecidableEq ι] [Add β] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {ε : β} {x : ∀ j, X j} :
    IsEpsNashEquilibriumOn S u ε x ↔
      (∀ i, x i ∈ S i) ∧ ∀ i, ∀ y ∈ S i, u i (Function.update x i y) ≤ u i x + ε :=
  Iff.rfl

/-- Monotonicity of `IsEpsNashEquilibriumOn` in the tolerance $\varepsilon$ when left addition
preserves order. -/
theorem IsEpsNashEquilibriumOn.mono_eps [DecidableEq ι] [Add β] [Preorder β] [AddLeftMono β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {ε₁ ε₂ : β} {x : ∀ j, X j}
    (h : IsEpsNashEquilibriumOn S u ε₁ x) (hε : ε₁ ≤ ε₂) :
    IsEpsNashEquilibriumOn S u ε₂ x :=
  ⟨h.1, fun i y hy ↦ (h.2 i y hy).trans (add_le_add_right hε (u i x))⟩

/-- Profile $x$ is a constrained pure Nash equilibrium on $S$ if $x_i \in S_i$ for every player $i$
and every unilateral deviation $y \in S_i$ satisfies $u_i(x_{-i}, y) \le u_i(x)$. -/
def IsNashEquilibriumOn [DecidableEq ι] [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (x : ∀ j, X j) : Prop :=
  (∀ i, x i ∈ S i) ∧ ∀ i, ∀ y ∈ S i, u i (Function.update x i y) ≤ u i x

/-- Definitional equality for `IsNashEquilibriumOn`. -/
theorem isNashEquilibriumOn_def [DecidableEq ι] [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (x : ∀ j, X j) :
    IsNashEquilibriumOn S u x =
      ((∀ i, x i ∈ S i) ∧ ∀ i, ∀ y ∈ S i, u i (Function.update x i y) ≤ u i x) :=
  rfl

/-- Logical characterization of `IsNashEquilibriumOn`. -/
@[grind =]
theorem isNashEquilibriumOn_iff [DecidableEq ι] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {x : ∀ j, X j} :
    IsNashEquilibriumOn S u x ↔
      (∀ i, x i ∈ S i) ∧ ∀ i, ∀ y ∈ S i, u i (Function.update x i y) ≤ u i x :=
  Iff.rfl

/-- Every coordinate of a constrained Nash equilibrium $x$ on $S$ belongs to $S_i$. -/
theorem IsNashEquilibriumOn.mem [DecidableEq ι] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {x : ∀ j, X j} (h : IsNashEquilibriumOn S u x) :
    ∀ i, x i ∈ S i :=
  h.1

/-- Unilateral no-improvement inequality for a constrained Nash equilibrium $x$ on $S$. -/
theorem IsNashEquilibriumOn.le [DecidableEq ι] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {x : ∀ j, X j} (h : IsNashEquilibriumOn S u x) {i : ι} {y : X i}
    (hy : y ∈ S i) :
    u i (Function.update x i y) ≤ u i x :=
  h.2 i y hy

/-- Profile $x$ is an unconstrained pure Nash equilibrium if no unilateral deviation across $X_i$
improves any player $i$'s utility. -/
def IsNashEquilibrium [DecidableEq ι] [Preorder β]
    (u : ι → (∀ j, X j) → β) (x : ∀ j, X j) : Prop :=
  ∀ i (y : X i), u i (Function.update x i y) ≤ u i x

/-- Definitional equality for `IsNashEquilibrium`. -/
theorem isNashEquilibrium_def [DecidableEq ι] [Preorder β]
    (u : ι → (∀ j, X j) → β) (x : ∀ j, X j) :
    IsNashEquilibrium u x = (∀ i (y : X i), u i (Function.update x i y) ≤ u i x) :=
  rfl

/-- Logical characterization of `IsNashEquilibrium`. -/
@[simp, grind =]
theorem isNashEquilibrium_iff [DecidableEq ι] [Preorder β]
    {u : ι → (∀ j, X j) → β} {x : ∀ j, X j} :
    IsNashEquilibrium u x ↔ ∀ i (y : X i), u i (Function.update x i y) ≤ u i x :=
  Iff.rfl

/-- Constrained Nash equilibrium on `Set.univ` coincides with `IsNashEquilibrium`. -/
@[simp]
theorem isNashEquilibriumOn_univ_iff [DecidableEq ι] [Preorder β]
    {u : ι → (∀ j, X j) → β} {x : ∀ j, X j} :
    IsNashEquilibriumOn (fun _ ↦ Set.univ) u x ↔ IsNashEquilibrium u x := by
  simp only [isNashEquilibriumOn_iff, Set.mem_univ, implies_true, forall_const, true_and,
    isNashEquilibrium_iff]

/-- A profile $x$ is a constrained Nash equilibrium on $S$ if and only if each player's strategy
$x_i$ is a constrained best response to $x$ on $S_i$. -/
theorem isNashEquilibriumOn_iff_forall_isBestResponseOn [DecidableEq ι] [Preorder β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {x : ∀ j, X j} :
    IsNashEquilibriumOn S u x ↔ ∀ i, IsBestResponseOn S u i x (x i) := by
  simp only [isNashEquilibriumOn_iff, isBestResponseOn_iff, Function.update_eq_self, forall_and]

/-- A profile $x$ is an unconstrained Nash equilibrium if and only if each player's strategy $x_i$
is a best response to $x$. -/
theorem isNashEquilibrium_iff_forall_isBestResponse [DecidableEq ι] [Preorder β]
    {u : ι → (∀ j, X j) → β} {x : ∀ j, X j} :
    IsNashEquilibrium u x ↔ ∀ i, IsBestResponse u i x (x i) := by
  simp only [isNashEquilibrium_iff, isBestResponse_iff, Function.update_eq_self]

/-- Unilateral-profile characterization of `IsNashEquilibriumOn`: $x$ is a Nash equilibrium on $S$
if and only if $x \in \prod_i S_i$ and $u_i(y) \le u_i(x)$ for every profile $y$ agreeing with $x$
outside $i$ and satisfying $y_i \in S_i$. -/
theorem isNashEquilibriumOn_iff_forall_unilateral [DecidableEq ι] [Preorder β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {x : ∀ j, X j} :
    IsNashEquilibriumOn S u x ↔
      (∀ i, x i ∈ S i) ∧
        ∀ i (y : ∀ j, X j), y i ∈ S i → (∀ j, j ≠ i → y j = x j) → u i y ≤ u i x := by
  rw [isNashEquilibriumOn_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i y hy hagree ↦ ?_, fun h i z hz ↦ ?_⟩
  · have hupd : Function.update x i (y i) = y := by
      ext j
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self]
      · simp only [Function.update_of_ne hji, hagree j hji]
    rw [← hupd]
    exact h i (y i) hy
  · refine h i (Function.update x i z) ?_ fun j hji ↦ by simp only [Function.update_of_ne hji]
    simpa only [Function.update_self] using hz

/-- A $0$-Nash equilibrium on $S$ in an additive zero class coincides with a pure Nash equilibrium
on $S$. -/
@[simp]
theorem isEpsNashEquilibriumOn_zero_iff [DecidableEq ι] [AddZeroClass β] [Preorder β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {x : ∀ j, X j} :
    IsEpsNashEquilibriumOn S u 0 x ↔ IsNashEquilibriumOn S u x := by
  simp only [isEpsNashEquilibriumOn_iff, add_zero, isNashEquilibriumOn_iff]

end BestResponseAndEquilibrium

section StrictDominance

variable {ι : Type*} {X : ι → Type*} {β : Type*}

/-- Strategy $y \in S_i$ strictly dominates strategy $z \in S_i$ for player $i$ on $S$ if both lie
in $S_i$ and $u_i(x_{-i}, z) < u_i(x_{-i}, y)$ for every feasible profile
$x \in \prod_j S_j$. -/
def StrictlyDominatesOn [DecidableEq ι] [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (i : ι) (y z : X i) : Prop :=
  y ∈ S i ∧ z ∈ S i ∧
    ∀ x ∈ Set.pi Set.univ S, u i (Function.update x i z) < u i (Function.update x i y)

/-- Definitional equality for `StrictlyDominatesOn`. -/
theorem strictlyDominatesOn_def [DecidableEq ι] [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (i : ι) (y z : X i) :
    StrictlyDominatesOn S u i y z =
      (y ∈ S i ∧ z ∈ S i ∧
        ∀ x ∈ Set.pi Set.univ S, u i (Function.update x i z) < u i (Function.update x i y)) :=
  rfl

/-- Logical characterization of `StrictlyDominatesOn`. -/
@[simp, grind =]
theorem strictlyDominatesOn_iff [DecidableEq ι] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {i : ι} {y z : X i} :
    StrictlyDominatesOn S u i y z ↔
      y ∈ S i ∧ z ∈ S i ∧
        ∀ x ∈ Set.pi Set.univ S, u i (Function.update x i z) < u i (Function.update x i y) :=
  Iff.rfl

/-- A strictly dominated strategy $z$ is never a constrained best response to any feasible profile
$x \in \prod_j S_j$. -/
theorem not_isBestResponseOn_of_strictlyDominatesOn [DecidableEq ι] [Preorder β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {i : ι} {x : ∀ j, X j} {y z : X i}
    (hx : x ∈ Set.pi Set.univ S) (hdom : StrictlyDominatesOn S u i y z) :
    ¬ IsBestResponseOn S u i x z := by
  intro hbr
  exact not_lt_of_ge (hbr.le hdom.1) (hdom.2.2 x hx)

/-- No constrained Nash equilibrium on $S$ plays a strictly dominated strategy. -/
theorem ne_of_isNashEquilibriumOn_of_strictlyDominatesOn [DecidableEq ι] [Preorder β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {i : ι} {x : ∀ j, X j} {y z : X i}
    (hne : IsNashEquilibriumOn S u x) (hdom : StrictlyDominatesOn S u i y z) :
    x i ≠ z := by
  intro hxz
  have hx : x ∈ Set.pi Set.univ S := fun j _ ↦ hne.mem j
  have hbr : IsBestResponseOn S u i x z :=
    hxz ▸ (isNashEquilibriumOn_iff_forall_isBestResponseOn.mp hne i)
  exact not_isBestResponseOn_of_strictlyDominatesOn hx hdom hbr

end StrictDominance

section NikaidoIsoda

variable {ι : Type*} {X : ι → Type*} {β : Type*}

/-- The Nikaido–Isoda bifunction $\Psi(x, y) = \sum_{i \in \iota} (u_i(x_{-i}, y_i) - u_i(x))$
aggregating unilateral utility gains from $x$ toward $y$ in an additive commutative group. -/
def nikaidoIsoda [Fintype ι] [DecidableEq ι] [AddCommGroup β]
    (u : ι → (∀ j, X j) → β) (x y : ∀ j, X j) : β :=
  ∑ i, (u i (Function.update x i (y i)) - u i x)

/-- Definitional equality for `nikaidoIsoda`. -/
theorem nikaidoIsoda_def [Fintype ι] [DecidableEq ι] [AddCommGroup β]
    (u : ι → (∀ j, X j) → β) (x y : ∀ j, X j) :
    nikaidoIsoda u x y = ∑ i, (u i (Function.update x i (y i)) - u i x) :=
  rfl

/-- Pointwise evaluation of `nikaidoIsoda`. -/
@[grind =]
theorem nikaidoIsoda_apply [Fintype ι] [DecidableEq ι] [AddCommGroup β]
    {u : ι → (∀ j, X j) → β} {x y : ∀ j, X j} :
    nikaidoIsoda u x y = ∑ i, (u i (Function.update x i (y i)) - u i x) :=
  rfl

/-- The Nikaido–Isoda bifunction vanishes along the diagonal $y = x$. -/
@[simp]
theorem nikaidoIsoda_self [Fintype ι] [DecidableEq ι] [AddCommGroup β]
    (u : ι → (∀ j, X j) → β) (x : ∀ j, X j) :
    nikaidoIsoda u x x = 0 := by
  simp only [nikaidoIsoda_apply, Function.update_eq_self, sub_self, Finset.sum_const_zero]

/-- Player $i$'s unilateral regret $\sup_{y \in S_i} (u_i(x_{-i}, y) - u_i(x))$ on $S_i$. -/
noncomputable def playerRegretOn [DecidableEq ι] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → ℝ) (i : ι) (x : ∀ j, X j) : ℝ :=
  sSup ((fun y ↦ u i (Function.update x i y) - u i x) '' S i)

/-- Definitional equality for `playerRegretOn`. -/
theorem playerRegretOn_def [DecidableEq ι] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → ℝ) (i : ι) (x : ∀ j, X j) :
    playerRegretOn S u i x = sSup ((fun y ↦ u i (Function.update x i y) - u i x) '' S i) :=
  rfl

/-- Aggregate Nikaido–Isoda regret $\sup_{y \in \prod_j S_j} \Psi(x, y)$ on $\prod_j S_j$. -/
noncomputable def nikaidoIsodaRegretOn [Fintype ι] [DecidableEq ι] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → ℝ) (x : ∀ j, X j) : ℝ :=
  sSup ((fun y ↦ nikaidoIsoda u x y) '' Set.pi Set.univ S)

/-- Definitional equality for `nikaidoIsodaRegretOn`. -/
theorem nikaidoIsodaRegretOn_def [Fintype ι] [DecidableEq ι] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → ℝ) (x : ∀ j, X j) :
    nikaidoIsodaRegretOn S u x = sSup ((fun y ↦ nikaidoIsoda u x y) '' Set.pi Set.univ S) :=
  rfl

/-- Shifting player $i$'s unilateral payoff section on $S_i$ by $-u_i(x)$ preserves
`BddAbove`. -/
@[simp]
theorem bddAbove_sub_self_image_iff [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {i : ι} {x : ∀ j, X j} :
    BddAbove ((fun y ↦ u i (Function.update x i y) - u i x) '' S i) ↔
      BddAbove ((fun y ↦ u i (Function.update x i y)) '' S i) := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B + u i x, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hyB : u i (Function.update x i y) - u i x ≤ B := hB (Set.mem_image_of_mem _ hy)
    linarith
  · rintro ⟨B, hB⟩
    refine ⟨B - u i x, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hyB : u i (Function.update x i y) ≤ B := hB (Set.mem_image_of_mem _ hy)
    linarith

/-- When every player's unilateral payoff section on $S_i$ is bounded above, the Nikaido–Isoda
bifunction $y \mapsto \Psi_u(x, y)$ is bounded above on $\prod_i S_i$. -/
theorem bddAbove_nikaidoIsoda [Fintype ι] [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {x : ∀ j, X j}
    (hbdd : ∀ i, BddAbove ((fun y ↦ u i (Function.update x i y)) '' S i)) :
    BddAbove ((fun y ↦ nikaidoIsoda u x y) '' Set.pi Set.univ S) := by
  refine ⟨∑ i, ((hbdd i).some - u i x), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  simp only [nikaidoIsoda_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hyi : u i (Function.update x i (y i)) ≤ (hbdd i).some :=
    (hbdd i).some_mem (Set.mem_image_of_mem _ (hy i trivial))
  linarith

/-- Variant of `bddAbove_nikaidoIsoda` under boundedness above of shifted unilateral gains
$y_i \mapsto u_i(x_{-i}, y_i) - u_i(x)$ on $S_i$. -/
theorem bddAbove_nikaidoIsoda_of_sub [Fintype ι] [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {x : ∀ j, X j}
    (hbdd : ∀ i, BddAbove ((fun y ↦ u i (Function.update x i y) - u i x) '' S i)) :
    BddAbove ((fun y ↦ nikaidoIsoda u x y) '' Set.pi Set.univ S) :=
  bddAbove_nikaidoIsoda fun i ↦ bddAbove_sub_self_image_iff.mp (hbdd i)

/-- Player $i$'s unilateral regret is nonnegative whenever $x_i \in S_i$ and the unilateral gain
image on $S_i$ is bounded above. -/
theorem playerRegretOn_nonneg [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {i : ι} {x : ∀ j, X j} (hxi : x i ∈ S i)
    (hbdd : BddAbove ((fun y ↦ u i (Function.update x i y) - u i x) '' S i)) :
    0 ≤ playerRegretOn S u i x := by
  rw [playerRegretOn_def]
  refine le_csSup hbdd ⟨x i, hxi, ?_⟩
  simp only [Function.update_eq_self, sub_self]

/-- When $x_i \in S_i$ and player $i$'s unilateral gains on $S_i$ are bounded above, player $i$'s
regret vanishes if and only if $x_i$ is a constrained best response to $x$ on $S_i$. -/
theorem playerRegretOn_eq_zero_iff [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {i : ι} {x : ∀ j, X j} (hxi : x i ∈ S i)
    (hbdd : BddAbove ((fun y ↦ u i (Function.update x i y) - u i x) '' S i)) :
    playerRegretOn S u i x = 0 ↔ IsBestResponseOn S u i x (x i) := by
  constructor
  · intro h0
    refine ⟨hxi, fun z hz ↦ ?_⟩
    have hle : u i (Function.update x i z) - u i x ≤ 0 := by
      rw [← h0, playerRegretOn_def]
      exact le_csSup hbdd (Set.mem_image_of_mem _ hz)
    simpa only [Function.update_eq_self, sub_nonpos] using hle
  · intro hbr
    refine le_antisymm ?_ (playerRegretOn_nonneg hxi hbdd)
    rw [playerRegretOn_def]
    refine csSup_le (Set.Nonempty.image _ ⟨x i, hxi⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    have hle := hbr.le hz
    rwa [Function.update_eq_self, ← sub_nonpos] at hle

/-- Separable supremum identity: when every $S_i$ is nonempty and every player's unilateral gains
on $S_i$ are bounded above, aggregate Nikaido–Isoda regret equals the sum of individual player
regrets. -/
theorem nikaidoIsodaRegretOn_eq_sum_playerRegretOn [Fintype ι] [DecidableEq ι]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {x : ∀ j, X j}
    (hS : ∀ i, (S i).Nonempty)
    (hbdd : ∀ i, BddAbove ((fun y ↦ u i (Function.update x i y) - u i x) '' S i)) :
    nikaidoIsodaRegretOn S u x = ∑ i, playerRegretOn S u i x := by
  rw [nikaidoIsodaRegretOn_def]
  let A : Set ℝ := (fun y ↦ nikaidoIsoda u x y) '' Set.pi Set.univ S
  have hpi_ne : (Set.pi Set.univ S).Nonempty :=
    ⟨fun i ↦ (hS i).choose, fun i _ ↦ (hS i).choose_spec⟩
  have hA_ne : A.Nonempty := hpi_ne.image _
  have hupper : ∀ r ∈ A, r ≤ ∑ i, playerRegretOn S u i x := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [nikaidoIsoda_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [playerRegretOn_def]
    exact le_csSup (hbdd i) (Set.mem_image_of_mem _ (hy i trivial))
  have hA_bdd : BddAbove A := ⟨∑ i, playerRegretOn S u i x, hupper⟩
  refine le_antisymm (csSup_le hA_ne hupper) ?_
  have heps_bound : ∀ ε > 0, ∑ i, playerRegretOn S u i x ≤ sSup A + (Fintype.card ι : ℝ) * ε := by
    intro ε hε
    have hex : ∀ i, ∃ z ∈ S i,
        playerRegretOn S u i x - ε < u i (Function.update x i z) - u i x := by
      intro i
      have hlt : playerRegretOn S u i x - ε <
          sSup ((fun z ↦ u i (Function.update x i z) - u i x) '' S i) := by
        rw [← playerRegretOn_def]
        linarith
      obtain ⟨_, ⟨z, hz, rfl⟩, hzlt⟩ := exists_lt_of_lt_csSup ((hS i).image _) hlt
      exact ⟨z, hz, hzlt⟩
    let z : ∀ i, X i := fun i ↦ (hex i).choose
    have hz_mem : z ∈ Set.pi Set.univ S := fun i _ ↦ (hex i).choose_spec.1
    have hsum_le : ∑ i, (playerRegretOn S u i x - ε) ≤ nikaidoIsoda u x z := by
      rw [nikaidoIsoda_apply]
      exact Finset.sum_le_sum fun i _ ↦ (hex i).choose_spec.2.le
    have hni_le : nikaidoIsoda u x z ≤ sSup A :=
      le_csSup hA_bdd (Set.mem_image_of_mem _ hz_mem)
    have hsum_sub : ∑ i, (playerRegretOn S u i x - ε) =
        (∑ i, playerRegretOn S u i x) - (Fintype.card ι : ℝ) * ε := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  by_cases hcard : Fintype.card ι = 0
  · have h1 := heps_bound 1 one_pos
    simpa only [hcard, Nat.cast_zero, zero_mul, add_zero] using h1
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hcpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have h1 := heps_bound (δ / Fintype.card ι) (div_pos hδ hcpos)
    rwa [mul_div_cancel₀ δ hcpos.ne'] at h1

/-- Unshifted-section form of `nikaidoIsodaRegretOn_eq_sum_playerRegretOn`: when every $S_i$ is
nonempty and every player's unilateral payoff section $y_i \mapsto u_i(x_{-i}, y_i)$ on $S_i$ is
bounded above, aggregate Nikaido–Isoda regret equals the sum of individual player regrets. -/
theorem nikaidoIsodaRegretOn_eq_sum_playerRegretOn_of_bddAbove [Fintype ι] [DecidableEq ι]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {x : ∀ j, X j}
    (hS : ∀ i, (S i).Nonempty)
    (hbdd : ∀ i, BddAbove ((fun y ↦ u i (Function.update x i y)) '' S i)) :
    nikaidoIsodaRegretOn S u x = ∑ i, playerRegretOn S u i x :=
  nikaidoIsodaRegretOn_eq_sum_playerRegretOn hS fun i ↦ bddAbove_sub_self_image_iff.mpr (hbdd i)

/-- Aggregate Nikaido–Isoda regret is nonnegative at any feasible profile $x \in \prod_i S_i$
when unilateral gains are bounded above. -/
theorem nikaidoIsodaRegretOn_nonneg [Fintype ι] [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {x : ∀ j, X j} (hx : x ∈ Set.pi Set.univ S)
    (hbdd : ∀ i, BddAbove ((fun y ↦ u i (Function.update x i y) - u i x) '' S i)) :
    0 ≤ nikaidoIsodaRegretOn S u x := by
  rw [nikaidoIsodaRegretOn_eq_sum_playerRegretOn (fun i ↦ ⟨x i, hx i trivial⟩) hbdd]
  exact Finset.sum_nonneg fun i _ ↦ playerRegretOn_nonneg (hx i trivial) (hbdd i)

/-- Zero-regret characterization of Nash equilibrium: for $x \in \prod_i S_i$ with bounded-above
unilateral gains, $x$ is a constrained Nash equilibrium on $S$ if and only if its Nikaido–Isoda
regret vanishes. -/
theorem isNashEquilibriumOn_iff_nikaidoIsodaRegretOn_eq_zero [Fintype ι] [DecidableEq ι]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {x : ∀ j, X j}
    (hx : x ∈ Set.pi Set.univ S)
    (hbdd : ∀ i, BddAbove ((fun y ↦ u i (Function.update x i y) - u i x) '' S i)) :
    IsNashEquilibriumOn S u x ↔ nikaidoIsodaRegretOn S u x = 0 := by
  rw [isNashEquilibriumOn_iff_forall_isBestResponseOn,
    nikaidoIsodaRegretOn_eq_sum_playerRegretOn (fun i ↦ ⟨x i, hx i trivial⟩) hbdd,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ playerRegretOn_nonneg (hx i trivial) (hbdd i)]
  exact ⟨fun h i _ ↦ (playerRegretOn_eq_zero_iff (hx i trivial) (hbdd i)).mpr (h i),
    fun h i ↦ (playerRegretOn_eq_zero_iff (hx i trivial) (hbdd i)).mp (h i (Finset.mem_univ i))⟩

/-- Any feasible profile $x \in \prod_i S_i$ with bounded-above unilateral gains and aggregate
Nikaido–Isoda regret at most $\varepsilon$ is an $\varepsilon$-Nash equilibrium on $S$. -/
theorem isEpsNashEquilibriumOn_of_nikaidoIsodaRegretOn_le [Fintype ι] [DecidableEq ι]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {ε : ℝ} {x : ∀ j, X j}
    (hx : x ∈ Set.pi Set.univ S)
    (hbdd : ∀ i, BddAbove ((fun y ↦ u i (Function.update x i y) - u i x) '' S i))
    (hle : nikaidoIsodaRegretOn S u x ≤ ε) :
    IsEpsNashEquilibriumOn S u ε x := by
  refine ⟨fun i ↦ hx i trivial, fun i y hy ↦ ?_⟩
  have hy_le : u i (Function.update x i y) - u i x ≤ playerRegretOn S u i x := by
    rw [playerRegretOn_def]
    exact le_csSup (hbdd i) (Set.mem_image_of_mem _ hy)
  have hreg_le : playerRegretOn S u i x ≤ nikaidoIsodaRegretOn S u x := by
    rw [nikaidoIsodaRegretOn_eq_sum_playerRegretOn (fun j ↦ ⟨x j, hx j trivial⟩) hbdd]
    exact Finset.single_le_sum (fun j _ ↦ playerRegretOn_nonneg (hx j trivial) (hbdd j))
      (Finset.mem_univ i)
  linarith

/-- Every constrained $\varepsilon$-Nash equilibrium $x$ on $S$ has individual unilateral regret
at most $\varepsilon$ for each player $i$. -/
theorem playerRegretOn_le_of_isEpsNashEquilibriumOn [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {ε : ℝ} {x : ∀ j, X j}
    (heps : IsEpsNashEquilibriumOn S u ε x) (i : ι) :
    playerRegretOn S u i x ≤ ε := by
  rw [playerRegretOn_def]
  refine csSup_le (Set.Nonempty.image _ ⟨x i, heps.1 i⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  linarith [heps.2 i y hy]

/-- For a feasible profile $x \in \prod_i S_i$ whose unilateral payoff sections on $S_i$ are
bounded above, $x$ is an $\varepsilon$-Nash equilibrium on $S$ if and only if every player's
individual unilateral regret on $S_i$ is at most $\varepsilon$. -/
theorem isEpsNashEquilibriumOn_iff_forall_playerRegretOn_le [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {ε : ℝ} {x : ∀ j, X j} (hx : x ∈ Set.pi Set.univ S)
    (hbdd : ∀ i, BddAbove ((fun y ↦ u i (Function.update x i y)) '' S i)) :
    IsEpsNashEquilibriumOn S u ε x ↔ ∀ i, playerRegretOn S u i x ≤ ε := by
  refine ⟨playerRegretOn_le_of_isEpsNashEquilibriumOn,
    fun hle ↦ ⟨fun i ↦ hx i trivial, fun i y hy ↦ ?_⟩⟩
  have hy_le : u i (Function.update x i y) - u i x ≤ playerRegretOn S u i x := by
    rw [playerRegretOn_def]
    exact le_csSup (bddAbove_sub_self_image_iff.mpr (hbdd i)) (Set.mem_image_of_mem _ hy)
  linarith [hle i]

/-- Converse quantitative bound: every constrained $\varepsilon$-Nash equilibrium $x$ on $S$ has
aggregate Nikaido–Isoda regret at most $|\iota| \cdot \varepsilon$. -/
theorem nikaidoIsodaRegretOn_le_card_mul_of_isEpsNashEquilibriumOn [Fintype ι] [DecidableEq ι]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {ε : ℝ} {x : ∀ j, X j}
    (heps : IsEpsNashEquilibriumOn S u ε x) :
    nikaidoIsodaRegretOn S u x ≤ (Fintype.card ι : ℝ) * ε := by
  rw [nikaidoIsodaRegretOn_def]
  refine csSup_le ⟨nikaidoIsoda u x x, x, fun i _ ↦ heps.1 i, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  simp only [nikaidoIsoda_apply]
  calc
    ∑ i, (u i (Function.update x i (y i)) - u i x) ≤ ∑ _i : ι, ε := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      linarith [heps.2 i (y i) (hy i trivial)]
    _ = (Fintype.card ι : ℝ) * ε := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Parametric supremum continuity over a nonempty compact fiber without Hausdorff separation. -/
private lemma continuousOn_sSup_image {α γ : Type*} [TopologicalSpace α] [TopologicalSpace γ]
    {s : Set α} {t : Set γ} {F : α × γ → ℝ} (ht_ne : t.Nonempty) (ht_comp : IsCompact t)
    (hF : ContinuousOn F (s ×ˢ t)) :
    ContinuousOn (fun x ↦ sSup ((fun y ↦ F (x, y)) '' t)) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : CompactSpace ↥t := isCompact_iff_compactSpace.mp ht_comp
  let f : ↥s × ↥t → ℝ := fun q ↦ F (q.1.1, q.2.1)
  have hf_cont : Continuous f := by
    have hmap : Continuous (fun q : ↥s × ↥t ↦ (q.1.1, q.2.1)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    exact hF.comp_continuous hmap fun q ↦ ⟨q.1.2, q.2.2⟩
  have hslice_bdd : ∀ q : ↥s, BddAbove ((fun y ↦ F (q.1, y)) '' t) := by
    intro q
    refine (ht_comp.image_of_continuousOn ?_).bddAbove
    exact hF.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨q.2, hy⟩
  rw [continuous_iff_continuousAt]
  intro q₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  let U : Set (↥s × ↥t) := {q | |f q - f (q₀, q.2)| < ε / 2}
  have hU_open : IsOpen U := by
    refine isOpen_lt ?_ continuous_const
    exact (hf_cont.sub (hf_cont.comp (continuous_const.prodMk continuous_snd))).abs
  have h_sub : ({q₀} : Set ↥s) ×ˢ (Set.univ : Set ↥t) ⊆ U := by
    rintro ⟨q, r⟩ ⟨hq, _⟩
    have hq_eq : q = q₀ := Set.mem_singleton_iff.mp hq
    subst hq_eq
    simp only [U, Set.mem_ofPred_eq, sub_self, abs_zero, hε2]
  obtain ⟨V, W, hV_open, _, hq₀V, hW_univ, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hU_open h_sub
  filter_upwards [hV_open.mem_nhds (hq₀V (Set.mem_singleton q₀))] with q hq
  simp only [Set.domRestrict_apply]
  rw [Real.dist_eq]
  have h_le1 : sSup ((fun y ↦ F (q.1, y)) '' t) ≤ sSup ((fun y ↦ F (q₀.1, y)) '' t) + ε / 2 := by
    refine csSup_le (ht_ne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have habs : (q, (⟨y, hy⟩ : ↥t)) ∈ U := hVW ⟨hq, hW_univ (Set.mem_univ (⟨y, hy⟩ : ↥t))⟩
    simp only [U, f, Set.mem_ofPred_eq] at habs
    have h1 : F (q.1, y) ≤ F (q₀.1, y) + ε / 2 := by linarith [(abs_lt.mp habs).2]
    have h2 : F (q₀.1, y) ≤ sSup ((fun z ↦ F (q₀.1, z)) '' t) :=
      le_csSup (hslice_bdd q₀) (Set.mem_image_of_mem _ hy)
    linarith
  have h_le2 : sSup ((fun y ↦ F (q₀.1, y)) '' t) ≤ sSup ((fun y ↦ F (q.1, y)) '' t) + ε / 2 := by
    refine csSup_le (ht_ne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have habs : (q, (⟨y, hy⟩ : ↥t)) ∈ U := hVW ⟨hq, hW_univ (Set.mem_univ (⟨y, hy⟩ : ↥t))⟩
    simp only [U, f, Set.mem_ofPred_eq] at habs
    have h1 : F (q₀.1, y) ≤ F (q.1, y) + ε / 2 := by linarith [(abs_lt.mp habs).1]
    have h2 : F (q.1, y) ≤ sSup ((fun z ↦ F (q.1, z)) '' t) :=
      le_csSup (hslice_bdd q) (Set.mem_image_of_mem _ hy)
    linarith
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Continuity of the coordinate-update map $(x, y) \mapsto (x_{-i}, y_i)$ on product spaces. -/
private lemma continuous_update_snd [DecidableEq ι] [∀ j, TopologicalSpace (X j)] (i : ι) :
    Continuous (fun p : (∀ j, X j) × (∀ j, X j) ↦ Function.update p.1 i (p.2 i)) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hji : j = i
  · subst hji
    simp_rw [Function.update_self]
    exact (continuous_apply j).comp continuous_snd
  · simp_rw [Function.update_of_ne hji]
    exact (continuous_apply j).comp continuous_fst

/-- Joint continuity of the Nikaido–Isoda regret function on $\prod_i S_i$ when each $S_i$ is
nonempty and compact and each payoff $u_i$ is continuous on $\prod_j S_j$. -/
theorem continuousOn_nikaidoIsodaRegretOn [Fintype ι] [DecidableEq ι]
    [∀ i, TopologicalSpace (X i)] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsCompact (S i))
    (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ S)) :
    ContinuousOn (nikaidoIsodaRegretOn S u) (Set.pi Set.univ S) := by
  have hpi_ne : (Set.pi Set.univ S).Nonempty :=
    ⟨fun i ↦ (hne i).choose, fun i _ ↦ (hne i).choose_spec⟩
  have hpi_comp : IsCompact (Set.pi Set.univ S) := isCompact_univ_pi hcomp
  have hterm_cont : ∀ i : ι,
      ContinuousOn (fun p : (∀ j, X j) × (∀ j, X j) ↦
        u i (Function.update p.1 i (p.2 i)) - u i p.1)
        (Set.pi Set.univ S ×ˢ Set.pi Set.univ S) := by
    intro i
    refine ContinuousOn.sub ?_ ?_
    · refine (hcont i).comp (continuous_update_snd i).continuousOn ?_
      rintro ⟨x, y⟩ ⟨hx, hy⟩ j -
      by_cases hji : j = i
      · subst hji
        simpa only [Function.update_self] using hy j trivial
      · simpa only [Function.update_of_ne hji] using hx j trivial
    · exact (hcont i).comp continuous_fst.continuousOn fun p hp ↦ hp.1
  have hsum_cont : ∀ s : Finset ι,
      ContinuousOn (fun p : (∀ j, X j) × (∀ j, X j) ↦
        ∑ i ∈ s, (u i (Function.update p.1 i (p.2 i)) - u i p.1))
        (Set.pi Set.univ S ×ˢ Set.pi Set.univ S) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simp_rw [Finset.sum_empty]
      exact continuousOn_const
    | cons i s his ih =>
      simp_rw [Finset.sum_cons]
      exact (hterm_cont i).add ih
  have hF_cont : ContinuousOn (fun p : (∀ j, X j) × (∀ j, X j) ↦ nikaidoIsoda u p.1 p.2)
      (Set.pi Set.univ S ×ˢ Set.pi Set.univ S) := hsum_cont Finset.univ
  exact continuousOn_sSup_image hpi_ne hpi_comp hF_cont

/-- Compactness of the set of constrained pure Nash equilibria when each strategy set $S_i$ is
compact and each payoff $u_i$ is continuous on $\prod_j S_j$ (requiring no Hausdorff assumption on
the strategy spaces). -/
theorem isCompact_setOf_isNashEquilibriumOn [Finite ι] [DecidableEq ι]
    [∀ i, TopologicalSpace (X i)] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (hcomp : ∀ i, IsCompact (S i))
    (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ S)) :
    IsCompact {x : ∀ i, X i | IsNashEquilibriumOn S u x} := by
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases hne : ∀ i, (S i).Nonempty
  · let K : Set (∀ i, X i) := Set.pi Set.univ S
    have hK_comp : IsCompact K := isCompact_univ_pi hcomp
    have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK_comp
    have hr_cont : Continuous (K.domRestrict (nikaidoIsodaRegretOn S u)) :=
      continuousOn_iff_continuous_domRestrict.mp (continuousOn_nikaidoIsodaRegretOn hne hcomp hcont)
    have hZ_closed : IsClosed ((K.domRestrict (nikaidoIsodaRegretOn S u)) ⁻¹' {0}) :=
      isClosed_singleton.preimage hr_cont
    have hZ_comp : IsCompact ((K.domRestrict (nikaidoIsodaRegretOn S u)) ⁻¹' {0}) :=
      hZ_closed.isCompact
    have hboun : ∀ x ∈ K, ∀ i,
        BddAbove ((fun y ↦ u i (Function.update x i y) - u i x) '' S i) := by
      intro x hx i
      refine ((hcomp i).image_of_continuousOn ?_).bddAbove
      refine ContinuousOn.sub ?_ continuousOn_const
      have hupd_cont : Continuous (fun y : X i ↦ Function.update x i y) := by
        refine continuous_pi fun j ↦ ?_
        by_cases hji : j = i
        · subst hji
          simp_rw [Function.update_self]
          exact continuous_id'
        · simp_rw [Function.update_of_ne hji]
          exact continuous_const
      refine (hcont i).comp hupd_cont.continuousOn fun y hy j _ ↦ ?_
      by_cases hji : j = i
      · subst hji
        simpa only [Function.update_self] using hy
      · simpa only [Function.update_of_ne hji] using hx j trivial
    have heq : {x : ∀ i, X i | IsNashEquilibriumOn S u x} =
        Subtype.val '' ((K.domRestrict (nikaidoIsodaRegretOn S u)) ⁻¹' {0}) := by
      ext x
      constructor
      · intro hx
        have hxK : x ∈ K := fun i _ ↦ hx.mem i
        refine ⟨⟨x, hxK⟩, ?_, rfl⟩
        exact (isNashEquilibriumOn_iff_nikaidoIsodaRegretOn_eq_zero hxK (hboun x hxK)).mp hx
      · rintro ⟨⟨x, hxK⟩, hx0, rfl⟩
        exact (isNashEquilibriumOn_iff_nikaidoIsodaRegretOn_eq_zero hxK (hboun x hxK)).mpr hx0
    rw [heq]
    exact hZ_comp.image continuous_subtype_val
  · have hemp : {x : ∀ i, X i | IsNashEquilibriumOn S u x} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hne ?_
      exact fun i ↦ ⟨x i, hx.mem i⟩
    rw [hemp]
    exact isCompact_empty

end NikaidoIsoda

section StrategicGameWitnesses

/-- Two-player Prisoner's Dilemma payoff profile on `Fin 2 → Fin 2` (`0` = cooperate,
`1` = defect), with mutual cooperation payoff $2$, unilateral defection temptation $3$, sucker's
payoff $0$, and mutual defection punishment $1$. -/
def prisonersDilemmaPayoff (i : Fin 2) (x : Fin 2 → Fin 2) : ℝ :=
  if i = 0 then
    (if x 0 = 1 then 1 else 0) + (if x 1 = 0 then 2 else 0)
  else
    (if x 1 = 1 then 1 else 0) + (if x 0 = 0 then 2 else 0)

/-- Definitional equality for `prisonersDilemmaPayoff`. -/
theorem prisonersDilemmaPayoff_def (i : Fin 2) (x : Fin 2 → Fin 2) :
    prisonersDilemmaPayoff i x =
      if i = 0 then
        (if x 0 = 1 then 1 else 0) + (if x 1 = 0 then 2 else 0)
      else
        (if x 1 = 1 then 1 else 0) + (if x 0 = 0 then 2 else 0) :=
  rfl

/-- Player $0$'s payoff evaluation in `prisonersDilemmaPayoff`. -/
@[simp, grind =]
theorem prisonersDilemmaPayoff_zero (x : Fin 2 → Fin 2) :
    prisonersDilemmaPayoff 0 x = (if x 0 = 1 then 1 else 0) + (if x 1 = 0 then 2 else 0) :=
  rfl

/-- Player $1$'s payoff evaluation in `prisonersDilemmaPayoff`. -/
@[simp, grind =]
theorem prisonersDilemmaPayoff_one (x : Fin 2 → Fin 2) :
    prisonersDilemmaPayoff 1 x = (if x 1 = 1 then 1 else 0) + (if x 0 = 0 then 2 else 0) :=
  rfl

/-- Two-player zero-sum Matching Pennies payoff profile on `Fin 2 → Fin 2`: player $0$ wins $+1$
on matching actions and $-1$ on mismatching actions, while player $1$ receives the opposite. -/
def matchingPenniesPayoff (i : Fin 2) (x : Fin 2 → Fin 2) : ℝ :=
  if i = 0 then
    if x 0 = x 1 then 1 else -1
  else
    if x 0 = x 1 then -1 else 1

/-- Definitional equality for `matchingPenniesPayoff`. -/
theorem matchingPenniesPayoff_def (i : Fin 2) (x : Fin 2 → Fin 2) :
    matchingPenniesPayoff i x =
      if i = 0 then
        if x 0 = x 1 then 1 else -1
      else
        if x 0 = x 1 then -1 else 1 :=
  rfl

/-- Player $0$'s payoff evaluation in `matchingPenniesPayoff`. -/
@[simp, grind =]
theorem matchingPenniesPayoff_zero (x : Fin 2 → Fin 2) :
    matchingPenniesPayoff 0 x = if x 0 = x 1 then 1 else -1 :=
  rfl

/-- Player $1$'s payoff evaluation in `matchingPenniesPayoff`. -/
@[simp, grind =]
theorem matchingPenniesPayoff_one (x : Fin 2 → Fin 2) :
    matchingPenniesPayoff 1 x = if x 0 = x 1 then -1 else 1 := by
  rfl

/-- In the Prisoner's Dilemma, action $1$ (defect) strictly dominates action $0$ (cooperate) for
each player $i \in \mathrm{Fin}\, 2$. -/
theorem strictlyDominatesOn_prisonersDilemma (i : Fin 2) :
    StrictlyDominatesOn (fun _ ↦ Set.univ) prisonersDilemmaPayoff i 1 0 := by
  refine ⟨trivial, trivial, fun x _ ↦ ?_⟩
  fin_cases i <;> simp

/-- In the Prisoner's Dilemma, action $0$ (cooperate) does not strictly dominate action $1$
(defect) for either player. -/
theorem not_strictlyDominatesOn_zero_one_prisonersDilemma (i : Fin 2) :
    ¬ StrictlyDominatesOn (fun _ ↦ Set.univ) prisonersDilemmaPayoff i 0 1 := by
  intro hdom
  have hlt := hdom.2.2 (fun _ ↦ 1) (fun _ _ ↦ trivial)
  fin_cases i
  · simp only [Fin.zero_eta, prisonersDilemmaPayoff_zero, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), one_ne_zero, zero_ne_one, ↓reduceIte,
      add_zero] at hlt
    linarith
  · simp only [Fin.mk_one, prisonersDilemmaPayoff_one, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), one_ne_zero, zero_ne_one, ↓reduceIte,
      add_zero] at hlt
    linarith

/-- In the Prisoner's Dilemma, action $1$ (defect) is a best response for player $i$ against every
strategy profile $x$. -/
theorem isBestResponse_prisonersDilemma (i : Fin 2) (x : Fin 2 → Fin 2) :
    IsBestResponse prisonersDilemmaPayoff i x 1 := by
  intro z
  fin_cases i <;> fin_cases z <;> simp

/-- In the Prisoner's Dilemma, action $0$ (cooperate) is never a best response for player $i$
against any strategy profile $x$. -/
theorem not_isBestResponse_prisonersDilemma (i : Fin 2) (x : Fin 2 → Fin 2) :
    ¬ IsBestResponse prisonersDilemmaPayoff i x 0 :=
  fun h ↦ not_isBestResponseOn_of_strictlyDominatesOn (S := fun _ ↦ Set.univ)
    (fun _ _ ↦ trivial)
    (strictlyDominatesOn_prisonersDilemma i) (isBestResponseOn_univ_iff.mpr h)

/-- In the Prisoner's Dilemma, action $1$ (defect) is a constrained best response on `Set.univ`
for player $i$ against every strategy profile $x$. -/
theorem isBestResponseOn_prisonersDilemma (i : Fin 2) (x : Fin 2 → Fin 2) :
    IsBestResponseOn (fun _ ↦ Set.univ) prisonersDilemmaPayoff i x 1 :=
  isBestResponseOn_univ_iff.mpr (isBestResponse_prisonersDilemma i x)

/-- In the Prisoner's Dilemma, action $0$ (cooperate) is never a constrained best response on
`Set.univ` for player $i$ against any strategy profile $x$. -/
theorem not_isBestResponseOn_prisonersDilemma (i : Fin 2) (x : Fin 2 → Fin 2) :
    ¬ IsBestResponseOn (fun _ ↦ Set.univ) prisonersDilemmaPayoff i x 0 :=
  not_isBestResponseOn_of_strictlyDominatesOn (S := fun _ ↦ Set.univ) (fun _ _ ↦ trivial)
    (strictlyDominatesOn_prisonersDilemma i)

/-- Mutual defection `(fun _ ↦ 1)` is a pure Nash equilibrium of the Prisoner's Dilemma. -/
theorem isNashEquilibrium_const_one_prisonersDilemma :
    IsNashEquilibrium prisonersDilemmaPayoff (fun _ ↦ 1) := by
  intro i y
  fin_cases i <;> fin_cases y <;> simp

/-- Mutual defection `(fun _ ↦ 1)` is the unique pure Nash equilibrium of the Prisoner's
Dilemma. -/
theorem isNashEquilibrium_prisonersDilemma_iff (x : Fin 2 → Fin 2) :
    IsNashEquilibrium prisonersDilemmaPayoff x ↔ x = fun _ ↦ 1 := by
  constructor
  · intro hx
    have hx_on : IsNashEquilibriumOn (fun _ ↦ Set.univ) prisonersDilemmaPayoff x :=
      isNashEquilibriumOn_univ_iff.mpr hx
    ext i
    have hne0 : x i ≠ 0 :=
      ne_of_isNashEquilibriumOn_of_strictlyDominatesOn hx_on
        (strictlyDominatesOn_prisonersDilemma i)
    have hlt2 := (x i).isLt
    omega
  · rintro rfl
    exact isNashEquilibrium_const_one_prisonersDilemma

/-- Existence and uniqueness of a pure Nash equilibrium in the Prisoner's Dilemma. -/
theorem existsUnique_isNashEquilibrium_prisonersDilemma :
    ∃! x : Fin 2 → Fin 2, IsNashEquilibrium prisonersDilemmaPayoff x :=
  ⟨fun _ ↦ 1, isNashEquilibrium_const_one_prisonersDilemma,
    fun _ hx ↦ (isNashEquilibrium_prisonersDilemma_iff _).mp hx⟩

/-- Mutual cooperation `(fun _ ↦ 0)` is not a pure Nash equilibrium of the Prisoner's Dilemma. -/
theorem not_isNashEquilibrium_const_zero_prisonersDilemma :
    ¬ IsNashEquilibrium prisonersDilemmaPayoff (fun _ ↦ 0) := by
  rw [isNashEquilibrium_prisonersDilemma_iff]
  intro h
  have h0 : (0 : Fin 2) = 1 := congr_fun h 0
  omega

/-- Matching Pennies admits no pure Nash equilibrium. -/
theorem not_exists_isNashEquilibrium_matchingPennies :
    ¬ ∃ x, IsNashEquilibrium matchingPenniesPayoff x := by
  rintro ⟨x, hx⟩
  have h0 := hx 0 (x 1)
  have hmatch : x 0 = x 1 := by
    by_contra hne
    simp only [matchingPenniesPayoff_zero, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, hne] at h0
    linarith
  have h1 := hx 1 (x 1 + 1)
  have hmismatch : ∀ a : Fin 2, a ≠ a + 1 := by decide
  have hne1 : x 1 ≠ x 1 + 1 := hmismatch (x 1)
  simp only [matchingPenniesPayoff_one,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_self, hmatch, hne1, ↓reduceIte] at h1
  linarith

/-- Every pure strategy profile in Matching Pennies is a constrained $2$-Nash equilibrium on
`Set.univ`. -/
theorem isEpsNashEquilibriumOn_matchingPennies (x : Fin 2 → Fin 2) :
    IsEpsNashEquilibriumOn (fun _ ↦ Set.univ) matchingPenniesPayoff 2 x := by
  refine ⟨fun _ ↦ trivial, fun i y _ ↦ ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, matchingPenniesPayoff_zero]
    split_ifs <;> norm_num
  · simp only [Fin.mk_one, matchingPenniesPayoff_one]
    split_ifs <;> norm_num

/-- No pure strategy profile in Matching Pennies is a constrained $\varepsilon$-Nash equilibrium on
`Set.univ` for any $\varepsilon < 2$. -/
theorem not_isEpsNashEquilibriumOn_matchingPennies {ε : ℝ} (hε : ε < 2) (x : Fin 2 → Fin 2) :
    ¬ IsEpsNashEquilibriumOn (fun _ ↦ Set.univ) matchingPenniesPayoff ε x := by
  intro h
  by_cases hmatch : x 0 = x 1
  · have h1 := h.2 1 (x 1 + 1) trivial
    have hne1 : x 1 ≠ x 1 + 1 := by
      have : ∀ a : Fin 2, a ≠ a + 1 := by decide
      exact this (x 1)
    simp only [matchingPenniesPayoff_one,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Function.update_self, hmatch, hne1, ↓reduceIte] at h1
    linarith
  · have h0 := h.2 0 (x 1) trivial
    simp only [matchingPenniesPayoff_zero, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), hmatch, ↓reduceIte] at h0
    linarith

/-- Nontrivial positive witness for `IsBestResponseOn` on a two-player game with two actions per
player. -/
theorem exists_nontrivial_isBestResponseOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (i : Fin n) (x : Fin n → Fin m) (y : Fin m),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ IsBestResponseOn S u i x y :=
  ⟨2, 2, fun _ ↦ Set.univ, prisonersDilemmaPayoff, 0, fun _ ↦ 0, 1, inferInstance, inferInstance,
    isBestResponseOn_prisonersDilemma 0 (fun _ ↦ 0)⟩

/-- Nontrivial negative witness for `IsBestResponseOn`: a feasible action on nontrivial player and
action spaces that is not a constrained best response. -/
theorem exists_nontrivial_not_isBestResponseOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (i : Fin n) (x : Fin n → Fin m) (y : Fin m),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ y ∈ S i ∧ ¬ IsBestResponseOn S u i x y :=
  ⟨2, 2, fun _ ↦ Set.univ, prisonersDilemmaPayoff, 0, fun _ ↦ 0, 0, inferInstance, inferInstance,
    trivial, not_isBestResponseOn_prisonersDilemma 0 (fun _ ↦ 0)⟩

/-- Nontrivial positive witness for `IsBestResponse` on a two-player game with two actions per
player. -/
theorem exists_nontrivial_isBestResponse :
    ∃ (n m : ℕ) (u : Fin n → (Fin n → Fin m) → ℝ) (i : Fin n) (x : Fin n → Fin m) (y : Fin m),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ IsBestResponse u i x y :=
  ⟨2, 2, prisonersDilemmaPayoff, 0, fun _ ↦ 0, 1, inferInstance, inferInstance,
    isBestResponse_prisonersDilemma 0 (fun _ ↦ 0)⟩

/-- Nontrivial negative witness for `IsBestResponse` on a two-player game with two actions per
player. -/
theorem exists_nontrivial_not_isBestResponse :
    ∃ (n m : ℕ) (u : Fin n → (Fin n → Fin m) → ℝ) (i : Fin n) (x : Fin n → Fin m) (y : Fin m),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ ¬ IsBestResponse u i x y :=
  ⟨2, 2, prisonersDilemmaPayoff, 0, fun _ ↦ 0, 0, inferInstance, inferInstance,
    not_isBestResponse_prisonersDilemma 0 (fun _ ↦ 0)⟩

/-- Nontrivial positive witness for `IsEpsNashEquilibriumOn` exhibiting a strictly approximate
equilibrium ($0 < \varepsilon$) that is not an exact pure Nash equilibrium. -/
theorem exists_nontrivial_isEpsNashEquilibriumOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (ε : ℝ) (x : Fin n → Fin m),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ 0 < ε ∧
        IsEpsNashEquilibriumOn S u ε x ∧ ¬ IsNashEquilibriumOn S u x :=
  ⟨2, 2, fun _ ↦ Set.univ, matchingPenniesPayoff, 2, fun _ ↦ 0, inferInstance, inferInstance,
    by norm_num, isEpsNashEquilibriumOn_matchingPennies (fun _ ↦ 0),
    fun h ↦ not_exists_isNashEquilibrium_matchingPennies
      ⟨fun _ ↦ 0, isNashEquilibriumOn_univ_iff.mp h⟩⟩

/-- Nontrivial negative witness for `IsEpsNashEquilibriumOn` with strictly positive tolerance
$\varepsilon > 0$ on a feasible profile. -/
theorem exists_nontrivial_not_isEpsNashEquilibriumOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (ε : ℝ) (x : Fin n → Fin m),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ 0 < ε ∧ (∀ i, x i ∈ S i) ∧
        ¬ IsEpsNashEquilibriumOn S u ε x :=
  ⟨2, 2, fun _ ↦ Set.univ, matchingPenniesPayoff, 1, fun _ ↦ 0, inferInstance, inferInstance,
    one_pos, fun _ ↦ trivial,
    not_isEpsNashEquilibriumOn_matchingPennies (by norm_num) (fun _ ↦ 0)⟩

/-- Nontrivial positive witness for `IsNashEquilibriumOn` on a two-player game with two actions per
player. -/
theorem exists_nontrivial_isNashEquilibriumOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (x : Fin n → Fin m),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ IsNashEquilibriumOn S u x :=
  ⟨2, 2, fun _ ↦ Set.univ, prisonersDilemmaPayoff, fun _ ↦ 1, inferInstance, inferInstance,
    isNashEquilibriumOn_univ_iff.mpr isNashEquilibrium_const_one_prisonersDilemma⟩

/-- Nontrivial negative witness for `IsNashEquilibriumOn`: a feasible profile on nontrivial player
and action spaces that is not a constrained Nash equilibrium. -/
theorem exists_nontrivial_not_isNashEquilibriumOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (x : Fin n → Fin m),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ (∀ i, x i ∈ S i) ∧ ¬ IsNashEquilibriumOn S u x :=
  ⟨2, 2, fun _ ↦ Set.univ, prisonersDilemmaPayoff, fun _ ↦ 0, inferInstance, inferInstance,
    fun _ ↦ trivial,
    fun h ↦ not_isNashEquilibrium_const_zero_prisonersDilemma (isNashEquilibriumOn_univ_iff.mp h)⟩

/-- Nontrivial positive witness for `StrictlyDominatesOn` on a two-player game with two actions per
player. -/
theorem exists_nontrivial_strictlyDominatesOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (i : Fin n) (y z : Fin m),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ StrictlyDominatesOn S u i y z :=
  ⟨2, 2, fun _ ↦ Set.univ, prisonersDilemmaPayoff, 0, 1, 0, inferInstance, inferInstance,
    strictlyDominatesOn_prisonersDilemma 0⟩

/-- Nontrivial negative witness for `StrictlyDominatesOn`: distinct feasible strategies on
nontrivial player and action spaces where the first does not strictly dominate the second. -/
theorem exists_nontrivial_not_strictlyDominatesOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (i : Fin n) (y z : Fin m),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ y ∈ S i ∧ z ∈ S i ∧ y ≠ z ∧
        ¬ StrictlyDominatesOn S u i y z :=
  ⟨2, 2, fun _ ↦ Set.univ, prisonersDilemmaPayoff, 0, 0, 1, inferInstance, inferInstance,
    trivial, trivial, by decide, not_strictlyDominatesOn_zero_one_prisonersDilemma 0⟩

end StrategicGameWitnesses

end GameTheory
