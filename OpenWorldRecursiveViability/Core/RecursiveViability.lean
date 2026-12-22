/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-!
# Recursive viability: keeping the ability to respond, not just being safe now

A joint agent–environment state `x : X` evolves as `x' = F x a w`. The agent picks `a : A`; the world
(nature, other agents) then picks any `w ∈ adm x`. The state includes the environment, so `F` covers
actions that change the environment. The safe set is `K`.

* `recursive_iff` — a strategy that may use the whole past keeps the state in `K` against every
  admissible future **iff** the state lies in the viability kernel `Kern`.
* `feedback_suffices` — on the kernel a memoryless policy is enough, when the true state is observed.
* `strategy_preserves` / `leave_doomed` — every viable strategy's first action keeps *all* admissible
  successors in the kernel. A currently safe move that leaves the kernel cannot be repaired later.
* `valence_iff` — "every successor is still in the kernel" is exactly the action valuation a viable
  agent must respect, and respecting it is enough.
* `kern_mono` — enlarging the set of admissible futures only shrinks the kernel.
* `unrestricted_empty` — if every action in every safe state has some admissible fatal future, the
  kernel is empty: no agent of any design has a guarantee.
* `finite_horizon_not_recursive` — for every horizon `n` there is a state that is safe for `n` steps
  and not recursively viable.
* `kern_eq_iInter` — with finitely many actions, the kernel is the intersection of the finite-horizon
  kernels.

The kernel construction is standard viability/safety-game theory (Aubin; controlled invariance); it is
not new mathematics. "Valence" means a functional valuation of actions. Nothing here concerns felt
experience.
-/

namespace OWRV.RecursiveViability

variable {X A W : Type*}

/-- An agent–environment system with world moves restricted to `adm x`. -/
structure Sys (X A W : Type*) where
  F : X → A → W → X
  adm : X → Set W
  K : Set X

variable (S : Sys X A W)

/-- `C` is controlled invariant: inside `K`, and some action keeps every admissible successor in `C`. -/
def Inv (C : Set X) : Prop := C ⊆ S.K ∧ ∀ x ∈ C, ∃ a, ∀ w ∈ S.adm x, S.F x a w ∈ C

/-- The viability kernel: the union of all controlled invariant sets. -/
def Kern : Set X := {x | ∃ C, Inv S C ∧ x ∈ C}

theorem kern_inv : Inv S (Kern S) := by
  refine ⟨fun x ⟨C, hC, hx⟩ => hC.1 hx, ?_⟩
  rintro x ⟨C, hC, hx⟩
  obtain ⟨a, ha⟩ := hC.2 x hx
  exact ⟨a, fun w hw => ⟨C, hC, ha w hw⟩⟩

/-- A strategy maps the list of past world moves (latest first) to an action. -/
abbrev Strat (A W : Type*) := List W → A

/-- After world move `w`, the strategy continues with `w` at the old end of the history. -/
def Strat.after (σ : Strat A W) (w : W) : Strat A W := fun h => σ (h ++ [w])

/-- The strategy keeps the state in `K` for `n` steps (against all admissible moves). -/
def SafeFor : ℕ → X → Strat A W → Prop
  | 0, x, _ => x ∈ S.K
  | n + 1, x, σ => x ∈ S.K ∧ ∀ w ∈ S.adm x, SafeFor n (S.F x (σ []) w) (σ.after w)

/-- **Recursively viable**: one strategy is safe at every horizon. -/
def Recursive (x : X) : Prop := ∃ σ : Strat A W, ∀ n, SafeFor S n x σ

/-- The first action of a viable strategy leads only to recursively viable states. -/
theorem strategy_preserves {x : X} {σ : Strat A W} (h : ∀ n, SafeFor S n x σ) :
    ∀ w ∈ S.adm x, Recursive S (S.F x (σ []) w) :=
  fun w hw => ⟨σ.after w, fun n => (h (n + 1)).2 w hw⟩

theorem recursive_sub_kern {x : X} (h : Recursive S x) : x ∈ Kern S := by
  refine ⟨{y | Recursive S y}, ⟨fun y ⟨σ, hσ⟩ => hσ 0, ?_⟩, h⟩
  rintro y ⟨σ, hσ⟩
  exact ⟨σ [], strategy_preserves S hσ⟩

/-- The state reached from `x` under feedback `π` after the moves in `h` (latest first). -/
def reach (π : X → A) (x : X) : List W → X
  | [] => x
  | w :: h => S.F (reach π x h) (π (reach π x h)) w

theorem reach_append (π : X → A) (x : X) (w : W) (h : List W) :
    reach S π x (h ++ [w]) = reach S π (S.F x (π x) w) h := by
  induction h with
  | nil => rfl
  | cons u t ih => simp only [List.cons_append, reach, ih]

/-- A feedback policy, seen as a history strategy from `x`. -/
def toStrat (π : X → A) (x : X) : Strat A W := fun h => π (reach S π x h)

theorem toStrat_after (π : X → A) (x : X) (w : W) :
    (toStrat S π x).after w = toStrat S π (S.F x (π x) w) := by
  funext h; simp only [Strat.after, toStrat, reach_append]

/-- **Memoryless control suffices on the kernel** when the true state is observed. -/
theorem feedback_suffices [Nonempty A] :
    ∃ π : X → A, ∀ x ∈ Kern S, ∀ n, SafeFor S n x (toStrat S π x) := by
  classical
  let π : X → A := fun x =>
    if h : ∃ a, ∀ w ∈ S.adm x, S.F x a w ∈ Kern S then h.choose else Classical.arbitrary A
  have hπ : ∀ x ∈ Kern S, ∀ w ∈ S.adm x, S.F x (π x) w ∈ Kern S := by
    intro x hx
    have h := (kern_inv S).2 x hx
    simp only [π, dite_eq_left h]; exact h.choose_spec
  refine ⟨π, fun x hx n => ?_⟩
  induction n generalizing x with
  | zero => exact (kern_inv S).1 hx
  | succ k ih =>
    refine ⟨(kern_inv S).1 hx, fun w hw => ?_⟩
    rw [toStrat_after]; exact ih _ (hπ x hx w hw)

/-- **Recursive viability condition.** -/
theorem recursive_iff [Nonempty A] (x : X) : Recursive S x ↔ x ∈ Kern S := by
  refine ⟨recursive_sub_kern S, fun hx => ?_⟩
  obtain ⟨π, hπ⟩ := feedback_suffices S
  exact ⟨toStrat S π x, hπ x hx⟩

/-- **A safe step can destroy adaptability.** If an action admits a successor outside the kernel, no
strategy starting with that action is viable, however safe that successor looks now. -/
theorem leave_doomed {x : X} {a : A} {w : W} (hw : w ∈ S.adm x) (hout : S.F x a w ∉ Kern S)
    {σ : Strat A W} (h0 : σ [] = a) : ¬ ∀ n, SafeFor S n x σ := by
  intro h
  have := recursive_sub_kern S (strategy_preserves S h w hw)
  rw [h0] at this; exact hout this

/-- Functional valence of an action: every admissible successor is still recursively viable. -/
def Good (x : X) (a : A) : Prop := ∀ w ∈ S.adm x, S.F x a w ∈ Kern S

/-- **Valence characterisation.** From a safe state, an action starts some viable strategy iff its
valence is positive. -/
theorem valence_iff [Nonempty A] {x : X} (hx : x ∈ S.K) (a : A) :
    (∃ σ : Strat A W, σ [] = a ∧ ∀ n, SafeFor S n x σ) ↔ Good S x a := by
  constructor
  · rintro ⟨σ, rfl, h⟩ w hw
    exact recursive_sub_kern S (strategy_preserves S h w hw)
  · intro hg
    obtain ⟨π, hπ⟩ := feedback_suffices S
    let σ : Strat A W := fun h =>
      match h.reverse with
      | [] => a
      | w :: t => toStrat S π (S.F x a w) t.reverse
    have hafter : ∀ w, σ.after w = toStrat S π (S.F x a w) := by
      intro w; funext h; simp [Strat.after, σ]
    refine ⟨σ, rfl, fun n => ?_⟩
    cases n with
    | zero => exact hx
    | succ k =>
      refine ⟨hx, fun w hw => ?_⟩
      rw [hafter]; exact hπ _ (hg w hw) k

/-- **More admissible futures, smaller kernel.** -/
theorem kern_mono {F : X → A → W → X} {K : Set X} {adm adm' : X → Set W}
    (h : ∀ x, adm x ⊆ adm' x) : Kern ⟨F, adm', K⟩ ⊆ Kern ⟨F, adm, K⟩ := by
  rintro x ⟨C, hC, hx⟩
  refine ⟨C, ⟨hC.1, fun y hy => ?_⟩, hx⟩
  obtain ⟨a, ha⟩ := hC.2 y hy
  exact ⟨a, fun w hw => ha w (h y hw)⟩

/-- **No guarantee under unrestricted change.** -/
theorem unrestricted_empty (h : ∀ x ∈ S.K, ∀ a, ∃ w ∈ S.adm x, S.F x a w ∉ S.K) :
    Kern S = ∅ := by
  ext x; simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨a, ha⟩ := (kern_inv S).2 x hx
  obtain ⟨w, hw, hout⟩ := h x ((kern_inv S).1 hx) a
  exact hout ((kern_inv S).1 (ha w hw))

/-! ### Finite horizons -/

/-- Finite-horizon kernels. -/
def KernN : ℕ → Set X
  | 0 => S.K
  | n + 1 => {x | x ∈ S.K ∧ ∃ a, ∀ w ∈ S.adm x, S.F x a w ∈ KernN n}

theorem kern_sub_kernN (n : ℕ) : Kern S ⊆ KernN S n := by
  induction n with
  | zero => exact (kern_inv S).1
  | succ k ih =>
    intro x hx
    obtain ⟨a, ha⟩ := (kern_inv S).2 x hx
    exact ⟨(kern_inv S).1 hx, a, fun w hw => ih (ha w hw)⟩

theorem kernN_succ_sub (n : ℕ) : KernN S (n + 1) ⊆ KernN S n := by
  induction n with
  | zero => exact fun x hx => hx.1
  | succ k ih =>
    rintro x ⟨hx, a, ha⟩
    exact ⟨hx, a, fun w hw => ih (ha w hw)⟩

theorem kernN_anti : Antitone (KernN S) := antitone_nat_of_succ_le (kernN_succ_sub S)

/-- **Finite actions: surviving every horizon is the same as recursive viability.** -/
theorem kern_eq_iInter [Finite A] : Kern S = ⋂ n, KernN S n := by
  apply Set.Subset.antisymm (Set.subset_iInter (kern_sub_kernN S))
  intro x hx
  refine ⟨⋂ n, KernN S n, ⟨fun y hy => (Set.mem_iInter.mp hy 0), fun y hy => ?_⟩, hx⟩
  by_contra hc
  push Not at hc
  -- every action fails at some horizon; take the largest such horizon
  have hb : ∀ a, ∃ n, ∃ w ∈ S.adm y, S.F y a w ∉ KernN S n := by
    intro a
    obtain ⟨w, hw, hout⟩ := hc a
    rw [Set.mem_iInter] at hout; push Not at hout
    obtain ⟨n, hn⟩ := hout
    exact ⟨n, w, hw, hn⟩
  choose f hf using hb
  obtain ⟨N, hN⟩ := (Set.finite_range f).bddAbove
  obtain ⟨-, a, ha⟩ := Set.mem_iInter.mp hy (N + 1)
  obtain ⟨w, hw, hout⟩ := hf a
  exact hout (kernN_anti S (hN ⟨a, rfl⟩) (ha w hw))

/-- Countdown: the state drops by one per step and must stay positive. -/
def countdown : Sys ℕ Unit Unit := ⟨fun x _ _ => x - 1, fun _ => Set.univ, {x | 0 < x}⟩

theorem countdown_kernN (n x : ℕ) (h : n < x) : x ∈ KernN countdown n := by
  induction n generalizing x with
  | zero => exact h
  | succ k ih =>
    refine ⟨?_, (), fun _ _ => ih _ ?_⟩
    · show 0 < x; omega
    · show k < x - 1; omega

theorem countdown_kern_empty : Kern countdown = ∅ := by
  ext x; simp only [Set.mem_empty_iff_false, iff_false]
  induction x with
  | zero => intro h; exact lt_irrefl 0 ((kern_inv countdown).1 h)
  | succ k ih =>
    intro h
    obtain ⟨a, ha⟩ := (kern_inv countdown).2 _ h
    exact ih (ha () trivial)

/-- **No finite horizon certifies recursive viability.** -/
theorem finite_horizon_not_recursive (n : ℕ) :
    ∃ x, x ∈ KernN countdown n ∧ x ∉ Kern countdown :=
  ⟨n + 1, countdown_kernN n _ (Nat.lt_succ_self n), by simp [countdown_kern_empty]⟩

end OWRV.RecursiveViability
