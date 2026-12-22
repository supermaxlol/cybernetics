/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Core.RecursiveViability
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# A state space that grows

The rest of the library fixes the state space. Here the agent's world acquires new components.

**Decoupled growth.** `piSys S` runs a family of systems side by side, indexed by any type `ι`
(`ι = ℕ` gives a state with one new component per epoch and no bound on their number). Each
component has its own actions, disturbances and constraint.
* `kern_pi`: if every component's disturbance set is nonempty, the kernel of the whole is exactly
  the product of the components' kernels. Growth neither helps nor hurts the old components.
* `new_doomed`: a state is doomed as soon as one component (old or new) is outside its own
  kernel, whatever the agent does on the others. In particular, a new component the agent cannot
  steer, and that is not already safe under all disturbances, dooms the agent.

**Growth with a shared budget.** `budgetSys n` couples `n` components through one reserve: income
`g` per step, and every component needs spending of at least `c` per step to stay in its
constraint (`hcost`).
* `budget_empty`: if `g < n c` the kernel is empty, from any reserve, however large.
* `budget_full`: if one action costs at most `c` and keeps every component in its constraint, and
  `n c ≤ g`, every constrained state is in the kernel.
So the number of components that can be maintained forever is exactly `⌊g / c⌋`: a growing world
eventually outruns any fixed income.

**Interacting components.** `coupledSys` lets each component's next state depend on an input
computed from the whole state.
* `compose`: if each component has an invariant set that tolerates inputs in `D i`, and the inputs
  produced while all components are in their sets stay in `D`, the product of the sets is viable.
* `weak_coupling`, `strong_coupling`: two components `x_i' = x_i / 2 + k x_j` on `[-1, 1]`. Each is
  viable on the whole interval alone; with `k ≤ 1/2` the whole box stays viable together; with
  `k = 2` only the origin is viable. Adding an interacting component can shrink the old viable set
  to a point.

**Components added during the run.** `growSys`: the state is a list and the environment may append
a newcomer from `N` at any step, so the state's dimension grows while the agent runs
(`grow_length`). If every possible newcomer starts in its kernel, the kernel is exactly the lists of
viable components (`grow_kern`); one unmanageable possible newcomer makes nothing viable
(`grow_doomed`). `paidSys` adds a shared reserve (income `g`, cost `c` per component per step), a cap
`m` on arrivals, and interaction (each component's input is computed from the whole list):
* `paid_viable`: viable when each component has a tolerant invariant set containing the
  newcomers, the inputs from up to `m` such components stay within tolerance, and `m c ≤ g`;
* `paid_doomed`: if newcomers can keep arriving up to `m` and `g < m c`, nothing is viable;
* `crowd_viable`, `crowd_doomed`: load `k` per component on `[0, 1]`; viable with `k m ≤ 1`, nothing
  viable with `k m > 1` — the newcomers break components that were fine.

**Unknown arrivals, declining, learning.**
* `paid_uniform`: one action rule, built from the component's invariant set alone, works for
  every arrival set `N ⊆ C` and every cap `m` meeting the conditions; the agent need not know them.
* `optSys`: the agent may retire components and decline newcomers but must keep at least `q`.
  Arrivals are unbounded. Viable when `q c ≤ g` (`opt_viable`, no condition on what arrives);
  nothing viable when `g < q c` (`opt_doomed`).
* `learnSys`: a newcomer's type `θ` is hidden until after its first step. It is viable iff one
  first action, chosen without knowing `θ`, lands in the kernel of every possible type
  (`learn_new`; `learn_known` after the reveal). Instance with unknown control sign: learning
  keeps the newcomer viable (`sign_learn`), never learning is fatal (`sign_blind`).
Statements about the model.
-/

namespace OWRV.GrowState

open OWRV.RecursiveViability Finset

/-! ### Decoupled components -/

section Pi

variable {ι : Type*} {X A W : ι → Type*}

/-- Components side by side. -/
def piSys (S : ∀ i, Sys (X i) (A i) (W i)) : Sys (∀ i, X i) (∀ i, A i) (∀ i, W i) where
  F x a w i := (S i).F (x i) (a i) (w i)
  adm x := {w | ∀ i, w i ∈ (S i).adm (x i)}
  K := {x | ∀ i, x i ∈ (S i).K}

/-- **The kernel of a product is the product of the kernels.** -/
theorem kern_pi (S : ∀ i, Sys (X i) (A i) (W i)) (hadm : ∀ i x, ((S i).adm x).Nonempty) :
    Kern (piSys S) = {x | ∀ i, x i ∈ Kern (S i)} := by
  classical
  ext x
  constructor
  · rintro ⟨C, ⟨hCK, hCs⟩, hxC⟩ i
    refine ⟨{y | ∃ z ∈ C, z i = y}, ⟨?_, ?_⟩, ⟨x, hxC, rfl⟩⟩
    · rintro y ⟨z, hz, rfl⟩
      exact hCK hz i
    · rintro y ⟨z, hz, rfl⟩
      obtain ⟨a, ha⟩ := hCs z hz
      refine ⟨a i, fun wi hwi => ?_⟩
      let w : ∀ j, W j := Function.update (fun j => (hadm j (z j)).some) i wi
      have hw : w ∈ (piSys S).adm z := by
        intro j
        by_cases hj : j = i
        · subst hj; simpa [w] using hwi
        · simpa [w, Function.update_of_ne hj] using (hadm j (z j)).some_mem
      refine ⟨(piSys S).F z a w, ha w hw, ?_⟩
      simp [piSys, w]
  · intro hx
    choose C hC hxC using hx
    refine ⟨{z | ∀ i, z i ∈ C i}, ⟨fun z hz i => (hC i).1 (hz i), fun z hz => ?_⟩, hxC⟩
    have h := fun i => (hC i).2 (z i) (hz i)
    choose a ha using h
    exact ⟨a, fun w hw i => ha i (w i) (hw i)⟩

/-- **One bad component dooms the whole.** -/
theorem new_doomed (S : ∀ i, Sys (X i) (A i) (W i)) (hadm : ∀ i x, ((S i).adm x).Nonempty)
    {x : ∀ i, X i} {i : ι} (hi : x i ∉ Kern (S i)) : x ∉ Kern (piSys S) := by
  rw [kern_pi S hadm]
  exact fun h => hi (h i)

/-- Adding components keeps the old ones viable exactly when the new ones are. -/
theorem grow_iff (S : ∀ i, Sys (X i) (A i) (W i)) (hadm : ∀ i x, ((S i).adm x).Nonempty)
    (x : ∀ i, X i) : x ∈ Kern (piSys S) ↔ ∀ i, x i ∈ Kern (S i) := by
  rw [kern_pi S hadm]; rfl

end Pi

/-! ### Components sharing one budget -/

section Budget

variable {Y B : Type*}

/-- `n` components with states in `Y`, actions in `B`, and a shared reserve. -/
def budgetSys (n : ℕ) (f : Y → B → Y) (cost : B → ℝ) (KY : Set Y) (g : ℝ) :
    Sys (ℝ × (Fin n → Y)) (Fin n → B) Unit where
  F s b _ := (s.1 + g - ∑ i, cost (b i), fun i => f (s.2 i) (b i))
  adm _ := Set.univ
  K := {s | 0 ≤ s.1 ∧ ∀ i, s.2 i ∈ KY}

variable {n : ℕ} {f : Y → B → Y} {cost : B → ℝ} {KY : Set Y} {g c : ℝ}

/-- **Too many components for the income: no viable state.** -/
theorem budget_empty (hcost : ∀ y b, f y b ∈ KY → c ≤ cost b) (hg : g < n * c) :
    Kern (budgetSys n f cost KY g) = ∅ := by
  set δ := n * c - g
  have hδ : 0 < δ := by simp only [δ]; linarith
  ext s
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨C, ⟨hCK, hCs⟩, hsC⟩
  have key : ∀ k : ℕ, ∀ t ∈ C, (k : ℝ) * δ ≤ t.1 := by
    intro k
    induction k with
    | zero => intro t ht; simpa using (hCK ht).1
    | succ k ih =>
      intro t ht
      obtain ⟨b, hb⟩ := hCs t ht
      have hnext := hb () (Set.mem_univ _)
      have hK := (hCK hnext).2
      have hsum : (n : ℝ) * c ≤ ∑ i, cost (b i) := by
        calc (n : ℝ) * c = ∑ _i : Fin n, c := by simp
          _ ≤ ∑ i, cost (b i) := sum_le_sum fun i _ => hcost _ _ (hK i)
      have := ih _ hnext
      simp only [budgetSys] at this
      push_cast
      simp only [δ] at this ⊢
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (s.1 / δ)
  rw [div_lt_iff₀ hδ] at hk
  linarith [key k s hsC]

/-- **Few enough components: every constrained state is viable.** -/
theorem budget_full {b₀ : B} (hb₀ : cost b₀ ≤ c) (hstay : ∀ y ∈ KY, f y b₀ ∈ KY)
    (hg : n * c ≤ g) : Kern (budgetSys n f cost KY g) = (budgetSys n f cost KY g).K := by
  refine Set.Subset.antisymm (fun s ⟨C, hC, hs⟩ => hC.1 hs) fun s hs => ⟨_, ⟨le_rfl, ?_⟩, hs⟩
  intro t ht
  refine ⟨fun _ => b₀, fun _ _ => ⟨?_, fun i => hstay _ (ht.2 i)⟩⟩
  have : ∑ _i : Fin n, cost b₀ ≤ (n : ℝ) * c := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hb₀ (Nat.cast_nonneg n)
  show 0 ≤ t.1 + g - ∑ _i : Fin n, cost b₀
  linarith [ht.1]

end Budget

/-! ### Components that interact

Component `i` moves by `G i (x i) (a i) u`, where `u = inp i x` is an input from the rest of the
state. -/

section Coupled

variable {ι : Type*} {X A U : ι → Type*}

/-- Interacting components: each one's next state depends on an input computed from all of them. -/
def coupledSys (G : ∀ i, X i → A i → U i → X i) (inp : ∀ i, (∀ j, X j) → U i)
    (K : ∀ i, Set (X i)) : Sys (∀ i, X i) (∀ i, A i) Unit where
  F x a _ i := G i (x i) (a i) (inp i x)
  adm _ := Set.univ
  K := {x | ∀ i, x i ∈ K i}

/-- Component `i` on its own, treating the input as a disturbance in `D i`. -/
def compSys (G : ∀ i, X i → A i → U i → X i) (K : ∀ i, Set (X i)) (D : ∀ i, Set (U i)) (i : ι) :
    Sys (X i) (A i) (U i) :=
  ⟨G i, fun _ => D i, K i⟩

/-- **Composition:** if each component has an invariant set robust to inputs in `D i`, and while
all components are in their sets the inputs they produce stay in `D`, the product of the sets is
in the kernel of the interacting system. -/
theorem compose (G : ∀ i, X i → A i → U i → X i) (inp : ∀ i, (∀ j, X j) → U i)
    (K : ∀ i, Set (X i)) (D : ∀ i, Set (U i)) (C : ∀ i, Set (X i))
    (hC : ∀ i, Inv (compSys G K D i) (C i))
    (hin : ∀ x : ∀ i, X i, (∀ j, x j ∈ C j) → ∀ i, inp i x ∈ D i) :
    {x | ∀ i, x i ∈ C i} ⊆ Kern (coupledSys G inp K) := by
  intro x hx
  refine ⟨{x | ∀ i, x i ∈ C i}, ⟨fun z hz i => (hC i).1 (hz i), fun z hz => ?_⟩, hx⟩
  have h := fun i => (hC i).2 (z i) (hz i)
  choose a ha using h
  exact ⟨a, fun _ _ i => ha i _ (hin z hz i)⟩

end Coupled

/-! ### Instance: interaction can collapse the kernel

Two components on `ℝ`, constraint `[-1, 1]`, no control: `x₀' = x₀/2 + k x₁`, `x₁' = x₁/2 + k x₀`.
On its own (`k = 0`) each component is viable on all of `[-1, 1]`. -/

/-- Component dynamics: halve, add the input. -/
noncomputable def linG : ∀ _ : Fin 2, ℝ → Unit → ℝ → ℝ := fun _ x _ u => x / 2 + u

/-- Input: `k` times the other component. -/
def linInp (k : ℝ) : ∀ _ : Fin 2, (Fin 2 → ℝ) → ℝ := fun i x => k * x (Fin.rev i)

/-- Constraint `[-1, 1]` on each component. -/
def box : ∀ _ : Fin 2, Set ℝ := fun _ => Set.Icc (-1) 1

/-- **Weak interaction (`0 ≤ k ≤ 1/2`):** the whole box is viable, by `compose`. -/
theorem weak_coupling {k : ℝ} (hk0 : 0 ≤ k) (hk : k ≤ 1 / 2) :
    {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Icc (-1) 1} ⊆
      Kern (coupledSys (X := fun _ => ℝ) (A := fun _ => Unit) linG (linInp k) box) := by
  refine compose (U := fun _ => ℝ) linG (linInp k) box (fun _ => Set.Icc (-k) k)
    (fun _ => Set.Icc (-1) 1) (fun i => ⟨subset_rfl, fun x hx => ⟨(), fun u hu => ?_⟩⟩) ?_
  · obtain ⟨h1, h2⟩ := hx
    obtain ⟨h3, h4⟩ := hu
    simp only [compSys, linG, Set.mem_Icc]
    constructor <;> linarith
  · intro x hx i
    obtain ⟨h1, h2⟩ := hx (Fin.rev i)
    simp only [linInp, Set.mem_Icc]
    constructor <;> nlinarith

/-- **Strong interaction (`k = 2`):** only the origin is viable. Each component alone is viable on
the whole box; together they are not. -/
theorem strong_coupling :
    Kern (coupledSys (X := fun _ => ℝ) (A := fun _ => Unit) linG (linInp 2) box) = {0} := by
  set S := coupledSys (X := fun _ => ℝ) (A := fun _ => Unit) linG (linInp 2) box
  have hF0 : ∀ y a, S.F y a () 0 = y 0 / 2 + 2 * y 1 := fun _ _ => rfl
  have hF1 : ∀ y a, S.F y a () 1 = y 1 / 2 + 2 * y 0 := fun _ _ => rfl
  ext x
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨C, ⟨hCK, hCs⟩, hxC⟩
    have key : ∀ n : ℕ, ∀ y ∈ C,
        (5 / 2 : ℝ) ^ n * |y 0 + y 1| ≤ 2 ∧ (3 / 2 : ℝ) ^ n * |y 0 - y 1| ≤ 2 := by
      intro n
      induction n with
      | zero =>
        intro y hy
        obtain ⟨a0, b0⟩ := hCK hy 0
        obtain ⟨a1, b1⟩ := hCK hy 1
        simp only [pow_zero, one_mul]
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      | succ n ih =>
        intro y hy
        obtain ⟨a, ha⟩ := hCs y hy
        have hn := ih _ (ha () (Set.mem_univ _))
        rw [hF0, hF1] at hn
        have e1 : y 0 / 2 + 2 * y 1 + (y 1 / 2 + 2 * y 0) = 5 / 2 * (y 0 + y 1) := by ring
        have e2 : y 0 / 2 + 2 * y 1 - (y 1 / 2 + 2 * y 0) = -(3 / 2) * (y 0 - y 1) := by ring
        rw [e1, e2, abs_mul, abs_mul] at hn
        norm_num at hn
        rw [pow_succ, pow_succ]
        constructor <;> nlinarith [hn.1, hn.2]
    have zero_of : ∀ (r t : ℝ), 1 < r → (∀ n : ℕ, r ^ n * |t| ≤ 2) → t = 0 := by
      intro r t hr h
      by_contra ht
      have hpos : 0 < |t| := abs_pos.mpr ht
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 / |t|) hr
      rw [div_lt_iff₀ hpos] at hn
      linarith [h n]
    have hs := zero_of (5 / 2) _ (by norm_num) fun n => (key n x hxC).1
    have hd := zero_of (3 / 2) _ (by norm_num) fun n => (key n x hxC).2
    funext i
    fin_cases i
    · show x 0 = 0; linarith
    · show x 1 = 0; linarith
  · rintro rfl
    refine ⟨{0}, ⟨?_, ?_⟩, rfl⟩
    · rintro y rfl i
      simp [box]
    · rintro y rfl
      refine ⟨fun _ => (), fun _ _ => ?_⟩
      funext i
      fin_cases i
      · show (0 : Fin 2 → ℝ) 0 / 2 + 2 * (0 : Fin 2 → ℝ) 1 = 0; simp
      · show (0 : Fin 2 → ℝ) 1 / 2 + 2 * (0 : Fin 2 → ℝ) 0 = 0; simp


/-! ### Components added during the run

`piSys` and `coupledSys` fix the components in advance. Here the state is a list, and the
environment appends new components while the agent runs. -/

section Growing

variable {X A : Type*} {S : Sys X A Unit} {N : Set X}

theorem kern_K {x : X} (hx : x ∈ Kern S) : x ∈ S.K := by
  obtain ⟨C, ⟨hCK, -⟩, hxC⟩ := hx
  exact hCK hxC

theorem kern_step (hadm : ∀ x, () ∈ S.adm x) {x : X} (hx : x ∈ Kern S) :
    ∃ a, S.F x a () ∈ Kern S := by
  obtain ⟨C, ⟨hCK, hCs⟩, hxC⟩ := hx
  obtain ⟨a, ha⟩ := hCs x hxC
  exact ⟨a, C, ⟨hCK, hCs⟩, ha () (hadm x)⟩

/-- A state that gains components during the run: a list of component states. Each step every
component moves under `S` (the action is a rule `X → A`), and the environment may append one new
component drawn from `N`. -/
def growSys (S : Sys X A Unit) (N : Set X) : Sys (List X) (X → A) (Option X) where
  F xs a w := xs.map (fun x => S.F x (a x) ()) ++ w.toList
  adm _ := {w | ∀ x ∈ w, x ∈ N}
  K := {xs | ∀ x ∈ xs, x ∈ S.K}

/-- The state really grows: a step with a newcomer adds one component. -/
theorem grow_length (xs : List X) (a : X → A) (n : X) :
    ((growSys S N).F xs a (some n)).length = xs.length + 1 := by
  simp [growSys]

/-- Every component of a viable growing state is viable on its own. -/
theorem grow_sub {xs : List X} (h : xs ∈ Kern (growSys S N)) :
    ∀ x ∈ xs, x ∈ Kern S := by
  obtain ⟨C, ⟨hCK, hCs⟩, hC⟩ := h
  intro x hx
  refine ⟨{y | ∃ ys ∈ C, y ∈ ys}, ⟨?_, ?_⟩, xs, hC, hx⟩
  · rintro y ⟨ys, hys, hy⟩
    exact hCK hys y hy
  · rintro y ⟨ys, hys, hy⟩
    obtain ⟨a, ha⟩ := hCs ys hys
    refine ⟨a y, fun u _ => ?_⟩
    refine ⟨_, ha none (by simp [growSys]), ?_⟩
    simp only [growSys, Option.toList_none, List.append_nil, List.mem_map]
    exact ⟨y, hy, rfl⟩

/-- **Growth with viable newcomers:** if every possible new component starts inside its own
kernel, the growing system is viable exactly on lists of viable components. -/
theorem grow_kern [Nonempty A] (hadm : ∀ x, () ∈ S.adm x) (hN : N ⊆ Kern S) :
    Kern (growSys S N) = {xs | ∀ x ∈ xs, x ∈ Kern S} := by
  classical
  ext xs
  constructor
  · exact grow_sub
  · intro hxs
    refine ⟨{xs | ∀ x ∈ xs, x ∈ Kern S}, ⟨fun ys hys y hy => kern_K (hys y hy), fun ys hys => ?_⟩,
      hxs⟩
    refine ⟨fun x => if hx : x ∈ Kern S then (kern_step hadm hx).choose
      else Classical.ofNonempty, fun w hw y hy => ?_⟩
    simp only [growSys, List.mem_append, List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩ | hy
    · have hk := hys x hx
      simp only [hk, ↓reduceDIte]
      exact (kern_step hadm hk).choose_spec
    · cases w with
      | none => simp at hy
      | some n =>
        simp only [Option.toList_some, List.mem_singleton] at hy
        subst hy
        exact hN (hw _ rfl)

/-- **One unmanageable newcomer dooms everything:** if the environment can add a component that
cannot be kept viable, no state of the growing system is viable, however well the existing
components are doing. -/
theorem grow_doomed {n : X} (hn : n ∈ N) (hbad : n ∉ Kern S) :
    Kern (growSys S N) = ∅ := by
  ext xs
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨C, ⟨hCK, hCs⟩, hC⟩
  obtain ⟨a, ha⟩ := hCs xs hC
  have h1 := ha (some n) (by
    intro x hx
    simp only [Option.mem_def, Option.some.injEq] at hx
    subst hx; exact hn)
  exact hbad (grow_sub ⟨C, ⟨hCK, hCs⟩, h1⟩ n (by simp [growSys]))

end Growing

section Paid

variable {X A U : Type*}

/-- Growth that costs and interacts. State: reserve and the list of components. Each step the
reserve gains income `g` and pays `c` per component; component `x` moves by `S.F x (a x) u` where
`u = inp xs` is computed from the whole list (interaction); the environment may append a newcomer
from `N` while there are fewer than `m` components. -/
def paidSys (S : Sys X A U) (inp : List X → U) (N : Set X) (m : ℕ) (g c : ℝ) :
    Sys (ℝ × List X) (X → A) (Option X) where
  F s a w := (s.1 + g - c * s.2.length, s.2.map (fun x => S.F x (a x) (inp s.2)) ++ w.toList)
  adm s := {w | (∀ x ∈ w, x ∈ N) ∧ (w.isSome → s.2.length < m)}
  K := {s | 0 ≤ s.1 ∧ ∀ x ∈ s.2, x ∈ S.K}

variable {S : Sys X A U} {inp : List X → U} {N : Set X} {m : ℕ} {g c : ℝ}

/-- **Paid, interacting growth is viable** if each component has a set `C` it can be kept in
against inputs in its tolerance, newcomers arrive in `C`, the inputs produced by up to `m`
components in `C` stay within tolerance, and income covers `m` components. -/
theorem paid_viable [Nonempty A] {C : Set X} (hC : Inv S C) (hN : N ⊆ C) (hc : 0 ≤ c)
    (hg : (m : ℝ) * c ≤ g)
    (hin : ∀ xs : List X, (∀ x ∈ xs, x ∈ C) → xs.length ≤ m → ∀ x ∈ xs, inp xs ∈ S.adm x) :
    {s : ℝ × List X | 0 ≤ s.1 ∧ s.2.length ≤ m ∧ ∀ x ∈ s.2, x ∈ C} ⊆
      Kern (paidSys S inp N m g c) := by
  classical
  intro s hs
  refine ⟨_, ⟨fun t ht => ⟨ht.1, fun x hx => hC.1 (ht.2.2 x hx)⟩, fun t ht => ?_⟩, hs⟩
  obtain ⟨ht0, htm, htC⟩ := ht
  refine ⟨fun x => if hx : x ∈ C then (hC.2 x hx).choose else Classical.ofNonempty,
    fun w hw => ?_⟩
  obtain ⟨hwN, hwm⟩ := hw
  refine ⟨?_, ?_, ?_⟩
  · show 0 ≤ t.1 + g - c * t.2.length
    have : c * t.2.length ≤ c * m := mul_le_mul_of_nonneg_left (by exact_mod_cast htm) hc
    linarith
  · cases w with
    | none => simpa [paidSys] using htm
    | some n =>
      have := hwm rfl
      simp only [paidSys, List.length_append, List.length_map, Option.toList_some,
        List.length_singleton]
      omega
  · intro y hy
    simp only [paidSys, List.mem_append, List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩ | hy
    · have hk := htC x hx
      simp only [hk, ↓reduceDIte]
      exact (hC.2 x hk).choose_spec _ (hin t.2 htC htm x hx)
    · cases w with
      | none => simp at hy
      | some n =>
        simp only [Option.toList_some, List.mem_singleton] at hy
        subst hy
        exact hN (hwN _ rfl)

/-- The environment can always fill up to `m` components inside any invariant set. -/
theorem paid_reach {n : X} (hn : n ∈ N) {C : Set (ℝ × List X)}
    (hC : Inv (paidSys S inp N m g c) C) :
    ∀ k : ℕ, ∀ t ∈ C, m - t.2.length ≤ k → ∃ t' ∈ C, m ≤ t'.2.length := by
  intro k
  induction k with
  | zero => intro t ht hk; exact ⟨t, ht, by omega⟩
  | succ k ih =>
    intro t ht hk
    by_cases hm : m ≤ t.2.length
    · exact ⟨t, ht, hm⟩
    · obtain ⟨a, ha⟩ := hC.2 t ht
      have hadm : some n ∈ (paidSys S inp N m g c).adm t := by
        refine ⟨fun x hx => ?_, fun _ => by omega⟩
        simp only [Option.mem_def, Option.some.injEq] at hx
        subst hx; exact hn
      refine ih _ (ha _ hadm) ?_
      simp only [paidSys, List.length_append, List.length_map, Option.toList_some,
        List.length_singleton]
      omega

/-- **Newcomers outrun income:** if a newcomer can always arrive (up to `m`) and `m` components
cost more than the income, nothing is viable. -/
theorem paid_doomed {n : X} (hn : n ∈ N) (hc : 0 ≤ c) (hg : g < m * c) :
    Kern (paidSys S inp N m g c) = ∅ := by
  ext s
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨C, hC, hsC⟩
  obtain ⟨t, htC, htm⟩ := paid_reach hn hC _ s hsC le_rfl
  have hnone : ∀ u, (none : Option X) ∈ (paidSys S inp N m g c).adm u :=
    fun u => ⟨fun x hx => by simp at hx, fun h => by simp at h⟩
  have drain : ∀ k : ℕ, ∃ u ∈ C, m ≤ u.2.length ∧ u.1 ≤ t.1 - k * (m * c - g) := by
    intro k
    induction k with
    | zero => exact ⟨t, htC, htm, by simp⟩
    | succ k ih =>
      obtain ⟨u, hu, hum, hur⟩ := ih
      obtain ⟨a, ha⟩ := hC.2 u hu
      refine ⟨_, ha none (hnone u), by simpa [paidSys] using hum, ?_⟩
      have : (m : ℝ) * c ≤ c * u.2.length := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hum) hc
      show u.1 + g - c * u.2.length ≤ t.1 - ((k + 1 : ℕ) : ℝ) * (m * c - g)
      push_cast
      nlinarith
  have hpos : 0 < (m : ℝ) * c - g := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (t.1 / (m * c - g))
  obtain ⟨u, hu, -, hur⟩ := drain k
  have h0 := (hC.1 hu).1
  rw [div_lt_iff₀ hpos] at hk
  linarith

/-! ### Instance: crowding

Each component's state is the load it carries, `k` times the number of components; constraint
`[0, 1]`; no cost. -/

/-- A component whose next state is its input. -/
def crowdS : Sys ℝ Unit ℝ := ⟨fun _ _ u => u, fun _ => Set.Icc 0 1, Set.Icc 0 1⟩

/-- Load on each component: `k` per component present. -/
def crowdInp (k : ℝ) (xs : List ℝ) : ℝ := k * xs.length

/-- **Weak crowding:** with `k m ≤ 1`, every state with at most `m` components in `[0, 1]` is
viable, however the newcomers arrive. -/
theorem crowd_viable {k : ℝ} (hk : 0 ≤ k) (hkm : k * m ≤ 1) :
    {s : ℝ × List ℝ | 0 ≤ s.1 ∧ s.2.length ≤ m ∧ ∀ x ∈ s.2, x ∈ Set.Icc (0 : ℝ) 1} ⊆
      Kern (paidSys crowdS (crowdInp k) (Set.Icc 0 1) m 0 0) := by
  refine paid_viable ⟨subset_rfl, fun x _ => ⟨(), fun u hu => hu⟩⟩ subset_rfl le_rfl (by simp) ?_
  intro xs _ hlen x _
  have : k * xs.length ≤ k * m := mul_le_mul_of_nonneg_left (by exact_mod_cast hlen) hk
  exact ⟨by unfold crowdInp; positivity, by unfold crowdInp; linarith⟩

/-- **Strong crowding:** with `k m > 1`, no state is viable: once `m` components are present, the
load on each exceeds `1`. Each component alone is fine; the newcomers break the old ones. -/
theorem crowd_doomed {k : ℝ} (hk : 0 ≤ k) (hkm : 1 < k * m) :
    Kern (paidSys crowdS (crowdInp k) (Set.Icc 0 1) m 0 0) = ∅ := by
  ext s
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨C, hC, hsC⟩
  obtain ⟨t, htC, htm⟩ := paid_reach (n := (0 : ℝ)) (by simp) hC _ s hsC le_rfl
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hkm; linarith
    · exact h
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (by omega : 0 < t.2.length)
  obtain ⟨a, ha⟩ := hC.2 t htC
  have hnext := (hC.1 (ha none ⟨fun x hx => by simp at hx, fun h => by simp at h⟩)).2
    (k * t.2.length) (by
      simp only [paidSys, Option.toList_none, List.append_nil, List.mem_map]
      exact ⟨x, hx, rfl⟩)
  have : k * m ≤ k * t.2.length := mul_le_mul_of_nonneg_left (by exact_mod_cast htm) hk
  have := hnext.2
  linarith

end Paid

/-! ### The agent does not know what can arrive

In `paid_viable` the action rule comes from the component's invariant set alone. So one rule works
for every arrival set `N ⊆ C`, every cap `m`, income and cost meeting the conditions: the agent
needs no knowledge of `N` or `m`. -/

section Uniform

variable {X A U : Type*} {S : Sys X A U} {inp : List X → U}

/-- **One rule for every arrival set and cap.** -/
theorem paid_uniform [Nonempty A] {C : Set X} (hC : Inv S C) :
    ∃ a : X → A, ∀ (N : Set X) (m : ℕ) (g c : ℝ), N ⊆ C → 0 ≤ c → (m : ℝ) * c ≤ g →
      (∀ xs : List X, (∀ x ∈ xs, x ∈ C) → xs.length ≤ m → ∀ x ∈ xs, inp xs ∈ S.adm x) →
      ∀ t : ℝ × List X, (0 ≤ t.1 ∧ t.2.length ≤ m ∧ ∀ x ∈ t.2, x ∈ C) →
        ∀ w ∈ (paidSys S inp N m g c).adm t,
          let t' := (paidSys S inp N m g c).F t a w
          0 ≤ t'.1 ∧ t'.2.length ≤ m ∧ ∀ x ∈ t'.2, x ∈ C := by
  classical
  refine ⟨fun x => if hx : x ∈ C then (hC.2 x hx).choose else Classical.ofNonempty, ?_⟩
  intro N m g c hN hc hg hin t ht w hw
  obtain ⟨ht0, htm, htC⟩ := ht
  obtain ⟨hwN, hwm⟩ := hw
  refine ⟨?_, ?_, ?_⟩
  · show 0 ≤ t.1 + g - c * t.2.length
    have : c * t.2.length ≤ c * m := mul_le_mul_of_nonneg_left (by exact_mod_cast htm) hc
    linarith
  · cases w with
    | none => simpa [paidSys] using htm
    | some n =>
      have := hwm rfl
      simp only [paidSys, List.length_append, List.length_map, Option.toList_some,
        List.length_singleton]
      omega
  · intro y hy
    simp only [paidSys, List.mem_append, List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩ | hy
    · have hk := htC x hx
      simp only [hk, ↓reduceDIte]
      exact (hC.2 x hk).choose_spec _ (hin t.2 htC htm x hx)
    · cases w with
      | none => simp at hy
      | some n =>
        simp only [Option.toList_some, List.mem_singleton] at hy
        subst hy
        exact hN (hwN _ rfl)

end Uniform

/-! ### The agent may decline newcomers and retire components

`optSys`: each step the agent keeps the first `j` components (retiring the rest), decides whether to
accept the newcomer, and pays `c` for every component present after the step. It must keep at least
`q` components. Arrivals are unbounded and unknown. -/

section Optional

variable {X A U : Type*} {S : Sys X A U} {inp : List X → U} {N : Set X} {q : ℕ} {g c : ℝ}

/-- The list after the step: keep `j`, move them, maybe accept the newcomer. -/
def optNext (S : Sys X A U) (inp : List X → U) (xs : List X) (a : X → A) (j : ℕ) (acc : Bool)
    (w : Option X) : List X :=
  (xs.take j).map (fun x => S.F x (a x) (inp (xs.take j))) ++ (if acc then w.toList else [])

/-- Growth with the option to decline and retire. -/
def optSys (S : Sys X A U) (inp : List X → U) (N : Set X) (q : ℕ) (g c : ℝ) :
    Sys (ℝ × List X) ((X → A) × ℕ × Bool) (Option X) where
  F s a w := (s.1 + g - c * (optNext S inp s.2 a.1 a.2.1 a.2.2 w).length,
    optNext S inp s.2 a.1 a.2.1 a.2.2 w)
  adm _ := {w | ∀ x ∈ w, x ∈ N}
  K := {s | 0 ≤ s.1 ∧ q ≤ s.2.length ∧ ∀ x ∈ s.2, x ∈ S.K}

/-- **Declining and retiring make any arrival stream survivable** when income covers the required
`q`: keep `q` components, refuse the rest. No condition on `N` or on how many arrive. -/
theorem opt_viable [Nonempty A] {C : Set X} (hC : Inv S C) (hg : (q : ℝ) * c ≤ g)
    (hin : ∀ xs : List X, (∀ x ∈ xs, x ∈ C) → xs.length = q → ∀ x ∈ xs, inp xs ∈ S.adm x) :
    {s : ℝ × List X | 0 ≤ s.1 ∧ q ≤ s.2.length ∧ ∀ x ∈ s.2, x ∈ C} ⊆
      Kern (optSys S inp N q g c) := by
  classical
  intro s hs
  refine ⟨_, ⟨fun t ht => ⟨ht.1, ht.2.1, fun x hx => hC.1 (ht.2.2 x hx)⟩, fun t ht => ?_⟩, hs⟩
  obtain ⟨ht0, htq, htC⟩ := ht
  set a : X → A := fun x => if hx : x ∈ C then (hC.2 x hx).choose else Classical.ofNonempty
  have hlen : (t.2.take q).length = q := by simp [List.length_take]; omega
  have htkC : ∀ x ∈ t.2.take q, x ∈ C := fun x hx => htC x (List.mem_of_mem_take hx)
  refine ⟨(a, q, false), fun w _ => ?_⟩
  have hnl : (optNext S inp t.2 a q false w).length = q := by
    simp [optNext]; omega
  refine ⟨?_, ?_, ?_⟩
  · show 0 ≤ t.1 + g - c * (optNext S inp t.2 a q false w).length
    rw [hnl]; linarith
  · show q ≤ (optNext S inp t.2 a q false w).length
    rw [hnl]
  · intro y hy
    simp only [optSys, optNext, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hk := htkC x hx
    simp only [a, hk, ↓reduceDIte]
    exact (hC.2 x hk).choose_spec _ (hin _ htkC hlen x hx)

/-- **Below the required minimum, nothing is viable:** if income does not cover `q` components,
no policy survives, whatever it declines or retires. -/
theorem opt_doomed (hc : 0 ≤ c) (hg : g < q * c) : Kern (optSys S inp N q g c) = ∅ := by
  ext s
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨C, hC, hsC⟩
  have hnone : ∀ u, (none : Option X) ∈ (optSys S inp N q g c).adm u :=
    fun u x hx => by simp at hx
  have drain : ∀ k : ℕ, ∃ u ∈ C, u.1 ≤ s.1 - k * (q * c - g) := by
    intro k
    induction k with
    | zero => exact ⟨s, hsC, by simp⟩
    | succ k ih =>
      obtain ⟨u, hu, hur⟩ := ih
      obtain ⟨a, ha⟩ := hC.2 u hu
      have hn := ha none (hnone u)
      have hq := (hC.1 hn).2.1
      refine ⟨_, hn, ?_⟩
      have : (q : ℝ) * c ≤ c * ((optSys S inp N q g c).F u a none).2.length := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hq) hc
      show u.1 + g - c * (optNext S inp u.2 a.1 a.2.1 a.2.2 none).length ≤
        s.1 - ((k + 1 : ℕ) : ℝ) * (q * c - g)
      have e : ((optSys S inp N q g c).F u a none).2 = optNext S inp u.2 a.1 a.2.1 a.2.2 none :=
        rfl
      rw [e] at this
      push_cast
      nlinarith
  have hpos : 0 < (q : ℝ) * c - g := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (s.1 / (q * c - g))
  obtain ⟨u, hu, hur⟩ := drain k
  have h0 := (hC.1 hu).1
  rw [div_lt_iff₀ hpos] at hk
  linarith

end Optional

/-! ### The agent learns what a newcomer needs

A newcomer has a type `θ` that fixes its dynamics `S θ`. The type is hidden when it arrives: its
first step is taken without knowing `θ`, then the type is revealed. -/

section Learn

variable {Θ Z A : Type*}

/-- A component with a type that is hidden until its first step. -/
def learnSys (S : Θ → Sys Z A Unit) : Sys (Z × Option Θ) A Θ where
  F s a θ := match s.2 with
    | none => ((S θ).F s.1 a (), some θ)
    | some θ' => ((S θ').F s.1 a (), some θ')
  adm _ := Set.univ
  K := {s | match s.2 with
    | none => ∀ θ, s.1 ∈ (S θ).K
    | some θ => s.1 ∈ (S θ).K}

variable {S : Θ → Sys Z A Unit}

/-- Once the type is known, the component is viable iff it is in that type's kernel. -/
theorem learn_known (hadm : ∀ θ z, () ∈ (S θ).adm z) (z : Z) (θ : Θ) :
    (z, some θ) ∈ Kern (learnSys S) ↔ z ∈ Kern (S θ) := by
  constructor
  · rintro ⟨C, ⟨hCK, hCs⟩, hzC⟩
    refine ⟨{y | (y, some θ) ∈ C}, ⟨fun y hy => hCK hy, fun y hy => ?_⟩, hzC⟩
    obtain ⟨a, ha⟩ := hCs _ hy
    exact ⟨a, fun _ _ => ha θ trivial⟩
  · intro hz
    refine ⟨{s | ∃ y ∈ Kern (S θ), s = (y, some θ)}, ⟨?_, ?_⟩, z, hz, rfl⟩
    · rintro s ⟨y, hy, rfl⟩
      exact kern_K hy
    · rintro s ⟨y, hy, rfl⟩
      obtain ⟨a, ha⟩ := kern_step (fun z => hadm θ z) hy
      exact ⟨a, fun _ _ => ⟨_, ha, rfl⟩⟩

/-- **A newcomer of unknown type is viable iff** it meets every type's constraint and one first
action, chosen without knowing the type, lands in the kernel of whichever type it turns out to be. -/
theorem learn_new (hadm : ∀ θ z, () ∈ (S θ).adm z) (z : Z) :
    (z, none) ∈ Kern (learnSys S) ↔
      (∀ θ, z ∈ (S θ).K) ∧ ∃ a, ∀ θ, (S θ).F z a () ∈ Kern (S θ) := by
  constructor
  · rintro ⟨C, ⟨hCK, hCs⟩, hzC⟩
    refine ⟨hCK hzC, ?_⟩
    obtain ⟨a, ha⟩ := hCs _ hzC
    exact ⟨a, fun θ => (learn_known hadm _ θ).1 ⟨C, ⟨hCK, hCs⟩, ha θ trivial⟩⟩
  · rintro ⟨hK, a, ha⟩
    refine ⟨{(z, none)} ∪ {s | ∃ θ, ∃ y ∈ Kern (S θ), s = (y, some θ)}, ⟨?_, ?_⟩,
      Or.inl rfl⟩
    · rintro s (rfl | ⟨θ, y, hy, rfl⟩)
      · exact hK
      · exact kern_K hy
    · rintro s (rfl | ⟨θ, y, hy, rfl⟩)
      · exact ⟨a, fun θ _ => Or.inr ⟨θ, _, ha θ, rfl⟩⟩
      · obtain ⟨b, hb⟩ := kern_step (fun z => hadm θ z) hy
        exact ⟨b, fun _ _ => Or.inr ⟨θ, _, hb, rfl⟩⟩

/-- The same component if the type were never revealed (or could change every step). -/
def blindSys (S : Θ → Sys Z A Unit) : Sys Z A Θ where
  F z a θ := (S θ).F z a ()
  adm _ := Set.univ
  K := {z | ∀ θ, z ∈ (S θ).K}

/-! Instance: `z' = z + θ a + 1/2` on `[-1, 1]`, `θ = ±1` (the sign of the control is unknown). -/

/-- Drift `1/2`, control with unknown sign. -/
noncomputable def signS (θ : Bool) : Sys ℝ ℝ Unit :=
  ⟨fun z a _ => z + (if θ then a else -a) + 1 / 2, fun _ => Set.univ, Set.Icc (-1) 1⟩

/-- **Learning the type keeps the newcomer viable:** from `0`, take `a = 0`, learn the sign, then
cancel the drift. -/
theorem sign_learn : ((0 : ℝ), (none : Option Bool)) ∈ Kern (learnSys signS) := by
  have hkern : ∀ θ, Set.Icc (-1 : ℝ) (1 / 2) ⊆ Kern (signS θ) := by
    intro θ
    refine fun z hz => ⟨Set.Icc (-1) (1 / 2), ⟨fun y hy => ⟨hy.1, by linarith [hy.2]⟩,
      fun y hy => ⟨if θ then -1 / 2 else 1 / 2, fun _ _ => ?_⟩⟩, hz⟩
    obtain ⟨h1, h2⟩ := hy
    cases θ <;> simp [signS] <;> constructor <;> linarith
  refine (learn_new (S := signS) (fun _ _ => Set.mem_univ _) 0).2 ⟨fun θ => by simp [signS], 0, fun θ => ?_⟩
  apply hkern
  cases θ <;> simp [signS] <;> norm_num

/-- **Never learning the type is fatal:** whatever the agent does, the environment can choose the
sign that adds at least `1/2`, so nothing is viable. -/
theorem sign_blind : Kern (blindSys signS) = ∅ := by
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨C, ⟨hCK, hCs⟩, hzC⟩
  have step : ∀ k : ℕ, ∃ y ∈ C, z + k / 2 ≤ y := by
    intro k
    induction k with
    | zero => exact ⟨z, hzC, by simp⟩
    | succ k ih =>
      obtain ⟨y, hy, hyz⟩ := ih
      obtain ⟨a, ha⟩ := hCs y hy
      refine ⟨_, ha (decide (0 ≤ a)) trivial, ?_⟩
      show z + ((k + 1 : ℕ) : ℝ) / 2 ≤ y + (if decide (0 ≤ a) then a else -a) + 1 / 2
      push_cast
      by_cases h : 0 ≤ a
      · simp [h]; linarith
      · simp [h]; linarith
  obtain ⟨y, hy, hyz⟩ := step 5
  have hz := (hCK hzC) true
  have hyK := (hCK hy) true
  simp only [signS, Set.mem_Icc] at hz hyK
  push_cast at hyz
  linarith [hz.1, hyK.2]

end Learn

end OWRV.GrowState
