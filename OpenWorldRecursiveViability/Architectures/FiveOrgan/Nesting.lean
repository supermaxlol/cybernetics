/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Architectures.FiveOrgan.StackClosure

/-!
# Nesting: cell → animal → mind → society, the five organs built from the five (G12)

A concrete instance of `StackClosure` with the five named organs and the essay's rule
("each level's slow memory is the next level's skin",
working notes, "the slow memory of one
level is the boundary of the next").

**Build rule `build`.** A collective of parts with organ set `O` has, as a whole:
* skin exactly when the parts have slow memory (their shared memory marks where the whole ends);
* each of spotlight, brake, watcher, slow memory exactly when the parts have it (coordinated
  parts realise the organ at the larger scale).

Levels: `cell = 0`, `animal = 1`, `mind = 2`, `society = 3`.

* `all_five_everywhere`: a five-organ cell gives five organs at every level.
* `build_idem`, `same_five_above`: above the first level the organ set never changes. Every
  higher level has the same kinds; only capacity grows (`capacity_grows`, `≥ c₀ · 2^level`).
* `slow_lost_forever`, `amnesiac_no_skin`: a cell line without slow memory has no skin at
  any level above, so `animal`, `mind`, `society` all fail a world that needs a boundary.
* `skin_needs_slow`, `slow_gives_skin_build`: the rule in both directions.

Scope. `build` encodes the essay hypothesis; it is not derived from biology. Which real
structure plays which organ at which level (e.g. "long-term memory is the skin of the self") is
a proposed mapping, untested (EMP?).
-/

namespace OWRV.Nesting
open OWRV.Stacking OWRV.StackClosure Finset

/-- The five organs. -/
inductive Organ
  | skin | spotlight | brake | watcher | slow
  deriving DecidableEq, Repr

open Organ

instance : Fintype Organ :=
  ⟨⟨{skin, spotlight, brake, watcher, slow}, by decide⟩, fun x => by cases x <;> decide⟩

theorem card_organ : Fintype.card Organ = 5 := by decide

/-- The essay build rule: slow memory below becomes skin above; the other four carry up. -/
def build (O : Finset Organ) : Finset Organ :=
  O.filter (· ≠ skin) ∪ (if slow ∈ O then {skin} else ∅)

theorem mem_build (O : Finset Organ) (x : Organ) :
    x ∈ build O ↔ (x ∈ O ∧ x ≠ skin) ∨ (x = skin ∧ slow ∈ O) := by
  unfold build
  split_ifs with h
  · simp [h]; tauto
  · simp [h]

theorem build_mono : Monotone build := by
  intro O O' h x
  simp only [mem_build]
  rintro (⟨hx, hne⟩ | ⟨rfl, hs⟩)
  · exact Or.inl ⟨h hx, hne⟩
  · exact Or.inr ⟨rfl, h hs⟩

theorem build_univ : build univ = univ := by decide

/-- **Your rule:** skin above needs slow memory below. -/
theorem skin_needs_slow (O : Finset Organ) (h : skin ∈ build O) : slow ∈ O := by
  rw [mem_build] at h
  rcases h with ⟨_, hne⟩ | ⟨_, hs⟩
  · exact absurd rfl hne
  · exact hs

/-- **…and conversely,** slow memory below gives skin above. -/
theorem slow_gives_skin_build (O : Finset Organ) (h : slow ∈ O) : skin ∈ build O :=
  (mem_build O skin).2 (Or.inr ⟨rfl, h⟩)

theorem slow_mem_build (O : Finset Organ) : slow ∈ build O ↔ slow ∈ O := by
  simp [mem_build]

/-- Building twice is building once. -/
theorem build_idem (O : Finset Organ) : build (build O) = build O := by
  ext x
  rw [mem_build, slow_mem_build, mem_build]
  tauto

/-! ## The four named scales -/

inductive Scale
  | cell | animal | mind | society
  deriving DecidableEq, Repr

/-- Height of a scale in the tower. -/
def Scale.level : Scale → ℕ
  | .cell => 0
  | .animal => 1
  | .mind => 2
  | .society => 3

/-- The organs at a scale, for a cell with organ set `O₀`. -/
def organsAt (O₀ : Finset Organ) (s : Scale) : Finset Organ := lvl build O₀ s.level

/-- **A five-organ cell gives a five-organ animal, mind and society.** -/
theorem all_five_everywhere (s : Scale) : organsAt univ s = univ :=
  full_closed build rfl build_univ s.level

/-- **The same five above the first level:** from level 1 up the organ set never changes. -/
theorem same_five_above (O₀ : Finset Organ) (n : ℕ) :
    lvl build O₀ (n + 1) = lvl build O₀ 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lvl_succ, ih]; exact build_idem _

/-- **Stacking cannot invent a sixth organ** (any level past five equals level five). -/
theorem no_new_kinds (O₀ : Finset Organ) (h0 : O₀ ⊆ build O₀) (m : ℕ) (hm : 5 ≤ m) :
    lvl build O₀ m = lvl build O₀ 5 :=
  stabilizes build build_mono h0 m (by rw [card_organ]; exact hm)

/-- Slow memory, once missing, is missing at every level. -/
theorem slow_lost_forever {O₀ : Finset Organ} (h : slow ∉ O₀) : ∀ n, slow ∉ lvl build O₀ n
  | 0 => h
  | n + 1 => by rw [lvl_succ, slow_mem_build]; exact slow_lost_forever h n

/-- **A cell without slow memory: no skin at any level above.** -/
theorem amnesiac_no_skin {O₀ : Finset Organ} (h : slow ∉ O₀) (n : ℕ) :
    skin ∉ lvl build O₀ (n + 1) :=
  missing_propagates build skin_needs_slow O₀ n (slow_lost_forever h n)

/-- **…so animal, mind and society all fail a world that needs a boundary.** -/
theorem amnesiac_fails (s : Scale) (hs : s ≠ .cell) :
    ¬ Survivable (fun o j : Organ => o = j) (↑(organsAt (univ.erase slow) s)) {skin} := by
  have h : slow ∉ (univ.erase slow : Finset Organ) := by simp
  cases s with
  | cell => exact absurd rfl hs
  | animal => exact missing_kills_next build skin_needs_slow _ 0 (slow_lost_forever h 0)
  | mind => exact missing_kills_next build skin_needs_slow _ 1 (slow_lost_forever h 1)
  | society => exact missing_kills_next build skin_needs_slow _ 2 (slow_lost_forever h 2)

/-- The amnesiac cell itself still has a skin: failure shows up one level higher. -/
theorem amnesiac_cell_has_skin : skin ∈ organsAt (univ.erase slow) .cell := by decide

/-- **Capacity grows with height** (at least two parts per whole). -/
theorem capacity_grows {c₀ : ℝ} (hc : 0 ≤ c₀) {N : ℕ → ℕ} (hN : ∀ k, 2 ≤ N k) (s : Scale) :
    c₀ * 2 ^ s.level ≤ capT c₀ N s.level :=
  cap_tower_ge hc hN s.level

end OWRV.Nesting
