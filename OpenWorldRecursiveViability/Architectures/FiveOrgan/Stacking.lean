/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.CrossScale.CrossScale
import Mathlib.Analysis.MeanInequalities

/-!
# Stacking: agents built from agents (G10)

Three model statements about building viable agents in layers.

**1. Towers of levels.** Levels `S 0, S 1, …` (molecules, cells, tissues, …), each a `Sys` with
the same intervention labels, and maps `φ k : S k → S (k+1)` from each level to the next.
`up n` is the composite map from the bottom to level `n`.

* `tower`: if each level implements the next, the bottom implements every level above it
  (induction on `CrossScale.implements_comp`).
* `tower_viable`, `tower_ablation_kills_iff`: so staying viable, and being killed by an organ
  ablation, read the same at the bottom and at every level above.

**2. Collective capacity.** `n` units each absorb at most `c` of a demand `D`.

* `meet_iff`: the units can share out the demand exactly when `D ≤ n c`.
* `single_fails`: a demand larger than `c` cannot be met by one unit.
* `enough_units`: with `c > 0`, `⌈D / c⌉` units meet it. Together the units meet demands that
  no member can meet alone.

**3. Capability profiles.** Organs `O`, demands `j`, a relation `serves o j`. `Cap O` is the
set of demands some organ in `O` meets. A world (a set of demands) is survivable when it lies
inside `Cap O` (compare `OrganCount.viable_covers_all`).

* `survivable_iff`: survivable exactly when `W ⊆ Cap O`.
* `capability_mono`: more organs never shrink the set of survivable worlds.
* `drop_loses_iff`: removing organ `o` loses some world exactly when `o` is the only organ in
  `O` meeting some demand.

Scope. These are statements about the model. That a real organism admits maps `φ k` that commute
under every intervention, or that its parts are single-purpose, is an empirical claim (EMP?).
The library's real-system tests (banks, firms, E. coli) falsified the non-trivial predictions.
Nothing here says life is built this way, only what follows if it is.
-/

namespace OWRV.Stacking
open OWRV.CrossScale Finset

/-! ## 1. Towers -/

section Tower
variable {I : Type*} {S : ℕ → Type*} (sys : ∀ k, Sys (S k) I) (φ : ∀ k, S k → S (k + 1))

/-- The map from the bottom level to level `n`. -/
def up : ∀ n, S 0 → S n
  | 0 => id
  | n + 1 => φ n ∘ up n

theorem implements_id {X : Type*} (m : Sys X I) : Implements id m m :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- **Each level implements the next ⇒ the bottom implements every level.** -/
theorem tower (h : ∀ k, Implements (φ k) (sys k) (sys (k + 1))) :
    ∀ n, Implements (up φ n) (sys 0) (sys n)
  | 0 => implements_id (sys 0)
  | n + 1 => implements_comp (tower h n) (h n)

/-- Normal dynamics: viable at level `n` iff viable at the bottom, at every step. -/
theorem tower_viable (h : ∀ k, Implements (φ k) (sys k) (sys (k + 1))) (n : ℕ) (K : Set (S n))
    (x : S 0) (t : ℕ) :
    (sys 0).step^[t] x ∈ up φ n ⁻¹' K ↔ (sys n).step^[t] (up φ n x) ∈ K :=
  intact_transfer (tower sys φ h n) K x t

/-- **An organ ablation kills level `n` iff it kills the bottom, read through `up n`.** -/
theorem tower_ablation_kills_iff (h : ∀ k, Implements (φ k) (sys k) (sys (k + 1))) (n : ℕ)
    (i : I) (K : Set (S n)) (x : S 0) :
    (∃ t, ((sys n).abl i)^[t] (up φ n x) ∉ K) ↔ ∃ t, ((sys 0).abl i)^[t] x ∉ up φ n ⁻¹' K :=
  ablation_kills_iff (tower sys φ h n) i K x

end Tower

/-! ## 2. Collective capacity -/

/-- `n` units with per-unit capacity `c` can share out demand `D`. -/
def Meets (n : ℕ) (c D : ℝ) : Prop :=
  ∃ a : Fin n → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ c) ∧ ∑ i, a i = D

/-- **The units meet the demand exactly when `D ≤ n c`.** -/
theorem meet_iff {n : ℕ} {c D : ℝ} (hD : 0 ≤ D) : Meets n c D ↔ D ≤ n * c := by
  constructor
  · rintro ⟨a, ha, hs⟩
    rw [← hs]
    calc ∑ i, a i ≤ ∑ _i : Fin n, c := sum_le_sum fun i _ => (ha i).2
      _ = n * c := by simp
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨fun _ => 0, fun i => i.elim0, ?_⟩
      simp at h ⊢; linarith
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      refine ⟨fun _ => D / n, fun _ => ⟨div_nonneg hD hn'.le, ?_⟩, ?_⟩
      · rw [div_le_iff₀ hn']; linarith
      · simp; field_simp

/-- **One unit cannot meet a demand above its capacity.** -/
theorem single_fails {c D : ℝ} (hD : 0 ≤ D) (hc : c < D) : ¬ Meets 1 c D := by
  rw [meet_iff hD]; push_cast; linarith

/-- **`⌈D / c⌉` units are enough.** -/
theorem enough_units {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) : Meets ⌈D / c⌉₊ c D := by
  rw [meet_iff hD]
  have := Nat.le_ceil (D / c)
  rwa [div_le_iff₀ hc] at this

/-- **Emergent capacity:** a demand beyond any single unit is met by a large enough collective. -/
theorem collective_beats_single {c D : ℝ} (hc : 0 < c) (hcD : c < D) :
    ¬ Meets 1 c D ∧ ∃ n, Meets n c D :=
  ⟨single_fails (by linarith) hcD, ⟨_, enough_units hc (by linarith)⟩⟩

/-! ## 3. Capability profiles -/

section Profile
variable {Org Dem : Type*} (serves : Org → Dem → Prop)

/-- Demands that some organ in `O` meets. -/
def Cap (O : Set Org) : Set Dem := {j | ∃ o ∈ O, serves o j}

/-- A world `W` (set of demands) is survivable if every demand in it is met. -/
def Survivable (O : Set Org) (W : Set Dem) : Prop := ∀ j ∈ W, ∃ o ∈ O, serves o j

theorem survivable_iff (O : Set Org) (W : Set Dem) : Survivable serves O W ↔ W ⊆ Cap serves O :=
  Iff.rfl

/-- **More organs never shrink the survivable worlds.** -/
theorem capability_mono {O O' : Set Org} (hO : O ⊆ O') {W : Set Dem}
    (h : Survivable serves O W) : Survivable serves O' W := fun j hj =>
  let ⟨o, ho, hs⟩ := h j hj
  ⟨o, hO ho, hs⟩

/-- **Dropping an organ loses a world iff it was the sole server of some demand.** -/
theorem drop_loses_iff (O : Set Org) (o : Org) :
    (∃ W, Survivable serves O W ∧ ¬ Survivable serves (O \ {o}) W) ↔
      ∃ j, j ∈ Cap serves O ∧ ∀ o' ∈ O, serves o' j → o' = o := by
  constructor
  · rintro ⟨W, hW, hnot⟩
    simp only [Survivable, not_forall, not_exists, not_and] at hnot
    obtain ⟨j, hj, hno⟩ := hnot
    refine ⟨j, hW j hj, fun o' ho' hs => ?_⟩
    by_contra hne
    exact hno o' ⟨ho', hne⟩ hs
  · rintro ⟨j, hj, huniq⟩
    refine ⟨{j}, fun j' hj' => by rw [Set.mem_singleton_iff.mp hj']; exact hj, fun h => ?_⟩
    obtain ⟨o', ⟨ho', hne⟩, hs⟩ := h j rfl
    exact hne (huniq o' ho' hs)

end Profile

end OWRV.Stacking
