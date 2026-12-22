/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Architectures.FiveOrgan.Stacking

/-!
# Closure: building each level's organs from the level below (G11)

`Stacking.tower` assumes each level implements the next. Here the next level's organs are
**built** from the current level's. Organs form a finite type `Org`. A build rule
`B : Finset Org → Finset Org` says which organs a collective of agents with organ set `O` can
realise as a whole. The tower is `lvl 0 = O₀`, `lvl (n+1) = B (lvl n)`.

The essay form ("each level's slow memory is the next level's skin",
five-organ working notes, "How the Scales Nest") is one hypothesis
on `B`: `skin ∈ B O → slow ∈ O`.

* `lvl_mono`: if `B` is monotone and the parts can rebuild what they have (`O₀ ⊆ B O₀`), organs
  are never lost going up. `survivable_up`: every world survivable at level `n` is survivable at
  every higher level.
* `stabilizes`: **with finitely many organ kinds, the organ set stops changing after at most
  `|Org|` levels.** Stacking cannot keep inventing new kinds of organ. Past that point, higher
  levels differ only in capacity (part below), not in kind.
* `full_closed`: if the bottom has every organ and `B` keeps the full set, every level has all of
  them ("five-organ parts make a five-organ whole").
* `missing_propagates`, `missing_kills_next`: under the essay rule, a level without slow memory
  yields a next level without skin, and that next level fails any world that needs a boundary.
  Failure travels **up** one level at a time. `slow_gives_skin`: the converse rule gives skin at
  every level above one that keeps slow memory.
* `level_meets_iff`, `cap_tower_ge`: with `N k` units of level `k` per unit of level `k+1`,
  capacity multiplies, `c₀ · ∏ N k`; with at least two parts per whole, capacity grows at least
  like `c₀ · 2ⁿ`.

Scope. `B`, the dependency rule and the unit counts are assumptions about the model. Whether real
cells, tissues, organisms and societies follow such a rule is untested (EMP?).
-/

namespace OWRV.StackClosure
open OWRV.Stacking Finset

section Closure
variable {Org : Type*} (B : Finset Org → Finset Org)

/-- The organ set at level `n`. -/
def lvl (O₀ : Finset Org) : ℕ → Finset Org
  | 0 => O₀
  | n + 1 => B (lvl O₀ n)

theorem lvl_succ (O₀ : Finset Org) (n : ℕ) : lvl B O₀ (n + 1) = B (lvl B O₀ n) := rfl

theorem lvl_step (hB : Monotone B) {O₀ : Finset Org} (h0 : O₀ ⊆ B O₀) :
    ∀ n, lvl B O₀ n ⊆ lvl B O₀ (n + 1)
  | 0 => h0
  | n + 1 => hB (lvl_step hB h0 n)

/-- **Organs are never lost going up.** -/
theorem lvl_mono (hB : Monotone B) {O₀ : Finset Org} (h0 : O₀ ⊆ B O₀) :
    Monotone (lvl B O₀) :=
  monotone_nat_of_le_succ (lvl_step B hB h0)

/-- **A world survivable at level `n` stays survivable at every higher level.** -/
theorem survivable_up {Dem : Type*} (serves : Org → Dem → Prop) (hB : Monotone B)
    {O₀ : Finset Org} (h0 : O₀ ⊆ B O₀) {n m : ℕ} (hnm : n ≤ m) {W : Set Dem}
    (h : Survivable serves (↑(lvl B O₀ n)) W) : Survivable serves (↑(lvl B O₀ m)) W :=
  capability_mono serves (Finset.coe_subset.mpr (lvl_mono B hB h0 hnm)) h

/-- Once two consecutive levels agree, every later level agrees. -/
theorem fixed_after (O₀ : Finset Org) {n : ℕ} (h : lvl B O₀ n = lvl B O₀ (n + 1)) :
    ∀ k, lvl B O₀ (n + k) = lvl B O₀ n
  | 0 => rfl
  | k + 1 => by
    rw [← Nat.add_assoc, lvl_succ, fixed_after O₀ h k, ← lvl_succ B O₀ n, ← h]

/-- **Stacking stops inventing organ kinds after at most `|Org|` levels.** -/
theorem stabilizes [Fintype Org] (hB : Monotone B) {O₀ : Finset Org} (h0 : O₀ ⊆ B O₀) :
    ∀ m, Fintype.card Org ≤ m → lvl B O₀ m = lvl B O₀ (Fintype.card Org) := by
  have hex : ∃ n ≤ Fintype.card Org, lvl B O₀ n = lvl B O₀ (n + 1) := by
    by_contra hne
    push Not at hne
    have grow : ∀ n, n ≤ Fintype.card Org + 1 → n ≤ (lvl B O₀ n).card := by
      intro n
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn
        have hlt : (lvl B O₀ n).card < (lvl B O₀ (n + 1)).card :=
          card_lt_card ((lvl_step B hB h0 n).ssubset_of_ne (hne n (by omega)))
        have := ih (by omega)
        omega
    have h1 := grow _ le_rfl
    have h2 := card_le_univ (lvl B O₀ (Fintype.card Org + 1))
    omega
  obtain ⟨n, hn, heq⟩ := hex
  have hfix := fixed_after B O₀ heq
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (hn.trans hm)
  obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le hn
  rw [hfix k, hk', hfix k']

/-- **Five-organ parts make a five-organ whole**, when `B` keeps the full set. -/
theorem full_closed [Fintype Org] {O₀ : Finset Org} (h0 : O₀ = univ) (hB : B univ = univ) :
    ∀ n, lvl B O₀ n = univ
  | 0 => h0
  | n + 1 => by rw [lvl_succ, full_closed h0 hB n, hB]

/-- **Essay rule: no slow memory at level `n` ⇒ no skin at level `n+1`.** -/
theorem missing_propagates {slow skin : Org} (hdep : ∀ O, skin ∈ B O → slow ∈ O)
    (O₀ : Finset Org) (n : ℕ) (h : slow ∉ lvl B O₀ n) : skin ∉ lvl B O₀ (n + 1) :=
  fun hs => h (hdep _ hs)

/-- **…and that next level fails any world that needs a boundary** (each organ meets its own
demand). -/
theorem missing_kills_next {slow skin : Org} (hdep : ∀ O, skin ∈ B O → slow ∈ O)
    (O₀ : Finset Org) (n : ℕ) (h : slow ∉ lvl B O₀ n) :
    ¬ Survivable (fun o j : Org => o = j) (↑(lvl B O₀ (n + 1))) {skin} := by
  intro hs
  obtain ⟨o, ho, rfl⟩ := hs skin rfl
  exact missing_propagates B hdep O₀ n h ho

/-- Converse rule: slow memory at level `n` gives skin at level `n+1`. -/
theorem slow_gives_skin {slow skin : Org} (hgive : ∀ O, slow ∈ O → skin ∈ B O)
    (O₀ : Finset Org) (n : ℕ) (h : slow ∈ lvl B O₀ n) : skin ∈ lvl B O₀ (n + 1) :=
  hgive _ h

end Closure

/-! ## Capacity multiplies up the tower -/

/-- Capacity of one unit at level `n`: `c₀ · ∏_{k<n} N k`. -/
noncomputable def capT (c₀ : ℝ) (N : ℕ → ℕ) (n : ℕ) : ℝ := c₀ * ∏ k ∈ range n, (N k : ℝ)

theorem capT_succ (c₀ : ℝ) (N : ℕ → ℕ) (n : ℕ) : capT c₀ N (n + 1) = N n * capT c₀ N n := by
  unfold capT; rw [prod_range_succ]; ring

/-- **A unit at level `n+1` (made of `N n` level-`n` units) meets `D` iff `D ≤ capT (n+1)`.** -/
theorem level_meets_iff (c₀ : ℝ) (N : ℕ → ℕ) (n : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    Meets (N n) (capT c₀ N n) D ↔ D ≤ capT c₀ N (n + 1) := by
  rw [meet_iff hD, capT_succ]

/-- **With at least two parts per whole, capacity at least doubles per level.** -/
theorem cap_tower_ge {c₀ : ℝ} (hc : 0 ≤ c₀) {N : ℕ → ℕ} (hN : ∀ k, 2 ≤ N k) :
    ∀ n, c₀ * 2 ^ n ≤ capT c₀ N n
  | 0 => by simp [capT]
  | n + 1 => by
    have ih := cap_tower_ge hc hN n
    have h2 : (2 : ℝ) ≤ N n := by exact_mod_cast hN n
    have hnn : 0 ≤ c₀ * 2 ^ n := by positivity
    rw [capT_succ, pow_succ]
    nlinarith

end OWRV.StackClosure
