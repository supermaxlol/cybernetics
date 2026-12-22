/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
/-
# ViabilityUndecidable: where prediction of viability is impossible, and where it is not

A discrete system is a step map, a failure set and a start state. It is *viable* when its trajectory never
enters the failure set.

Negative half (from Mathlib's halting problem):
- for each input n there is a family of systems, indexed by program codes c, whose step is `Nat.succ` and whose
  failure test is primitive recursive in (c, k); yet "system c is viable" is not a computable predicate of c
  (`viability_undecidable`) and not even recursively enumerable (`viability_not_re`);
- failure, by contrast, is recursively enumerable (`failure_re`): it can be confirmed by running the system, but
  viability cannot be confirmed in general.

Positive half (the decidable fragments the rest of the project works in):
- viability up to a finite horizon is decidable whenever the failure test is (`horizon_decidable`);
- for a finite state space, viability forever is equivalent to viability for `card σ` steps
  (`finite_viable_iff`), and is therefore decidable (`finite_decidable`).

These are statements about the model class, not about any physical system.
-/
import Mathlib.Computability.Halting
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Function.Iterate

namespace OWRV.ViabilityUndecidable

open Nat.Partrec

/-- A discrete-time system with a failure set. -/
structure Sys (σ : Type*) where
  step : σ → σ
  fail : σ → Prop
  start : σ

/-- Viable: the trajectory never enters the failure set. -/
def Viable {σ : Type*} (S : Sys σ) : Prop := ∀ t : ℕ, ¬ S.fail (S.step^[t] S.start)

/-- Viable for the first `T` steps. -/
def ViableUpTo {σ : Type*} (S : Sys σ) (T : ℕ) : Prop := ∀ t < T, ¬ S.fail (S.step^[t] S.start)

/-! ## Negative half -/

/-- The system built from program `c` on input `n`: the state is a step counter, and failure at time `k`
means the program has halted within `k` steps. -/
def haltSys (n : ℕ) (c : Code) : Sys ℕ where
  step := Nat.succ
  fail := fun k => (Code.evaln k c n).isSome = true
  start := 0

theorem haltSys_iterate (n : ℕ) (c : Code) (t : ℕ) : (haltSys n c).step^[t] (haltSys n c).start = t := by
  show Nat.succ^[t] 0 = t
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih]

/-- The failure test of the family is primitive recursive, jointly in the code and the time. -/
theorem haltSys_fail_primrec (n : ℕ) :
    Primrec fun p : Code × ℕ => (Code.evaln p.2 p.1 n).isSome :=
  Primrec.option_isSome.comp
    (Code.primrec_evaln.comp ((Primrec.snd.pair Primrec.fst).pair (Primrec.const n)))

/-- System `c` is viable exactly when program `c` does not halt on `n`. -/
theorem haltSys_viable_iff (n : ℕ) (c : Code) : Viable (haltSys n c) ↔ ¬ (Code.eval c n).Dom := by
  unfold Viable
  simp only [haltSys_iterate]
  constructor
  · intro h hd
    obtain ⟨k, hk⟩ := Code.evaln_complete.1 (Part.get_mem hd)
    exact h k (by simp [haltSys, Option.mem_def.1 hk])
  · intro h k hk
    apply h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hk
    exact Part.dom_iff_mem.2 ⟨x, Code.evaln_complete.2 ⟨k, hx⟩⟩

/-- **No algorithm decides viability** for this family, although every member has a computable step and a
primitive-recursive failure test. -/
theorem viability_undecidable (n : ℕ) : ¬ ComputablePred fun c => Viable (haltSys n c) := by
  intro h
  apply ComputablePred.halting_problem n
  have h2 := h.not
  simp only [haltSys_viable_iff, not_not] at h2
  exact h2

/-- Viability is not even recursively enumerable: no procedure confirms viability of every viable member. -/
theorem viability_not_re (n : ℕ) : ¬ REPred fun c => Viable (haltSys n c) := by
  intro h
  apply ComputablePred.halting_problem_not_re n
  simpa only [haltSys_viable_iff] using h

/-- Failure is recursively enumerable: it can be confirmed by running the system. -/
theorem failure_re (n : ℕ) : REPred fun c => ¬ Viable (haltSys n c) := by
  simpa only [haltSys_viable_iff, not_not] using ComputablePred.halting_problem_re n

/-! ## Positive half: decidable fragments -/

/-- Viability up to a finite horizon is decidable when failure is. -/
def horizon_decidable {σ : Type*} (S : Sys σ) [DecidablePred S.fail] (T : ℕ) :
    Decidable (ViableUpTo S T) :=
  inferInstanceAs (Decidable (∀ t < T, ¬ S.fail (S.step^[t] S.start)))

/-- On a finite state space, every visited state is already visited before time `card σ`. -/
theorem visited_early {σ : Type*} [Fintype σ] (f : σ → σ) (s : σ) :
    ∀ t : ℕ, ∃ t' < Fintype.card σ, f^[t'] s = f^[t] s := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < Fintype.card σ
    · exact ⟨t, ht, rfl⟩
    rw [not_lt] at ht
    have hc : Fintype.card σ < Fintype.card (Fin (Fintype.card σ + 1)) := by simp
    obtain ⟨a, b, hab, he⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card σ + 1) => f^[(i : ℕ)] s) hc
    -- order the colliding pair as i < j ≤ card σ ≤ t
    obtain ⟨i, j, hij, hjle, heq⟩ : ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card σ ∧ f^[i] s = f^[j] s := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
      · exact ⟨a, b, h, Nat.lt_succ_iff.1 b.2, he⟩
      · exact ⟨b, a, h, Nat.lt_succ_iff.1 a.2, he.symm⟩
    have hjt : j ≤ t := hjle.trans ht
    have key : f^[t] s = f^[t - j + i] s := by
      rw [show t = (t - j) + j by omega, Function.iterate_add_apply, ← heq, ← Function.iterate_add_apply]
      congr 1; omega
    obtain ⟨t', ht', he'⟩ := ih (t - j + i) (by omega)
    exact ⟨t', ht', he'.trans key.symm⟩

/-- For a finite state space, viability forever is viability for `card σ` steps. -/
theorem finite_viable_iff {σ : Type*} [Fintype σ] (S : Sys σ) :
    Viable S ↔ ViableUpTo S (Fintype.card σ) := by
  constructor
  · intro h t _; exact h t
  · intro h t
    obtain ⟨t', ht', he⟩ := visited_early S.step S.start t
    rw [← he]; exact h t' ht'

/-- Hence viability of a finite-state system with decidable failure is decidable. -/
def finite_decidable {σ : Type*} [Fintype σ] (S : Sys σ) [DecidablePred S.fail] : Decidable (Viable S) :=
  haveI := horizon_decidable S (Fintype.card σ)
  decidable_of_iff _ (finite_viable_iff S).symm

end OWRV.ViabilityUndecidable
