/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Variety: what a regulator needs (Ashby's law of requisite variety, finite form)

Disturbances `D`, regulator responses `R`, outcomes `O`, outcome table `f : D → R → O`. A regulator is a policy
`π : D → R`. Assume no response can by itself map two different disturbances to the same outcome
(`f · r` injective for every `r`), the standard Ashby condition.

* `requisite_variety`: `|D| ≤ |R| * |outcomes achieved by π|`. Only variety in the regulator can destroy variety in
  the outcomes: to hold the outcome set to size `m`, the regulator needs at least `|D| / m` responses.
* `perfect_needs`: to hold the outcome to a single value, the regulator needs at least as many responses as there
  are disturbances.

Statements about the model (finite sets, deterministic table).
-/

namespace OWRV.Variety
open Finset

variable {D R O : Type*} [Fintype D] [Fintype R] [DecidableEq R] [DecidableEq O]

/-- The set of outcomes the policy `π` produces. -/
def outcomes (f : D → R → O) (π : D → R) : Finset O := univ.image fun d => f d (π d)

theorem requisite_variety (f : D → R → O) (hf : ∀ r, Function.Injective fun d => f d r) (π : D → R) :
    Fintype.card D ≤ Fintype.card R * (outcomes f π).card := by
  classical
  have hinj : Set.InjOn (fun d => (π d, f d (π d))) (univ : Finset D) := by
    intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    exact hf (π a) (by simpa [h1] using h2)
  have hmap : ∀ d ∈ (univ : Finset D), (π d, f d (π d)) ∈ (univ : Finset R) ×ˢ outcomes f π := fun d _ => by
    simp [outcomes]
  have := Finset.card_le_card_of_injOn _ hmap hinj
  simpa [Finset.card_product] using this

theorem perfect_needs (f : D → R → O) (hf : ∀ r, Function.Injective fun d => f d r) (π : D → R)
    (o : O) (hπ : ∀ d, f d (π d) = o) : Fintype.card D ≤ Fintype.card R := by
  have h := requisite_variety f hf π
  have : (outcomes f π).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro a ha b hb
    simp only [outcomes, mem_image, mem_univ, true_and] at ha hb
    obtain ⟨d, rfl⟩ := ha; obtain ⟨e, rfl⟩ := hb; rw [hπ, hπ]
  calc Fintype.card D ≤ Fintype.card R * (outcomes f π).card := h
    _ ≤ Fintype.card R * 1 := Nat.mul_le_mul_left _ this
    _ = _ := mul_one _

end OWRV.Variety
