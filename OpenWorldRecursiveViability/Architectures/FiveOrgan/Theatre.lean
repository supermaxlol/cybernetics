/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Architectures.FiveOrgan.ReflexiveFive

/-!
# Theatre: an organ that is not used does nothing (G15)

Take any system `S : Sys X A W` and attach a monitor with its own state `m : M`, updated by
any rule `g x m w` that may see the world's move. The monitored system `withMon S g` has states
`X × M`, the same dynamics and admissible moves on `X`, and the same safe set.

* `theatre_reach`, `theatre_lift`: if the policy ignores the monitor, the reachable states are
  exactly those of the bare system. An unread Watcher changes no outcome.
* `full_obs_kern`: when the policy can see the whole state `x`, attaching a monitor never
  changes the viability kernel, even if the policy reads it. `monitor_cannot_save`: outside
  the bare kernel, every monitored policy is exploited.
* `partial_obs_monitor_needed`: when the policy sees only an observation of the state, a monitor
  can be necessary. In a four-state example, every observation-feedback policy without a
  monitor is exploited, and a policy that reads the monitor is safe.

So a Watcher's value comes entirely from **hidden** state. This is the general form of the
drift row of `ReflexiveFive` (no hidden drift, no Watcher needed). Whether a given real monitor
is read by the policy (for example, the mindharness check) is a question about that system.
-/

namespace OWRV.Theatre
open OWRV.RecursiveViability OWRV.ReflexiveFive

section General
variable {X A W M : Type*} (S : Sys X A W) (g : X → M → W → M)

/-- The system with a monitor attached. -/
def withMon : Sys (X × M) A W where
  F := fun xm a w => (S.F xm.1 a w, g xm.1 xm.2 w)
  adm := fun xm => S.adm xm.1
  K := {xm | xm.1 ∈ S.K}

variable {S g}

/-- **An ignored monitor reaches nothing new.** -/
theorem theatre_reach {π : X → A} {x : X} {m : M} {ym : X × M}
    (h : Reach (withMon S g) (fun xm => π xm.1) (x, m) ym) : Reach S π x ym.1 := by
  induction h with
  | base => exact Reach.base
  | step _ hw ih => exact Reach.step ih hw

/-- **…and loses nothing.** -/
theorem theatre_lift {π : X → A} {x y : X} (m : M) (h : Reach S π x y) :
    ∃ m', Reach (withMon S g) (fun xm => π xm.1) (x, m) (y, m') := by
  induction h with
  | base => exact ⟨m, Reach.base⟩
  | step _ hw ih =>
    obtain ⟨m', hm'⟩ := ih
    exact ⟨_, Reach.step (S := withMon S g) hm' hw⟩

/-- **Full observation: a monitor never changes the kernel.** -/
theorem full_obs_kern (x : X) (m : M) : (x, m) ∈ Kern (withMon S g) ↔ x ∈ Kern S := by
  constructor
  · rintro ⟨C, ⟨hK, hC⟩, hx⟩
    refine ⟨Prod.fst '' C, ⟨?_, ?_⟩, ⟨_, hx, rfl⟩⟩
    · rintro _ ⟨ym, hym, rfl⟩; exact hK hym
    · rintro _ ⟨ym, hym, rfl⟩
      obtain ⟨a, ha⟩ := hC ym hym
      exact ⟨a, fun w hw => ⟨_, ha w hw, rfl⟩⟩
  · intro hx
    refine ⟨{ym | ym.1 ∈ Kern S}, ⟨fun ym hy => (kern_inv S).1 hy, ?_⟩, hx⟩
    intro ym hy
    obtain ⟨a, ha⟩ := (kern_inv S).2 _ hy
    exact ⟨a, fun w hw => ha w hw⟩

/-- **Outside the bare kernel no monitor saves the system**, whatever policy reads it. -/
theorem monitor_cannot_save {x : X} (hx : x ∉ Kern S) (m : M) (π : X × M → A) :
    ∃ ym, Reach (withMon S g) π (x, m) ym ∧ ym.1 ∉ S.K :=
  exploited (withMon S g) (fun h => hx ((full_obs_kern x m).1 h)) π

end General

/-! ## Partial observation: a monitor can be necessary -/

/-- Observation-feedback safety: some policy that sees only `obs` keeps every reachable state
safe. -/
def ObsSafe {X A W O : Type*} (S : Sys X A W) (obs : X → O) (x : X) : Prop :=
  ∃ σ : O → A, ∀ y, Reach S (fun z => σ (obs z)) x y → y ∈ S.K

/-- Four states: the world picks a hidden bit at `start`; at `hid b` the right action is `b`. -/
inductive St
  | start | hid (b : Bool) | done | bad

open St

/-- The example: the world's move at `start` is seen once and then hidden. -/
def ex : Sys St Bool Bool where
  F := fun x a w => match x with
    | start => hid w
    | hid b => if a = b then done else bad
    | done => done
    | bad => bad
  adm := fun _ => Set.univ
  K := {x | x ≠ bad}

/-- The monitor records the world's move at `start`. -/
def rec : St → Bool → Bool → Bool
  | start, _, w => w
  | _, m, _ => m

/-- **Without a monitor, every observation-feedback policy is exploited; a monitor that the
policy reads makes it safe.** The observation is blank (`Unit`): the bit is hidden. -/
theorem partial_obs_monitor_needed :
    ¬ ObsSafe ex (fun _ => ()) start ∧
      ObsSafe (withMon ex rec) (fun xm : St × Bool => ((), xm.2)) (start, false) := by
  constructor
  · rintro ⟨σ, hσ⟩
    have h1 : Reach ex (fun z => σ ((fun _ => ()) z)) start (hid (!σ ())) :=
      Reach.step (S := ex) (w := !σ ()) Reach.base (Set.mem_univ _)
    have h2 := Reach.step (S := ex) (w := false) h1 (Set.mem_univ _)
    have := hσ _ h2
    cases h : σ () <;> simp [ex, h] at this
  · refine ⟨fun o => o.2, ?_⟩
    intro ym hy
    have key : ym = (start, false) ∨ (∃ b, ym = (hid b, b)) ∨ ym.1 = done := by
      induction hy with
      | base => exact Or.inl rfl
      | @step y w _ _ ih =>
        rcases ih with rfl | ⟨b, rfl⟩ | hd
        · exact Or.inr (Or.inl ⟨w, rfl⟩)
        · exact Or.inr (Or.inr (by simp [withMon, ex]))
        · rcases y with ⟨x, m⟩
          simp only at hd; subst hd
          exact Or.inr (Or.inr rfl)
    rcases key with rfl | ⟨b, rfl⟩ | hd
    · simp [withMon, ex]
    · simp [withMon, ex]
    · show ym.1 ≠ bad; rw [hd]; simp

end OWRV.Theatre
