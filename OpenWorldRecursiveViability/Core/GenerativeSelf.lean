/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Core.RecursiveViability
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Generative world–self model and predictive control

A hidden joint state `x` (world and body together) is seen only through observations. The agent keeps a
belief: the set of hidden states it has not ruled out.

* `belief_sound` / `belief_exact` — the corrected belief always contains the truth, and contains nothing
  that the actions and observations so far exclude. No inference from that record can do better.
* `imagination_grows` — dropping sensory correction can only enlarge the belief.
* `viable_iff_belief_kern` — with imperfect observation, a strategy over observations keeps the hidden
  state safe forever, whatever is true within the prior, **iff** the prior lies in the viability kernel
  of the belief system. This removes the "true state observed" assumption of `feedback_suffices`.
* `correction_needed` — a system that is viable with correction and not viable without it.
* `joint_needed` — keeping separate beliefs about world and body can destroy viability that the joint
  belief has, even when each separate belief is exact.
* `gain_opt` — with scalar Gaussian errors, the gain `P/(P+R)` is the unique minimiser of the
  posterior variance. Pure imagination (gain 0) and pure sensation (gain 1) are both strictly worse.
* `uncorrected_unbounded` / `corrected_bounded` — without correction the error variance of a
  non-contracting process exceeds every bound; with it the variance stays below `R`.
* `sim_sound` / `sim_unsound` — planning inside a simulation that over-approximates the world is safe
  in the world; a simulation that omits one real possibility can approve a fatal action.
* `selfmodel_unsound` — a wrong self-model with a perfect world model can do the same.
* `sensor_valuation_fatal` — valuing the predicted *signal* instead of the state can make every
  maximiser pick the fatal action.

Set-valued filtering, belief-space reduction and the scalar Kalman gain are standard results; nothing
here is new mathematics. "Belief", "self-model" and "valuation" are functional terms. No theorem here is
about perception in a real nervous system or about felt experience.
-/

namespace OWRV.GenerativeSelf

open OWRV.RecursiveViability

/-! ## Belief updating -/

section Belief

variable {X A W O : Type*}

/-- A partially observed system: `F` moves the hidden state, `obs` is what reaches the senses. -/
structure POSys (X A W O : Type*) where
  F : X → A → W → X
  adm : X → Set W
  K : Set X
  obs : X → O

variable (S : POSys X A W O)

/-- Prediction without correction: every state the model allows next. -/
def predict (B : Set X) (a : A) : Set X := {y | ∃ x ∈ B, ∃ w ∈ S.adm x, y = S.F x a w}

/-- Correction: discard predicted states that would not produce the observation. -/
def correct (B : Set X) (a : A) (o : O) : Set X := {y | y ∈ predict S B a ∧ S.obs y = o}

/-- Belief after a list of (action, observation) pairs, oldest first. -/
def belief (B : Set X) : List (A × O) → Set X
  | [] => B
  | (a, o) :: h => belief (correct S B a o) h

/-- `Runs x h y`: from hidden state `x` the record `h` is possible and ends in hidden state `y`. -/
def Runs : X → List (A × O) → X → Prop
  | x, [], y => x = y
  | x, (a, o) :: h, y => ∃ w ∈ S.adm x, S.obs (S.F x a w) = o ∧ Runs (S.F x a w) h y

/-- **The corrected belief is exactly the set of states the record allows.** -/
theorem belief_iff (B : Set X) (h : List (A × O)) (y : X) :
    y ∈ belief S B h ↔ ∃ x ∈ B, Runs S x h y := by
  induction h generalizing B with
  | nil => simp [belief, Runs]
  | cons p t ih =>
    obtain ⟨a, o⟩ := p
    simp only [belief, Runs, ih]
    constructor
    · rintro ⟨z, ⟨⟨x, hx, w, hw, rfl⟩, ho⟩, hr⟩
      exact ⟨x, hx, w, hw, ho, hr⟩
    · rintro ⟨x, hx, w, hw, ho, hr⟩
      exact ⟨S.F x a w, ⟨⟨x, hx, w, hw, rfl⟩, ho⟩, hr⟩

/-- The truth is never ruled out. -/
theorem belief_sound {B : Set X} {x y : X} {h : List (A × O)} (hx : x ∈ B) (hr : Runs S x h y) :
    y ∈ belief S B h := (belief_iff S B h y).mpr ⟨x, hx, hr⟩

/-- Anything left in the belief really could be the truth. -/
theorem belief_exact {B : Set X} {y : X} {h : List (A × O)} (hy : y ∈ belief S B h) :
    ∃ x ∈ B, Runs S x h y := (belief_iff S B h y).mp hy

theorem correct_sub_predict (B : Set X) (a : A) (o : O) : correct S B a o ⊆ predict S B a :=
  fun _ h => h.1

theorem predict_mono {B C : Set X} (h : B ⊆ C) (a : A) : predict S B a ⊆ predict S C a := by
  rintro y ⟨x, hx, w, hw, rfl⟩; exact ⟨x, h hx, w, hw, rfl⟩

/-- Belief with no sensory correction. -/
def imagine (B : Set X) : List (A × O) → Set X
  | [] => B
  | (a, _) :: h => imagine (predict S B a) h

theorem imagine_mono {B C : Set X} (h : B ⊆ C) (l : List (A × O)) :
    imagine S B l ⊆ imagine S C l := by
  induction l generalizing B C with
  | nil => exact h
  | cons p t ih => exact ih (predict_mono S h p.1)

/-- **Uncontrolled imagination is never sharper than corrected belief.** -/
theorem imagination_grows (B : Set X) (l : List (A × O)) : belief S B l ⊆ imagine S B l := by
  induction l generalizing B with
  | nil => exact subset_rfl
  | cons p t ih => exact (ih _).trans (imagine_mono S (correct_sub_predict S B p.1 p.2) t)

/-! ## Viability under imperfect observation -/

/-- The belief system: states are beliefs, the "world move" is the next observation. -/
def beliefSys : Sys (Set X) A O where
  F := fun B a o => correct S B a o
  adm := fun _ => Set.univ
  K := {B | B ⊆ S.K}

/-- A strategy over observations keeps the hidden state `x` safe for `n` steps. -/
def HSafe : ℕ → X → Strat A O → Prop
  | 0, x, _ => x ∈ S.K
  | n + 1, x, σ => x ∈ S.K ∧ ∀ w ∈ S.adm x,
      HSafe n (S.F x (σ []) w) (σ.after (S.obs (S.F x (σ []) w)))

/-- Safety of every hidden state in the belief is safety of the belief. -/
theorem hsafe_iff (n : ℕ) (B : Set X) (σ : Strat A O) :
    (∀ x ∈ B, HSafe S n x σ) ↔ SafeFor (beliefSys S) n B σ := by
  induction n generalizing B σ with
  | zero => exact Iff.rfl
  | succ k ih =>
    constructor
    · intro h
      refine ⟨fun x hx => (h x hx).1, fun o _ => (ih _ _).mp ?_⟩
      rintro y ⟨⟨x, hx, w, hw, rfl⟩, ho⟩
      have := (h x hx).2 w hw
      rw [ho] at this; exact this
    · rintro ⟨hK, h⟩ x hx
      refine ⟨hK hx, fun w hw => ?_⟩
      exact (ih _ _).mpr (h (S.obs (S.F x (σ []) w)) (Set.mem_univ _)) _
        ⟨⟨x, hx, w, hw, rfl⟩, rfl⟩

/-- **Recursive viability under imperfect observation.** One strategy over the observation history is
safe forever for every hidden state in the prior iff the prior is in the belief kernel. -/
theorem viable_iff_belief_kern [Nonempty A] (B : Set X) :
    (∃ σ : Strat A O, ∀ n, ∀ x ∈ B, HSafe S n x σ) ↔ B ∈ Kern (beliefSys S) := by
  rw [← recursive_iff]
  exact ⟨fun ⟨σ, h⟩ => ⟨σ, fun n => (hsafe_iff S n B σ).mp (h n)⟩,
    fun ⟨σ, h⟩ => ⟨σ, fun n => (hsafe_iff S n B σ).mpr (h n)⟩⟩

/-- A policy on beliefs is then enough: the belief is an adequate internal state. -/
theorem belief_policy_suffices [Nonempty A] :
    ∃ π : Set X → A, ∀ B ∈ Kern (beliefSys S), ∀ n, ∀ x ∈ B,
      HSafe S n x (toStrat (beliefSys S) π B) := by
  obtain ⟨π, h⟩ := feedback_suffices (beliefSys S)
  exact ⟨π, fun B hB n => (hsafe_iff S n B _).mpr (h B hB n)⟩

/-- A sharper belief is at least as viable. -/
theorem belief_kern_anti {B C : Set X} (h : B ⊆ C) (hC : C ∈ Kern (beliefSys S)) :
    B ∈ Kern (beliefSys S) := by
  refine ⟨{D | ∃ E ∈ Kern (beliefSys S), D ⊆ E}, ⟨?_, ?_⟩, C, hC, h⟩
  · rintro D ⟨E, hE, hD⟩ x hx
    exact (kern_inv (beliefSys S)).1 hE (hD hx)
  · rintro D ⟨E, hE, hD⟩
    obtain ⟨a, ha⟩ := (kern_inv (beliefSys S)).2 E hE
    refine ⟨a, fun o ho => ⟨_, ha o ho, ?_⟩⟩
    rintro y ⟨hy, hyo⟩
    exact ⟨predict_mono S hD a hy, hyo⟩

end Belief

/-! ## What removing a part does -/

/-- Chase game: the hidden state is (what the world shows, is the agent alive). The world picks the
next bit freely; the agent must have matched the current one. -/
def chase (O : Type*) (obs : Bool × Bool → O) : POSys (Bool × Bool) Bool Bool O where
  F := fun x a w => (w, x.2 && (a == x.1))
  adm := fun _ => Set.univ
  K := {x | x.2 = true}
  obs := obs

/-- **Correction is needed.** The same system, from the same known start, is viable when the state is
observed and not viable when nothing is. -/
theorem correction_needed :
    ({(true, true)} : Set (Bool × Bool)) ∈ Kern (beliefSys (chase (Bool × Bool) id)) ∧
    ({(true, true)} : Set (Bool × Bool)) ∉ Kern (beliefSys (chase Unit fun _ => ())) := by
  constructor
  · refine ⟨{B | ∃ b, B ⊆ {(b, true)}}, ⟨?_, ?_⟩, true, subset_rfl⟩
    · rintro B ⟨b, hB⟩ x hx
      have := hB hx
      rw [Set.mem_singleton_iff] at this
      subst this; rfl
    · rintro B ⟨b, hB⟩
      refine ⟨b, fun o _ => ⟨o.1, ?_⟩⟩
      rintro y ⟨⟨x, hx, w, _, rfl⟩, ho⟩
      have hxb := hB hx
      rw [Set.mem_singleton_iff] at hxb
      subst hxb
      rw [Set.mem_singleton_iff, ← ho]
      simp [chase]
  · rw [← viable_iff_belief_kern]
    rintro ⟨σ, h⟩
    have h2 := h 2 (true, true) rfl
    obtain ⟨_, h1⟩ := h2
    have hw := (h1 (!(σ [()])) (Set.mem_univ _)).2 true (Set.mem_univ _)
    have : HSafe (chase Unit fun _ => ()) 0 _ _ := hw
    simp only [HSafe, chase, Strat.after, Set.mem_ofPred_eq, List.nil_append] at this
    revert this
    cases σ [()] <;> simp

/-- Grasp game: state = (world side, body side), both `Bool`, plus alive. Acting `a = (world = body)`
is safe. Here the world never changes. -/
def grasp : POSys ((Bool × Bool) × Bool) Bool Unit Unit where
  F := fun x a _ => (x.1, x.2 && (a == (x.1.1 == x.1.2)))
  adm := fun _ => Set.univ
  K := {x | x.2 = true}
  obs := fun _ => ()

/-- The joint belief "the target is on my side, whichever side that is". -/
def together : Set ((Bool × Bool) × Bool) := {x | x.1.1 = x.1.2 ∧ x.2 = true}

/-- The same belief with world and body estimated separately (product of the two projections). -/
def apart : Set ((Bool × Bool) × Bool) :=
  {x | (∃ y ∈ together, y.1.1 = x.1.1) ∧ (∃ y ∈ together, y.1.2 = x.1.2) ∧ x.2 = true}

/-- **World and self must be inferred together.** The relation between them is viable to act on; the two
exact separate estimates are not. -/
theorem joint_needed : together ∈ Kern (beliefSys grasp) ∧ apart ∉ Kern (beliefSys grasp) := by
  constructor
  · refine ⟨{B | B ⊆ together}, ⟨?_, ?_⟩, (subset_rfl : together ⊆ together)⟩
    · intro B hB x hx; exact (hB hx).2
    · intro B hB
      refine ⟨true, fun o _ => ?_⟩
      rintro y ⟨⟨x, hx, w, _, rfl⟩, _⟩
      have := hB hx
      refine ⟨this.1, ?_⟩
      simp [grasp, this.1, this.2]
  · rw [← viable_iff_belief_kern]
    rintro ⟨σ, h⟩
    have mem : ∀ a b : Bool, ((a, b), true) ∈ apart := fun a b =>
      ⟨⟨((a, a), true), ⟨rfl, rfl⟩, rfl⟩, ⟨((b, b), true), ⟨rfl, rfl⟩, rfl⟩, rfl⟩
    have h1 : HSafe grasp 0 _ _ := (h 1 _ (mem true true)).2 () (Set.mem_univ _)
    have h2 : HSafe grasp 0 _ _ := (h 1 _ (mem true false)).2 () (Set.mem_univ _)
    simp only [HSafe, grasp, Set.mem_ofPred_eq] at h1 h2
    revert h1 h2
    cases σ [] <;> simp

/-! ## Precision weighting -/

/-- Posterior variance when a prediction with variance `P` is corrected with gain `k` by an observation
with noise variance `R` (independent errors). -/
def post (P R k : ℝ) : ℝ := (1 - k) ^ 2 * P + k ^ 2 * R

theorem post_eq {P R : ℝ} (h : P + R ≠ 0) (k : ℝ) :
    post P R k = P * R / (P + R) + (P + R) * (k - P / (P + R)) ^ 2 := by
  unfold post; field_simp; ring

/-- **The precision-weighted gain is the unique optimum.** -/
theorem gain_opt {P R : ℝ} (hP : 0 < P) (hR : 0 < R) (k : ℝ) :
    post P R (P / (P + R)) ≤ post P R k ∧
    (post P R k = post P R (P / (P + R)) → k = P / (P + R)) := by
  have hs : 0 < P + R := by linarith
  rw [post_eq hs.ne' k, post_eq hs.ne' (P / (P + R))]
  refine ⟨by nlinarith [sq_nonneg (k - P / (P + R))], fun h => ?_⟩
  have h0 : (P + R) * (k - P / (P + R)) ^ 2 = 0 := by simpa using h
  have := (mul_eq_zero.mp h0).resolve_left hs.ne'
  exact sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp this)

/-- Pure imagination and pure sensation are both strictly worse. -/
theorem extremes_worse {P R : ℝ} (hP : 0 < P) (hR : 0 < R) :
    post P R (P / (P + R)) < post P R 0 ∧ post P R (P / (P + R)) < post P R 1 := by
  have hs : 0 < P + R := by linarith
  refine ⟨lt_of_le_of_ne (gain_opt hP hR 0).1 fun h => ?_,
    lt_of_le_of_ne (gain_opt hP hR 1).1 fun h => ?_⟩
  · have := (gain_opt hP hR 0).2 h.symm
    have h2 : 0 < P / (P + R) := div_pos hP hs
    linarith
  · have := (gain_opt hP hR 1).2 h.symm
    have h2 : P / (P + R) < 1 := by rw [div_lt_one hs]; linarith
    linarith

/-- Without correction a non-contracting process accumulates variance without bound. -/
theorem uncorrected_unbounded {a Q : ℝ} {V : ℕ → ℝ} (ha : 1 ≤ a ^ 2) (hQ : 0 < Q) (h0 : 0 ≤ V 0)
    (hV : ∀ n, V (n + 1) = a ^ 2 * V n + Q) (M : ℝ) : ∃ n, M < V n := by
  have hl : ∀ n : ℕ, (n : ℝ) * Q ≤ V n := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ k ih =>
      have hk : 0 ≤ V k := le_trans (by positivity) ih
      rw [hV]; push_cast
      nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (M / Q)
  exact ⟨n, lt_of_lt_of_le ((div_lt_iff₀ hQ).mp hn) (hl n)⟩

/-- With optimal correction the variance after each observation is below the sensor noise, whatever
the dynamics. -/
theorem corrected_bounded {P R : ℝ} (hP : 0 ≤ P) (hR : 0 < R) : post P R (P / (P + R)) < R := by
  have hs : 0 < P + R := by linarith
  rw [post_eq hs.ne']
  have : P * R / (P + R) < R := by rw [div_lt_iff₀ hs]; nlinarith
  simpa using this

/-! ## Acting on simulated futures -/

section Simulation

variable {X A W : Type*}

/-- **Pessimistic simulation is safe.** If the agent's model allows at least every real successor, what
is viable in the model is viable in the world. -/
theorem sim_sound (T S : Sys X A W) (hK : T.K ⊆ S.K)
    (h : ∀ x a, ∀ w ∈ S.adm x, ∃ w' ∈ T.adm x, T.F x a w' = S.F x a w) : Kern T ⊆ Kern S := by
  rintro x ⟨C, hC, hx⟩
  refine ⟨C, ⟨hC.1.trans hK, fun y hy => ?_⟩, hx⟩
  obtain ⟨a, ha⟩ := hC.2 y hy
  refine ⟨a, fun w hw => ?_⟩
  obtain ⟨w', hw', e⟩ := h y a w hw
  rw [← e]; exact ha w' hw'

/-- A state is (alive). Action `true` is fatal exactly when the world plays `true`. -/
def trap (adm : Set Bool) : Sys Bool Bool Bool where
  F := fun x a w => x && !(a && w)
  adm := fun _ => adm
  K := {x | x = true}

/-- **Omitting one real possibility is enough.** The simulation approves an action that the world
punishes with death. -/
theorem sim_unsound : Good (trap {false}) true true ∧ ¬ Good (trap Set.univ) true true := by
  constructor
  · rintro w rfl
    exact ⟨{true}, ⟨fun x hx => hx, fun x hx => ⟨false, fun w _ => by
      rw [Set.mem_singleton_iff] at hx; subst hx; simp [trap]⟩⟩, by simp [trap]⟩
  · intro h
    have := (kern_inv _).1 (h true (Set.mem_univ _))
    simp [trap] at this

/-- Reach: state = (alive, arm is strong). Action `true` is safe only for a strong arm. `belief` is
what the self-model says about the arm. -/
def arm (selfmodel : Bool → Bool) : Sys (Bool × Bool) Bool Unit where
  F := fun x a _ => (x.1 && (!a || selfmodel x.2), x.2)
  adm := fun _ => Set.univ
  K := {x | x.1 = true}

/-- **A wrong self-model with a correct world model** approves a fatal action. -/
theorem selfmodel_unsound :
    Good (arm fun _ => true) (true, false) true ∧ ¬ Good (arm id) (true, false) true := by
  constructor
  · intro w _
    refine ⟨{x | x.1 = true}, ⟨fun x hx => hx, fun x hx => ⟨false, fun w _ => ?_⟩⟩, ?_⟩
    · simp only [Set.mem_ofPred_eq] at hx; simp [arm, hx]
    · simp [arm]
  · intro h
    have := (kern_inv _).1 (h () (Set.mem_univ _))
    simp [arm] at this

/-- **Valuing the signal instead of the state.** There are two actions, one that keeps the agent alive
and one that kills it while raising the reading it predicts. Every maximiser of the predicted reading
picks the fatal action; every maximiser of the state's value does not. -/
theorem sensor_valuation_fatal : ∃ (alive : Bool → Bool) (reading value : Bool → ℕ),
    (∀ a, alive a = true ↔ 0 < value a) ∧
    (∀ a, (∀ b, reading b ≤ reading a) → alive a = false) ∧
    (∀ a, (∀ b, value b ≤ value a) → alive a = true) := by
  refine ⟨fun a => !a, fun a => if a then 2 else 1, fun a => if a then 0 else 1, ?_, ?_, ?_⟩ <;>
    decide

end Simulation

end OWRV.GenerativeSelf
