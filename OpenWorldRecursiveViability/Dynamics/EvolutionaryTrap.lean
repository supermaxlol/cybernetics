/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib.Data.List.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Evolutionary traps: pressure, information and the price of finding out

An option is good or bad at each time (`v n`). The agent approaches it or not; it learns the option's
value **only when it approaches**. Approaching a bad option costs `d`; the reserve starts at `E₀` and
grows by `m` per step.

* `hot_stove` — if an agent has stopped approaching, its behaviour is the same in every world that
  differs only afterwards. It cannot notice that the option has become good.
* `escape_iff_explores` — an agent escapes every "bad until `τ`, then good" trap **iff** it keeps
  approaching forever in the world where the option is always bad.
* `no_free_escape` — with no income, every agent that escapes all such traps dies in the always-bad world.
* `lethal_first` — if one mistake is fatal and there is no income, an agent that survives the always-bad
  world never approaches, even in the world where the option is always good.
* `rate_bound` / `explore_sustainable` — with income `m`, survival caps the number of approaches by
  `(E₀ + m n)/d`; sampling every `q` steps with `d ≤ m q` and `d ≤ E₀` survives and escapes every trap
  within `q` steps.
* `blind_fails` — an agent that receives no feedback at all is wrong at every step in some world. No
  amount of pressure changes this: the statement does not mention `d`.

The exploration argument is the standard one for bandits and the hot-stove effect; the statements are
elementary. They concern this abstract option, not any animal.
-/

namespace OWRV.EvolutionaryTrap

open Finset

/-- What the agent sees each step: nothing if it avoided, the outcome if it approached. -/
abbrev Hist := List (Option Bool)

/-- The record after `n` steps (latest first). -/
def hist (σ : Hist → Bool) (v : ℕ → Bool) : ℕ → Hist
  | 0 => []
  | n + 1 => (if σ (hist σ v n) then some (v n) else none) :: hist σ v n

/-- The choice at step `n`. -/
def act (σ : Hist → Bool) (v : ℕ → Bool) (n : ℕ) : Bool := σ (hist σ v n)

lemma hist_length (σ : Hist → Bool) (v : ℕ → Bool) (n : ℕ) : (hist σ v n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [hist, ih]

/-- Worlds that agree wherever the agent approached leave the same record. -/
theorem same_hist {σ : Hist → Bool} {v v' : ℕ → Bool} {n : ℕ}
    (h : ∀ k < n, act σ v k = true → v' k = v k) : hist σ v' n = hist σ v n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have e := ih fun j hj => h j (by omega)
    simp only [hist, e]
    by_cases ha : σ (hist σ v k) = true
    · rw [h k (by omega) ha]
    · simp [ha]

/-- **Hot-stove effect.** -/
theorem hot_stove {σ : Hist → Bool} {v v' : ℕ → Bool} {τ : ℕ} (hq : ∀ k ≥ τ, act σ v k = false)
    (h : ∀ k < τ, v' k = v k) (n : ℕ) : act σ v' n = act σ v n := by
  unfold act
  rw [same_hist]
  intro k _ ha
  by_cases hk : k < τ
  · exact h k hk
  · rw [hq k (by omega)] at ha; exact absurd ha (by simp)

/-- The world that is bad until `τ` and good from then on. -/
def turns (τ n : ℕ) : Bool := decide (τ ≤ n)

/-- The world that is always bad. -/
def bad : ℕ → Bool := fun _ => false

/-- The agent escapes: whenever the option turns good it is eventually approached. -/
def Escapes (σ : Hist → Bool) : Prop := ∀ τ, ∃ n ≥ τ, act σ (turns τ) n = true

/-- **Escaping every trap is the same as never ceasing to test a bad option.** -/
theorem escape_iff_explores (σ : Hist → Bool) :
    Escapes σ ↔ ∀ N, ∃ n ≥ N, act σ bad n = true := by
  constructor
  · intro h N
    by_contra hc
    push Not at hc
    have hq : ∀ k ≥ N, act σ bad k = false := fun k hk => by simpa using hc k hk
    obtain ⟨n, hn, ha⟩ := h N
    rw [hot_stove (v' := turns N) hq (fun k hk => by simp [turns, bad]; omega) n, hq n hn] at ha
    exact absurd ha (by simp)
  · intro h τ
    by_contra hc
    push Not at hc
    have hq : ∀ k ≥ τ, act σ (turns τ) k = false := fun k hk => by simpa using hc k hk
    obtain ⟨n, hn, ha⟩ := h τ
    rw [hot_stove (v' := bad) hq (fun k hk => by simp [turns, bad]; omega) n, hq n hn] at ha
    exact absurd ha (by simp)

/-- Number of approaches in the always-bad world. -/
def cnt (σ : Hist → Bool) (n : ℕ) : ℕ := ((range n).filter fun k => act σ bad k = true).card

/-- Reserve in the always-bad world. -/
noncomputable def reserve (σ : Hist → Bool) (E₀ m d : ℝ) (n : ℕ) : ℝ := E₀ + m * n - d * cnt σ n

lemma cnt_succ (σ : Hist → Bool) (n : ℕ) :
    cnt σ (n + 1) = cnt σ n + if act σ bad n = true then 1 else 0 := by
  unfold cnt; rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · simp

lemma cnt_mono (σ : Hist → Bool) : Monotone (cnt σ) :=
  monotone_nat_of_le_succ fun n => by rw [cnt_succ]; omega

lemma cnt_unbounded {σ : Hist → Bool} (h : ∀ N, ∃ n ≥ N, act σ bad n = true) (k : ℕ) :
    ∃ n, k ≤ cnt σ n := by
  induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ j ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨p, hp, ha⟩ := h n
    refine ⟨p + 1, ?_⟩
    rw [cnt_succ, ha]
    have := cnt_mono σ hp
    simp; omega

/-- **No free escape.** Without income, escaping all traps means dying where the option stays bad. -/
theorem no_free_escape {σ : Hist → Bool} (h : Escapes σ) {E₀ d : ℝ} (hd : 0 < d) :
    ∃ n, reserve σ E₀ 0 d n < 0 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (E₀ / d)
  obtain ⟨n, hn⟩ := cnt_unbounded ((escape_iff_explores σ).mp h) k
  refine ⟨n, ?_⟩
  have h1 := (div_lt_iff₀ hd).mp hk
  have h2 : (k : ℝ) ≤ cnt σ n := by exact_mod_cast hn
  unfold reserve
  nlinarith

/-- **A fatal first mistake forbids learning.** -/
theorem lethal_first {σ : Hist → Bool} {E₀ d : ℝ} (hd : E₀ < d)
    (hs : ∀ n, 0 ≤ reserve σ E₀ 0 d n) (v : ℕ → Bool) (n : ℕ) : act σ v n = false := by
  have hq : ∀ k, act σ bad k = false := by
    intro k
    by_contra hc
    have ha : act σ bad k = true := by simpa using hc
    have h1 := hs (k + 1)
    have h2 : 1 ≤ cnt σ (k + 1) := by rw [cnt_succ, ha]; simp
    have h3 : (1 : ℝ) ≤ cnt σ (k + 1) := by exact_mod_cast h2
    unfold reserve at h1
    have h0 := hs 0
    simp only [reserve, cnt, range_zero, filter_empty, card_empty] at h0
    norm_num at h0
    nlinarith
  rw [hot_stove (v := bad) (τ := 0) (fun k _ => hq k) (fun k hk => absurd hk (by omega)) n]
  exact hq n

/-- Survival caps how often the agent may test. -/
theorem rate_bound {σ : Hist → Bool} {E₀ m d : ℝ} (hd : 0 < d) {n : ℕ}
    (hs : 0 ≤ reserve σ E₀ m d n) : (cnt σ n : ℝ) ≤ (E₀ + m * n) / d := by
  rw [le_div_iff₀ hd]; unfold reserve at hs; linarith

/-- Test the option every `q` steps. -/
def periodic (q : ℕ) (h : Hist) : Bool := decide (h.length % q = 0)

lemma act_periodic (q : ℕ) (v : ℕ → Bool) (n : ℕ) :
    act (periodic q) v n = decide (n % q = 0) := by simp [act, periodic, hist_length]

lemma cnt_periodic {q : ℕ} (hq : 0 < q) (n : ℕ) : q * cnt (periodic q) n ≤ n + (q - 1) := by
  have key : ∀ n, cnt (periodic q) n ≤ (n + (q - 1)) / q := by
    intro n
    induction n with
    | zero => simp [cnt]
    | succ k ih =>
      rw [cnt_succ, act_periodic]
      by_cases hk : k % q = 0
      · obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero hk
        have e1 : (q * j + (q - 1)) / q = j := by
          rw [Nat.mul_add_div hq, Nat.div_eq_of_lt (by omega)]; simp
        have e2 : (q * j + 1 + (q - 1)) / q = j + 1 := by
          rw [show q * j + 1 + (q - 1) = q * (j + 1) by rw [Nat.mul_add]; omega,
            Nat.mul_div_cancel_left _ hq]
        rw [e1] at ih; rw [e2]; simp; exact ih
      · simp only [hk, decide_false]
        have : (k + (q - 1)) / q ≤ (k + 1 + (q - 1)) / q := Nat.div_le_div_right (by omega)
        simpa using ih.trans this
  calc q * cnt (periodic q) n ≤ q * ((n + (q - 1)) / q) := Nat.mul_le_mul_left _ (key n)
    _ ≤ n + (q - 1) := Nat.mul_div_le _ _

/-- **Affordable exploration escapes and survives.** -/
theorem explore_sustainable {q : ℕ} (hq : 0 < q) {E₀ m d : ℝ} (hd : 0 < d) (hE : d ≤ E₀)
    (hm : d ≤ m * q) :
    (∀ n, 0 ≤ reserve (periodic q) E₀ m d n) ∧
    (∀ τ, ∃ n, τ ≤ n ∧ n < τ + q ∧ act (periodic q) (turns τ) n = true) := by
  constructor
  · intro n
    have h1 := cnt_periodic hq n
    have h2 : (q : ℝ) * cnt (periodic q) n ≤ n + q := by
      have : q * cnt (periodic q) n ≤ n + q := by omega
      exact_mod_cast this
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have h3 : d * ((q : ℝ) * cnt (periodic q) n) ≤ d * (n + q) := mul_le_mul_of_nonneg_left h2 hd.le
    have h4 : d * (n : ℝ) ≤ m * q * n := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg n)
    have h5 : (q : ℝ) * d ≤ q * E₀ := mul_le_mul_of_nonneg_left hE hq'.le
    have h6 : 0 ≤ (q : ℝ) * reserve (periodic q) E₀ m d n := by unfold reserve; nlinarith
    exact nonneg_of_mul_nonneg_right h6 hq'
  · intro τ
    refine ⟨τ + (q - 1) - (τ + (q - 1)) % q, ?_, ?_, ?_⟩
    · have := Nat.mod_lt (τ + (q - 1)) hq; omega
    · omega
    · rw [act_periodic, decide_eq_true_eq]
      exact Nat.sub_mod_eq_zero_of_mod_eq (by simp)

/-- **Pressure without information.** An agent whose record never depends on the world is wrong at every
step in some world. -/
theorem blind_fails (σ : ℕ → Bool) : ∃ v : ℕ → Bool, ∀ n, σ n ≠ v n :=
  ⟨fun n => !σ n, fun n => by simp⟩

end OWRV.EvolutionaryTrap
