/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Architectures.FiveOrgan.SpotlightEntropy

/-!
# What a Watcher is worth: the regime shift's KL divergence (G17)

The world has shifted from regime `q` to regime `p` (finite outcomes). A system still coded
for `q` pays the cross-entropy `∑ p·(−log q)` per step, instead of the entropy `∑ p·(−log p)`
it would pay if re-coded.

* `excess_eq_kl`: the extra cost per step is exactly `KL(p‖q) = ∑ p·log (p/q)`.
* `kl_nonneg`, `kl_eq_zero_iff`: KL is nonnegative and is zero exactly when there was no
  shift (`p = q`).
* Over a horizon `T`, a blind system pays `T·KL` above the ideal (`blind_regret`). A Watcher
  that detects the shift after `d` steps and costs `c` pays `d·KL + c` (`watcher_regret`).
* `watcher_worth_iff`: **the Watcher is worth having iff `c < (T − d)·KL`.**
* `no_shift_no_watcher`: without a shift, no Watcher of nonnegative cost is worth having. This
  is the information-theory twin of the change and drift rows of `ReflexiveFive`.
* `shift_makes_watcher_worth`: any real shift makes a Watcher with fixed `c, d` worth having on
  a long enough horizon.
* `worth_of_delay_bound`: if the detection delay obeys `d·KL ≤ L` (for example a sequential test
  with `L = log(1/α)`), then `c < T·KL − L` is enough. The delay bound is proved for the
  sequential likelihood-ratio test in `WatcherSequential` (`delay_bound`, with one step's
  overshoot `M` added to `L`).

Scope: the cost of a step is a code length (log loss). Whether a real organism's or firm's
mismatch cost is a log loss is EMP?.
-/

namespace OWRV.WatcherKL
open Finset Real OWRV.SpotlightEntropy

variable {Ω : Type*} [Fintype Ω]

/-- Cross-entropy: the per-step cost of coding `p` outcomes with the code for `q`. -/
noncomputable def crossEnt (p q : Ω → ℝ) : ℝ := ∑ i, p i * (-log (q i))

/-- Entropy. -/
noncomputable def ent (p : Ω → ℝ) : ℝ := crossEnt p p

/-- Relative entropy `KL(p‖q)`. -/
noncomputable def kl (p q : Ω → ℝ) : ℝ := ∑ i, p i * log (p i / q i)

theorem term_eq (a b : ℝ) (hb : b ≠ 0) : a * (-log b) - a * (-log a) = a * log (a / b) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [log_div ha hb]; ring

/-- **The extra cost of the stale code is exactly KL.** -/
theorem excess_eq_kl {p q : Ω → ℝ} (hq : ∀ i, 0 < q i) : crossEnt p q - ent p = kl p q := by
  unfold ent crossEnt kl
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => term_eq _ _ (hq i).ne'

theorem term_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : a - b ≤ a * log (a / b) := by
  rcases ha.eq_or_lt with h | h
  · subst h; simp; linarith
  · have := gibbs_term ha hb
    rw [log_div h.ne' hb.ne']
    linarith

/-- **KL is nonnegative** (equal total mass). -/
theorem kl_nonneg {p q : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hs : ∑ i, p i = ∑ i, q i) : 0 ≤ kl p q := by
  have := sum_le_sum fun i (_ : i ∈ univ) => term_ge (hp i) (hq i)
  rw [sum_sub_distrib, hs, sub_self] at this
  exact this

/-- **KL is zero iff there was no shift.** -/
theorem kl_eq_zero_iff {p q : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hs : ∑ i, p i = ∑ i, q i) : kl p q = 0 ↔ p = q := by
  constructor
  · intro h0
    have hsum : ∑ i, (p i * log (p i / q i) - (p i - q i)) = 0 := by
      rw [sum_sub_distrib, sum_sub_distrib, hs, ← kl, h0]; ring
    have hz := (sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.2 (term_ge (hp i) (hq i))).1 hsum
    funext i
    have hi := hz i (mem_univ i)
    rcases (hp i).eq_or_lt with h | h
    · rw [← h] at hi; simp at hi; linarith [hq i]
    · by_contra hne
      set t := q i / p i with ht
      have tpos : 0 < t := div_pos (hq i) h
      have tne : t ≠ 1 := by
        intro h1; rw [ht, div_eq_one_iff_eq h.ne'] at h1; exact hne h1.symm
      have hlt := log_lt_sub_one_of_pos tpos tne
      have hlog : log (p i / q i) = -log t := by rw [ht, ← log_inv, inv_div]
      have hqt : q i = p i * t := by rw [ht, mul_div_cancel₀ _ h.ne']
      rw [hlog, hqt] at hi
      have : 0 < p i * (t - 1 - log t) := mul_pos h (by linarith)
      nlinarith
  · rintro rfl
    unfold kl
    refine sum_eq_zero fun i _ => ?_
    rw [div_self (hq i).ne', log_one, mul_zero]

/-! ## Regret over a horizon -/

/-- Blind: keeps the old code for all `T` steps. -/
noncomputable def blindCost (T : ℝ) (p q : Ω → ℝ) : ℝ := T * crossEnt p q

/-- Watcher: old code for `d` steps, then re-coded, plus its own cost `c`. -/
noncomputable def watchCost (T d c : ℝ) (p q : Ω → ℝ) : ℝ :=
  d * crossEnt p q + (T - d) * ent p + c

/-- Ideal: coded for the new regime throughout. -/
noncomputable def idealCost (T : ℝ) (p : Ω → ℝ) : ℝ := T * ent p

theorem blind_regret {p q : Ω → ℝ} (hq : ∀ i, 0 < q i) (T : ℝ) :
    blindCost T p q - idealCost T p = T * kl p q := by
  rw [← excess_eq_kl hq]; unfold blindCost idealCost; ring

theorem watcher_regret {p q : Ω → ℝ} (hq : ∀ i, 0 < q i) (T d c : ℝ) :
    watchCost T d c p q - idealCost T p = d * kl p q + c := by
  rw [← excess_eq_kl hq]; unfold watchCost idealCost; ring

/-- **The Watcher is worth having iff `c < (T − d)·KL`.** -/
theorem watcher_worth_iff {p q : Ω → ℝ} (hq : ∀ i, 0 < q i) (T d c : ℝ) :
    watchCost T d c p q < blindCost T p q ↔ c < (T - d) * kl p q := by
  have h1 := blind_regret hq (p := p) T
  have h2 := watcher_regret hq (p := p) T d c
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **No shift, no Watcher.** -/
theorem no_shift_no_watcher {p : Ω → ℝ} (hp : ∀ i, 0 < p i) (T d : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ¬ watchCost T d c p p < blindCost T p p := by
  rw [watcher_worth_iff hp, (kl_eq_zero_iff (fun i => (hp i).le) hp rfl).2 rfl, mul_zero]
  exact not_lt.2 hc

/-- **Any real shift makes the Watcher worth it on a long enough horizon.** -/
theorem shift_makes_watcher_worth {p q : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hs : ∑ i, p i = ∑ i, q i) (hne : p ≠ q) (d c : ℝ) :
    ∃ T, watchCost T d c p q < blindCost T p q := by
  have hk : 0 < kl p q :=
    lt_of_le_of_ne (kl_nonneg hp hq hs) (fun h => hne ((kl_eq_zero_iff hp hq hs).1 h.symm))
  refine ⟨d + c / kl p q + 1, (watcher_worth_iff hq _ _ _).2 ?_⟩
  have : (d + c / kl p q + 1 - d) * kl p q = c + kl p q := by field_simp; ring
  rw [this]; linarith

/-- **Sufficient condition from a detection-delay bound** (`d·KL ≤ L` is assumed). -/
theorem worth_of_delay_bound {p q : Ω → ℝ} (hq : ∀ i, 0 < q i) {T d c L : ℝ}
    (hd : d * kl p q ≤ L) (h : c < T * kl p q - L) : watchCost T d c p q < blindCost T p q := by
  rw [watcher_worth_iff hq]; nlinarith

end OWRV.WatcherKL
