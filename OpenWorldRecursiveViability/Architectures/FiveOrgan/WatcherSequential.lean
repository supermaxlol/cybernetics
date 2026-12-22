/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Architectures.FiveOrgan.WatcherKL

/-!
# The detection delay of a sequential Watcher: `d · KL ≤ log(1/α) + M` (G17, stretch)

`WatcherKL.worth_of_delay_bound` assumes the delay bound `d·KL ≤ L`. Here it is proved for the
sequential likelihood-ratio test. The Watcher adds `ℓ(ω) = log (p ω / q ω)` for each outcome
and raises the alarm the first time the running sum reaches `L`. It gives up after `k` steps
(horizon), so the delay counted is `min(τ, k)`: the number of steps spent on the stale code.

The expectations are written in their recursive (Bellman) form, step by step from a current
running sum `s`:
* `steps k s`: expected number of further steps before the alarm or the horizon (outcomes ~ `p`);
* `gain k s`: expected further log-likelihood ratio collected over those steps (outcomes ~ `p`);
* `alarmP k s`: probability of an alarm within `k` steps when there was no shift (outcomes ~ `q`).

Results.
* `wald`: **Wald's identity.** `gain = KL · steps`: evidence accrues at KL per step on average.
* `overshoot`: from below the threshold, `s + gain ≤ L + M`, where `M` bounds a single step's
  `ℓ`. The test stops at most one step past `L`.
* `delay_bound`: **expected delay × KL ≤ L + M**, for every horizon `k`.
* `false_alarm_seq`: **Ville's bound.** With no shift, the alarm sounds within any horizon with
  probability `≤ e^{s − L}`, so `≤ e^{−L}` from `s = 0`.
* `alpha_test`: with `L = log(1/α)`, false alarm `≤ α` and expected delay × KL `≤ log(1/α) + M`,
  i.e. `d ≈ log(1/α)/KL` up to one step's overshoot.
* `worth_of_sequential`: the Watcher running this test is worth its cost if
  `c < T·KL − log(1/α) − M` (with `d` the expected delay; regret is linear in `d`).
* `alarmP_eq`, `steps_eq`: the recursions equal the explicit sums over outcome sequences
  `Fin k → Ω` with product weights (probability of crossing `L` within `k` steps; `E[min(τ, k)]`).

Scope. Outcomes are i.i.d. from a finite alphabet with `p, q > 0`. Whether a real monitor's
evidence is i.i.d. is EMP?.
-/

namespace OWRV.WatcherSequential
open Finset Real OWRV.WatcherKL

variable {Ω : Type*} [Fintype Ω]

/-- One step's evidence `log (p/q)`. -/
noncomputable def ell (p q : Ω → ℝ) (ω : Ω) : ℝ := log (p ω / q ω)

/-- Expected further steps before the alarm or the horizon, from running sum `s`. -/
noncomputable def steps (p q : Ω → ℝ) (L : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, s => if L ≤ s then 0 else 1 + ∑ ω, p ω * steps p q L k (s + ell p q ω)

/-- Expected further evidence collected before the alarm or the horizon. -/
noncomputable def gain (p q : Ω → ℝ) (L : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, s => if L ≤ s then 0 else ∑ ω, p ω * (ell p q ω + gain p q L k (s + ell p q ω))

/-- Probability of an alarm within `k` steps when outcomes come from `q` (no shift). -/
noncomputable def alarmP (p q : Ω → ℝ) (L : ℝ) : ℕ → ℝ → ℝ
  | 0, s => if L ≤ s then 1 else 0
  | k + 1, s => if L ≤ s then 1 else ∑ ω, q ω * alarmP p q L k (s + ell p q ω)

/-- **Wald's identity:** expected evidence = KL × expected steps. -/
theorem wald (p q : Ω → ℝ) (L : ℝ) :
    ∀ k s, gain p q L k s = kl p q * steps p q L k s := by
  intro k
  induction k with
  | zero => intro s; simp [gain, steps]
  | succ k ih =>
    intro s
    simp only [gain, steps]
    split_ifs
    · simp
    · simp_rw [ih, mul_add, sum_add_distrib]
      rw [mul_one, mul_sum]
      exact congrArg₂ (· + ·) rfl (sum_congr rfl fun ω _ => by ring)

theorem gain_stop {p q : Ω → ℝ} {L s : ℝ} (k : ℕ) (h : L ≤ s) : gain p q L k s = 0 := by
  cases k <;> simp [gain, h]

/-- **Overshoot:** the stopped running sum is at most one step past `L` on average. -/
theorem overshoot {p q : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hsp : ∑ ω, p ω = 1) {L M : ℝ}
    (hM : ∀ ω, ell p q ω ≤ M) (hM0 : 0 ≤ M) :
    ∀ k s, s < L → s + gain p q L k s ≤ L + M := by
  intro k
  induction k with
  | zero => intro s hs; simp [gain]; linarith
  | succ k ih =>
    intro s hs
    simp only [gain, not_le.2 hs, ↓reduceIte]
    have each : ∀ ω, s + ell p q ω + gain p q L k (s + ell p q ω) ≤ L + M := by
      intro ω
      by_cases h : L ≤ s + ell p q ω
      · rw [gain_stop k h]; linarith [hM ω]
      · have := ih _ (not_le.1 h); linarith
    calc s + ∑ ω, p ω * (ell p q ω + gain p q L k (s + ell p q ω))
        = ∑ ω, p ω * (s + ell p q ω + gain p q L k (s + ell p q ω)) := by
          simp_rw [show ∀ ω, p ω * (s + ell p q ω + gain p q L k (s + ell p q ω)) =
            s * p ω + p ω * (ell p q ω + gain p q L k (s + ell p q ω)) from fun ω => by ring]
          rw [sum_add_distrib, ← mul_sum, hsp, mul_one]
      _ ≤ ∑ ω, p ω * (L + M) := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (each ω) (hp ω)
      _ = L + M := by rw [← sum_mul, hsp, one_mul]

/-- **The detection-delay bound:** expected delay × KL ≤ L + M, at every horizon. -/
theorem delay_bound {p q : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hsp : ∑ ω, p ω = 1) {L M : ℝ}
    (hL : 0 < L) (hM : ∀ ω, ell p q ω ≤ M) (hM0 : 0 ≤ M) (k : ℕ) :
    steps p q L k 0 * kl p q ≤ L + M := by
  have h := overshoot hp hsp hM hM0 k 0 hL
  rw [wald] at h
  linarith

/-- **Ville's bound:** with no shift, alarm within any horizon `≤ e^{s − L}`. -/
theorem false_alarm_seq {p q : Ω → ℝ} (hp : ∀ ω, 0 < p ω) (hq : ∀ ω, 0 < q ω)
    (hsp : ∑ ω, p ω = 1) (L : ℝ) : ∀ k s, alarmP p q L k s ≤ exp (s - L) := by
  intro k
  induction k with
  | zero =>
    intro s; simp only [alarmP]
    split_ifs with h
    · exact one_le_exp (by linarith)
    · exact (exp_pos _).le
  | succ k ih =>
    intro s; simp only [alarmP]
    split_ifs with h
    · exact one_le_exp (by linarith)
    · calc ∑ ω, q ω * alarmP p q L k (s + ell p q ω)
          ≤ ∑ ω, q ω * exp (s + ell p q ω - L) :=
            sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ih _) (hq ω).le
        _ = ∑ ω, exp (s - L) * p ω := by
            refine sum_congr rfl fun ω _ => ?_
            rw [show s + ell p q ω - L = (s - L) + ell p q ω by ring, exp_add, ell,
              exp_log (div_pos (hp ω) (hq ω))]
            field_simp [(hq ω).ne']
        _ = exp (s - L) := by rw [← mul_sum, hsp, mul_one]

/-- **`d ≈ log(1/α)/KL`:** with threshold `log(1/α)`, false alarm `≤ α` and
expected delay × KL `≤ log(1/α) + M`. -/
theorem alpha_test {p q : Ω → ℝ} (hp : ∀ ω, 0 < p ω) (hq : ∀ ω, 0 < q ω)
    (hsp : ∑ ω, p ω = 1) {α M : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hM : ∀ ω, ell p q ω ≤ M) (hM0 : 0 ≤ M) (k : ℕ) :
    alarmP p q (log (1 / α)) k 0 ≤ α ∧
      steps p q (log (1 / α)) k 0 * kl p q ≤ log (1 / α) + M := by
  have hL : 0 < log (1 / α) := log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hα0, hα1⟩)
  refine ⟨?_, delay_bound (fun ω => (hp ω).le) hsp hL hM hM0 k⟩
  have h := false_alarm_seq hp hq hsp (log (1 / α)) k 0
  have e : exp (0 - log (1 / α)) = α := by
    rw [zero_sub, one_div, log_inv, neg_neg, exp_log hα0]
  rwa [e] at h

/-- **Worth it from the proved delay bound:** `c < T·KL − log(1/α) − M` suffices. -/
theorem worth_of_sequential {p q : Ω → ℝ} (hp : ∀ ω, 0 < p ω) (hq : ∀ ω, 0 < q ω)
    (hsp : ∑ ω, p ω = 1) {α M T c : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hM : ∀ ω, ell p q ω ≤ M) (hM0 : 0 ≤ M) (k : ℕ)
    (h : c < T * kl p q - (log (1 / α) + M)) :
    watchCost T (steps p q (log (1 / α)) k 0) c p q < blindCost T p q :=
  worth_of_delay_bound hq (alpha_test hp hq hsp hα0 hα1 hM hM0 k).2 h

/-! ## The recursions are the explicit expectations

Over sequences `x : Fin k → Ω` with the product weights `∏ q (x i)` or `∏ p (x i)`:
* `psum s x n`: the running sum after the first `n` outcomes;
* `crossed s x`: the alarm sounds within the horizon (some `n ≤ k` with `L ≤ psum s x n`);
* `count s x`: the number of steps taken while still below `L`, i.e. `min(τ, k)`.

`alarmP_eq`: `alarmP` is the probability of `crossed` under `q`. `steps_eq`: `steps` is the
expectation of `count` under `p`. So `delay_bound` and `false_alarm_seq` are statements about
the explicit product-measure sums. -/

section Explicit
attribute [local instance] Classical.propDecidable

/-- Running sum after the first `n` outcomes. -/
noncomputable def psum (p q : Ω → ℝ) (s : ℝ) {k : ℕ} (x : Fin k → Ω) (n : ℕ) : ℝ :=
  s + ∑ i : Fin k, if (i : ℕ) < n then ell p q (x i) else 0

/-- The alarm sounds within the horizon. -/
def crossed (p q : Ω → ℝ) (L s : ℝ) {k : ℕ} (x : Fin k → Ω) : Prop :=
  ∃ n ≤ k, L ≤ psum p q s x n

/-- Steps taken while still below the threshold: `min(τ, k)`. -/
noncomputable def count (p q : Ω → ℝ) (L s : ℝ) {k : ℕ} (x : Fin k → Ω) : ℝ :=
  ∑ n : Fin k, if ∀ m ≤ (n : ℕ), psum p q s x m < L then 1 else 0

omit [Fintype Ω] in
theorem psum_zero (p q : Ω → ℝ) (s : ℝ) {k : ℕ} (x : Fin k → Ω) : psum p q s x 0 = s := by
  simp [psum]

omit [Fintype Ω] in
theorem psum_cons_succ (p q : Ω → ℝ) (s : ℝ) {k : ℕ} (ω : Ω) (y : Fin k → Ω) (n : ℕ) :
    psum p q s (Fin.cons ω y : Fin (k + 1) → Ω) (n + 1) = psum p q (s + ell p q ω) y n := by
  simp [psum, Fin.sum_univ_succ, add_assoc]

omit [Fintype Ω] in
theorem crossed_cons {p q : Ω → ℝ} {L s : ℝ} {k : ℕ} (ω : Ω) (y : Fin k → Ω) :
    crossed p q L s (Fin.cons ω y : Fin (k + 1) → Ω) ↔
      L ≤ s ∨ crossed p q L (s + ell p q ω) y := by
  constructor
  · rintro ⟨n, hn, h⟩
    cases n with
    | zero => left; rwa [psum_zero] at h
    | succ m => right; exact ⟨m, by omega, by rwa [psum_cons_succ] at h⟩
  · rintro (h | ⟨m, hm, h⟩)
    · exact ⟨0, Nat.zero_le _, by rwa [psum_zero]⟩
    · exact ⟨m + 1, by omega, by rwa [psum_cons_succ]⟩

omit [Fintype Ω] in
theorem below_zero {p q : Ω → ℝ} {L s : ℝ} {k : ℕ} (x : Fin k → Ω) :
    (∀ m ≤ 0, psum p q s x m < L) ↔ s < L := by
  constructor
  · intro h; simpa [psum_zero] using h 0 le_rfl
  · intro h m hm
    obtain rfl : m = 0 := by omega
    rwa [psum_zero]

omit [Fintype Ω] in
theorem below_cons {p q : Ω → ℝ} {L s : ℝ} {k : ℕ} (ω : Ω) (y : Fin k → Ω) (j : ℕ) :
    (∀ m ≤ j + 1, psum p q s (Fin.cons ω y : Fin (k + 1) → Ω) m < L) ↔
      s < L ∧ ∀ m ≤ j, psum p q (s + ell p q ω) y m < L := by
  constructor
  · intro h
    refine ⟨by simpa [psum_zero] using h 0 (by omega), fun m hm => ?_⟩
    have := h (m + 1) (by omega)
    rwa [psum_cons_succ] at this
  · rintro ⟨h0, h⟩ m hm
    cases m with
    | zero => rwa [psum_zero]
    | succ m => rw [psum_cons_succ]; exact h m (by omega)

omit [Fintype Ω] in
theorem count_cons {p q : Ω → ℝ} {L s : ℝ} {k : ℕ} (ω : Ω) (y : Fin k → Ω) :
    count p q L s (Fin.cons ω y : Fin (k + 1) → Ω) =
      if L ≤ s then 0 else 1 + count p q L (s + ell p q ω) y := by
  unfold count
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, below_zero, below_cons]
  by_cases h : L ≤ s
  · have : ¬ s < L := not_lt.2 h
    simp [this, h]
  · have : s < L := not_le.1 h
    simp [this, h]

/-- Split a sum over `Fin (k+1) → Ω` into the first outcome and the rest. -/
theorem split_sum {k : ℕ} (f : (Fin (k + 1) → Ω) → ℝ) :
    ∑ x, f x = ∑ ω, ∑ y : Fin k → Ω, f (Fin.cons ω y) := by
  rw [← (Fin.consEquiv fun _ => Ω).sum_comp, Fintype.sum_prod_type]
  rfl

theorem mass_one {r : Ω → ℝ} (hs : ∑ ω, r ω = 1) : ∀ k : ℕ, ∑ y : Fin k → Ω, ∏ i, r (y i) = 1 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [split_sum]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [← mul_sum, ih, mul_one, hs]

/-- **`alarmP` is the explicit probability of an alarm under `q`.** -/
theorem alarmP_eq {p q : Ω → ℝ} (hsq : ∑ ω, q ω = 1) (L : ℝ) :
    ∀ k s, alarmP p q L k s =
      ∑ x : Fin k → Ω, (∏ i, q (x i)) * (if crossed p q L s x then 1 else 0) := by
  intro k
  induction k with
  | zero =>
    intro s
    have : crossed p q L s (fun i : Fin 0 => (Fin.elim0 i : Ω)) ↔ L ≤ s := by
      constructor
      · rintro ⟨n, hn, h⟩
        obtain rfl : n = 0 := by omega
        rwa [psum_zero] at h
      · intro h; exact ⟨0, le_rfl, by rwa [psum_zero]⟩
    simp only [alarmP, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    rw [show (default : Fin 0 → Ω) = fun i => Fin.elim0 i from Subsingleton.elim _ _]
    by_cases h : L ≤ s <;> simp [h, this]
  | succ k ih =>
    intro s
    rw [split_sum]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, crossed_cons]
    by_cases h : L ≤ s
    · simp only [alarmP, h, true_or, ↓reduceIte, mul_one]
      simp_rw [← mul_sum, mass_one hsq, mul_one, hsq]
    · simp only [alarmP, h, false_or, ↓reduceIte]
      simp_rw [ih, mul_sum, mul_assoc]

/-- **`steps` is the explicit expected delay `E_p[min(τ, k)]`.** -/
theorem steps_eq {p q : Ω → ℝ} (hsp : ∑ ω, p ω = 1) (L : ℝ) :
    ∀ k s, steps p q L k s = ∑ x : Fin k → Ω, (∏ i, p (x i)) * count p q L s x := by
  intro k
  induction k with
  | zero => intro s; simp [steps, count]
  | succ k ih =>
    intro s
    rw [split_sum]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, count_cons]
    by_cases h : L ≤ s
    · simp [steps, h]
    · simp only [steps, h, ↓reduceIte]
      have e : ∀ ω, ∑ y : Fin k → Ω, p ω * (∏ i, p (y i)) * (1 + count p q L (s + ell p q ω) y)
          = p ω + p ω * steps p q L k (s + ell p q ω) := by
        intro ω
        rw [ih]
        simp_rw [mul_add, mul_one, sum_add_distrib, mul_assoc, ← mul_sum, mass_one hsp, mul_one]
      simp_rw [e, sum_add_distrib, hsp]

end Explicit

end OWRV.WatcherSequential
