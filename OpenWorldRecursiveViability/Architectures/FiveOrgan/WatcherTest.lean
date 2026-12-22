/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Architectures.FiveOrgan.WatcherKL

/-!
# How fast a Watcher can detect a shift: a likelihood-ratio test (G17, detection delay)

`WatcherKL` takes the detection delay `d` as given. Here the Watcher **is** a test. It sees `d`
outcomes, drawn i.i.d. from the old regime `q` (no shift) or from the new regime `p` (shift),
and raises the alarm when the log-likelihood ratio `llr = ∑ log (p/q)` reaches a threshold `L`.
All probabilities are finite sums over `Fin d → Ω`, with `p, q > 0` summing to `1`.

* `false_alarm`: with no shift, the alarm sounds with probability at most `e^{−L}`.
* `missed_detection`: after a shift, the alarm stays silent with probability at most
  `e^{L/2} · BC^d`, where `BC = ∑ √(p q)` is the Bhattacharyya coefficient.
* `bc_le_one`, `bc_lt_one`: `BC ≤ 1`, and `BC < 1` exactly when there was a shift
  (`bc_lt_one` gives the direction used). So `miss_eventually_small`: for any threshold and any
  `β > 0`, some finite `d` brings the missed-detection probability below `β`.
* `llr_mean`: after a shift the log-likelihood ratio grows by exactly `KL(p‖q)` per step on
  average (`E_p[llr] = d · KL`). This is where `d ≈ L / KL` comes from.
* `testRegret`, `test_worth_iff`, `worth_of_test`: a Watcher that runs this test once at step `d`
  and, if it misses, keeps the stale code to the horizon `T`, has expected regret
  `d·KL + β(T − d)·KL + c` (`β` = its miss probability). It beats a blind system iff
  `c < (1 − β)(T − d)·KL`; with `β ≤ e^{L/2} BC^d` this follows from
  `c < (1 − e^{L/2} BC^d)(T − d)·KL`.

Scope. A fixed-length test, decided once. A sequential test (stop at the first crossing) and
Wald's identity for its expected stopping time are not proved here. Whether a real monitor's
evidence is i.i.d. is EMP?.
-/

namespace OWRV.WatcherTest
open Finset Real OWRV.WatcherKL

set_option linter.unusedSectionVars false

variable {Ω : Type*} [Fintype Ω]

/-- Probability of a set of length-`d` outcome sequences under i.i.d. `p`. -/
noncomputable def prob (d : ℕ) (p : Ω → ℝ) (E : Finset (Fin d → Ω)) : ℝ :=
  ∑ x ∈ E, ∏ i, p (x i)

/-- The log-likelihood ratio of `d` outcomes, new regime `p` against old `q`. -/
noncomputable def llr (d : ℕ) (p q : Ω → ℝ) (x : Fin d → Ω) : ℝ := ∑ i, log (p (x i) / q (x i))

/-- The alarm set: `llr ≥ L`. -/
noncomputable def alarm (d : ℕ) (p q : Ω → ℝ) (L : ℝ) : Finset (Fin d → Ω) :=
  univ.filter fun x => L ≤ llr d p q x

/-- The miss set: `llr < L`. -/
noncomputable def miss (d : ℕ) (p q : Ω → ℝ) (L : ℝ) : Finset (Fin d → Ω) :=
  univ.filter fun x => llr d p q x < L

/-- Bhattacharyya coefficient. -/
noncomputable def bc (p q : Ω → ℝ) : ℝ := ∑ ω, √(p ω * q ω)

/-- Total mass of the product measure. -/
theorem mass (d : ℕ) (f : Ω → ℝ) : ∑ x : Fin d → Ω, ∏ i, f (x i) = (∑ ω, f ω) ^ d := by
  rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem prod_nonneg' {p : Ω → ℝ} (hp : ∀ ω, 0 < p ω) {d : ℕ} (x : Fin d → Ω) :
    0 ≤ ∏ i, p (x i) :=
  prod_nonneg fun _ _ => (hp _).le

/-- `∏ q · e^{llr} = ∏ p`. -/
theorem prod_q_exp {p q : Ω → ℝ} (hp : ∀ ω, 0 < p ω) (hq : ∀ ω, 0 < q ω) {d : ℕ}
    (x : Fin d → Ω) : (∏ i, q (x i)) * exp (llr d p q x) = ∏ i, p (x i) := by
  unfold llr
  rw [exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [exp_log (div_pos (hp _) (hq _))]
  field_simp [(hq (x i)).ne']

/-- **No shift: false alarm `≤ e^{−L}`.** -/
theorem false_alarm {p q : Ω → ℝ} (hp : ∀ ω, 0 < p ω) (hq : ∀ ω, 0 < q ω)
    (hs : ∑ ω, p ω = 1) (d : ℕ) (L : ℝ) : prob d q (alarm d p q L) ≤ exp (-L) := by
  unfold prob
  calc ∑ x ∈ alarm d p q L, ∏ i, q (x i)
      ≤ ∑ x ∈ alarm d p q L, exp (-L) * ∏ i, p (x i) := by
        refine sum_le_sum fun x hx => ?_
        have hL : L ≤ llr d p q x := (mem_filter.1 hx).2
        have h1 := prod_q_exp hp hq x
        have hq0 : 0 ≤ ∏ i, q (x i) := prod_nonneg' hq x
        have h2 : (∏ i, q (x i)) * exp L ≤ ∏ i, p (x i) := by
          rw [← h1]; exact mul_le_mul_of_nonneg_left (exp_le_exp.2 hL) hq0
        have h3 : exp (-L) * exp L = 1 := by rw [← exp_add]; simp
        nlinarith [exp_pos (-L)]
    _ ≤ ∑ x : Fin d → Ω, exp (-L) * ∏ i, p (x i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun x _ _ => mul_nonneg (exp_pos _).le (prod_nonneg' hp x)
    _ = exp (-L) := by rw [← mul_sum, mass, hs, one_pow, mul_one]

/-- One factor: `p = √(p q) · e^{log(p/q)/2}`. -/
theorem factor {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a = √(a * b) * exp (log (a / b) / 2) := by
  have he : exp (log (a / b) / 2) ^ 2 = a / b := by
    rw [← exp_nat_mul]; push_cast
    rw [show (2 : ℝ) * (log (a / b) / 2) = log (a / b) by ring, exp_log (div_pos ha hb)]
  have hs : √(a * b) ^ 2 = a * b := sq_sqrt (mul_pos ha hb).le
  have hpos : 0 ≤ √(a * b) * exp (log (a / b) / 2) :=
    mul_nonneg (sqrt_nonneg _) (exp_pos _).le
  have : a ^ 2 = (√(a * b) * exp (log (a / b) / 2)) ^ 2 := by
    rw [mul_pow, he, hs]; field_simp
  exact (pow_left_inj₀ ha.le hpos two_ne_zero).1 this

/-- `∏ p = (∏ √(p q)) · e^{llr/2}`. -/
theorem prod_p_bc {p q : Ω → ℝ} (hp : ∀ ω, 0 < p ω) (hq : ∀ ω, 0 < q ω) {d : ℕ}
    (x : Fin d → Ω) :
    ∏ i, p (x i) = (∏ i, √(p (x i) * q (x i))) * exp (llr d p q x / 2) := by
  unfold llr
  rw [sum_div, exp_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => factor (hp _) (hq _)

/-- **After a shift: missed detection `≤ e^{L/2} · BC^d`.** -/
theorem missed_detection {p q : Ω → ℝ} (hp : ∀ ω, 0 < p ω) (hq : ∀ ω, 0 < q ω)
    (d : ℕ) (L : ℝ) : prob d p (miss d p q L) ≤ exp (L / 2) * bc p q ^ d := by
  unfold prob
  have hb : ∀ x : Fin d → Ω, 0 ≤ ∏ i, √(p (x i) * q (x i)) :=
    fun x => prod_nonneg fun i _ => sqrt_nonneg _
  calc ∑ x ∈ miss d p q L, ∏ i, p (x i)
      ≤ ∑ x ∈ miss d p q L, exp (L / 2) * ∏ i, √(p (x i) * q (x i)) := by
        refine sum_le_sum fun x hx => ?_
        have hL : llr d p q x < L := (mem_filter.1 hx).2
        rw [prod_p_bc hp hq x, mul_comm (exp (L / 2))]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (hb x)
    _ ≤ ∑ x : Fin d → Ω, exp (L / 2) * ∏ i, √(p (x i) * q (x i)) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun x _ _ => mul_nonneg (exp_pos _).le (hb x)
    _ = exp (L / 2) * bc p q ^ d := by
        rw [← mul_sum, mass (f := fun ω => √(p ω * q ω))]; rfl

theorem sqrt_le_avg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a * b) ≤ (a + b) / 2 := by
  rw [show (a + b) / 2 = √(((a + b) / 2) ^ 2) from (sqrt_sq (by positivity)).symm]
  exact sqrt_le_sqrt (by nlinarith [sq_nonneg (a - b)])

theorem sqrt_lt_avg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≠ b) :
    √(a * b) < (a + b) / 2 := by
  rw [show (a + b) / 2 = √(((a + b) / 2) ^ 2) from (sqrt_sq (by positivity)).symm]
  have : 0 < (a - b) ^ 2 := by
    have : a - b ≠ 0 := sub_ne_zero.2 h
    positivity
  exact sqrt_lt_sqrt (mul_nonneg ha hb) (by nlinarith)

theorem bc_nonneg (p q : Ω → ℝ) : 0 ≤ bc p q := sum_nonneg fun _ _ => sqrt_nonneg _

/-- `BC ≤ 1`. -/
theorem bc_le_one {p q : Ω → ℝ} (hp : ∀ ω, 0 < p ω) (hq : ∀ ω, 0 < q ω)
    (hsp : ∑ ω, p ω = 1) (hsq : ∑ ω, q ω = 1) : bc p q ≤ 1 := by
  calc bc p q ≤ ∑ ω, (p ω + q ω) / 2 :=
        sum_le_sum fun ω _ => sqrt_le_avg (hp ω).le (hq ω).le
    _ = 1 := by rw [← sum_div, sum_add_distrib, hsp, hsq]; norm_num

/-- **A shift makes `BC < 1`.** -/
theorem bc_lt_one {p q : Ω → ℝ} (hp : ∀ ω, 0 < p ω) (hq : ∀ ω, 0 < q ω)
    (hsp : ∑ ω, p ω = 1) (hsq : ∑ ω, q ω = 1) (hne : p ≠ q) : bc p q < 1 := by
  obtain ⟨ω₀, hω⟩ := Function.ne_iff.1 hne
  calc bc p q < ∑ ω, (p ω + q ω) / 2 :=
        sum_lt_sum (fun ω _ => sqrt_le_avg (hp ω).le (hq ω).le)
          ⟨ω₀, mem_univ _, sqrt_lt_avg (hp ω₀).le (hq ω₀).le hω⟩
    _ = 1 := by rw [← sum_div, sum_add_distrib, hsp, hsq]; norm_num

/-- **After any shift, enough samples make a miss as rare as wanted.** -/
theorem miss_eventually_small {p q : Ω → ℝ} (hp : ∀ ω, 0 < p ω) (hq : ∀ ω, 0 < q ω)
    (hsp : ∑ ω, p ω = 1) (hsq : ∑ ω, q ω = 1) (hne : p ≠ q) (L : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∃ d, prob d p (miss d p q L) ≤ β := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (bc_nonneg p q) (bc_lt_one hp hq hsp hsq hne)
  have hpos : 0 < β / exp (L / 2) := div_pos hβ (exp_pos _)
  obtain ⟨d, hd⟩ := (ht.eventually (gt_mem_nhds hpos)).exists
  refine ⟨d, (missed_detection hp hq d L).trans ?_⟩
  rw [lt_div_iff₀ (exp_pos _)] at hd
  linarith

/-- **The log-likelihood ratio drifts by `KL` per step:** `E_p[llr] = d · KL(p‖q)`. -/
theorem llr_mean {p q : Ω → ℝ} (hsp : ∑ ω, p ω = 1) (d : ℕ) :
    ∑ x : Fin d → Ω, (∏ i, p (x i)) * llr d p q x = d * kl p q := by
  unfold llr
  simp_rw [mul_sum]
  rw [sum_comm]
  have one : ∀ j : Fin d,
      ∑ x : Fin d → Ω, (∏ i, p (x i)) * log (p (x j) / q (x j)) = kl p q := by
    intro j
    set g : Fin d → Ω → ℝ := fun i ω => if i = j then p ω * log (p ω / q ω) else p ω with hg
    have h : ∀ x : Fin d → Ω, (∏ i, p (x i)) * log (p (x j) / q (x j)) = ∏ i, g i (x i) := by
      intro x
      rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ (fun i => g i (x i)) (mem_univ j)]
      have : ∏ i ∈ univ.erase j, g i (x i) = ∏ i ∈ univ.erase j, p (x i) :=
        prod_congr rfl fun i hi => by simp [hg, (mem_erase.1 hi).1]
      rw [this]; simp [hg]; ring
    simp_rw [h]
    have hp := Finset.prod_univ_sum (t := fun _ : Fin d => (univ : Finset Ω)) (f := g)
    rw [Fintype.piFinset_univ] at hp
    rw [← hp]
    have : ∀ i, ∑ ω, g i ω = if i = j then kl p q else 1 := by
      intro i; by_cases hi : i = j
      · simp [hg, hi, kl]
      · simp [hg, hi, hsp]
    simp_rw [this]
    simp
  simp_rw [one]
  simp

/-! ## The Watcher as a test -/

/-- Expected regret of a Watcher that tests once at step `d`, misses with probability `β`, and
keeps the stale code to `T` when it misses. -/
def testRegret (β T d c k : ℝ) : ℝ := d * k + β * (T - d) * k + c

/-- **The tested Watcher beats a blind system (regret `T·KL`) iff `c < (1 − β)(T − d)·KL`.** -/
theorem test_worth_iff (β T d c k : ℝ) : testRegret β T d c k < T * k ↔ c < (1 - β) * (T - d) * k := by
  unfold testRegret; constructor <;> intro h <;> nlinarith

/-- **Worth it from the proved miss bound.** -/
theorem worth_of_test {p q : Ω → ℝ} (hp : ∀ ω, 0 < p ω) (hq : ∀ ω, 0 < q ω)
    (hsp : ∑ ω, p ω = 1) (hsq : ∑ ω, q ω = 1) {T c L : ℝ} {d : ℕ} (hT : (d : ℝ) ≤ T)
    (h : c < (1 - exp (L / 2) * bc p q ^ d) * (T - d) * kl p q) :
    testRegret (prob d p (miss d p q L)) T d c (kl p q) < T * kl p q := by
  have hk : 0 ≤ kl p q := kl_nonneg (fun ω => (hp ω).le) hq (by rw [hsp, hsq])
  rw [test_worth_iff]
  have hm := missed_detection hp hq d L
  have : 0 ≤ (T - d) * kl p q := mul_nonneg (by linarith) hk
  nlinarith

end OWRV.WatcherTest
