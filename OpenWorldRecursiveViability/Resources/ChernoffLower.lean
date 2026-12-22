/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.TwoStageSense

/-!
# Tight Chernoff converse: matching the optimal Chernoff exponent

`AdaptiveSense` and `TwoStageSense` proved the finite-sample lower bound `ρ^(2n) / 2` for any
policy, while `CompositeNoisy` achieved the optimal Chernoff upper-bound exponent
`C(μ, ν) = -log inf_{s ∈ (0, 1)} ∑_ω μ(ω)^(1 - s) ν(ω)^s`. The two exponents differed (`2 log(1/ρ)`
versus `C(μ, ν)`).

This module closes that exponent gap for i.i.d. observations on a finite alphabet `Ω`:

1. **Optimal Chernoff exponent (`chernoff_opt_exists`, `chernoff_min`):**
   For any two distinct positive distributions `μ ≠ ν` on finite `Ω`, the Chernoff function
   `Z(s) = ∑_ω μ(ω)^(1 - s) ν(ω)^s` attains its unique global minimum at a point `s* ∈ (0, 1)` where
   the exponentially tilted distribution `Q_{s*}(ω) = μ(ω)^(1 - s*) ν(ω)^s* / Z(s*)` satisfies
   `E_{Q_{s*}}[log (ν / μ)] = 0` (via the intermediate value theorem between `-KL(μ ‖ ν) < 0` and
   `+KL(ν ‖ μ) > 0`; global optimality follows from `1 + x ≤ exp x` with no second derivatives).

2. **Finite-sample tight Chernoff converse (`chernoff_lower_batch`, `chernoff_lower_seq`):**
   For any `n ≥ 1` and **every** randomized batch test `f : List Ω → ℝ` (`0 ≤ f h ≤ 1`) on `n`
   i.i.d. observations,
   `1/2 · exp (-√(2 n V)) · Z(s*)^n ≤ E_{μ^n}[f] + E_{ν^n}[1 - f]`,
   where `V = Var_{Q_{s*}}(log (ν / μ))`. Using `staySuffix`, the exact same lower bound holds for
   **every randomized sequential stopping rule** `stop : List Ω → ℝ` (`chernoff_lower_seq`).

3. **Asymptotic tightness (`chernoff_exponent_tight`):**
   For every `ε > 0`, for all sufficiently large `n`, every randomized test (batch or sequential)
   has total error at least `(Z(s*) · exp (-ε))^n`, matching the upper bound `Z(s*)^n` to within
   arbitrarily small `ε > 0` in the exponential rate.

Not covered: history-dependent (non-i.i.d.) observation laws in the converse (the finite-sample
`TwoStageSense.rand_sense_lower` covers history-dependent laws with the looser exponent `ρ²`).
Statements about the model.
-/

namespace OWRV.ChernoffLower

open Finset Real

variable {Ω : Type*} [Fintype Ω]

/-! ### 1. Exponentially tilted measure and optimal Chernoff parameter `s*` -/

/-- Chernoff partition function `Z(s) = ∑_ω μ(ω)^(1 - s) ν(ω)^s`. -/
noncomputable def chernZ (μ ν : Ω → ℝ) (s : ℝ) : ℝ :=
  ∑ ω, (μ ω) ^ (1 - s) * (ν ω) ^ s

/-- Log-likelihood ratio `L(ω) = log (ν ω / μ ω)`. -/
noncomputable def llr (μ ν : Ω → ℝ) (ω : Ω) : ℝ :=
  log (ν ω / μ ω)

/-- Derivative numerator `g(s) = ∑_ω μ(ω)^(1 - s) ν(ω)^s log (ν ω / μ ω)`. -/
noncomputable def chernG (μ ν : Ω → ℝ) (s : ℝ) : ℝ :=
  ∑ ω, (μ ω) ^ (1 - s) * (ν ω) ^ s * llr μ ν ω

/-- Exponentially tilted distribution `Q_s(ω) = μ(ω)^(1 - s) ν(ω)^s / Z(s)`. -/
noncomputable def tiltQ (μ ν : Ω → ℝ) (s : ℝ) (ω : Ω) : ℝ :=
  (μ ω) ^ (1 - s) * (ν ω) ^ s / chernZ μ ν s

theorem chernZ_pos [Nonempty Ω] {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω) (s : ℝ) :
    0 < chernZ μ ν s := by
  refine Finset.sum_pos (fun ω _ => mul_pos (rpow_pos_of_pos (hμ ω) _) (rpow_pos_of_pos (hν ω) _))
    Finset.univ_nonempty

theorem tiltQ_pos [Nonempty Ω] {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω)
    (s : ℝ) (ω : Ω) : 0 < tiltQ μ ν s ω :=
  div_pos (mul_pos (rpow_pos_of_pos (hμ ω) _) (rpow_pos_of_pos (hν ω) _)) (chernZ_pos hμ hν s)

theorem tiltQ_sum [Nonempty Ω] {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω) (s : ℝ) :
    ∑ ω, tiltQ μ ν s ω = 1 := by
  unfold tiltQ
  rw [← sum_div]
  exact div_self (chernZ_pos hμ hν s).ne'

/-- Exact change-of-measure identities relating `μ`, `ν`, and `Q_s`. -/
theorem mu_eq_tilt [Nonempty Ω] {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω)
    (s : ℝ) (ω : Ω) :
    μ ω = chernZ μ ν s * exp (-s * llr μ ν ω) * tiltQ μ ν s ω := by
  have hZ := (chernZ_pos hμ hν s).ne'
  have hμp := hμ ω
  have hνp := hν ω
  unfold tiltQ llr
  have hcancel : chernZ μ ν s * exp (-s * log (ν ω / μ ω)) *
      ((μ ω) ^ (1 - s) * (ν ω) ^ s / chernZ μ ν s) =
      exp (-s * log (ν ω / μ ω)) * ((μ ω) ^ (1 - s) * (ν ω) ^ s) := by field_simp
  rw [hcancel]
  rw [show -s * log (ν ω / μ ω) = log (ν ω / μ ω) * (-s) by ring, ← rpow_def_of_pos (div_pos hνp hμp)]
  rw [div_rpow hνp.le hμp.le, rpow_neg hνp.le, rpow_neg hμp.le, rpow_sub hμp, rpow_one]
  have h1 : (μ ω) ^ s ≠ 0 := (rpow_pos_of_pos hμp s).ne'
  have h2 : (ν ω) ^ s ≠ 0 := (rpow_pos_of_pos hνp s).ne'
  field_simp

theorem nu_eq_tilt [Nonempty Ω] {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω)
    (s : ℝ) (ω : Ω) :
    ν ω = chernZ μ ν s * exp ((1 - s) * llr μ ν ω) * tiltQ μ ν s ω := by
  have hZ := (chernZ_pos hμ hν s).ne'
  have hμp := hμ ω
  have hνp := hν ω
  unfold tiltQ llr
  have hcancel : chernZ μ ν s * exp ((1 - s) * log (ν ω / μ ω)) *
      ((μ ω) ^ (1 - s) * (ν ω) ^ s / chernZ μ ν s) =
      exp ((1 - s) * log (ν ω / μ ω)) * ((μ ω) ^ (1 - s) * (ν ω) ^ s) := by field_simp
  rw [hcancel]
  rw [show (1 - s) * log (ν ω / μ ω) = log (ν ω / μ ω) * (1 - s) by ring,
    ← rpow_def_of_pos (div_pos hνp hμp)]
  rw [div_rpow hνp.le hμp.le, rpow_sub hνp, rpow_one]
  have h1 : (μ ω) ^ (1 - s) ≠ 0 := (rpow_pos_of_pos hμp _).ne'
  have h2 : (ν ω) ^ s ≠ 0 := (rpow_pos_of_pos hνp s).ne'
  field_simp

/-- Gibbs' inequality: if `μ ≠ ν`, then `∑_ω μ ω * log (ν ω / μ ω) < 0`. -/
theorem gibbs_neg {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω)
    (hμ1 : ∑ ω, μ ω = 1) (hν1 : ∑ ω, ν ω = 1) (hne : μ ≠ ν) :
    ∑ ω, μ ω * llr μ ν ω < 0 := by
  have hex : ∃ ω₀, μ ω₀ ≠ ν ω₀ := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨ω₀, hω₀⟩ := hex
  have hle : ∀ ω, μ ω * llr μ ν ω ≤ ν ω - μ ω := by
    intro ω
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hν ω) (hμ ω))
    have hmul := mul_le_mul_of_nonneg_left hlog (hμ ω).le
    have hneμ := (hμ ω).ne'
    have hrhs : μ ω * (ν ω / μ ω - 1) = ν ω - μ ω := by field_simp
    rw [hrhs] at hmul
    exact hmul
  have hlt : μ ω₀ * llr μ ν ω₀ < ν ω₀ - μ ω₀ := by
    have hdiv : ν ω₀ / μ ω₀ ≠ 1 := by
      intro h1; rw [div_eq_one_iff_eq (hμ ω₀).ne'] at h1; exact hω₀ h1.symm
    have hlog := Real.log_lt_sub_one_of_pos (div_pos (hν ω₀) (hμ ω₀)) hdiv
    have hmul := mul_lt_mul_of_pos_left hlog (hμ ω₀)
    have hneμ := (hμ ω₀).ne'
    have hrhs : μ ω₀ * (ν ω₀ / μ ω₀ - 1) = ν ω₀ - μ ω₀ := by field_simp
    rw [hrhs] at hmul
    exact hmul
  have hsum : ∑ ω, μ ω * llr μ ν ω < ∑ ω, (ν ω - μ ω) :=
    Finset.sum_lt_sum (fun ω _ => hle ω) ⟨ω₀, Finset.mem_univ ω₀, hlt⟩
  rw [sum_sub_distrib, hν1, hμ1, sub_self] at hsum
  exact hsum

/-- **Global optimality of the zero-mean tilting point `s*`:**
if `E_{Q_{s*}}[llr] = 0`, then `Z(s*) ≤ Z(s)` for EVERY `s : ℝ` (via `1 + x ≤ exp x`). -/
theorem chernoff_min [Nonempty Ω] {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω)
    {s₀ : ℝ} (hzero : chernG μ ν s₀ = 0) (s : ℝ) :
    chernZ μ ν s₀ ≤ chernZ μ ν s := by
  have hZ0 := chernZ_pos hμ hν s₀
  have hterm : ∀ ω, (μ ω) ^ (1 - s) * (ν ω) ^ s =
      (μ ω) ^ (1 - s₀) * (ν ω) ^ s₀ * exp ((s - s₀) * llr μ ν ω) := by
    intro ω
    have hμp := hμ ω; have hνp := hν ω
    unfold llr
    rw [show (s - s₀) * log (ν ω / μ ω) = log (ν ω / μ ω) * (s - s₀) by ring,
      ← rpow_def_of_pos (div_pos hνp hμp), div_rpow hνp.le hμp.le]
    have h1 : (μ ω) ^ (1 - s₀) / (μ ω) ^ (s - s₀) = (μ ω) ^ (1 - s) := by
      rw [← rpow_sub hμp]; congr 1; ring
    have h2 : (ν ω) ^ s₀ * (ν ω) ^ (s - s₀) = (ν ω) ^ s := by
      rw [← rpow_add hνp]; congr 1; ring
    have hne : (μ ω) ^ (s - s₀) ≠ 0 := (rpow_pos_of_pos hμp _).ne'
    calc (μ ω) ^ (1 - s) * (ν ω) ^ s
        = ((μ ω) ^ (1 - s₀) / (μ ω) ^ (s - s₀)) * ((ν ω) ^ s₀ * (ν ω) ^ (s - s₀)) := by
          rw [h1, h2]
      _ = (μ ω) ^ (1 - s₀) * (ν ω) ^ s₀ * ((ν ω) ^ (s - s₀) / (μ ω) ^ (s - s₀)) := by
          field_simp
  have hineq : ∀ ω, (μ ω) ^ (1 - s₀) * (ν ω) ^ s₀ * (1 + (s - s₀) * llr μ ν ω) ≤
      (μ ω) ^ (1 - s) * (ν ω) ^ s := by
    intro ω
    rw [hterm ω]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (rpow_pos_of_pos (hμ ω) _).le (rpow_pos_of_pos (hν ω) _).le)
    linarith [Real.add_one_le_exp ((s - s₀) * llr μ ν ω)]
  calc chernZ μ ν s₀ = chernZ μ ν s₀ + (s - s₀) * chernG μ ν s₀ := by rw [hzero]; ring
    _ = ∑ ω, (μ ω) ^ (1 - s₀) * (ν ω) ^ s₀ * (1 + (s - s₀) * llr μ ν ω) := by
        unfold chernZ chernG
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun ω _ => by ring
    _ ≤ ∑ ω, (μ ω) ^ (1 - s) * (ν ω) ^ s := sum_le_sum fun ω _ => hineq ω

/-- **Existence of the optimal Chernoff parameter `s* ∈ (0, 1)`:**
for any two distinct positive distributions `μ ≠ ν`, there exists `s* ∈ (0, 1)` such that
`E_{Q_{s*}}[llr] = 0` and `∀ s : ℝ, Z(s*) ≤ Z(s)`. -/
theorem chernoff_opt_exists [Nonempty Ω] {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω)
    (hμ1 : ∑ ω, μ ω = 1) (hν1 : ∑ ω, ν ω = 1) (hne : μ ≠ ν) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < 1 ∧ chernG μ ν s₀ = 0 ∧
      (∑ ω, tiltQ μ ν s₀ ω * llr μ ν ω = 0) ∧ ∀ s : ℝ, chernZ μ ν s₀ ≤ chernZ μ ν s := by
  have hg0 : chernG μ ν 0 < 0 := by
    have heq : chernG μ ν 0 = ∑ ω, μ ω * llr μ ν ω := by
      unfold chernG; refine sum_congr rfl fun ω _ => by simp
    rw [heq]; exact gibbs_neg hμ hν hμ1 hν1 hne
  have hg1 : 0 < chernG μ ν 1 := by
    have hflip := gibbs_neg hν hμ hν1 hμ1 hne.symm
    have heq : chernG μ ν 1 = -(∑ ω, ν ω * llr ν μ ω) := by
      unfold chernG llr
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun ω _ => ?_
      have hinv : log (μ ω / ν ω) = -log (ν ω / μ ω) := by
        rw [← Real.log_inv, inv_div]
      simp [hinv]
    rw [heq]; linarith
  have hcont : Continuous (chernG μ ν) := by
    unfold chernG
    refine continuous_finsetSum _ fun ω _ => ?_
    have h1 : (fun s : ℝ => (μ ω) ^ (1 - s)) = fun s => exp (log (μ ω) * (1 - s)) := by
      ext s; exact rpow_def_of_pos (hμ ω) (1 - s)
    have h2 : (fun s : ℝ => (ν ω) ^ s) = fun s => exp (log (ν ω) * s) := by
      ext s; exact rpow_def_of_pos (hν ω) s
    refine Continuous.mul (Continuous.mul ?_ ?_) continuous_const
    · rw [h1]; exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    · change Continuous (fun s => (ν ω) ^ s)
      rw [h2]; exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hmem : (0 : ℝ) ∈ Set.Icc (chernG μ ν 0) (chernG μ ν 1) := ⟨hg0.le, hg1.le⟩
  obtain ⟨s₀, ⟨hs0, hs1⟩, hzero⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    hcont.continuousOn hmem
  have hs0_pos : 0 < s₀ := lt_of_le_of_ne hs0 (fun h => by subst h; linarith)
  have hs1_lt : s₀ < 1 := lt_of_le_of_ne hs1 (fun h => by subst h; linarith)
  have hmean : ∑ ω, tiltQ μ ν s₀ ω * llr μ ν ω = 0 := by
    unfold tiltQ
    have hrew : ∑ ω, (μ ω) ^ (1 - s₀) * (ν ω) ^ s₀ / chernZ μ ν s₀ * llr μ ν ω =
        chernG μ ν s₀ / chernZ μ ν s₀ := by
      unfold chernG; rw [sum_div]; refine sum_congr rfl fun ω _ => by ring
    rw [hrew, hzero, zero_div]
  exact ⟨s₀, hs0_pos, hs1_lt, hzero, hmean, chernoff_min hμ hν hzero⟩

/-! ### 2. I.i.d. recursive expectation, change of measure, and variance identity -/

/-- Recursive expectation of `F : List Ω → ℝ` over `n` i.i.d. draws from `P`. -/
noncomputable def expP (P : Ω → ℝ) : ℕ → (List Ω → ℝ) → List Ω → ℝ
  | 0, F, h => F h
  | n + 1, F, h => ∑ ω, P ω * expP P n F (ω :: h)

/-- Cumulative log-likelihood ratio along an observation sequence `h`. -/
noncomputable def sumL (μ ν : Ω → ℝ) : List Ω → ℝ
  | [] => 0
  | ω :: h => llr μ ν ω + sumL μ ν h

theorem expP_mono {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {F G : List Ω → ℝ} (hFG : ∀ h, F h ≤ G h)
    (n : ℕ) : ∀ h, expP P n F h ≤ expP P n G h := by
  induction n with
  | zero => exact hFG
  | succ n ih =>
    intro h; simp only [expP]
    exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ih _) (hP ω)

theorem expP_const {P : Ω → ℝ} (hP1 : ∑ ω, P ω = 1) (c : ℝ) (n : ℕ) :
    ∀ h, expP P n (fun _ => c) h = c := by
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h; simp only [expP, ih, ← sum_mul, hP1, one_mul]

theorem expP_add (P : Ω → ℝ) (F G : List Ω → ℝ) (n : ℕ) :
    ∀ h, expP P n (fun h' => F h' + G h') h = expP P n F h + expP P n G h := by
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h; simp only [expP, ih, mul_add, sum_add_distrib]

theorem expP_sub (P : Ω → ℝ) (F G : List Ω → ℝ) (n : ℕ) :
    ∀ h, expP P n (fun h' => F h' - G h') h = expP P n F h - expP P n G h := by
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h; simp only [expP, ih, mul_sub, sum_sub_distrib]

theorem expP_const_mul (P : Ω → ℝ) (c : ℝ) (F : List Ω → ℝ) (n : ℕ) :
    ∀ h, expP P n (fun h' => c * F h') h = c * expP P n F h := by
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h; simp only [expP, ih, mul_sum]; refine sum_congr rfl fun ω _ => by ring

/-- **Change of measure from `μ^n` to `Q_s^n`:**
`E_{μ^n}[F] = Z(s)^n · E_{Q_s^n}[exp(-s · sumL) · F]`. -/
theorem expP_mu_to_tilt [Nonempty Ω] {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω)
    (s : ℝ) (F : List Ω → ℝ) (n : ℕ) :
    ∀ h, expP μ n F h =
      chernZ μ ν s ^ n * exp (s * sumL μ ν h) *
        expP (tiltQ μ ν s) n (fun h' => exp (-s * sumL μ ν h') * F h') h := by
  induction n with
  | zero =>
    intro h
    simp only [expP, pow_zero, one_mul]
    rw [← mul_assoc, ← Real.exp_add, show s * sumL μ ν h + -s * sumL μ ν h = 0 by ring,
      Real.exp_zero, one_mul]
  | succ n ih =>
    intro h
    simp only [expP]
    have hstep : ∀ ω, μ ω * expP μ n F (ω :: h) =
        chernZ μ ν s ^ (n + 1) * exp (s * sumL μ ν h) *
          (tiltQ μ ν s ω * expP (tiltQ μ ν s) n (fun h' => exp (-s * sumL μ ν h') * F h') (ω :: h)) := by
      intro ω
      rw [ih (ω :: h), mu_eq_tilt hμ hν s ω]
      simp only [sumL]
      have hexp : exp (-s * llr μ ν ω) * exp (s * (llr μ ν ω + sumL μ ν h)) = exp (s * sumL μ ν h) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [pow_succ']
      calc chernZ μ ν s * exp (-s * llr μ ν ω) * tiltQ μ ν s ω *
            (chernZ μ ν s ^ n * exp (s * (llr μ ν ω + sumL μ ν h)) *
              expP (tiltQ μ ν s) n (fun h' => exp (-s * sumL μ ν h') * F h') (ω :: h))
          = chernZ μ ν s * chernZ μ ν s ^ n *
              (exp (-s * llr μ ν ω) * exp (s * (llr μ ν ω + sumL μ ν h))) *
              (tiltQ μ ν s ω *
                expP (tiltQ μ ν s) n (fun h' => exp (-s * sumL μ ν h') * F h') (ω :: h)) := by ring
        _ = _ := by rw [hexp]
    rw [sum_congr rfl fun ω _ => hstep ω, ← mul_sum]

/-- **Change of measure from `ν^n` to `Q_s^n`:**
`E_{ν^n}[F] = Z(s)^n · E_{Q_s^n}[exp((1 - s) · sumL) · F]`. -/
theorem expP_nu_to_tilt [Nonempty Ω] {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω)
    (s : ℝ) (F : List Ω → ℝ) (n : ℕ) :
    ∀ h, expP ν n F h =
      chernZ μ ν s ^ n * exp (-(1 - s) * sumL μ ν h) *
        expP (tiltQ μ ν s) n (fun h' => exp ((1 - s) * sumL μ ν h') * F h') h := by
  induction n with
  | zero =>
    intro h
    simp only [expP, pow_zero, one_mul]
    rw [← mul_assoc, ← Real.exp_add, show -(1 - s) * sumL μ ν h + (1 - s) * sumL μ ν h = 0 by ring,
      Real.exp_zero, one_mul]
  | succ n ih =>
    intro h
    simp only [expP]
    have hstep : ∀ ω, ν ω * expP ν n F (ω :: h) =
        chernZ μ ν s ^ (n + 1) * exp (-(1 - s) * sumL μ ν h) *
          (tiltQ μ ν s ω * expP (tiltQ μ ν s) n (fun h' => exp ((1 - s) * sumL μ ν h') * F h') (ω :: h)) := by
      intro ω
      rw [ih (ω :: h), nu_eq_tilt hμ hν s ω]
      simp only [sumL]
      have hexp : exp ((1 - s) * llr μ ν ω) * exp (-(1 - s) * (llr μ ν ω + sumL μ ν h)) =
          exp (-(1 - s) * sumL μ ν h) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [pow_succ']
      calc chernZ μ ν s * exp ((1 - s) * llr μ ν ω) * tiltQ μ ν s ω *
            (chernZ μ ν s ^ n * exp (-(1 - s) * (llr μ ν ω + sumL μ ν h)) *
              expP (tiltQ μ ν s) n (fun h' => exp ((1 - s) * sumL μ ν h') * F h') (ω :: h))
          = chernZ μ ν s * chernZ μ ν s ^ n *
              (exp ((1 - s) * llr μ ν ω) * exp (-(1 - s) * (llr μ ν ω + sumL μ ν h))) *
              (tiltQ μ ν s ω *
                expP (tiltQ μ ν s) n (fun h' => exp ((1 - s) * sumL μ ν h') * F h') (ω :: h)) := by ring
        _ = _ := by rw [hexp]
    rw [sum_congr rfl fun ω _ => hstep ω, ← mul_sum]

/-- **Variance identity under `Q_s^n`:** when `E_{Q_s}[llr] = 0`,
`E_{Q_s^n}[(sumL)^2] = (sumL h)^2 + n · Var_{Q_s}(llr)`. -/
theorem expP_sumL_sq {μ ν Q : Ω → ℝ} (hQ1 : ∑ ω, Q ω = 1)
    (hmean : ∑ ω, Q ω * llr μ ν ω = 0) (n : ℕ) :
    ∀ h, expP Q n (fun h' => (sumL μ ν h') ^ 2) h =
      (sumL μ ν h) ^ 2 + (n : ℝ) * ∑ ω, Q ω * (llr μ ν ω) ^ 2 := by
  induction n with
  | zero => intro h; simp [expP]
  | succ n ih =>
    intro h
    simp only [expP, ih, sumL]
    have hsplit : ∀ ω, Q ω * ((llr μ ν ω + sumL μ ν h) ^ 2 + (n : ℝ) * ∑ x, Q x * (llr μ ν x) ^ 2) =
        Q ω * (llr μ ν ω) ^ 2 + (2 * sumL μ ν h) * (Q ω * llr μ ν ω) +
          Q ω * ((sumL μ ν h) ^ 2 + (n : ℝ) * ∑ x, Q x * (llr μ ν x) ^ 2) := by
      intro ω; ring
    rw [sum_congr rfl fun ω _ => hsplit ω, sum_add_distrib, sum_add_distrib, ← mul_sum, hmean,
      mul_zero, add_zero, ← sum_mul, hQ1, one_mul]
    push_cast; ring

/-! ### 3. Tight Chernoff converse for batch and sequential randomized tests -/

/-- **Tight finite-sample Chernoff converse (batch tests):**
for any two distinct positive distributions `μ ≠ ν`, at the optimal Chernoff parameter `s* ∈ (0, 1)`
with variance `V = ∑_ω Q_{s*}(ω) (log(ν ω / μ ω))^2`, **every** randomized test `f : List Ω → ℝ`
(`0 ≤ f h ≤ 1`) on `n ≥ 1` i.i.d. observations satisfies
`1/2 · exp (-√(2 n V)) · Z(s*)^n ≤ E_{μ^n}[f] + E_{ν^n}[1 - f]`. -/
theorem chernoff_lower_batch [Nonempty Ω] {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω)
    (hne : μ ≠ ν)
    {s₀ : ℝ} (hs0 : 0 < s₀) (hs1 : s₀ < 1) (hmean : ∑ ω, tiltQ μ ν s₀ ω * llr μ ν ω = 0)
    {f : List Ω → ℝ} (hf : ∀ h, 0 ≤ f h ∧ f h ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    let V := ∑ ω, tiltQ μ ν s₀ ω * (llr μ ν ω) ^ 2
    (1 / 2 : ℝ) * exp (-sqrt (2 * (n : ℝ) * V)) * chernZ μ ν s₀ ^ n ≤
      expP μ n f [] + expP ν n (fun h => 1 - f h) [] := by
  intro V
  have hQpos : ∀ ω, 0 < tiltQ μ ν s₀ ω := tiltQ_pos hμ hν s₀
  have hQ1 : ∑ ω, tiltQ μ ν s₀ ω = 1 := tiltQ_sum hμ hν s₀
  have hVpos : 0 < V := by
    have hex : ∃ ω₀, μ ω₀ ≠ ν ω₀ := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨ω₀, hω₀⟩ := hex
    have hllr_ne : llr μ ν ω₀ ≠ 0 := by
      unfold llr
      intro h0
      have hdiv : ν ω₀ / μ ω₀ = 1 := by
        have := congrArg Real.exp h0
        rwa [Real.exp_log (div_pos (hν ω₀) (hμ ω₀)), Real.exp_zero] at this
      rw [div_eq_one_iff_eq (hμ ω₀).ne'] at hdiv
      exact hω₀ hdiv.symm
    have hterm_pos : 0 < tiltQ μ ν s₀ ω₀ * (llr μ ν ω₀) ^ 2 :=
      mul_pos (hQpos ω₀) (sq_pos_of_ne_zero hllr_ne)
    exact Finset.sum_pos' (fun ω _ => mul_nonneg (hQpos ω).le (sq_nonneg _))
      ⟨ω₀, Finset.mem_univ ω₀, hterm_pos⟩
  set Δ := sqrt (2 * (n : ℝ) * V) with hΔ_def
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hΔ_pos : 0 < Δ := sqrt_pos.mpr (by positivity)
  have hΔ_sq : Δ ^ 2 = 2 * (n : ℝ) * V := sq_sqrt (by positivity)
  have hpt : ∀ h : List Ω,
      exp (-Δ) * (1 - (sumL μ ν h) ^ 2 / Δ ^ 2) ≤
        exp (-s₀ * sumL μ ν h) * f h + exp ((1 - s₀) * sumL μ ν h) * (1 - f h) := by
    intro h
    obtain ⟨hf0, hf1⟩ := hf h
    have hrhs_nn : 0 ≤ exp (-s₀ * sumL μ ν h) * f h + exp ((1 - s₀) * sumL μ ν h) * (1 - f h) := by
      positivity
    rcases le_or_gt |sumL μ ν h| Δ with hband | hout
    · have hab := abs_le.mp hband
      have h1 : -Δ ≤ -s₀ * sumL μ ν h := by nlinarith
      have h2 : -Δ ≤ (1 - s₀) * sumL μ ν h := by nlinarith
      have he1 : exp (-Δ) ≤ exp (-s₀ * sumL μ ν h) := Real.exp_le_exp.mpr h1
      have he2 : exp (-Δ) ≤ exp ((1 - s₀) * sumL μ ν h) := Real.exp_le_exp.mpr h2
      have hsub : 1 - (sumL μ ν h) ^ 2 / Δ ^ 2 ≤ 1 := by
        have : 0 ≤ (sumL μ ν h) ^ 2 / Δ ^ 2 := by positivity
        linarith
      have hcomb : exp (-Δ) ≤
          exp (-s₀ * sumL μ ν h) * f h + exp ((1 - s₀) * sumL μ ν h) * (1 - f h) := by nlinarith
      nlinarith [Real.exp_pos (-Δ)]
    · have hsq : Δ ^ 2 ≤ (sumL μ ν h) ^ 2 := by
        rw [← sq_abs (sumL μ ν h)]
        nlinarith [abs_nonneg (sumL μ ν h)]
      have hge1 : 1 ≤ (sumL μ ν h) ^ 2 / Δ ^ 2 := (one_le_div (sq_pos_of_pos hΔ_pos)).mpr hsq
      have hneg : exp (-Δ) * (1 - (sumL μ ν h) ^ 2 / Δ ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-Δ)).le (by linarith)
      linarith
  have hchange : expP μ n f [] + expP ν n (fun h => 1 - f h) [] =
      chernZ μ ν s₀ ^ n * expP (tiltQ μ ν s₀) n
        (fun h => exp (-s₀ * sumL μ ν h) * f h + exp ((1 - s₀) * sumL μ ν h) * (1 - f h)) [] := by
    rw [expP_mu_to_tilt hμ hν s₀ f n [], expP_nu_to_tilt hμ hν s₀ (fun h => 1 - f h) n [],
      expP_add]
    simp [sumL]; ring
  have hQ_bound := expP_mono (fun ω => (hQpos ω).le) hpt n []
  have hQ_eval : expP (tiltQ μ ν s₀) n (fun h => exp (-Δ) * (1 - (sumL μ ν h) ^ 2 / Δ ^ 2)) [] =
      (1 / 2 : ℝ) * exp (-Δ) := by
    rw [expP_const_mul, expP_sub, expP_const hQ1]
    have hdiv_rew : (fun h => (sumL μ ν h) ^ 2 / Δ ^ 2) =
        fun h => (1 / Δ ^ 2) * (sumL μ ν h) ^ 2 := by ext h; ring
    rw [hdiv_rew, expP_const_mul, expP_sumL_sq hQ1 hmean n []]
    simp only [sumL, zero_pow (by norm_num : 2 ≠ 0), zero_add, hΔ_sq]
    have hne : (2 : ℝ) * (n : ℝ) * V ≠ 0 := by positivity
    have hcalc : (1 : ℝ) - 1 / (2 * (n : ℝ) * V) * ((n : ℝ) * V) = 1 / 2 := by
      field_simp; ring
    rw [hcalc]; ring
  rw [hchange]
  have hZn : 0 ≤ chernZ μ ν s₀ ^ n := pow_nonneg (chernZ_pos hμ hν s₀).le n
  calc (1 / 2 : ℝ) * exp (-Δ) * chernZ μ ν s₀ ^ n
      = chernZ μ ν s₀ ^ n * ((1 / 2 : ℝ) * exp (-Δ)) := by ring
    _ = chernZ μ ν s₀ ^ n *
          expP (tiltQ μ ν s₀) n (fun h => exp (-Δ) * (1 - (sumL μ ν h) ^ 2 / Δ ^ 2)) [] := by
        rw [hQ_eval]
    _ ≤ chernZ μ ν s₀ ^ n * expP (tiltQ μ ν s₀) n
          (fun h => exp (-s₀ * sumL μ ν h) * f h + exp ((1 - s₀) * sumL μ ν h) * (1 - f h)) [] :=
        mul_le_mul_of_nonneg_left hQ_bound hZn

/-! #### Bridge to randomized sequential stopping rules -/

/-- Randomized sequential firing probability under i.i.d. `μ` within `n` observations. -/
noncomputable def seqFireP (μ : Ω → ℝ) (stop : List Ω → ℝ) : ℕ → List Ω → ℝ
  | 0, h => stop h
  | n + 1, h => stop h + (1 - stop h) * ∑ ω, μ ω * seqFireP μ stop n (ω :: h)

/-- Randomized sequential non-firing probability under i.i.d. `ν` within `n` observations. -/
noncomputable def seqQuietP (ν : Ω → ℝ) (stop : List Ω → ℝ) : ℕ → List Ω → ℝ
  | 0, h => 1 - stop h
  | n + 1, h => (1 - stop h) * ∑ ω, ν ω * seqQuietP ν stop n (ω :: h)

/-- Survival probability of not firing at any prefix of `h'` of length `≥ k`. -/
noncomputable def staySuffix (stop : List Ω → ℝ) (k : ℕ) : List Ω → ℝ
  | [] => 1 - stop []
  | ω :: t => if (ω :: t).length ≤ k then 1 - stop (ω :: t) else (1 - stop (ω :: t)) * staySuffix stop k t

omit [Fintype Ω] in
theorem staySuffix_bounds {stop : List Ω → ℝ} (hstop : ∀ h, 0 ≤ stop h ∧ stop h ≤ 1) (k : ℕ) :
    ∀ h, 0 ≤ staySuffix stop k h ∧ staySuffix stop k h ≤ 1 := by
  intro h
  induction h with
  | nil => obtain ⟨h0, h1⟩ := hstop []; simp [staySuffix]; constructor <;> linarith
  | cons ω t ih =>
    obtain ⟨h0, h1⟩ := hstop (ω :: t)
    simp only [staySuffix]
    split_ifs
    · constructor <;> linarith
    · exact ⟨mul_nonneg (by linarith) ih.1, by nlinarith [ih.1, ih.2]⟩

theorem seqQuiet_eq_expP {P : Ω → ℝ} (stop : List Ω → ℝ) (n : ℕ) :
    ∀ (k : ℕ) (h : List Ω), h.length = k →
      seqQuietP P stop n h = expP P n (staySuffix stop k) h := by
  induction n with
  | zero =>
    intro k h hk
    cases h with
    | nil => simp [seqQuietP, expP, staySuffix]
    | cons ω t => simp [seqQuietP, expP, staySuffix, hk]
  | succ n ih =>
    intro k h hk
    -- Direct statement on `u` whose `k`-length tail is `h`:
    have htail : ∀ (u : List Ω), k < u.length → u.drop (u.length - k) = h →
        staySuffix stop k u = staySuffix stop (k + 1) u * (1 - stop h) := by
      intro u
      induction u with
      | nil => intro hlt; simp at hlt
      | cons a t iht =>
        intro hlt hdrop
        have hlen_cons : (a :: t).length = t.length + 1 := rfl
        have hnot1 : ¬ (a :: t).length ≤ k := by omega
        rcases eq_or_lt_of_le (show k ≤ t.length by omega) with heq | hlt'
        · have hle2 : (a :: t).length ≤ k + 1 := by omega
          have hth : t = h := by
            have : (a :: t).length - k = 1 := by omega
            rw [this] at hdrop; simpa using hdrop
          have hst : staySuffix stop k t = 1 - stop h := by
            rw [hth]; cases h with
            | nil => rfl
            | cons x xs => simp [staySuffix, hk]
          simp only [staySuffix, hnot1, ↓reduceIte, hle2, hst]
        · have hnot2 : ¬ (a :: t).length ≤ k + 1 := by omega
          have hdrop' : t.drop (t.length - k) = h := by
            have : (a :: t).length - k = (t.length - k) + 1 := by omega
            rw [this] at hdrop; simpa using hdrop
          simp only [staySuffix, hnot1, hnot2, ↓reduceIte, iht hlt' hdrop']
          ring
    have hexp_fac : ∀ (m : ℕ) (u : List Ω), k < u.length → u.drop (u.length - k) = h →
        expP P m (staySuffix stop k) u = (1 - stop h) * expP P m (staySuffix stop (k + 1)) u := by
      intro m
      induction m with
      | zero => intro u hlt hdrop; simp only [expP, htail u hlt hdrop]; ring
      | succ m ihm =>
        intro u hlt hdrop
        simp only [expP, mul_sum]
        refine sum_congr rfl fun ω _ => ?_
        have hlt' : k < (ω :: u).length := by simp; omega
        have hdrop' : (ω :: u).drop ((ω :: u).length - k) = h := by
          have : (ω :: u).length - k = (u.length - k) + 1 := by simp; omega
          rw [this]; simpa using hdrop
        rw [ihm (ω :: u) hlt' hdrop']; ring
    simp only [seqQuietP, expP, mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    have hdrop : (ω :: h).drop ((ω :: h).length - k) = h := by
      have : (ω :: h).length - k = 1 := by simp [hk]
      rw [this]; simp
    rw [ih (k + 1) (ω :: h) (by simp [hk]), hexp_fac n (ω :: h) (by simp [hk]) hdrop]
    ring

theorem seqFire_add_quiet {P : Ω → ℝ} (hP1 : ∑ ω, P ω = 1) (stop : List Ω → ℝ) (n : ℕ) :
    ∀ h, seqFireP P stop n h + seqQuietP P stop n h = 1 := by
  induction n with
  | zero => intro h; simp [seqFireP, seqQuietP]
  | succ n ih =>
    intro h
    simp only [seqFireP, seqQuietP]
    have hsum : ∑ ω, P ω * seqFireP P stop n (ω :: h) + ∑ ω, P ω * seqQuietP P stop n (ω :: h) = 1 := by
      rw [← sum_add_distrib]
      have : ∀ ω, P ω * seqFireP P stop n (ω :: h) + P ω * seqQuietP P stop n (ω :: h) = P ω := by
        intro ω; rw [← mul_add, ih, mul_one]
      rw [sum_congr rfl fun ω _ => this ω, hP1]
    calc stop h + (1 - stop h) * ∑ ω, P ω * seqFireP P stop n (ω :: h) +
          (1 - stop h) * ∑ ω, P ω * seqQuietP P stop n (ω :: h)
        = stop h + (1 - stop h) * (∑ ω, P ω * seqFireP P stop n (ω :: h) +
            ∑ ω, P ω * seqQuietP P stop n (ω :: h)) := by ring
      _ = 1 := by rw [hsum]; ring

/-- **Tight finite-sample Chernoff converse for EVERY randomized sequential stopping rule:**
`1/2 · exp (-√(2 n V)) · Z(s*)^n ≤ seqFireP μ stop n [] + seqQuietP ν stop n []`. -/
theorem chernoff_lower_seq [Nonempty Ω] {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω)
    (hμ1 : ∑ ω, μ ω = 1) (hne : μ ≠ ν)
    {s₀ : ℝ} (hs0 : 0 < s₀) (hs1 : s₀ < 1) (hmean : ∑ ω, tiltQ μ ν s₀ ω * llr μ ν ω = 0)
    {stop : List Ω → ℝ} (hstop : ∀ h, 0 ≤ stop h ∧ stop h ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    let V := ∑ ω, tiltQ μ ν s₀ ω * (llr μ ν ω) ^ 2
    (1 / 2 : ℝ) * exp (-sqrt (2 * (n : ℝ) * V)) * chernZ μ ν s₀ ^ n ≤
      seqFireP μ stop n [] + seqQuietP ν stop n [] := by
  have hqμ : seqQuietP μ stop n [] = expP μ n (staySuffix stop 0) [] :=
    seqQuiet_eq_expP stop n 0 [] rfl
  have hqν : seqQuietP ν stop n [] = expP ν n (staySuffix stop 0) [] :=
    seqQuiet_eq_expP stop n 0 [] rfl
  have hfμ : seqFireP μ stop n [] = expP μ n (fun h => 1 - staySuffix stop 0 h) [] := by
    have hsum := seqFire_add_quiet hμ1 stop n []
    rw [expP_sub, expP_const hμ1, ← hqμ]; linarith
  have hbd : ∀ h, 0 ≤ 1 - staySuffix stop 0 h ∧ 1 - staySuffix stop 0 h ≤ 1 := by
    intro h; obtain ⟨h0, h1⟩ := staySuffix_bounds hstop 0 h; constructor <;> linarith
  have hmain := chernoff_lower_batch hμ hν hne hs0 hs1 hmean hbd hn
  have hsimp : (fun h => 1 - (1 - staySuffix stop 0 h)) = staySuffix stop 0 := by ext h; ring
  rw [hsimp, ← hqν, ← hfμ] at hmain
  exact hmain

/-- **Asymptotic tightness of the Chernoff exponent:**
for every `ε > 0`, there exists `N` such that for all `n ≥ N` and EVERY randomized sequential
stopping rule `stop` (or batch test `f`), total error is at least `(Z(s*) · exp (-ε))^n`. -/
theorem chernoff_exponent_tight [Nonempty Ω] {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω)
    (hμ1 : ∑ ω, μ ω = 1) (hν1 : ∑ ω, ν ω = 1) (hne : μ ≠ ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s₀ : ℝ) (N : ℕ), 0 < s₀ ∧ s₀ < 1 ∧ (∀ s : ℝ, chernZ μ ν s₀ ≤ chernZ μ ν s) ∧
      ∀ n ≥ N, ∀ (stop : List Ω → ℝ), (∀ h, 0 ≤ stop h ∧ stop h ≤ 1) →
        (chernZ μ ν s₀ * exp (-ε)) ^ n ≤ seqFireP μ stop n [] + seqQuietP ν stop n [] := by
  obtain ⟨s₀, hs0, hs1, -, hmean, hmin⟩ := chernoff_opt_exists hμ hν hμ1 hν1 hne
  set V := ∑ ω, tiltQ μ ν s₀ ω * (llr μ ν ω) ^ 2
  have hV0 : 0 ≤ V := sum_nonneg fun ω _ => mul_nonneg (tiltQ_pos hμ hν s₀ ω).le (sq_nonneg _)
  -- Need log 2 + sqrt(2 n V) ≤ ε n, which holds for n ≥ max 1 (ceil ((2 log 2 + 2 V / ε) / ε + ...))
  -- Simpler: pick N with log 2 ≤ (ε/2) N and 2 V / (ε/2)^2 ≤ N
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * log 2 / ε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (8 * V / ε ^ 2)
  refine ⟨s₀, max 1 (max N₁ N₂), hs0, hs1, hmin, fun n hn stop hstop => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hbase := chernoff_lower_seq hμ hν hμ1 hne hs0 hs1 hmean hstop hn1
  have hnN₁ : (N₁ : ℝ) ≤ n := by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN₂ : (N₂ : ℝ) ≤ n := by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have h1 : log 2 ≤ (ε / 2) * n := by
    have := (div_lt_iff₀ hε).mp hN₁; nlinarith
  have h2 : sqrt (2 * (n : ℝ) * V) ≤ (ε / 2) * n := by
    have hsq : 2 * (n : ℝ) * V ≤ ((ε / 2) * n) ^ 2 := by
      have hdiv := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN₂
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hmul : (N₂ : ℝ) * ε ^ 2 ≤ (n : ℝ) * ε ^ 2 :=
        mul_le_mul_of_nonneg_right hnN₂ (sq_nonneg ε)
      have h8 : 8 * V ≤ (n : ℝ) * ε ^ 2 := by linarith
      nlinarith
    calc sqrt (2 * (n : ℝ) * V) ≤ sqrt (((ε / 2) * n) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (ε / 2) * n := Real.sqrt_sq (by positivity)
  have hexp_le : exp (-(ε * n)) ≤ (1 / 2 : ℝ) * exp (-sqrt (2 * (n : ℝ) * V)) := by
    have hhalf : (1 / 2 : ℝ) = exp (-log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
    rw [hhalf, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpow : (chernZ μ ν s₀ * exp (-ε)) ^ n = exp (-(ε * n)) * chernZ μ ν s₀ ^ n := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_comm (chernZ μ ν s₀ ^ n)]
    congr 2; ring
  have hZn : 0 ≤ chernZ μ ν s₀ ^ n := pow_nonneg (chernZ_pos hμ hν s₀).le n
  rw [hpow]
  exact (mul_le_mul_of_nonneg_right hexp_le hZn).trans hbase

end OWRV.ChernoffLower
