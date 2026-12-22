/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Scale invariance forces power laws; self-similar sets have one dimension (N8)

* `homogeneous_power`: if `f (λ x) = λ^k f x` for all `λ, x > 0`, then `f x = f 1 · x^k`.
  A scale-free law has no choice of shape: it is a power law.
* `sim_dim_iff`: for `N ≥ 1` copies scaled by `0 < r < 1`, the Moran equation `N rᴰ = 1` has
  exactly one solution, `D = log N / log (1/r)`.
* `cantor_dim`: the middle-thirds construction (`N = 2`, `r = 1/3`) has `D = log 2 / log 3`.
* `cantor_count`: at scale `3⁻ⁿ` the construction has `2ⁿ` pieces, and
  `log (2ⁿ) / log (3ⁿ) = log 2 / log 3` for every `n ≥ 1`: the box-counting ratio is constant.

Whether a measured natural pattern is scale-free is an empirical question, not settled here.
Statements about the functions and numbers.
-/

namespace OWRV.PowerLaw

open Real

/-- **Scale-free laws are power laws.** -/
theorem homogeneous_power {f : ℝ → ℝ} {k : ℝ} (h : ∀ l x, 0 < l → 0 < x → f (l * x) = l ^ k * f x)
    {x : ℝ} (hx : 0 < x) : f x = f 1 * x ^ k := by
  have := h x 1 hx one_pos
  rw [mul_one] at this
  rw [this, mul_comm]

/-- **One similarity dimension.** -/
theorem sim_dim_iff {N r D : ℝ} (hN : 0 < N) (hr0 : 0 < r) (hr1 : r < 1) :
    N * r ^ D = 1 ↔ D = log N / log (1 / r) := by
  have hl : log r < 0 := log_neg hr0 hr1
  have hl' : log (1 / r) = -log r := by rw [one_div, log_inv]
  rw [hl', rpow_def_of_pos hr0]
  constructor
  · intro h
    have h2 := congrArg log h
    rw [log_mul hN.ne' (exp_pos _).ne', log_exp, log_one] at h2
    have hne : -log r ≠ 0 := by linarith
    rw [eq_div_iff hne]
    linear_combination -h2
  · intro h
    have e : log r * D = -log N := by
      have hne : log r ≠ 0 := hl.ne
      rw [h]; field_simp
    rw [e, exp_neg, exp_log hN, mul_inv_cancel₀ hN.ne']

theorem cantor_dim : (2 : ℝ) * (1 / 3) ^ (log 2 / log 3) = 1 := by
  rw [sim_dim_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem cantor_count {n : ℕ} (hn : 0 < n) :
    log ((2 : ℝ) ^ n) / log ((3 : ℝ) ^ n) = log 2 / log 3 := by
  rw [log_pow, log_pow]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end OWRV.PowerLaw
