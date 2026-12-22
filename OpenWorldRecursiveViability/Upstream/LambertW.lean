/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Analysis/SpecialFunctions/LambertW.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Principal Branch of the Lambert $W$ Function

This module defines the principal real branch `Real.lambertW` ($W_0$) of the Lambert $W$ function
as the inverse of $w \mapsto w e^w$ on $[-1, \infty)$ onto $[-e^{-1}, \infty)$, and establishes its
characterizing functional equations, special values, sign and monotonicity properties, continuity,
strict differentiability and derivative formulas on $(-e^{-1}, \infty)$, elementary and
Hoorfar--Hassani upper/lower bounds, unbounded growth and two-term asymptotic expansion at
$+\infty$, power-tower inversion $(x / c)^x \le a \implies x \le \ln a / W_0(\ln a / c)$, and
closed-form solutions of log-linear equations $a x + b \ln x = c$ and
$\ln(u / a + 1) + b u + c = 0$.

## Main declarations

* `Real.lambertW`, `Real.lambertW_def`: principal branch $W_0$ defined via `Function.invFunOn` of
  $w \mapsto w e^w$ on `Set.Ici (-1)`.
* `Real.lambertW_ge_neg_one`, `Real.lambertW_mul_exp`, `Real.lambertW_mul_exp_self`,
  `Real.lambertW_eq_iff`: branch range, left and right inverse laws, and uniqueness.
* `Real.lambertW_zero`, `Real.lambertW_exp_one`, `Real.lambertW_neg_exp_neg_one`,
  `Real.lambertW_nonneg`, `Real.lambertW_pos`, `Real.lambertW_neg_one_lt`,
  `Real.lambertW_nonneg_iff`, `Real.lambertW_pos_iff`, `Real.lambertW_eq_zero_iff`:
  special values and sign characterizations.
* `Real.lambertW_strictMonoOn`, `Real.lambertW_monoOn`, `Real.lambertW_le_iff`,
  `Real.le_lambertW_iff`, `Real.continuousOn_lambertW`, `Real.continuousAt_lambertW`,
  `Real.tendsto_lambertW_atTop`: monotonicity, order equivalences, continuity, and growth to
  $+\infty$.
* `Real.hasStrictDerivAt_lambertW`, `Real.hasDerivAt_lambertW`,
  `Real.hasDerivAt_lambertW_of_ne_zero`, `Real.differentiableOn_lambertW`,
  `Real.deriv_lambertW`: differentiability and derivative formulas on $(-e^{-1}, \infty)$.
* `Real.exp_lambertW`, `Real.lambertW_add_log_eq_log`, `Real.lambertW_le_self`,
  `Real.lambertW_lt_self`, `Real.lambertW_le_log`, `Real.lambertW_exp_mul_eq_iff`,
  `Real.eq_lambertW_of_add_log`, `Real.log_div_add_one_add_mul_eq_iff`: exponential/logarithmic
  identities, elementary upper bounds, and log-linear root characterizations.
* `Real.log_sub_log_log_le_lambertW`, `Real.lambertW_le_log_sub_log_log_add`,
  `Real.tendsto_lambertW_div_log_atTop`, `Real.tendsto_lambertW_sub_log_add_log_log_atTop`:
  Hoorfar--Hassani bounds and first- and two-term asymptotic expansions as $x \to +\infty$.
* `Real.div_rpow_log_div_lambertW`, `Real.le_log_div_lambertW_of_div_rpow_le`,
  `Real.natCast_le_log_div_lambertW_of_div_pow_le`,
  `Real.tendsto_log_div_lambertW_div_log_div_log_log`, `Real.isEquivalent_log_div_lambertW`,
  `Real.isBigO_log_div_lambertW_log_div_log_log`, `Real.isEquivalent_nat_log_div_lambertW`,
  `Real.isBigO_nat_log_div_lambertW`: power-tower inversion and asymptotic comparisons.
* `Real.mulLog`, `Real.invMulLog`, `Real.lambertW_mulLog`, `Real.invMulLog_eq_exp_lambertW`,
  `Real.mulLog_eq_iff_eq_div_lambertW`, `Real.strictMonoOn_invMulLog`,
  `Real.continuousOn_invMulLog`, `Real.tendsto_invMulLog_atTop`: exact inversion of
  $y \ln y = x$ on $(1, \infty)$ via $x / W_0(x)$.
* `Real.tendsto_lambertW_mul_rpow_sub`: power-argument asymptotic expansion
  $W_0(c(B) B^{1/m}) = \frac{1}{m} \ln B - \ln\ln B + \ln m + \ln c_0 + o(1)$.
-/

public section

noncomputable section

open Asymptotics Filter Set
open scoped Asymptotics Topology

namespace Real

/-! ### Private properties of `w ↦ w * exp w` -/

private lemma hasStrictDerivAt_mul_exp (w : ℝ) :
    HasStrictDerivAt (fun t : ℝ ↦ t * exp t) ((w + 1) * exp w) w := by
  have h : HasStrictDerivAt (fun t : ℝ ↦ t * exp t) (1 * exp w + w * exp w) w :=
    (hasStrictDerivAt_id w).mul (hasStrictDerivAt_exp w)
  convert h using 1
  ring

private lemma continuous_mul_exp : Continuous fun w : ℝ ↦ w * exp w :=
  continuous_id.mul continuous_exp

private lemma strictMonoOn_mul_exp : StrictMonoOn (fun w : ℝ ↦ w * exp w) (Ici (-1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (-1)) continuous_mul_exp.continuousOn fun w hw ↦ ?_
  rw [interior_Ici] at hw
  rw [(hasStrictDerivAt_mul_exp w).hasDerivAt.deriv]
  exact mul_pos (by linarith [mem_Ioi.mp hw]) (exp_pos w)

private lemma mapsTo_mul_exp :
    MapsTo (fun w : ℝ ↦ w * exp w) (Ici (-1)) (Ici (-exp (-1))) := by
  intro w hw
  have hle : (-1 : ℝ) * exp (-1) ≤ w * exp w :=
    strictMonoOn_mul_exp.monotoneOn self_mem_Ici hw hw
  simpa using hle

private lemma surjOn_mul_exp :
    SurjOn (fun w : ℝ ↦ w * exp w) (Ici (-1)) (Ici (-exp (-1))) := by
  intro x hx
  set b : ℝ := max 0 x
  have hb0 : 0 ≤ b := le_max_left 0 x
  have hbx : x ≤ b := le_max_right 0 x
  have hb_ge : (-1 : ℝ) ≤ b := by linarith
  have hfb : x ≤ b * exp b := by
    calc x ≤ b := hbx
      _ = b * 1 := (mul_one b).symm
      _ ≤ b * exp b := mul_le_mul_of_nonneg_left (one_le_exp hb0) hb0
  have hmem : x ∈ Icc ((-1 : ℝ) * exp (-1)) (b * exp b) := ⟨by simpa using hx, hfb⟩
  obtain ⟨w, hwIcc, hw⟩ :=
    intermediate_value_Icc hb_ge continuous_mul_exp.continuousOn hmem
  exact ⟨w, hwIcc.1, hw⟩

private lemma neg_exp_neg_one_lt_zero : -exp (-1) < 0 :=
  neg_lt_zero.mpr (exp_pos (-1))

/-! ### Definition and basic properties -/

/-- The principal branch $W_0$ of the Lambert $W$ function on $\mathbb{R}$, defined as the
inverse of $w \mapsto w e^w$ on $[-1, \infty)$ onto $[-e^{-1}, \infty)$. -/
def lambertW (x : ℝ) : ℝ :=
  Function.invFunOn (fun w : ℝ ↦ w * exp w) (Ici (-1)) x

/-- Definitional unfolding of `Real.lambertW`. -/
theorem lambertW_def (x : ℝ) :
    lambertW x = Function.invFunOn (fun w : ℝ ↦ w * exp w) (Ici (-1)) x := by
  rfl

/-- For every $x \ge -e^{-1}$, the principal branch satisfies $W_0(x) \ge -1$. -/
theorem lambertW_ge_neg_one {x : ℝ} (hx : -exp (-1) ≤ x) : -1 ≤ lambertW x :=
  Function.invFunOn_mem (surjOn_mul_exp hx)

/-- Defining functional equation of the principal Lambert $W$ branch: for every $x \ge -e^{-1}$,
$W_0(x) e^{W_0(x)} = x$. -/
theorem lambertW_mul_exp {x : ℝ} (hx : -exp (-1) ≤ x) :
    lambertW x * exp (lambertW x) = x :=
  Function.invFunOn_eq (surjOn_mul_exp hx)

/-- Left inverse property of the principal Lambert $W$ branch: for every $w \ge -1$,
$W_0(w e^w) = w$. -/
theorem lambertW_mul_exp_self {w : ℝ} (hw : -1 ≤ w) : lambertW (w * exp w) = w := by
  have hx : -exp (-1) ≤ w * exp w := mapsTo_mul_exp hw
  exact strictMonoOn_mul_exp.injOn (lambertW_ge_neg_one hx) hw (lambertW_mul_exp hx)

/-- Characterization of the principal Lambert $W$ branch on $[-e^{-1}, \infty)$: for $x \ge -e^{-1}$
and $w \ge -1$, $W_0(x) = w$ if and only if $w e^w = x$. -/
theorem lambertW_eq_iff {x w : ℝ} (hx : -exp (-1) ≤ x) (hw : -1 ≤ w) :
    lambertW x = w ↔ w * exp w = x := by
  constructor
  · rintro rfl
    exact lambertW_mul_exp hx
  · rintro rfl
    exact lambertW_mul_exp_self hw

/-- Value of the principal Lambert $W$ branch at $0$: $W_0(0) = 0$. -/
@[simp, grind =]
theorem lambertW_zero : lambertW 0 = 0 := by
  simpa using lambertW_mul_exp_self (w := 0) (by norm_num)

/-- Value of the principal Lambert $W$ branch at $e$: $W_0(e) = 1$. -/
@[simp, grind =]
theorem lambertW_exp_one : lambertW (exp 1) = 1 := by
  simpa using lambertW_mul_exp_self (w := 1) (by norm_num)

/-- Branch-point value of the principal Lambert $W$ branch: $W_0(-e^{-1}) = -1$. -/
@[simp, grind =]
theorem lambertW_neg_exp_neg_one : lambertW (-exp (-1)) = -1 := by
  simpa using lambertW_mul_exp_self (w := -1) le_rfl

/-! ### Monotonicity, sign, continuity, and growth -/

/-- The principal Lambert $W$ branch is strictly increasing on $[-e^{-1}, \infty)$. -/
theorem lambertW_strictMonoOn : StrictMonoOn lambertW (Ici (-exp (-1))) := by
  intro x hx y hy hxy
  by_contra hle
  push Not at hle
  have hmono : lambertW y * exp (lambertW y) ≤ lambertW x * exp (lambertW x) :=
    strictMonoOn_mul_exp.monotoneOn (lambertW_ge_neg_one hy) (lambertW_ge_neg_one hx) hle
  rw [lambertW_mul_exp hy, lambertW_mul_exp hx] at hmono
  linarith

/-- The principal Lambert $W$ branch is monotone on $[-e^{-1}, \infty)$. -/
theorem lambertW_monoOn : MonotoneOn lambertW (Ici (-exp (-1))) :=
  lambertW_strictMonoOn.monotoneOn

/-- For every $x > -e^{-1}$, the principal branch satisfies $-1 < W_0(x)$. -/
theorem lambertW_neg_one_lt {x : ℝ} (hx : -exp (-1) < x) : -1 < lambertW x := by
  rw [← lambertW_neg_exp_neg_one]
  exact lambertW_strictMonoOn self_mem_Ici hx.le hx

/-- For every $x \ge 0$, $W_0(x) \ge 0$. -/
theorem lambertW_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ lambertW x := by
  rw [← lambertW_zero]
  exact lambertW_monoOn neg_exp_neg_one_lt_zero.le (neg_exp_neg_one_lt_zero.le.trans hx) hx

/-- For every $x > 0$, $W_0(x) > 0$. -/
theorem lambertW_pos {x : ℝ} (hx : 0 < x) : 0 < lambertW x := by
  rw [← lambertW_zero]
  exact lambertW_strictMonoOn neg_exp_neg_one_lt_zero.le
    (neg_exp_neg_one_lt_zero.le.trans hx.le) hx

/-- For $x \ge -e^{-1}$, $W_0(x) \ge 0$ if and only if $x \ge 0$. -/
theorem lambertW_nonneg_iff {x : ℝ} (hx : -exp (-1) ≤ x) : 0 ≤ lambertW x ↔ 0 ≤ x := by
  constructor
  · intro hW
    rw [← lambertW_mul_exp hx]
    exact mul_nonneg hW (exp_pos _).le
  · exact lambertW_nonneg

/-- For $x \ge -e^{-1}$, $W_0(x) > 0$ if and only if $x > 0$. -/
theorem lambertW_pos_iff {x : ℝ} (hx : -exp (-1) ≤ x) : 0 < lambertW x ↔ 0 < x := by
  constructor
  · intro hW
    rw [← lambertW_mul_exp hx]
    exact mul_pos hW (exp_pos _)
  · exact lambertW_pos

/-- For $x \ge -e^{-1}$, $W_0(x) = 0$ if and only if $x = 0$. -/
theorem lambertW_eq_zero_iff {x : ℝ} (hx : -exp (-1) ≤ x) : lambertW x = 0 ↔ x = 0 := by
  rw [lambertW_eq_iff hx (by norm_num)]
  simp [eq_comm]

private def wewOrderIso : Ici (-1 : ℝ) ≃o Ici (-exp (-1)) where
  toFun w := ⟨w.1 * exp w.1, mapsTo_mul_exp w.2⟩
  invFun x := ⟨lambertW x.1, lambertW_ge_neg_one x.2⟩
  left_inv w := Subtype.ext (lambertW_mul_exp_self w.2)
  right_inv x := Subtype.ext (lambertW_mul_exp x.2)
  map_rel_iff' {u v} := by
    change u.1 * exp u.1 ≤ v.1 * exp v.1 ↔ u.1 ≤ v.1
    exact strictMonoOn_mul_exp.le_iff_le u.2 v.2

/-- The principal Lambert $W$ branch is continuous on $[-e^{-1}, \infty)$. -/
theorem continuousOn_lambertW : ContinuousOn lambertW (Ici (-exp (-1))) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp wewOrderIso.toHomeomorph.symm.continuous

/-- The principal Lambert $W$ branch is continuous at every $x > -e^{-1}$. -/
theorem continuousAt_lambertW {x : ℝ} (hx : -exp (-1) < x) : ContinuousAt lambertW x :=
  continuousOn_lambertW.continuousAt (Ici_mem_nhds hx)

/-- The principal Lambert $W$ branch tends to $+\infty$ as $x \to +\infty$. -/
theorem tendsto_lambertW_atTop : Tendsto lambertW atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  set w : ℝ := max (-1) M
  have hw : -1 ≤ w := le_max_left (-1) M
  refine ⟨w * exp w, fun x hx ↦ ?_⟩
  have hxw : -exp (-1) ≤ w * exp w := mapsTo_mul_exp hw
  calc M ≤ w := le_max_right (-1) M
    _ = lambertW (w * exp w) := (lambertW_mul_exp_self hw).symm
    _ ≤ lambertW x := lambertW_monoOn hxw (hxw.trans hx) hx

/-! ### Differentiability and derivatives -/

/-- Strict differentiability of the principal Lambert $W$ branch on $(-e^{-1}, \infty)$:
$W_0'(x) = \frac{e^{-W_0(x)}}{1 + W_0(x)}$. -/
theorem hasStrictDerivAt_lambertW {x : ℝ} (hx : -exp (-1) < x) :
    HasStrictDerivAt lambertW (exp (-lambertW x) / (1 + lambertW x)) x := by
  have hW : -1 < lambertW x := lambertW_neg_one_lt hx
  have h1 : lambertW x + 1 ≠ 0 := by linarith
  have hf' : (lambertW x + 1) * exp (lambertW x) ≠ 0 :=
    mul_ne_zero h1 (exp_ne_zero _)
  have hfg : ∀ᶠ y in 𝓝 x, lambertW y * exp (lambertW y) = y :=
    Filter.eventually_of_mem (Ici_mem_nhds hx) fun y hy ↦ lambertW_mul_exp hy
  have hder :=
    (hasStrictDerivAt_mul_exp (lambertW x)).of_local_left_inverse
      (continuousAt_lambertW hx) hf' hfg
  convert hder using 1
  rw [exp_neg, div_eq_mul_inv, mul_inv, mul_comm, add_comm]

/-- Differentiability of the principal Lambert $W$ branch on $(-e^{-1}, \infty)$:
$W_0'(x) = \frac{e^{-W_0(x)}}{1 + W_0(x)}$. -/
theorem hasDerivAt_lambertW {x : ℝ} (hx : -exp (-1) < x) :
    HasDerivAt lambertW (exp (-lambertW x) / (1 + lambertW x)) x :=
  (hasStrictDerivAt_lambertW hx).hasDerivAt

/-- Alternative derivative formula away from the origin: for every $x > -e^{-1}$ with $x \ne 0$,
$W_0'(x) = \frac{W_0(x)}{x (1 + W_0(x))}$. -/
theorem hasDerivAt_lambertW_of_ne_zero {x : ℝ} (hx : -exp (-1) < x) (hx0 : x ≠ 0) :
    HasDerivAt lambertW (lambertW x / (x * (1 + lambertW x))) x := by
  convert hasDerivAt_lambertW hx using 1
  have hW1 : 1 + lambertW x ≠ 0 := by linarith [lambertW_neg_one_lt hx]
  have hmul : lambertW x * exp (lambertW x) = x := lambertW_mul_exp hx.le
  rw [exp_neg]
  field_simp [hx0, hW1, exp_ne_zero]
  linarith

/-- The principal Lambert $W$ branch is differentiable on $(-e^{-1}, \infty)$. -/
theorem differentiableOn_lambertW : DifferentiableOn ℝ lambertW (Ioi (-exp (-1))) :=
  fun _ hx ↦ (hasDerivAt_lambertW hx).differentiableAt.differentiableWithinAt

/-- Derivative of the principal Lambert $W$ branch for $x > -e^{-1}$. -/
theorem deriv_lambertW {x : ℝ} (hx : -exp (-1) < x) :
    deriv lambertW x = exp (-lambertW x) / (1 + lambertW x) :=
  (hasDerivAt_lambertW hx).deriv

/-! ### Exponential/logarithmic identities, upper bounds, and log-linear equations -/

/-- For every $x \ge -e^{-1}$ with $W_0(x) \ne 0$, $e^{W_0(x)} = x / W_0(x)$. -/
theorem exp_lambertW {x : ℝ} (hx : -exp (-1) ≤ x) (hW : lambertW x ≠ 0) :
    exp (lambertW x) = x / lambertW x :=
  eq_div_of_mul_eq hW (by rw [mul_comm]; exact lambertW_mul_exp hx)

/-- Logarithmic identity for the principal Lambert $W$ branch: for every $x > 0$,
$W_0(x) + \ln W_0(x) = \ln x$. -/
theorem lambertW_add_log_eq_log {x : ℝ} (hx : 0 < x) :
    lambertW x + log (lambertW x) = log x := by
  have hWpos : 0 < lambertW x := lambertW_pos hx
  have hmul : lambertW x * exp (lambertW x) = x :=
    lambertW_mul_exp (neg_exp_neg_one_lt_zero.le.trans hx.le)
  calc lambertW x + log (lambertW x)
      = log (exp (lambertW x)) + log (lambertW x) := by rw [log_exp]
    _ = log (lambertW x) + log (exp (lambertW x)) := add_comm _ _
    _ = log (lambertW x * exp (lambertW x)) :=
      (log_mul hWpos.ne' (exp_ne_zero _)).symm
    _ = log x := by rw [hmul]

/-- Elementary upper bound $W_0(x) \le x$ for all $x \ge 0$. -/
theorem lambertW_le_self {x : ℝ} (hx : 0 ≤ x) : lambertW x ≤ x := by
  have hW : 0 ≤ lambertW x := lambertW_nonneg hx
  calc lambertW x = lambertW x * 1 := (mul_one _).symm
    _ ≤ lambertW x * exp (lambertW x) := mul_le_mul_of_nonneg_left (one_le_exp hW) hW
    _ = x := lambertW_mul_exp (neg_exp_neg_one_lt_zero.le.trans hx)

/-- Strict upper bound $W_0(x) < x$ for all $x > 0$. -/
theorem lambertW_lt_self {x : ℝ} (hx : 0 < x) : lambertW x < x := by
  have hW : 0 < lambertW x := lambertW_pos hx
  calc lambertW x = lambertW x * 1 := (mul_one _).symm
    _ < lambertW x * exp (lambertW x) := mul_lt_mul_of_pos_left (one_lt_exp_iff.mpr hW) hW
    _ = x := lambertW_mul_exp (neg_exp_neg_one_lt_zero.le.trans hx.le)

/-- Logarithmic upper bound $W_0(x) \le \ln x$ for all $x \ge e$. -/
theorem lambertW_le_log {x : ℝ} (hx : exp 1 ≤ x) : lambertW x ≤ log x := by
  have hx0 : 0 < x := (exp_pos 1).trans_le hx
  have hW1 : 1 ≤ lambertW x := by
    rw [← lambertW_exp_one]
    exact lambertW_monoOn (neg_exp_neg_one_lt_zero.le.trans (exp_pos 1).le)
      (neg_exp_neg_one_lt_zero.le.trans hx0.le) hx
  have hlog : 0 ≤ log (lambertW x) := log_nonneg hW1
  linarith [lambertW_add_log_eq_log hx0]

/-- Exact characterization of positive solutions to $a x + b \ln x = c$ ($a, b > 0$) via the
principal Lambert $W$ branch: $a x + b \ln x = c \iff x = \frac{b}{a} W_0(\frac{a}{b} e^{c / b})$.
-/
theorem lambertW_exp_mul_eq_iff {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    a * x + b * log x = c ↔ x = (b / a) * lambertW ((a / b) * exp (c / b)) := by
  have hab : 0 < a / b := div_pos ha hb
  have harg : 0 < (a / b) * exp (c / b) := mul_pos hab (exp_pos _)
  have harg_ge : -exp (-1) ≤ (a / b) * exp (c / b) :=
    neg_exp_neg_one_lt_zero.le.trans harg.le
  have hwx : -1 ≤ (a / b) * x := by linarith [mul_pos hab hx]
  have heq : (x = (b / a) * lambertW ((a / b) * exp (c / b))) ↔
      lambertW ((a / b) * exp (c / b)) = (a / b) * x := by
    constructor <;> intro h
    · rw [h]; field_simp [ha.ne', hb.ne']
    · rw [h]; field_simp [ha.ne', hb.ne']
  rw [heq, lambertW_eq_iff harg_ge hwx]
  constructor
  · intro h
    have hdiv : (a / b) * x + log x = c / b := by
      have h' : (a * x + b * log x) / b = c / b := congrArg (· / b) h
      rwa [add_div, mul_div_right_comm, mul_div_cancel_left₀ _ hb.ne'] at h'
    have hexp : exp ((a / b) * x + log x) = exp (c / b) := congrArg exp hdiv
    rw [exp_add, exp_log hx] at hexp
    calc (a / b) * x * exp ((a / b) * x)
        = (a / b) * (exp ((a / b) * x) * x) := by ring
      _ = (a / b) * exp (c / b) := by rw [hexp]
  · intro h
    have hmul : exp ((a / b) * x) * x = exp (c / b) := by
      have h' : (a / b) * (exp ((a / b) * x) * x) = (a / b) * exp (c / b) := by
        linarith [h]
      exact mul_left_cancel₀ hab.ne' h'
    have hlog : log (exp ((a / b) * x) * x) = c / b := by
      rw [hmul, log_exp]
    rw [log_mul (exp_ne_zero _) hx.ne', log_exp] at hlog
    have hb_mul : b * ((a / b) * x + log x) = b * (c / b) := congrArg (b * ·) hlog
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hb.ne', mul_div_cancel₀ _ hb.ne'] at hb_mul
    exact hb_mul

/-- Forward direction of `Real.lambertW_exp_mul_eq_iff`: any positive solution of
$a x + b \ln x = c$ ($a, b > 0$) is given by $x = \frac{b}{a} W_0(\frac{a}{b} e^{c / b})$. -/
theorem eq_lambertW_of_add_log {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (h : a * x + b * log x = c) :
    x = (b / a) * lambertW ((a / b) * exp (c / b)) :=
  (lambertW_exp_mul_eq_iff ha hb hx).mp h

/-- Exact characterization of shifted log-linear roots: for $a, b > 0$, $c \in \mathbb{R}$, and
$u > -a$, $\ln(u / a + 1) + b u + c = 0 \iff u = b^{-1} W_0(a b e^{a b - c}) - a$. -/
theorem log_div_add_one_add_mul_eq_iff {a b c u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : -a < u) :
    log (u / a + 1) + b * u + c = 0 ↔ u = b⁻¹ * lambertW (a * b * exp (a * b - c)) - a := by
  have hx : 0 < u + a := by linarith
  have hlog : log (u / a + 1) = log (u + a) - log a := by
    have hfrac : u / a + 1 = (u + a) / a := by field_simp [ha.ne']
    rw [hfrac, log_div hx.ne' ha.ne']
  have harg : (b / 1) * exp ((b * a - c + log a) / 1) = a * b * exp (a * b - c) := by
    rw [div_one, div_one, exp_add, exp_log ha, mul_comm b a]
    ring
  have hlin : log (u / a + 1) + b * u + c = 0 ↔
      b * (u + a) + 1 * log (u + a) = b * a - c + log a := by
    rw [hlog]
    constructor <;> intro h <;> linarith
  rw [hlin, lambertW_exp_mul_eq_iff hb zero_lt_one hx, harg, one_div]
  constructor <;> intro h <;> linarith

/-! ### Order equivalences, Hoorfar--Hassani bounds, and asymptotics -/

/-- Order characterization: for $x \ge -e^{-1}$ and $w \ge -1$, $W_0(x) \le w$ if and only if
$x \le w e^w$. -/
theorem lambertW_le_iff {x w : ℝ} (hx : -exp (-1) ≤ x) (hw : -1 ≤ w) :
    lambertW x ≤ w ↔ x ≤ w * exp w := by
  have hxw : -exp (-1) ≤ w * exp w := mapsTo_mul_exp hw
  constructor
  · intro h
    calc x = lambertW x * exp (lambertW x) := (lambertW_mul_exp hx).symm
      _ ≤ w * exp w := strictMonoOn_mul_exp.monotoneOn (lambertW_ge_neg_one hx) hw h
  · intro h
    calc lambertW x ≤ lambertW (w * exp w) := lambertW_monoOn hx hxw h
      _ = w := lambertW_mul_exp_self hw

/-- Order characterization: for $x \ge -e^{-1}$ and $w \ge -1$, $w \le W_0(x)$ if and only if
$w e^w \le x$. -/
theorem le_lambertW_iff {x w : ℝ} (hx : -exp (-1) ≤ x) (hw : -1 ≤ w) :
    w ≤ lambertW x ↔ w * exp w ≤ x := by
  have hxw : -exp (-1) ≤ w * exp w := mapsTo_mul_exp hw
  constructor
  · intro h
    calc w * exp w ≤ lambertW x * exp (lambertW x) :=
          strictMonoOn_mul_exp.monotoneOn hw (lambertW_ge_neg_one hx) h
      _ = x := lambertW_mul_exp hx
  · intro h
    calc w = lambertW (w * exp w) := (lambertW_mul_exp_self hw).symm
      _ ≤ lambertW x := lambertW_monoOn hxw hx h

/-- Lower bound $\ln x - \ln(\ln x) \le W_0(x)$ for all $x \ge e$. -/
theorem log_sub_log_log_le_lambertW {x : ℝ} (hx : exp 1 ≤ x) :
    log x - log (log x) ≤ lambertW x := by
  have hxpos : 0 < x := lt_of_lt_of_le (exp_pos 1) hx
  have hlog_ge : 1 ≤ log x := by
    simpa [log_exp] using log_le_log (exp_pos 1) hx
  have hlog_pos : 0 < log x := by linarith
  have hloglog_nonneg : 0 ≤ log (log x) := log_nonneg hlog_ge
  have ht_ge : -1 ≤ log x - log (log x) := by
    linarith [log_le_sub_one_of_pos hlog_pos]
  rw [le_lambertW_iff (neg_exp_neg_one_lt_zero.le.trans hxpos.le) ht_ge]
  have hexp_t : exp (log x - log (log x)) = x / log x := by
    rw [exp_sub, exp_log hxpos, exp_log hlog_pos]
  rw [hexp_t]
  have hfrac_nonneg : 0 ≤ x * (log (log x) / log x) := by positivity
  have hid : (log x - log (log x)) * (x / log x) = x - x * (log (log x) / log x) := by
    field_simp [hlog_pos.ne']
  linarith

/-- Sharp Hoorfar--Hassani upper bound for $x \ge e$:
$W_0(x) \le \ln x - \ln(\ln x) + \frac{e}{e - 1} \frac{\ln(\ln x)}{\ln x}$. -/
theorem lambertW_le_log_sub_log_log_add {x : ℝ} (hx : exp 1 ≤ x) :
    lambertW x ≤ log x - log (log x) + (exp 1 / (exp 1 - 1)) * (log (log x) / log x) := by
  have hxpos : 0 < x := lt_of_lt_of_le (exp_pos 1) hx
  have hlog_ge : 1 ≤ log x := by
    simpa [log_exp] using log_le_log (exp_pos 1) hx
  have hlog_pos : 0 < log x := by linarith
  have hloglog_nonneg : 0 ≤ log (log x) := log_nonneg hlog_ge
  set y : ℝ := log x
  set u : ℝ := log y / y
  have hu_nonneg : 0 ≤ u := div_nonneg hloglog_nonneg hlog_pos.le
  have he_gt : 1 < exp 1 := one_lt_exp_iff.mpr zero_lt_one
  have hu_le : u ≤ (exp 1)⁻¹ := by
    have hlog_div : log (y / exp 1) ≤ y / exp 1 - 1 :=
      log_le_sub_one_of_pos (div_pos hlog_pos (exp_pos 1))
    rw [log_div hlog_pos.ne' (exp_pos 1).ne', log_exp] at hlog_div
    have hlog_le : log y ≤ y / exp 1 := by linarith
    rw [div_le_iff₀ hlog_pos]
    calc log y ≤ y / exp 1 := hlog_le
      _ = (exp 1)⁻¹ * y := by ring
  have h1_sub_u_pos : 0 < 1 - u := by
    have hinv_lt : (exp 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ he_gt
    linarith
  have hW_div_ge : 1 - u ≤ lambertW x / y := by
    have hlow := log_sub_log_log_le_lambertW hx
    rw [le_div_iff₀ hlog_pos]
    have : (1 - u) * y = y - log y := by
      simp only [u]
      field_simp [hlog_pos.ne']
    linarith
  have hdiff : lambertW x - (y - log y) = -log (lambertW x / y) := by
    rw [log_div (lambertW_pos hxpos).ne' hlog_pos.ne']
    linarith [lambertW_add_log_eq_log hxpos]
  have hneg_log_le : -log (lambertW x / y) ≤ -log (1 - u) :=
    neg_le_neg (log_le_log h1_sub_u_pos hW_div_ge)
  have hlog_inv : -log (1 - u) ≤ u / (1 - u) := by
    rw [← log_inv]
    have h1 := log_le_sub_one_of_pos (inv_pos.mpr h1_sub_u_pos)
    have h2 : (1 - u)⁻¹ - 1 = u / (1 - u) := by
      field_simp [h1_sub_u_pos.ne']
      ring
    linarith
  have hfrac_le : u / (1 - u) ≤ (exp 1 / (exp 1 - 1)) * u := by
    have hden_ge : (exp 1 - 1) / exp 1 ≤ 1 - u := by
      have : (exp 1 - 1) / exp 1 = 1 - (exp 1)⁻¹ := by
        field_simp [(exp_pos 1).ne']
      linarith
    have hden_pos : 0 < (exp 1 - 1) / exp 1 := div_pos (by linarith) (exp_pos 1)
    have hinv_le : (1 - u)⁻¹ ≤ exp 1 / (exp 1 - 1) := by
      have h := inv_anti₀ hden_pos hden_ge
      rwa [inv_div] at h
    calc u / (1 - u) = (1 - u)⁻¹ * u := by rw [div_eq_inv_mul]
      _ ≤ (exp 1 / (exp 1 - 1)) * u := mul_le_mul_of_nonneg_right hinv_le hu_nonneg
  linarith

/-- First-order asymptotic: $W_0(x) / \ln x \to 1$ as $x \to +\infty$. -/
theorem tendsto_lambertW_div_log_atTop :
    Tendsto (fun x : ℝ ↦ lambertW x / log x) atTop (𝓝 1) := by
  have hlog_div : Tendsto (fun x : ℝ ↦ log (log x) / log x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop
  have hlow_tendsto : Tendsto (fun x : ℝ ↦ 1 - log (log x) / log x) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hlog_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (exp 1)] with x hx
    have hlog_pos : 0 < log x := by
      have : 1 ≤ log x := by simpa [log_exp] using log_le_log (exp_pos 1) hx
      linarith
    rw [le_div_iff₀ hlog_pos]
    have hid : (1 - log (log x) / log x) * log x = log x - log (log x) := by
      field_simp [hlog_pos.ne']
    rw [hid]
    exact log_sub_log_log_le_lambertW hx
  · filter_upwards [eventually_ge_atTop (exp 1)] with x hx
    have hlog_pos : 0 < log x := by
      have : 1 ≤ log x := by simpa [log_exp] using log_le_log (exp_pos 1) hx
      linarith
    exact (div_le_one hlog_pos).mpr (lambertW_le_log hx)

/-- Two-term asymptotic expansion: $W_0(x) - (\ln x - \ln(\ln x)) \to 0$ as $x \to +\infty$. -/
theorem tendsto_lambertW_sub_log_add_log_log_atTop :
    Tendsto (fun x : ℝ ↦ lambertW x - (log x - log (log x))) atTop (𝓝 0) := by
  have hneg : Tendsto (fun x : ℝ ↦ -log (lambertW x / log x)) atTop (𝓝 0) := by
    have h := (continuousAt_log one_ne_zero).neg.tendsto.comp tendsto_lambertW_div_log_atTop
    simpa [Function.comp_def, log_one] using h
  refine hneg.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hlog_pos : 0 < log x := log_pos hx
  rw [log_div (lambertW_pos hxpos).ne' hlog_pos.ne']
  linarith [lambertW_add_log_eq_log hxpos]

/-! ### Power-tower inversion and asymptotic equivalence -/

/-- Exact power-tower solution: for $c > 0$ and $a > 1$, $x = \ln a / W_0(\ln a / c)$ solves
$(x / c)^x = a$. -/
theorem div_rpow_log_div_lambertW {c a : ℝ} (hc : 0 < c) (ha : 1 < a) :
    ((log a / lambertW (log a / c)) / c) ^ (log a / lambertW (log a / c)) = a := by
  have hloga : 0 < log a := log_pos ha
  have hy : 0 < log a / c := div_pos hloga hc
  have hW : 0 < lambertW (log a / c) := lambertW_pos hy
  have hbase : (log a / lambertW (log a / c)) / c = exp (lambertW (log a / c)) := by
    rw [div_right_comm, exp_lambertW (neg_exp_neg_one_lt_zero.le.trans hy.le) hW.ne']
  rw [hbase, ← exp_mul, mul_div_cancel₀ _ hW.ne', exp_log (zero_lt_one.trans ha)]

/-- Sharp power-tower inversion bound: if $c > 0$, $a > 1$, and $x > 0$ satisfy $(x / c)^x \le a$,
then $x \le \ln a / W_0(\ln a / c)$. -/
theorem le_log_div_lambertW_of_div_rpow_le {c a x : ℝ} (hc : 0 < c) (ha : 1 < a) (hx : 0 < x)
    (h : (x / c) ^ x ≤ a) : x ≤ log a / lambertW (log a / c) := by
  have hloga : 0 < log a := log_pos ha
  have hy : 0 < log a / c := div_pos hloga hc
  have hW : 0 < lambertW (log a / c) := lambertW_pos hy
  have hrhs : log a / lambertW (log a / c) = c * exp (lambertW (log a / c)) := by
    rw [exp_lambertW (neg_exp_neg_one_lt_zero.le.trans hy.le) hW.ne']
    field_simp [hc.ne', hW.ne']
  rw [hrhs]
  by_cases hxc : x ≤ c
  · exact hxc.trans (le_mul_of_one_le_right hc.le (one_le_exp hW.le))
  · push Not at hxc
    have hratio_gt : 1 < x / c := (one_lt_div hc).mpr hxc
    have hratio_pos : 0 < x / c := zero_lt_one.trans hratio_gt
    have hu_nonneg : 0 ≤ log (x / c) := (log_pos hratio_gt).le
    have hlog_le : x * log (x / c) ≤ log a := by
      have h1 := log_le_log (rpow_pos_of_pos hratio_pos x) h
      rwa [log_rpow hratio_pos] at h1
    have hmul_exp : log (x / c) * exp (log (x / c)) ≤ log a / c := by
      rw [exp_log hratio_pos, le_div_iff₀ hc]
      have hid : log (x / c) * (x / c) * c = x * log (x / c) := by
        field_simp [hc.ne']
      linarith
    have hu_le_W : log (x / c) ≤ lambertW (log a / c) :=
      (le_lambertW_iff (neg_exp_neg_one_lt_zero.le.trans hy.le) (by linarith)).mpr hmul_exp
    have hexp_le : x / c ≤ exp (lambertW (log a / c)) := by
      simpa [exp_log hratio_pos] using exp_le_exp.mpr hu_le_W
    exact (div_le_iff₀' hc).mp hexp_le

/-- Natural-number specialization of `Real.le_log_div_lambertW_of_div_rpow_le`: if $c > 0$,
$a > 1$, and $(b / c)^b \le a$, then $b \le \ln a / W_0(\ln a / c)$. -/
theorem natCast_le_log_div_lambertW_of_div_pow_le {c a : ℝ} {b : ℕ}
    (hc : 0 < c) (ha : 1 < a) (h : ((b : ℝ) / c) ^ b ≤ a) :
    (b : ℝ) ≤ log a / lambertW (log a / c) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have hloga : 0 < log a := log_pos ha
    have hW : 0 < lambertW (log a / c) := lambertW_pos (div_pos hloga hc)
    simpa using (div_pos hloga hW).le
  · refine le_log_div_lambertW_of_div_rpow_le hc ha (Nat.cast_pos.mpr hb) ?_
    rwa [rpow_natCast]

/-- Ratio limit: $(\ln x / W_0(\ln x / c)) / (\ln x / \ln(\ln x)) \to 1$ as $x \to +\infty$ for
$c > 0$. -/
theorem tendsto_log_div_lambertW_div_log_div_log_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ (log x / lambertW (log x / c)) / (log x / log (log x)))
      atTop (𝓝 1) := by
  have hlog_div_c : Tendsto (fun x : ℝ ↦ log x / c) atTop atTop :=
    tendsto_log_atTop.atTop_div_const hc
  have h1 : Tendsto (fun x : ℝ ↦ lambertW (log x / c) / log (log x / c)) atTop (𝓝 1) :=
    tendsto_lambertW_div_log_atTop.comp hlog_div_c
  have hloglog_top : Tendsto (fun x : ℝ ↦ log (log x)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  have h2 : Tendsto (fun x : ℝ ↦ 1 - log c / log (log x)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun x : ℝ ↦ log c / log (log x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hloglog_top
    simpa using tendsto_const_nhds.sub hdiv
  have hprod : Tendsto
      (fun x : ℝ ↦ (lambertW (log x / c) / log (log x / c)) * (1 - log c / log (log x)))
      atTop (𝓝 1) := by
    simpa using h1.mul h2
  have hinv : Tendsto
      (fun x : ℝ ↦ ((lambertW (log x / c) / log (log x / c)) *
        (1 - log c / log (log x)))⁻¹) atTop (𝓝 1) := by
    simpa using hprod.inv₀ one_ne_zero
  refine hinv.congr' ?_
  have hev_log_gt : ∀ᶠ x : ℝ in atTop, max 1 c < log x :=
    tendsto_log_atTop.eventually_gt_atTop (max 1 c)
  filter_upwards [hev_log_gt] with x hx
  have hlog_gt_one : 1 < log x := lt_of_le_of_lt (le_max_left 1 c) hx
  have hlog_gt_c : c < log x := lt_of_le_of_lt (le_max_right 1 c) hx
  have hlog_pos : 0 < log x := zero_lt_one.trans hlog_gt_one
  have hloglog_pos : 0 < log (log x) := log_pos hlog_gt_one
  have hdiv_gt_one : 1 < log x / c := (one_lt_div hc).mpr hlog_gt_c
  have hlog_div_pos : 0 < log (log x / c) := log_pos hdiv_gt_one
  have hW_pos : 0 < lambertW (log x / c) := lambertW_pos (zero_lt_one.trans hdiv_gt_one)
  have hsub : 1 - log c / log (log x) = log (log x / c) / log (log x) := by
    rw [log_div hlog_pos.ne' hc.ne']
    field_simp [hloglog_pos.ne']
  rw [hsub]
  field_simp [hlog_pos.ne', hloglog_pos.ne', hlog_div_pos.ne', hW_pos.ne']

/-- Asymptotic equivalence $\ln x / W_0(\ln x / c) \sim \ln x / \ln(\ln x)$ as $x \to +\infty$
for any $c > 0$. -/
theorem isEquivalent_log_div_lambertW {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ ↦ log x / lambertW (log x / c)) ~[atTop]
      (fun x : ℝ ↦ log x / log (log x)) :=
  isEquivalent_of_tendsto_one (tendsto_log_div_lambertW_div_log_div_log_log hc)

/-- Big-$O$ comparison $\ln x / W_0(\ln x / c) = O(\ln x / \ln(\ln x))$ as $x \to +\infty$
for any $c > 0$. -/
theorem isBigO_log_div_lambertW_log_div_log_log {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ ↦ log x / lambertW (log x / c)) =O[atTop]
      (fun x : ℝ ↦ log x / log (log x)) :=
  (isEquivalent_log_div_lambertW hc).isBigO

/-- Natural-number asymptotic equivalence
$\ln n / W_0(\ln n / c) \sim \ln n / \ln(\ln n)$ as $n \to \infty$ for any $c > 0$. -/
theorem isEquivalent_nat_log_div_lambertW {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ ↦ log (n : ℝ) / lambertW (log (n : ℝ) / c)) ~[atTop]
      (fun n : ℕ ↦ log (n : ℝ) / log (log (n : ℝ))) :=
  (isEquivalent_log_div_lambertW hc).comp_tendsto tendsto_natCast_atTop_atTop

/-- Natural-number big-$O$ comparison
$\ln n / W_0(\ln n / c) = O(\ln n / \ln(\ln n))$ as $n \to \infty$ for any $c > 0$. -/
theorem isBigO_nat_log_div_lambertW {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ ↦ log (n : ℝ) / lambertW (log (n : ℝ) / c)) =O[atTop]
      (fun n : ℕ ↦ log (n : ℝ) / log (log (n : ℝ))) :=
  (isEquivalent_nat_log_div_lambertW hc).isBigO

/-! ### Inversion of `y * log y = x` via `Real.mulLog` and `Real.invMulLog` -/

/-- The function `y ↦ y * log y` on `ℝ`. -/
def mulLog (y : ℝ) : ℝ := y * log y

/-- Definitional unfolding of `Real.mulLog`. -/
theorem mulLog_def : mulLog = fun y ↦ y * log y := by rfl

@[simp, grind =]
theorem mulLog_apply (y : ℝ) : mulLog y = y * log y := by rfl

/-- `Real.mulLog` is strictly increasing on `[exp (-1), ∞)`. -/
theorem strictMonoOn_mulLog_exp_neg_one : StrictMonoOn mulLog (Ici (exp (-1))) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (exp (-1))) ?_ ?_
  · rw [mulLog_def]
    exact continuousOn_id.mul (continuousOn_log.mono fun y hy ↦ ((exp_pos (-1)).trans_le hy).ne')
  · intro y hy
    rw [interior_Ici] at hy
    have hy0 : 0 < y := (exp_pos (-1)).trans (mem_Ioi.mp hy)
    have hderiv : HasDerivAt (fun t ↦ t * log t) (1 * log y + y * y⁻¹) y :=
      (hasDerivAt_id y).mul (hasDerivAt_log hy0.ne')
    rw [mulLog_def, hderiv.deriv, one_mul, mul_inv_cancel₀ hy0.ne']
    have hlog : -1 < log y := by
      rw [← log_exp (-1)]
      exact log_lt_log (exp_pos (-1)) hy
    linarith

/-- `Real.mulLog` is strictly increasing on `[1, ∞)`. -/
theorem strictMonoOn_mulLog : StrictMonoOn mulLog (Ici (1 : ℝ)) := by
  refine strictMonoOn_mulLog_exp_neg_one.mono (Ici_subset_Ici.mpr ?_)
  rw [exp_neg]
  exact inv_le_one_of_one_le₀ (one_le_exp zero_le_one)

/-- Composition identity: `W₀(y * log y) = log y` for every `y ≥ exp (-1)`. -/
theorem lambertW_mulLog {y : ℝ} (hy : exp (-1) ≤ y) : lambertW (y * log y) = log y := by
  have hy0 : 0 < y := (exp_pos (-1)).trans_le hy
  have hlog : -1 ≤ log y := by
    rw [← log_exp (-1)]
    exact log_le_log (exp_pos (-1)) hy
  have hrew : y * log y = log y * exp (log y) := by
    rw [exp_log hy0, mul_comm]
  rw [hrew, lambertW_mul_exp_self hlog]

/-- The inverse of `y ↦ y * log y` on `(1, ∞)` (mapping `(0, ∞)` onto `(1, ∞)`), given by
`invMulLog x = x / W₀(x) = exp (W₀(x))`. -/
def invMulLog (x : ℝ) : ℝ := x / lambertW x

/-- Definitional unfolding of `Real.invMulLog`. -/
theorem invMulLog_def : invMulLog = fun x ↦ x / lambertW x := by rfl

@[simp, grind =]
theorem invMulLog_apply (x : ℝ) : invMulLog x = x / lambertW x := by rfl

/-- Exponential representation: `invMulLog x = exp (W₀(x))` for every `x > 0`. -/
theorem invMulLog_eq_exp_lambertW {x : ℝ} (hx : 0 < x) :
    invMulLog x = exp (lambertW x) := by
  have hx' : -exp (-1) ≤ x := neg_exp_neg_one_lt_zero.le.trans hx.le
  exact (exp_lambertW hx' (lambertW_pos hx).ne').symm

/-- For every `x > 0`, `1 < x / W₀(x)`. -/
theorem one_lt_div_lambertW {x : ℝ} (hx : 0 < x) : 1 < x / lambertW x := by
  rw [← invMulLog_apply, invMulLog_eq_exp_lambertW hx]
  exact one_lt_exp_iff.mpr (lambertW_pos hx)

/-- Logarithmic identity: `log (x / W₀(x)) = W₀(x)` for every `x > 0`. -/
theorem log_div_lambertW {x : ℝ} (hx : 0 < x) : log (x / lambertW x) = lambertW x := by
  rw [← invMulLog_apply, invMulLog_eq_exp_lambertW hx, log_exp]

/-- Right-inverse identity: `(x / W₀(x)) * log (x / W₀(x)) = x` for every `x > 0`. -/
theorem div_lambertW_mul_log {x : ℝ} (hx : 0 < x) :
    (x / lambertW x) * log (x / lambertW x) = x := by
  rw [log_div_lambertW hx, div_mul_cancel₀ _ (lambertW_pos hx).ne']

/-- Right-inverse identity in `mulLog`/`invMulLog` form: `mulLog (invMulLog x) = x` for `x > 0`. -/
theorem mulLog_invMulLog {x : ℝ} (hx : 0 < x) : mulLog (invMulLog x) = x :=
  div_lambertW_mul_log hx

/-- Left-inverse identity in `invMulLog`/`mulLog` form: `invMulLog (mulLog y) = y` for `y > 1`. -/
theorem invMulLog_mulLog {y : ℝ} (hy : 1 < y) : invMulLog (mulLog y) = y := by
  have hy' : exp (-1) ≤ y := by
    refine le_trans ?_ hy.le
    rw [exp_neg]
    exact inv_le_one_of_one_le₀ (one_le_exp zero_le_one)
  rw [invMulLog_apply, mulLog_apply, lambertW_mulLog hy', mul_div_cancel_right₀ y (log_pos hy).ne']

/-- Exact inversion of `y * log y = x` for `x > 0` and `y > 1`:
`y * log y = x ↔ y = x / W₀(x)`. -/
theorem mulLog_eq_iff_eq_div_lambertW {x y : ℝ} (hx : 0 < x) (hy : 1 < y) :
    y * log y = x ↔ y = x / lambertW x := by
  constructor
  · rintro rfl
    exact (invMulLog_mulLog hy).symm
  · rintro rfl
    exact div_lambertW_mul_log hx

/-- `Real.invMulLog` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_invMulLog : StrictMonoOn invMulLog (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  rw [invMulLog_eq_exp_lambertW hx, invMulLog_eq_exp_lambertW hy]
  exact exp_lt_exp.mpr (lambertW_strictMonoOn
    (neg_exp_neg_one_lt_zero.le.trans hx.le) (neg_exp_neg_one_lt_zero.le.trans hy.le) hxy)

/-- `Real.invMulLog` is continuous on `(0, ∞)`. -/
theorem continuousOn_invMulLog : ContinuousOn invMulLog (Ioi (0 : ℝ)) := by
  have hsub : Ioi (0 : ℝ) ⊆ Ici (-exp (-1)) := fun _ hx ↦
    neg_exp_neg_one_lt_zero.le.trans hx.le
  have hcont : ContinuousOn (fun x ↦ exp (lambertW x)) (Ioi (0 : ℝ)) :=
    continuous_exp.comp_continuousOn (continuousOn_lambertW.mono hsub)
  exact hcont.congr fun _ hx ↦ invMulLog_eq_exp_lambertW hx

/-- `invMulLog x → +∞` as `x → +∞`. -/
theorem tendsto_invMulLog_atTop : Tendsto invMulLog atTop atTop := by
  refine (tendsto_exp_atTop.comp tendsto_lambertW_atTop).congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
  exact (invMulLog_eq_exp_lambertW hx).symm

/-! ### Power-argument asymptotic expansion -/

/-- Asymptotic expansion along power-law arguments `c(B) * B ^ (1 / m)`:
if `m > 0`, `c₀ > 0`, and `c(B) → c₀` as `B → +∞`, then
`W₀(c(B) * B ^ (1 / m)) - (1 / m * log B - log (log B) + log m + log c₀) → 0`. -/
theorem tendsto_lambertW_mul_rpow_sub {m c₀ : ℝ} (hm : 0 < m) (hc₀ : 0 < c₀)
    {c : ℝ → ℝ} (hc : Tendsto c atTop (𝓝 c₀)) :
    Tendsto
      (fun B ↦ lambertW (c B * B ^ (1 / m)) -
        (1 / m * log B - log (log B) + log m + log c₀))
      atTop (𝓝 0) := by
  let X : ℝ → ℝ := fun B ↦ c B * B ^ (1 / m)
  have hX_atTop : Tendsto X atTop atTop :=
    hc.pos_mul_atTop hc₀ (tendsto_rpow_atTop (one_div_pos.mpr hm))
  have hW_sub : Tendsto
      (fun B ↦ lambertW (X B) - (log (X B) - log (log (X B)))) atTop (𝓝 0) :=
    tendsto_lambertW_sub_log_add_log_log_atTop.comp hX_atTop
  have hlog_c : Tendsto (fun B ↦ log (c B)) atTop (𝓝 (log c₀)) :=
    (continuousAt_log hc₀.ne').tendsto.comp hc
  have hlog_c_sub : Tendsto (fun B ↦ log (c B) - log c₀) atTop (𝓝 0) := by
    simpa using hlog_c.sub (tendsto_const_nhds (x := log c₀))
  have hquot : Tendsto (fun B ↦ m * log (c B) / log B) atTop (𝓝 0) := by
    have hnum : Tendsto (fun B ↦ m * log (c B)) atTop (𝓝 (m * log c₀)) :=
      tendsto_const_nhds.mul hlog_c
    have hinv : Tendsto (fun B ↦ (log B)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_log_atTop
    simpa [div_eq_mul_inv] using hnum.mul hinv
  have hlog_ratio : Tendsto (fun B ↦ log (1 + m * log (c B) / log B)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun B ↦ 1 + m * log (c B) / log B) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hquot
    have h2 := (continuousAt_log one_ne_zero).tendsto.comp h1
    simpa [Function.comp_def, log_one] using h2
  have hcomb : Tendsto
      (fun B ↦ (lambertW (X B) - (log (X B) - log (log (X B)))) +
        (log (c B) - log c₀) - log (1 + m * log (c B) / log B))
      atTop (𝓝 0) := by
    simpa using (hW_sub.add hlog_c_sub).sub hlog_ratio
  have hc_pos : ∀ᶠ B in atTop, 0 < c B := hc.eventually (Ioi_mem_nhds hc₀)
  refine hcomb.congr' ?_
  filter_upwards [Ioi_mem_atTop (1 : ℝ), hc_pos, hX_atTop.eventually (Ioi_mem_atTop 1)]
    with B hB hcB hXB
  have hB0 : 0 < B := zero_lt_one.trans hB
  have hlogB0 : 0 < log B := log_pos hB
  have hlogX0 : 0 < log (X B) := log_pos hXB
  have hrpow0 : 0 < B ^ (1 / m) := rpow_pos_of_pos hB0 (1 / m)
  have hlogX : log (X B) = log (c B) + 1 / m * log B := by
    dsimp [X]
    rw [log_mul hcB.ne' hrpow0.ne', log_rpow hB0]
  have hratio_eq :
      1 + m * log (c B) / log B = log (X B) / (1 / m * log B) := by
    rw [hlogX]
    field_simp [hm.ne', hlogB0.ne']
    ring
  have hdenom0 : 0 < 1 / m * log B := mul_pos (one_div_pos.mpr hm) hlogB0
  rw [hratio_eq, log_div hlogX0.ne' hdenom0.ne', log_mul (one_div_pos.mpr hm).ne' hlogB0.ne',
    log_div one_ne_zero hm.ne', log_one, hlogX]
  dsimp only [X]
  ring

end Real
