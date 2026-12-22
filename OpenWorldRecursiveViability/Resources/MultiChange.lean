/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.ChangePoint

/-!
# Several demand changes in sequence

A chain of `m` epochs. In epoch `i` the detector (CUSUM, restarted at `0`) watches `T` outcomes
from the old law `ν i`, then the demand changes to `v i` and it watches `W` outcomes from the
new law `μ i`. Epochs use disjoint blocks of outcomes; the joint law is the product
`⊗ᵢ (ν i)^T ⊗ (μ i)^W`.

* `multi_factor`: the probability that every epoch succeeds is the product of the per-epoch
  probabilities. This is derived from the product law, not assumed.
* `one_sub_sum_le_prod`: `∏ aᵢ ≥ 1 − ∑ δᵢ` when `aᵢ ≥ 0`, `δᵢ ≥ 0` and `aᵢ ≥ 1 − δᵢ`.
* `multi_change`: with `s i` the state at change `i` and a delay of `W` survivable there,
  `P(every change is detected in time, with no false alarm, and survived)
     ≥ 1 − ∑ᵢ ((T+1) e^{−Lᵢ} + e^{Lᵢ/2} BC(μ i, ν i)^W)`.

Scope: the detector restarts at the start of each epoch's block and ignores outcomes after the
alarm within that block; block lengths `T`, `W` are fixed; the state at each change is supplied
as a hypothesis (the transition between epochs is not modelled); a false alarm in any epoch
counts as failure. Statements about the model.
-/

namespace OWRV.MultiChange

open Finset Real OWRV.DetectSurvive OWRV.ExpTail OWRV.ChangePoint OWRV.NoveltyTransition

attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [Fintype Ω]

/-- Probability under the product law over `m` epochs. -/
noncomputable def probMulti {m T W : ℕ} (ν μ : Fin m → Ω → ℝ)
    (E : (Fin m → (Fin T → Ω) × (Fin W → Ω)) → Prop) : ℝ :=
  ∑ x, (∏ i, cw (ν i) (μ i) (x i)) * (if E x then 1 else 0)

/-- **Independent epochs factorise.** -/
theorem multi_factor {m T W : ℕ} (ν μ : Fin m → Ω → ℝ)
    (G : Fin m → (Fin T → Ω) → (Fin W → Ω) → Prop) :
    probMulti ν μ (fun x => ∀ i, G i (x i).1 (x i).2) = ∏ i, probCP (ν i) (μ i) (G i) := by
  unfold probMulti probCP
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib, prod_boole]
  simp

/-- **Union bound for products.** -/
theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) {a δ : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hδ : ∀ i, 0 ≤ δ i) (h : ∀ i, 1 - δ i ≤ a i) : 1 - ∑ i ∈ s, δ i ≤ ∏ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj, prod_insert hj]
    have hD : 0 ≤ ∑ i ∈ s, δ i := sum_nonneg fun i _ => hδ i
    have hP : 0 ≤ ∏ i ∈ s, a i := prod_nonneg fun i _ => ha i
    by_cases hc : 1 - ∑ i ∈ s, δ i ≤ 0
    · nlinarith [mul_nonneg (ha j) hP, hδ j]
    · push Not at hc
      have h1 : a j * (1 - ∑ i ∈ s, δ i) ≤ a j * ∏ i ∈ s, a i :=
        mul_le_mul_of_nonneg_left ih (ha j)
      have h2 : (1 - δ j) * (1 - ∑ i ∈ s, δ i) ≤ a j * (1 - ∑ i ∈ s, δ i) :=
        mul_le_mul_of_nonneg_right (h j) hc.le
      nlinarith [mul_nonneg (hδ j) hD]

/-- **Detect and survive every one of `m` changes.** -/
theorem multi_change {m T W : ℕ} {μ ν : Fin m → Ω → ℝ} (hμ : ∀ i ω, 0 < μ i ω)
    (hν : ∀ i ω, 0 < ν i ω) (hsμ : ∀ i, ∑ ω, μ i ω = 1) (hsν : ∀ i, ∑ ω, ν i ω = 1)
    (L : Fin m → ℝ) {η X κ g p : ℝ} {v : Fin m → ℝ} {c : ℝ → ℝ} {s : Fin m → ℝ × ℝ × ℝ}
    (hS : ∀ i, Survives η (v i) X κ g p c W (s i)) :
    1 - ∑ i, ((T + 1) * exp (-L i) + exp (L i / 2) * bc (μ i) (ν i) ^ W) ≤
      probMulti ν μ (fun x : Fin m → (Fin T → Ω) × (Fin W → Ω) => ∀ i,
        CPDetectSurvive (μ i) (ν i) (L i) η (v i) X κ g p c (s i) (x i).1 (x i).2) := by
  rw [multi_factor ν μ (fun i a b => CPDetectSurvive (μ i) (ν i) (L i) η (v i) X κ g p c (s i) a b)]
  refine one_sub_sum_le_prod univ
    (fun i => probCP_nonneg (fun ω => (hν i ω).le) (fun ω => (hμ i ω).le) _)
    (fun i => add_nonneg (by positivity)
      (mul_nonneg (exp_pos _).le (pow_nonneg (bc_nonneg fun ω => (hμ i ω).le) _)))
    (fun i => ?_)
  have := change_point (hμ i) (hν i) (hsμ i) (hsν i) (L i) T W (hS i)
  linarith

end OWRV.MultiChange
