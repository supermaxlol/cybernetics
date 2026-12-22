/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.World.IdentifyAverage

/-!
# Surviving identification (OWRV-5d)

`IdentifyAverage.expected_hazard` bounds the expected *hazard spent* on identification. Here the
quantity is the probability of *surviving* it. Each probe is survived with probability
`t = (1/2)^s`, with `0 < s < 1` (so `1/2 < t < 1`; the per-probe hazard is `c₀ = 1 − t`).
A world identified after `L` probes is survived with probability `t^L`.

* `survival_holder`: for any identifying probe tree (injective, prefix-free outcome words),
  `E[t^L] ≤ (∑ ω, p ω ^ α)^(1−s)` with `α = 1/(1−s)`. In Rényi-entropy terms the right side is
  `2^(−s · H_α(p))`: no strategy survives identification better than the prior's order-`α`
  entropy allows. Proof: Hölder with exponents `α` and `1/s`, then Kraft.
* `survival_hazard`: the same with `t^L` written as a natural power.
* `uniform_survival`: for the uniform prior on `n` worlds the bound is `n^(−s) = t^(log₂ n)`, so
  on average identification costs at least the survival of `log₂ n` probes.

A statement about the probe-tree model, not about any real system.
-/

namespace OWRV.IdentifySurvival

noncomputable section

open Finset Real InformationTheory OWRV.IdentifyAverage

variable {Ω : Type*} [Fintype Ω]

/-- **Survival through identification is bounded by the prior's Rényi entropy.** -/
theorem survival_holder {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {c : Ω → List Bool}
    (hc : Function.Injective c) (hpf : IsPrefixFree (Set.range c)) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) :
    ∑ ω, p ω * ((1 / 2 : ℝ) ^ (c ω).length) ^ s ≤ (∑ ω, p ω ^ (1 - s)⁻¹) ^ (1 - s) := by
  have h1s : 0 < 1 - s := by linarith
  have hpq : HolderConjugate (1 - s)⁻¹ s⁻¹ :=
    ⟨by rw [inv_inv, inv_inv, inv_one]; ring, inv_pos.2 h1s, inv_pos.2 hs0⟩
  have hg : ∀ ω ∈ (univ : Finset Ω), 0 ≤ ((1 / 2 : ℝ) ^ (c ω).length) ^ s :=
    fun ω _ => rpow_nonneg (by positivity) _
  have h := inner_le_Lp_mul_Lq_of_nonneg univ hpq (fun ω _ => hp ω) hg
  have hsimp : ∀ ω, (((2⁻¹ : ℝ) ^ (c ω).length) ^ s) ^ s⁻¹ = (2⁻¹ : ℝ) ^ (c ω).length :=
    fun ω => rpow_rpow_inv (by positivity) hs0.ne'
  simp only [one_div, inv_inv] at h
  simp only [hsimp] at h
  have hK : (∑ ω, (2⁻¹ : ℝ) ^ (c ω).length) ^ s ≤ 1 := by
    have := kraft_bool hc hpf
    rw [one_div] at this
    exact rpow_le_one (sum_nonneg fun _ _ => by positivity) this hs0.le
  have hA : 0 ≤ (∑ ω, p ω ^ (1 - s)⁻¹) ^ (1 - s) :=
    rpow_nonneg (sum_nonneg fun ω _ => rpow_nonneg (hp ω) _) _
  simp only [one_div] at *
  calc ∑ ω, p ω * ((2⁻¹ : ℝ) ^ (c ω).length) ^ s
      ≤ (∑ ω, p ω ^ (1 - s)⁻¹) ^ (1 - s) * (∑ ω, (2⁻¹ : ℝ) ^ (c ω).length) ^ s := h
    _ ≤ (∑ ω, p ω ^ (1 - s)⁻¹) ^ (1 - s) * 1 := mul_le_mul_of_nonneg_left hK hA
    _ = _ := mul_one _

lemma pow_rpow_swap (L : ℕ) (s : ℝ) :
    ((1 / 2 : ℝ) ^ L) ^ s = ((1 / 2 : ℝ) ^ s) ^ L := by
  rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul (by norm_num), ← rpow_mul (by norm_num),
    mul_comm]

/-- **Per-probe survival `t = (1/2)^s`.** -/
theorem survival_hazard {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {c : Ω → List Bool}
    (hc : Function.Injective c) (hpf : IsPrefixFree (Set.range c)) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) :
    ∑ ω, p ω * ((1 / 2 : ℝ) ^ s) ^ (c ω).length ≤ (∑ ω, p ω ^ (1 - s)⁻¹) ^ (1 - s) := by
  simpa only [pow_rpow_swap] using survival_holder hp hc hpf hs0 hs1

/-- **Uniform prior on `n` worlds: average survival at most `n^(−s)`.** -/
theorem uniform_survival [Nonempty Ω] {c : Ω → List Bool} (hc : Function.Injective c)
    (hpf : IsPrefixFree (Set.range c)) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∑ ω, (1 / (Fintype.card Ω : ℝ)) * ((1 / 2 : ℝ) ^ s) ^ (c ω).length
      ≤ (Fintype.card Ω : ℝ) ^ (-s) := by
  set n : ℝ := (Fintype.card Ω : ℝ)
  have hn : 0 < n := by simp [n, Fintype.card_pos]
  have h1s : 0 < 1 - s := by linarith
  refine (survival_hazard (fun _ => by positivity) hc hpf hs0 hs1).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, one_div, inv_rpow hn.le, ← rpow_neg hn.le,
    ← rpow_one_add' hn.le, ← rpow_mul hn.le]
  · congr 1
    field_simp
    ring
  · have : (1 : ℝ) + -(1 - s)⁻¹ = -(s / (1 - s)) := by field_simp; ring
    rw [this]
    exact neg_ne_zero.2 (div_pos hs0 h1s).ne'
