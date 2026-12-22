/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Information.MaxEntropy
import Mathlib.InformationTheory.Coding.Kraft

/-!
# Average-case cost of identification (OWRV-5c)

`Predict.identify_steps` is a worst-case bound: some world needs `⌈log₂ |Ω|⌉` probes. Here the
cost is averaged over the prior.

An adaptive strategy of noiseless binary probes that always ends knowing the world is a binary
decision tree. Each world ends at its own leaf, and the path to that leaf is the sequence of probe
outcomes `c ω`. Paths to distinct leaves are never prefixes of one another, so `c` is injective
with prefix-free range. This module takes exactly that as its hypothesis, so it covers adaptive
probing and stopping at the end of a branch.

* `kraft_bool`: `∑ ω, (1/2)^|c ω| ≤ 1` (Mathlib's Kraft inequality).
* `entropy_le_expected_length`: expected probes `≥ H(p) / log 2`, the prior entropy in bits
  (Gibbs, with the Kraft weights as the comparison distribution).
* `expected_hazard`: if every probe carries hazard `c₀`, the expected total hazard spent on
  identification is at least `c₀ · H(p) / log 2`.

With the uniform prior this recovers `log₂ |Ω|` on average, so adaptivity cannot beat the
worst-case count by more than rounding. A skewed prior lowers the average cost, never below the
entropy. All of this is about models.
-/

namespace OWRV.IdentifyAverage

noncomputable section

open Finset Real InformationTheory OWRV.MaxEntropy

variable {Ω : Type*} [Fintype Ω]

/-- Expected number of probes under the prior `p`. -/
def expLen (p : Ω → ℝ) (c : Ω → List Bool) : ℝ := ∑ ω, p ω * (c ω).length

/-- **Kraft, for an identifying probe tree.** -/
theorem kraft_bool {c : Ω → List Bool} (hc : Function.Injective c)
    (hpf : IsPrefixFree (Set.range c)) : ∑ ω, (1 / 2 : ℝ) ^ (c ω).length ≤ 1 := by
  classical
  have hS : IsPrefixFree ((univ.image c : Finset (List Bool)) : Set (List Bool)) := by
    rwa [coe_image, coe_univ, Set.image_univ]
  have h := IsPrefixFree.finsetSum_one_div_card_pow_length_le_one hS
  rw [sum_image (fun x _ y _ hxy => hc hxy)] at h
  simpa [Fintype.card_bool] using h

lemma gibbs_term {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) :
    negMulLog x ≤ x * (-Real.log q) + (q - x) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp; linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hq hx)
    rw [Real.log_div hq.ne' hx.ne'] at h
    have e : x * (q / x) = q := by field_simp
    rw [negMulLog]
    nlinarith [mul_le_mul_of_nonneg_left h hx.le]

/-- **Average-case identification cost: expected probes ≥ entropy in bits.** -/
theorem entropy_le_expected_length {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1)
    {c : Ω → List Bool} (hc : Function.Injective c) (hpf : IsPrefixFree (Set.range c)) :
    entropy p ≤ expLen p c * Real.log 2 := by
  have hK := kraft_bool hc hpf
  have hq : ∀ ω, (0 : ℝ) < (1 / 2) ^ (c ω).length := fun ω => by positivity
  have hlog : ∀ ω, -Real.log ((1 / 2 : ℝ) ^ (c ω).length) = (c ω).length * Real.log 2 := by
    intro ω; rw [Real.log_pow, one_div, Real.log_inv]; ring
  calc entropy p ≤ ∑ ω, (p ω * (-Real.log ((1 / 2 : ℝ) ^ (c ω).length))
        + ((1 / 2 : ℝ) ^ (c ω).length - p ω)) :=
        sum_le_sum fun ω _ => gibbs_term (hp ω) (hq ω)
    _ = expLen p c * Real.log 2 + (∑ ω, (1 / 2 : ℝ) ^ (c ω).length - 1) := by
        rw [sum_add_distrib, sum_sub_distrib, h1, expLen, sum_mul]
        congr 1
        exact sum_congr rfl fun ω _ => by rw [hlog]; ring
    _ ≤ expLen p c * Real.log 2 := by linarith

/-- In bits. -/
theorem expected_length_ge {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1)
    {c : Ω → List Bool} (hc : Function.Injective c) (hpf : IsPrefixFree (Set.range c)) :
    entropy p / Real.log 2 ≤ expLen p c := by
  rw [div_le_iff₀ (Real.log_pos one_lt_two)]
  exact entropy_le_expected_length hp h1 hc hpf

/-- **Expected hazard spent on identification.** -/
theorem expected_hazard {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1)
    {c : Ω → List Bool} (hc : Function.Injective c) (hpf : IsPrefixFree (Set.range c))
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    c₀ * (entropy p / Real.log 2) ≤ ∑ ω, p ω * (c₀ * (c ω).length) := by
  have := mul_le_mul_of_nonneg_left (expected_length_ge hp h1 hc hpf) hc₀
  calc c₀ * (entropy p / Real.log 2) ≤ c₀ * expLen p c := this
    _ = _ := by rw [expLen, mul_sum]; exact sum_congr rfl fun ω _ => by ring

/-- **Uniform prior: on average at least `log₂ |Ω|` probes.** -/
theorem uniform_expected [Nonempty Ω] {c : Ω → List Bool} (hc : Function.Injective c)
    (hpf : IsPrefixFree (Set.range c)) :
    Real.log (Fintype.card Ω) / Real.log 2 ≤ expLen (fun _ => 1 / (Fintype.card Ω : ℝ)) c := by
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have := expected_length_ge (p := fun _ : Ω => 1 / (Fintype.card Ω : ℝ))
    (fun _ => by positivity) (by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp) hc hpf
  rwa [entropy_uniform] at this

end

end OWRV.IdentifyAverage
