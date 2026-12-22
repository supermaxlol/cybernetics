/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Classical.KuramotoN

/-!
# `N` coupled oscillators: strong enough coupling locks them (N6, existence)

Same model as `KuramotoN`: `θᵢ' = ωᵢ + (K/N) ∑ⱼ sin (θⱼ − θᵢ)`. Write `Ω` for the mean natural
frequency and `M` for a bound on the offsets, `|ωᵢ − Ω| ≤ M`.

* `lock_exists`: if `4M ≤ √3 K` (about `K ≥ 2.31 M`), a phase-locked state exists: every
  oscillator runs at `Ω`. Construction: `θᵢ = arcsin ((ωᵢ − Ω)/(K r))`, where the order
  parameter `r ∈ [1/2, 1]` solves the self-consistency equation
  `r = (1/N) ∑ᵢ √(1 − ((ωᵢ − Ω)/(K r))²)` (intermediate value theorem).
* `critical_bracket`: if some oscillator has offset exactly `M`, locking fails for `K < M`
  (`KuramotoN.locked_needs`) and succeeds for `K ≥ 4M/√3`. So for every finite `N` the critical
  coupling lies in `[M, (4/√3) M]`.

Existence only: stability of the locked state for `N > 2` is not proved, and neither is the
mean-field limit `K_c = 2/(π g(0))`. Statements about the model.
-/

namespace OWRV.KuramotoLock

open Finset Real OWRV.KuramotoN

variable {N : ℕ}

/-- **Strong enough coupling admits a phase-locked state.** -/
theorem lock_exists (hN : 0 < N) {K M : ℝ} (hK : 0 < K) {ω : Fin N → ℝ}
    (hM : ∀ i, |ω i - (∑ j, ω j) / N| ≤ M) (hKM : 4 * M ≤ √3 * K) :
    ∃ θ : Fin N → ℝ, ∀ i, vel K ω θ i = (∑ j, ω j) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set Ω := (∑ j, ω j) / N with hΩ
  have hNΩ : (N : ℝ) * Ω = ∑ j, ω j := by rw [hΩ]; field_simp
  have hδ : ∑ i, (ω i - Ω) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hNΩ, sub_self]
  have h3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  have h3sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : √3 / 2 ≤ 1 := by nlinarith
  have hbound : ∀ r ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ i, |(ω i - Ω) / (K * r)| ≤ √3 / 2 := by
    intro r hr i
    have hKr : 0 < K * r := mul_pos hK (by linarith [hr.1])
    rw [abs_div, abs_of_pos hKr, div_le_iff₀ hKr]
    have := hM i
    nlinarith [mul_nonneg (mul_nonneg h3 hK.le) (sub_nonneg.2 hr.1)]
  have hsq : ∀ r ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ i, ((ω i - Ω) / (K * r)) ^ 2 ≤ 3 / 4 := by
    intro r hr i
    have := hbound r hr i
    have h0 := abs_nonneg ((ω i - Ω) / (K * r))
    rw [← sq_abs]; nlinarith
  -- the self-consistency gap
  have hc : ContinuousOn (fun r : ℝ => r - (∑ i, √(1 - ((ω i - Ω) / (K * r)) ^ 2)) / N)
      (Set.Icc (1 / 2) 1) := by
    apply ContinuousOn.sub continuousOn_id
    apply ContinuousOn.div_const
    apply continuousOn_finset_sum; intro i _
    apply ContinuousOn.sqrt
    apply ContinuousOn.sub continuousOn_const
    apply ContinuousOn.pow
    apply ContinuousOn.div continuousOn_const (continuousOn_const.mul continuousOn_id)
    intro r hr
    exact mul_ne_zero hK.ne' (ne_of_gt (by linarith [hr.1] : r > 0))
  have hlo : (1 / 2 : ℝ) - (∑ i, √(1 - ((ω i - Ω) / (K * (1 / 2))) ^ 2)) / N ≤ 0 := by
    have hsum : (N : ℝ) / 2 ≤ ∑ i, √(1 - ((ω i - Ω) / (K * (1 / 2))) ^ 2) := by
      calc (N : ℝ) / 2 = ∑ _i : Fin N, (1 / 2 : ℝ) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ _ := sum_le_sum fun i _ => (Real.le_sqrt' (by norm_num)).2
            (by nlinarith [hsq (1 / 2) ⟨le_rfl, by norm_num⟩ i])
    rw [sub_nonpos, le_div_iff₀ hN']; linarith
  have hhi : 0 ≤ (1 : ℝ) - (∑ i, √(1 - ((ω i - Ω) / (K * 1)) ^ 2)) / N := by
    have hsum : ∑ i, √(1 - ((ω i - Ω) / (K * 1)) ^ 2) ≤ N := by
      calc ∑ i, √(1 - ((ω i - Ω) / (K * 1)) ^ 2) ≤ ∑ _i : Fin N, (1 : ℝ) :=
            sum_le_sum fun i _ => (Real.sqrt_le_sqrt
              (by nlinarith [sq_nonneg ((ω i - Ω) / (K * 1))])).trans_eq Real.sqrt_one
        _ = N := by simp
    rw [sub_nonneg, div_le_one hN']; exact hsum
  obtain ⟨r, hr, hGr⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) hc ⟨hlo, hhi⟩
  simp only at hGr
  have hr0 : 0 < r := by linarith [hr.1]
  have hKr : K * r ≠ 0 := mul_ne_zero hK.ne' hr0.ne'
  have hx1 : ∀ i, -1 ≤ (ω i - Ω) / (K * r) ∧ (ω i - Ω) / (K * r) ≤ 1 := fun i => by
    have := abs_le.1 (hbound r hr i); constructor <;> linarith [this.1, this.2]
  refine ⟨fun i => arcsin ((ω i - Ω) / (K * r)), fun i => ?_⟩
  have hsin : ∀ j, sin (arcsin ((ω j - Ω) / (K * r))) = (ω j - Ω) / (K * r) :=
    fun j => sin_arcsin (hx1 j).1 (hx1 j).2
  have hsums : ∑ j, sin (arcsin ((ω j - Ω) / (K * r))) = 0 := by
    simp only [hsin]; rw [← sum_div, hδ, zero_div]
  have hsumc : ∑ j, cos (arcsin ((ω j - Ω) / (K * r))) = N * r := by
    simp only [cos_arcsin]
    have h' : (∑ i, √(1 - ((ω i - Ω) / (K * r)) ^ 2)) / N = r := by linarith
    rw [div_eq_iff hN'.ne'] at h'
    rw [h']; ring
  set θ : Fin N → ℝ := fun i => arcsin ((ω i - Ω) / (K * r)) with hθ
  have hsum : ∑ j, sin (θ j - θ i) = -(sin (θ i) * (N * r)) := by
    simp only [sin_sub, sum_sub_distrib, ← sum_mul, ← mul_sum]
    rw [hsums, hsumc]; ring
  have hsi : sin (θ i) = (ω i - Ω) / (K * r) := hsin i
  show ω i + K / N * ∑ j, sin (θ j - θ i) = Ω
  rw [hsum, hsi]
  field_simp
  ring

/-- **The finite-`N` critical coupling lies in `[M, (4/√3) M]`.** -/
theorem critical_bracket (hN : 0 < N) {K M : ℝ} (hK : 0 < K) {ω : Fin N → ℝ}
    (hM : ∀ i, |ω i - (∑ j, ω j) / N| ≤ M) {i₀ : Fin N}
    (hi₀ : |ω i₀ - (∑ j, ω j) / N| = M) :
    (K < M → ¬ ∃ (θ : Fin N → ℝ) (Ω : ℝ), ∀ i, vel K ω θ i = Ω) ∧
    (4 * M ≤ √3 * K → ∃ θ : Fin N → ℝ, ∀ i, vel K ω θ i = (∑ j, ω j) / N) := by
  refine ⟨fun hlt ⟨θ, Ω, h⟩ => ?_, lock_exists hN hK hM⟩
  have hΩ := locked_freq hN h
  have := locked_needs hN hK.le h i₀
  rw [hΩ, hi₀] at this
  linarith

end OWRV.KuramotoLock
