/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Finite Shannon entropy: bounds, grouping, Fano, independent products (U3 → C5)

`H p = ∑ₓ −p x log p x` (nats) for a weight function on a finite type.

* `sum_negMulLog_le`: **grouped Jensen**: over a finite set `t` of `k` points,
  `∑ −cᵢ log cᵢ ≤ −S log S + S log k` with `S = ∑ cᵢ`.
* `H_nonneg`, `H_le_log_card`: `0 ≤ H p ≤ log |α|` for a probability vector.
* `group_two`: **grouping**: `−C log C − E log E + (C+E) log (C+E) = (C+E) · H₂(E/(C+E))`.
* `condH P = H(Y, A) − H(Y)` for a joint weight `P y a` (entropy of `A` given `Y`).
* `fano`: **Fano's inequality**: for any guess `g : Y → A` with error mass `Pe`,
  `condH P ≤ H₂(Pe) + Pe · log (|A| − 1)`.
* `H_iid`: **independent coordinates add**: the product `z ↦ ∏ₜ r (z t)` on `Fin T → Ω` has
  entropy `T · H r` when `∑ r = 1`.
* `H_bij`: entropy is unchanged by relabelling outcomes with a bijection.

Pure mathematics; no claim about any real system.
-/

namespace OWRV.FiniteEntropy

open Finset Real

/-- Shannon entropy (nats) of a weight function on a finite type. -/
noncomputable def H {α : Type*} [Fintype α] (p : α → ℝ) : ℝ := ∑ x, negMulLog (p x)

/-- **Grouped Jensen.** -/
theorem sum_negMulLog_le {ι : Type*} (t : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ t, 0 ≤ c i) :
    ∑ i ∈ t, negMulLog (c i) ≤
      negMulLog (∑ i ∈ t, c i) + (∑ i ∈ t, c i) * log t.card := by
  rcases t.eq_empty_or_nonempty with rfl | hne
  · simp
  have hk : (0 : ℝ) < t.card := by exact_mod_cast hne.card_pos
  have hJ := concaveOn_negMulLog.le_map_sum (t := t) (w := fun _ => (t.card : ℝ)⁻¹) (p := c)
    (fun _ _ => by positivity) (by rw [sum_const, nsmul_eq_mul]; field_simp)
    (fun i hi => Set.mem_Ici.2 (hc i hi))
  simp only [smul_eq_mul, ← mul_sum] at hJ
  have e : negMulLog ((t.card : ℝ)⁻¹ * ∑ i ∈ t, c i) =
      (t.card : ℝ)⁻¹ * negMulLog (∑ i ∈ t, c i) + (∑ i ∈ t, c i) * ((t.card : ℝ)⁻¹ * log t.card) := by
    rw [mul_comm, negMulLog_mul]; simp only [negMulLog, log_inv]; ring
  rw [e] at hJ
  have := mul_le_mul_of_nonneg_left hJ hk.le
  calc ∑ i ∈ t, negMulLog (c i) = (t.card : ℝ) * ((t.card : ℝ)⁻¹ * ∑ i ∈ t, negMulLog (c i)) := by
        field_simp
    _ ≤ _ := this
    _ = _ := by field_simp

variable {α β : Type*} [Fintype α] [Fintype β]

theorem H_nonneg {p : α → ℝ} (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, p x ≤ 1) : 0 ≤ H p :=
  sum_nonneg fun x _ => negMulLog_nonneg (h0 x) (h1 x)

/-- **Entropy is at most the log of the number of outcomes.** -/
theorem H_le_log_card {p : α → ℝ} (h0 : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    H p ≤ log (Fintype.card α) := by
  have := sum_negMulLog_le univ p (fun x _ => h0 x)
  rw [hs, negMulLog_one, card_univ, zero_add, one_mul] at this
  exact this

/-- **Grouping two masses.** -/
theorem group_two {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) :
    negMulLog C + negMulLog E - negMulLog (C + E) = (C + E) * binEntropy (E / (C + E)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = C + E := ⟨_, rfl⟩
  rw [← hm]
  by_cases hm0 : m = 0
  · have hC0 : C = 0 := by linarith
    have hE0 : E = 0 := by linarith
    simp [hC0, hE0, hm0]
  have eC : negMulLog C = (C / m) * negMulLog m + m * negMulLog (C / m) := by
    conv_lhs => rw [show C = m * (C / m) by field_simp]
    rw [negMulLog_mul]
  have eE : negMulLog E = (E / m) * negMulLog m + m * negMulLog (E / m) := by
    conv_lhs => rw [show E = m * (E / m) by field_simp]
    rw [negMulLog_mul]
  have h3 : 1 - E / m = C / m := by rw [eq_div_iff hm0, sub_mul, div_mul_cancel₀ _ hm0]; linarith
  have h4 : C / m + E / m = 1 := by rw [← add_div, ← hm, div_self hm0]
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, h3, eC, eE]
  linear_combination (negMulLog m) * h4

/-- Marginal of the conditioning variable. -/
def marg (P : β → α → ℝ) (y : β) : ℝ := ∑ a, P y a

/-- Conditional entropy `H(A | Y) = H(Y, A) − H(Y)` of a joint weight `P y a`. -/
noncomputable def condH (P : β → α → ℝ) : ℝ :=
  ∑ y, (∑ a, negMulLog (P y a) - negMulLog (marg P y))

/-- **Fano's inequality.** -/
theorem fano [DecidableEq α] (P : β → α → ℝ) (h0 : ∀ y a, 0 ≤ P y a)
    (h1 : ∑ y, ∑ a, P y a = 1) (g : β → α) :
    condH P ≤ binEntropy (∑ y, ∑ a ∈ univ.erase (g y), P y a) +
      (∑ y, ∑ a ∈ univ.erase (g y), P y a) * log ((Fintype.card α - 1 : ℕ) : ℝ) := by
  set E : β → ℝ := fun y => ∑ a ∈ univ.erase (g y), P y a with hEdef
  have hE0 : ∀ y, 0 ≤ E y := fun y => sum_nonneg fun a _ => h0 y a
  have hm : ∀ y, marg P y = P y (g y) + E y := fun y => (add_sum_erase _ _ (mem_univ _)).symm
  have hcard : ∀ y, ((univ.erase (g y)).card : ℝ) = ((Fintype.card α - 1 : ℕ) : ℝ) := fun y => by
    rw [card_erase_of_mem (mem_univ _), card_univ]
  -- per-y bound
  have hy : ∀ y, ∑ a, negMulLog (P y a) - negMulLog (marg P y) ≤
      marg P y * binEntropy (E y / marg P y) + E y * log ((Fintype.card α - 1 : ℕ) : ℝ) := by
    intro y
    have hJ := sum_negMulLog_le (univ.erase (g y)) (P y) (fun a _ => h0 y a)
    rw [hcard] at hJ
    have hsplit : ∑ a, negMulLog (P y a) =
        negMulLog (P y (g y)) + ∑ a ∈ univ.erase (g y), negMulLog (P y a) :=
      (add_sum_erase _ _ (mem_univ _)).symm
    have hg := group_two (h0 y (g y)) (hE0 y)
    rw [hsplit, hm]
    rw [← hm] at hg ⊢
    have : negMulLog (P y (g y)) + E y - negMulLog (marg P y) = 0 + (negMulLog (P y (g y)) + E y - negMulLog (marg P y)) := by ring
    linarith [hg, hJ]
  have hmarg0 : ∀ y, 0 ≤ marg P y := fun y => sum_nonneg fun a _ => h0 y a
  have hEle : ∀ y, E y ≤ marg P y := fun y => by rw [hm]; linarith [h0 y (g y)]
  -- Jensen over y for the concave binary entropy
  have hJ := (strictConcave_binEntropy.concaveOn).le_map_sum (t := univ) (w := marg P)
    (p := fun y => E y / marg P y) (fun y _ => hmarg0 y) (by simpa [marg] using h1)
    (fun y _ => ⟨div_nonneg (hE0 y) (hmarg0 y), div_le_one_of_le₀ (hEle y) (hmarg0 y)⟩)
  have hw : ∀ y, marg P y • (E y / marg P y) = E y := fun y => by
    rw [smul_eq_mul]
    by_cases h : marg P y = 0
    · have : E y = 0 := le_antisymm (h ▸ hEle y) (hE0 y)
      simp [h, this]
    · field_simp
  simp only [hw, smul_eq_mul] at hJ
  calc condH P ≤ ∑ y, (marg P y * binEntropy (E y / marg P y) +
        E y * log ((Fintype.card α - 1 : ℕ) : ℝ)) := sum_le_sum fun y _ => hy y
    _ = ∑ y, marg P y * binEntropy (E y / marg P y) +
        (∑ y, E y) * log ((Fintype.card α - 1 : ℕ) : ℝ) := by rw [sum_add_distrib, sum_mul]
    _ ≤ binEntropy (∑ y, E y) + (∑ y, E y) * log ((Fintype.card α - 1 : ℕ) : ℝ) := by linarith

/-- Split a sum over `Fin (k+1) → Ω` into the first coordinate and the rest. -/
theorem split_sum {Ω : Type*} [Fintype Ω] {k : ℕ} (f : (Fin (k + 1) → Ω) → ℝ) :
    ∑ x, f x = ∑ ω, ∑ y : Fin k → Ω, f (Fin.cons ω y) := by
  rw [← (Fin.consEquiv fun _ => Ω).sum_comp, Fintype.sum_prod_type]
  rfl

theorem prod_mass {Ω : Type*} [Fintype Ω] {r : Ω → ℝ} (hs : ∑ ω, r ω = 1) :
    ∀ k : ℕ, ∑ y : Fin k → Ω, ∏ i, r (y i) = 1 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [split_sum]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [← mul_sum, ih, mul_one, hs]

/-- **Independent coordinates add their entropies.** -/
theorem H_iid {Ω : Type*} [Fintype Ω] {r : Ω → ℝ} (hs : ∑ ω, r ω = 1) :
    ∀ k : ℕ, H (fun z : Fin k → Ω => ∏ i, r (z i)) = k * H r := by
  intro k
  induction k with
  | zero => simp [H]
  | succ k ih =>
    unfold H at ih ⊢
    rw [split_sum]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, negMulLog_mul]
    simp_rw [sum_add_distrib, ← sum_mul, ← mul_sum, prod_mass hs, ih]
    rw [← sum_mul, hs]
    push_cast; ring

/-- **Relabelling outcomes does not change entropy.** -/
theorem H_bij {f : α → α} (hf : Function.Bijective f) (p : α → ℝ) :
    H (fun x => p (f x)) = H p := by
  unfold H
  exact hf.sum_comp (fun x => negMulLog (p x))

end OWRV.FiniteEntropy
