/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Over-adaptation: capacity bought for a world that then changes (OWRV-3e)

The world pushes the error up by `d₁` per step for `T` steps, then by a smaller `d₂` forever. The
agent holds a fixed capacity `ρ` that it cannot sell (as in `CapacityCost.reconfSys`, where bought
capacity is never returned). Each step capacity removes up to `ρ` of error and costs `c·ρ` upkeep;
income is `g` per step. The error the capacity does not remove is held as headroom:

  e_{t+1} = max(0, e_t + d(t) − ρ),   R_t = R₀ + t·(g − c·ρ),   alive while `e_t ≤ X`, `R_t ≥ 0`.

For `d₂ ≤ ρ ≤ d₁` and `R₀ ≥ 0`:

* `survives_iff`: the agent survives forever iff `T (d₁ − ρ) ≤ X` (the headroom absorbs what the
  capacity did not) and `c ρ ≤ g` (the upkeep is paid for in the long run).
* `full_adaptation_dies`: if `c d₁ > g`, full adaptation `ρ = d₁` dies, for every `T` and `R₀`.
  `full_adaptation_short_run` shows it is still alive up to any horizon `H` with
  `R₀ ≥ H (c d₁ − g)`, so over a short horizon it looks fine.
* `minimal_adaptation_dies`: adapting only to the long-run world (`ρ = d₂`) dies once
  `T (d₁ − d₂) > X`.
* `interior_optimum`: when both ends die, `ρ* = d₁ − X/T` survives if `c ρ* ≤ g`. The surviving
  amount of adaptation lies strictly between the two ends.
* `sooner_switch_easier`, `least_capacity_mono`: a sooner switch needs less adaptation.
* `robust_iff`: surviving every switch time `T ≤ Tmax` is the same as surviving `Tmax`.
* `reversible_reserve`: if the capacity could be cut to `d₂` at the switch, full adaptation would
  keep the reserve nonnegative given `R₀ + T (g − c d₁) ≥ 0` and `c d₂ ≤ g`. In this model the
  death comes from irreversibility, not from adapting as such.

This is a statement about this model only. Whether a switch is *likely* is not modelled; the
switch time is either known or bounded by `Tmax`.
-/

namespace OWRV.OverAdaptation

/-- The drift: `d₁` before the switch at `T`, `d₂` after. -/
noncomputable def drift (d₁ d₂ : ℝ) (T t : ℕ) : ℝ := if t < T then d₁ else d₂

/-- The error held as headroom, with fixed capacity `ρ`. -/
noncomputable def err (d₁ d₂ ρ : ℝ) (T : ℕ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => max 0 (err d₁ d₂ ρ T t + drift d₁ d₂ T t - ρ)

/-- The reserve, with income `g` and upkeep `c ρ` per step. -/
def res (R₀ g c ρ : ℝ) (t : ℕ) : ℝ := R₀ + t * (g - c * ρ)

/-- Alive at every step. -/
def Survives (d₁ d₂ X R₀ g c ρ : ℝ) (T : ℕ) : Prop :=
  ∀ t, err d₁ d₂ ρ T t ≤ X ∧ 0 ≤ res R₀ g c ρ t

lemma err_nonneg (d₁ d₂ ρ : ℝ) (T : ℕ) : ∀ t, 0 ≤ err d₁ d₂ ρ T t
  | 0 => le_rfl
  | _ + 1 => le_max_left _ _

/-- Before the switch the shortfall `d₁ − ρ` accumulates. -/
lemma err_phase1 {d₁ d₂ ρ : ℝ} {T : ℕ} (h : ρ ≤ d₁) :
    ∀ t, t ≤ T → err d₁ d₂ ρ T t = t * (d₁ - ρ)
  | 0, _ => by simp [err]
  | t + 1, ht => by
    have hlt : t < T := by omega
    rw [err, err_phase1 h t hlt.le, drift, if_pos hlt]
    push_cast
    rw [max_eq_right (by nlinarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])]
    ring

/-- After the switch the error never grows (`d₂ ≤ ρ`), so it never exceeds its value at `T`. -/
lemma err_le {d₁ d₂ ρ : ℝ} {T : ℕ} (h1 : ρ ≤ d₁) (h2 : d₂ ≤ ρ) :
    ∀ t, err d₁ d₂ ρ T t ≤ T * (d₁ - ρ) := by
  intro t
  induction t with
  | zero => simp only [err]; exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  | succ t ih =>
    by_cases hlt : t < T
    · rw [err_phase1 h1 (t + 1) hlt]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) (by linarith)
    · rw [err, drift, if_neg hlt]
      exact max_le (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)

/-- **Exact survival condition** for a fixed capacity `d₂ ≤ ρ ≤ d₁`. -/
theorem survives_iff {d₁ d₂ X R₀ g c ρ : ℝ} {T : ℕ} (h1 : ρ ≤ d₁) (h2 : d₂ ≤ ρ) (hR : 0 ≤ R₀) :
    Survives d₁ d₂ X R₀ g c ρ T ↔ T * (d₁ - ρ) ≤ X ∧ c * ρ ≤ g := by
  constructor
  · intro hs
    refine ⟨?_, ?_⟩
    · have := (hs T).1; rwa [err_phase1 h1 T le_rfl] at this
    · by_contra hc
      push_neg at hc
      obtain ⟨n, hn⟩ := exists_nat_gt (R₀ / (c * ρ - g))
      have hpos : 0 < c * ρ - g := by linarith
      have := (hs n).2
      rw [div_lt_iff₀ hpos] at hn
      simp only [res] at this
      nlinarith
  · rintro ⟨hX, hg⟩ t
    exact ⟨(err_le h1 h2 t).trans hX,
      by simp only [res]; exact add_nonneg hR (mul_nonneg (Nat.cast_nonneg _) (by linarith))⟩

/-- **Full adaptation dies** when its upkeep exceeds the income, whatever `T` and `R₀`. -/
theorem full_adaptation_dies {d₁ d₂ X R₀ g c : ℝ} {T : ℕ} (h2 : d₂ ≤ d₁) (hR : 0 ≤ R₀)
    (hc : g < c * d₁) : ¬ Survives d₁ d₂ X R₀ g c d₁ T := by
  rw [survives_iff le_rfl h2 hR]
  rintro ⟨-, h⟩
  linarith

/-- **…but it looks fine in the short run**: no error at all, and the reserve lasts `H` steps when
`R₀ ≥ H (c d₁ − g)`. -/
theorem full_adaptation_short_run {d₁ d₂ R₀ g c : ℝ} {T H : ℕ} (h2 : d₂ ≤ d₁)
    (hH : H * (c * d₁ - g) ≤ R₀) (hc : g < c * d₁) :
    ∀ t ≤ H, err d₁ d₂ d₁ T t = 0 ∧ 0 ≤ res R₀ g c d₁ t := by
  intro t ht
  refine ⟨le_antisymm ?_ (err_nonneg _ _ _ _ _), ?_⟩
  · have := err_le (T := T) (le_refl d₁) h2 t; simpa using this
  · simp only [res]
    have : (t : ℝ) ≤ H := by exact_mod_cast ht
    nlinarith

/-- **Adapting only to the long run dies** once the first phase overflows the headroom. -/
theorem minimal_adaptation_dies {d₁ d₂ X R₀ g c : ℝ} {T : ℕ} (h2 : d₂ ≤ d₁) (hR : 0 ≤ R₀)
    (hX : X < T * (d₁ - d₂)) : ¬ Survives d₁ d₂ X R₀ g c d₂ T := by
  rw [survives_iff h2 le_rfl hR]
  rintro ⟨h, -⟩
  linarith

/-- **The best amount of adaptation is interior.** If both full adaptation (`ρ = d₁`) and minimal
adaptation (`ρ = d₂`) die, the partial capacity `ρ* = d₁ − X/T` survives whenever its upkeep is
paid for. -/
theorem interior_optimum {d₁ d₂ X R₀ g c : ℝ} {T : ℕ} (hT : 0 < T) (hX0 : 0 ≤ X) (hR : 0 ≤ R₀)
    (h2 : d₂ ≤ d₁) (hmin : X < T * (d₁ - d₂)) (hfull : g < c * d₁)
    (hstar : c * (d₁ - X / T) ≤ g) :
    ¬ Survives d₁ d₂ X R₀ g c d₂ T ∧ ¬ Survives d₁ d₂ X R₀ g c d₁ T ∧
      Survives d₁ d₂ X R₀ g c (d₁ - X / T) T ∧ d₂ < d₁ - X / T ∧ d₁ - X / T ≤ d₁ := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hstarlo : d₂ < d₁ - X / T := by
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hTpos]; linarith
  have hstarhi : d₁ - X / T ≤ d₁ := by linarith [div_nonneg hX0 hTpos.le]
  refine ⟨minimal_adaptation_dies h2 hR hmin, full_adaptation_dies h2 hR hfull, ?_, hstarlo,
    hstarhi⟩
  rw [survives_iff hstarhi hstarlo.le hR]
  refine ⟨?_, hstar⟩
  rw [sub_sub_cancel, mul_div_cancel₀ _ hTpos.ne']

/-- **A sooner switch is easier to survive** with the same capacity. -/
theorem sooner_switch_easier {d₁ d₂ X R₀ g c ρ : ℝ} {T T' : ℕ} (h1 : ρ ≤ d₁) (h2 : d₂ ≤ ρ)
    (hR : 0 ≤ R₀) (hTT : T ≤ T') (h : Survives d₁ d₂ X R₀ g c ρ T') :
    Survives d₁ d₂ X R₀ g c ρ T := by
  rw [survives_iff h1 h2 hR] at h ⊢
  refine ⟨le_trans ?_ h.1, h.2⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hTT) (by linarith)

/-- **The least surviving capacity `d₁ − X/T` grows with `T`**: the later the switch, the more
adaptation the first phase forces. -/
theorem least_capacity_mono {d₁ X : ℝ} {T T' : ℕ} (hX : 0 ≤ X) (hT : 0 < T) (hTT : T ≤ T') :
    d₁ - X / T ≤ d₁ - X / T' := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have : X / (T' : ℝ) ≤ X / T := div_le_div_of_nonneg_left hX hTpos (by exact_mod_cast hTT)
  linarith

/-- **Robust to an unknown switch time.** Surviving every switch time up to `Tmax` is the same as
surviving the latest one. -/
theorem robust_iff {d₁ d₂ X R₀ g c ρ : ℝ} {Tmax : ℕ} (h1 : ρ ≤ d₁) (h2 : d₂ ≤ ρ) (hR : 0 ≤ R₀) :
    (∀ T ≤ Tmax, Survives d₁ d₂ X R₀ g c ρ T) ↔ Tmax * (d₁ - ρ) ≤ X ∧ c * ρ ≤ g := by
  rw [← survives_iff h1 h2 hR]
  exact ⟨fun h => h Tmax le_rfl, fun h T hT => sooner_switch_easier h1 h2 hR hT h⟩

/-- Reserve when the capacity can be cut from `d₁` to `d₂` at the switch. -/
def resRev (R₀ g c d₁ d₂ : ℝ) (T t : ℕ) : ℝ :=
  if t ≤ T then R₀ + t * (g - c * d₁) else R₀ + T * (g - c * d₁) + (t - T : ℕ) * (g - c * d₂)

/-- **With reversible capacity full adaptation keeps its reserve.** If the capacity could be cut
to `d₂` at the switch (the error is then zero throughout), the reserve stays nonnegative given
`R₀ + T (g − c d₁) ≥ 0` and `c d₂ ≤ g`, even when `c d₁ > g`. Compare `full_adaptation_dies`. -/
theorem reversible_reserve {R₀ g c d₁ d₂ : ℝ} {T : ℕ} (hR : 0 ≤ R₀)
    (hT : 0 ≤ R₀ + T * (g - c * d₁)) (h2 : c * d₂ ≤ g) : ∀ t, 0 ≤ resRev R₀ g c d₁ d₂ T t := by
  intro t
  unfold resRev
  split_ifs with ht
  · -- linear in `t` between `R₀ ≥ 0` at `t = 0` and `≥ 0` at `t = T`
    rcases Nat.eq_zero_or_pos T with h0 | hTp
    · subst h0; have : t = 0 := by omega
      subst this; simpa using hR
    · have hTr : (0 : ℝ) < T := by exact_mod_cast hTp
      have htr : (t : ℝ) ≤ T := by exact_mod_cast ht
      have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
      -- R₀ + t a = (1 − t/T) R₀ + (t/T)(R₀ + T a)
      have key : R₀ + t * (g - c * d₁) =
          (1 - t / T) * R₀ + (t / T) * (R₀ + T * (g - c * d₁)) := by
        field_simp; ring
      rw [key]
      have hq0 : 0 ≤ (t : ℝ) / T := div_nonneg ht0 hTr.le
      have hq1 : (t : ℝ) / T ≤ 1 := (div_le_one hTr).2 htr
      exact add_nonneg (mul_nonneg (by linarith) hR) (mul_nonneg hq0 hT)
  · exact add_nonneg hT (mul_nonneg (Nat.cast_nonneg _) (by linarith))

end OWRV.OverAdaptation
