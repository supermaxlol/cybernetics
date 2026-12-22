/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Inducible capacity: switching off what is not needed, paying a latency to switch back

`OverAdaptation` shows that capacity which cannot be cut kills an agent whose world eases, and
that cutting it at the switch (`reversible_reserve`) removes that death. This module adds the
price of cutting: if demand comes back, the capacity takes `L` steps to re-induce.

The world repeats a cycle of `H` high-demand steps (drift `d₁`) followed by `U` low-demand steps
(drift `d₂ ≤ d₁`). Income is `g` per step and capacity `ρ` costs `c ρ` per step. Two policies:

* **constitutive**: hold `d₁` always. There is no error, and the upkeep per cycle is
  `c d₁ (H+U)`.
* **inducible** with latency `L ≤ H`: hold `d₂` while demand is low and for the first `L` steps
  of each high episode, then `d₁`. The upkeep per cycle is `c (d₁ (H−L) + d₂ (L+U))`.

Within a high episode the inducible error follows `e_{k+1} = max(0, e_k + d₁ − cap k)`
(`errEp`). We assume the error is cleared between episodes, for instance by spare capacity in
the low phase. This is an assumption, not modelled dynamics.

* `errEp_eq`: `e_k = min(k, L)(d₁ − d₂)`; `episode_safe_iff`: the episode stays within headroom
  `X` iff `L (d₁ − d₂) ≤ X`.
* `forever_iff`: the reserve `R₀ + n·net` stays nonnegative over all cycles iff `net ≥ 0`.
* `con_survives_iff`: constitutive survives iff `c d₁ ≤ g`.
* `ind_survives_iff`: inducible survives iff `L (d₁ − d₂) ≤ X` and the cycle upkeep is paid.
* `saving`: inducible saves exactly `c (d₁ − d₂)(L + U)` per cycle.
* `inducible_wins` / `constitutive_wins`: each policy can be the only survivor. Induction wins
  when standing capacity is unaffordable; constitutive wins when the latency overflows headroom.
* `max_latency`: the longest survivable latency is `X / (d₁ − d₂)`.
* `rarer_demand_helps`: lengthening the low phase never hurts the inducible policy.

These are statements about this model only. The model gives a reason why a cell or firm might
switch unneeded capacity off, but it is not evidence that any real one does.
-/

namespace OWRV.InducibleCapacity

/-- Inducible capacity in step `k` of a high episode: `d₂` until re-induced at `L`, then `d₁`. -/
noncomputable def cap (d₁ d₂ : ℝ) (L k : ℕ) : ℝ := if k < L then d₂ else d₁

/-- Error held as headroom during a high episode under the inducible policy. -/
noncomputable def errEp (d₁ d₂ : ℝ) (L : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max 0 (errEp d₁ d₂ L k + d₁ - cap d₁ d₂ L k)

theorem errEp_eq {d₁ d₂ : ℝ} (h : d₂ ≤ d₁) (L : ℕ) :
    ∀ k, errEp d₁ d₂ L k = (min k L : ℕ) * (d₁ - d₂)
  | 0 => by simp [errEp]
  | k + 1 => by
    rw [errEp, errEp_eq h L k, cap]
    split_ifs with hk
    · rw [min_eq_left hk.le, min_eq_left (by omega : k + 1 ≤ L)]
      push_cast
      rw [max_eq_right (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])]
      ring
    · push Not at hk
      rw [min_eq_right hk, min_eq_right (by omega : L ≤ k + 1)]
      rw [max_eq_right (by nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])]
      ring

/-- **Exposure.** A high episode of length `H ≥ L` stays within headroom `X` iff the error built
during the latency fits: `L (d₁ − d₂) ≤ X`. -/
theorem episode_safe_iff {d₁ d₂ X : ℝ} {L H : ℕ} (h : d₂ ≤ d₁) (hLH : L ≤ H) :
    (∀ k ≤ H, errEp d₁ d₂ L k ≤ X) ↔ L * (d₁ - d₂) ≤ X := by
  constructor
  · intro hs
    have := hs L hLH
    rwa [errEp_eq h, min_self] at this
  · intro hX k _
    rw [errEp_eq h]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) hX
    exact_mod_cast min_le_right k L

/-- Upkeep per cycle. -/
def upkeepCon (c d₁ : ℝ) (H U : ℕ) : ℝ := c * d₁ * (H + U)
def upkeepInd (c d₁ d₂ : ℝ) (H U L : ℕ) : ℝ := c * (d₁ * (H - L : ℕ) + d₂ * (L + U))

/-- **A reserve that changes by `net` per cycle lasts forever iff `net ≥ 0`.** -/
theorem forever_iff {R₀ net : ℝ} (hR : 0 ≤ R₀) : (∀ n : ℕ, 0 ≤ R₀ + n * net) ↔ 0 ≤ net := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨n, hn'⟩ := exists_nat_gt (R₀ / -net)
    rw [div_lt_iff₀ (by linarith)] at hn'
    have := h n
    nlinarith
  · intro h n
    exact add_nonneg hR (mul_nonneg (Nat.cast_nonneg n) h)

/-- Survival over all cycles: the episode exposure fits the headroom and the reserve lasts. -/
def Survives (X R₀ exposure net : ℝ) : Prop := exposure ≤ X ∧ ∀ n : ℕ, 0 ≤ R₀ + n * net

theorem con_survives_iff {X R₀ g c d₁ : ℝ} {H U : ℕ} (hX : 0 ≤ X) (hR : 0 ≤ R₀)
    (hcyc : 0 < H + U) :
    Survives X R₀ 0 (g * (H + U) - upkeepCon c d₁ H U) ↔ c * d₁ ≤ g := by
  unfold Survives upkeepCon
  rw [forever_iff hR]
  have hpos : (0 : ℝ) < H + U := by exact_mod_cast hcyc
  constructor
  · rintro ⟨-, h⟩
    by_contra hc; push Not at hc
    nlinarith
  · intro h
    exact ⟨hX, by nlinarith⟩

theorem ind_survives_iff {X R₀ g c d₁ d₂ : ℝ} {H U L : ℕ} (hR : 0 ≤ R₀) :
    Survives X R₀ (L * (d₁ - d₂)) (g * (H + U) - upkeepInd c d₁ d₂ H U L) ↔
      L * (d₁ - d₂) ≤ X ∧ upkeepInd c d₁ d₂ H U L ≤ g * (H + U) := by
  unfold Survives
  rw [forever_iff hR, sub_nonneg]

/-- **The saving from switching off** is `c (d₁ − d₂)(L + U)` per cycle. -/
theorem saving {c d₁ d₂ : ℝ} {H U L : ℕ} (hLH : L ≤ H) :
    upkeepCon c d₁ H U - upkeepInd c d₁ d₂ H U L = c * (d₁ - d₂) * (L + U) := by
  unfold upkeepCon upkeepInd
  rw [Nat.cast_sub hLH]; ring

/-- **Induction can be the only survivor**: standing capacity is unaffordable (`c d₁ > g`), but
the inducible cycle is paid for and its latency fits the headroom. -/
theorem inducible_wins {X R₀ g c d₁ d₂ : ℝ} {H U L : ℕ} (hX : 0 ≤ X) (hR : 0 ≤ R₀)
    (hcyc : 0 < H + U) (hcon : g < c * d₁) (hexp : L * (d₁ - d₂) ≤ X)
    (hind : upkeepInd c d₁ d₂ H U L ≤ g * (H + U)) :
    ¬ Survives X R₀ 0 (g * (H + U) - upkeepCon c d₁ H U) ∧
      Survives X R₀ (L * (d₁ - d₂)) (g * (H + U) - upkeepInd c d₁ d₂ H U L) := by
  rw [con_survives_iff hX hR hcyc, ind_survives_iff hR]
  exact ⟨by linarith, hexp, hind⟩

/-- **Constitutive can be the only survivor**: the latency overflows the headroom, while the
standing capacity is affordable. -/
theorem constitutive_wins {X R₀ g c d₁ d₂ : ℝ} {H U L : ℕ} (hX : 0 ≤ X) (hR : 0 ≤ R₀)
    (hcyc : 0 < H + U) (hcon : c * d₁ ≤ g) (hexp : X < L * (d₁ - d₂)) :
    Survives X R₀ 0 (g * (H + U) - upkeepCon c d₁ H U) ∧
      ¬ Survives X R₀ (L * (d₁ - d₂)) (g * (H + U) - upkeepInd c d₁ d₂ H U L) := by
  rw [con_survives_iff hX hR hcyc, ind_survives_iff hR]
  exact ⟨hcon, fun h => by linarith [h.1]⟩

/-- **Longest survivable latency** (when `d₂ < d₁`): `L (d₁ − d₂) ≤ X ↔ L ≤ X / (d₁ − d₂)`. -/
theorem max_latency {X d₁ d₂ : ℝ} {L : ℕ} (h : d₂ < d₁) :
    L * (d₁ - d₂) ≤ X ↔ (L : ℝ) ≤ X / (d₁ - d₂) := by
  rw [le_div_iff₀ (by linarith)]

/-- **Rarer demand never hurts induction**: lengthening the low phase adds `g − c d₂ ≥ 0` per step
to the cycle balance. -/
theorem rarer_demand_helps {g c d₁ d₂ : ℝ} {H U U' L : ℕ} (hUU : U ≤ U') (h2 : c * d₂ ≤ g)
    (h : upkeepInd c d₁ d₂ H U L ≤ g * (H + U)) :
    upkeepInd c d₁ d₂ H U' L ≤ g * (H + U') := by
  unfold upkeepInd at h ⊢
  have hU : (U : ℝ) ≤ U' := by exact_mod_cast hUU
  nlinarith [mul_le_mul_of_nonneg_left hU (by linarith : (0 : ℝ) ≤ g - c * d₂)]

end OWRV.InducibleCapacity
