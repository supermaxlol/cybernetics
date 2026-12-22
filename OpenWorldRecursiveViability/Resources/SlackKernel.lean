/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.SlackHover

/-!
# Buyable capacity with positive slack, no decay: the exact kernel is a finite-horizon kernel (C1)

Model `reconfSys 0 v X κ (κ v + s) p`: no decay, drift `v`, income `κ v + s` with slack `s`.
State `(e, R, ρ)`. Write `D = R − p (v − ρ)`: the reserve left after buying the missing capacity.

While `ρ < v`, every step raises `D` by at least `s`, whatever the agent does (the response costs at
most `κ ρ ≤ κ v`, and capacity bought moves reserve into `p ρ` one for one). So an agent that can
survive long enough can, at its last step, buy all missing capacity and then hold where it is.

* `kern_of_kernN` — if `(e, R, ρ)` survives `n + 1` steps and `p (v − ρ) ≤ R + (n + 1) s`, it is
  viable.
* `kern_iff_kernN` — under that bound, viability is the same as surviving `n + 1` steps.
* `kern_iff_horizon` — for `s > 0`: viable iff it survives `⌈p (v − ρ) / s⌉ + 1` steps. The
  infinite-horizon kernel at positive slack is a finite-horizon kernel, so it is cut out by finitely
  many linear constraints on a finite plan (the clip aside); at zero slack no finite horizon works
  (`ClimbKernel`).
* `rich_iff` — closed form when the reserve already nearly covers the missing capacity
  (`p (v − ρ) ≤ R + s`, `ρ ≤ v`): viable iff `|e| ≤ X`, `0 ≤ R` and `e + (v − ρ) ≤ X`.

The closed formula for the whole kernel (the best plan can split purchases over several steps) is in
`SlackFormula`. Decay `η > 0` is in `SlackDecay`: there the last step buys capacity up to the
drift `d = v − η X`, not `v`. Statements about the model.
-/

namespace OWRV.SlackKernel

open OWRV.RecursiveViability OWRV.KernelBridges OWRV.CapacityCost OWRV.SlackHover

variable {v X κ s p : ℝ}

/-- Holding with full capacity at no decay. -/
lemma hold {e R ρ : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ s) (he : |e| ≤ X) (hR : 0 ≤ R)
    (hρ : v ≤ ρ) : (e, R, ρ) ∈ Kern (reconfSys 0 v X κ (κ * v + s) p) :=
  hover_mem he hR (by simpa using hv) (by simpa using hρ) (by simp; linarith)

/-- **The last step: buy everything missing, keep the response.** -/
lemma last_step {e R ρ : ℝ} (hκ : 0 ≤ κ) (hv : 0 ≤ v) (hs : 0 ≤ s) (hρ : 0 ≤ ρ)
    (h : (e, R, ρ) ∈ KernN (reconfSys 0 v X κ (κ * v + s) p) 1)
    (hD : p * (v - ρ) ≤ R + s) : (e, R, ρ) ∈ Kern (reconfSys 0 v X κ (κ * v + s) p) := by
  obtain ⟨hK, a, ha⟩ := h
  rcases le_or_gt v ρ with hvρ | hvρ
  · exact hold hv hs hK.1 hK.2 hvρ
  have h1 : |(1 - 0) * e + v - CoupledEndogenous.clip ρ a.1| ≤ X := (ha () (Set.mem_univ _)).1
  have hc := CoupledEndogenous.clip_abs (y := a.1) hρ
  refine mem_of_step hK ⟨(a.1, ⟨v - ρ, by linarith⟩), fun _ _ => ?_⟩
  show ((1 - 0) * e + v - CoupledEndogenous.clip ρ a.1,
      R + (κ * v + s) - κ * |CoupledEndogenous.clip ρ a.1| - p * (v - ρ), ρ + (v - ρ)) ∈ _
  refine hold hv hs h1 ?_ (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left (hc.trans hvρ.le) hκ]

/-- **Surviving long enough is enough.** -/
theorem kern_of_kernN (hκ : 0 ≤ κ) (hv : 0 ≤ v) (hs : 0 ≤ s) (n : ℕ) :
    ∀ {e R ρ : ℝ}, 0 ≤ ρ → (e, R, ρ) ∈ KernN (reconfSys 0 v X κ (κ * v + s) p) (n + 1) →
      p * (v - ρ) ≤ R + (n + 1) * s → (e, R, ρ) ∈ Kern (reconfSys 0 v X κ (κ * v + s) p) := by
  induction n with
  | zero =>
    intro e R ρ hρ h hD
    exact last_step hκ hv hs hρ h (by simpa using hD)
  | succ n ih =>
    intro e R ρ hρ h hD
    obtain ⟨hK, a, ha⟩ := h
    rcases le_or_gt v ρ with hvρ | hvρ
    · exact hold hv hs hK.1 hK.2 hvρ
    have hc := CoupledEndogenous.clip_abs (y := a.1) hρ
    have hj := a.2.2
    refine mem_of_step hK ⟨a, fun _ _ => ?_⟩
    show ((1 - 0) * e + v - CoupledEndogenous.clip ρ a.1,
        R + (κ * v + s) - κ * |CoupledEndogenous.clip ρ a.1| - p * a.2.1, ρ + a.2.1) ∈ _
    refine ih (by linarith) (ha () (Set.mem_univ _)) ?_
    push_cast at hD ⊢
    nlinarith [mul_le_mul_of_nonneg_left (hc.trans hvρ.le) hκ]

/-- **Exact kernel at positive slack, given a horizon bound.** -/
theorem kern_iff_kernN {e R ρ : ℝ} (hκ : 0 ≤ κ) (hv : 0 ≤ v) (hs : 0 ≤ s) (hρ : 0 ≤ ρ) (n : ℕ)
    (hD : p * (v - ρ) ≤ R + (n + 1) * s) :
    (e, R, ρ) ∈ Kern (reconfSys 0 v X κ (κ * v + s) p) ↔
      (e, R, ρ) ∈ KernN (reconfSys 0 v X κ (κ * v + s) p) (n + 1) :=
  ⟨fun h => kern_sub_kernN _ _ h, fun h => kern_of_kernN hκ hv hs n hρ h hD⟩

/-- **Positive slack: the kernel is a finite-horizon kernel.** -/
theorem kern_iff_horizon {e R ρ : ℝ} (hκ : 0 ≤ κ) (hv : 0 ≤ v) (hs : 0 < s) (hρ : 0 ≤ ρ) :
    (e, R, ρ) ∈ Kern (reconfSys 0 v X κ (κ * v + s) p) ↔
      (e, R, ρ) ∈ KernN (reconfSys 0 v X κ (κ * v + s) p) (⌈p * (v - ρ) / s⌉₊ + 1) := by
  constructor
  · exact fun h => kern_sub_kernN _ _ h
  · intro h
    have hR : 0 ≤ R := h.1.2
    have hN : p * (v - ρ) / s ≤ (⌈p * (v - ρ) / s⌉₊ : ℝ) := Nat.le_ceil _
    have hN' : p * (v - ρ) ≤ (⌈p * (v - ρ) / s⌉₊ : ℝ) * s := by
      rwa [div_le_iff₀ hs] at hN
    exact kern_of_kernN hκ hv hs.le _ hρ h (by nlinarith)

/-- **Closed form when the reserve nearly covers the missing capacity.** -/
theorem rich_iff {e R ρ : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hρ : 0 ≤ ρ) (hρv : ρ ≤ v)
    (hD : p * (v - ρ) ≤ R + s) :
    (e, R, ρ) ∈ Kern (reconfSys 0 v X κ (κ * v + s) p) ↔ |e| ≤ X ∧ 0 ≤ R ∧ e + (v - ρ) ≤ X := by
  have hv : 0 ≤ v := hρ.trans hρv
  constructor
  · intro h
    obtain ⟨hK, a, ha⟩ := kern_sub_kernN _ 1 h
    have h1 : |(1 - 0) * e + v - CoupledEndogenous.clip ρ a.1| ≤ X := (ha () (Set.mem_univ _)).1
    have hc := clip_le (y := a.1) hρ
    refine ⟨hK.1, hK.2, ?_⟩
    have := (abs_le.1 h1).2
    linarith
  · rintro ⟨he, hR, hX⟩
    refine last_step hκ hv hs hρ ⟨⟨he, hR⟩, (ρ, ⟨0, le_rfl⟩), fun _ _ => ?_⟩ hD
    have hc : CoupledEndogenous.clip ρ ρ = ρ := clip_of_mem hρ le_rfl
    show |(1 - 0) * e + v - CoupledEndogenous.clip ρ ρ| ≤ X ∧
      0 ≤ R + (κ * v + s) - κ * |CoupledEndogenous.clip ρ ρ| - p * 0
    rw [hc, abs_of_nonneg hρ, abs_le]
    refine ⟨⟨by linarith [neg_abs_le e], by linarith⟩, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hρv hκ]

end OWRV.SlackKernel
