/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.EdgeCapacity

/-!
# The buyable-capacity kernel with decay (OWRV-3d)

`EdgeCapacity.edge_kern_iff` is exact only with no decay (`η = 0`). Here `0 ≤ η ≤ 1` and income
equals the upkeep of holding the edge, `g = κ·d` with `d = v − η·X` (zero slack at the edge).

* The proof of `capacity_necessary_eta` uses the potential `Ψₙ = Rₙ − κ eₙ + p ρₙ + κη ∑_{k<n} (X − e_k)` which never increases. The new
  last term is the price of sitting below the edge: there the decay does less of the work.
* `capacity_necessary_eta`: every viable state with `ρ ≥ 0` satisfies
  `p (d − ρ) ≤ R + κ (1 − η)(X − e)`. Headroom is now worth `κ (1 − η)` per unit, not `κ`.
* `edge_sufficient_eta`, `edge_kern_iff_eta`: on the region where the error can reach the edge in
  one step (`X − v ≤ (1 − η) e`), `(e, R, ρ)` is viable iff `|e| ≤ X`, `R ≥ 0`,
  `(1 − η) e + v − X ≤ ρ`, and `p · max 0 (d − ρ) ≤ R + κ (1 − η)(X − e)`.
  With `η = 0` this is `edge_kern_iff`.

Why `1 − η`: moving to the edge saves upkeep, but the first step is taken from below the edge,
where the decay pulls the error down by `η (X − e)` that the agent then has to undo. Going
straight to the edge loses only that first step. Going more slowly loses it at every step.

Still not covered: `e < X − v` without a one-step jump to the edge, and `g > κ d`.
-/

namespace OWRV.EdgeSlack

open OWRV.RecursiveViability OWRV.KernelBridges OWRV.CapacityCost

/-- **Necessary condition with decay.** -/
theorem capacity_necessary_eta {η v X κ p e R ρ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hp : 0 < p)
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (h : (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X)) p)) :
    p * (v - η * X - ρ) ≤ R + κ * (1 - η) * (X - e) := by
  have : Nonempty (ℝ × {j : ℝ // 0 ≤ j}) := ⟨(0, ⟨0, le_rfl⟩)⟩
  obtain ⟨z, a, h0, hz, hK⟩ := (kern_iff_run _ (fun _ => Set.mem_univ _) _).mp h
  set u : ℕ → ℝ := fun k => CoupledEndogenous.clip (z k).2.2 (a k).1 with hu
  have he : ∀ n, (z (n + 1)).1 = (1 - η) * (z n).1 + v - u n := fun n => by rw [hz n]; rfl
  have hRs : ∀ n, (z (n + 1)).2.1
      = (z n).2.1 + κ * (v - η * X) - κ * |u n| - p * (a n).2.1 := fun n => by rw [hz n]; rfl
  have hρs : ∀ n, (z (n + 1)).2.2 = (z n).2.2 + (a n).2.1 := fun n => by rw [hz n]; rfl
  have hX : ∀ n, (z n).1 ≤ X := fun n => (abs_le.mp (hK n).1).2
  have hR0 : ∀ n, 0 ≤ (z n).2.1 := fun n => (hK n).2
  have hz0 : z 0 = (e, R, ρ) := h0
  have hρn : ∀ n, 0 ≤ (z n).2.2 := by
    intro n
    induction n with
    | zero => rw [hz0]; exact hρ
    | succ n ih => rw [hρs n]; linarith [(a n).2.2]
  -- the potential `Ψ`
  have hΨ : ∀ n, (z n).2.1 - κ * (z n).1 + p * (z n).2.2
      + κ * η * ∑ k ∈ Finset.range n, (X - (z k).1) ≤ R - κ * e + p * ρ := by
    intro n
    induction n with
    | zero => rw [hz0]; simp
    | succ n ih =>
      rw [Finset.sum_range_succ, he n, hRs n, hρs n]
      have h1 : κ * u n ≤ κ * |u n| := mul_le_mul_of_nonneg_left (le_abs_self _) hκ
      nlinarith
  have hX0 : e ≤ X := by have := hX 0; rwa [hz0] at this
  have hRR : 0 ≤ R := by have := hR0 0; rwa [hz0] at this
  -- capacity bought after the first step is paid out of `R + κ(1 − η)(X − e)`
  have hM : ∀ n, 0 < n → p * ((z n).2.2 - ρ) ≤ R + κ * (1 - η) * (X - e) := by
    intro n hn
    have h1 := hΨ n
    have hs : X - (z 0).1 ≤ ∑ k ∈ Finset.range n, (X - (z k).1) :=
      Finset.single_le_sum (f := fun k => X - (z k).1) (fun k _ => sub_nonneg.mpr (hX k))
        (Finset.mem_range.mpr hn)
    rw [hz0] at hs
    have h2 : κ * η * (X - e) ≤ κ * η * ∑ k ∈ Finset.range n, (X - (z k).1) :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg hκ hη0)
    have h3 : κ * (z n).1 ≤ κ * X := mul_le_mul_of_nonneg_left (hX n) hκ
    have := hR0 n
    nlinarith
  by_contra hc
  push_neg at hc
  set M := R + κ * (1 - η) * (X - e) with hMdef
  set D := p * (v - η * X - ρ) - M with hDdef
  have hD : 0 < D := by linarith
  have hM0 : 0 ≤ M := by
    have : 0 ≤ κ * (1 - η) * (X - e) :=
      mul_nonneg (mul_nonneg hκ (by linarith)) (by linarith)
    linarith
  have hcap : ∀ n, p * (z n).2.2 ≤ p * (v - η * X) - D := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hz0]; simp only; linarith
    · have := hM n hn; linarith
  have hstep : ∀ n, p * (z n).1 + D ≤ p * (z (n + 1)).1 := by
    intro n
    rw [he n]
    have hu1 : p * u n ≤ p * (z n).2.2 :=
      mul_le_mul_of_nonneg_left (clip_le (y := (a n).1) (hρn n)) hp.le
    have hgap : 0 ≤ p * η * (X - (z n).1) :=
      mul_nonneg (mul_nonneg hp.le hη0) (sub_nonneg.mpr (hX n))
    nlinarith [hcap n]
  have hgrow : ∀ n : ℕ, p * e + n * D ≤ p * (z n).1 := by
    intro n
    induction n with
    | zero => rw [hz0]; simp
    | succ n ih => push_cast; linarith [hstep n]
  obtain ⟨n, hn⟩ := exists_nat_gt ((p * X - p * e) / D)
  have h1 := (div_lt_iff₀ hD).mp hn
  have h2 := hgrow n
  have h3 : p * (z n).1 ≤ p * X := mul_le_mul_of_nonneg_left (hX n) hp.le
  linarith

/-- **Sufficient condition with decay**: jump to the edge, buy the missing capacity, hold. -/
theorem edge_sufficient_eta {η v X κ p e R ρ : ℝ} (hκ : 0 ≤ κ) (hd : η * X ≤ v)
    (hreg : X - v ≤ (1 - η) * e) (he : |e| ≤ X) (hR : 0 ≤ R)
    (hfirst : (1 - η) * e + v - X ≤ ρ)
    (hbuy : p * max 0 (v - η * X - ρ) ≤ R + κ * (1 - η) * (X - e)) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X)) p) := by
  have : Nonempty (ℝ × {j : ℝ // 0 ≤ j}) := ⟨(0, ⟨0, le_rfl⟩)⟩
  have hX0 : 0 ≤ X := (abs_nonneg e).trans he
  set d := v - η * X with hdd
  have hd0 : 0 ≤ d := by linarith
  set u0 := (1 - η) * e + v - X with hu0
  set j := max 0 (d - ρ) with hj
  have hj0 : 0 ≤ j := le_max_left _ _
  have hdj : d ≤ ρ + j := by linarith [le_max_right 0 (d - ρ)]
  have hc0 : CoupledEndogenous.clip ρ u0 = u0 := clip_of_mem (by linarith) hfirst
  have hcd : CoupledEndogenous.clip (ρ + j) d = d := clip_of_mem hd0 hdj
  set R1 := R + κ * d - κ * u0 - p * j with hR1
  have hR1e : R1 = R + κ * (1 - η) * (X - e) - p * j := by rw [hR1, hu0, hdd]; ring
  set c : ℝ × ℝ × ℝ := (X, R1, ρ + j) with hc
  refine (kern_iff_run _ (fun _ => Set.mem_univ _) _).mpr
    ⟨fun n => if n = 0 then (e, R, ρ) else c,
      fun n => if n = 0 then (u0, ⟨j, hj0⟩) else (d, ⟨0, le_rfl⟩), by simp, ?_, ?_⟩
  · intro n
    rcases n with _ | n
    · simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, reconfSys, hc]
      rw [hc0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ u0)]
      ext <;> simp only [hu0, hR1] <;> ring
    · simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, reconfSys, hc]
      rw [hcd, abs_of_nonneg hd0]
      ext <;> simp only [hdd] <;> ring
  · intro n
    rcases n with _ | n
    · simpa [reconfSys] using ⟨he, hR⟩
    · simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, reconfSys, hc]
      refine ⟨by rw [abs_of_nonneg hX0], ?_⟩
      rw [hR1e]
      linarith

/-- **Exact kernel with decay, on the one-step region.** -/
theorem edge_kern_iff_eta {η v X κ p e R ρ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hp : 0 < p)
    (hκ : 0 ≤ κ) (hd : η * X ≤ v) (hρ : 0 ≤ ρ) (hreg : X - v ≤ (1 - η) * e) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X)) p) ↔
      |e| ≤ X ∧ 0 ≤ R ∧ (1 - η) * e + v - X ≤ ρ ∧
        p * max 0 (v - η * X - ρ) ≤ R + κ * (1 - η) * (X - e) := by
  have : Nonempty (ℝ × {j : ℝ // 0 ≤ j}) := ⟨(0, ⟨0, le_rfl⟩)⟩
  constructor
  · intro h
    have hnec := capacity_necessary_eta hη0 hη1 hp hκ hρ h
    obtain ⟨z, a, h0, hz, hK⟩ := (kern_iff_run _ (fun _ => Set.mem_univ _) _).mp h
    have k0 := hK 0
    have k1 := hK 1
    rw [h0] at k0
    rw [hz 0, h0] at k1
    simp only [reconfSys, Set.mem_ofPred_eq] at k0 k1
    have hu := clip_le (y := (a 0).1) hρ
    have he1 := (abs_le.mp k1.1).2
    refine ⟨k0.1, k0.2, by linarith, ?_⟩
    rw [mul_max_of_nonneg _ _ hp.le, mul_zero]
    refine max_le ?_ hnec
    have : 0 ≤ κ * (1 - η) * (X - e) :=
      mul_nonneg (mul_nonneg hκ (by linarith)) (by linarith [(abs_le.mp k0.1).2])
    linarith [k0.2]
  · rintro ⟨he, hR, hfirst, hbuy⟩
    exact edge_sufficient_eta hκ hd hreg he hR hfirst hbuy

/-- With no decay this is `EdgeCapacity.edge_kern_iff`'s condition. -/
theorem eta_zero_recovers {v X κ p e R ρ : ℝ} (hp : 0 < p) (hκ : 0 ≤ κ) (hv : 0 ≤ v)
    (hρ : 0 ≤ ρ) (hreg : X - v ≤ e) :
    (e, R, ρ) ∈ Kern (reconfSys 0 v X κ (κ * (v - 0 * X)) p) ↔
      |e| ≤ X ∧ 0 ≤ R ∧ e + v - X ≤ ρ ∧ p * max 0 (v - ρ) ≤ R + κ * (X - e) := by
  have := edge_kern_iff_eta (η := 0) (R := R) le_rfl zero_le_one hp hκ (by simpa using hv) hρ
    (by simpa using hreg)
  simpa using this

end OWRV.EdgeSlack
