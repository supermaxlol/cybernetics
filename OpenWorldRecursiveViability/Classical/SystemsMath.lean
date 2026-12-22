/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Classical.PriceFisher
import OpenWorldRecursiveViability.Classical.Consensus
import OpenWorldRecursiveViability.Resources.Allocation
import OpenWorldRecursiveViability.Classical.Homeostasis
import OpenWorldRecursiveViability.Classical.Variety
import OpenWorldRecursiveViability.Classical.ErrorThreshold
import OpenWorldRecursiveViability.Core.RecursiveViability
import OpenWorldRecursiveViability.Core.ViabilityUndecidable

/-!
# SystemsMath: connecting the classical results to the project's viability notions

Each classical result is restated as a statement about the project's own two viability notions:
the controlled viability kernel `RecursiveViability.Kern` (Aubin) and trajectory viability
`ViabilityUndecidable.Viable`.

| Question | Classical result (module) | Link proved here |
|---|---|---|
| How do systems change and adapt? | Price, Fisher, replicator = Bayes (`PriceFisher`) | `fisher` is derived from `price`; `rep_mean_up` from `fisher` |
| How do they stay themselves? | Integral feedback (`Homeostasis`), error threshold (`ErrorThreshold`) | `band_kern`, `integral_kern`, `master_viable`, `master_not_viable` |
| How do they keep balance? | Consensus contraction (`Consensus`) | `consensus_viable` |
| How do they manage scarce resources? | Gibbs, Kelly, Jensen (`Allocation`) | (stated in `Allocation`; no viability link claimed) |
| How do they self-manage? | Requisite variety (`Variety`) | `unregulable_empty`: disturbance wider than tolerance ⇒ empty kernel |

The limit on all of this is `ViabilityUndecidable`: outside decidable fragments such as these, viability cannot
be predicted by any algorithm. Everything here is about models, not about any physical system.
-/

namespace OWRV.SystemsMath
open RecursiveViability

/-! ## Regulation as a controlled-viability problem -/

/-- Error dynamics: the regulator subtracts `a`, the world adds a disturbance `w ∈ [-δ, δ]`, and the error must
stay within `[-B, B]`. -/
def reg (δ B : ℝ) : RecursiveViability.Sys ℝ ℝ ℝ where
  F e a w := e - a + w
  adm _ := Set.Icc (-δ) δ
  K := {e | |e| ≤ B}

/-- A regulator with enough authority keeps the whole tolerance band viable. -/
theorem band_kern {δ B : ℝ} (h : δ ≤ B) : (reg δ B).K ⊆ Kern (reg δ B) := fun e he =>
  ⟨(reg δ B).K, ⟨le_refl _, fun x _ => ⟨x, fun w hw => by
    show |x - x + w| ≤ B
    simp only [sub_self, zero_add]; exact (abs_le.2 hw).trans h⟩⟩, he⟩

/-- Integral (proportional-on-error) action `a = k e` also keeps the band, when `|1 - k| B + δ ≤ B`. -/
theorem integral_kern {δ B k : ℝ} (h : |1 - k| * B + δ ≤ B) :
    (reg δ B).K ⊆ Kern (reg δ B) := fun e he =>
  ⟨(reg δ B).K, ⟨le_refl _, fun x hx => ⟨k * x, fun w hw => by
    show |x - k * x + w| ≤ B
    have hx' : |x| ≤ B := hx
    have : x - k * x + w = (1 - k) * x + w := by ring
    rw [this]
    calc |(1 - k) * x + w| ≤ |1 - k| * |x| + |w| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |1 - k| * B + δ := by
          gcongr; exact abs_le.2 hw
      _ ≤ B := h⟩⟩, he⟩

/-- **Requisite variety, viability form:** if disturbances can be larger than the tolerance, no regulator of this
type keeps any state viable. -/
theorem unregulable_empty {δ B : ℝ} (h : B < δ) : Kern (reg δ B) = ∅ := by
  apply unrestricted_empty
  intro e he a
  have hδ : 0 ≤ δ := by
    have : |e| ≤ B := he
    linarith [abs_nonneg e]
  rcases le_total 0 (e - a) with hs | hs
  · refine ⟨δ, ⟨by linarith, le_refl _⟩, ?_⟩
    show ¬ |e - a + δ| ≤ B
    rw [abs_of_nonneg (by linarith)]; linarith
  · refine ⟨-δ, ⟨le_refl _, by linarith⟩, ?_⟩
    show ¬ |e - a + -δ| ≤ B
    rw [abs_of_nonpos (by linarith)]; linarith

/-! ## Balance and identity as trajectory viability -/

/-- Consensus keeps the spread within any band it starts inside. -/
theorem consensus_viable {ι : Type*} [Fintype ι] [Nonempty ι] {W : ι → ι → ℝ} (hW : Consensus.Stoch W)
    (x0 : ι → ℝ) (s : ℝ) (h0 : Consensus.spread x0 ≤ s) :
    ViabilityUndecidable.Viable ⟨Consensus.step W, fun x => s < Consensus.spread x, x0⟩ := by
  intro t
  show ¬ s < Consensus.spread ((Consensus.step W)^[t] x0)
  rw [not_lt]
  have : Consensus.spread ((Consensus.step W)^[t] x0) ≤ (1 - 2 * 0) ^ t * Consensus.spread x0 :=
    Consensus.spread_iter hW (δ := 0) (fun i j => hW.1 i j) (by norm_num) x0 t
  simp at this; linarith

/-- Above the error threshold the master type never falls below `min x₀ x*`: identity is viable. -/
theorem master_viable {σ q x0 ε : ℝ} (hσ : 1 < σ) (hq : 0 ≤ q) (hgt : 1 < σ * q) (hx0 : 0 ≤ x0)
    (hε : ε ≤ min x0 (ErrorThreshold.xstar σ q)) :
    ViabilityUndecidable.Viable ⟨ErrorThreshold.step σ q, fun x => x < ε, x0⟩ := by
  intro t
  show ¬ (ErrorThreshold.step σ q)^[t] x0 < ε
  exact not_lt.2 (hε.trans (ErrorThreshold.persist hσ hq hgt hx0 t))

/-- Below the error threshold every positive identity floor is eventually breached. -/
theorem master_not_viable {σ q x0 ε : ℝ} (hσ : 1 ≤ σ) (hq : 0 ≤ q) (hlt : σ * q < 1) (hx0 : 0 ≤ x0)
    (hε : 0 < ε) : ¬ ViabilityUndecidable.Viable ⟨ErrorThreshold.step σ q, fun x => x < ε, x0⟩ := by
  intro hv
  have := (ErrorThreshold.extinct hσ hq hlt hx0).eventually (gt_mem_nhds hε)
  obtain ⟨t, ht⟩ := this.exists
  exact hv t ht

end OWRV.SystemsMath
