/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.UpkeepConvex

/-!
# The kernel with upkeep: exact when resizing is free or capacity already covers the drift

`UpkeepConvex.upkeepSys`: error `e' = (1 − η) e + v − u`, reserve
`R' = R + g − κ|u| − c(ρ) − p·max(ρ' − ρ, 0)`, `u = clip ρ a`, viable while `|e| ≤ X`, `R ≥ 0`,
`ρ ≥ 0`. `UpkeepConvex` proved only a necessary condition for a non-empty kernel. Write
`d = v − η X` and `m(e) = max 0 ((1 − η) e + v − X)`, the least response that keeps the next
error in the band.

* `hold_inv`: if `d ≥ 0` and `κ d + c(d) ≤ g`, the set `|e| ≤ X, R ≥ 0, ρ = d` is invariant
  under the lazy response `u = m(e)` with capacity kept at `d`.
* `kern_necessary`: every kernel state has `m(e) ≤ ρ` and `κ m(e) + c(ρ) ≤ R + g` (one step).
* `kern_sufficient`: if also `κ m(e) + c(ρ) + p·max(d − ρ, 0) ≤ R + g`, the state is in the kernel
  (respond `m(e)`, set capacity to `d`, then hold). `kern_of_step`: one step into the kernel suffices.
* **`kern_iff_free`** (`p = 0`) and **`kern_iff_covered`** (`ρ ≥ d`): the two bounds agree, so the
  kernel is exactly
    `|e| ≤ X ∧ 0 ≤ R ∧ 0 ≤ ρ ∧ m(e) ≤ ρ ∧ κ m(e) + c(ρ) ≤ R + g`.
  No convexity or monotonicity of `c` is needed for these.
* `kern_empty`, **`kern_nonempty_iff`**: if `c` has a supporting line of slope `s ≥ 0` at `d`, the
  kernel is empty when `g < κ d + c(d)` and non-empty iff `κ d + c(d) ≤ g` (for `X ≥ 0`, `d ≥ 0`).

Still open: the exact kernel when buying is costly (`p > 0`) and current capacity is below the
drift (`ρ < d`). There the two bounds differ by at most `p (d − ρ)` of reserve (`kern_bracket`),
and the gap is real (`gap_real`: a state that fails the buy-now test is viable by waiting a step and
saving before buying). Not proved, but expected from the decay case: existing capacity `ρ < d`
can also be used early to slow the error's climb and postpone the purchase, so the lazy plan is
not optimal there either, and the exact kernel is a finite-horizon optimisation like
`SlackDecay`/`DecayValue`. Also open: the
non-empty condition without a supporting line (non-convex upkeep can make time-sharing between
capacity levels cheaper than `c(d)`). Statements about the model only.
-/

namespace OWRV.UpkeepKernel

open OWRV.RecursiveViability OWRV.UpkeepConvex

variable {η v X κ g p : ℝ} {c : ℝ → ℝ}

/-- Least response keeping the next error at or below `X`. -/
noncomputable def m (η v X e : ℝ) : ℝ := max 0 ((1 - η) * e + v - X)

theorem clip_of_abs_le {r y : ℝ} (h : |y| ≤ r) : CoupledEndogenous.clip r y = y := by
  unfold CoupledEndogenous.clip
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

theorem F_eq (s : ℝ × ℝ × ℝ) (a : ℝ × {j : ℝ // 0 ≤ j}) :
    (upkeepSys η v X κ g p c).F s a () =
      ((1 - η) * s.1 + v - CoupledEndogenous.clip s.2.2 a.1,
        s.2.1 + g - κ * |CoupledEndogenous.clip s.2.2 a.1| - c s.2.2
          - p * max (a.2.1 - s.2.2) 0, a.2.1) := rfl

theorem m_nonneg (e : ℝ) : 0 ≤ m η v X e := le_max_left _ _

/-- The lazy response is at most the drift. -/
theorem m_le_d (hη1 : η ≤ 1) (hd : 0 ≤ v - η * X) {e : ℝ} (he : |e| ≤ X) :
    m η v X e ≤ v - η * X := by
  have h1 : (1 - η) * e ≤ (1 - η) * X :=
    mul_le_mul_of_nonneg_left (abs_le.mp he).2 (by linarith)
  exact max_le hd (by linarith)

/-- The lazy response keeps the next error in the band. -/
theorem lazy_band (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hd : 0 ≤ v - η * X) {e : ℝ} (he : |e| ≤ X) :
    |(1 - η) * e + v - m η v X e| ≤ X := by
  have hX : 0 ≤ X := (abs_nonneg e).trans he
  have h1 : -(1 - η) * X ≤ (1 - η) * e := by
    have := mul_le_mul_of_nonneg_left (abs_le.mp he).1 (by linarith : (0 : ℝ) ≤ 1 - η)
    linarith
  have hηX : 0 ≤ η * X := mul_nonneg hη0 hX
  unfold m
  rw [abs_le]
  rcases le_total ((1 - η) * e + v - X) 0 with h | h
  · rw [max_eq_left h]; constructor <;> nlinarith
  · rw [max_eq_right h]; constructor <;> linarith

/-- The hold set: band, nonnegative reserve, capacity exactly `d`. -/
def Hold (η v X : ℝ) : Set (ℝ × ℝ × ℝ) := {s | |s.1| ≤ X ∧ 0 ≤ s.2.1 ∧ s.2.2 = v - η * X}

/-- One lazy step from a state whose capacity covers the lazy response, ending at capacity `d`. -/
theorem lazy_step (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hd : 0 ≤ v - η * X) {s : ℝ × ℝ × ℝ}
    (he : |s.1| ≤ X) (hm : m η v X s.1 ≤ s.2.2)
    (hR : 0 ≤ s.2.1 + g - κ * m η v X s.1 - c s.2.2 - p * max (v - η * X - s.2.2) 0) :
    (upkeepSys η v X κ g p c).F s (m η v X s.1, ⟨v - η * X, hd⟩) () ∈ Hold η v X := by
  have hc : CoupledEndogenous.clip s.2.2 (m η v X s.1) = m η v X s.1 :=
    clip_of_abs_le (by rw [abs_of_nonneg (m_nonneg _)]; exact hm)
  rw [F_eq, hc, abs_of_nonneg (m_nonneg _)]
  exact ⟨lazy_band hη0 hη1 hd he, hR, rfl⟩

/-- **The hold set is invariant** when income covers response plus upkeep at the drift. -/
theorem hold_inv (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hd : 0 ≤ v - η * X) (hκ : 0 ≤ κ)
    (hg : κ * (v - η * X) + c (v - η * X) ≤ g) :
    Inv (upkeepSys η v X κ g p c) (Hold η v X) := by
  refine ⟨fun s hs => ⟨hs.1, hs.2.1, hs.2.2 ▸ hd⟩, fun s hs => ⟨(m η v X s.1, ⟨v - η * X, hd⟩),
    fun w _ => ?_⟩⟩
  obtain ⟨he, hR, hρ⟩ := hs
  have hmd := m_le_d hη1 hd he
  refine lazy_step hη0 hη1 hd he (hρ ▸ hmd) ?_
  rw [hρ, sub_self, max_self, mul_zero, sub_zero]
  nlinarith [mul_le_mul_of_nonneg_left hmd hκ]

/-- **Necessary:** one step must be affordable with the least response. -/
theorem kern_necessary (hκ : 0 ≤ κ) (hp : 0 ≤ p) {s : ℝ × ℝ × ℝ}
    (hs : s ∈ Kern (upkeepSys η v X κ g p c)) :
    |s.1| ≤ X ∧ 0 ≤ s.2.1 ∧ 0 ≤ s.2.2 ∧ m η v X s.1 ≤ s.2.2 ∧
      κ * m η v X s.1 + c s.2.2 ≤ s.2.1 + g := by
  obtain ⟨hK, hstep⟩ := kern_inv (upkeepSys η v X κ g p c)
  obtain ⟨he, hR, hρ⟩ := hK hs
  obtain ⟨a, ha⟩ := hstep s hs
  have h' := hK (ha () (Set.mem_univ _))
  rw [F_eq] at h'
  obtain ⟨he', hR', -⟩ := h'
  set u := CoupledEndogenous.clip s.2.2 a.1
  have hu : |u| ≤ s.2.2 := CoupledEndogenous.clip_abs hρ
  have hmu : m η v X s.1 ≤ |u| :=
    max_le (abs_nonneg _) (by linarith [(abs_le.mp he').2, le_abs_self u])
  have hpm : 0 ≤ p * max (a.2.1 - s.2.2) 0 := mul_nonneg hp (le_max_right _ _)
  refine ⟨he, hR, hρ, hmu.trans hu, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hmu hκ]

/-- **Sufficient:** respond lazily, set capacity to `d` (buying if needed), then hold. -/
theorem kern_sufficient (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hd : 0 ≤ v - η * X) (hκ : 0 ≤ κ)
    (hg : κ * (v - η * X) + c (v - η * X) ≤ g) {s : ℝ × ℝ × ℝ}
    (he : |s.1| ≤ X) (hR : 0 ≤ s.2.1) (hρ : 0 ≤ s.2.2) (hm : m η v X s.1 ≤ s.2.2)
    (hpay : κ * m η v X s.1 + c s.2.2 + p * max (v - η * X - s.2.2) 0 ≤ s.2.1 + g) :
    s ∈ Kern (upkeepSys η v X κ g p c) := by
  have hI := hold_inv (p := p) (c := c) (g := g) hη0 hη1 hd hκ hg
  refine ⟨insert s (Hold η v X), ⟨?_, ?_⟩, Set.mem_insert _ _⟩
  · rintro t (rfl | ht)
    · exact ⟨he, hR, hρ⟩
    · exact hI.1 ht
  · rintro t (rfl | ht)
    · exact ⟨(m η v X t.1, ⟨v - η * X, hd⟩), fun w _ =>
        Set.mem_insert_of_mem _ (lazy_step hη0 hη1 hd he hm (by linarith))⟩
    · obtain ⟨a, ha⟩ := hI.2 t ht
      exact ⟨a, fun w hw => Set.mem_insert_of_mem _ (ha w hw)⟩

/-- **Exact kernel when resizing is free (`p = 0`).** -/
theorem kern_iff_free (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hd : 0 ≤ v - η * X) (hκ : 0 ≤ κ)
    (hg : κ * (v - η * X) + c (v - η * X) ≤ g) (s : ℝ × ℝ × ℝ) :
    s ∈ Kern (upkeepSys η v X κ g 0 c) ↔
      |s.1| ≤ X ∧ 0 ≤ s.2.1 ∧ 0 ≤ s.2.2 ∧ m η v X s.1 ≤ s.2.2 ∧
        κ * m η v X s.1 + c s.2.2 ≤ s.2.1 + g := by
  refine ⟨kern_necessary hκ le_rfl, fun ⟨he, hR, hρ, hm, hpay⟩ =>
    kern_sufficient hη0 hη1 hd hκ hg he hR hρ hm (by simpa using hpay)⟩

/-- **Exact kernel when capacity already covers the drift (`ρ ≥ d`), any price `p ≥ 0`.** -/
theorem kern_iff_covered (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hd : 0 ≤ v - η * X) (hκ : 0 ≤ κ)
    (hp : 0 ≤ p) (hg : κ * (v - η * X) + c (v - η * X) ≤ g) {s : ℝ × ℝ × ℝ}
    (hcov : v - η * X ≤ s.2.2) :
    s ∈ Kern (upkeepSys η v X κ g p c) ↔
      |s.1| ≤ X ∧ 0 ≤ s.2.1 ∧ m η v X s.1 ≤ s.2.2 ∧
        κ * m η v X s.1 + c s.2.2 ≤ s.2.1 + g := by
  constructor
  · intro hs
    obtain ⟨he, hR, -, hm, hpay⟩ := kern_necessary hκ hp hs
    exact ⟨he, hR, hm, hpay⟩
  · rintro ⟨he, hR, hm, hpay⟩
    refine kern_sufficient hη0 hη1 hd hκ hg he hR (hd.trans hcov) hm ?_
    rw [max_eq_right (by linarith), mul_zero, add_zero]; exact hpay

/-- **Gap bound.** For `p > 0, ρ < d` the two bounds differ only by the purchase `p (d − ρ)`. -/
theorem kern_bracket (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hd : 0 ≤ v - η * X) (hκ : 0 ≤ κ)
    (hp : 0 ≤ p) (hg : κ * (v - η * X) + c (v - η * X) ≤ g) (s : ℝ × ℝ × ℝ) :
    (|s.1| ≤ X ∧ 0 ≤ s.2.1 ∧ 0 ≤ s.2.2 ∧ m η v X s.1 ≤ s.2.2 ∧
        κ * m η v X s.1 + c s.2.2 + p * max (v - η * X - s.2.2) 0 ≤ s.2.1 + g) →
      s ∈ Kern (upkeepSys η v X κ g p c) ∧
    (s ∈ Kern (upkeepSys η v X κ g p c) →
      |s.1| ≤ X ∧ 0 ≤ s.2.1 ∧ 0 ≤ s.2.2 ∧ m η v X s.1 ≤ s.2.2 ∧
        κ * m η v X s.1 + c s.2.2 ≤ s.2.1 + g) := by
  intro ⟨he, hR, hρ, hm, hpay⟩
  exact ⟨kern_sufficient hη0 hη1 hd hκ hg he hR hρ hm hpay, kern_necessary hκ hp⟩

/-- **Empty kernel** when income cannot cover response plus upkeep at the drift. -/
theorem kern_empty {s : ℝ} (hη0 : 0 ≤ η) (hκ : 0 < κ) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hsupp : ∀ y, 0 ≤ y → c (v - η * X) + s * (y - (v - η * X)) ≤ c y)
    (hlt : g < κ * (v - η * X) + c (v - η * X)) :
    Kern (upkeepSys η v X κ g p c) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  exact absurd (upkeep_convex_necessary hη0 hκ hp hs hsupp ⟨x, hx⟩) (not_le.2 hlt)

/-- **Non-empty iff income covers response plus upkeep at the drift** (supporting line at `d`). -/
theorem kern_nonempty_iff {s : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hX : 0 ≤ X) (hd : 0 ≤ v - η * X)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hsupp : ∀ y, 0 ≤ y → c (v - η * X) + s * (y - (v - η * X)) ≤ c y) :
    (Kern (upkeepSys η v X κ g p c)).Nonempty ↔ κ * (v - η * X) + c (v - η * X) ≤ g := by
  refine ⟨upkeep_convex_necessary hη0 hκ hp hs hsupp, fun hg => ⟨(X, 0, v - η * X), ?_⟩⟩
  exact ⟨Hold η v X, hold_inv hη0 hη1 hd hκ.le hg, by simp [Hold, abs_of_nonneg hX]⟩

/-- A state whose one step lands in the kernel is in the kernel. -/
theorem kern_of_step {s : ℝ × ℝ × ℝ} (hK : s ∈ (upkeepSys η v X κ g p c).K)
    (a : ℝ × {j : ℝ // 0 ≤ j}) (ha : (upkeepSys η v X κ g p c).F s a () ∈ Kern (upkeepSys η v X κ g p c)) :
    s ∈ Kern (upkeepSys η v X κ g p c) := by
  obtain ⟨hKs, hstep⟩ := kern_inv (upkeepSys η v X κ g p c)
  refine ⟨insert s (Kern (upkeepSys η v X κ g p c)), ⟨?_, ?_⟩, Set.mem_insert _ _⟩
  · rintro t (rfl | ht)
    · exact hK
    · exact hKs ht
  · rintro t (rfl | ht)
    · exact ⟨a, fun w _ => Set.mem_insert_of_mem _ ha⟩
    · obtain ⟨b, hb⟩ := hstep t ht
      exact ⟨b, fun w hw => Set.mem_insert_of_mem _ (hb w hw)⟩

/-- **The gap is real.** With `η = 0, v = 1, X = 10, κ = 0, g = 1, p = 5, c = 0` the state
`(−10, 3, 0)` fails the buy-now test (`5 > 3 + 1`) but is viable: wait one step, then buy. -/
theorem gap_real :
    ¬ ((0 : ℝ) * m 0 1 10 (-10) + 0 + 5 * max (1 - 0 * 10 - 0) 0 ≤ 3 + 1) ∧
      ((-10 : ℝ), (3 : ℝ), (0 : ℝ)) ∈ Kern (upkeepSys 0 1 10 0 1 5 (fun _ => 0)) := by
  refine ⟨by norm_num, ?_⟩
  have hm : m 0 1 10 (-9) = 0 := by unfold m; norm_num
  refine kern_of_step (a := (0, ⟨0, le_rfl⟩)) ⟨by norm_num, by norm_num, le_rfl⟩ ?_
  have : (upkeepSys 0 1 10 0 1 5 (fun _ => 0)).F ((-10 : ℝ), (3 : ℝ), (0 : ℝ)) (0, ⟨0, le_rfl⟩) () =
      ((-9 : ℝ), (4 : ℝ), (0 : ℝ)) := by
    rw [F_eq, clip_of_abs_le (by norm_num)]; norm_num
  rw [this]
  refine kern_sufficient (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num) le_rfl (by rw [hm]) ?_
  rw [hm]; norm_num

end OWRV.UpkeepKernel
