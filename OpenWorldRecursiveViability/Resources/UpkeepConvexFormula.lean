/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.UpkeepFormula

/-!
# Convex upkeep without decay: exact viability kernel via greedy climb

Closes Open Question 1 (`README.md`) for arbitrary convex, non-decreasing upkeep `c` at `η = 0`,
and proves both boundary counterexamples showing convexity and `η = 0` are individually necessary:

* **`three_slope`**: elementary three-slope inequality for any `ConvexOn ℝ (Set.Icc 0 v) c`.
* **`convex_master`**: key inductive comparison `climb n 0 ρ₁ ≤ δ + climb n R₂ ρ₂` whenever
  `R₂ + p * ρ₂ ≤ p * ρ₁ + m * δ` for any supporting slope `m ∈ [0, p]` of `f(r) = κ r + c r`
  at `ρ₁`. When `ρ₂ < ρ₁`, convexity raises the supporting slope to `max m ((f ρ₁ - f ρ₂)/(ρ₁ - ρ₂))`,
  which remains `≤ p` whenever greedy from `(0, ρ₁)` does not finish in one step.
* **`bellman_step`**: one-step Bellman optimality of the greedy plan (answer fully `u = ρ`, spend
  all available cash on capacity up to `v`) over all admissible controls `(u, ρ')`, including
  downsizing (`ρ' < ρ`) and partial response (`|u| < ρ`).
* **`convex_iff`**: for `η = 0`, `0 ≤ κ`, `0 < p`, `0 ≤ s`, `0 ≤ v`, any convex non-decreasing
  upkeep `c` on `[0, v]`, and `0 ≤ ρ ≤ v`,
    `(e, R, ρ) ∈ Kern (upkeepSys 0 v X κ (κ * v + c v + s) p c)`
    `↔ |e| ≤ X ∧ 0 ≤ R ∧ ∀ n, e + climb κ s p v c n R ρ ≤ X`.
* **`convex_cheap_iff`**: when `p ≤ κ`, the condition simplifies to `|e| ≤ X ∧ 0 ≤ R ∧ e + (v - ρ) ≤ X`.
* **`concave_greedy_fails`**: at `η = 0` with concave non-decreasing upkeep `c r = min (4 * r) 1`,
  state `(0, 0, 0)` is viable (waiting one step avoids high intermediate upkeep, then buying in one
  lump reaches `Hold`), while the greedy climb diverges past `X = 2` at step 4.
* **`convex_decay_greedy_fails`**: with decay `η = 2/3` and strictly convex upkeep `c r = r^2`
  even at zero answer cost (`κ = 0`), state `(-3, 0, 1/2)` is viable in 2 steps by postponing the
  capacity purchase, while the greedy policy exits `|e| ≤ 3` at step 3 (`145/48 > 3`).

Statements about the mathematical model only.
-/

namespace OWRV.UpkeepConvexFormula

open OWRV.RecursiveViability OWRV.UpkeepConvex OWRV.UpkeepKernel OWRV.UpkeepFormula

variable {v X κ s p : ℝ} {c : ℝ → ℝ}

/-- Total per-step cost rate `f(r) = κ r + c(r)` at full response `r`. -/
def costRate (κ : ℝ) (c : ℝ → ℝ) (r : ℝ) : ℝ := κ * r + c r

/-- Three-slope inequality for a convex function on `[0, v]`, written without division. -/
theorem three_slope {a b d : ℝ} (hc : ConvexOn ℝ (Set.Icc 0 v) c)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbd : b ≤ d) (hd : d ≤ v) :
    (c b - c a) * (d - b) ≤ (c d - c b) * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp
  rcases eq_or_lt_of_le hbd with rfl | hbd'
  · simp
  have had : 0 < d - a := by linarith
  have h1 : 0 ≤ (d - b) / (d - a) := div_nonneg (by linarith) had.le
  have h2 : 0 ≤ (b - a) / (d - a) := div_nonneg (by linarith) had.le
  have hsum : (d - b) / (d - a) + (b - a) / (d - a) = 1 := by field_simp; ring
  have hcomb : (d - b) / (d - a) * a + (b - a) / (d - a) * d = b := by field_simp; ring
  have hmem_a : a ∈ Set.Icc 0 v := ⟨ha, by linarith⟩
  have hmem_d : d ∈ Set.Icc 0 v := ⟨by linarith, hd⟩
  have hconv := hc.2 hmem_a hmem_d h1 h2 hsum
  simp only [smul_eq_mul] at hconv
  rw [hcomb] at hconv
  have hmul := mul_le_mul_of_nonneg_right hconv had.le
  have hEq : ((d - b) / (d - a) * c a + (b - a) / (d - a) * c d) * (d - a) =
      (d - b) * c a + (b - a) * c d := by field_simp
  rw [hEq] at hmul
  nlinarith

/-- Three-slope inequality for `costRate κ c`. -/
theorem costRate_three_slope {a b d : ℝ} (hc : ConvexOn ℝ (Set.Icc 0 v) c)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbd : b ≤ d) (hd : d ≤ v) :
    (costRate κ c b - costRate κ c a) * (d - b) ≤
      (costRate κ c d - costRate κ c b) * (b - a) := by
  have h := three_slope hc ha hab hbd hd
  unfold costRate
  nlinarith

/-- One greedy step on `(R, ρ)`: spend all available funds `R + s + f(v) - f(ρ)` on capacity,
capped at `v`. -/
noncomputable def gStep (κ s p v : ℝ) (c : ℝ → ℝ) (R ρ : ℝ) : ℝ × ℝ :=
  if v ≤ ρ then (R, ρ)
  else
    let avail := R + s + (costRate κ c v - costRate κ c ρ)
    if p * (v - ρ) ≤ avail then
      (avail - p * (v - ρ), v)
    else
      (0, ρ + avail / p)

/-- Greedy cumulative error climb over `n` steps from `(R, ρ)`. -/
noncomputable def climb (κ s p v : ℝ) (c : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, R, ρ =>
      if v ≤ ρ then 0
      else (v - ρ) + climb κ s p v c n (gStep κ s p v c R ρ).1 (gStep κ s p v c R ρ).2

theorem climb_nonneg (n : ℕ) (R ρ : ℝ) : 0 ≤ climb κ s p v c n R ρ := by
  induction n generalizing R ρ with
  | zero => simp [climb]
  | succ n ih =>
    unfold climb
    split_ifs with h
    · exact le_rfl
    · have : 0 ≤ v - ρ := by linarith
      linarith [ih (gStep κ s p v c R ρ).1 (gStep κ s p v c R ρ).2]

theorem climb_of_ge (n : ℕ) {R ρ : ℝ} (h : v ≤ ρ) : climb κ s p v c n R ρ = 0 := by
  cases n with
  | zero => rfl
  | succ n => simp [climb, h]

theorem gStep_wealth (hp : 0 < p) {R ρ : ℝ} (hρv : ρ < v) :
    (gStep κ s p v c R ρ).1 + p * (gStep κ s p v c R ρ).2 =
      R + p * ρ + s + (costRate κ c v - costRate κ c ρ) := by
  unfold gStep
  simp only [not_le.mpr hρv, ↓reduceIte]
  split_ifs
  · ring
  · have : p * ((R + s + (costRate κ c v - costRate κ c ρ)) / p) =
        R + s + (costRate κ c v - costRate κ c ρ) := mul_div_cancel₀ _ hp.ne'
    linarith

theorem gStep_nonneg (hκ : 0 ≤ κ) (hp : 0 < p) (hs : 0 ≤ s)
    (hcm : MonotoneOn c (Set.Icc 0 v)) {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (hρv : ρ < v) :
    0 ≤ (gStep κ s p v c R ρ).1 ∧ ρ ≤ (gStep κ s p v c R ρ).2 ∧ (gStep κ s p v c R ρ).2 ≤ v := by
  have hcv : c ρ ≤ c v := hcm ⟨hρ, hρv.le⟩ ⟨by linarith, le_rfl⟩ hρv.le
  have hfv : 0 ≤ costRate κ c v - costRate κ c ρ := by
    unfold costRate; nlinarith
  have hav : 0 ≤ R + s + (costRate κ c v - costRate κ c ρ) := by linarith
  unfold gStep
  simp only [not_le.mpr hρv, ↓reduceIte]
  split_ifs with hb
  · exact ⟨by linarith, hρv.le, le_rfl⟩
  · push Not at hb
    refine ⟨le_rfl, ?_, ?_⟩
    · linarith [div_nonneg hav hp.le]
    · have : (R + s + (costRate κ c v - costRate κ c ρ)) / p < v - ρ := by
        rw [div_lt_iff₀ hp]; linarith
      linarith

/-- **Master comparison lemma for convex upkeep.**
If `m ∈ [0, p]` is a supporting slope of `costRate κ c` at `ρ₁` on `[ρ₁, v]` and
`R₂ + p * ρ₂ ≤ p * ρ₁ + m * δ`, then the greedy climb from `(0, ρ₁)` exceeds the greedy climb
from `(R₂, ρ₂)` by at most `δ`. -/
theorem convex_master (hκ : 0 ≤ κ) (hp : 0 < p) (hs : 0 ≤ s)
    (hcc : ConvexOn ℝ (Set.Icc 0 v) c) (hcm : MonotoneOn c (Set.Icc 0 v)) :
    ∀ n {ρ₁ R₂ ρ₂ δ m : ℝ},
      0 ≤ ρ₁ → ρ₁ ≤ v → 0 ≤ R₂ → 0 ≤ ρ₂ → 0 ≤ δ →
      0 ≤ m → m ≤ p →
      (∀ y, ρ₁ ≤ y → y ≤ v → m * (y - ρ₁) ≤ costRate κ c y - costRate κ c ρ₁) →
      R₂ + p * ρ₂ ≤ p * ρ₁ + m * δ →
      climb κ s p v c n 0 ρ₁ ≤ δ + climb κ s p v c n R₂ ρ₂ := by
  intro n
  induction n with
  | zero =>
    intro ρ₁ R₂ ρ₂ δ m _ _ _ _ hδ _ _ _ _
    simp [climb, hδ]
  | succ n ih =>
    intro ρ₁ R₂ ρ₂ δ m hρ₁ hρ₁v hR₂ hρ₂ hδ hm0 hmp hsupp hwealth
    rcases eq_or_lt_of_le hρ₁v with hEq | hρ₁lt
    · rw [climb_of_ge (n + 1) hEq.ge]
      linarith [climb_nonneg (κ := κ) (s := s) (p := p) (v := v) (c := c) (n + 1) R₂ ρ₂]
    -- Helper: ρ₂ ≤ ρ₁ + δ from wealth bound and m ≤ p
    have hρ₂_le : ρ₂ ≤ ρ₁ + δ := by
      have : p * ρ₂ ≤ p * (ρ₁ + δ) := by nlinarith
      exact le_of_mul_le_mul_left this hp
    -- Case 1: greedy from (0, ρ₁) reaches v in 1 step
    by_cases h1 : p * (v - ρ₁) ≤ s + (costRate κ c v - costRate κ c ρ₁)
    · have h1' : p * (v - ρ₁) ≤ 0 + s + (costRate κ c v - costRate κ c ρ₁) := by linarith
      have hstep1 : gStep κ s p v c 0 ρ₁ =
          (0 + s + (costRate κ c v - costRate κ c ρ₁) - p * (v - ρ₁), v) := by
        unfold gStep
        simp only [not_le.mpr hρ₁lt, h1', ↓reduceIte]
      have hcl1 : climb κ s p v c (n + 1) 0 ρ₁ = v - ρ₁ := by
        rw [climb]
        simp only [not_le.mpr hρ₁lt, ↓reduceIte, hstep1, climb_of_ge n le_rfl, add_zero]
      rw [hcl1]
      rcases le_or_gt v ρ₂ with hv2 | hv2
      · rw [climb_of_ge (n + 1) hv2]
        linarith
      · rw [climb]
        simp only [not_le.mpr hv2, ↓reduceIte]
        linarith [climb_nonneg (κ := κ) (s := s) (p := p) (v := v) (c := c)
          n (gStep κ s p v c R₂ ρ₂).1 (gStep κ s p v c R₂ ρ₂).2]
    -- Case 2: greedy from (0, ρ₁) does NOT reach v in 1 step
    · push Not at h1
      set avail₁ := s + (costRate κ c v - costRate κ c ρ₁)
      set ρ₁' := ρ₁ + avail₁ / p
      have hcv₁ : c ρ₁ ≤ c v := hcm ⟨hρ₁, hρ₁lt.le⟩ ⟨by linarith, le_rfl⟩ hρ₁lt.le
      have hav₁ : 0 ≤ avail₁ := by unfold avail₁ costRate; nlinarith
      have hρ₁_le' : ρ₁ ≤ ρ₁' := by
        unfold ρ₁'; linarith [div_nonneg hav₁ hp.le]
      have hρ₁'_lt : ρ₁' < v := by
        have : avail₁ / p < v - ρ₁ := by rw [div_lt_iff₀ hp]; linarith
        unfold ρ₁'; linarith
      have hpρ₁' : p * ρ₁' = p * ρ₁ + avail₁ := by
        unfold ρ₁'
        have : p * (avail₁ / p) = avail₁ := mul_div_cancel₀ _ hp.ne'
        linarith
      have hstep1 : gStep κ s p v c 0 ρ₁ = (0, ρ₁') := by
        unfold gStep
        simp only [not_le.mpr hρ₁lt, zero_add, ↓reduceIte]
        split_ifs with hc
        · exact absurd hc (not_le.mpr h1)
        · rfl
      have hcl1 : climb κ s p v c (n + 1) 0 ρ₁ = (v - ρ₁) + climb κ s p v c n 0 ρ₁' := by
        rw [climb]
        simp only [not_le.mpr hρ₁lt, ↓reduceIte, hstep1]
      -- Slope m propagates from ρ₁ to ρ₁' by convexity
      have hsupp_m : ∀ y, ρ₁' ≤ y → y ≤ v →
          m * (y - ρ₁') ≤ costRate κ c y - costRate κ c ρ₁' := by
        intro y hy1 hy2
        rcases eq_or_lt_of_le hρ₁_le' with heq | hlt
        · rw [← heq]; exact hsupp y (heq ▸ hy1) hy2
        · have hm1 : m * (ρ₁' - ρ₁) ≤ costRate κ c ρ₁' - costRate κ c ρ₁ :=
            hsupp ρ₁' hρ₁_le' hρ₁'_lt.le
          have h3 := costRate_three_slope (κ := κ) hcc hρ₁ hρ₁_le' hy1 hy2
          have hmul : m * (y - ρ₁') * (ρ₁' - ρ₁) ≤
              (costRate κ c y - costRate κ c ρ₁') * (ρ₁' - ρ₁) := by
            have h1' := mul_le_mul_of_nonneg_right hm1 (sub_nonneg.mpr hy1)
            have hcomm : m * (y - ρ₁') * (ρ₁' - ρ₁) = m * (ρ₁' - ρ₁) * (y - ρ₁') := by ring
            rw [hcomm]; exact h1'.trans h3
          exact le_of_mul_le_mul_right hmul (sub_pos.mpr hlt)
      rw [hcl1]
      -- Subcase 2a: v ≤ ρ₂
      rcases le_or_gt v ρ₂ with hv2 | hv2
      · rw [climb_of_ge (n + 1) hv2, add_zero]
        have hδ' : 0 ≤ δ - (v - ρ₁) := by linarith
        have hw' : 0 + p * v ≤ p * ρ₁' + m * (δ - (v - ρ₁)) := by
          have hv_supp := hsupp v hρ₁lt.le le_rfl
          have : p * v ≤ p * ρ₁ + m * δ := by nlinarith
          unfold avail₁ at hpρ₁'
          linarith only [this, hpρ₁', hs, hv_supp]
        have hih := ih (by linarith) hρ₁'_lt.le le_rfl (by linarith) hδ' hm0 hmp hsupp_m hw'
        rw [climb_of_ge n le_rfl, add_zero] at hih
        linarith
      -- Subcase 2b & 2c: ρ₂ < v
      · rw [climb]
        simp only [not_le.mpr hv2, ↓reduceIte]
        set R₂' := (gStep κ s p v c R₂ ρ₂).1
        set ρ₂' := (gStep κ s p v c R₂ ρ₂).2
        obtain ⟨hR₂', _, hρ₂'v⟩ := gStep_nonneg hκ hp hs hcm hR₂ hρ₂ hv2
        have hρ₂'0 : 0 ≤ ρ₂' := hρ₂.trans (gStep_nonneg hκ hp hs hcm hR₂ hρ₂ hv2).2.1
        have hw2 : R₂' + p * ρ₂' = R₂ + p * ρ₂ + s + (costRate κ c v - costRate κ c ρ₂) :=
          gStep_wealth hp hv2
        set δ' := δ + (ρ₁ - ρ₂)
        have hδ' : 0 ≤ δ' := by unfold δ'; linarith
        rcases le_or_gt ρ₁ ρ₂ with h12 | h21
        · -- Subcase 2b: ρ₁ ≤ ρ₂ < v — keep slope m
          have hw' : R₂' + p * ρ₂' ≤ p * ρ₁' + m * δ' := by
            have h12_supp := hsupp ρ₂ h12 hv2.le
            unfold δ' avail₁ at *
            linarith only [hwealth, hw2, hpρ₁', h12_supp]
          have hih := ih (by linarith) hρ₁'_lt.le hR₂' hρ₂'0 hδ' hm0 hmp hsupp_m hw'
          unfold δ' at hih
          linarith
        · -- Subcase 2c: ρ₂ < ρ₁ < v — raise slope to m' = max m ((f ρ₁ - f ρ₂)/(ρ₁ - ρ₂))
          set q := (costRate κ c ρ₁ - costRate κ c ρ₂) / (ρ₁ - ρ₂)
          set m' := max m q
          have hdiff : 0 < ρ₁ - ρ₂ := by linarith
          have hq_mul : q * (ρ₁ - ρ₂) = costRate κ c ρ₁ - costRate κ c ρ₂ :=
            div_mul_cancel₀ _ hdiff.ne'
          have hq_nonneg : 0 ≤ q := by
            have hcm12 : c ρ₂ ≤ c ρ₁ := hcm ⟨hρ₂, hv2.le⟩ ⟨hρ₁, hρ₁lt.le⟩ h21.le
            apply div_nonneg _ hdiff.le
            unfold costRate; nlinarith
          have hq_le_p : q ≤ p := by
            have h3 := costRate_three_slope (κ := κ) hcc hρ₂ h21.le hρ₁lt.le le_rfl
            have hf_lt : costRate κ c v - costRate κ c ρ₁ < p * (v - ρ₁) := by
              unfold avail₁ at h1; linarith
            have hv1 : 0 < v - ρ₁ := by linarith
            have hstep : q * ((ρ₁ - ρ₂) * (v - ρ₁)) ≤ p * ((ρ₁ - ρ₂) * (v - ρ₁)) := by
              have h1' : q * (ρ₁ - ρ₂) * (v - ρ₁) ≤ p * (v - ρ₁) * (ρ₁ - ρ₂) := by
                rw [hq_mul]
                exact h3.trans (mul_le_mul_of_nonneg_right hf_lt.le hdiff.le)
              linarith only [h1']
            exact le_of_mul_le_mul_right hstep (mul_pos hdiff hv1)
          have hm'0 : 0 ≤ m' := le_trans hm0 (le_max_left _ _)
          have hm'p : m' ≤ p := max_le hmp hq_le_p
          have hsupp_q : ∀ y, ρ₁' ≤ y → y ≤ v →
              q * (y - ρ₁') ≤ costRate κ c y - costRate κ c ρ₁' := by
            intro y hy1 hy2
            rcases eq_or_lt_of_le hρ₁_le' with heq | hlt
            · rw [← heq]
              have h3 := costRate_three_slope (κ := κ) hcc hρ₂ h21.le (heq ▸ hy1) hy2
              have hmul : q * (y - ρ₁) * (ρ₁ - ρ₂) ≤
                  (costRate κ c y - costRate κ c ρ₁) * (ρ₁ - ρ₂) := by
                have hcomm : q * (y - ρ₁) * (ρ₁ - ρ₂) = q * (ρ₁ - ρ₂) * (y - ρ₁) := by ring
                rw [hcomm, hq_mul]; exact h3
              exact le_of_mul_le_mul_right hmul hdiff
            · have h3a := costRate_three_slope (κ := κ) hcc hρ₂ h21.le hρ₁_le' hρ₁'_lt.le
              have hq1 : q * (ρ₁' - ρ₁) ≤ costRate κ c ρ₁' - costRate κ c ρ₁ := by
                have hmul : q * (ρ₁' - ρ₁) * (ρ₁ - ρ₂) ≤
                    (costRate κ c ρ₁' - costRate κ c ρ₁) * (ρ₁ - ρ₂) := by
                  have hcomm : q * (ρ₁' - ρ₁) * (ρ₁ - ρ₂) = q * (ρ₁ - ρ₂) * (ρ₁' - ρ₁) := by ring
                  rw [hcomm, hq_mul]; exact h3a
                exact le_of_mul_le_mul_right hmul hdiff
              have h3b := costRate_three_slope (κ := κ) hcc hρ₁ hρ₁_le' hy1 hy2
              have hmul : q * (y - ρ₁') * (ρ₁' - ρ₁) ≤
                  (costRate κ c y - costRate κ c ρ₁') * (ρ₁' - ρ₁) := by
                have h1' := mul_le_mul_of_nonneg_right hq1 (sub_nonneg.mpr hy1)
                have hcomm : q * (y - ρ₁') * (ρ₁' - ρ₁) = q * (ρ₁' - ρ₁) * (y - ρ₁') := by ring
                rw [hcomm]; exact h1'.trans h3b
              exact le_of_mul_le_mul_right hmul (sub_pos.mpr hlt)
          have hsupp_m' : ∀ y, ρ₁' ≤ y → y ≤ v →
              m' * (y - ρ₁') ≤ costRate κ c y - costRate κ c ρ₁' := by
            intro y hy1 hy2
            unfold m'
            rcases le_total m q with hmq | hqm
            · rw [max_eq_right hmq]; exact hsupp_q y hy1 hy2
            · rw [max_eq_left hqm]; exact hsupp_m y hy1 hy2
          have hw' : R₂' + p * ρ₂' ≤ p * ρ₁' + m' * δ' := by
            have hm_le : m * δ ≤ m' * δ := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ
            have hq_le : q * (ρ₁ - ρ₂) ≤ m' * (ρ₁ - ρ₂) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hdiff.le
            have hmd : m' * δ' = m' * δ + m' * (ρ₁ - ρ₂) := by unfold δ'; ring
            unfold avail₁ at hpρ₁'
            linarith only [hwealth, hw2, hpρ₁', hq_mul, hm_le, hq_le, hmd]
          have hih := ih (by linarith) hρ₁'_lt.le hR₂' hρ₂'0 hδ' hm'0 hm'p hsupp_m' hw'
          unfold δ' at hih
          linarith

/-- **One-step Bellman optimality of the greedy plan** for any convex non-decreasing upkeep. -/
theorem bellman_step (hκ : 0 ≤ κ) (hp : 0 < p) (hs : 0 ≤ s)
    (hcc : ConvexOn ℝ (Set.Icc 0 v) c) (hcm : MonotoneOn c (Set.Icc 0 v))
    (n : ℕ) {R ρ u ρ' : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (hρv : ρ < v)
    (hu : |u| ≤ ρ) (hρ' : 0 ≤ ρ')
    (hR' : 0 ≤ R + (κ * v + c v + s) - κ * |u| - c ρ - p * max (ρ' - ρ) 0) :
    climb κ s p v c (n + 1) R ρ ≤
      (v - u) + climb κ s p v c n
        (R + (κ * v + c v + s) - κ * |u| - c ρ - p * max (ρ' - ρ) 0) ρ' := by
  set R' := R + (κ * v + c v + s) - κ * |u| - c ρ - p * max (ρ' - ρ) 0
  have hu_le : u ≤ ρ := (le_abs_self u).trans hu
  -- Case 1: greedy reaches v in 1 step
  by_cases h1 : p * (v - ρ) ≤ R + s + (costRate κ c v - costRate κ c ρ)
  · have hstep : gStep κ s p v c R ρ =
        (R + s + (costRate κ c v - costRate κ c ρ) - p * (v - ρ), v) := by
      unfold gStep
      simp only [not_le.mpr hρv, h1, ↓reduceIte]
    rw [climb]
    simp only [not_le.mpr hρv, ↓reduceIte, hstep, climb_of_ge n le_rfl, add_zero]
    linarith [climb_nonneg (κ := κ) (s := s) (p := p) (v := v) (c := c) n R' ρ']
  -- Case 2: greedy does not reach v in 1 step
  · push Not at h1
    set avail := R + s + (costRate κ c v - costRate κ c ρ)
    set ρg := ρ + avail / p
    have hcv : c ρ ≤ c v := hcm ⟨hρ, hρv.le⟩ ⟨by linarith, le_rfl⟩ hρv.le
    have hav : 0 ≤ avail := by unfold avail costRate; nlinarith
    have hρg_ge : ρ ≤ ρg := by unfold ρg; linarith [div_nonneg hav hp.le]
    have hρg_lt : ρg < v := by
      have : avail / p < v - ρ := by rw [div_lt_iff₀ hp]; linarith
      unfold ρg; linarith
    have hpρg : p * ρg = p * ρ + avail := by
      unfold ρg
      have : p * (avail / p) = avail := mul_div_cancel₀ _ hp.ne'
      linarith
    have hstep : gStep κ s p v c R ρ = (0, ρg) := by
      unfold gStep
      simp only [not_le.mpr hρv, ↓reduceIte]
      split_ifs with hc
      · exact absurd hc (not_le.mpr h1)
      · rfl
    -- Automatically κ ≤ p because κ(v - ρ) ≤ avail < p(v - ρ)
    have hκp : κ ≤ p := by
      have : κ * (v - ρ) < p * (v - ρ) := by unfold avail costRate at h1; nlinarith
      have hvρ : 0 < v - ρ := by linarith
      nlinarith
    set δ := ρ - |u|
    have hδ : 0 ≤ δ := by unfold δ; linarith
    have hw : R' + p * ρ' ≤ p * ρg + κ * δ := by
      have hmax : ρ' - ρ ≤ max (ρ' - ρ) 0 := le_max_left _ _
      have hpm : p * (ρ' - ρ) ≤ p * max (ρ' - ρ) 0 := mul_le_mul_of_nonneg_left hmax hp.le
      unfold R' δ avail costRate at *
      linarith
    have hsupp_κ : ∀ y, ρg ≤ y → y ≤ v →
        κ * (y - ρg) ≤ costRate κ c y - costRate κ c ρg := by
      intro y hy1 hy2
      have hcy : c ρg ≤ c y := hcm ⟨by linarith, hρg_lt.le⟩ ⟨by linarith, hy2⟩ hy1
      unfold costRate; linarith
    have hm := convex_master hκ hp hs hcc hcm n (by linarith) hρg_lt.le hR' hρ' hδ hκ hκp
      hsupp_κ hw
    rw [climb]
    simp only [not_le.mpr hρv, ↓reduceIte, hstep]
    have habs : u ≤ |u| := le_abs_self u
    unfold δ at hm
    linarith

/-- **Necessity for convex non-decreasing upkeep at `η = 0`.** -/
theorem convex_necessary (hκ : 0 ≤ κ) (hp : 0 < p) (hs : 0 ≤ s)
    (hcc : ConvexOn ℝ (Set.Icc 0 v) c) (hcm : MonotoneOn c (Set.Icc 0 v)) :
    ∀ n {e R ρ : ℝ},
      (e, R, ρ) ∈ Kern (upkeepSys 0 v X κ (κ * v + c v + s) p c) →
      e + climb κ s p v c n R ρ ≤ X := by
  intro n
  induction n with
  | zero =>
    intro e R ρ hK
    have h := (kern_inv _).1 hK
    simp only [climb, add_zero]
    exact (abs_le.mp h.1).2
  | succ n ih =>
    intro e R ρ hK
    have hmem := (kern_inv _).1 hK
    rcases le_or_gt v ρ with hvρ | hvρ
    · rw [climb_of_ge (n + 1) hvρ, add_zero]
      exact (abs_le.mp hmem.1).2
    · obtain ⟨a, ha⟩ := (kern_inv _).2 (e, R, ρ) hK
      have hnext := ha () (Set.mem_univ _)
      have hnextK := (kern_inv _).1 hnext
      set u := CoupledEndogenous.clip ρ a.1
      have hu : |u| ≤ ρ := CoupledEndogenous.clip_abs hmem.2.2
      have hstep_eq : (upkeepSys 0 v X κ (κ * v + c v + s) p c).F (e, R, ρ) a () =
          (e + v - u,
            R + (κ * v + c v + s) - κ * |u| - c ρ - p * max (a.2.1 - ρ) 0,
            a.2.1) := by
        rw [F_eq]; simp [u]
      rw [hstep_eq] at hnext hnextK
      have hih := ih hnext
      have hb := bellman_step hκ hp hs hcc hcm n hmem.2.1 hmem.2.2 hvρ hu a.2.2 hnextK.2.1
      linarith

/-- **Sufficiency for convex non-decreasing upkeep at `η = 0`** (the greedy plan stays viable). -/
theorem convex_sufficient (hκ : 0 ≤ κ) (hp : 0 < p) (hs : 0 ≤ s) (hv : 0 ≤ v)
    (hcm : MonotoneOn c (Set.Icc 0 v)) {e R ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρv : ρ ≤ v) (he : |e| ≤ X) (hR : 0 ≤ R)
    (hcond : ∀ n, e + climb κ s p v c n R ρ ≤ X) :
    (e, R, ρ) ∈ Kern (upkeepSys 0 v X κ (κ * v + c v + s) p c) := by
  set U := upkeepSys 0 v X κ (κ * v + c v + s) p c
  have hhold : Inv U (Hold 0 v X) :=
    hold_inv le_rfl zero_le_one (by simpa using hv) hκ (by simp; linarith)
  have hHK : Hold 0 v X ⊆ Kern U := fun x hx => ⟨_, hhold, hx⟩
  let C : Set (ℝ × ℝ × ℝ) := {x | 0 ≤ x.2.2 ∧ x.2.2 ≤ v ∧ |x.1| ≤ X ∧ 0 ≤ x.2.1 ∧
    ∀ n, x.1 + climb κ s p v c n x.2.1 x.2.2 ≤ X}
  suffices hD : Inv U (C ∪ Kern U) from ⟨_, hD, Or.inl ⟨hρ, hρv, he, hR, hcond⟩⟩
  refine ⟨?_, ?_⟩
  · rintro x (hx | hx)
    exacts [⟨hx.2.2.1, hx.2.2.2.1, hx.1⟩, (kern_inv U).1 hx]
  rintro ⟨e, R, ρ⟩ (⟨hρ, hρv, he, hR, hcond⟩ | hx)
  rotate_left
  · obtain ⟨a, ha⟩ := (kern_inv U).2 _ hx
    exact ⟨a, fun w hw => Or.inr (ha w hw)⟩
  simp only at hρ hρv he hR hcond
  rcases eq_or_lt_of_le hρv with hEq | hρlt
  · have hHold : (e, R, ρ) ∈ Hold 0 v X := ⟨he, hR, by simp [hEq]⟩
    obtain ⟨a, ha⟩ := (kern_inv U).2 _ (hHK hHold)
    exact ⟨a, fun w hw => Or.inr (ha w hw)⟩
  · have hc_clip : CoupledEndogenous.clip ρ ρ = ρ := clip_of_abs_le (by rw [abs_of_nonneg hρ])
    have h1 := hcond 1
    rw [climb] at h1
    simp only [not_le.mpr hρlt, ↓reduceIte, climb, add_zero] at h1
    have heb : |e + v - ρ| ≤ X := by
      rw [abs_le]; constructor <;> linarith [neg_abs_le e]
    set R' := (gStep κ s p v c R ρ).1
    set ρ' := (gStep κ s p v c R ρ).2
    obtain ⟨hR', hρ_le', hρ'_le⟩ := gStep_nonneg hκ hp hs hcm hR hρ hρlt
    have hρ'0 : 0 ≤ ρ' := hρ.trans hρ_le'
    have hF : U.F (e, R, ρ) (ρ, ⟨ρ', hρ'0⟩) () = (e + v - ρ, R', ρ') := by
      rw [F_eq]
      simp only [hc_clip, abs_of_nonneg hρ, sub_zero, one_mul]
      have hmax : max (ρ' - ρ) 0 = ρ' - ρ := max_eq_left (sub_nonneg.mpr hρ_le')
      ext
      · simp
      · dsimp only
        rw [hmax]
        have hw := gStep_wealth (κ := κ) (s := s) (v := v) (c := c) (R := R) hp hρlt
        show R + (κ * v + c v + s) - κ * ρ - c ρ - p * (ρ' - ρ) = R'
        unfold costRate at hw
        dsimp only [R', ρ']
        linarith
      · simp
    by_cases hb : p * (v - ρ) ≤ R + s + (costRate κ c v - costRate κ c ρ)
    · have hρ'v : ρ' = v := by
        unfold ρ' gStep
        simp only [not_le.mpr hρlt, hb, ↓reduceIte]
      refine ⟨(ρ, ⟨ρ', hρ'0⟩), fun _ _ => Or.inr (hHK ?_)⟩
      rw [hF]
      exact ⟨heb, hR', by simp [hρ'v]⟩
    · refine ⟨(ρ, ⟨ρ', hρ'0⟩), fun _ _ => Or.inl ?_⟩
      rw [hF]
      refine ⟨hρ'0, hρ'_le, heb, hR', fun n => ?_⟩
      have hn := hcond (n + 1)
      rw [climb] at hn
      simp only [not_le.mpr hρlt, ↓reduceIte] at hn
      show e + v - ρ + climb κ s p v c n R' ρ' ≤ X
      linarith

/-- **Exact viability kernel for arbitrary convex non-decreasing upkeep without decay.**
Closes Open Question 1 for `η = 0`: the greedy plan is exact across all convex non-decreasing
upkeep functions `c` (no differentiability or linearity required). -/
theorem convex_iff (hκ : 0 ≤ κ) (hp : 0 < p) (hs : 0 ≤ s) (hv : 0 ≤ v)
    (hcc : ConvexOn ℝ (Set.Icc 0 v) c) (hcm : MonotoneOn c (Set.Icc 0 v))
    {e R ρ : ℝ} (hρ : 0 ≤ ρ) (hρv : ρ ≤ v) :
    (e, R, ρ) ∈ Kern (upkeepSys 0 v X κ (κ * v + c v + s) p c) ↔
      |e| ≤ X ∧ 0 ≤ R ∧ ∀ n, e + climb κ s p v c n R ρ ≤ X := by
  constructor
  · intro hK
    have hm := (kern_inv _).1 hK
    exact ⟨hm.1, hm.2.1, fun n => convex_necessary hκ hp hs hcc hcm n hK⟩
  · rintro ⟨he, hR, hcond⟩
    exact convex_sufficient hκ hp hs hv hcm hρ hρv he hR hcond

/-- **Cheap capacity (`p ≤ κ`) with convex non-decreasing upkeep:** one step reaches `v`, so the
kernel simplifies to `|e| ≤ X ∧ 0 ≤ R ∧ e + (v - ρ) ≤ X`. -/
theorem convex_cheap_iff (hκ : 0 ≤ κ) (hpk : p ≤ κ) (hp : 0 < p) (hs : 0 ≤ s) (hv : 0 ≤ v)
    (hcc : ConvexOn ℝ (Set.Icc 0 v) c) (hcm : MonotoneOn c (Set.Icc 0 v))
    {e R ρ : ℝ} (hρ : 0 ≤ ρ) (hρv : ρ ≤ v) :
    (e, R, ρ) ∈ Kern (upkeepSys 0 v X κ (κ * v + c v + s) p c) ↔
      |e| ≤ X ∧ 0 ≤ R ∧ e + (v - ρ) ≤ X := by
  rw [convex_iff hκ hp hs hv hcc hcm hρ hρv]
  refine ⟨fun ⟨he, hR, hcond⟩ => ⟨he, hR, ?_⟩, fun ⟨he, hR, h1⟩ => ⟨he, hR, fun n => ?_⟩⟩
  · rcases eq_or_lt_of_le hρv with hEq | hlt
    · linarith [(abs_le.mp he).2]
    · have hc1 := hcond 1
      rw [climb] at hc1
      simp only [not_le.mpr hlt, ↓reduceIte, climb, add_zero] at hc1
      exact hc1
  · cases n with
    | zero => simp [climb]; exact (abs_le.mp he).2
    | succ n =>
      rcases eq_or_lt_of_le hρv with hEq | hlt
      · rw [climb_of_ge (n + 1) hEq.ge, add_zero]; exact (abs_le.mp he).2
      · have hcv : c ρ ≤ c v := hcm ⟨hρ, hlt.le⟩ ⟨hv, le_rfl⟩ hlt.le
        have hbuy : p * (v - ρ) ≤ R + s + (costRate κ c v - costRate κ c ρ) := by
          unfold costRate
          nlinarith [mul_le_mul_of_nonneg_right hpk (by linarith : 0 ≤ v - ρ)]
        have hstep : (gStep κ s p v c R ρ).2 = v := by
          unfold gStep; simp only [not_le.mpr hlt, hbuy, ↓reduceIte]
        rw [climb]
        simp only [not_le.mpr hlt, ↓reduceIte, hstep, climb_of_ge n le_rfl, add_zero]
        exact h1

/-! ### Counterexample 1: Concave upkeep breaks greedy optimality even at `η = 0` -/

/-- Concave, non-decreasing upkeep `c(r) = min (4 * r) 1`. -/
noncomputable def concaveC (r : ℝ) : ℝ := min (4 * r) 1

theorem concaveC_concave : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) concaveC := by
  refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab => ?_⟩
  unfold concaveC
  simp only [smul_eq_mul]
  refine le_min ?_ ?_
  · have h1 : min (4 * x) 1 ≤ 4 * x := min_le_left _ _
    have h2 : min (4 * y) 1 ≤ 4 * y := min_le_left _ _
    nlinarith
  · have h1 : min (4 * x) 1 ≤ 1 := min_le_right _ _
    have h2 : min (4 * y) 1 ≤ 1 := min_le_right _ _
    nlinarith

theorem concaveC_mono : MonotoneOn concaveC (Set.Icc (0 : ℝ) 1) := by
  intro x _ y _ hxy
  unfold concaveC
  exact min_le_min_right 1 (by linarith)

/-- **Convexity is essential even at `η = 0`.**
For concave non-decreasing upkeep `c(r) = min (4r) 1` (`v = 1, X = 2, κ = 0, p = 2, s = 0, g = 1`),
`(0, 0, 0)` is viable (wait one step at `ρ = 0`, saving `R = 1`, then buy `ρ = 1` in one lump),
while the greedy climb exceeds `X = 2` at step 4 (`5/2 > 2`, and in fact diverges). -/
theorem concave_greedy_fails :
    ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈
      Kern (upkeepSys 0 1 2 0 (0 * 1 + concaveC 1 + 0) 2 concaveC) ∧
    (2 : ℝ) < 0 + climb 0 0 2 1 concaveC 4 0 0 := by
  set U := upkeepSys 0 1 2 0 (0 * 1 + concaveC 1 + 0) 2 concaveC
  have hc0 : concaveC 0 = 0 := by unfold concaveC; norm_num
  have hc1 : concaveC 1 = 1 := by unfold concaveC; norm_num
  have hc_half : concaveC (1 / 2) = 1 := by unfold concaveC; norm_num
  have hhold : Inv U (Hold 0 1 2) :=
    hold_inv le_rfl zero_le_one (by norm_num) le_rfl (by simp only [sub_zero, zero_mul, zero_add, add_zero]; exact le_rfl)
  have hHK : Hold 0 1 2 ⊆ Kern U := fun x hx => ⟨_, hhold, hx⟩
  constructor
  · -- Viable in 2 steps: (0,0,0) -> (1,1,0) -> (2,0,1) ∈ Hold
    have hcl : CoupledEndogenous.clip (0 : ℝ) 0 = 0 := clip_of_abs_le (by norm_num)
    have hF2 : U.F (1, 1, 0) (0, ⟨1, by norm_num⟩) () = (2, 0, 1) := by
      rw [F_eq, hcl, hc0, hc1]; norm_num
    have hF1 : U.F (0, 0, 0) (0, ⟨0, le_rfl⟩) () = (1, 1, 0) := by
      rw [F_eq, hcl, hc0, hc1]; norm_num
    have hstep2 : ((1 : ℝ), (1 : ℝ), (0 : ℝ)) ∈ Kern U := by
      refine kern_of_step ⟨by norm_num, by norm_num, le_rfl⟩ (0, ⟨1, by norm_num⟩) (hHK ?_)
      rw [hF2]
      exact ⟨by norm_num, le_rfl, by norm_num⟩
    refine kern_of_step ⟨by norm_num, le_rfl, le_rfl⟩ (0, ⟨0, le_rfl⟩) ?_
    rw [hF1]
    exact hstep2
  · -- Greedy gets trapped at ρ = 1/2 forever: climb 4 0 0 = 1 + 1/2 + 1/2 + 1/2 = 5/2 > 2
    have hg0 : gStep 0 0 2 1 concaveC 0 0 = (0, 1 / 2) := by
      unfold gStep costRate
      rw [hc0, hc1]; norm_num
    have hg_half : gStep 0 0 2 1 concaveC 0 (1 / 2) = (0, 1 / 2) := by
      unfold gStep costRate
      rw [hc_half, hc1]; norm_num
    have hcl : climb 0 0 2 1 concaveC 4 0 0 = 5 / 2 := by
      simp only [climb, hg0, hg_half]
      norm_num
    rw [hcl]
    norm_num

/-! ### Counterexample 2: Decay `η > 0` breaks greedy optimality even for strictly convex `c(r) = r^2` -/

/-- Strictly convex quadratic upkeep `c(r) = r^2`. -/
def quadC (r : ℝ) : ℝ := r ^ 2

theorem quadC_convex : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) quadC := by
  refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab => ?_⟩
  unfold quadC
  simp only [smul_eq_mul]
  have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    have hb' : b = 1 - a := by linarith
    rw [hb']; ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

theorem quadC_mono : MonotoneOn quadC (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  unfold quadC
  nlinarith [hx.1, hy.1]

/-- One greedy step under decay `η` toward drift `d = v - η X`: answer fully `u = ρ` and spend
all available reserve on capacity up to `d`. -/
noncomputable def greedyDecayStep (η v X κ g p : ℝ) (c : ℝ → ℝ) (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let d := v - η * X
  let avail := s.2.1 + g - κ * s.2.2 - c s.2.2
  let buy := min (max (d - s.2.2) 0) (max avail 0 / p)
  ((1 - η) * s.1 + v - s.2.2, avail - p * buy, s.2.2 + buy)

/-- **No-decay (`η = 0`) is essential even for strictly convex upkeep `c(r) = r^2` and `κ = 0`.**
With `η = 2/3, v = 3, X = 3, d = 1, κ = 0, p = 3, g = 1`:
* `(-3, 0, 1/2)` is viable (keep `ρ = 1/2` on step 0 to save upkeep `1/4`, then buy to `ρ = 1`
  on step 1 and enter `Hold (2/3) 3 3`);
* the greedy policy buys to `3/4` on step 0, pays higher convex upkeep `9/16` on step 1, buys only
  to `43/48`, and breaches `|e| ≤ 3` at step 3 (`e₃ = 145/48 > 3`). -/
theorem convex_decay_greedy_fails :
    ((-3 : ℝ), (0 : ℝ), (1 / 2 : ℝ)) ∈ Kern (upkeepSys (2 / 3) 3 3 0 1 3 quadC) ∧
    (3 : ℝ) < ((greedyDecayStep (2 / 3) 3 3 0 1 3 quadC)^[3] (-3, 0, 1 / 2)).1 := by
  set U := upkeepSys (2 / 3) 3 3 0 1 3 quadC
  have hhold : Inv U (Hold (2 / 3) 3 3) :=
    hold_inv (by norm_num) (by norm_num) (by norm_num) le_rfl (by unfold quadC; norm_num)
  have hHK : Hold (2 / 3) 3 3 ⊆ Kern U := fun x hx => ⟨_, hhold, hx⟩
  constructor
  · -- Viable in 2 steps: (-3, 0, 1/2) -> (3/2, 3/4, 1/2) -> (3, 0, 1) ∈ Hold
    have hcl : CoupledEndogenous.clip (1 / 2 : ℝ) (1 / 2) = 1 / 2 :=
      clip_of_abs_le (by norm_num)
    have hF2 : U.F (3 / 2, 3 / 4, 1 / 2) (1 / 2, ⟨1, by norm_num⟩) () = (3, 0, 1) := by
      rw [F_eq, hcl]; unfold quadC; norm_num
    have hF1 : U.F (-3, 0, 1 / 2) (1 / 2, ⟨1 / 2, by norm_num⟩) () = (3 / 2, 3 / 4, 1 / 2) := by
      rw [F_eq, hcl]; unfold quadC; norm_num
    have hstep2 : ((3 / 2 : ℝ), (3 / 4 : ℝ), (1 / 2 : ℝ)) ∈ Kern U := by
      refine kern_of_step ⟨by norm_num, by norm_num, by norm_num⟩
        (1 / 2, ⟨1, by norm_num⟩) (hHK ?_)
      rw [hF2]
      exact ⟨by norm_num, le_rfl, by norm_num⟩
    refine kern_of_step ⟨by norm_num, le_rfl, by norm_num⟩
      (1 / 2, ⟨1 / 2, by norm_num⟩) ?_
    rw [hF1]
    exact hstep2
  · -- Greedy exits the band at step 3: e₃ = 145 / 48 > 3
    have h1 : greedyDecayStep (2 / 3) 3 3 0 1 3 quadC (-3, 0, 1 / 2) = (3 / 2, 0, 3 / 4) := by
      unfold greedyDecayStep quadC; norm_num
    have h2 : greedyDecayStep (2 / 3) 3 3 0 1 3 quadC (3 / 2, 0, 3 / 4) = (11 / 4, 0, 43 / 48) := by
      unfold greedyDecayStep quadC; norm_num
    have h3 : (greedyDecayStep (2 / 3) 3 3 0 1 3 quadC (11 / 4, 0, 43 / 48)).1 = 145 / 48 := by
      unfold greedyDecayStep quadC; norm_num
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, h1, h2, h3]
    norm_num

end OWRV.UpkeepConvexFormula
