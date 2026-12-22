/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.AdaptiveSense

/-!
# Linear income: closed-form conditions, and three readings

`Integrated` is stated for any income rule `G`. Here income is linear in served demand,
`G v = g₀ + g₁ v`, and demand stays in `[lo, hi]` with at most `N` components. Then every budget
condition of `integrated_survival` reduces to explicit inequalities in seven quantities:

* `lin_survival`: if `g₁ ≥ κ`, the worst matched surplus `g₀ + (g₁ - κ) lo - c N - σ` is
  nonnegative, and `T₀` matched steps at that surplus cover `W + 1` blind steps at the worst blind
  surplus `g₀ + g₁ lo - κ hi - c N - σ`, the agent has the failure bound for every demand path and
  every component schedule in range.
* `lin_fixed_fails`: if `g₀ + g₁ lo < κ hi + c m + σ` (the high capacity is unaffordable at low
  demand), every fixed capacity fails in one of the two worlds.
* `lin_adapt_needed`: the two together: the same agent has the bound while no fixed preparation
  survives both worlds.
* `lin_no_adapt_needed`: if instead `κ hi + c m + σ ≤ g₀ + g₁ lo`, holding the high capacity forever
  is safe in both worlds — there is nothing to detect.

So the model sorts systems by one inequality: `g₀ + g₁ lo` against `κ hi + c m + σ`.

**Readings.** The same seven quantities can be read in three kinds of system. The readings are
interpretations, not measurements; no data is used here.

| quantity | cell (diauxic shift) | firm | public agency |
|---|---|---|---|
| `v` demand | flux of the available substrate | orders | caseload |
| `k` capacity | enzyme level for that substrate | staff / plant | caseworkers |
| `g₁` | yield per unit flux | margin per order | appropriation per case |
| `g₀` | income independent of the switch | fixed revenue | base budget |
| `κ` | synthesis and upkeep per enzyme unit | cost per capacity unit | salary per caseworker |
| `c`, `n` | cost per expressed pathway | fixed cost per product line | overhead per mandated program |
| `σ` | cost of the regulator / sensor | market research | statistics and audits |
| reserve | stored energy | cash | budget balance |
| `X` | tolerable unprocessed load | backlog limit | backlog limit |

The prediction for each reading: where `κ hi + c m + σ ≤ g₀ + g₁ lo` the system can keep full
capacity and has no use for sensing; where the reverse holds it must sense and switch, and sensing
too often or too rarely fails (`AdaptiveSense`). Whether any real system satisfies the model's
assumptions, and whether this sorting matches what is observed, is untested.
-/

namespace OWRV.Domains

open OWRV.AgentChain OWRV.AnytimeChain OWRV.Integrated

/-- Parameters with linear income. -/
noncomputable def linP (v : ℕ → ℝ) (n : ℕ → ℕ) (g₀ g₁ κ c σ X : ℝ) : Params where
  v := v
  n := n
  G w := g₀ + g₁ * w
  κ := κ
  c := c
  σ := σ
  X := X

variable {v : ℕ → ℝ} {n : ℕ → ℕ} {g₀ g₁ κ c σ X : ℝ}

theorem lin_a (i : ℕ) :
    a (linP v n g₀ g₁ κ c σ X) i = g₀ + (g₁ - κ) * v i - c * n i - σ := by
  unfold a surplus linP; ring

theorem lin_b (i : ℕ) :
    b (linP v n g₀ g₁ κ c σ X) i = g₀ + g₁ * v (i + 1) - κ * v i - c * n (i + 1) - σ := by
  unfold b surplus linP; ring

/-- **Closed-form survival** for linear income. -/
theorem lin_survival {Ω : Type*} [Fintype Ω] {T₀ W N : ℕ} {lo hi D : ℝ} (hT : 1 ≤ T₀)
    (hv : ∀ i, lo ≤ v i ∧ v i ≤ hi) (hn : ∀ i, n i ≤ N) (hκ : 0 ≤ κ) (hg : κ ≤ g₁) (hc : 0 ≤ c)
    (hD : ∀ i, |v (i + 1) - v i| ≤ D) (hBX : (W + 1 : ℕ) * D ≤ X)
    (ha0 : 0 ≤ g₀ + (g₁ - κ) * lo - c * N - σ)
    (hab : 0 ≤ T₀ * (g₀ + (g₁ - κ) * lo - c * N - σ) +
      (W + 1 : ℕ) * min (g₀ + g₁ * lo - κ * hi - c * N - σ) 0)
    {s₀ : ℝ × ℝ} (h0 : |s₀.1| ≤ (W + 1 : ℕ) * D ∧ 0 ≤ s₀.2)
    (es : List (Epoch Ω)) (hes : ∀ e ∈ es, Good e ∧ e.W = W ∧ e.T = T₀) :
    chainL (agentLoss (agent (linP v n g₀ g₁ κ c σ X)) T₀ (W + 1) s₀) es [] [] ≤
      (es.map bound).sum := by
  have hN : ∀ i, c * (n i : ℝ) ≤ c * N := fun i =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast hn i) hc
  have ha : ∀ i, g₀ + (g₁ - κ) * lo - c * N - σ ≤ a (linP v n g₀ g₁ κ c σ X) i := by
    intro i; rw [lin_a]
    have := mul_le_mul_of_nonneg_left (hv i).1 (by linarith : (0 : ℝ) ≤ g₁ - κ)
    linarith [hN i]
  have hb : ∀ i, g₀ + g₁ * lo - κ * hi - c * N - σ ≤ b (linP v n g₀ g₁ κ c σ X) i := by
    intro i; rw [lin_b]
    have h1 := mul_le_mul_of_nonneg_left (hv (i + 1)).1 (by linarith : (0 : ℝ) ≤ g₁)
    have h2 := mul_le_mul_of_nonneg_left (hv i).2 hκ
    linarith [hN (i + 1)]
  refine integrated_survival hT hD hBX (fun i => ha0.trans (ha i)) (fun i k hk => ?_) h0 es hes
  set am := g₀ + (g₁ - κ) * lo - c * N - σ
  set bm := g₀ + g₁ * lo - κ * hi - c * N - σ
  have hk : (k : ℝ) ≤ ((W + 1 : ℕ) : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hT0 : (0 : ℝ) ≤ T₀ := Nat.cast_nonneg T₀
  have hmin : min bm 0 ≤ 0 := min_le_right _ _
  have h1 : T₀ * am ≤ T₀ * a (linP v n g₀ g₁ κ c σ X) i := mul_le_mul_of_nonneg_left (ha i) hT0
  have h2 : k * min bm 0 ≤ k * b (linP v n g₀ g₁ κ c σ X) i :=
    mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hb i)) hk0
  have h3 : ((W + 1 : ℕ) : ℝ) * min bm 0 ≤ k * min bm 0 := mul_le_mul_of_nonpos_right hk hmin
  linarith

/-- **Closed-form failure of fixed preparation** for linear income. -/
theorem lin_fixed_fails (hκ : 0 ≤ κ) {lo hi : ℝ} {m : ℕ}
    (hG : g₀ + g₁ * lo < κ * hi + c * m + σ) (k : ℝ) (s : ℝ × ℝ) :
    (∃ j, (stepI (linP v n g₀ g₁ κ c σ X) k hi m)^[j] s ∉ Kset (linP v n g₀ g₁ κ c σ X)) ∨
      (∃ j, (stepI (linP v n g₀ g₁ κ c σ X) k lo m)^[j] s ∉ Kset (linP v n g₀ g₁ κ c σ X)) :=
  fixed_fails hκ hG k s

/-- **When there is nothing to detect:** if the high capacity is affordable at low demand, holding
it forever keeps every state with bounded unmet demand safe, in every demand world in range. -/
theorem lin_no_adapt_needed {lo hi : ℝ} {m : ℕ} (hg : 0 ≤ g₁) (hX : 0 ≤ X)
    (hG : κ * hi + c * m + σ ≤ g₀ + g₁ * lo) {w : ℝ} (hw : lo ≤ w ∧ w ≤ hi) (s : ℝ × ℝ)
    (hs : 0 ≤ s.2) (j : ℕ) :
    (stepI (linP v n g₀ g₁ κ c σ X) hi w m)^[j + 1] s ∈ Kset (linP v n g₀ g₁ κ c σ X) := by
  refine ⟨?_, ?_⟩
  · rw [iter_e_match hw.2]; simpa [linP] using hX
  · rw [iter_r]
    have : 0 ≤ surplus (linP v n g₀ g₁ κ c σ X) hi w m := by
      unfold surplus linP
      have := mul_le_mul_of_nonneg_left hw.1 hg
      simp only; linarith
    positivity

/-- **Adaptation needed, and enough:** under the conditions of `lin_survival` and
`g₀ + g₁ lo < κ hi + c m + σ`, the detecting agent has the failure bound while every fixed capacity
fails in the demand-`hi` world or the demand-`lo` world. -/
theorem lin_adapt_needed {Ω : Type*} [Fintype Ω] {T₀ W N m : ℕ} {lo hi D : ℝ} (hT : 1 ≤ T₀)
    (hv : ∀ i, lo ≤ v i ∧ v i ≤ hi) (hn : ∀ i, n i ≤ N) (hκ : 0 ≤ κ) (hg : κ ≤ g₁) (hc : 0 ≤ c)
    (hD : ∀ i, |v (i + 1) - v i| ≤ D) (hBX : (W + 1 : ℕ) * D ≤ X)
    (ha0 : 0 ≤ g₀ + (g₁ - κ) * lo - c * N - σ)
    (hab : 0 ≤ T₀ * (g₀ + (g₁ - κ) * lo - c * N - σ) +
      (W + 1 : ℕ) * min (g₀ + g₁ * lo - κ * hi - c * N - σ) 0)
    {s₀ : ℝ × ℝ} (h0 : |s₀.1| ≤ (W + 1 : ℕ) * D ∧ 0 ≤ s₀.2)
    (es : List (Epoch Ω)) (hes : ∀ e ∈ es, Good e ∧ e.W = W ∧ e.T = T₀)
    (hG : g₀ + g₁ * lo < κ * hi + c * m + σ) :
    chainL (agentLoss (agent (linP v n g₀ g₁ κ c σ X)) T₀ (W + 1) s₀) es [] [] ≤
        (es.map bound).sum ∧
      ∀ (k : ℝ) (s : ℝ × ℝ),
        (∃ j, (stepI (linP v n g₀ g₁ κ c σ X) k hi m)^[j] s ∉ Kset (linP v n g₀ g₁ κ c σ X)) ∨
        (∃ j, (stepI (linP v n g₀ g₁ κ c σ X) k lo m)^[j] s ∉ Kset (linP v n g₀ g₁ κ c σ X)) :=
  ⟨lin_survival hT hv hn hκ hg hc hD hBX ha0 hab h0 es hes, fun k s => lin_fixed_fails hκ hG k s⟩

end OWRV.Domains
