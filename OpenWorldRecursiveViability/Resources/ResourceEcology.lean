/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-!
# Resource ecology: depletion with a choice to restore

`CoupledEndogenous.depletion_kills` fixes consumption. Here the agent chooses consumption `c n ≥ m`
(`m` is its maintenance need) and restoration spending `i n ≥ 0`:

  S (n+1) = S n + q n − c n − i n          (stock, must stay ≥ 0)
  q (n+1) = q n − β·c n + γ·i n            (regeneration: eroded by use, rebuilt by restoration)

* `sustain_iff` — some policy keeps `S ≥ 0` forever **iff**
  `(1 + γ)·q₀ + γ·S₀ ≥ (1 + γ)·m·(1 + β/γ)`.
  So the stock can buy viability only by being converted into regeneration, at the rate `γ/(1+γ)`.
* `tipping` — below the line every policy fails; consuming more than the need never helps.
* `rescue` — there are states where the non-restoring agent dies and a restoring agent survives.
* `entrant_kills` — an extra consumer that pushes the total need over the line kills every policy of
  the pooled population, although the incumbent alone was sustainable.

`q` may go negative in the model (it is then a net drain). Linear technology, one resource, no noise.
-/

namespace OWRV.ResourceEcology

/-- A policy run with maintenance need `m`. -/
structure Run (β γ m : ℝ) (S q c i : ℕ → ℝ) : Prop where
  stock : ∀ n, S (n + 1) = S n + q n - c n - i n
  regen : ∀ n, q (n + 1) = q n - β * c n + γ * i n
  need : ∀ n, m ≤ c n
  inv : ∀ n, 0 ≤ i n

/-- Sustainable regeneration level: maintenance plus the restoration that offsets its erosion. -/
noncomputable def qstar (β γ m : ℝ) : ℝ := m * (1 + β / γ)

/-- A policy exists that keeps the stock nonnegative forever. -/
def Sustainable (β γ m S0 q0 : ℝ) : Prop :=
  ∃ S q c i : ℕ → ℝ, Run β γ m S q c i ∧ S 0 = S0 ∧ q 0 = q0 ∧ ∀ n, 0 ≤ S n

variable {β γ m : ℝ} {S q c i : ℕ → ℝ}

/-- The combined index `γS + (q − q*)` after one step, whatever the split between use and restoration. -/
lemma index_step (h : Run β γ m S q c i) (hγ : 0 < γ) (hβ : 0 ≤ β) (n : ℕ) :
    γ * S (n + 1) + (q (n + 1) - qstar β γ m) ≤
      γ * S n + (1 + γ) * (q n - qstar β γ m) := by
  have e : γ * qstar β γ m = m * (γ + β) := by unfold qstar; field_simp
  rw [h.stock, h.regen]
  nlinarith [mul_nonneg (by linarith : 0 ≤ γ + β) (sub_nonneg.mpr (h.need n))]

/-- **Tipping line.** Below it, every policy fails. -/
theorem tipping (h : Run β γ m S q c i) (hγ : 0 < γ) (hβ : 0 ≤ β)
    (hlow : γ * S 0 + (1 + γ) * (q 0 - qstar β γ m) < 0) : ¬ ∀ n, 0 ≤ S n := by
  intro hS
  set Q := qstar β γ m with hQ
  set z : ℕ → ℝ := fun n => γ * S n + (q n - Q) with hz
  have z1 : z 1 < 0 := lt_of_le_of_lt (index_step h hγ hβ 0) hlow
  -- once negative, the index falls by at least a fixed amount per step
  have grow : ∀ k : ℕ, z (k + 1) ≤ z 1 + k * (γ * z 1) := by
    intro k
    induction k with
    | zero => simp
    | succ j ih =>
      have s := index_step h hγ hβ (j + 1)
      have hSj := hS (j + 1)
      have hneg : z (j + 1) ≤ z 1 := by
        have : (j : ℝ) * (γ * z 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by nlinarith)
        linarith
      have s' : z (j + 1 + 1) ≤ z (j + 1) + γ * (z (j + 1) - γ * S (j + 1)) := by
        simp only [hz]; nlinarith [s]
      have a1 : γ * z (j + 1) ≤ γ * z 1 := mul_le_mul_of_nonneg_left hneg hγ.le
      have a2 : 0 ≤ γ * (γ * S (j + 1)) := by positivity
      push_cast; nlinarith
  -- so regeneration eventually falls below need by at least 1 each step
  have hd : 0 < -(γ * z 1) := by nlinarith
  obtain ⟨t, ht⟩ := exists_nat_gt ((|Q| + |m| + 1) / (-(γ * z 1)))
  have ht' : |Q| + |m| + 1 < t * (-(γ * z 1)) := (div_lt_iff₀ hd).mp ht
  have fall : ∀ k : ℕ, S (t + 1 + k + 1) ≤ S (t + 1 + k) - 1 := by
    intro k
    have g := grow (t + k)
    have hcast : ((t + k : ℕ) : ℝ) * (γ * z 1) ≤ t * (γ * z 1) := by
      push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hd.le]
    have eidx : t + k + 1 = t + 1 + k := by ring
    rw [eidx] at g
    have hq : q (t + 1 + k) - Q ≤ z (t + 1 + k) := by
      simp only [hz]; nlinarith [mul_nonneg hγ.le (hS (t + 1 + k))]
    rw [h.stock]
    have := h.need (t + 1 + k); have := h.inv (t + 1 + k)
    have := le_abs_self Q; have := neg_abs_le m
    linarith
  have tot : ∀ k : ℕ, S (t + 1 + k) ≤ S (t + 1) - k := by
    intro k
    induction k with
    | zero => simp
    | succ j ih => have := fall j; rw [← add_assoc]; push_cast; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (S (t + 1))
  linarith [tot k, hS (t + 1 + k)]

/-- **Exact sustainability condition with restoration.** -/
theorem sustain_iff {S0 q0 : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) (hm : 0 ≤ m) (hS0 : 0 ≤ S0) :
    Sustainable β γ m S0 q0 ↔ 0 ≤ γ * S0 + (1 + γ) * (q0 - qstar β γ m) := by
  constructor
  · rintro ⟨S, q, c, i, h, rfl, rfl, hS⟩
    by_contra hc
    exact tipping h hγ hβ (not_le.mp hc) hS
  · intro hw
    set Q := qstar β γ m with hQ
    have e : γ * Q = m * (γ + β) := by rw [hQ]; unfold qstar; field_simp
    have hQm : m ≤ Q := by
      rw [hQ]; unfold qstar; nlinarith [mul_nonneg hm (div_nonneg hβ hγ.le)]
    have hi0 : 0 ≤ S0 + q0 - m := by
      rcases le_total Q q0 with hq | hq
      · linarith
      · by_contra hneg
        push Not at hneg
        nlinarith
    -- convert all surplus stock once, then hold regeneration constant
    set q1 := q0 - β * m + γ * (S0 + q0 - m) with hq1
    have hq1Q : Q ≤ q1 := by rw [hq1]; nlinarith
    have hb : γ * (β * m / γ) = β * m := by field_simp
    have hQe : Q = m + β * m / γ := by rw [hQ]; unfold qstar; field_simp
    refine ⟨fun n => if n = 0 then S0 else ((n : ℝ) - 1) * (q1 - Q),
      fun n => if n = 0 then q0 else q1, fun _ => m,
      fun n => if n = 0 then S0 + q0 - m else β * m / γ, ⟨?_, ?_, fun _ => le_rfl, ?_⟩,
      by simp, by simp, ?_⟩
    · intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have : n ≠ 0 := hn.ne'
        simp only [this, Nat.succ_ne_zero, ite_false]
        push_cast; rw [hQe]; ring
    · intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hq1]
      · have : n ≠ 0 := hn.ne'
        simp only [this, Nat.succ_ne_zero, ite_false]
        linarith
    · intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using hi0
      · have : n ≠ 0 := hn.ne'
        simp only [this, ite_false]; positivity
    · intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using hS0
      · have : n ≠ 0 := hn.ne'
        simp only [this, ite_false]
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        exact mul_nonneg (by linarith) (by linarith)

/-- **Restoration rescues.** Need 1, erosion 1, restoration yield 1, stock 10, regeneration 1. Without
restoration the stock goes negative; with it the state is sustainable. -/
theorem rescue :
    Sustainable 1 1 1 10 1 ∧
      ∀ S q c i : ℕ → ℝ, Run 1 1 1 S q c i → S 0 = 10 → q 0 = 1 → (∀ n, i n = 0) →
        ¬ ∀ n, 0 ≤ S n := by
  constructor
  · rw [sustain_iff one_pos zero_le_one zero_le_one (by norm_num)]
    unfold qstar; norm_num
  · intro S q c i h hS0 hq0 hi hS
    -- two explicit accumulations: q n ≤ 1 − n, so S falls without bound
    have hq : ∀ n : ℕ, q n ≤ 1 - n := by
      intro n
      induction n with
      | zero => simp [hq0]
      | succ k ih => rw [h.regen, hi k]; push_cast; linarith [h.need k]
    have hs : ∀ n : ℕ, S (n + 1) ≤ S n - n := by
      intro n; rw [h.stock, hi n]; linarith [hq n, h.need n]
    have s1 := hs 0; have s2 := hs 1; have s3 := hs 2; have s4 := hs 3; have s5 := hs 4
    have s6 := hs 5
    have := hS 6
    norm_num at s1 s2 s3 s4 s5 s6
    linarith

/-- **Entrant.** A pooled resource sustainable for need `m` is doomed, under every joint policy, once an
extra need `m'` lifts the total over the line. -/
theorem entrant_kills {S0 q0 m' : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) (hm : 0 ≤ m) (hm' : 0 ≤ m')
    (hS0 : 0 ≤ S0) (hin : 0 ≤ γ * S0 + (1 + γ) * (q0 - qstar β γ m))
    (hout : γ * S0 + (1 + γ) * (q0 - qstar β γ (m + m')) < 0) :
    Sustainable β γ m S0 q0 ∧ ¬ Sustainable β γ (m + m') S0 q0 :=
  ⟨(sustain_iff hγ hβ hm hS0).mpr hin,
    fun h => absurd ((sustain_iff hγ hβ (by linarith) hS0).mp h) (not_le.mpr hout)⟩

end OWRV.ResourceEcology
