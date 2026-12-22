/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Architectures.FiveOrgan.CoupledAblation

/-!
# Learn once, use everywhere: viability is monotone in the world's features (G14)

World `E₁` is **easier** than `E₂` (`Easier E₁ E₂`) when it has:
* smaller or equal shocks `D`, drift `Θ` and channel count `K`;
* delay only if `E₂` has delay, and a regime shift only if `E₂` has one;
* a looser or equal state bound `X`, and higher or equal income;
* the same filter factors and capacity prices.

* `viable_mono`: **a configuration viable in a world is viable in every easier world.**
* `learn_once`: anything viable in `hostile`, in particular the full five, is viable in every
  admissible world easier than `hostile`. A system built for the hardest world of the family
  needs no redesign for the easier ones.

Ingredients: `Hc` is monotone in latency, and the delayed loop's horizon gain dominates the
undelayed one (`(l+2)/2^l ≤ 2·(3/4)^l` for `l ≥ 1`).

Limit. This is monotonicity *inside* the feature family. A world with a feature outside the
family is not covered, and no finite list covers every world
(`OpenWorld.open_world_incomplete`).
-/

namespace OWRV.LearnOnce
open OWRV.Coupled OWRV.CoupledAblation

/-- `E₁` is easier than `E₂`. -/
structure Easier (E₁ E₂ : Env) : Prop where
  D : E₁.D ≤ E₂.D
  Θ : E₁.Θ ≤ E₂.Θ
  K : E₁.K ≤ E₂.K
  delay : E₁.delay = true → E₂.delay = true
  shift : E₁.shift = true → E₂.shift = true
  X : E₂.X ≤ E₁.X
  income : E₂.income ≤ E₁.income
  σ : E₁.σ = E₂.σ
  α : E₁.α = E₂.α
  cS : E₁.cS = E₂.cS
  cM : E₁.cM = E₂.cM
  cP : E₁.cP = E₂.cP
  cB : E₁.cB = E₂.cB
  cW : E₁.cW = E₂.cW

/-! ### Two sequences -/

/-- `g l = (l+2)/2^l`, the delayed loop's tail. -/
noncomputable def g (l : ℕ) : ℝ := ((l : ℝ) + 2) / 2 ^ l

theorem g_succ_le (l : ℕ) : g (l + 1) ≤ g l := by
  unfold g
  have hu : (0 : ℝ) < 1 / 2 ^ l := by positivity
  have e1 : ((↑(l + 1) : ℝ) + 2) / 2 ^ (l + 1) = ((l : ℝ) + 3) / 2 * (1 / 2 ^ l) := by
    push_cast; rw [pow_succ]; field_simp; ring
  have e2 : ((l : ℝ) + 2) / 2 ^ l = ((l : ℝ) + 2) * (1 / 2 ^ l) := by ring
  rw [e1, e2]
  have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  nlinarith

theorem g_anti : Antitone g := antitone_nat_of_succ_le g_succ_le

/-- The delayed tail is dominated by the undelayed one. -/
theorem g_le (l : ℕ) (hl : 1 ≤ l) : g l ≤ 2 * (3 / 4 : ℝ) ^ l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num [g]
  | succ n _ ih =>
    unfold g at ih ⊢
    have hu : (0 : ℝ) < 1 / 2 ^ n := by positivity
    have e1 : ((↑(n + 1) : ℝ) + 2) / 2 ^ (n + 1) = ((n : ℝ) + 3) / 2 * (1 / 2 ^ n) := by
      push_cast; rw [pow_succ]; field_simp; ring
    have e2 : ((n : ℝ) + 2) / 2 ^ n = ((n : ℝ) + 2) * (1 / 2 ^ n) := by ring
    rw [e1, pow_succ]
    rw [e2] at ih
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : ((n : ℝ) + 3) / 2 * (1 / 2 ^ n) ≤ 3 / 4 * (((n : ℝ) + 2) * (1 / 2 ^ n)) := by
      nlinarith
    nlinarith

theorem q_anti : Antitone (fun l : ℕ => (3 / 4 : ℝ) ^ l) :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-! ### `Hc` is monotone -/

theorem Hc_mono {C : Cfg} {E₁ E₂ : Env} (hd : E₁.delay = true → E₂.delay = true)
    {l₁ l₂ : ℕ} (h1 : 1 ≤ l₁) (h12 : l₁ ≤ l₂) : Hc C E₁ l₁ ≤ Hc C E₂ l₂ := by
  have ga := g_anti h12
  have qa := q_anti h12
  have gl := g_le l₂ (h1.trans h12)
  unfold g at ga gl
  unfold Hc
  cases hB : C.B
  · simp
  · cases hd1 : E₁.delay <;> cases hd2 : E₂.delay
    · simp only [ite_true, Bool.false_eq_true, ite_false]; dsimp only at qa; linarith
    · simp only [ite_true, Bool.false_eq_true, ite_false]; dsimp only at qa
      have : 2 * (((l₂ : ℝ) + 2) / 2 ^ l₂) = 2 * ((l₂ : ℝ) + 2) / 2 ^ l₂ := by ring
      linarith
    · exact absurd (hd hd1) (by simp [hd2])
    · simp only [ite_true]
      have : ∀ l : ℕ, 2 * (((l : ℝ) + 2) / 2 ^ l) = 2 * ((l : ℝ) + 2) / 2 ^ l :=
        fun l => by ring
      linarith [this l₁, this l₂]

theorem Hc_nonneg {C : Cfg} {E : Env} {l : ℕ} (hl : 1 ≤ l) : 0 ≤ Hc C E l := by
  have h := Hc_mono (C := C) (E₁ := E) (E₂ := E) id le_rfl hl
  refine le_trans ?_ h
  unfold Hc; split_ifs <;> norm_num

/-! ### Monotonicity of viability -/

theorem lat_mono {C : Cfg} {E₁ E₂ : Env} (h : Easier E₁ E₂) : lat C E₁ ≤ lat C E₂ := by
  unfold lat; split_ifs
  · exact le_rfl
  · exact h.K

theorem cost_eq {C : Cfg} {E₁ E₂ : Env} (h : Easier E₁ E₂) : cost C E₁ = cost C E₂ := by
  simp only [cost, h.cS, h.cM, h.cP, h.cB, h.cW]

theorem sfac_eq {C : Cfg} {E₁ E₂ : Env} (h : Easier E₁ E₂) : sfac C E₁ = sfac C E₂ := by
  simp only [sfac, h.σ, h.α]

theorem peakC_mono {C : Cfg} {E₁ E₂ : Env} (h₁ : E₁.Ok) (h₂ : E₂.Ok) (h : Easier E₁ E₂) :
    peakC C E₁ ≤ peakC C E₂ := by
  have hL := L1_pos (C := C)
  have hs := sfac_pos (C := C) h₂
  have l1 := lat_pos (C := C) h₁
  have hHc := Hc_mono (C := C) h.delay l1 (lat_mono h)
  have hH1 := Hc_nonneg (C := C) (E := E₁) l1
  have hH2 := Hc_nonneg (C := C) (E := E₂) (l1.trans (lat_mono h))
  have t0 : sfac C E₂ * E₁.D * L1 C ≤ sfac C E₂ * E₂.D * L1 C :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.D hs.le) hL.le
  have f1 : E₁.Θ * Hc C E₁ (lat C E₁) ≤ E₂.Θ * Hc C E₂ (lat C E₂) :=
    mul_le_mul h.Θ hHc hH1 (h₁.Θ_nn.trans h.Θ)
  have f2 : E₁.Θ * L1 C ≤ E₂.Θ * L1 C := mul_le_mul_of_nonneg_right h.Θ hL.le
  have f3 : 0 ≤ E₂.Θ * Hc C E₂ (lat C E₂) := mul_nonneg (h₁.Θ_nn.trans h.Θ) hH2
  have f4 : 0 ≤ E₂.Θ * L1 C := mul_nonneg (h₁.Θ_nn.trans h.Θ) hL.le
  unfold peakC
  rw [sfac_eq h]
  cases hs1 : E₁.shift <;> cases hs2 : E₂.shift
  · simp only [Bool.false_eq_true, ite_false]; split_ifs <;> linarith
  · simp only [Bool.false_eq_true, ite_false, ite_true]; split_ifs <;> linarith
  · exact absurd (h.shift hs1) (by simp [hs2])
  · simp only [ite_true]; split_ifs <;> linarith

/-- **A configuration viable in a world is viable in every easier world.** -/
theorem viable_mono {C : Cfg} {E₁ E₂ : Env} (h₁ : E₁.Ok) (h₂ : E₂.Ok) (h : Easier E₁ E₂)
    (hv : Viable C E₂) : Viable C E₁ := by
  rw [viable_closed h₂] at hv
  rw [viable_closed h₁]
  obtain ⟨hc, hst, hp⟩ := hv
  refine ⟨by rw [cost_eq h]; exact hc.trans h.income, ?_, ?_⟩
  · rcases hst with hB | hd
    · exact Or.inl hB
    · right; cases hd1 : E₁.delay
      · rfl
      · simp [h.delay hd1] at hd
  · exact (peakC_mono h₁ h₂ h).trans (hp.trans h.X)

/-- **Learn once, use everywhere:** viable in `hostile` ⇒ viable in every admissible easier
world. -/
theorem learn_once {C : Cfg} (hv : Viable C hostile) {E : Env} (hE : E.Ok)
    (h : Easier E hostile) : Viable C E :=
  viable_mono hE (mk_ok (by norm_num) (by norm_num) (by norm_num)) h hv

/-- **The full five survive every admissible world easier than `hostile`.** -/
theorem five_everywhere_easier {E : Env} (hE : E.Ok) (h : Easier E hostile) :
    Viable ⟨true, true, true, true, true⟩ E :=
  learn_once ((hostile_table _).2 ⟨rfl, rfl, rfl, rfl, rfl⟩) hE h

end OWRV.LearnOnce
