/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Classical.GoldenApprox

/-!
# Hurwitz's theorem: every irrational has approximations within `1 / (√5 q²)`

* `crit`: for `q > 0`, `|ξ − p/q| < 1/(√5 q²)` iff `√5 · q · |q ξ − p| < 1`.
* `three_candidates`: if `a/b < ξ < c/d` with `b, d > 0` and `b c − a d = 1` (neighbours in the
  Farey sense), then one of `a/b`, `c/d` and the mediant `(a + c)/(b + d)` is within
  `1/(√5 q²)` of `ξ`. If none were, the three gap inequalities force
  `(2d − (√5 − 1) b)² ≤ 0` (or the same with `b, d` swapped), so `√5` would be rational.
* `sb`: the Stern–Brocot bracketing of `ξ`, starting from `⌊ξ⌋/1 < ξ < (⌊ξ⌋ + 1)/1` and
  replacing one endpoint by the mediant at each step. `sb_good`: for irrational `ξ` the brackets
  stay Farey neighbours around `ξ` and `b + d ≥ n + 2`.
* `hurwitz`: for irrational `ξ` and every `δ > 0` there are `p, q` with `q > 0`,
  `|ξ − p/q| < 1/(√5 q²)` and `|ξ − p/q| < δ`. Since `ξ` is irrational this gives infinitely
  many distinct such fractions.
* `golden_limit`: the constant `√5` cannot be improved for `φ`: if `c > √5`, `q > 0` and
  `|φ − p/q| < 1/(c q²)`, then `q² · c (c − √5) < 1`, so only finitely many `q` qualify.

Pure number theory.
-/

namespace OWRV.Hurwitz

open Real
open scoped goldenRatio

/-- **The approximation criterion, cleared of denominators.** -/
theorem crit {ξ p q : ℝ} (hq : 0 < q) :
    |ξ - p / q| < 1 / (√5 * q ^ 2) ↔ √5 * q * |q * ξ - p| < 1 := by
  have e : ξ - p / q = (q * ξ - p) / q := by field_simp
  have hs : 0 < √5 := by positivity
  rw [e, abs_div, abs_of_pos hq, div_lt_div_iff₀ hq (by positivity)]
  have h0 := abs_nonneg (q * ξ - p)
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem le_crit {ξ p q : ℝ} (hq : 0 < q) :
    1 / (√5 * q ^ 2) ≤ |ξ - p / q| ↔ 1 ≤ √5 * q * |q * ξ - p| := by
  rw [← not_lt, crit hq, not_lt]

lemma sqrt5_irrational : Irrational √5 := by
  have := Nat.Prime.irrational_sqrt (p := 5) (by norm_num)
  simpa using this

/-- **One of three Farey candidates is a Hurwitz approximation.** -/
theorem three_candidates {ξ : ℝ} {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d)
    (hdet : b * c - a * d = 1) (hl : (a : ℝ) / b < ξ) (hr : ξ < (c : ℝ) / d) :
    ∃ p q : ℤ, ((p = a ∧ q = b) ∨ (p = c ∧ q = d) ∨ (p = a + c ∧ q = b + d)) ∧ 0 < q ∧
      |ξ - p / q| < 1 / (√5 * q ^ 2) := by
  by_contra hcon
  push_neg at hcon
  set A : ℝ := (a : ℝ)
  set B : ℝ := (b : ℝ)
  set C : ℝ := (c : ℝ)
  set D : ℝ := (d : ℝ)
  have hB : 0 < B := by simp [B, hb]
  have hD : 0 < D := by simp [D, hd]
  have hdetR : B * C - A * D = 1 := by simp only [A, B, C, D]; exact_mod_cast hdet
  set s := √5 with hsdef
  have hs0 : 0 < s := by positivity
  have hs2 : s * s = 5 := Real.mul_self_sqrt (by norm_num)
  set x := B * ξ - A with hxdef
  set y := C - D * ξ with hydef
  have hx : 0 < x := by rw [div_lt_iff₀ hB] at hl; simp only [hxdef]; linarith
  have hy : 0 < y := by rw [lt_div_iff₀ hD] at hr; simp only [hydef]; linarith
  have key : D * x + B * y = 1 := by simp only [hxdef, hydef]; linear_combination hdetR
  have h1 : 1 ≤ s * B * x := by
    have := (le_crit hB).1 (hcon a b (Or.inl ⟨rfl, rfl⟩) hb)
    rwa [abs_of_pos hx] at this
  have h2 : 1 ≤ s * D * y := by
    have := (le_crit hD).1 (hcon c d (Or.inr (Or.inl ⟨rfl, rfl⟩)) hd)
    rwa [show D * ξ - C = -y by simp only [hydef]; ring, abs_neg, abs_of_pos hy] at this
  have h3 : 1 ≤ s * (B + D) * |x - y| := by
    have := (le_crit (q := ((b + d : ℤ) : ℝ)) (by push_cast; linarith))
      |>.1 (hcon (a + c) (b + d) (Or.inr (Or.inr ⟨rfl, rfl⟩)) (by omega))
    push_cast at this
    rwa [show (B + D) * ξ - (A + C) = x - y by simp only [hxdef, hydef]; ring] at this
  have hP : B ^ 2 + D ^ 2 ≤ s * B * D := by
    have e : s * B * D = D ^ 2 * (s * B * x) + B ^ 2 * (s * D * y) := by
      linear_combination (-(s * B * D)) * key
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg D),
      mul_le_mul_of_nonneg_left h2 (sq_nonneg B)]
  have hirr := (irrational_iff_ne_rational _).1 sqrt5_irrational
  rcases le_or_gt x y with hxy | hxy
  · rw [abs_of_nonpos (by linarith), neg_sub] at h3
    have hQ : B ^ 2 + (B + D) ^ 2 ≤ s * B * (B + D) := by
      have e : s * B * (B + D) = B ^ 2 * (s * (B + D) * (y - x)) + (B + D) ^ 2 * (s * B * x) := by
        linear_combination (-(s * B * (B + D))) * key
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg B),
        mul_le_mul_of_nonneg_left h1 (sq_nonneg (B + D))]
    have hsq : (2 * D - (s - 1) * B) ^ 2
        = 2 * (B ^ 2 + D ^ 2 - s * B * D) + 2 * (B ^ 2 + (B + D) ^ 2 - s * B * (B + D)) := by
      linear_combination B ^ 2 * hs2
    have h0 : 2 * D - (s - 1) * B = 0 := by nlinarith [sq_nonneg (2 * D - (s - 1) * B)]
    refine hirr (2 * d + b) b hb.ne' ?_
    push_cast
    rw [eq_div_iff hB.ne']
    linarith
  · rw [abs_of_pos (by linarith)] at h3
    have hQ : D ^ 2 + (B + D) ^ 2 ≤ s * D * (B + D) := by
      have e : s * D * (B + D) = D ^ 2 * (s * (B + D) * (x - y)) + (B + D) ^ 2 * (s * D * y) := by
        linear_combination (-(s * D * (B + D))) * key
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg D),
        mul_le_mul_of_nonneg_left h2 (sq_nonneg (B + D))]
    have hsq : (2 * B - (s - 1) * D) ^ 2
        = 2 * (B ^ 2 + D ^ 2 - s * B * D) + 2 * (D ^ 2 + (B + D) ^ 2 - s * D * (B + D)) := by
      linear_combination D ^ 2 * hs2
    have h0 : 2 * B - (s - 1) * D = 0 := by nlinarith [sq_nonneg (2 * B - (s - 1) * D)]
    refine hirr (2 * b + d) d hd.ne' ?_
    push_cast
    rw [eq_div_iff hD.ne']
    linarith

/-- The Stern–Brocot bracketing of `ξ`: `(a, b, c, d)` with `a/b < ξ < c/d`. -/
noncomputable def sb (ξ : ℝ) : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (⌊ξ⌋, 1, ⌊ξ⌋ + 1, 1)
  | n + 1 =>
    let t := sb ξ n
    if ξ < ((t.1 + t.2.2.1 : ℤ) : ℝ) / ((t.2.1 + t.2.2.2 : ℤ) : ℝ)
    then (t.1, t.2.1, t.1 + t.2.2.1, t.2.1 + t.2.2.2)
    else (t.1 + t.2.2.1, t.2.1 + t.2.2.2, t.2.2.1, t.2.2.2)

/-- The bracket invariant. -/
def Good (ξ : ℝ) (n : ℕ) (t : ℤ × ℤ × ℤ × ℤ) : Prop :=
  0 < t.2.1 ∧ 0 < t.2.2.2 ∧ t.2.1 * t.2.2.1 - t.1 * t.2.2.2 = 1 ∧
    (t.1 : ℝ) / t.2.1 < ξ ∧ ξ < (t.2.2.1 : ℝ) / t.2.2.2 ∧ (n : ℤ) + 2 ≤ t.2.1 + t.2.2.2

theorem sb_good {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) : Good ξ n (sb ξ n) := by
  induction n with
  | zero =>
    show Good ξ 0 (⌊ξ⌋, 1, ⌊ξ⌋ + 1, 1)
    dsimp only [Good]
    refine ⟨one_pos, one_pos, by ring, ?_, ?_, by norm_num⟩
    · simp only [Int.cast_one, div_one]
      exact lt_of_le_of_ne (Int.floor_le ξ) (fun h => hξ.ne_int ⌊ξ⌋ h.symm)
    · simp only [Int.cast_one, div_one]
      exact_mod_cast Int.lt_floor_add_one ξ
  | succ n ih =>
    obtain ⟨hb, hd, hdet, hl, hr, hn⟩ := ih
    rw [sb]
    set t := sb ξ n
    split_ifs with hm <;> dsimp only [Good]
    · refine ⟨hb, by omega, by linear_combination hdet, hl, hm, by push_cast; omega⟩
    · have hne : ξ ≠ ((t.1 + t.2.2.1 : ℤ) : ℝ) / ((t.2.1 + t.2.2.2 : ℤ) : ℝ) :=
        (irrational_iff_ne_rational ξ).1 hξ _ _ (by omega)
      refine ⟨by omega, hd, by linear_combination hdet, lt_of_le_of_ne (not_lt.1 hm) hne.symm,
        hr, by push_cast; omega⟩

/-- **Hurwitz's theorem.** -/
theorem hurwitz {ξ : ℝ} (hξ : Irrational ξ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p q : ℤ, 0 < q ∧ |ξ - p / q| < 1 / (√5 * q ^ 2) ∧ |ξ - p / q| < δ := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨hb, hd, hdet, hl, hr, hbd⟩ := sb_good hξ n
  set t := sb ξ n
  obtain ⟨p, q, hpq, hq, happ⟩ := three_candidates hb hd hdet hl hr
  refine ⟨p, q, hq, happ, ?_⟩
  set A : ℝ := (t.1 : ℝ)
  set B : ℝ := (t.2.1 : ℝ)
  set C : ℝ := (t.2.2.1 : ℝ)
  set D : ℝ := (t.2.2.2 : ℝ)
  have hB : 0 < B := by simp [B, hb]
  have hD : 0 < D := by simp [D, hd]
  have hdetR : B * C - A * D = 1 := by simp only [A, B, C, D]; exact_mod_cast hdet
  -- the bracket has width `1 / (B D)`
  have hw : C / D - A / B = 1 / (B * D) := by
    field_simp; linear_combination hdetR
  have hBD : (n : ℝ) + 1 ≤ B * D := by
    have h1 : (n : ℝ) + 2 ≤ B + D := by simp only [B, D]; exact_mod_cast hbd
    have h2 : 1 ≤ B := by simp only [B]; exact_mod_cast hb
    have h3 : 1 ≤ D := by simp only [D]; exact_mod_cast hd
    nlinarith
  have hwid : 1 / (B * D) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hBD
  -- every candidate lies in the closed bracket
  have hin : A / B ≤ (p : ℝ) / q ∧ (p : ℝ) / q ≤ C / D := by
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, le_rfl⟩
    · push_cast
      constructor
      · rw [div_le_div_iff₀ hB (by linarith)]; nlinarith
      · rw [div_le_div_iff₀ (by linarith) hD]; nlinarith
  rw [abs_sub_lt_iff]
  constructor <;> linarith [hin.1, hin.2]

/-- **`√5` is optimal for the golden ratio.** -/
theorem golden_limit {c : ℝ} (hc : √5 < c) {p q : ℤ} (hq : 0 < q)
    (h : |φ - p / q| < 1 / (c * q ^ 2)) : (q : ℝ) ^ 2 * (c * (c - √5)) < 1 := by
  have hQ : (0 : ℝ) < q := by exact_mod_cast hq
  have hs0 : 0 < √5 := by positivity
  have hc0 : 0 < c := by linarith
  set x := (q : ℝ) * φ - p with hxdef
  -- `|x| < 1 / (c q)`
  have hx : |x| * (c * q) < 1 := by
    have e : φ - p / q = x / q := by simp only [hxdef]; field_simp
    rw [e, abs_div, abs_of_pos hQ, div_lt_div_iff₀ hQ (by positivity)] at h
    nlinarith [abs_nonneg x]
  -- the conjugate factor
  have hconj : (q : ℝ) * ψ - p = x - q * √5 := by
    simp only [hxdef]; rw [← goldenRatio_sub_goldenConj]; ring
  have hnorm : 1 ≤ |x| * |(q : ℝ) * ψ - p| := by
    rw [← abs_mul, hxdef, GoldenApprox.norm_identity]
    have := Int.one_le_abs (GoldenApprox.norm_ne_zero (p := p) hq.ne')
    exact_mod_cast this
  have hy : |(q : ℝ) * ψ - p| ≤ |x| + q * √5 := by
    rw [hconj]
    calc |x - q * √5| ≤ |x| + |(q : ℝ) * √5| := abs_sub _ _
      _ = |x| + q * √5 := by rw [abs_of_pos (show (0 : ℝ) < q * √5 by positivity)]
  have hx0 := abs_nonneg x
  -- `1 ≤ |x| (|x| + q√5)` and `|x| c q < 1`
  have h1 : 1 ≤ |x| * (|x| + q * √5) :=
    le_trans hnorm (mul_le_mul_of_nonneg_left hy hx0)
  have hcq : 0 < c * q := by positivity
  -- multiply by `(c q)²`
  have h2 : (c * q) ^ 2 ≤ (|x| * (c * q)) * ((|x| * (c * q)) + q ^ 2 * c * √5) := by
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg (c * q))
    nlinarith
  have h3 : (|x| * (c * q)) * ((|x| * (c * q)) + q ^ 2 * c * √5) < 1 * (1 + q ^ 2 * c * √5) := by
    have hpos : 0 ≤ (q : ℝ) ^ 2 * c * √5 := by positivity
    have ha0 : 0 ≤ |x| * (c * q) := by positivity
    nlinarith
  nlinarith
end OWRV.Hurwitz
