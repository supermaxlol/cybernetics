/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# The good regulator theorem, finite version (OWRV-5g)

Setup of Conant & Ashby (1970, Int. J. Systems Sci. 1(2), 89–97), as stated in their proof:
finite sets `S` (the reguland), `R` (regulator events), `Z` (outcomes), a map `ψ : R → S → Z`, a
fixed distribution `ps` on `S`, and a regulator given by a conditional distribution
`q s r = p(r | s)`. The outcome distribution is `pZ q z = ∑ s r, ps s · q s r · [ψ r s = z]`.
Success is low outcome entropy `HZ q = ∑ z, negMulLog (pZ q z)`. A regulator is a *model* when
it is deterministic: `q = det h` for a map `h : S → R`.

* `mixture`: every regulator's outcome distribution is the average of those of deterministic
  regulators `h`, with weights `∏ s, q s (h s)`.
* `deterministic_le`: for every regulator there is a deterministic one with outcome entropy no
  larger (entropy is concave). So the minimum is reached by a mapping `h : S → R`. This is the
  content of their theorem ("the simplest optimal regulator is a mapping"), with no need for
  their assumption that the optimal `p(Z)` is unique.
* `optimal_support_const`: their lemma. If `q` minimises `HZ`, then for every `s` with
  `ps s > 0`, all `r` with `q s r > 0` give the same outcome. The proof shifts mass `δ`
  between two such `r` either way; strict concavity of `negMulLog` makes one direction strictly
  better.
* `select_optimal`: from an optimal `q`, picking any `h s` in the support gives a deterministic
  regulator with the same outcome distribution, hence also optimal (their construction).
* `optimal_not_model`: an optimal regulator need not be deterministic. The theorem shows that
  *some* optimal regulator is a model, not that *every* one is (a known gap between their title
  and their proof).

About the finite model only.
-/

namespace OWRV.GoodRegulator

noncomputable section

open Finset Real

variable {S R Z : Type*} [Fintype S] [Fintype R] [Fintype Z] [DecidableEq S] [DecidableEq R]
  [DecidableEq Z]

/-- A regulator: a conditional distribution of `R` given `S`. -/
def Valid (q : S → R → ℝ) : Prop := (∀ s r, 0 ≤ q s r) ∧ ∀ s, ∑ r, q s r = 1

/-- Outcome distribution. -/
def pZ (ps : S → ℝ) (ψ : R → S → Z) (q : S → R → ℝ) (z : Z) : ℝ :=
  ∑ s, ∑ r, ps s * q s r * (if ψ r s = z then 1 else 0)

/-- Outcome entropy. -/
def HZ (ps : S → ℝ) (ψ : R → S → Z) (q : S → R → ℝ) : ℝ := ∑ z, negMulLog (pZ ps ψ q z)

/-- The deterministic regulator of a map `h : S → R`. -/
def det (h : S → R) : S → R → ℝ := fun s r => if r = h s then 1 else 0

lemma det_valid (h : S → R) : Valid (det h) :=
  ⟨fun s r => by unfold det; split_ifs <;> norm_num, fun s => by simp [det]⟩

lemma pZ_det (ps : S → ℝ) (ψ : R → S → Z) (h : S → R) (z : Z) :
    pZ ps ψ (det h) z = ∑ s, ps s * (if ψ (h s) s = z then 1 else 0) := by
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single (h s)]
  · simp [det]
  · intro r _ hr; simp [det, hr]
  · simp

lemma pZ_nonneg {ps : S → ℝ} (hps : ∀ s, 0 ≤ ps s) (ψ : R → S → Z) {q : S → R → ℝ}
    (hq : Valid q) (z : Z) : 0 ≤ pZ ps ψ q z :=
  sum_nonneg fun s _ => sum_nonneg fun r _ =>
    mul_nonneg (mul_nonneg (hps s) (hq.1 s r)) (by split_ifs <;> norm_num)

/-- Weight of the deterministic regulator `h` inside `q`. -/
def wt (q : S → R → ℝ) (h : S → R) : ℝ := ∏ s, q s (h s)

/-- Marginal of the product weights. -/
lemma sum_wt_mul {q : S → R → ℝ} (hq : Valid q) (s₀ : S) (f : R → ℝ) :
    ∑ h : S → R, wt q h * f (h s₀) = ∑ r, q s₀ r * f r := by
  have hfac : ∀ h : S → R, wt q h * f (h s₀)
      = ∏ s, (if s = s₀ then q s (h s) * f (h s) else q s (h s)) := by
    intro h
    rw [wt]
    have : ∀ s, (if s = s₀ then q s (h s) * f (h s) else q s (h s))
        = q s (h s) * (if s = s₀ then f (h s) else 1) := fun s => by split_ifs <;> simp
    simp only [this, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
  simp only [hfac]
  rw [← Fintype.prod_sum (fun s r => if s = s₀ then q s r * f r else q s r)]
  have : ∀ s, ∑ r, (if s = s₀ then q s r * f r else q s r)
      = if s = s₀ then ∑ r, q s₀ r * f r else 1 := by
    intro s; split_ifs with h
    · subst h; rfl
    · exact hq.2 s
  simp only [this, prod_ite_eq', mem_univ, ite_true]

lemma sum_wt {q : S → R → ℝ} (hq : Valid q) [Nonempty S] : ∑ h : S → R, wt q h = 1 := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have := sum_wt_mul hq s₀ (fun _ => 1)
  simpa [hq.2 s₀] using this

lemma wt_nonneg {q : S → R → ℝ} (hq : Valid q) (h : S → R) : 0 ≤ wt q h :=
  prod_nonneg fun s _ => hq.1 s (h s)

/-- **Every regulator is a mixture of deterministic ones.** -/
theorem mixture (ps : S → ℝ) (ψ : R → S → Z) {q : S → R → ℝ} (hq : Valid q) (z : Z) :
    pZ ps ψ q z = ∑ h : S → R, wt q h * pZ ps ψ (det h) z := by
  calc pZ ps ψ q z = ∑ s, ∑ r, q s r * (ps s * (if ψ r s = z then 1 else 0)) := by
        unfold pZ; exact sum_congr rfl fun s _ => sum_congr rfl fun r _ => by ring
    _ = ∑ s, ∑ h : S → R, wt q h * (ps s * (if ψ (h s) s = z then 1 else 0)) :=
        sum_congr rfl fun s _ => (sum_wt_mul hq s (fun r => ps s * (if ψ r s = z then 1 else 0))).symm
    _ = _ := by rw [sum_comm]; simp only [pZ_det, mul_sum]

/-- **A deterministic regulator does at least as well as any regulator.** -/
theorem deterministic_le [Nonempty S] [Nonempty R] {ps : S → ℝ} (hps : ∀ s, 0 ≤ ps s)
    (ψ : R → S → Z) {q : S → R → ℝ} (hq : Valid q) :
    ∃ h : S → R, HZ ps ψ (det h) ≤ HZ ps ψ q := by
  obtain ⟨h₀, -, hmin⟩ := exists_min_image (univ : Finset (S → R)) (fun h => HZ ps ψ (det h))
    univ_nonempty
  refine ⟨h₀, ?_⟩
  have hJ : ∀ z, ∑ h : S → R, wt q h * negMulLog (pZ ps ψ (det h) z)
      ≤ negMulLog (pZ ps ψ q z) := by
    intro z
    rw [mixture ps ψ hq z]
    have := concaveOn_negMulLog.le_map_sum (t := univ) (w := wt q)
      (p := fun h => pZ ps ψ (det h) z) (fun h _ => wt_nonneg hq h) (sum_wt hq)
      (fun h _ => Set.mem_Ici.2 (pZ_nonneg hps ψ (det_valid h) z))
    simpa [smul_eq_mul] using this
  calc HZ ps ψ (det h₀) = ∑ h : S → R, wt q h * HZ ps ψ (det h₀) := by
        rw [← sum_mul, sum_wt hq, one_mul]
    _ ≤ ∑ h : S → R, wt q h * HZ ps ψ (det h) :=
        sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hmin h (mem_univ h)) (wt_nonneg hq h)
    _ = ∑ z, ∑ h : S → R, wt q h * negMulLog (pZ ps ψ (det h) z) := by
        simp only [HZ, mul_sum]; exact sum_comm
    _ ≤ HZ ps ψ q := sum_le_sum fun z _ => hJ z

/-- The minimum over all regulators equals the minimum over models. -/
theorem optimal_model_exists [Nonempty S] [Nonempty R] {ps : S → ℝ} (hps : ∀ s, 0 ≤ ps s)
    (ψ : R → S → Z) {q : S → R → ℝ} (hq : Valid q)
    (hopt : ∀ q', Valid q' → HZ ps ψ q ≤ HZ ps ψ q') :
    ∃ h : S → R, ∀ q', Valid q' → HZ ps ψ (det h) ≤ HZ ps ψ q' := by
  obtain ⟨h, hh⟩ := deterministic_le hps ψ hq
  exact ⟨h, fun q' hq' => hh.trans (hopt q' hq')⟩

/-! ### Conant–Ashby's lemma -/

/-- Shift mass `t` from `r₁` to `r₂` at `s₀`. -/
def shift (q : S → R → ℝ) (s₀ : S) (r₁ r₂ : R) (t : ℝ) : S → R → ℝ := fun s r =>
  q s r + if s = s₀ then (if r = r₂ then t else 0) - (if r = r₁ then t else 0) else 0

lemma shift_valid {q : S → R → ℝ} (hq : Valid q) {s₀ : S} {r₁ r₂ : R} (hne : r₁ ≠ r₂) {t : ℝ}
    (h1 : t ≤ q s₀ r₁) (h2 : -t ≤ q s₀ r₂) : Valid (shift q s₀ r₁ r₂ t) := by
  refine ⟨fun s r => ?_, fun s => ?_⟩
  · unfold shift
    have := hq.1 s r
    split_ifs with hs hr2 hr1 hr1 <;> subst_vars <;> first | exact absurd rfl hne | linarith
  · simp only [shift, sum_add_distrib, hq.2 s]
    split_ifs <;> simp [sum_sub_distrib]

lemma pZ_shift (ps : S → ℝ) (ψ : R → S → Z) (q : S → R → ℝ) (s₀ : S) (r₁ r₂ : R) (t : ℝ)
    (z : Z) : pZ ps ψ (shift q s₀ r₁ r₂ t) z = pZ ps ψ q z
      + ps s₀ * t * ((if ψ r₂ s₀ = z then 1 else 0) - (if ψ r₁ s₀ = z then 1 else 0)) := by
  simp only [pZ, shift, mul_add, add_mul, sum_add_distrib, add_right_inj]
  rw [sum_eq_single s₀ (fun s _ hs => by simp [hs]) (by simp)]
  have e : ∀ r, (ps s₀ * (if s₀ = s₀ then (if r = r₂ then t else 0) - (if r = r₁ then t else 0)
      else 0)) * (if ψ r s₀ = z then (1 : ℝ) else 0)
      = (if r = r₂ then ps s₀ * t * (if ψ r₂ s₀ = z then 1 else 0) else 0)
        - (if r = r₁ then ps s₀ * t * (if ψ r₁ s₀ = z then 1 else 0) else 0) := by
    intro r
    rcases eq_or_ne r r₂ with rfl | a <;> rcases eq_or_ne r r₁ with rfl | b <;> simp [*] <;> split_ifs <;> ring
  rw [sum_congr rfl fun r _ => e r, sum_sub_distrib, sum_ite_eq', sum_ite_eq']
  simp only [mem_univ, ite_true]
  ring

lemma mid_concave {x d : ℝ} (h1 : 0 ≤ x - d) (h2 : 0 ≤ x + d) :
    negMulLog (x + d) + negMulLog (x - d) ≤ 2 * negMulLog x := by
  have := concaveOn_negMulLog.2 (Set.mem_Ici.2 h2) (Set.mem_Ici.2 h1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at this
  have e : 1 / 2 * (x + d) + 1 / 2 * (x - d) = x := by ring
  rw [e] at this; linarith

lemma mid_strict {x d : ℝ} (h1 : 0 ≤ x - d) (h2 : 0 ≤ x + d) (hd : d ≠ 0) :
    negMulLog (x + d) + negMulLog (x - d) < 2 * negMulLog x := by
  have := strictConcaveOn_negMulLog.2 (Set.mem_Ici.2 h2) (Set.mem_Ici.2 h1)
    (by intro h; apply hd; linarith) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at this
  have e : 1 / 2 * (x + d) + 1 / 2 * (x - d) = x := by ring
  rw [e] at this; linarith

/-- **Conant–Ashby lemma: an optimal regulator never splits a reguland state between different
outcomes.** -/
theorem optimal_support_const {ps : S → ℝ} (hps : ∀ s, 0 ≤ ps s) (ψ : R → S → Z)
    {q : S → R → ℝ} (hq : Valid q) (hopt : ∀ q', Valid q' → HZ ps ψ q ≤ HZ ps ψ q')
    {s₀ : S} (hs : 0 < ps s₀) {r₁ r₂ : R} (h1 : 0 < q s₀ r₁) (h2 : 0 < q s₀ r₂) :
    ψ r₁ s₀ = ψ r₂ s₀ := by
  by_contra hz
  have hne : r₁ ≠ r₂ := fun h => hz (h ▸ rfl)
  set δ := min (q s₀ r₁) (q s₀ r₂)
  have hδ : 0 < δ := lt_min h1 h2
  have hd1 : δ ≤ q s₀ r₁ := min_le_left _ _
  have hd2 : δ ≤ q s₀ r₂ := min_le_right _ _
  have vp := shift_valid hq hne (t := δ) hd1 (by linarith)
  have vm := shift_valid hq hne (t := -δ) (by linarith) (by linarith)
  have hp := hopt _ vp
  have hm := hopt _ vm
  -- outcome shift per z
  set c : Z → ℝ := fun z =>
    ps s₀ * δ * ((if ψ r₂ s₀ = z then 1 else 0) - (if ψ r₁ s₀ = z then 1 else 0))
  have hP : ∀ z, pZ ps ψ (shift q s₀ r₁ r₂ δ) z = pZ ps ψ q z + c z := fun z => by
    rw [pZ_shift]
  have hM : ∀ z, pZ ps ψ (shift q s₀ r₁ r₂ (-δ)) z = pZ ps ψ q z - c z := fun z => by
    rw [pZ_shift]; simp only [c]; ring
  have hpn : ∀ z, 0 ≤ pZ ps ψ q z + c z := fun z =>
    hP z ▸ pZ_nonneg hps ψ vp z
  have hmn : ∀ z, 0 ≤ pZ ps ψ q z - c z := fun z =>
    hM z ▸ pZ_nonneg hps ψ vm z
  have hc1 : c (ψ r₁ s₀) ≠ 0 := by
    intro h
    simp only [c, ite_true, if_neg (Ne.symm hz : ψ r₂ s₀ ≠ ψ r₁ s₀)] at h
    nlinarith [mul_pos hs hδ]
  have hsum : HZ ps ψ (shift q s₀ r₁ r₂ δ) + HZ ps ψ (shift q s₀ r₁ r₂ (-δ))
      < 2 * HZ ps ψ q := by
    simp only [HZ, hP, hM, ← sum_add_distrib, mul_sum]
    apply sum_lt_sum
    · exact fun z _ => mid_concave (hmn z) (hpn z)
    · exact ⟨ψ r₁ s₀, mem_univ _, mid_strict (hmn _) (hpn _) hc1⟩
  linarith

/-- **Their construction: pick one supported `r` per `s`.** The resulting map has the same
outcome distribution as the optimal regulator, so it is optimal too. -/
theorem select_optimal {ps : S → ℝ} (hps : ∀ s, 0 ≤ ps s) (ψ : R → S → Z)
    {q : S → R → ℝ} (hq : Valid q) (hopt : ∀ q', Valid q' → HZ ps ψ q ≤ HZ ps ψ q')
    (h : S → R) (hh : ∀ s, 0 < q s (h s)) (z : Z) : pZ ps ψ (det h) z = pZ ps ψ q z := by
  rw [pZ_det]
  refine sum_congr rfl fun s _ => ?_
  rcases (hps s).lt_or_eq with hs | hs
  · have : ∀ r, ps s * q s r * (if ψ r s = z then 1 else 0)
        = ps s * q s r * (if ψ (h s) s = z then 1 else 0) := by
      intro r
      rcases (hq.1 s r).lt_or_eq with hr | hr
      · rw [optimal_support_const hps ψ hq hopt hs hr (hh s)]
      · rw [← hr]; ring
    simp only [this, ← sum_mul, ← mul_sum, hq.2 s, mul_one]
  · simp [← hs]

/-- **Not every optimal regulator is a model.** With a constant outcome map every regulator is
optimal, including the uniform, non-deterministic one. -/
theorem optimal_not_model :
    ∃ (ps : Unit → ℝ) (ψ : Bool → Unit → Unit) (q : Unit → Bool → ℝ), Valid q ∧
      (∀ q', Valid q' → HZ ps ψ q ≤ HZ ps ψ q') ∧ ∀ h : Unit → Bool, q ≠ det h := by
  refine ⟨fun _ => 1, fun _ _ => (), fun _ _ => 1 / 2, ⟨fun _ _ => by norm_num, fun _ => ?_⟩,
    fun q' hq' => ?_, fun h e => ?_⟩
  · simp
  · simp only [HZ, pZ, Fintype.univ_unit, sum_singleton, ite_true, mul_one, one_mul,
      hq'.2 (), Fintype.sum_bool]
    norm_num
  · have := congrFun (congrFun e ()) (h ())
    simp [det] at this

end

end OWRV.GoodRegulator
