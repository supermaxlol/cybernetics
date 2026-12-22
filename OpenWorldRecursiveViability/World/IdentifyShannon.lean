/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.World.IdentifyAverage

/-!
# A probe tree within one probe of the entropy (OWRV-5e)

`IdentifyAverage.expected_length_ge` says no identifying probe tree beats the prior entropy in
bits. This module gives the matching upper bound.

* `kraft_converse`: lengths `l : Ω → ℕ` with `∑ ω, (1/2)^(l ω) ≤ 1` are the lengths of some
  injective, prefix-free family of binary words (the converse of Kraft's inequality). Mathlib
  v4.35 has only the forward direction, so the construction is done here: order the worlds by
  (length, index), let `c ω = ∑_{ν ≺ ω} 2^(l ω − l ν)`, and write `c ω` in `l ω` bits.
* `shannon_code`: for a prior with `p ω > 0`, the lengths `⌈log₂ (1/p ω)⌉` satisfy Kraft.
  The resulting probe tree has expected length `≤ H(p)/log 2 + 1`.
* `optimal_within_one`: together with the lower bound, the best expected number of probes lies
  between the entropy in bits and the entropy in bits plus one.

All of this is about the probe-tree model.
-/

namespace OWRV.IdentifyShannon

noncomputable section

open Finset Real InformationTheory OWRV.MaxEntropy OWRV.IdentifyAverage

/-! ### Fixed-width binary words -/

/-- `x` written in `l` bits, most significant first. -/
def bits : ℕ → ℕ → List Bool
  | 0, _ => []
  | l + 1, x => bits l (x / 2) ++ [x % 2 == 1]

@[simp] lemma length_bits (l x : ℕ) : (bits l x).length = l := by
  induction l generalizing x with
  | zero => rfl
  | succ l ih => simp [bits, ih]

lemma bits_prefix (a x : ℕ) : ∀ k, bits a (x / 2 ^ k) <+: bits (a + k) x
  | 0 => by simp
  | k + 1 => by
    have ih := bits_prefix a (x / 2) k
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at ih
    exact ih.trans (List.prefix_append _ _)

lemma bits_inj : ∀ (l : ℕ) {x y : ℕ}, x < 2 ^ l → y < 2 ^ l → bits l x = bits l y → x = y
  | 0, x, y, hx, hy, _ => by simp at hx hy; omega
  | l + 1, x, y, hx, hy, h => by
    simp only [bits] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    have hx' : x / 2 < 2 ^ l := by rw [Nat.div_lt_iff_lt_mul two_pos, ← pow_succ]; exact hx
    have hy' : y / 2 < 2 ^ l := by rw [Nat.div_lt_iff_lt_mul two_pos, ← pow_succ]; exact hy
    have hd := bits_inj l hx' hy' h1
    have hm : x % 2 = y % 2 := by
      simp only [List.cons.injEq, and_true] at h2
      rcases Nat.mod_two_eq_zero_or_one x with h3 | h3 <;>
        rcases Nat.mod_two_eq_zero_or_one y with h4 | h4 <;> simp_all
    omega

/-! ### The converse of Kraft's inequality -/

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Strict order on worlds: shorter first, ties broken by an enumeration. -/
def prec (l : Ω → ℕ) (ν ω : Ω) : Prop :=
  l ν < l ω ∨ (l ν = l ω ∧ (Fintype.equivFin Ω ν).val < (Fintype.equivFin Ω ω).val)

instance (l : Ω → ℕ) (ν ω : Ω) : Decidable (prec l ν ω) := by unfold prec; infer_instance

lemma prec_irrefl (l : Ω → ℕ) (ω : Ω) : ¬ prec l ω ω := by simp [prec]

lemma prec_trans (l : Ω → ℕ) {a b c : Ω} (h1 : prec l a b) (h2 : prec l b c) : prec l a c := by
  unfold prec at *; omega

lemma prec_le (l : Ω → ℕ) {a b : Ω} (h : prec l a b) : l a ≤ l b := by unfold prec at h; omega

lemma prec_total (l : Ω → ℕ) {a b : Ω} (h : a ≠ b) : prec l a b ∨ prec l b a := by
  have : (Fintype.equivFin Ω a).val ≠ (Fintype.equivFin Ω b).val := fun e =>
    h ((Fintype.equivFin Ω).injective (Fin.ext e))
  unfold prec; omega

/-- The integer whose `l ω`-bit expansion is the codeword of `ω`. -/
def cnum (l : Ω → ℕ) (ω : Ω) : ℕ := ∑ ν ∈ univ.filter (prec l · ω), 2 ^ (l ω - l ν)

/-- Every predecessor `ω'` pushes `cnum ω` past `2^(l ω − l ω') · (cnum ω' + 1)`. -/
lemma cnum_ge (l : Ω → ℕ) {ω' ω : Ω} (h : prec l ω' ω) :
    2 ^ (l ω - l ω') * (cnum l ω' + 1) ≤ cnum l ω := by
  have hsub : insert ω' (univ.filter (prec l · ω')) ⊆ univ.filter (prec l · ω) := by
    intro ν hν
    rw [mem_insert, mem_filter] at hν
    rw [mem_filter]
    rcases hν with rfl | ⟨_, hν⟩
    · exact ⟨mem_univ _, h⟩
    · exact ⟨mem_univ _, prec_trans l hν h⟩
  have hnot : ω' ∉ univ.filter (prec l · ω') := by simp [prec_irrefl]
  have hle := sum_le_sum_of_subset (f := fun ν => 2 ^ (l ω - l ν)) hsub
  rw [sum_insert hnot] at hle
  have hc : ∑ ν ∈ univ.filter (prec l · ω'), 2 ^ (l ω - l ν)
      = 2 ^ (l ω - l ω') * cnum l ω' := by
    rw [cnum, mul_sum]
    refine sum_congr rfl fun ν hν => ?_
    have h1 := prec_le l (mem_filter.1 hν).2
    have h2 := prec_le l h
    rw [← pow_add]
    congr 1
    omega
  rw [hc] at hle
  calc 2 ^ (l ω - l ω') * (cnum l ω' + 1)
      = 2 ^ (l ω - l ω') + 2 ^ (l ω - l ω') * cnum l ω' := by ring
    _ ≤ cnum l ω := hle

/-- Kraft makes `cnum ω` fit in `l ω` bits. -/
lemma cnum_lt (l : Ω → ℕ) (hK : ∑ ω, (1 / 2 : ℝ) ^ (l ω) ≤ 1) (ω : Ω) :
    cnum l ω < 2 ^ l ω := by
  set F := univ.filter (prec l · ω)
  have hnot : ω ∉ F := by simp [F, prec_irrefl]
  have hF : ∑ ν ∈ F, (1 / 2 : ℝ) ^ l ν + (1 / 2 : ℝ) ^ l ω ≤ 1 := by
    have := sum_le_sum_of_subset_of_nonneg (f := fun ν => (1 / 2 : ℝ) ^ l ν)
      (subset_univ (insert ω F)) (fun _ _ _ => by positivity)
    rw [sum_insert hnot] at this
    linarith
  have hcast : (cnum l ω : ℝ) = (2 : ℝ) ^ l ω * ∑ ν ∈ F, (1 / 2 : ℝ) ^ l ν := by
    rw [cnum, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun ν hν => ?_
    have hle := prec_le l (mem_filter.1 hν).2
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_sub₀ _ two_ne_zero hle, one_div, inv_pow]
  have hone : (2 : ℝ) ^ l ω * (1 / 2 : ℝ) ^ l ω = 1 := by rw [← mul_pow]; norm_num
  have hpos : (0 : ℝ) < 2 ^ l ω := by positivity
  have : (cnum l ω : ℝ) < 2 ^ l ω := by
    rw [hcast]
    nlinarith [mul_le_mul_of_nonneg_left hF hpos.le]
  exact_mod_cast this

/-- The codeword. -/
def code (l : Ω → ℕ) (ω : Ω) : List Bool := bits (l ω) (cnum l ω)

@[simp] lemma length_code (l : Ω → ℕ) (ω : Ω) : (code l ω).length = l ω := length_bits _ _

/-- No codeword is a prefix of a different one. -/
lemma code_not_prefix (l : Ω → ℕ) (hK : ∑ ω, (1 / 2 : ℝ) ^ (l ω) ≤ 1) {ω' ω : Ω}
    (hne : ω' ≠ ω) (hp : code l ω' <+: code l ω) : False := by
  have hlen : l ω' ≤ l ω := by simpa using hp.length_le
  -- the first `l ω'` bits of `code ω` encode `cnum ω / 2^d`
  obtain ⟨d, hd⟩ : ∃ d, l ω = l ω' + d := ⟨l ω - l ω', by omega⟩
  have hpre : bits (l ω') (cnum l ω / 2 ^ d) <+: code l ω := by
    rw [code, hd]; exact bits_prefix _ _ d
  have heq : code l ω' = bits (l ω') (cnum l ω / 2 ^ d) :=
    List.prefix_of_prefix_length_le hp hpre (by simp) |>.eq_of_length (by simp)
  have hlt : cnum l ω < 2 ^ l ω' * 2 ^ d := by rw [← pow_add, ← hd]; exact cnum_lt l hK ω
  have hq : cnum l ω / 2 ^ d < 2 ^ l ω' :=
    (Nat.div_lt_iff_lt_mul (by positivity)).2 hlt
  have hc : cnum l ω' = cnum l ω / 2 ^ d := bits_inj _ (cnum_lt l hK ω') hq heq
  rcases prec_total l hne with h | h
  · have hge := cnum_ge l h
    have hd' : l ω - l ω' = d := by omega
    rw [hd'] at hge
    have : cnum l ω' + 1 ≤ cnum l ω / 2 ^ d :=
      (Nat.le_div_iff_mul_le (by positivity)).2 (by linarith [hge])
    omega
  · have hl : l ω = l ω' := le_antisymm (prec_le l h) hlen
    have hd0 : d = 0 := by omega
    subst hd0
    have hge := cnum_ge l h
    simp only [hl, Nat.sub_self, pow_zero, one_mul] at hge
    simp only [pow_zero, Nat.div_one] at hc
    omega

/-- **Converse of Kraft's inequality.** -/
theorem kraft_converse (l : Ω → ℕ) (hK : ∑ ω, (1 / 2 : ℝ) ^ (l ω) ≤ 1) :
    Function.Injective (code l) ∧ IsPrefixFree (Set.range (code l)) ∧
      ∀ ω, (code l ω).length = l ω := by
  refine ⟨fun a b hab => ?_, ?_, length_code l⟩
  · by_contra hne
    exact code_not_prefix l hK hne (hab ▸ List.prefix_refl _)
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    by_cases h : a = b
    · rw [h]
    · exact (code_not_prefix l hK h hab).elim

/-! ### Shannon lengths -/

/-- `⌈log₂ (1/p)⌉`. -/
def shLen (p : Ω → ℝ) (ω : Ω) : ℕ := ⌈-Real.log (p ω) / Real.log 2⌉₊

lemma half_pow_shLen_le {p : Ω → ℝ} (ω : Ω) (hp : 0 < p ω) :
    (1 / 2 : ℝ) ^ shLen p ω ≤ p ω := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : -Real.log (p ω) / Real.log 2 ≤ shLen p ω := Nat.le_ceil _
  have h1 : -Real.log (p ω) ≤ shLen p ω * Real.log 2 := by
    rwa [div_le_iff₀ hl2] at hc
  have h2 : Real.log ((1 / 2 : ℝ) ^ shLen p ω) ≤ Real.log (p ω) := by
    rw [Real.log_pow, one_div, Real.log_inv]; linarith
  exact (Real.log_le_log_iff (by positivity) hp).1 h2

lemma kraft_shLen {p : Ω → ℝ} (hp : ∀ ω, 0 < p ω) (h1 : ∑ ω, p ω = 1) :
    ∑ ω, (1 / 2 : ℝ) ^ shLen p ω ≤ 1 :=
  (sum_le_sum fun ω _ => half_pow_shLen_le ω (hp ω)).trans h1.le

/-- **Shannon: some identifying probe tree uses at most entropy + 1 probes on average.** -/
theorem shannon_code {p : Ω → ℝ} (hp : ∀ ω, 0 < p ω) (h1 : ∑ ω, p ω = 1) :
    ∃ c : Ω → List Bool, Function.Injective c ∧ IsPrefixFree (Set.range c) ∧
      expLen p c ≤ entropy p / Real.log 2 + 1 := by
  obtain ⟨hinj, hpf, hlen⟩ := kraft_converse (shLen p) (kraft_shLen hp h1)
  refine ⟨code (shLen p), hinj, hpf, ?_⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hceil : ∀ ω, (shLen p ω : ℝ) ≤ -Real.log (p ω) / Real.log 2 + 1 := by
    intro ω
    have hnn : 0 ≤ -Real.log (p ω) / Real.log 2 := by
      apply div_nonneg _ hl2.le
      have : p ω ≤ 1 := h1 ▸ single_le_sum (fun ν _ => (hp ν).le) (mem_univ ω)
      linarith [Real.log_nonpos (hp ω).le this]
    exact (Nat.ceil_lt_add_one hnn).le
  calc expLen p (code (shLen p)) = ∑ ω, p ω * (shLen p ω : ℝ) := by simp [expLen, hlen]
    _ ≤ ∑ ω, p ω * (-Real.log (p ω) / Real.log 2 + 1) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hceil ω) (hp ω).le
    _ = entropy p / Real.log 2 + 1 := by
        rw [entropy, sum_div]
        simp only [mul_add, mul_one, sum_add_distrib, h1]
        congr 1
        refine sum_congr rfl fun ω _ => ?_
        rw [negMulLog]
        ring

/-- **The best expected probe count lies within one probe of the entropy in bits.** -/
theorem optimal_within_one {p : Ω → ℝ} (hp : ∀ ω, 0 < p ω) (h1 : ∑ ω, p ω = 1) :
    (∀ c : Ω → List Bool, Function.Injective c → IsPrefixFree (Set.range c) →
      entropy p / Real.log 2 ≤ expLen p c) ∧
    ∃ c : Ω → List Bool, Function.Injective c ∧ IsPrefixFree (Set.range c) ∧
      expLen p c ≤ entropy p / Real.log 2 + 1 :=
  ⟨fun _ hc hpf => expected_length_ge (fun ω => (hp ω).le) h1 hc hpf, shannon_code hp h1⟩

end

end OWRV.IdentifyShannon
