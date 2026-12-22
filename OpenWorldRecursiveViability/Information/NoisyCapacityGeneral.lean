/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Information.NoisyCapacity

/-!
# General-prior noisy probing converse and random-coding achievability on BSC(ε)

Extends `NoisyCapacity` (which proved the uniform-prior weak converse `s · log |Ω| ≤ T (log 2 - H₂(ε)) + log 2`)
in two directions:

1. **General non-uniform prior Fano–Shannon converse (`weak_converse_general`):**
   For ANY prior distribution `p` on `Ω` and ANY causal adaptive noisy probing strategy with flip
   rate `ε ∈ [0, 1]`, the success probability `s = success p ε ans g` satisfies
     `H(p) ≤ binEntropy (1 - s) + (1 - s) * log (|Ω| - 1) + T * (log 2 - binEntropy ε)`.
2. **Random-coding achievability (`bsc_achievable`):**
   For ANY `M ≥ 1`, blocklength `T`, and crossover rate `0 ≤ ε ≤ 1/2`, there exists a deterministic
   non-adaptive probe codebook `code : Fin M → (Fin T → Bool)` and ML decoder `g` whose uniform-prior
   success probability satisfies
     `1 - (M - 1) * ((1 + 2 * √(ε * (1 - ε))) / 2) ^ T ≤ success ...`.
   In particular, for every `ε < 1/2`, the Gallager cutoff factor `γ(ε) = (1 + 2√(ε(1-ε))) / 2`
   is strictly `< 1` (`cutoff_lt_one`), proving positive reliable identification rate on `BSC(ε)`.

Statements about the binary symmetric noisy-probing model only.
-/

namespace OWRV.NoisyCapacityGeneral

open Finset Real OWRV.NoisyProbe OWRV.NoisyProbeBound OWRV.FiniteEntropy OWRV.NoisyCapacity

/-! ### 1. Non-uniform prior Fano–Shannon converse -/

/-- **General-prior weak converse on `BSC(ε)`:** for any prior `p` on `Ω`, any causal adaptive
`T`-probe strategy `ans`, and any decoder `g`,
  `H(p) ≤ binEntropy (1 - s) + (1 - s) * log (|Ω| - 1) + T * (log 2 - binEntropy ε)`. -/
theorem weak_converse_general {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {T : ℕ}
    {p : Ω → ℝ} (hp0 : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    {ans : Fin T → Ω → (Fin T → Bool) → Bool} (hc : Causal ans) (g : (Fin T → Bool) → Ω) :
    H p ≤ binEntropy (1 - success p ε ans g) +
      (1 - success p ε ans g) * log ((Fintype.card Ω - 1 : ℕ) : ℝ) +
      T * (log 2 - binEntropy ε) := by
  set P : (Fin T → Bool) → Ω → ℝ := fun y ω => p ω * lik ε ans ω y with hP
  have hl0 : ∀ ω y, 0 ≤ lik ε ans ω y := fun ω y => lik_nonneg h0 h1 ans ω y
  have hP0 : ∀ y ω, 0 ≤ P y ω := fun y ω => mul_nonneg (hp0 ω) (hl0 ω y)
  have hP1 : ∑ y, ∑ ω, P y ω = 1 := by
    rw [sum_comm]
    simp_rw [hP, ← mul_sum, lik_sum hc, mul_one, hp1]
  set s := success p ε ans g with hs
  have hsucc : s = ∑ y, P y (g y) := by
    rw [hs, success]
    refine sum_congr rfl fun y _ => ?_
    simp only [mul_ite, mul_one, mul_zero, hP]
    rw [sum_ite_eq]; simp
  have hPe : ∑ y, ∑ ω ∈ univ.erase (g y), P y ω = 1 - s := by
    rw [hsucc, ← hP1, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← add_sum_erase _ _ (mem_univ (g y))]; ring
  have hF := fano P hP0 hP1 g
  rw [hPe] at hF
  have hjoint : ∑ y, ∑ ω, negMulLog (P y ω) = H p + T * binEntropy ε := by
    rw [sum_comm]
    simp_rw [hP, negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum, lik_sum hc]
    have hl : ∀ ω, ∑ y, negMulLog (lik ε ans ω y) = T * binEntropy ε := fun ω => lik_entropy hc ε ω
    simp_rw [hl, one_mul, ← sum_mul, hp1, one_mul]
    rfl
  have hout : ∑ y, negMulLog (marg P y) ≤ T * log 2 := by
    have := H_le_log_card (p := marg P) (fun y => sum_nonneg fun ω _ => hP0 y ω)
      (by simpa [marg] using hP1)
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, log_pow] at this
    simpa [H] using this
  have hlow : H p + T * binEntropy ε - T * log 2 ≤ condH P := by
    rw [condH, sum_sub_distrib, hjoint]; linarith
  linarith

/-! ### 2. Random-coding achievability on BSC(ε) -/

/-- Likelihood of receiving `y` when transmitting codeword `x` over `BSC(ε)`. -/
noncomputable def bscWord {T : ℕ} (ε : ℝ) (x y : Fin T → Bool) : ℝ :=
  ∏ t : Fin T, if y t = x t then 1 - ε else ε

theorem bscWord_nonneg {T : ℕ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x y : Fin T → Bool) :
    0 ≤ bscWord ε x y :=
  prod_nonneg fun t _ => by split_ifs <;> linarith

theorem bscWord_sum {T : ℕ} {ε : ℝ} (x : Fin T → Bool) :
    ∑ y : Fin T → Bool, bscWord ε x y = 1 := by
  have heq : ∀ y : Fin T → Bool, bscWord ε x y = ∏ t : Fin T, bsc ε (xor (y t) (x t)) := by
    intro y; unfold bscWord bsc
    refine prod_congr rfl fun t _ => ?_
    cases y t <;> cases x t <;> simp
  simp_rw [heq]
  have hbij : Function.Bijective (fun y : Fin T → Bool => fun t => xor (y t) (x t)) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun z t => xor (z t) (x t), ?_, ?_⟩
    · intro y; funext t; dsimp only; cases y t <;> cases x t <;> rfl
    · intro z; funext t; dsimp only; cases z t <;> cases x t <;> rfl
  exact (hbij.sum_comp (fun z : Fin T → Bool => ∏ t, bsc ε (z t))).trans
    (prod_mass (bsc_sum ε) T)

/-- Non-adaptive probe rule built from a deterministic codebook `code : Ω → (Fin T → Bool)`. -/
def codeAns {Ω : Type*} {T : ℕ} (code : Ω → Fin T → Bool) :
    Fin T → Ω → (Fin T → Bool) → Bool :=
  fun t ω _ => code ω t

theorem codeAns_causal {Ω : Type*} {T : ℕ} (code : Ω → Fin T → Bool) :
    Causal (codeAns code) := fun _ _ _ _ _ => rfl

theorem lik_codeAns {Ω : Type*} {T : ℕ} (ε : ℝ) (code : Ω → Fin T → Bool) (ω : Ω)
    (y : Fin T → Bool) :
    lik ε (codeAns code) ω y = bscWord ε (code ω) y := rfl

/-- Maximum-likelihood decoder for a finite codebook `code`. -/
noncomputable def mlDec {Ω : Type*} [Fintype Ω] [Nonempty Ω] {T : ℕ} (ε : ℝ)
    (code : Ω → Fin T → Bool) (y : Fin T → Bool) : Ω :=
  (Finset.exists_max_image univ (fun ω => bscWord ε (code ω) y) univ_nonempty).choose

theorem mlDec_max {Ω : Type*} [Fintype Ω] [Nonempty Ω] {T : ℕ} (ε : ℝ)
    (code : Ω → Fin T → Bool) (y : Fin T → Bool) (ω : Ω) :
    bscWord ε (code ω) y ≤ bscWord ε (code (mlDec ε code y)) y :=
  (Finset.exists_max_image univ (fun ω => bscWord ε (code ω) y) univ_nonempty).choose_spec.2
    ω (mem_univ ω)

/-- Bhattacharyya error bound for ML decoding of a fixed codebook `code`. -/
theorem ml_error_le_bc {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {T : ℕ}
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (code : Ω → Fin T → Bool) :
    1 - success (fun _ => 1 / (Fintype.card Ω : ℝ)) ε (codeAns code) (mlDec ε code) ≤
      (1 / (Fintype.card Ω : ℝ)) *
        ∑ ω : Ω, ∑ ω' ∈ univ.erase ω, ∑ y : Fin T → Bool,
          sqrt (bscWord ε (code ω) y * bscWord ε (code ω') y) := by
  set n : ℝ := (Fintype.card Ω : ℝ)
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  have h1s : (1 : ℝ) = ∑ y : Fin T → Bool, ∑ ω : Ω, (1 / n) * bscWord ε (code ω) y := by
    rw [sum_comm]
    simp_rw [← mul_sum, bscWord_sum]
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
    unfold n; field_simp
  have hsucc : success (fun _ => 1 / n) ε (codeAns code) (mlDec ε code) =
      ∑ y : Fin T → Bool, ∑ ω : Ω,
        (1 / n) * bscWord ε (code ω) y * (if mlDec ε code y = ω then 1 else 0) := rfl
  have herr : 1 - success (fun _ => 1 / n) ε (codeAns code) (mlDec ε code) =
      (1 / n) * ∑ ω : Ω, ∑ y : Fin T → Bool,
        bscWord ε (code ω) y * (if mlDec ε code y = ω then 0 else 1) := by
    calc 1 - success (fun _ => 1 / n) ε (codeAns code) (mlDec ε code)
        = (∑ y : Fin T → Bool, ∑ ω : Ω, (1 / n) * bscWord ε (code ω) y) -
            ∑ y : Fin T → Bool, ∑ ω : Ω,
              (1 / n) * bscWord ε (code ω) y * (if mlDec ε code y = ω then 1 else 0) := by
            rw [← h1s, ← hsucc]
      _ = ∑ y : Fin T → Bool, ∑ ω : Ω,
            (1 / n) * (bscWord ε (code ω) y * (if mlDec ε code y = ω then 0 else 1)) := by
            rw [← sum_sub_distrib]
            refine sum_congr rfl fun y _ => ?_
            rw [← sum_sub_distrib]
            refine sum_congr rfl fun ω _ => ?_
            split_ifs <;> ring
      _ = ∑ ω : Ω, ∑ y : Fin T → Bool,
            (1 / n) * (bscWord ε (code ω) y * (if mlDec ε code y = ω then 0 else 1)) :=
            sum_comm
      _ = (1 / n) * ∑ ω : Ω, ∑ y : Fin T → Bool,
            bscWord ε (code ω) y * (if mlDec ε code y = ω then 0 else 1) := by
            simp_rw [← mul_sum]
  rw [herr]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine sum_le_sum fun ω _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  by_cases heq : mlDec ε code y = ω
  · simp only [heq, ↓reduceIte, mul_zero]
    exact sum_nonneg fun ω' _ => sqrt_nonneg _
  · simp only [heq, ↓reduceIte, mul_one]
    have hmem : mlDec ε code y ∈ univ.erase ω := mem_erase.mpr ⟨heq, mem_univ _⟩
    have hmax := mlDec_max ε code y ω
    have hnn := bscWord_nonneg h0 h1 (code ω) y
    have hsq : bscWord ε (code ω) y ≤
        sqrt (bscWord ε (code ω) y * bscWord ε (code (mlDec ε code y)) y) := by
      calc bscWord ε (code ω) y
          = sqrt (bscWord ε (code ω) y ^ 2) := (sqrt_sq hnn).symm
        _ ≤ sqrt (bscWord ε (code ω) y * bscWord ε (code (mlDec ε code y)) y) :=
            sqrt_le_sqrt (by nlinarith)
    exact hsq.trans (single_le_sum (f := fun ω' => sqrt (bscWord ε (code ω) y * bscWord ε (code ω') y))
      (fun _ _ => sqrt_nonneg _) hmem)

/-- Single-bit Bhattacharyya average over uniform `(u, v) ∈ Bool × Bool`. -/
noncomputable def cutoff (ε : ℝ) : ℝ := (1 + 2 * sqrt (ε * (1 - ε))) / 2

theorem cutoff_lt_one {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) : cutoff ε < 1 := by
  unfold cutoff
  have hsq : ε * (1 - ε) < (1 / 2 : ℝ) ^ 2 := by nlinarith
  have hs : sqrt (ε * (1 - ε)) < 1 / 2 := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact sqrt_lt_sqrt (by nlinarith) hsq
  linarith

private theorem sqrt_prod_eq {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    sqrt (∏ i ∈ s, f i) = ∏ i ∈ s, sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.sqrt_mul (hf a (Finset.mem_insert_self a s)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem avg_bc_pair {T : ℕ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∑ x : Fin T → Bool, ∑ x' : Fin T → Bool,
      ((1 / 4 : ℝ) ^ T * ∑ y : Fin T → Bool, sqrt (bscWord ε x y * bscWord ε x' y)) =
        cutoff ε ^ T := by
  have hinner : ∀ x x' : Fin T → Bool,
      ∑ y : Fin T → Bool, sqrt (bscWord ε x y * bscWord ε x' y) =
        ∏ t : Fin T, (if x t = x' t then (1 : ℝ) else 2 * sqrt (ε * (1 - ε))) := by
    intro x x'
    have hprod : ∀ y : Fin T → Bool,
        sqrt (bscWord ε x y * bscWord ε x' y) =
          ∏ t : Fin T, sqrt ((if y t = x t then 1 - ε else ε) *
            (if y t = x' t then 1 - ε else ε)) := by
      intro y
      unfold bscWord
      rw [← Finset.prod_mul_distrib, sqrt_prod_eq _ fun t _ =>
        mul_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun t b =>
      sqrt ((if b = x t then 1 - ε else ε) * (if b = x' t then 1 - ε else ε)))]
    refine prod_congr rfl fun t _ => ?_
    rw [Fintype.sum_bool]
    cases x t <;> cases x' t <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    · rw [Real.sqrt_mul_self h0, Real.sqrt_mul_self (by linarith)]; ring
    · rw [mul_comm ε (1 - ε)]; ring
    · rw [mul_comm ε (1 - ε)]; ring
    · rw [Real.sqrt_mul_self (by linarith), Real.sqrt_mul_self h0]; ring
  simp_rw [hinner]
  -- Pull (1/4)^T inside the double sum and factor over t : Fin T
  have hfact : ∀ x x' : Fin T → Bool,
      (1 / 4 : ℝ) ^ T * ∏ t : Fin T, (if x t = x' t then (1 : ℝ) else 2 * sqrt (ε * (1 - ε))) =
        ∏ t : Fin T, (1 / 4 : ℝ) * (if x t = x' t then (1 : ℝ) else 2 * sqrt (ε * (1 - ε))) := by
    intro x x'
    rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin]
  simp_rw [hfact]
  -- Pair (x, x') as Fin T → Bool × Bool and apply Fintype.prod_sum
  let e : (Fin T → Bool) × (Fin T → Bool) ≃ (Fin T → Bool × Bool) :=
    { toFun := fun p t => (p.1 t, p.2 t)
      invFun := fun f => (fun t => (f t).1, fun t => (f t).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_prod_type (f := fun p : (Fin T → Bool) × (Fin T → Bool) =>
      ∏ t : Fin T, (1 / 4 : ℝ) * (if p.1 t = p.2 t then (1 : ℝ) else 2 * sqrt (ε * (1 - ε)))),
    ← e.symm.sum_comp]
  have hrew : ∀ f : Fin T → Bool × Bool,
      ∏ t : Fin T, (1 / 4 : ℝ) * (if (e.symm f).1 t = (e.symm f).2 t then (1 : ℝ)
        else 2 * sqrt (ε * (1 - ε))) =
      ∏ t : Fin T, (1 / 4 : ℝ) * (if (f t).1 = (f t).2 then (1 : ℝ)
        else 2 * sqrt (ε * (1 - ε))) := fun _ => rfl
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun (_ : Fin T) (p : Bool × Bool) =>
    (1 / 4 : ℝ) * (if p.1 = p.2 then (1 : ℝ) else 2 * sqrt (ε * (1 - ε))))]
  have hbit :
      ∑ p : Bool × Bool, (1 / 4 : ℝ) * (if p.1 = p.2 then (1 : ℝ) else 2 * sqrt (ε * (1 - ε))) =
        cutoff ε := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, cutoff]
    ring
  simp_rw [hbit]
  rw [Finset.prod_const, card_univ, Fintype.card_fin]

/-- **Random-coding achievability on `BSC(ε)`:** for any finite nonempty `Ω`, blocklength `T`,
and flip probability `ε ∈ [0, 1]`, there exists a deterministic codebook `code : Ω → (Fin T → Bool)`
and decoder `g` achieving uniform-prior success probability at least
`1 - (|Ω| - 1) * ((1 + 2 √(ε (1 - ε))) / 2)^T`. -/
theorem bsc_achievable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {T : ℕ}
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∃ (code : Ω → Fin T → Bool) (g : (Fin T → Bool) → Ω),
      1 - ((Fintype.card Ω - 1 : ℕ) : ℝ) * cutoff ε ^ T ≤
        success (fun _ => 1 / (Fintype.card Ω : ℝ)) ε (codeAns code) g := by
  set M := Fintype.card Ω
  set n : ℝ := (M : ℝ)
  have hn : 0 < n := by unfold n M; exact_mod_cast Fintype.card_pos
  set N : ℝ := (Fintype.card (Ω → Fin T → Bool) : ℝ)
  have hN : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  -- Average the Bhattacharyya bound over all codebooks
  set B : (Ω → Fin T → Bool) → ℝ := fun code =>
    (1 / n) * ∑ ω : Ω, ∑ ω' ∈ univ.erase ω, ∑ y : Fin T → Bool,
      sqrt (bscWord ε (code ω) y * bscWord ε (code ω') y)
  have havg : (∑ code : Ω → Fin T → Bool, B code) = N * (((M - 1 : ℕ) : ℝ) * cutoff ε ^ T) := by
    have hpair : ∀ ω : Ω, ∀ ω' ∈ univ.erase ω,
        ∑ code : Ω → Fin T → Bool, ∑ y : Fin T → Bool,
          sqrt (bscWord ε (code ω) y * bscWord ε (code ω') y) =
            N * cutoff ε ^ T := by
      intro ω ω' hmem
      have hne : ω' ≠ ω := (mem_erase.mp hmem).1
      -- Split codebook into (code ω, code ω', rest on Ω \ {ω, ω'})
      set rest := (univ.erase ω).erase ω'
      let split : (Ω → Fin T → Bool) ≃
          ((Fin T → Bool) × (Fin T → Bool)) × (rest → Fin T → Bool) :=
        { toFun := fun code => ((code ω, code ω'), fun u => code u.1)
          invFun := fun p u =>
            if h1 : u = ω then p.1.1
            else if h2 : u = ω' then p.1.2
            else p.2 ⟨u, mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_univ u⟩⟩⟩
          left_inv := fun code => by
            funext u
            by_cases h1 : u = ω
            · subst h1; simp
            · by_cases h2 : u = ω'
              · subst h2; simp [hne]
              · simp [h1, h2]
          right_inv := fun ⟨⟨x, x'⟩, r⟩ => by
            ext1
            · ext1
              · simp
              · simp [hne]
            · funext ⟨u, hu⟩
              have hu1 : u ≠ ω' := (mem_erase.mp hu).1
              have hu2 : u ≠ ω := (mem_erase.mp (mem_erase.mp hu).2).1
              simp [hu1, hu2] }
      rw [← split.symm.sum_comp, Fintype.sum_prod_type]
      have hconst : ∀ p : (Fin T → Bool) × (Fin T → Bool), ∀ r : rest → Fin T → Bool,
          ∑ y : Fin T → Bool, sqrt (bscWord ε (split.symm (p, r) ω) y *
              bscWord ε (split.symm (p, r) ω') y) =
            ∑ y : Fin T → Bool, sqrt (bscWord ε p.1 y * bscWord ε p.2 y) := by
        intro p r
        have h1 : split.symm (p, r) ω = p.1 := by simp [split]
        have h2 : split.symm (p, r) ω' = p.2 := by simp [split, hne]
        rw [h1, h2]
      simp_rw [hconst, sum_const, card_univ, nsmul_eq_mul]
      rw [Fintype.sum_prod_type]
      simp_rw [← mul_sum]
      have hcard_eq : N = (Fintype.card (rest → Fin T → Bool) : ℝ) * (4 : ℝ) ^ T := by
        have hce : Fintype.card (Ω → Fin T → Bool) =
            2 ^ T * 2 ^ T * Fintype.card (rest → Fin T → Bool) := by
          calc Fintype.card (Ω → Fin T → Bool)
              = Fintype.card (((Fin T → Bool) × (Fin T → Bool)) × (rest → Fin T → Bool)) :=
                  Fintype.card_congr split
            _ = Fintype.card (Fin T → Bool) * Fintype.card (Fin T → Bool) *
                  Fintype.card (rest → Fin T → Bool) := by
                  rw [Fintype.card_prod, Fintype.card_prod]
            _ = 2 ^ T * 2 ^ T * Fintype.card (rest → Fin T → Bool) := by
                  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        unfold N
        rw [hce]; push_cast
        have : ((2 : ℝ) ^ T * (2 : ℝ) ^ T) = (4 : ℝ) ^ T := by rw [← mul_pow]; norm_num
        rw [this]; ring
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ T := by positivity
      have hsum_bc : ∑ x : Fin T → Bool, ∑ x' : Fin T → Bool,
          ∑ y : Fin T → Bool, sqrt (bscWord ε x y * bscWord ε x' y) =
            (4 : ℝ) ^ T * cutoff ε ^ T := by
        have h := avg_bc_pair (T := T) h0 h1
        rw [← h]
        have hmul : (4 : ℝ) ^ T * ((1 / 4 : ℝ) ^ T) = 1 := by rw [← mul_pow]; norm_num
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun x' _ => ?_
        rw [← mul_assoc, hmul, one_mul]
      rw [hsum_bc, hcard_eq]
      ring
    unfold B
    rw [← mul_sum, sum_comm]
    have hinner : ∑ ω : Ω, ∑ code : Ω → Fin T → Bool,
        ∑ ω' ∈ univ.erase ω, ∑ y : Fin T → Bool,
          sqrt (bscWord ε (code ω) y * bscWord ε (code ω') y) =
        ∑ ω : Ω, ((M - 1 : ℕ) : ℝ) * (N * cutoff ε ^ T) := by
      refine sum_congr rfl fun ω _ => ?_
      rw [sum_comm]
      have hsum := sum_congr rfl fun ω' (hmem : ω' ∈ univ.erase ω) => hpair ω ω' hmem
      rw [hsum, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ ω), card_univ]
    rw [hinner, sum_const, card_univ, nsmul_eq_mul]
    unfold n M
    field_simp
  -- Probabilistic method: some codebook achieves B code ≤ (M - 1) * cutoff ε ^ T
  have hex : ∃ code : Ω → Fin T → Bool, B code ≤ ((M - 1 : ℕ) : ℝ) * cutoff ε ^ T := by
    by_contra hno
    push Not at hno
    have hlt : N * (((M - 1 : ℕ) : ℝ) * cutoff ε ^ T) < ∑ code : Ω → Fin T → Bool, B code := by
      have hsum : ∑ _code : Ω → Fin T → Bool, ((M - 1 : ℕ) : ℝ) * cutoff ε ^ T <
          ∑ code : Ω → Fin T → Bool, B code :=
        sum_lt_sum_of_nonempty univ_nonempty fun code _ => hno code
      simpa [N, sum_const, card_univ, nsmul_eq_mul] using hsum
    linarith
  obtain ⟨code, hcode⟩ := hex
  refine ⟨code, mlDec ε code, ?_⟩
  have hml := ml_error_le_bc h0 h1 code
  have hle : 1 - success (fun _ => 1 / (Fintype.card Ω : ℝ)) ε (codeAns code) (mlDec ε code) ≤
      B code := hml
  linarith

end OWRV.NoisyCapacityGeneral
