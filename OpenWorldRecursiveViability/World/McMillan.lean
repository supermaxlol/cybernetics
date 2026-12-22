/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.World.IdentifyShannon

/-!
# McMillan's inequality for uniquely decodable codes

Closes the coding item in Open Question 7 (`README.md`). `IdentifyAverage` and `IdentifyShannon`
established Kraft's inequality and the entropy bound for prefix-free codes; this module extends
both to arbitrary uniquely decodable codes via Karush–McMillan's power-expansion proof.

* **`UniquelyDecodable`**: concatenation `(w.map c).flatten` is injective on `List Ω`.
* **`prefix_free_uniquely_decodable`**: every injective prefix-free code with nonempty codewords
  is uniquely decodable.
* **`mcmillan_inequality`**: for any uniquely decodable code `c : Ω → List α` over a nonempty
  finite alphabet `α` of size `D`,
    `∑ ω : Ω, (1 / D) ^ (c ω).length ≤ 1`.
* **`mcmillan_binary`**: binary specialization `∑ ω, (1 / 2) ^ (c ω).length ≤ 1`.
* **`ud_exists_prefix_free`**: every uniquely decodable binary code admits an injective
  prefix-free binary code with the exact same codeword lengths (`IdentifyShannon.kraft_converse`).
* **`ud_expected_length_ge`**: expected length of any uniquely decodable binary code is at least
  `entropy p / log 2`.

Statements about finite codes only.
-/

namespace OWRV.McMillan

noncomputable section

open Finset Real InformationTheory OWRV.MaxEntropy OWRV.IdentifyAverage OWRV.IdentifyShannon

variable {Ω α : Type*}

/-- A code `c : Ω → List α` is uniquely decodable if concatenating codewords is injective on
finite message lists. -/
def UniquelyDecodable (c : Ω → List α) : Prop :=
  Function.Injective fun w : List Ω => (w.map c).flatten

theorem ud_injective {c : Ω → List α} (hud : UniquelyDecodable c) : Function.Injective c := by
  intro a b h
  have h1 : ([a].map c).flatten = ([b].map c).flatten := by simpa using h
  have h2 := hud h1
  simpa using h2

theorem ud_nonempty {c : Ω → List α} (hud : UniquelyDecodable c) (ω : Ω) : c ω ≠ [] := by
  intro h
  have h1 : ([ω].map c).flatten = ([].map c).flatten := by simp [h]
  have h2 := hud h1
  simp at h2

/-- Every injective prefix-free code with nonempty codewords is uniquely decodable. -/
theorem prefix_free_uniquely_decodable {c : Ω → List α} (hinj : Function.Injective c)
    (hne : ∀ ω, c ω ≠ []) (hpf : IsPrefixFree (Set.range c)) : UniquelyDecodable c := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ h
    cases w₂ with
    | nil => rfl
    | cons b bs =>
      simp only [List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons] at h
      have hcb : c b = [] := (List.append_eq_nil_iff.mp h.symm).1
      exact absurd hcb (hne b)
  | cons a as ih =>
    intro w₂ h
    cases w₂ with
    | nil =>
      simp only [List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons] at h
      have hca : c a = [] := (List.append_eq_nil_iff.mp h).1
      exact absurd hca (hne a)
    | cons b bs =>
      simp only [List.map_cons, List.flatten_cons] at h
      have hab : a = b := by
        rcases List.append_eq_append_iff.mp h with ⟨l, hcb, _⟩ | ⟨l, hca, _⟩
        · have hpre : c a <+: c b := ⟨l, hcb.symm⟩
          exact hinj (hpf (c a) ⟨a, rfl⟩ (c b) ⟨b, rfl⟩ hpre)
        · have hpre : c b <+: c a := ⟨l, hca.symm⟩
          exact (hinj (hpf (c b) ⟨b, rfl⟩ (c a) ⟨a, rfl⟩ hpre)).symm
      subst hab
      have hrest : (as.map c).flatten = (bs.map c).flatten := List.append_cancel_left h
      rw [ih hrest]

private theorem sum_pow_eq [Fintype Ω] (f : Ω → ℝ) :
    ∀ k : ℕ, (∑ ω : Ω, f ω) ^ k = ∑ w : Fin k → Ω, ∏ i : Fin k, f (w i) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, Finset.sum_mul]
    rw [← (Fin.consEquiv fun _ => Ω).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [Fin.prod_univ_succ]

private theorem flatten_ofFn_length (c : Ω → List α) :
    ∀ {k : ℕ} (w : Fin k → Ω),
      (((List.ofFn w).map c).flatten).length = ∑ i : Fin k, (c (w i)).length := by
  intro k
  induction k with
  | zero => intro w; simp
  | succ k ih =>
    intro w
    rw [List.ofFn_succ, List.map_cons, List.flatten_cons, List.length_append, Fin.sum_univ_succ,
      ih (fun i => w i.succ)]

private theorem one_add_quad_le_pow {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ k : ℕ, 1 + ((k + 1 : ℕ) : ℝ) * δ + ((k * (k + 1) : ℕ) : ℝ) / 2 * δ ^ 2 ≤
      (1 + δ) ^ (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (1 + δ) * (1 + ((k + 1 : ℕ) : ℝ) * δ + ((k * (k + 1) : ℕ) : ℝ) / 2 * δ ^ 2) ≤
        (1 + δ) * (1 + δ) ^ (k + 1) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    rw [← pow_succ'] at hmul
    have hnonneg : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) / 2 * δ ^ 3 := by positivity
    push_cast at hmul ⊢
    have hexp : (1 + δ) * (1 + ((k : ℝ) + 1) * δ + (k : ℝ) * ((k : ℝ) + 1) / 2 * δ ^ 2) =
        1 + ((k : ℝ) + 1 + 1) * δ + ((k : ℝ) + 1) * ((k : ℝ) + 1 + 1) / 2 * δ ^ 2 +
          (k : ℝ) * ((k : ℝ) + 1) / 2 * δ ^ 3 := by ring
    linarith

private theorem prod_pow_sum {ι : Type*} (s : Finset ι) (a : ℝ) (f : ι → ℕ) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add, ih]

private theorem ofFn_inj {k : ℕ} {w₁ w₂ : Fin k → Ω} (h : List.ofFn w₁ = List.ofFn w₂) :
    w₁ = w₂ := by
  funext i
  have hget : (List.ofFn w₁)[i.1]? = (List.ofFn w₂)[i.1]? := by rw [h]
  simp only [List.getElem?_ofFn, i.2, ↓reduceDIte] at hget
  exact Option.some.inj hget

/-- **McMillan's inequality.** Every uniquely decodable code over a finite nonempty alphabet `α`
satisfies Kraft's sum bound `∑ ω, (1 / |α|) ^ |c ω| ≤ 1`. -/
theorem mcmillan_inequality [Fintype Ω] [DecidableEq Ω] [Fintype α] [DecidableEq α] [Nonempty α]
    {c : Ω → List α} (hud : UniquelyDecodable c) :
    ∑ ω : Ω, (1 / (Fintype.card α : ℝ)) ^ (c ω).length ≤ 1 := by
  set D : ℝ := (Fintype.card α : ℝ)
  have hDpos : 0 < D := by unfold D; exact_mod_cast Fintype.card_pos
  set S : ℝ := ∑ ω : Ω, (1 / D) ^ (c ω).length
  set L : ℕ := Finset.univ.sup fun ω : Ω => (c ω).length
  -- Step 1: S ^ k ≤ k * L + 1 for every k : ℕ
  have hpow : ∀ k : ℕ, S ^ k ≤ (k * L + 1 : ℕ) := by
    intro k
    set enc : (Fin k → Ω) → List α := fun w => ((List.ofFn w).map c).flatten
    have henc_inj : Function.Injective enc := fun w₁ w₂ h =>
      ofFn_inj (hud h)
    have henc_len : ∀ w : Fin k → Ω, (enc w).length = ∑ i : Fin k, (c (w i)).length :=
      flatten_ofFn_length c
    have hlen_le : ∀ w : Fin k → Ω, (enc w).length ∈ Finset.range (k * L + 1) := by
      intro w
      rw [Finset.mem_range, henc_len w]
      have h1 : ∑ i : Fin k, (c (w i)).length ≤ ∑ _i : Fin k, L :=
        Finset.sum_le_sum fun i _ => Finset.le_sup (f := fun ω : Ω => (c ω).length) (mem_univ _)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
      omega
    have hcard_fiber : ∀ ℓ : ℕ,
        ((Finset.univ.filter fun w : Fin k → Ω => (enc w).length = ℓ).card : ℝ) ≤ D ^ ℓ := by
      intro ℓ
      set F := Finset.univ.filter fun w : Fin k → Ω => (enc w).length = ℓ
      let toVec : F → (Fin ℓ → α) := fun w j =>
        (enc w.1)[j.1]'(by
          have hmem : (enc w.1).length = ℓ := (Finset.mem_filter.mp w.2).2
          omega)
      have htoVec_inj : Function.Injective toVec := by
        intro w₁ w₂ h
        apply Subtype.ext
        apply henc_inj
        have hlen1 : (enc w₁.1).length = ℓ := (Finset.mem_filter.mp w₁.2).2
        have hlen2 : (enc w₂.1).length = ℓ := (Finset.mem_filter.mp w₂.2).2
        apply List.ext_getElem (by omega)
        intro i hi1 hi2
        have hfun := congrFun h ⟨i, by omega⟩
        exact hfun
      have hcle : Fintype.card F ≤ Fintype.card (Fin ℓ → α) :=
        Fintype.card_le_of_injective toVec htoVec_inj
      simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at hcle
      unfold D
      exact_mod_cast hcle
    have hSk : S ^ k = ∑ w : Fin k → Ω, (1 / D) ^ (enc w).length := by
      unfold S
      rw [sum_pow_eq]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [henc_len w, prod_pow_sum]
    rw [hSk, ← Finset.sum_fiberwise_of_maps_to (fun w _ => hlen_le w)]
    calc ∑ ℓ ∈ Finset.range (k * L + 1),
            ∑ w ∈ Finset.univ.filter (fun w : Fin k → Ω => (enc w).length = ℓ),
              (1 / D) ^ (enc w).length
        = ∑ ℓ ∈ Finset.range (k * L + 1),
            ((Finset.univ.filter (fun w : Fin k → Ω => (enc w).length = ℓ)).card : ℝ) *
              (1 / D) ^ ℓ := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2])]
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ℓ ∈ Finset.range (k * L + 1), D ^ ℓ * (1 / D) ^ ℓ := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          exact mul_le_mul_of_nonneg_right (hcard_fiber ℓ) (by positivity)
      _ = ∑ _ℓ ∈ Finset.range (k * L + 1), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [← mul_pow, mul_one_div_cancel hDpos.ne', one_pow]
      _ = ((k * L + 1 : ℕ) : ℝ) := by simp
  -- Step 2: if S > 1, quadratic growth of S^(k+1) beats linear (k+1)*L + 1
  by_contra hgt
  push Not at hgt
  set δ : ℝ := S - 1
  have hδ : 0 < δ := by unfold δ; linarith
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (L : ℝ) / δ ^ 2)
  have hquad := one_add_quad_le_pow hδ.le k
  rw [show 1 + δ = S by unfold δ; ring] at hquad
  have hlin := hpow (k + 1)
  have hkl : (2 * (L : ℝ)) < (k : ℝ) * δ ^ 2 := by
    have := (div_lt_iff₀ hδ2).mp hk; linarith
  have hkp1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  push_cast at hquad hlin
  nlinarith

/-- **McMillan's inequality for binary codes.** -/
theorem mcmillan_binary [Fintype Ω] [DecidableEq Ω] {c : Ω → List Bool}
    (hud : UniquelyDecodable c) :
    ∑ ω : Ω, (1 / 2 : ℝ) ^ (c ω).length ≤ 1 := by
  have h := mcmillan_inequality hud
  simpa [Fintype.card_bool] using h

/-- **Prefix-free equivalence:** every uniquely decodable binary code admits an injective,
prefix-free binary code with the exact same codeword lengths. -/
theorem ud_exists_prefix_free [Fintype Ω] [DecidableEq Ω] {c : Ω → List Bool}
    (hud : UniquelyDecodable c) :
    ∃ c' : Ω → List Bool, Function.Injective c' ∧ IsPrefixFree (Set.range c') ∧
      ∀ ω, (c' ω).length = (c ω).length :=
  ⟨code (fun ω => (c ω).length), kraft_converse (fun ω => (c ω).length) (mcmillan_binary hud)⟩

/-- **Entropy lower bound for uniquely decodable binary codes** (generalizes
`IdentifyAverage.expected_length_ge`). -/
theorem ud_expected_length_ge [Fintype Ω] [DecidableEq Ω] {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1) {c : Ω → List Bool}
    (hud : UniquelyDecodable c) :
    entropy p / Real.log 2 ≤ expLen p c := by
  obtain ⟨c', hinj, hpf, hlen⟩ := ud_exists_prefix_free hud
  have heq : expLen p c' = expLen p c := by
    unfold expLen
    exact Finset.sum_congr rfl fun ω _ => by rw [hlen ω]
  rw [← heq]
  exact expected_length_ge hp h1 hinj hpf

end

end OWRV.McMillan
