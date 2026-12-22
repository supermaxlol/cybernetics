/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.Forever
import OpenWorldRecursiveViability.Resources.GrowState

/-!
# One integrated agent: growing components, hidden newcomer types, periodic sensing, resources,
# indefinitely many changes

`Integrated` charged a known number `n i` of components and never looked at them; `AdaptiveSense`
and `GrowState` treated sensing and growth separately; `AnytimeChain` covered a finite list of
changes with one window. Here they are one model and one certificate.

**State.** Unmet demand `e`, reserve `r`, the list of components `xs`, and the arrival stream `w`
(`w j` is the newcomer offered `j` steps from now, if any; fixed in advance, arbitrary).

**One step** (`stepG`), with capacity `k`, demand `v`, sensing flag:
* unmet demand accumulates if `k < v` and is cleared otherwise;
* the reserve gains `G v - κ k - c · |xs| - σ·[sensing]`;
* every component `x` moves to `S.F x (pol x) (inp xs)`: the input depends on the whole list
  (interaction);
* the offered newcomer is accepted only while fewer than `m` components are present (declining).

**Sensing** (`blk`): in change `i` the agent senses once every `q i + 1` steps and is blind in
between; the detector sees one observation per sensing time, and the capacity switches at an
alarm. Quiet lengths `Tf i` and windows `Wf i` count sensing blocks and may differ per change.

**Hidden newcomer types** (`hiddenS`, `hidden_ok`): a component is `(z, θ, known)`; it moves by
`S θ`; `known` becomes `true` after its first step. The rule `polH` uses `θ` only when known
(`polH_blind`): one action `a0 z` for every type first, then the type's own rule.

Results:
* `certV`: explicit budget conditions give a certificate for **every arrival stream**.
* `grow_forever`: with per-change terms whose partial sums are at most `ε`, the probability of a
  false alarm, a miss, an unmet-demand overflow, a negative reserve or a component outside its
  constraint, at sensing times within the first `N` changes, is at most `ε` for **every `N`**.
  `within_block` covers the steps between sensing times.
* `unified`: the same with hidden-type newcomers, conditions stated per type; `unified_exists`: for
  any `ε > 0` and per-sensing Bhattacharyya bound `β < 1` there are windows that make the theorem
  apply (`Forever.windows_exist`). The windows grow with `i`; `Wf i (q i + 1) |vᵢ₊₁ - vᵢ| ≤ X` then
  forces demand jumps to shrink, and `Tf i aᵢ + k bᵢ ≥ 0` forces quiet periods to grow when blind
  operation loses money. This is the price of indefinite survival with total risk `ε` here.
* Each budget condition is needed in this model: `deficit_fails` (a block that loses money with `m`
  components fails when newcomers keep coming: too high a cap, or sensing too often),
  `sparse_fails` (sensing too rarely), `Forever.fixed_window_sum` (a fixed window gives no
  guarantee for indefinitely many changes), `GrowState.sign_blind` (never learning a type).
* `inst_forever`: an instance (crowding interaction, cap `3`, sensing every second step) where
  `grow_forever` holds for every window sequence, every quiet length `≥ 2`, every demand in `[0,1]`
  with `2 (Wf i + 1) |vᵢ₊₁ - vᵢ| ≤ 1`, and every arrival stream in `[0, 1]`.

Not covered: the arrival stream does not react to the agent; components are never retired; the sensing period is fixed within a
change (chosen per change in advance, not from the observations); the cap `m` and the rules are
fixed, not optimised; types are revealed after one step rather than inferred from data; components
do not change demand. Statements about the model.
-/

namespace OWRV.IntegratedGrow

open OWRV.AgentChain OWRV.AnytimeChain OWRV.Forever OWRV.RecursiveViability Finset Real

/-- The agent's state. -/
structure St (Z : Type*) where
  e : ℝ
  r : ℝ
  xs : List Z
  w : ℕ → Option Z

/-- The model. `q i + 1` is the sensing period in change `i`. -/
structure Model (Z Act U : Type*) where
  v : ℕ → ℝ
  q : ℕ → ℕ
  G : ℝ → ℝ
  κ : ℝ
  c : ℝ
  σ : ℝ
  X : ℝ
  S : Sys Z Act U
  inp : List Z → U
  m : ℕ
  pol : Z → Act

variable {Z Act U : Type*} (M : Model Z Act U)

/-- One step with capacity `k`, demand `v`, sensing flag `sn`. -/
noncomputable def stepG (sn : Bool) (k v : ℝ) (s : St Z) : St Z where
  e := if v ≤ k then 0 else s.e + (v - k)
  r := s.r + (M.G v - M.κ * k - M.c * s.xs.length - if sn then M.σ else 0)
  xs := s.xs.map (fun x => M.S.F x (M.pol x) (M.inp s.xs)) ++
    (if s.xs.length < M.m then (s.w 0).toList else [])
  w j := s.w (j + 1)

/-- One sensing block: `q` blind steps, then a sensing step. -/
noncomputable def blk (q : ℕ) (k v : ℝ) (s : St Z) : St Z :=
  stepG M true k v ((stepG M false k v)^[q] s)

/-- The safe set. -/
def Kg : Set (St Z) := {s | |s.e| ≤ M.X ∧ 0 ≤ s.r ∧ ∀ x ∈ s.xs, x ∈ M.S.K}

/-- The agent, in sensing blocks. -/
noncomputable def agent : Agent (St Z) where
  hold i := blk M (M.q i) (M.v i) (M.v i)
  blind i := blk M (M.q i) (M.v i) (M.v (i + 1))
  K _ := Kg M

/-- Component part of the invariant. -/
def Comp (C : Set Z) : Set (St Z) :=
  {s | s.xs.length ≤ M.m ∧ (∀ x ∈ s.xs, x ∈ C) ∧ ∀ j, ∀ x ∈ s.w j, x ∈ C}

/-- The invariant. -/
def Y (C : Set Z) : Set (St Z) := {s | |s.e| ≤ M.X ∧ 0 ≤ s.r ∧ s ∈ Comp M C}

/-- Surplus per step with capacity `k`, demand `v`, `m` components, before sensing. -/
def B (k v : ℝ) : ℝ := M.G v - M.κ * k - M.c * M.m

/-- Matched block surplus in change `i`. -/
def a (i : ℕ) : ℝ := (M.q i + 1) * B M (M.v i) (M.v i) - M.σ

/-- Blind block surplus after change `i`. -/
def b (i : ℕ) : ℝ := (M.q i + 1) * B M (M.v i) (M.v (i + 1)) - M.σ

/-- Conditions on the components. -/
def CompOK (C : Set Z) : Prop :=
  C ⊆ M.S.K ∧ (∀ x ∈ C, ∀ u ∈ M.S.adm x, M.S.F x (M.pol x) u ∈ C) ∧
    ∀ xs : List Z, (∀ x ∈ xs, x ∈ C) → xs.length ≤ M.m → ∀ x ∈ xs, M.inp xs ∈ M.S.adm x

variable {M}

theorem step_comp {C : Set Z} (hC : CompOK M C) {sn : Bool} {k v : ℝ} {s : St Z}
    (hs : s ∈ Comp M C) : stepG M sn k v s ∈ Comp M C := by
  obtain ⟨hlen, hxs, hw⟩ := hs
  refine ⟨?_, ?_, fun j x hx => hw (j + 1) x hx⟩
  · have h1 : (s.w 0).toList.length ≤ 1 := by cases s.w 0 <;> simp
    simp only [stepG, List.length_append, List.length_map]
    split_ifs with h
    · omega
    · simpa using hlen
  · intro y hy
    simp only [stepG, List.mem_append, List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩ | hy
    · exact hC.2.1 x (hxs x hx) _ (hC.2.2 s.xs hxs hlen x hx)
    · split_ifs at hy
      · exact hw 0 y (Option.mem_toList.mp hy)
      · simp at hy

theorem step_props {C : Set Z} (hC : CompOK M C) (hc : 0 ≤ M.c) {sn : Bool} {k v D : ℝ}
    (hD : |v - k| ≤ D) {s : St Z} (hs : s ∈ Comp M C) :
    stepG M sn k v s ∈ Comp M C ∧ |(stepG M sn k v s).e| ≤ |s.e| + D ∧
      s.r + B M k v - (if sn then M.σ else 0) ≤ (stepG M sn k v s).r := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hD
  refine ⟨step_comp hC hs, ?_, ?_⟩
  · simp only [stepG]
    split_ifs
    · rw [abs_zero]; positivity
    · exact (abs_add_le _ _).trans (add_le_add le_rfl hD)
  · simp only [stepG, B]
    have : M.c * s.xs.length ≤ M.c * M.m := mul_le_mul_of_nonneg_left (by exact_mod_cast hs.1) hc
    linarith

theorem quiet_props {C : Set Z} (hC : CompOK M C) (hc : 0 ≤ M.c) {k v D : ℝ}
    (hD : |v - k| ≤ D) (s : St Z) (hs : s ∈ Comp M C) (j : ℕ) :
    (stepG M false k v)^[j] s ∈ Comp M C ∧ |((stepG M false k v)^[j] s).e| ≤ |s.e| + j * D ∧
      s.r + j * B M k v ≤ ((stepG M false k v)^[j] s).r := by
  induction j with
  | zero => simpa using hs
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨g1, g2, g3⟩ := step_props (sn := false) hC hc hD h1
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at g3
    refine ⟨g1, ?_, ?_⟩ <;> push_cast <;> linarith

theorem blk_props {C : Set Z} (hC : CompOK M C) (hc : 0 ≤ M.c) {q : ℕ} {k v D : ℝ}
    (hD : |v - k| ≤ D) {s : St Z} (hs : s ∈ Comp M C) :
    blk M q k v s ∈ Comp M C ∧ |(blk M q k v s).e| ≤ |s.e| + (q + 1) * D ∧
      s.r + ((q + 1) * B M k v - M.σ) ≤ (blk M q k v s).r := by
  obtain ⟨h1, h2, h3⟩ := quiet_props hC hc hD s hs q
  obtain ⟨g1, g2, g3⟩ := step_props (sn := true) hC hc hD h1
  simp only [↓reduceIte] at g3
  exact ⟨g1, by unfold blk; linarith, by unfold blk; linarith⟩

theorem iter_blk {C : Set Z} (hC : CompOK M C) (hc : 0 ≤ M.c) {q : ℕ} {k v D : ℝ}
    (hD : |v - k| ≤ D) (s : St Z) (hs : s ∈ Comp M C) (j : ℕ) :
    (blk M q k v)^[j] s ∈ Comp M C ∧ |((blk M q k v)^[j] s).e| ≤ |s.e| + j * ((q + 1) * D) ∧
      s.r + j * ((q + 1) * B M k v - M.σ) ≤ ((blk M q k v)^[j] s).r := by
  induction j with
  | zero => simpa using hs
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨g1, g2, g3⟩ := blk_props (q := q) hC hc hD h1
    refine ⟨g1, ?_, ?_⟩ <;> push_cast <;> linarith

theorem blk_match {q : ℕ} {k v : ℝ} (hv : v ≤ k) (s : St Z) : (blk M q k v s).e = 0 := by
  simp [blk, stepG, hv]

theorem iter_blk_match {q : ℕ} {k v : ℝ} (hv : v ≤ k) (s : St Z) (j : ℕ) :
    ((blk M q k v)^[j + 1] s).e = 0 := by
  rw [Function.iterate_succ_apply']; exact blk_match hv _

/-- Holding keeps the invariant. -/
theorem hold_Y {C : Set Z} (hC : CompOK M C) (hc : 0 ≤ M.c) {i : ℕ} (ha : 0 ≤ a M i)
    {s : St Z} (hs : s ∈ Y M C) (k : ℕ) :
    (blk M (M.q i) (M.v i) (M.v i))^[k] s ∈ Y M C := by
  obtain ⟨he, hr, hcomp⟩ := hs
  obtain ⟨h1, h2, h3⟩ := iter_blk hC hc (q := M.q i) (k := M.v i) (v := M.v i) (D := 0)
    (by simp) s hcomp k
  simp only [mul_zero, add_zero] at h2
  refine ⟨h2.trans he, ?_, h1⟩
  have : 0 ≤ (k : ℝ) * a M i := by positivity
  unfold a at this
  linarith

theorem Y_K {C : Set Z} (hC : CompOK M C) {s : St Z} (hs : s ∈ Y M C) : s ∈ Kg M :=
  ⟨hs.1, hs.2.1, fun x hx => hC.1 (hs.2.2.2.1 x hx)⟩

/-- **Certificate for every arrival stream** (lengths in sensing blocks). -/
theorem certV {C : Set Z} (hC : CompOK M C) (hc : 0 ≤ M.c) {Tf Wf : ℕ → ℕ}
    (hT : ∀ i, 1 ≤ Tf i)
    (hX : ∀ i, (Wf i : ℝ) * ((M.q i + 1) * |M.v (i + 1) - M.v i|) ≤ M.X)
    (ha : ∀ i, 0 ≤ a M i) (hab : ∀ i, ∀ k ≤ Wf i, 0 ≤ (Tf i : ℝ) * a M i + k * b M i) :
    CertV (agent M) Tf Wf (fun _ => Y M C) := by
  intro i s hs d hd
  have hh : ∀ j, (agent M).hold j = blk M (M.q j) (M.v j) (M.v j) := fun _ => rfl
  have hb : (agent M).blind i = blk M (M.q i) (M.v i) (M.v (i + 1)) := rfl
  obtain ⟨T', hT'⟩ : ∃ T', Tf i = T' + 1 := ⟨Tf i - 1, by have := hT i; omega⟩
  set y := (blk M (M.q i) (M.v i) (M.v i))^[Tf i] s with hy
  obtain ⟨hy1, -, hy3⟩ := iter_blk hC hc (q := M.q i) (k := M.v i) (v := M.v i) (D := 0)
    (by simp) s hs.2.2 (Tf i)
  have hye : y.e = 0 := by rw [hy, hT']; exact iter_blk_match le_rfl s T'
  have hD0 : 0 ≤ (M.q i + 1 : ℝ) * |M.v (i + 1) - M.v i| := by positivity
  have hblind : ∀ k ≤ Wf i, (blk M (M.q i) (M.v i) (M.v (i + 1)))^[k] y ∈ Y M C := by
    intro k hk
    obtain ⟨h1, h2, h3⟩ := iter_blk hC hc (q := M.q i) le_rfl y hy1 k
    refine ⟨?_, ?_, h1⟩
    · rw [hye, abs_zero, zero_add] at h2
      refine h2.trans (le_trans ?_ (hX i))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hD0
    · have := hab i k hk
      unfold a b at this
      have := hs.2.1
      linarith
  have hz := hblind d hd
  refine ⟨⟨fun k _ => Y_K hC (by rw [hh]; exact hold_Y hC hc (ha i) hs k),
    fun k hk => Y_K hC (by rw [hb, hh]; exact hblind k (hk.trans hd)),
    fun k _ => Y_K hC (by rw [hh, hb, hh]; exact hold_Y hC hc (ha (i + 1)) hz k)⟩, ?_⟩
  show ((agent M).hold (i + 1))^[Wf i - d] (((agent M).blind i)^[d]
    (((agent M).hold i)^[Tf i] s)) ∈ Y M C
  rw [hh, hb, hh]
  exact hold_Y hC hc (ha (i + 1)) hz _

/-- **Between sensing times:** inside a block that starts solvent and whose lower bound at the end
is solvent, every intermediate state is solvent, keeps its components, and its unmet demand grows
by at most `D` per step. -/
theorem within_block {C : Set Z} (hC : CompOK M C) (hc : 0 ≤ M.c) (hσ : 0 ≤ M.σ) {q : ℕ}
    {k v D : ℝ} (hD : |v - k| ≤ D) {t : St Z} (ht : t ∈ Comp M C) (hr : 0 ≤ t.r)
    (hend : 0 ≤ t.r + ((q + 1) * B M k v - M.σ)) {j : ℕ} (hj : j ≤ q) :
    (stepG M false k v)^[j] t ∈ Comp M C ∧
      |((stepG M false k v)^[j] t).e| ≤ |t.e| + j * D ∧ 0 ≤ ((stepG M false k v)^[j] t).r := by
  obtain ⟨h1, h2, h3⟩ := quiet_props hC hc hD t ht j
  refine ⟨h1, h2, ?_⟩
  have hj' : (j : ℝ) ≤ q := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rcases le_or_gt 0 (B M k v) with hB | hB
  · nlinarith
  · nlinarith

/-- **Integrated survival through indefinitely many changes.** -/
theorem grow_forever {Ω : Type*} [Fintype Ω] {C : Set Z} (hC : CompOK M C) (hc : 0 ≤ M.c)
    {Tf Wf : ℕ → ℕ} (hT : ∀ i, 1 ≤ Tf i)
    (hX : ∀ i, ((Wf i + 1 : ℕ) : ℝ) * ((M.q i + 1) * |M.v (i + 1) - M.v i|) ≤ M.X)
    (ha : ∀ i, 0 ≤ a M i) (hab : ∀ i, ∀ k ≤ Wf i + 1, 0 ≤ (Tf i : ℝ) * a M i + k * b M i)
    {s₀ : St Z} (h0 : s₀ ∈ Y M C) (es : ℕ → Epoch Ω)
    (hes : ∀ i, Good (es i) ∧ (es i).W = Wf i ∧ (es i).T = Tf i)
    {ε : ℝ} (hε : ∀ N, ∑ i ∈ range N, bound (es i) ≤ ε) (N : ℕ) :
    chainL (agentLossV (agent M) Tf Wf s₀) ((List.range N).map es) [] [] ≤ ε :=
  agent_forever (certV hC hc hT hX ha hab) h0 es hes hε N

/-! ### Hidden newcomer types -/

/-- Components with a hidden type: `(z, θ, known)`. -/
def hiddenS {Θ : Type*} (S : Θ → Sys Z Act U) : Sys (Z × Θ × Bool) Act U where
  F x a u := ((S x.2.1).F x.1 a u, x.2.1, true)
  adm x := (S x.2.1).adm x.1
  K := {x | x.1 ∈ (S x.2.1).K}

/-- The rule: `a0 z` while the type is unknown, the type's rule once known. -/
def polH {Θ : Type*} (polθ : Θ → Z → Act) (a0 : Z → Act) (x : Z × Θ × Bool) : Act :=
  if x.2.2 then polθ x.2.1 x.1 else a0 x.1

/-- The rule does not use an unknown type. -/
theorem polH_blind {Θ : Type*} (polθ : Θ → Z → Act) (a0 : Z → Act) (z : Z) (θ θ' : Θ) :
    polH polθ a0 (z, θ, false) = polH polθ a0 (z, θ', false) := rfl

/-- Known components in their type's set, unknown ones in the newcomer set. -/
def Ch {Θ : Type*} (Cθ : Θ → Set Z) (C0 : Set Z) : Set (Z × Θ × Bool) :=
  {x | (x.2.2 = true ∧ x.1 ∈ Cθ x.2.1) ∨ (x.2.2 = false ∧ x.1 ∈ C0)}

/-- **Hidden types are handled** if each type has a set kept by its rule, and from the newcomer set
one action `a0 z`, the same for every type, lands in the type's set. -/
theorem hidden_ok {Θ : Type*} {S : Θ → Sys Z Act U} {Cθ : Θ → Set Z} {C0 : Set Z}
    {polθ : Θ → Z → Act} {a0 : Z → Act}
    (h1 : ∀ θ, Cθ θ ⊆ (S θ).K) (h2 : ∀ θ, ∀ z ∈ Cθ θ, ∀ u ∈ (S θ).adm z, (S θ).F z (polθ θ z) u ∈ Cθ θ)
    (h3 : ∀ θ, C0 ⊆ (S θ).K) (h4 : ∀ θ, ∀ z ∈ C0, ∀ u ∈ (S θ).adm z, (S θ).F z (a0 z) u ∈ Cθ θ) :
    Ch Cθ C0 ⊆ (hiddenS S).K ∧
      ∀ x ∈ Ch Cθ C0, ∀ u ∈ (hiddenS S).adm x, (hiddenS S).F x (polH polθ a0 x) u ∈ Ch Cθ C0 := by
  refine ⟨fun x hx => ?_, fun x hx u hu => ?_⟩
  · rcases hx with ⟨-, h⟩ | ⟨-, h⟩
    · exact h1 _ h
    · exact h3 _ h
  · left
    refine ⟨rfl, ?_⟩
    rcases hx with ⟨hk, h⟩ | ⟨hk, h⟩
    · simp only [hiddenS, polH, hk, ↓reduceIte]; exact h2 _ _ h u hu
    · simp only [hiddenS, polH, hk, Bool.false_eq_true, ↓reduceIte]; exact h4 _ _ h u hu

/-- **The integrated theorem.** Components of hidden type arrive on any stream (unknown, from
`C0`), interact, cost `c` each, and are declined beyond `m`; the agent senses once every
`q i + 1` steps at cost `σ`, switches capacity at the detector's alarm, and pays capacity upkeep.
Under the budget conditions, for infinitely many changes whose terms have partial sums `≤ ε`, the
probability of any modelled failure at sensing times within the first `N` changes is at most `ε`,
for every `N`. -/
theorem unified {Ω Θ : Type*} [Fintype Ω] (M : Model (Z × Θ × Bool) Act U)
    {S : Θ → Sys Z Act U} (hS : M.S = hiddenS S) {Cθ : Θ → Set Z} {C0 : Set Z}
    {polθ : Θ → Z → Act} {a0 : Z → Act} (hpol : M.pol = polH polθ a0)
    (h1 : ∀ θ, Cθ θ ⊆ (S θ).K) (h2 : ∀ θ, ∀ z ∈ Cθ θ, ∀ u ∈ (S θ).adm z, (S θ).F z (polθ θ z) u ∈ Cθ θ)
    (h3 : ∀ θ, C0 ⊆ (S θ).K) (h4 : ∀ θ, ∀ z ∈ C0, ∀ u ∈ (S θ).adm z, (S θ).F z (a0 z) u ∈ Cθ θ)
    (hin : ∀ xs : List (Z × Θ × Bool), (∀ x ∈ xs, x ∈ Ch Cθ C0) → xs.length ≤ M.m →
      ∀ x ∈ xs, M.inp xs ∈ M.S.adm x)
    (hc : 0 ≤ M.c) {Tf Wf : ℕ → ℕ} (hT : ∀ i, 1 ≤ Tf i)
    (hX : ∀ i, ((Wf i + 1 : ℕ) : ℝ) * ((M.q i + 1) * |M.v (i + 1) - M.v i|) ≤ M.X)
    (ha : ∀ i, 0 ≤ a M i) (hab : ∀ i, ∀ k ≤ Wf i + 1, 0 ≤ (Tf i : ℝ) * a M i + k * b M i)
    {s₀ : St (Z × Θ × Bool)} (h0 : s₀ ∈ Y M (Ch Cθ C0)) (es : ℕ → Epoch Ω)
    (hes : ∀ i, Good (es i) ∧ (es i).W = Wf i ∧ (es i).T = Tf i)
    {ε : ℝ} (hε : ∀ N, ∑ i ∈ range N, bound (es i) ≤ ε) (N : ℕ) :
    chainL (agentLossV (agent M) Tf Wf s₀) ((List.range N).map es) [] [] ≤ ε := by
  have hok := hidden_ok h1 h2 h3 h4 (polθ := polθ) (a0 := a0)
  have hC : CompOK M (Ch Cθ C0) := by
    refine ⟨?_, ?_, hin⟩
    · rw [hS]; exact hok.1
    · rw [hS, hpol]; exact hok.2
  exact grow_forever hC hc hT hX ha hab h0 es hes hε N

/-- A change's term is at most the term with a larger Bhattacharyya bound. -/
theorem bound_le {Ω : Type*} [Fintype Ω] {e : Epoch Ω} (he : Good e) {β : ℝ} (hβ : e.β ≤ β) :
    bound e ≤ 1 / e.A + β ^ (e.W + 1) * sqrt (e.A * ((e.T : ℝ) + 1) * ((e.T : ℝ) + 2)) := by
  obtain ⟨hA, -, -, -, -, hβ0, -⟩ := he
  unfold bound
  gcongr

/-- **Windows exist:** for any `ε > 0`, `β < 1` and quiet lengths, there are windows such that any
changes with thresholds `2^(i+2)/ε`, those windows and Bhattacharyya bounds `≤ β` have every partial
sum of terms at most `ε`; then `unified` applies once the budget conditions hold for those windows. -/
theorem unified_exists {Ω : Type*} [Fintype Ω] {β ε : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε : 0 < ε)
    (Tf : ℕ → ℕ) : ∃ Wf : ℕ → ℕ, ∀ es : ℕ → Epoch Ω,
      (∀ i, Good (es i) ∧ (es i).W = Wf i ∧ (es i).T = Tf i ∧ (es i).A = 2 ^ (i + 2) / ε ∧
        (es i).β ≤ β) → ∀ N, ∑ i ∈ range N, bound (es i) ≤ ε := by
  obtain ⟨Wf, hW⟩ := windows_exist hβ0 hβ1 hε Tf
  refine ⟨Wf, fun es hes N => le_trans (sum_le_sum fun i _ => ?_) (hW N)⟩
  obtain ⟨hg, h1, h2, h3, h4⟩ := hes i
  have := bound_le hg h4
  rwa [h1, h2, h3] at this

/-! ### Each condition is needed -/

/-- Newcomers keep coming. -/
def Full (s : St Z) : Prop := ∀ j, (s.w j).isSome

theorem full_step {sn : Bool} {k v : ℝ} {s : St Z} (h : Full s) : Full (stepG M sn k v s) :=
  fun j => h (j + 1)

theorem len_mono {sn : Bool} {k v : ℝ} (s : St Z) :
    s.xs.length ≤ (stepG M sn k v s).xs.length := by
  simp only [stepG, List.length_append, List.length_map]; omega

theorem len_full {sn : Bool} {k v : ℝ} {s : St Z} (h : Full s) :
    min (s.xs.length + 1) M.m ≤ (stepG M sn k v s).xs.length := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h 0)
  simp only [stepG, List.length_append, List.length_map]
  split_ifs <;> simp [hx]; omega

theorem quiet_full {k v : ℝ} {s : St Z} (h : Full s) (j : ℕ) :
    Full ((stepG M false k v)^[j] s) ∧ s.xs.length ≤ ((stepG M false k v)^[j] s).xs.length := by
  induction j with
  | zero => exact ⟨h, le_rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨full_step ih.1, ih.2.trans (len_mono _)⟩

theorem blk_full {q : ℕ} {k v : ℝ} {s : St Z} (h : Full s) :
    Full (blk M q k v s) ∧ min (s.xs.length + 1) M.m ≤ (blk M q k v s).xs.length := by
  obtain ⟨h1, h2⟩ := quiet_full (M := M) (k := k) (v := v) h q
  exact ⟨full_step h1, le_trans (by omega) (len_full h1)⟩

theorem iter_blk_full {q : ℕ} {k v : ℝ} {s : St Z} (h : Full s) (j : ℕ) :
    Full ((blk M q k v)^[j] s) ∧ min (s.xs.length + j) M.m ≤ ((blk M q k v)^[j] s).xs.length := by
  induction j with
  | zero => exact ⟨h, by simp⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨g1, g2⟩ := blk_full (q := q) (k := k) (v := v) ih.1
    exact ⟨g1, le_trans (by omega) g2⟩

theorem step_upper (hc : 0 ≤ M.c) {sn : Bool} {k v : ℝ} {s : St Z} (hm : M.m ≤ s.xs.length) :
    M.m ≤ (stepG M sn k v s).xs.length ∧
      (stepG M sn k v s).r ≤ s.r + B M k v - (if sn then M.σ else 0) := by
  refine ⟨hm.trans (len_mono _), ?_⟩
  simp only [stepG, B]
  have : M.c * M.m ≤ M.c * s.xs.length := mul_le_mul_of_nonneg_left (by exact_mod_cast hm) hc
  linarith

theorem blk_upper (hc : 0 ≤ M.c) {q : ℕ} {k v : ℝ} {s : St Z} (hm : M.m ≤ s.xs.length) :
    M.m ≤ (blk M q k v s).xs.length ∧ (blk M q k v s).r ≤ s.r + ((q + 1) * B M k v - M.σ) := by
  have hq : ∀ j, M.m ≤ ((stepG M false k v)^[j] s).xs.length ∧
      ((stepG M false k v)^[j] s).r ≤ s.r + j * B M k v := by
    intro j
    induction j with
    | zero => simp [hm]
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨g1, g2⟩ := step_upper (sn := false) (k := k) (v := v) hc ih.1
      simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at g2
      exact ⟨g1, by push_cast; linarith [ih.2]⟩
  obtain ⟨g1, g2⟩ := step_upper (sn := true) (k := k) (v := v) hc (hq q).1
  simp only [↓reduceIte] at g2
  exact ⟨g1, by unfold blk; linarith [(hq q).2]⟩

/-- **A losing block fails when newcomers keep coming:** if a newcomer is offered every step and a
block with `m` components loses money (`(q+1)(G v - κ k - c m) - σ < 0`), the reserve runs out.
This covers too high a cap (`c m` too large) and sensing too often (`q` too small). -/
theorem deficit_fails (hc : 0 ≤ M.c) {q : ℕ} {k v : ℝ}
    (hneg : (q + 1) * B M k v - M.σ < 0) {s : St Z} (hw : Full s) :
    ∃ j, (blk M q k v)^[j] s ∉ Kg M := by
  set δ := -((q + 1) * B M k v - M.σ) with hδ
  have hδ0 : 0 < δ := by linarith
  set u := (blk M q k v)^[M.m] s with hu_def
  have hu : M.m ≤ u.xs.length := by
    have := (iter_blk_full (M := M) (q := q) (k := k) (v := v) hw M.m).2
    rw [hu_def]; omega
  have key : ∀ j, M.m ≤ ((blk M q k v)^[j] u).xs.length ∧
      ((blk M q k v)^[j] u).r ≤ u.r - j * δ := by
    intro j
    induction j with
    | zero => simp [hu]
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨g1, g2⟩ := blk_upper (q := q) (k := k) (v := v) hc ih.1
      exact ⟨g1, by push_cast; linarith [ih.2]⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (u.r / δ)
  refine ⟨j + M.m, fun h => ?_⟩
  rw [Function.iterate_add_apply] at h
  have := (key j).2
  rw [div_lt_iff₀ hδ0] at hj
  linarith [h.2.1]

theorem quiet_e_short {k v : ℝ} (hv : k < v) (s : St Z) (j : ℕ) :
    ((stepG M false k v)^[j] s).e = s.e + j * (v - k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simp only [stepG, not_le.mpr hv, ↓reduceIte, ih]; push_cast; ring

/-- **Sensing too rarely fails:** after a rise in demand the next observation comes `q + 1` steps
later; if the unmet demand of that block exceeds `X`, the block ends unsafe. -/
theorem sparse_fails {q : ℕ} {k v : ℝ} (hv : k < v) {s : St Z}
    (hX : M.X < s.e + ((q : ℝ) + 1) * (v - k)) : blk M q k v s ∉ Kg M := by
  intro h
  have h1 := (abs_le.mp h.1).2
  have he : (blk M q k v s).e = s.e + ((q : ℝ) + 1) * (v - k) := by
    simp only [blk, stepG, not_le.mpr hv, ↓reduceIte]
    rw [quiet_e_short hv]; ring
  linarith

/-! ### Instance: crowding components, cap `3`, sensing every second step -/

/-- Instance: demand `v`, sensing every second step, income `1 + 2v`, capacity cost `1`, component
cost `1/10`, sensing cost `1/10`, `X = 1`, crowding components (`GrowState.crowdS`, load `1/3`
per component), cap `3`. -/
noncomputable def instM (v : ℕ → ℝ) : Model ℝ Unit ℝ where
  v := v
  q _ := 1
  G w := 1 + 2 * w
  κ := 1
  c := 1 / 10
  σ := 1 / 10
  X := 1
  S := OWRV.GrowState.crowdS
  inp := OWRV.GrowState.crowdInp (1 / 3)
  m := 3
  pol _ := ()

theorem inst_ok (v : ℕ → ℝ) : CompOK (instM v) (Set.Icc 0 1) := by
  refine ⟨fun x hx => hx, fun x _ u hu => hu, fun xs _ hlen x _ => ?_⟩
  show (1 / 3 : ℝ) * xs.length ∈ Set.Icc (0 : ℝ) 1
  have : (xs.length : ℝ) ≤ 3 := by exact_mod_cast hlen
  constructor <;> [positivity; linarith]

/-- **Instance, indefinitely many changes.** -/
theorem inst_forever {Ω : Type*} [Fintype Ω] {v : ℕ → ℝ} {Tf Wf : ℕ → ℕ}
    (hT : ∀ i, 2 ≤ Tf i) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (hjump : ∀ i, 2 * ((Wf i + 1 : ℕ) : ℝ) * |v (i + 1) - v i| ≤ 1)
    {w : ℕ → Option ℝ} (hw : ∀ j, ∀ x ∈ w j, x ∈ Set.Icc (0 : ℝ) 1)
    (es : ℕ → Epoch Ω) (hes : ∀ i, Good (es i) ∧ (es i).W = Wf i ∧ (es i).T = Tf i)
    {ε : ℝ} (hε : ∀ N, ∑ i ∈ range N, bound (es i) ≤ ε) (N : ℕ) :
    chainL (agentLossV (agent (instM v)) Tf Wf ⟨0, 0, [], w⟩) ((List.range N).map es) [] [] ≤
      ε := by
  have ha : ∀ i, (11 : ℝ) / 10 ≤ a (instM v) i := by
    intro i; have := hv i; simp only [a, B, instM]; push_cast; linarith
  refine grow_forever (inst_ok v) (by simp [instM]) (fun i => by have := hT i; omega)
    (fun i => ?_) (fun i => le_trans (by norm_num) (ha i))
    (fun i k hk => ?_) ⟨by simp [instM], le_rfl, by simp, by simp, hw⟩ es hes hε N
  · have := hjump i; simp only [instM]; push_cast at this ⊢; linarith
  have hk' : (k : ℝ) ≤ ((Wf i + 1 : ℕ) : ℝ) := by exact_mod_cast hk
  have hT' : (2 : ℝ) ≤ Tf i := by exact_mod_cast hT i
  have hb : (11 : ℝ) / 10 - 2 * |v (i + 1) - v i| ≤ b (instM v) i := by
    have h1 := hv (i + 1); have h2 := hv i
    have : v i - v (i + 1) ≤ |v (i + 1) - v i| := by rw [abs_sub_comm]; exact le_abs_self _
    simp only [b, B, instM]; push_cast; linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkΔ : (k : ℝ) * (2 * |v (i + 1) - v i|) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hk' (by positivity : (0 : ℝ) ≤ 2 * |v (i + 1) - v i|)
    linarith [hjump i]
  have h1 : (22 : ℝ) / 10 ≤ Tf i * a (instM v) i := by nlinarith [ha i]
  have h2 : -1 ≤ (k : ℝ) * b (instM v) i := by nlinarith [mul_le_mul_of_nonneg_left hb hk0]
  linarith

end OWRV.IntegratedGrow
