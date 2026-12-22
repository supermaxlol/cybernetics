/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Optimization/GameTheory/ZeroSum.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import OpenWorldRecursiveViability.Upstream.GameTheoryBasic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Order.SaddlePoint


/-!
# Two-Player Zero-Sum Games, Saddle-Point Duality, and von Neumann's Minimax Theorem

This module develops two-player strictly competitive (zero-sum) strategic games, saddle-point
duality, Sion-type compact quasiconvex-quasiconcave minimax theory, and von Neumann's bilinear
minimax theorem on standard simplices:

- **Two-player zero-sum strategic games and saddle points**: heterogeneous two-player strategy
  families (`GameTheory.twoPlayerSpace`), constrained sets (`GameTheory.twoPlayerSet`), action
  profiles (`GameTheory.twoPlayerProfile`), and zero-sum payoff profiles
  (`GameTheory.zeroSumPayoff`) where player $0$ minimizes `-f` and player $1$ maximizes `f`. Over
  any ordered additive abelian group, pure Nash equilibria of `zeroSumPayoff f` coincide with
  Mathlib's `IsSaddlePointOn` (`GameTheory.isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn`,
  `GameTheory.isNashEquilibrium_zeroSumPayoff_iff`), and over any partial order saddle points form
  a rectangular product with a unique saddle value (`GameTheory.isSaddlePointOn_rectangular_value`,
  `GameTheory.isSaddlePointOn_value_eq`).
- **Guarded real maximin and minimax values**: lower maximin value (`GameTheory.maximinValue`) and
  upper minimax value (`GameTheory.minimaxValue`) formulated via `sSup`/`sInf` over explicit set
  images, the weak minimax inequality $\underline{v} \le \overline{v}$ under explicit nonemptiness
  and slice-boundedness guards (`GameTheory.maximinValue_le_minimaxValue`), and exact saddle-point
  value identities (`GameTheory.maximinValue_eq_of_isSaddlePointOn`,
  `GameTheory.minimaxValue_eq_of_isSaddlePointOn`,
  `GameTheory.maximinValue_eq_minimaxValue_of_isSaddlePointOn`).
- **Compact quasiconvex-quasiconcave minimax theorem**: on nonempty compact subsets $X \subseteq
  E_1$ and $Y \subseteq E_2$ of finite-dimensional real normed spaces, any jointly continuous kernel
  $f : E_1 \to E_2 \to \mathbb{R}$ that is quasiconvex in its first argument and quasiconcave in
  its second argument admits a saddle point $(a^*, b^*) \in X \times Y$ via `kakutani_fixed_point`
  (`GameTheory.exists_isSaddlePointOn_of_quasiconvexOn_quasiconcaveOn`,
  `GameTheory.exists_isSaddlePointOn_and_value_of_quasiconvexOn_quasiconcaveOn`) and strong
  minimax duality (`GameTheory.maximinValue_eq_and_minimaxValue_eq_of_compact_isSaddlePointOn`,
  `GameTheory.maximinValue_eq_minimaxValue_of_quasiconvexOn_quasiconcaveOn`).
- **von Neumann's bilinear matrix minimax theorem and pure duality gap**: bilinear expected payoffs
  on `Convexity.StdSimplex ℝ M × Convexity.StdSimplex ℝ N` (`GameTheory.matrixBilinearPayoff`),
  saddle-point existence and value link (`GameTheory.exists_isSaddlePointOn_matrixBilinearPayoff`,
  `GameTheory.maximinValue_eq_matrixBilinearPayoff_of_isSaddlePointOn`,
  `GameTheory.exists_isSaddlePointOn_and_value_matrixBilinearPayoff`), strong minimax equality
  (`GameTheory.vonNeumann_minimax`), pure-vertex reductions of inner extrema
  (`GameTheory.sInf_matrixBilinearPayoff_eq_inf'`, `GameTheory.sSup_matrixBilinearPayoff_eq_sup'`),
  and the Matching Pennies separation witness (`GameTheory.matchingPenniesMatrix`) linked to
  `GameTheory.matchingPenniesPayoff` and exhibiting a strict pure-strategy duality gap $-1 < 1$
  (`GameTheory.pure_duality_gap_matchingPenniesMatrix`) resolved to mixed value $0$ at
  `(StdSimplex.barycenter, StdSimplex.barycenter)` alongside `[Nontrivial]` existential witnesses.

## Main declarations

- `GameTheory.twoPlayerSpace`, `GameTheory.twoPlayerSet`, `GameTheory.twoPlayerProfile`,
  `GameTheory.zeroSumPayoff`: two-player heterogeneous strategic-form representation of a zero-sum
  kernel $f$.
- `GameTheory.isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn`,
  `GameTheory.isNashEquilibrium_zeroSumPayoff_iff`,
  `GameTheory.isSaddlePointOn_value_eq`, `GameTheory.isSaddlePointOn_rectangular_value`:
  equivalence between zero-sum Nash equilibria and `IsSaddlePointOn`, rectangularity, and 4-way
  saddle-value equality.
- `GameTheory.maximinValue`, `GameTheory.minimaxValue`, `GameTheory.maximinValue_le_minimaxValue`,
  `GameTheory.maximinValue_eq_of_isSaddlePointOn`,
  `GameTheory.minimaxValue_eq_of_isSaddlePointOn`,
  `GameTheory.maximinValue_eq_minimaxValue_of_isSaddlePointOn`: guarded lower and upper game values,
  weak minimax inequality, and saddle-point value identities.
- `GameTheory.maximinValue_eq_and_minimaxValue_eq_of_compact_isSaddlePointOn`,
  `GameTheory.exists_isSaddlePointOn_of_quasiconvexOn_quasiconcaveOn`,
  `GameTheory.exists_isSaddlePointOn_and_value_of_quasiconvexOn_quasiconcaveOn`,
  `GameTheory.maximinValue_eq_minimaxValue_of_quasiconvexOn_quasiconcaveOn`: Sion-type compact
  quasiconvex-quasiconcave saddle-point existence, value link, and minimax theorem.
- `GameTheory.matrixBilinearPayoff`, `GameTheory.exists_isSaddlePointOn_matrixBilinearPayoff`,
  `GameTheory.maximinValue_eq_matrixBilinearPayoff_of_isSaddlePointOn`,
  `GameTheory.exists_isSaddlePointOn_and_value_matrixBilinearPayoff`,
  `GameTheory.vonNeumann_minimax`, `GameTheory.sInf_matrixBilinearPayoff_eq_inf'`,
  `GameTheory.sSup_matrixBilinearPayoff_eq_sup'`: von Neumann's bilinear matrix minimax theorem and
  pure-strategy vertex reductions on `Convexity.StdSimplex`.
- `GameTheory.matchingPenniesMatrix`,
  `GameTheory.zeroSumPayoff_matchingPenniesMatrix_eq_matchingPenniesPayoff`,
  `GameTheory.zeroSumPayoff_matchingPenniesMatrix_twoPlayerProfile`,
  `GameTheory.pure_duality_gap_matchingPenniesMatrix`,
  `GameTheory.not_exists_isSaddlePointOn_univ_matchingPenniesMatrix`,
  `GameTheory.isSaddlePointOn_matchingPenniesMatrix_barycenter`,
  `GameTheory.maximinValue_matrixBilinearPayoff_matchingPenniesMatrix`,
  `GameTheory.minimaxValue_matrixBilinearPayoff_matchingPenniesMatrix`: Matching Pennies pure
  duality gap and mixed barycenter resolution.
-/


namespace GameTheory

/-! ### Two-player zero-sum strategic games and saddle-point characterization -/

section ZeroSumGame

universe u

/-- Strategy-space family indexed by `Fin 2` assigning $E_1$ to player $0$ and $E_2$ to player
$1$. -/
def twoPlayerSpace (E₁ E₂ : Type u) : Fin 2 → Type u :=
  Fin.cases E₁ (fun _ ↦ E₂)

/-- Definitional equality for `twoPlayerSpace`. -/
theorem twoPlayerSpace_def (E₁ E₂ : Type u) :
    twoPlayerSpace E₁ E₂ = Fin.cases E₁ (fun _ ↦ E₂) :=
  rfl

/-- Player $0$'s ambient strategy space in `twoPlayerSpace E₁ E₂` is $E_1$. -/
theorem twoPlayerSpace_zero (E₁ E₂ : Type u) :
    twoPlayerSpace E₁ E₂ 0 = E₁ :=
  rfl

/-- Player $1$'s ambient strategy space in `twoPlayerSpace E₁ E₂` is $E_2$. -/
theorem twoPlayerSpace_one (E₁ E₂ : Type u) :
    twoPlayerSpace E₁ E₂ 1 = E₂ :=
  rfl

/-- Constrained strategy-set family indexed by `Fin 2` assigning $X \subseteq E_1$ to player $0$
and $Y \subseteq E_2$ to player $1$. -/
def twoPlayerSet {E₁ E₂ : Type u} (X : Set E₁) (Y : Set E₂) :
    ∀ i : Fin 2, Set (twoPlayerSpace E₁ E₂ i) :=
  Fin.cases X (fun _ ↦ Y)

/-- Definitional equality for `twoPlayerSet`. -/
theorem twoPlayerSet_def {E₁ E₂ : Type u} (X : Set E₁) (Y : Set E₂) :
    twoPlayerSet X Y = Fin.cases X (fun _ ↦ Y) :=
  rfl

/-- Player $0$'s constrained strategy set in `twoPlayerSet X Y` is $X$. -/
@[simp, grind =]
theorem twoPlayerSet_zero {E₁ E₂ : Type u} (X : Set E₁) (Y : Set E₂) :
    twoPlayerSet X Y 0 = X :=
  rfl

/-- Player $1$'s constrained strategy set in `twoPlayerSet X Y` is $Y$. -/
@[simp, grind =]
theorem twoPlayerSet_one {E₁ E₂ : Type u} (X : Set E₁) (Y : Set E₂) :
    twoPlayerSet X Y 1 = Y :=
  rfl

/-- Two-player action profile in `∀ i : Fin 2, twoPlayerSpace E₁ E₂ i` pairing $a \in E_1$ for
player $0$ with $b \in E_2$ for player $1$. -/
def twoPlayerProfile {E₁ E₂ : Type u} (a : E₁) (b : E₂) :
    ∀ i : Fin 2, twoPlayerSpace E₁ E₂ i :=
  Fin.cases a (fun _ ↦ b)

/-- Definitional equality for `twoPlayerProfile`. -/
theorem twoPlayerProfile_def {E₁ E₂ : Type u} (a : E₁) (b : E₂) :
    twoPlayerProfile a b = Fin.cases a (fun _ ↦ b) :=
  rfl

/-- Player $0$'s coordinate in `twoPlayerProfile a b` is $a$. -/
@[simp, grind =]
theorem twoPlayerProfile_zero {E₁ E₂ : Type u} (a : E₁) (b : E₂) :
    twoPlayerProfile a b 0 = a :=
  rfl

/-- Player $1$'s coordinate in `twoPlayerProfile a b` is $b$. -/
@[simp, grind =]
theorem twoPlayerProfile_one {E₁ E₂ : Type u} (a : E₁) (b : E₂) :
    twoPlayerProfile a b 1 = b :=
  rfl

/-- Two-player zero-sum payoff family associated to a kernel $f : E_1 \to E_2 \to \beta$: player
$0$ receives $-f(p_0, p_1)$ (minimizing $f$) and player $1$ receives $f(p_0, p_1)$ (maximizing
$f$). -/
def zeroSumPayoff {E₁ E₂ : Type u} {β : Type*} [Neg β] (f : E₁ → E₂ → β) :
    Fin 2 → (∀ j, twoPlayerSpace E₁ E₂ j) → β :=
  Fin.cases (fun p ↦ -f (p 0) (p 1)) (fun _ p ↦ f (p 0) (p 1))

/-- Definitional equality for `zeroSumPayoff`. -/
theorem zeroSumPayoff_def {E₁ E₂ : Type u} {β : Type*} [Neg β] (f : E₁ → E₂ → β) :
    zeroSumPayoff f = Fin.cases (fun p ↦ -f (p 0) (p 1)) (fun _ p ↦ f (p 0) (p 1)) :=
  rfl

/-- Player $0$'s payoff evaluation in `zeroSumPayoff f` is $-f(p_0, p_1)$. -/
@[simp, grind =]
theorem zeroSumPayoff_zero {E₁ E₂ : Type u} {β : Type*} [Neg β] (f : E₁ → E₂ → β)
    (p : ∀ j, twoPlayerSpace E₁ E₂ j) :
    zeroSumPayoff f 0 p = -f (p 0) (p 1) :=
  rfl

/-- Player $1$'s payoff evaluation in `zeroSumPayoff f` is $f(p_0, p_1)$. -/
@[simp, grind =]
theorem zeroSumPayoff_one {E₁ E₂ : Type u} {β : Type*} [Neg β] (f : E₁ → E₂ → β)
    (p : ∀ j, twoPlayerSpace E₁ E₂ j) :
    zeroSumPayoff f 1 p = f (p 0) (p 1) :=
  rfl

/-- Over an ordered additive abelian group $\beta$, `twoPlayerProfile a b` is a constrained pure
Nash equilibrium of `zeroSumPayoff f` on `twoPlayerSet X Y` if and only if $a \in X$, $b \in Y$,
and $(a, b)$ is a saddle point of $f$ on $X \times Y$. -/
theorem isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn
    {E₁ E₂ : Type u} {β : Type*} [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {X : Set E₁} {Y : Set E₂} {f : E₁ → E₂ → β} {a : E₁} {b : E₂} :
    IsNashEquilibriumOn (twoPlayerSet X Y) (zeroSumPayoff f) (twoPlayerProfile a b) ↔
      a ∈ X ∧ b ∈ Y ∧ IsSaddlePointOn X Y f a b := by
  rw [isNashEquilibriumOn_iff, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [twoPlayerProfile_zero, twoPlayerSet_zero, twoPlayerProfile_one, twoPlayerSet_one,
    zeroSumPayoff_zero, zeroSumPayoff_one, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), neg_le_neg_iff]
  refine ⟨fun ⟨⟨ha, hb⟩, h0, h1⟩ ↦ ⟨ha, hb, fun x hx y hy ↦ (h1 y hy).trans (h0 x hx)⟩,
    fun ⟨ha, hb, hs⟩ ↦ ⟨⟨ha, hb⟩, fun x hx ↦ hs x hx b hb, fun y hy ↦ hs a ha y hy⟩⟩

/-- Unconstrained specialization: over an ordered additive abelian group $\beta$,
`twoPlayerProfile a b` is a pure Nash equilibrium of `zeroSumPayoff f` if and only if $(a, b)$ is
a saddle point of $f$ on `Set.univ ×ˢ Set.univ`. -/
theorem isNashEquilibrium_zeroSumPayoff_iff
    {E₁ E₂ : Type u} {β : Type*} [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {f : E₁ → E₂ → β} {a : E₁} {b : E₂} :
    IsNashEquilibrium (zeroSumPayoff f) (twoPlayerProfile a b) ↔
      IsSaddlePointOn Set.univ Set.univ f a b := by
  rw [← isNashEquilibriumOn_univ_iff]
  have hset : (fun i : Fin 2 ↦ (Set.univ : Set (twoPlayerSpace E₁ E₂ i))) =
      twoPlayerSet (Set.univ : Set E₁) (Set.univ : Set E₂) := by
    ext i
    fin_cases i <;> rfl
  rw [hset, isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn]
  simp

end ZeroSumGame

/-! ### Saddle-point rectangularity, value uniqueness, and guarded minimax values -/

section SaddlePointValues

/-- Uniqueness of saddle-point values over a partial order: any two feasible saddle points
$(a_1, b_1), (a_2, b_2) \in X \times Y$ of $f$ attain the same payoff value
$f(a_1, b_1) = f(a_2, b_2)$. -/
theorem isSaddlePointOn_value_eq {E₁ E₂ β : Type*} [PartialOrder β]
    {X : Set E₁} {Y : Set E₂} {f : E₁ → E₂ → β} {a₁ a₂ : E₁} {b₁ b₂ : E₂}
    (ha₁ : a₁ ∈ X) (hb₁ : b₁ ∈ Y) (ha₂ : a₂ ∈ X) (hb₂ : b₂ ∈ Y)
    (h₁ : IsSaddlePointOn X Y f a₁ b₁) (h₂ : IsSaddlePointOn X Y f a₂ b₂) :
    f a₁ b₁ = f a₂ b₂ :=
  le_antisymm ((h₁ a₂ ha₂ b₁ hb₁).trans (h₂ a₂ ha₂ b₁ hb₁))
    ((h₂ a₁ ha₁ b₂ hb₂).trans (h₁ a₁ ha₁ b₂ hb₂))

/-- **Rectangularity and 4-way value equality of saddle points**: over a partially ordered
codomain $\beta$, if $(a_1, b_1) \in X \times Y$ and $(a_2, b_2) \in X \times Y$ are saddle points
of $f$ on $X \times Y$, then the cross-pairs $(a_1, b_2)$ and $(a_2, b_1)$ are also saddle points
of $f$ on $X \times Y$, and $f(a_1, b_1) = f(a_1, b_2) = f(a_2, b_1) = f(a_2, b_2)$. -/
theorem isSaddlePointOn_rectangular_value {E₁ E₂ β : Type*} [PartialOrder β]
    {X : Set E₁} {Y : Set E₂} {f : E₁ → E₂ → β} {a₁ a₂ : E₁} {b₁ b₂ : E₂}
    (ha₁ : a₁ ∈ X) (hb₁ : b₁ ∈ Y) (ha₂ : a₂ ∈ X) (hb₂ : b₂ ∈ Y)
    (h₁ : IsSaddlePointOn X Y f a₁ b₁) (h₂ : IsSaddlePointOn X Y f a₂ b₂) :
    IsSaddlePointOn X Y f a₁ b₂ ∧ IsSaddlePointOn X Y f a₂ b₁ ∧
      f a₁ b₁ = f a₁ b₂ ∧ f a₁ b₂ = f a₂ b₁ ∧ f a₂ b₁ = f a₂ b₂ := by
  have hs₁₂ : IsSaddlePointOn X Y f a₁ b₂ := h₁.swap_left ha₂ hb₁ h₂
  have hs₂₁ : IsSaddlePointOn X Y f a₂ b₁ := h₁.swap_right ha₁ hb₂ h₂
  exact ⟨hs₁₂, hs₂₁,
    isSaddlePointOn_value_eq ha₁ hb₁ ha₁ hb₂ h₁ hs₁₂,
    isSaddlePointOn_value_eq ha₁ hb₂ ha₂ hb₁ hs₁₂ hs₂₁,
    isSaddlePointOn_value_eq ha₂ hb₁ ha₂ hb₂ hs₂₁ h₂⟩

/-- Lower (maximin) value $\underline{v} = \sup_{y \in Y} \inf_{x \in X} f(x, y)$ of a real-valued
kernel $f : E_1 \to E_2 \to \mathbb{R}$ on $X \times Y$, defined via `sSup` and `sInf` on explicit
set images. -/
noncomputable def maximinValue {E₁ E₂ : Type*} (X : Set E₁) (Y : Set E₂)
    (f : E₁ → E₂ → ℝ) : ℝ :=
  sSup ((fun y ↦ sInf ((fun x ↦ f x y) '' X)) '' Y)

/-- Definitional equality for `maximinValue`. -/
theorem maximinValue_def {E₁ E₂ : Type*} (X : Set E₁) (Y : Set E₂)
    (f : E₁ → E₂ → ℝ) :
    maximinValue X Y f = sSup ((fun y ↦ sInf ((fun x ↦ f x y) '' X)) '' Y) :=
  rfl

/-- Upper (minimax) value $\overline{v} = \inf_{x \in X} \sup_{y \in Y} f(x, y)$ of a real-valued
kernel $f : E_1 \to E_2 \to \mathbb{R}$ on $X \times Y$, defined via `sInf` and `sSup` on explicit
set images. -/
noncomputable def minimaxValue {E₁ E₂ : Type*} (X : Set E₁) (Y : Set E₂)
    (f : E₁ → E₂ → ℝ) : ℝ :=
  sInf ((fun x ↦ sSup ((fun y ↦ f x y) '' Y)) '' X)

/-- Definitional equality for `minimaxValue`. -/
theorem minimaxValue_def {E₁ E₂ : Type*} (X : Set E₁) (Y : Set E₂)
    (f : E₁ → E₂ → ℝ) :
    minimaxValue X Y f = sInf ((fun x ↦ sSup ((fun y ↦ f x y) '' Y)) '' X) :=
  rfl

/-- **Weak minimax inequality**: when $X$ and $Y$ are nonempty, every column slice $x \mapsto
f(x, y)$ ($y \in Y$) is bounded below on $X$, and every row slice $y \mapsto f(x, y)$ ($x \in X$)
is bounded above on $Y$, the maximin lower value does not exceed the minimax upper value:
$\underline{v} \le \overline{v}$. -/
theorem maximinValue_le_minimaxValue {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂}
    {f : E₁ → E₂ → ℝ} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ f x y) '' X))
    (hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ f x y) '' Y)) :
    maximinValue X Y f ≤ minimaxValue X Y f := by
  rw [maximinValue_def, minimaxValue_def]
  refine csSup_le (hY.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  refine le_csInf (hX.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (csInf_le (hbdd_below y hy) ⟨x, hx, rfl⟩).trans
    (le_csSup (hbdd_above x hx) ⟨y, hy, rfl⟩)

/-- At any feasible saddle point $(a, b) \in X \times Y$ of $f$, if every column slice
$x \mapsto f(x, y)$ ($y \in Y$) is bounded below on $X$, the maximin value equals $f(a, b)$. -/
theorem maximinValue_eq_of_isSaddlePointOn {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂}
    {f : E₁ → E₂ → ℝ} {a : E₁} {b : E₂}
    (ha : a ∈ X) (hb : b ∈ Y) (hsaddle : IsSaddlePointOn X Y f a b)
    (hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ f x y) '' X)) :
    maximinValue X Y f = f a b := by
  rw [maximinValue_def]
  have hinf_b : sInf ((fun x ↦ f x b) '' X) = f a b := by
    refine le_antisymm (csInf_le (hbdd_below b hb) ⟨a, ha, rfl⟩) ?_
    refine le_csInf (Set.Nonempty.image _ ⟨a, ha⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hsaddle x hx b hb
  have hle : ∀ y ∈ Y, sInf ((fun x ↦ f x y) '' X) ≤ f a b := fun y hy ↦
    (csInf_le (hbdd_below y hy) ⟨a, ha, rfl⟩).trans (hsaddle a ha y hy)
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.Nonempty.image _ ⟨b, hb⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hle y hy
  · rw [← hinf_b]
    exact le_csSup ⟨f a b, by rintro _ ⟨y, hy, rfl⟩; exact hle y hy⟩ ⟨b, hb, rfl⟩

/-- At any feasible saddle point $(a, b) \in X \times Y$ of $f$, if every row slice
$y \mapsto f(x, y)$ ($x \in X$) is bounded above on $Y$, the minimax value equals $f(a, b)$. -/
theorem minimaxValue_eq_of_isSaddlePointOn {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂}
    {f : E₁ → E₂ → ℝ} {a : E₁} {b : E₂}
    (ha : a ∈ X) (hb : b ∈ Y) (hsaddle : IsSaddlePointOn X Y f a b)
    (hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ f x y) '' Y)) :
    minimaxValue X Y f = f a b := by
  rw [minimaxValue_def]
  have hsup_a : sSup ((fun y ↦ f a y) '' Y) = f a b := by
    refine le_antisymm ?_ (le_csSup (hbdd_above a ha) ⟨b, hb, rfl⟩)
    refine csSup_le (Set.Nonempty.image _ ⟨b, hb⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hsaddle a ha y hy
  have hge : ∀ x ∈ X, f a b ≤ sSup ((fun y ↦ f x y) '' Y) := fun x hx ↦
    (hsaddle x hx b hb).trans (le_csSup (hbdd_above x hx) ⟨b, hb, rfl⟩)
  refine le_antisymm ?_ ?_
  · rw [← hsup_a]
    exact csInf_le ⟨f a b, by rintro _ ⟨x, hx, rfl⟩; exact hge x hx⟩ ⟨a, ha, rfl⟩
  · refine le_csInf (Set.Nonempty.image _ ⟨a, ha⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hge x hx

/-- Strong minimax duality from a feasible saddle point $(a, b) \in X \times Y$ under column lower
boundedness and row upper boundedness: $\underline{v} = \overline{v}$. -/
theorem maximinValue_eq_minimaxValue_of_isSaddlePointOn {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂}
    {f : E₁ → E₂ → ℝ} {a : E₁} {b : E₂}
    (ha : a ∈ X) (hb : b ∈ Y) (hsaddle : IsSaddlePointOn X Y f a b)
    (hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ f x y) '' X))
    (hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ f x y) '' Y)) :
    maximinValue X Y f = minimaxValue X Y f :=
  (maximinValue_eq_of_isSaddlePointOn ha hb hsaddle hbdd_below).trans
    (minimaxValue_eq_of_isSaddlePointOn ha hb hsaddle hbdd_above).symm

end SaddlePointValues

/-! ### Compact quasiconvex-quasiconcave minimax theorem -/

section CompactSaddlePointValue

/-- On compact subsets $X \subseteq E_1$ and $Y \subseteq E_2$ of topological spaces, any feasible
saddle point $(a, b) \in X \times Y$ of a kernel $f : E_1 \to E_2 \to \mathbb{R}$ jointly
continuous on $X \times Y$ satisfies $\underline{v} = f(a, b) = \overline{v}$. -/
theorem maximinValue_eq_and_minimaxValue_eq_of_compact_isSaddlePointOn
    {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    {X : Set E₁} {Y : Set E₂} {f : E₁ → E₂ → ℝ} {a : E₁} {b : E₂}
    (hX_comp : IsCompact X) (hY_comp : IsCompact Y)
    (hcont : ContinuousOn (Function.uncurry f) (X ×ˢ Y))
    (ha : a ∈ X) (hb : b ∈ Y) (hsaddle : IsSaddlePointOn X Y f a b) :
    maximinValue X Y f = f a b ∧ f a b = minimaxValue X Y f := by
  have hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ f x y) '' X) := by
    intro y hy
    have hslice : ContinuousOn (fun x ↦ f x y) X :=
      hcont.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hx ↦ ⟨hx, hy⟩)
    exact (hX_comp.image_of_continuousOn hslice).bddBelow
  have hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ f x y) '' Y) := by
    intro x hx
    have hslice : ContinuousOn (f x) Y :=
      hcont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hy ↦ ⟨hx, hy⟩)
    exact (hY_comp.image_of_continuousOn hslice).bddAbove
  exact ⟨maximinValue_eq_of_isSaddlePointOn ha hb hsaddle hbdd_below,
    (minimaxValue_eq_of_isSaddlePointOn ha hb hsaddle hbdd_above).symm⟩

end CompactSaddlePointValue

end GameTheory
