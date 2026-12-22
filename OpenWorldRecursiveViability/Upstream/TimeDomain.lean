/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
Adapted for OWRV by: Shehzad Ahmed
Adapted from google-deepmind/formal-papers (PaperLib/Dynamics/HybridSystem/TimeDomain.lean @ 91adefe6461210c45db016e24d90cbff62062886).
-/
import Mathlib.Analysis.Convex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Hybrid Time Domains, Event Schedules, and Average Dwell Time

Foundational time-domain and event-schedule theory for hybrid systems (Goebel–Sanfelice–Teel,
Hespanha–Morse), proved under standard Lean axioms:

1. **Hybrid time slices and hybrid time domains**: `PaperLib.Dynamics.hybridTimeSlice` extracts the
   continuous-time interval at jump epoch $j \in \mathbb{N}$, and
   `PaperLib.Dynamics.IsHybridTimeDomain` characterizes subsets $E \subseteq \mathbb{R} \times
   \mathbb{N}$ whose time coordinates are nonnegative, whose continuous times are nondecreasing
   across epochs ($j_1 < j_2 \implies t_1 \le t_2$), and whose prefix truncations
   $E \cap ([0, T] \times \{0, \dots, J\})$ decompose into nondecreasing closed flow intervals
   $[\tau_j, \tau_{j+1}] \times \{j\}$. Slices of hybrid time domains are order-connected and
   convex, contain open intervals $(a, b)$ in their interior, and support step-propagation
   induction (`PaperLib.Dynamics.IsHybridTimeDomain.prop_of_mem`). Canonical complete extremes
   (`PaperLib.Dynamics.pureFlowTimeDomain`, `PaperLib.Dynamics.pureJumpTimeDomain`,
   `PaperLib.Dynamics.IsCompleteHybridTimeDomain`) and negative witnesses (including branching
   unions that fail cross-epoch monotonicity) are established.
2. **Event schedules and canonical hybrid time domains**: a monotone event schedule
   (`PaperLib.Dynamics.IsEventSchedule`) anchored at $\tau_0 = 0$ generates the infinite-jump domain
   `PaperLib.Dynamics.eventTimeDomain`, the finitely-many-jumps unbounded-flow domain
   `PaperLib.Dynamics.unboundedFlowTimeDomain`, and the bounded domain
   `PaperLib.Dynamics.compactHybridTimeDomain`.
3. **Zeno schedules, dwell time, and average dwell time**: `PaperLib.Dynamics.IsZenoSchedule`
   characterizes bounded event schedules converging to their finite accumulation time
   `PaperLib.Dynamics.zenoTime`, paired with the divergence dichotomy
   `PaperLib.Dynamics.IsEventSchedule.isZenoSchedule_iff_not_tendsto_atTop` and geometric Zeno
   witness `PaperLib.Dynamics.geomZenoSchedule`. Uniform dwell time
   (`PaperLib.Dynamics.HasDwellTime`) and Hespanha–Morse average dwell time
   (`PaperLib.Dynamics.HasAverageDwellTime`) exclude Zeno behavior, bound the active epoch
   `PaperLib.Dynamics.activeEpoch` and elapsed jump count `PaperLib.Dynamics.jumpCountOn`
   (`PaperLib.Dynamics.HasAverageDwellTime.jumpCountOn_le`), and are strictly separated by
   `PaperLib.Dynamics.burstySchedule`.

## Main declarations

- `PaperLib.Dynamics.hybridTimeSlice`, `PaperLib.Dynamics.IsHybridTimeDomain`,
  `PaperLib.Dynamics.IsHybridTimeDomain.prop_of_mem`, `PaperLib.Dynamics.pureFlowTimeDomain`,
  `PaperLib.Dynamics.pureJumpTimeDomain`, `PaperLib.Dynamics.IsCompleteHybridTimeDomain`: hybrid
  time slices, hybrid time domains, hybrid induction, pure-flow and pure-jump domains, and
  completeness.
- `PaperLib.Dynamics.IsEventSchedule`, `PaperLib.Dynamics.eventTimeDomain`,
  `PaperLib.Dynamics.unboundedFlowTimeDomain`, `PaperLib.Dynamics.compactHybridTimeDomain`:
  monotone event schedules and generated hybrid time domains.
- `PaperLib.Dynamics.IsZenoSchedule`, `PaperLib.Dynamics.zenoTime`,
  `PaperLib.Dynamics.IsEventSchedule.isZenoSchedule_iff_not_tendsto_atTop`,
  `PaperLib.Dynamics.geomZenoSchedule`: Zeno schedules, Zeno accumulation time, divergence
  dichotomy, and geometric Zeno witness.
- `PaperLib.Dynamics.HasDwellTime`, `PaperLib.Dynamics.HasAverageDwellTime`,
  `PaperLib.Dynamics.activeEpoch`, `PaperLib.Dynamics.jumpCountOn`,
  `PaperLib.Dynamics.HasAverageDwellTime.jumpCountOn_le`, `PaperLib.Dynamics.burstySchedule`:
  uniform and average dwell time, active epoch and interval jump counts, continuous-time jump-count
  bound, and strict separation witness.

## References

- R. Goebel, R. G. Sanfelice, and A. R. Teel, *Hybrid Dynamical Systems: Modeling, Stability, and
  Robustness*, Princeton University Press, 2012 (DOI: `10.1515/9781400842636`).
- J. P. Hespanha and A. S. Morse, "Stability of switched systems with average dwell-time," in
  *Proc. 38th IEEE Conf. on Decision and Control (CDC)*, 1999 (DOI: `10.1109/cdc.1999.831330`).
- X. Zhao, L. Zhang, and P. Shi, "Stability and stabilization of switched linear systems with
  mode-dependent average dwell time," *IEEE Trans. Autom. Control*, 2011
  (DOI: `10.1109/tac.2011.2178629`).
-/

public section

namespace PaperLib.Dynamics

/-! ### Hybrid time slices and hybrid time domains -/

section HybridTimeDomain

/-- The continuous-time slice $\{t \in \mathbb{R} \mid (t, j) \in E\}$ of $E \subseteq \mathbb{R}
\times \mathbb{N}$ at jump index $j \in \mathbb{N}$. -/
@[expose] def hybridTimeSlice (E : Set (ℝ × ℕ)) (j : ℕ) : Set ℝ := {t : ℝ | (t, j) ∈ E}

@[simp, grind =] lemma mem_hybridTimeSlice_iff {E : Set (ℝ × ℕ)} {j : ℕ} {t : ℝ} :
    t ∈ hybridTimeSlice E j ↔ (t, j) ∈ E := Iff.rfl

@[simp] lemma hybridTimeSlice_empty (j : ℕ) : hybridTimeSlice ∅ j = ∅ := rfl

@[simp] lemma hybridTimeSlice_univ (j : ℕ) : hybridTimeSlice Set.univ j = Set.univ := rfl

@[simp] lemma hybridTimeSlice_union (E₁ E₂ : Set (ℝ × ℕ)) (j : ℕ) :
    hybridTimeSlice (E₁ ∪ E₂) j = hybridTimeSlice E₁ j ∪ hybridTimeSlice E₂ j := rfl

@[simp] lemma hybridTimeSlice_inter (E₁ E₂ : Set (ℝ × ℕ)) (j : ℕ) :
    hybridTimeSlice (E₁ ∩ E₂) j = hybridTimeSlice E₁ j ∩ hybridTimeSlice E₂ j := rfl

/-- `hybridTimeSlice` is monotone with respect to subset inclusion on $\mathbb{R} \times
\mathbb{N}$. -/
lemma hybridTimeSlice_mono {E₁ E₂ : Set (ℝ × ℕ)} (h : E₁ ⊆ E₂) (j : ℕ) :
    hybridTimeSlice E₁ j ⊆ hybridTimeSlice E₂ j := fun _ ht ↦ h ht

/-- A subset $E \subseteq \mathbb{R} \times \mathbb{N}$ is a *hybrid time domain* if all continuous
time coordinates in $E$ are nonnegative, continuous time is nondecreasing across epochs ($p.2 < q.2
\implies p.1 \le q.1$ for $p, q \in E$), and for every $(T, J) \in E$ there exist nondecreasing
event times $0 = \tau_0 \le \tau_1 \le \dots \le \tau_{J+1} = T$ decomposing the prefix truncation
$E \cap ([0, T] \times \{0, \dots, J\})$ as $\bigcup_{j \le J} [\tau_j, \tau_{j+1}] \times \{j\}$.
-/
@[expose] def IsHybridTimeDomain (E : Set (ℝ × ℕ)) : Prop :=
  (∀ ⦃p : ℝ × ℕ⦄, p ∈ E → 0 ≤ p.1) ∧
    (∀ ⦃p q : ℝ × ℕ⦄, p ∈ E → q ∈ E → p.2 < q.2 → p.1 ≤ q.1) ∧
    ∀ ⦃T : ℝ⦄ ⦃J : ℕ⦄, (T, J) ∈ E →
      ∃ τ : ℕ → ℝ, τ 0 = 0 ∧ τ (J + 1) = T ∧ (∀ j ≤ J, τ j ≤ τ (j + 1)) ∧
        E ∩ (Set.Icc 0 T ×ˢ Set.Iic J) = ⋃ j ≤ J, Set.Icc (τ j) (τ (j + 1)) ×ˢ {j}

@[grind =] lemma isHybridTimeDomain_iff {E : Set (ℝ × ℕ)} :
    IsHybridTimeDomain E ↔
      (∀ ⦃p : ℝ × ℕ⦄, p ∈ E → 0 ≤ p.1) ∧
        (∀ ⦃p q : ℝ × ℕ⦄, p ∈ E → q ∈ E → p.2 < q.2 → p.1 ≤ q.1) ∧
        ∀ ⦃T : ℝ⦄ ⦃J : ℕ⦄, (T, J) ∈ E →
          ∃ τ : ℕ → ℝ, τ 0 = 0 ∧ τ (J + 1) = T ∧ (∀ j ≤ J, τ j ≤ τ (j + 1)) ∧
            E ∩ (Set.Icc 0 T ×ˢ Set.Iic J) = ⋃ j ≤ J, Set.Icc (τ j) (τ (j + 1)) ×ˢ {j} := Iff.rfl

/-- Every point $(t, j)$ of a hybrid time domain $E$ has nonnegative continuous time $t \ge 0$. -/
lemma IsHybridTimeDomain.nonneg_of_mem {E : Set (ℝ × ℕ)} (hE : IsHybridTimeDomain E)
    {p : ℝ × ℕ} (hp : p ∈ E) : 0 ≤ p.1 := hE.1 hp

/-- In any hybrid time domain $E$, continuous time is nondecreasing across jump epochs: if
$p, q \in E$ satisfy $p.2 < q.2$, then $p.1 \le q.1$. -/
lemma IsHybridTimeDomain.fst_le_of_lt {E : Set (ℝ × ℕ)} (hE : IsHybridTimeDomain E)
    {p q : ℝ × ℕ} (hp : p ∈ E) (hq : q ∈ E) (hpq : p.2 < q.2) : p.1 ≤ q.1 :=
  hE.2.1 hp hq hpq

/-- Two points of a hybrid time domain $E$ are totally ordered componentwise: either $p.1 \le q.1$
and $p.2 \le q.2$, or $q.1 \le p.1$ and $q.2 \le p.2$. -/
lemma IsHybridTimeDomain.le_or_le_of_mem {E : Set (ℝ × ℕ)} (hE : IsHybridTimeDomain E)
    {p q : ℝ × ℕ} (hp : p ∈ E) (hq : q ∈ E) :
    (p.1 ≤ q.1 ∧ p.2 ≤ q.2) ∨ (q.1 ≤ p.1 ∧ q.2 ≤ p.2) := by
  rcases lt_trichotomy p.2 q.2 with hlt | heq | hgt
  · exact Or.inl ⟨hE.fst_le_of_lt hp hq hlt, hlt.le⟩
  · rcases le_total p.1 q.1 with hle | hle
    · exact Or.inl ⟨hle, heq.le⟩
    · exact Or.inr ⟨hle, heq.ge⟩
  · exact Or.inr ⟨hE.fst_le_of_lt hq hp hgt, hgt.le⟩

/-- Prefix truncation decomposition of a hybrid time domain $E$ up to any $(T, J) \in E$. -/
lemma IsHybridTimeDomain.exists_truncation_of_mem {E : Set (ℝ × ℕ)} (hE : IsHybridTimeDomain E)
    {T : ℝ} {J : ℕ} (hTJ : (T, J) ∈ E) :
    ∃ τ : ℕ → ℝ, τ 0 = 0 ∧ τ (J + 1) = T ∧ (∀ j ≤ J, τ j ≤ τ (j + 1)) ∧
      E ∩ (Set.Icc 0 T ×ˢ Set.Iic J) = ⋃ j ≤ J, Set.Icc (τ j) (τ (j + 1)) ×ˢ {j} := hE.2.2 hTJ

/-- The empty subset $\emptyset \subseteq \mathbb{R} \times \mathbb{N}$ is a hybrid time domain. -/
lemma isHybridTimeDomain_empty : IsHybridTimeDomain ∅ :=
  ⟨fun _ hp ↦ hp.elim, fun _ _ hp _ _ ↦ hp.elim, fun _ _ hp ↦ hp.elim⟩

private lemma truncation_mem_of_le {E : Set (ℝ × ℕ)} {T : ℝ} {J : ℕ} {τ : ℕ → ℝ}
    (htrunc : E ∩ (Set.Icc 0 T ×ˢ Set.Iic J) = ⋃ j ≤ J, Set.Icc (τ j) (τ (j + 1)) ×ˢ {j})
    {t : ℝ} {j : ℕ} (hj : j ≤ J) (ht : t ∈ Set.Icc (τ j) (τ (j + 1))) : (t, j) ∈ E := by
  have hmem : (t, j) ∈ ⋃ i ≤ J, Set.Icc (τ i) (τ (i + 1)) ×ˢ {i} :=
    Set.mem_iUnion₂.mpr ⟨j, hj, ht, rfl⟩
  rw [← htrunc] at hmem; exact hmem.1

/-- Every nonempty hybrid time domain contains the initial hybrid instant $(0, 0)$. -/
lemma IsHybridTimeDomain.zero_mem_of_nonempty {E : Set (ℝ × ℕ)} (hE : IsHybridTimeDomain E)
    (hne : E.Nonempty) : (0, 0) ∈ E := by
  rcases hne with ⟨⟨T, J⟩, hTJ⟩
  obtain ⟨τ, hτ0, _, hstep, htrunc⟩ := hE.exists_truncation_of_mem hTJ
  exact truncation_mem_of_le htrunc (Nat.zero_le J) ⟨hτ0.le, hτ0 ▸ hstep 0 (Nat.zero_le J)⟩

/-- If $(a, j), (b, j) \in E$ for a hybrid time domain $E$, then $[a, b] \subseteq
\mathrm{hybridTimeSlice}(E, j)$. -/
lemma IsHybridTimeDomain.Icc_subset_hybridTimeSlice {E : Set (ℝ × ℕ)} (hE : IsHybridTimeDomain E)
    {j : ℕ} {a b : ℝ} (ha : (a, j) ∈ E) (hb : (b, j) ∈ E) :
    Set.Icc a b ⊆ hybridTimeSlice E j := by
  intro t ht
  obtain ⟨τ, _, hτJ, _, htrunc⟩ := hE.exists_truncation_of_mem hb
  have ha_mem : (a, j) ∈ E ∩ (Set.Icc 0 b ×ˢ Set.Iic j) :=
    ⟨ha, ⟨hE.nonneg_of_mem ha, ht.1.trans ht.2⟩, Set.mem_Iic.mpr le_rfl⟩
  rw [htrunc, Set.mem_iUnion₂] at ha_mem
  rcases ha_mem with ⟨k, _, ha_Icc, hjk⟩
  cases hjk
  exact truncation_mem_of_le htrunc le_rfl ⟨ha_Icc.1.trans ht.1, hτJ.symm ▸ ht.2⟩

/-- Every continuous-time slice of a hybrid time domain is order-connected in $\mathbb{R}$. -/
lemma IsHybridTimeDomain.ordConnected_hybridTimeSlice {E : Set (ℝ × ℕ)}
    (hE : IsHybridTimeDomain E) (j : ℕ) : (hybridTimeSlice E j).OrdConnected :=
  ⟨fun _ ha _ hb _ ht ↦ hE.Icc_subset_hybridTimeSlice ha hb ht⟩

/-- Every continuous-time slice of a hybrid time domain is convex over $\mathbb{R}$. -/
lemma IsHybridTimeDomain.convex_hybridTimeSlice {E : Set (ℝ × ℕ)}
    (hE : IsHybridTimeDomain E) (j : ℕ) : Convex ℝ (hybridTimeSlice E j) :=
  (hE.ordConnected_hybridTimeSlice j).convex

/-- Whenever $(a, j), (b, j) \in E$ with $a < b$ in a hybrid time domain $E$, $(a, b)$ lies inside
the topological interior of `hybridTimeSlice E j`. -/
lemma IsHybridTimeDomain.Ioo_subset_interior_hybridTimeSlice {E : Set (ℝ × ℕ)}
    (hE : IsHybridTimeDomain E) {j : ℕ} {a b : ℝ}
    (ha : (a, j) ∈ E) (hb : (b, j) ∈ E) (hab : a < b) :
    Set.Ioo a b ⊆ interior (hybridTimeSlice E j) := by
  intro t ht
  have h1 : ((2 * a + b) / 3, j) ∈ E :=
    hE.Icc_subset_hybridTimeSlice ha hb ⟨by linarith, by linarith⟩
  have h2 : ((a + 2 * b) / 3, j) ∈ E :=
    hE.Icc_subset_hybridTimeSlice ha hb ⟨by linarith, by linarith⟩
  rcases lt_or_ge t ((a + 2 * b) / 3) with hlt | hge
  · refine interior_mono (hE.Icc_subset_hybridTimeSlice ha h2) ?_
    rw [interior_Icc]; exact ⟨ht.1, hlt⟩
  · refine interior_mono (hE.Icc_subset_hybridTimeSlice h1 hb) ?_
    rw [interior_Icc]; exact ⟨by linarith, ht.2⟩

/-- If a hybrid time domain $E$ contains $(a, j)$ and $(b, j)$ with $a < b$, then its $j$-th slice
is nontrivial. -/
lemma IsHybridTimeDomain.nontrivial_hybridTimeSlice_of_lt {E : Set (ℝ × ℕ)}
    (hE : IsHybridTimeDomain E) {j : ℕ} {a b : ℝ}
    (ha : (a, j) ∈ E) (hb : (b, j) ∈ E) (hab : a < b) :
    (hybridTimeSlice E j).Nontrivial :=
  ⟨(2 * a + b) / 3, hE.Icc_subset_hybridTimeSlice ha hb ⟨by linarith, by linarith⟩,
    (a + 2 * b) / 3, hE.Icc_subset_hybridTimeSlice ha hb ⟨by linarith, by linarith⟩, by linarith⟩

/-- Step-propagation / hybrid induction principle on a hybrid time domain $E$: any property
$P : \mathbb{R} \times \mathbb{N} \to \mathrm{Prop}$ holding at $(0, 0)$ (when $(0, 0) \in E$),
preserved forward along flow intervals within each epoch $j$, and preserved across discrete jumps
$(t, j) \to (t, j + 1)$ in $E$, holds at every point of $E$. -/
theorem IsHybridTimeDomain.prop_of_mem {E : Set (ℝ × ℕ)} (hE : IsHybridTimeDomain E)
    {P : ℝ × ℕ → Prop} (h0 : (0, 0) ∈ E → P (0, 0))
    (hflow : ∀ (j : ℕ) ⦃a b : ℝ⦄, a ≤ b → (a, j) ∈ E → (b, j) ∈ E → P (a, j) → P (b, j))
    (hjump : ∀ (t : ℝ) (j : ℕ), (t, j) ∈ E → (t, j + 1) ∈ E → P (t, j) → P (t, j + 1)) :
    ∀ ⦃p : ℝ × ℕ⦄, p ∈ E → P p := by
  rintro ⟨T, J⟩ hTJ
  obtain ⟨τ, hτ0, hτJ, hstep, htrunc⟩ := hE.exists_truncation_of_mem hTJ
  have hmem_left : ∀ j ≤ J, (τ j, j) ∈ E := fun j hj ↦
    truncation_mem_of_le htrunc hj ⟨le_rfl, hstep j hj⟩
  have hmem_right : ∀ j ≤ J, (τ (j + 1), j) ∈ E := fun j hj ↦
    truncation_mem_of_le htrunc hj ⟨hstep j hj, le_rfl⟩
  have hP_left : ∀ j ≤ J, P (τ j, j) := by
    intro j hj
    induction j with
    | zero => exact hτ0 ▸ h0 (hτ0 ▸ hmem_left 0 hj)
    | succ k ih =>
      have hk : k ≤ J := Nat.le_of_succ_le hj
      exact hjump (τ (k + 1)) k (hmem_right k hk) (hmem_left (k + 1) hj)
        (hflow k (hstep k hk) (hmem_left k hk) (hmem_right k hk) (ih hk))
  exact hτJ ▸ hflow J (hstep J le_rfl) (hmem_left J le_rfl) (hmem_right J le_rfl) (hP_left J le_rfl)

/-- The canonical pure-flow hybrid time domain $[0, \infty) \times \{0\}$ with zero jumps. -/
@[expose] def pureFlowTimeDomain : Set (ℝ × ℕ) := Set.Ici 0 ×ˢ {0}

@[simp, grind =] lemma mem_pureFlowTimeDomain_iff {p : ℝ × ℕ} :
    p ∈ pureFlowTimeDomain ↔ 0 ≤ p.1 ∧ p.2 = 0 := Iff.rfl

@[simp, grind =] lemma hybridTimeSlice_pureFlowTimeDomain (j : ℕ) :
    hybridTimeSlice pureFlowTimeDomain j = if j = 0 then Set.Ici 0 else ∅ := by
  ext t; by_cases hj : j = 0 <;> simp [hybridTimeSlice, pureFlowTimeDomain, hj]

/-- `pureFlowTimeDomain` is a hybrid time domain. -/
lemma isHybridTimeDomain_pureFlowTimeDomain : IsHybridTimeDomain pureFlowTimeDomain := by
  refine ⟨fun p hp ↦ hp.1, fun p q hp hq hpq ↦ by
    have : p.2 = 0 := hp.2; have : q.2 = 0 := hq.2; omega, ?_⟩
  rintro T J ⟨hT, rfl⟩
  refine ⟨fun j ↦ if j = 0 then 0 else T, by simp, by simp, ?_, ?_⟩
  · intro j hj
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    simpa using hT
  · ext ⟨t, j⟩
    simp only [pureFlowTimeDomain, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ici,
      Set.mem_singleton_iff, Set.mem_Icc, Set.mem_Iic, Nat.le_zero, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨⟨ht0, rfl⟩, ⟨_, htT⟩, _⟩; exact ⟨0, rfl, ⟨ht0, htT⟩, rfl⟩
    · rintro ⟨k, rfl, ⟨ht0, htT⟩, rfl⟩
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at ht0 htT
      exact ⟨⟨ht0, rfl⟩, ⟨ht0, htT⟩, rfl⟩

/-- The canonical pure-jump (instantaneous Zeno) hybrid time domain $\{0\} \times \mathbb{N}$. -/
@[expose] def pureJumpTimeDomain : Set (ℝ × ℕ) := {0} ×ˢ Set.univ

@[simp, grind =] lemma mem_pureJumpTimeDomain_iff {p : ℝ × ℕ} :
    p ∈ pureJumpTimeDomain ↔ p.1 = 0 := by simp [pureJumpTimeDomain]

@[simp, grind =] lemma hybridTimeSlice_pureJumpTimeDomain (j : ℕ) :
    hybridTimeSlice pureJumpTimeDomain j = {0} := by ext t; simp [hybridTimeSlice]

/-- `pureJumpTimeDomain` is a hybrid time domain. -/
lemma isHybridTimeDomain_pureJumpTimeDomain : IsHybridTimeDomain pureJumpTimeDomain := by
  refine ⟨fun p hp ↦ (mem_pureJumpTimeDomain_iff.mp hp).symm.le, fun p q hp hq _ ↦ by
    rw [mem_pureJumpTimeDomain_iff.mp hp, mem_pureJumpTimeDomain_iff.mp hq], ?_⟩
  rintro T J hTJ
  obtain rfl : T = 0 := mem_pureJumpTimeDomain_iff.mp hTJ
  refine ⟨fun _ ↦ 0, rfl, rfl, fun _ _ ↦ le_rfl, ?_⟩
  ext ⟨t, j⟩
  simp only [pureJumpTimeDomain, Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff,
    Set.mem_univ, and_true, Set.mem_Icc, Set.mem_Iic, Set.mem_iUnion, exists_prop]
  exact ⟨by rintro ⟨rfl, _, hj⟩; exact ⟨j, hj, ⟨le_rfl, le_rfl⟩, rfl⟩,
    by rintro ⟨k, hk, ⟨ht1, ht2⟩, hjk⟩; subst hjk; exact ⟨le_antisymm ht2 ht1, ⟨ht1, ht2⟩, hk⟩⟩

/-- Negative witness: $\{(-1, 0)\}$ is not a hybrid time domain because $-1 < 0$. -/
lemma not_isHybridTimeDomain_singleton_neg_one : ¬ IsHybridTimeDomain {((-1 : ℝ), 0)} := by
  intro hE; linarith [hE.nonneg_of_mem (Set.mem_singleton ((-1 : ℝ), 0))]

/-- Negative witness: $\{(0, 0), (2, 0)\}$ fails to be a hybrid time domain because its $0$-th
slice $\{0, 2\}$ is disconnected. -/
lemma not_isHybridTimeDomain_two_points :
    ¬ IsHybridTimeDomain {((0 : ℝ), 0), ((2 : ℝ), 0)} := by
  intro hE
  have h1 : ((1 : ℝ), 0) ∈ ({((0 : ℝ), 0), ((2 : ℝ), 0)} : Set (ℝ × ℕ)) :=
    hE.Icc_subset_hybridTimeSlice (a := 0) (b := 2) (by simp) (by simp) ⟨by norm_num, by norm_num⟩
  rcases h1 with h10 | h12
  · norm_num [Prod.ext_iff] at h10
  · norm_num [Prod.ext_iff] at h12

/-- Negative witness: the branching union `([0, 2] ×ˢ {0}) ∪ ({1} ×ˢ {1})` is not a hybrid time
domain because $(2, 0)$ and $(1, 1)$ violate cross-epoch monotonicity. -/
lemma not_isHybridTimeDomain_two_epochs :
    ¬ IsHybridTimeDomain ((Set.Icc (0 : ℝ) 2 ×ˢ {0}) ∪ ({(1 : ℝ)} ×ˢ {1})) := by
  intro hE
  have hle : ((2 : ℝ), 0).1 ≤ ((1 : ℝ), 1).1 := hE.fst_le_of_lt
    (p := ((2 : ℝ), 0)) (q := ((1 : ℝ), 1))
    (Or.inl ⟨⟨by norm_num, le_rfl⟩, rfl⟩) (Or.inr ⟨rfl, rfl⟩) zero_lt_one
  norm_num at hle

/-- Negative witness: `pureFlowTimeDomain ∪ pureJumpTimeDomain` is not a hybrid time domain because
$(1, 0)$ flows past $(0, 1)$ across epochs. -/
lemma not_isHybridTimeDomain_pureFlow_union_pureJump :
    ¬ IsHybridTimeDomain (pureFlowTimeDomain ∪ pureJumpTimeDomain) := by
  intro hE
  have hle : ((1 : ℝ), 0).1 ≤ ((0 : ℝ), 1).1 := hE.fst_le_of_lt
    (p := ((1 : ℝ), 0)) (q := ((0 : ℝ), 1))
    (Or.inl (mem_pureFlowTimeDomain_iff.mpr ⟨zero_le_one, rfl⟩))
    (Or.inr (mem_pureJumpTimeDomain_iff.mpr rfl)) zero_lt_one
  norm_num at hle

/-- A hybrid time domain $E \subseteq \mathbb{R} \times \mathbb{N}$ is *complete* if it is unbounded
in either continuous time $t$ or discrete jump count $j$. -/
@[expose] def IsCompleteHybridTimeDomain (E : Set (ℝ × ℕ)) : Prop :=
  IsHybridTimeDomain E ∧
    ((∀ T : ℝ, 0 ≤ T → ∃ p ∈ E, T ≤ p.1) ∨ ∀ J : ℕ, ∃ t : ℝ, (t, J) ∈ E)

@[grind =] lemma isCompleteHybridTimeDomain_iff {E : Set (ℝ × ℕ)} :
    IsCompleteHybridTimeDomain E ↔
      IsHybridTimeDomain E ∧
        ((∀ T : ℝ, 0 ≤ T → ∃ p ∈ E, T ≤ p.1) ∨ ∀ J : ℕ, ∃ t : ℝ, (t, J) ∈ E) := Iff.rfl

/-- Every complete hybrid time domain is a hybrid time domain. -/
lemma IsCompleteHybridTimeDomain.isHybridTimeDomain {E : Set (ℝ × ℕ)}
    (hE : IsCompleteHybridTimeDomain E) : IsHybridTimeDomain E := hE.1

/-- Every complete hybrid time domain is nonempty. -/
lemma IsCompleteHybridTimeDomain.nonempty {E : Set (ℝ × ℕ)}
    (hE : IsCompleteHybridTimeDomain E) : E.Nonempty := by
  rcases hE.2 with hT | hJ
  · rcases hT 0 le_rfl with ⟨p, hp, _⟩; exact ⟨p, hp⟩
  · rcases hJ 0 with ⟨t, ht⟩; exact ⟨(t, 0), ht⟩

/-- Every complete hybrid time domain contains $(0, 0)$. -/
lemma IsCompleteHybridTimeDomain.zero_mem {E : Set (ℝ × ℕ)}
    (hE : IsCompleteHybridTimeDomain E) : (0, 0) ∈ E :=
  hE.isHybridTimeDomain.zero_mem_of_nonempty hE.nonempty

/-- `pureFlowTimeDomain` is a complete hybrid time domain. -/
lemma isCompleteHybridTimeDomain_pureFlowTimeDomain :
    IsCompleteHybridTimeDomain pureFlowTimeDomain :=
  ⟨isHybridTimeDomain_pureFlowTimeDomain, Or.inl fun T hT ↦ ⟨(T, 0), ⟨hT, rfl⟩, le_rfl⟩⟩

/-- `pureJumpTimeDomain` is a complete hybrid time domain. -/
lemma isCompleteHybridTimeDomain_pureJumpTimeDomain :
    IsCompleteHybridTimeDomain pureJumpTimeDomain :=
  ⟨isHybridTimeDomain_pureJumpTimeDomain, Or.inr fun _ ↦ ⟨0, mem_pureJumpTimeDomain_iff.mpr rfl⟩⟩

/-- The empty set is not a complete hybrid time domain. -/
lemma not_isCompleteHybridTimeDomain_empty : ¬ IsCompleteHybridTimeDomain ∅ :=
  fun hE ↦ Set.not_nonempty_empty hE.nonempty

/-- Negative witness: `pureFlowTimeDomain ∪ pureJumpTimeDomain` is not a complete hybrid time
domain because it fails cross-epoch monotonicity. -/
lemma not_isCompleteHybridTimeDomain_pureFlow_union_pureJump :
    ¬ IsCompleteHybridTimeDomain (pureFlowTimeDomain ∪ pureJumpTimeDomain) :=
  fun hE ↦ not_isHybridTimeDomain_pureFlow_union_pureJump hE.isHybridTimeDomain

end HybridTimeDomain

/-! ### Event schedules and generated hybrid time domains -/

section EventSchedule

/-- An *event schedule* is a nondecreasing sequence $\tau : \mathbb{N} \to \mathbb{R}$ of jump
instants starting at $\tau_0 = 0$. -/
@[expose] def IsEventSchedule (τ : ℕ → ℝ) : Prop := τ 0 = 0 ∧ Monotone τ

@[grind =] lemma isEventSchedule_iff {τ : ℕ → ℝ} :
    IsEventSchedule τ ↔ τ 0 = 0 ∧ Monotone τ := Iff.rfl

/-- An event schedule satisfies $\tau_0 = 0$. -/
lemma IsEventSchedule.zero_eq {τ : ℕ → ℝ} (hτ : IsEventSchedule τ) : τ 0 = 0 := hτ.1

/-- An event schedule is monotone on $\mathbb{N}$. -/
lemma IsEventSchedule.monotone {τ : ℕ → ℝ} (hτ : IsEventSchedule τ) : Monotone τ := hτ.2

/-- Every event time $\tau_j$ of an event schedule is nonnegative. -/
lemma IsEventSchedule.nonneg {τ : ℕ → ℝ} (hτ : IsEventSchedule τ) (j : ℕ) : 0 ≤ τ j :=
  hτ.zero_eq ▸ hτ.monotone (Nat.zero_le j)

/-- Negative witness: the constant sequence `1` is not an event schedule since $\tau_0 = 1 \ne 0$.
-/
lemma not_isEventSchedule_const_one : ¬ IsEventSchedule (fun _ ↦ (1 : ℝ)) :=
  fun hτ ↦ one_ne_zero hτ.zero_eq

private lemma schedule_truncation_eq {τ : ℕ → ℝ} (hτ : IsEventSchedule τ) {J : ℕ} {T : ℝ}
    (hTJ_lo : τ J ≤ T) {E : Set (ℝ × ℕ)}
    (hslice_lt : ∀ ⦃j : ℕ⦄, j < J → hybridTimeSlice E j = Set.Icc (τ j) (τ (j + 1)))
    (hslice_eq : hybridTimeSlice E J ∩ Set.Icc 0 T = Set.Icc (τ J) T) :
    ∃ σ : ℕ → ℝ, σ 0 = 0 ∧ σ (J + 1) = T ∧ (∀ j ≤ J, σ j ≤ σ (j + 1)) ∧
      E ∩ (Set.Icc 0 T ×ˢ Set.Iic J) = ⋃ j ≤ J, Set.Icc (σ j) (σ (j + 1)) ×ˢ {j} := by
  refine ⟨fun j ↦ if j ≤ J then τ j else T, by simp [hτ.zero_eq], by simp, ?_, ?_⟩
  · intro j hj
    rcases lt_or_eq_of_le hj with hlt | rfl
    · have hsucc : j + 1 ≤ J := hlt
      simp only [hj, hsucc, ↓reduceIte]
      exact hτ.monotone (Nat.le_succ j)
    · simpa using hTJ_lo
  · ext ⟨t, j⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, Set.mem_Iic, Set.mem_iUnion,
      Set.mem_singleton_iff, exists_prop]
    constructor
    · rintro ⟨hp, ⟨ht0, htT⟩, hjJ⟩
      refine ⟨j, hjJ, ?_, rfl⟩
      rcases lt_or_eq_of_le hjJ with hlt | rfl
      · have hsucc : j + 1 ≤ J := hlt
        simp only [hjJ, hsucc, ↓reduceIte]
        have ht : t ∈ hybridTimeSlice E j := hp; rwa [hslice_lt hlt] at ht
      · have hnot : ¬ j + 1 ≤ j := by omega
        simp only [le_rfl, hnot, ↓reduceIte]
        have ht : t ∈ hybridTimeSlice E j ∩ Set.Icc 0 T := ⟨hp, ht0, htT⟩; rwa [hslice_eq] at ht
    · rintro ⟨i, hiJ, hti, hj_eq⟩
      subst hj_eq
      rcases lt_or_eq_of_le hiJ with hlt | rfl
      · have hsucc : j + 1 ≤ J := hlt
        simp only [hiJ, hsucc, ↓reduceIte] at hti
        have htE : t ∈ hybridTimeSlice E j := by rwa [hslice_lt hlt]
        exact ⟨htE, ⟨(hτ.nonneg j).trans hti.1,
          hti.2.trans ((hτ.monotone hsucc).trans hTJ_lo)⟩, hiJ⟩
      · have hnot : ¬ j + 1 ≤ j := by omega
        simp only [le_rfl, hnot, ↓reduceIte] at hti
        have ht_inter : t ∈ hybridTimeSlice E j ∩ Set.Icc 0 T := by rwa [hslice_eq]
        exact ⟨ht_inter.1, ht_inter.2, le_rfl⟩

/-- The infinite-jump hybrid time domain $\bigcup_{j \in \mathbb{N}} [\tau_j, \tau_{j+1}] \times
\{j\}$ generated by an event schedule $\tau : \mathbb{N} \to \mathbb{R}$. -/
@[expose] def eventTimeDomain (τ : ℕ → ℝ) : Set (ℝ × ℕ) :=
  {p : ℝ × ℕ | τ p.2 ≤ p.1 ∧ p.1 ≤ τ (p.2 + 1)}

@[simp, grind =] lemma mem_eventTimeDomain_iff {τ : ℕ → ℝ} {p : ℝ × ℕ} :
    p ∈ eventTimeDomain τ ↔ τ p.2 ≤ p.1 ∧ p.1 ≤ τ (p.2 + 1) := Iff.rfl

@[simp] lemma hybridTimeSlice_eventTimeDomain (τ : ℕ → ℝ) (j : ℕ) :
    hybridTimeSlice (eventTimeDomain τ) j = Set.Icc (τ j) (τ (j + 1)) := rfl

/-- For any event schedule $\tau$, $(0, 0)$ belongs to `eventTimeDomain τ`. -/
lemma IsEventSchedule.zero_mem_eventTimeDomain {τ : ℕ → ℝ} (hτ : IsEventSchedule τ) :
    (0, 0) ∈ eventTimeDomain τ := ⟨hτ.zero_eq.le, hτ.nonneg 1⟩

/-- Every event schedule $\tau$ generates a hybrid time domain `eventTimeDomain τ`. -/
lemma IsEventSchedule.isHybridTimeDomain_eventTimeDomain {τ : ℕ → ℝ} (hτ : IsEventSchedule τ) :
    IsHybridTimeDomain (eventTimeDomain τ) := by
  refine ⟨fun p hp ↦ (hτ.nonneg p.2).trans hp.1,
    fun p q hp hq hpq ↦ hp.2.trans ((hτ.monotone hpq).trans hq.1), fun T J hTJ ↦ ?_⟩
  refine schedule_truncation_eq hτ hTJ.1 (fun _ _ ↦ rfl) ?_
  ext t
  simp only [hybridTimeSlice_eventTimeDomain, Set.mem_inter_iff, Set.mem_Icc]
  exact ⟨fun h ↦ ⟨h.1.1, h.2.2⟩,
    fun h ↦ ⟨⟨h.1, h.2.trans hTJ.2⟩, (hτ.nonneg J).trans h.1, h.2⟩⟩

/-- Every event schedule $\tau$ generates a complete hybrid time domain `eventTimeDomain τ`. -/
lemma IsEventSchedule.isCompleteHybridTimeDomain_eventTimeDomain {τ : ℕ → ℝ}
    (hτ : IsEventSchedule τ) : IsCompleteHybridTimeDomain (eventTimeDomain τ) :=
  ⟨hτ.isHybridTimeDomain_eventTimeDomain,
    Or.inr fun J ↦ ⟨τ J, le_rfl, hτ.monotone (Nat.le_succ J)⟩⟩

/-- The hybrid time domain $\bigl(\bigcup_{j < J} [\tau_j, \tau_{j+1}] \times \{j\}\bigr) \cup
([\tau_J, \infty) \times \{J\})$ with finitely many jumps followed by an unbounded terminal flow. -/
@[expose] def unboundedFlowTimeDomain (τ : ℕ → ℝ) (J : ℕ) : Set (ℝ × ℕ) :=
  (⋃ j < J, Set.Icc (τ j) (τ (j + 1)) ×ˢ {j}) ∪ Set.Ici (τ J) ×ˢ {J}

@[simp, grind =] lemma mem_unboundedFlowTimeDomain_iff {τ : ℕ → ℝ} {J : ℕ} {p : ℝ × ℕ} :
    p ∈ unboundedFlowTimeDomain τ J ↔
      (p.2 < J ∧ τ p.2 ≤ p.1 ∧ p.1 ≤ τ (p.2 + 1)) ∨ (p.2 = J ∧ τ J ≤ p.1) := by
  rcases p with ⟨t, j⟩
  simp only [unboundedFlowTimeDomain, Set.mem_union, Set.mem_iUnion, Set.mem_prod, Set.mem_Icc,
    Set.mem_singleton_iff, Set.mem_Ici, exists_prop]
  exact ⟨by rintro (⟨k, hk, htk, rfl⟩ | ⟨htJ, rfl⟩); exacts [Or.inl ⟨hk, htk⟩, Or.inr ⟨rfl, htJ⟩],
    by rintro (⟨hj, htj⟩ | ⟨rfl, htJ⟩); exacts [Or.inl ⟨j, hj, htj, rfl⟩, Or.inr ⟨htJ, rfl⟩]⟩

/-- Prior to the terminal epoch $J$, the $j$-th slice of `unboundedFlowTimeDomain τ J` is
$[\tau_j, \tau_{j+1}]$. -/
lemma hybridTimeSlice_unboundedFlowTimeDomain_of_lt {τ : ℕ → ℝ} {J j : ℕ} (hj : j < J) :
    hybridTimeSlice (unboundedFlowTimeDomain τ J) j = Set.Icc (τ j) (τ (j + 1)) := by
  ext t; simp [hj, hj.ne]

@[simp] lemma hybridTimeSlice_unboundedFlowTimeDomain_self (τ : ℕ → ℝ) (J : ℕ) :
    hybridTimeSlice (unboundedFlowTimeDomain τ J) J = Set.Ici (τ J) := by ext t; simp

/-- Strictly after the terminal epoch $J$, the $j$-th slice of `unboundedFlowTimeDomain τ J` is
empty. -/
lemma hybridTimeSlice_unboundedFlowTimeDomain_of_gt {τ : ℕ → ℝ} {J j : ℕ} (hj : J < j) :
    hybridTimeSlice (unboundedFlowTimeDomain τ J) j = ∅ := by
  ext t; simp [not_lt_of_gt hj, hj.ne']

/-- For any event schedule $\tau$ and terminal jump index $J$, `unboundedFlowTimeDomain τ J` is a
hybrid time domain. -/
lemma IsEventSchedule.isHybridTimeDomain_unboundedFlowTimeDomain {τ : ℕ → ℝ}
    (hτ : IsEventSchedule τ) (J : ℕ) : IsHybridTimeDomain (unboundedFlowTimeDomain τ J) := by
  refine ⟨fun p hp ↦ ?_, fun p q hp hq hpq ↦ ?_, fun T K hTK ↦ ?_⟩
  · rcases mem_unboundedFlowTimeDomain_iff.mp hp with ⟨_, hlo, _⟩ | ⟨_, hlo⟩
    · exact (hτ.nonneg p.2).trans hlo
    · exact (hτ.nonneg J).trans hlo
  · rcases mem_unboundedFlowTimeDomain_iff.mp hp with ⟨hpJ, _, hphi⟩ | ⟨rfl, _⟩
    · rcases mem_unboundedFlowTimeDomain_iff.mp hq with ⟨_, hqlo, _⟩ | ⟨rfl, hqlo⟩
      · exact hphi.trans ((hτ.monotone hpq).trans hqlo)
      · exact hphi.trans ((hτ.monotone hpq).trans hqlo)
    · rcases mem_unboundedFlowTimeDomain_iff.mp hq with ⟨hqJ, _, _⟩ | ⟨hqJ, _⟩ <;> omega
  · rcases mem_unboundedFlowTimeDomain_iff.mp hTK with ⟨hKJ, hlo, hhi⟩ | ⟨hKJ, hlo⟩
    · refine schedule_truncation_eq hτ hlo
        (fun j hj ↦ hybridTimeSlice_unboundedFlowTimeDomain_of_lt (hj.trans hKJ)) ?_
      rw [hybridTimeSlice_unboundedFlowTimeDomain_of_lt hKJ]
      ext t; simp only [Set.mem_inter_iff, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨h.1.1, h.2.2⟩,
        fun h ↦ ⟨⟨h.1, h.2.trans hhi⟩, (hτ.nonneg K).trans h.1, h.2⟩⟩
    · dsimp only at hKJ; subst hKJ
      refine schedule_truncation_eq hτ hlo
        (fun j hj ↦ hybridTimeSlice_unboundedFlowTimeDomain_of_lt hj) ?_
      rw [hybridTimeSlice_unboundedFlowTimeDomain_self]
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, (hτ.nonneg K).trans h.1, h.2⟩⟩

/-- For any event schedule $\tau$ and terminal jump index $J$, `unboundedFlowTimeDomain τ J` is a
complete hybrid time domain. -/
lemma IsEventSchedule.isCompleteHybridTimeDomain_unboundedFlowTimeDomain {τ : ℕ → ℝ}
    (hτ : IsEventSchedule τ) (J : ℕ) :
    IsCompleteHybridTimeDomain (unboundedFlowTimeDomain τ J) :=
  ⟨hτ.isHybridTimeDomain_unboundedFlowTimeDomain J,
    Or.inl fun T _ ↦ ⟨(max T (τ J), J),
      mem_unboundedFlowTimeDomain_iff.mpr (Or.inr ⟨rfl, le_max_right T (τ J)⟩),
      le_max_left T (τ J)⟩⟩

/-- The compact hybrid time domain $\bigl(\bigcup_{j < J} [\tau_j, \tau_{j+1}] \times \{j\}\bigr)
\cup ([\tau_J, T] \times \{J\})$ truncated at terminal jump $J$ and terminal time $T$. -/
@[expose] def compactHybridTimeDomain (τ : ℕ → ℝ) (J : ℕ) (T : ℝ) : Set (ℝ × ℕ) :=
  (⋃ j < J, Set.Icc (τ j) (τ (j + 1)) ×ˢ {j}) ∪ Set.Icc (τ J) T ×ˢ {J}

@[simp, grind =] lemma mem_compactHybridTimeDomain_iff {τ : ℕ → ℝ} {J : ℕ} {T : ℝ} {p : ℝ × ℕ} :
    p ∈ compactHybridTimeDomain τ J T ↔
      (p.2 < J ∧ τ p.2 ≤ p.1 ∧ p.1 ≤ τ (p.2 + 1)) ∨ (p.2 = J ∧ τ J ≤ p.1 ∧ p.1 ≤ T) := by
  rcases p with ⟨t, j⟩
  simp only [compactHybridTimeDomain, Set.mem_union, Set.mem_iUnion, Set.mem_prod, Set.mem_Icc,
    Set.mem_singleton_iff, exists_prop]
  exact ⟨by rintro (⟨k, hk, htk, rfl⟩ | ⟨htJ, rfl⟩); exacts [Or.inl ⟨hk, htk⟩, Or.inr ⟨rfl, htJ⟩],
    by rintro (⟨hj, htj⟩ | ⟨rfl, htJ⟩); exacts [Or.inl ⟨j, hj, htj, rfl⟩, Or.inr ⟨htJ, rfl⟩]⟩

/-- Prior to the terminal epoch $J$, the $j$-th slice of `compactHybridTimeDomain τ J T` is
$[\tau_j, \tau_{j+1}]$. -/
lemma hybridTimeSlice_compactHybridTimeDomain_of_lt {τ : ℕ → ℝ} {J j : ℕ} (T : ℝ) (hj : j < J) :
    hybridTimeSlice (compactHybridTimeDomain τ J T) j = Set.Icc (τ j) (τ (j + 1)) := by
  ext t; simp [hj, hj.ne]

@[simp] lemma hybridTimeSlice_compactHybridTimeDomain_self (τ : ℕ → ℝ) (J : ℕ) (T : ℝ) :
    hybridTimeSlice (compactHybridTimeDomain τ J T) J = Set.Icc (τ J) T := by ext t; simp

/-- Strictly after the terminal epoch $J$, the $j$-th slice of `compactHybridTimeDomain τ J T` is
empty. -/
lemma hybridTimeSlice_compactHybridTimeDomain_of_gt {τ : ℕ → ℝ} {J j : ℕ} (T : ℝ) (hj : J < j) :
    hybridTimeSlice (compactHybridTimeDomain τ J T) j = ∅ := by
  ext t; simp [not_lt_of_gt hj, hj.ne']

/-- Whenever $\tau$ is an event schedule and $\tau_J \le T$, `compactHybridTimeDomain τ J T` is a
hybrid time domain. -/
lemma IsEventSchedule.isHybridTimeDomain_compactHybridTimeDomain {τ : ℕ → ℝ}
    (hτ : IsEventSchedule τ) {J : ℕ} {T : ℝ} (hT : τ J ≤ T) :
    IsHybridTimeDomain (compactHybridTimeDomain τ J T) := by
  have hsub : compactHybridTimeDomain τ J T ⊆ Set.Icc 0 T ×ˢ Set.Iic J := by
    rintro ⟨t, j⟩ hp
    rcases mem_compactHybridTimeDomain_iff.mp hp with ⟨hj, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
    · exact ⟨⟨(hτ.nonneg j).trans hlo, hhi.trans ((hτ.monotone hj).trans hT)⟩,
        Set.mem_Iic.mpr hj.le⟩
    · exact ⟨⟨(hτ.nonneg j).trans hlo, hhi⟩, Set.mem_Iic.mpr le_rfl⟩
  refine ⟨fun p hp ↦ (hsub hp).1.1, fun p q hp hq hpq ↦ ?_, fun S K hSK ↦ ?_⟩
  · rcases mem_compactHybridTimeDomain_iff.mp hp with ⟨_, _, hphi⟩ | ⟨rfl, _⟩
    · rcases mem_compactHybridTimeDomain_iff.mp hq with ⟨_, hqlo, _⟩ | ⟨rfl, hqlo, _⟩
      · exact hphi.trans ((hτ.monotone hpq).trans hqlo)
      · exact hphi.trans ((hτ.monotone hpq).trans hqlo)
    · rcases mem_compactHybridTimeDomain_iff.mp hq with ⟨hqJ, _⟩ | ⟨hqJ, _⟩ <;> omega
  · rcases mem_compactHybridTimeDomain_iff.mp hSK with ⟨hKJ, hlo, hhi⟩ | ⟨hKJ, hlo, hhi⟩
    · refine schedule_truncation_eq hτ hlo
        (fun j hj ↦ hybridTimeSlice_compactHybridTimeDomain_of_lt T (hj.trans hKJ)) ?_
      rw [hybridTimeSlice_compactHybridTimeDomain_of_lt T hKJ]
      ext t; simp only [Set.mem_inter_iff, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨h.1.1, h.2.2⟩,
        fun h ↦ ⟨⟨h.1, h.2.trans hhi⟩, (hτ.nonneg K).trans h.1, h.2⟩⟩
    · dsimp only at hKJ; subst hKJ
      refine schedule_truncation_eq hτ hlo
        (fun j hj ↦ hybridTimeSlice_compactHybridTimeDomain_of_lt T hj) ?_
      rw [hybridTimeSlice_compactHybridTimeDomain_self]
      ext t; simp only [Set.mem_inter_iff, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨h.1.1, h.2.2⟩,
        fun h ↦ ⟨⟨h.1, h.2.trans hhi⟩, (hτ.nonneg K).trans h.1, h.2⟩⟩

/-- No compact hybrid time domain `compactHybridTimeDomain τ J T` (with $\tau_J \le T$) is
complete, as both continuous time and jump index are bounded above. -/
lemma not_isCompleteHybridTimeDomain_compactHybridTimeDomain {τ : ℕ → ℝ} (hτ : IsEventSchedule τ)
    {J : ℕ} {T : ℝ} (hT : τ J ≤ T) :
    ¬ IsCompleteHybridTimeDomain (compactHybridTimeDomain τ J T) := by
  intro hcomp
  rcases hcomp.2 with htime | hjump
  · obtain ⟨⟨t, j⟩, hp, ht_ge⟩ := htime (T + 1) (by linarith [hτ.nonneg J])
    rcases mem_compactHybridTimeDomain_iff.mp hp with ⟨hj, _, hhi⟩ | ⟨_, _, hhi⟩
    · linarith [hhi.trans ((hτ.monotone hj).trans hT)]
    · linarith
  · obtain ⟨t, hp⟩ := hjump (J + 1)
    rcases mem_compactHybridTimeDomain_iff.mp hp with ⟨hj, _⟩ | ⟨hj, _⟩ <;> omega

end EventSchedule

/-! ### Zeno schedules, uniform dwell time, and average dwell time -/

section ZenoAndDwellTime

/-- An event schedule $\tau : \mathbb{N} \to \mathbb{R}$ is *Zeno* if its range of jump instants is
bounded above in $\mathbb{R}$. -/
@[expose] def IsZenoSchedule (τ : ℕ → ℝ) : Prop := IsEventSchedule τ ∧ BddAbove (Set.range τ)

@[grind =] lemma isZenoSchedule_iff {τ : ℕ → ℝ} :
    IsZenoSchedule τ ↔ IsEventSchedule τ ∧ BddAbove (Set.range τ) := Iff.rfl

/-- Every Zeno schedule is an event schedule. -/
lemma IsZenoSchedule.isEventSchedule {τ : ℕ → ℝ} (hτ : IsZenoSchedule τ) : IsEventSchedule τ :=
  hτ.1

/-- The range of a Zeno schedule is bounded above in $\mathbb{R}$. -/
lemma IsZenoSchedule.bddAbove {τ : ℕ → ℝ} (hτ : IsZenoSchedule τ) : BddAbove (Set.range τ) := hτ.2

/-- The Zeno accumulation time $\tau_\infty = \sup_{j \in \mathbb{N}} \tau_j$ of a sequence
$\tau : \mathbb{N} \to \mathbb{R}$ (guarded by `IsZenoSchedule τ`). -/
@[expose] noncomputable def zenoTime (τ : ℕ → ℝ) : ℝ := ⨆ j : ℕ, τ j

/-- Every Zeno schedule converges as $j \to \infty$ to its finite Zeno time `zenoTime τ`. -/
lemma IsZenoSchedule.tendsto_zenoTime {τ : ℕ → ℝ} (hτ : IsZenoSchedule τ) :
    Filter.Tendsto τ Filter.atTop (nhds (zenoTime τ)) :=
  tendsto_atTop_ciSup hτ.isEventSchedule.monotone hτ.bddAbove

/-- Every jump time $\tau_j$ of a Zeno schedule is bounded above by `zenoTime τ`. -/
lemma IsZenoSchedule.le_zenoTime {τ : ℕ → ℝ} (hτ : IsZenoSchedule τ) (j : ℕ) :
    τ j ≤ zenoTime τ := le_ciSup hτ.bddAbove j

/-- The Zeno accumulation time of a Zeno schedule is nonnegative. -/
lemma IsZenoSchedule.zenoTime_nonneg {τ : ℕ → ℝ} (hτ : IsZenoSchedule τ) : 0 ≤ zenoTime τ :=
  hτ.isEventSchedule.zero_eq ▸ hτ.le_zenoTime 0

/-- For a Zeno schedule $\tau$, `zenoTime τ ≤ B` holds iff $\tau_j \le B$ for every $j \in
\mathbb{N}$. -/
lemma IsZenoSchedule.zenoTime_le_iff {τ : ℕ → ℝ} (hτ : IsZenoSchedule τ) {B : ℝ} :
    zenoTime τ ≤ B ↔ ∀ j : ℕ, τ j ≤ B :=
  ⟨fun hB j ↦ (hτ.le_zenoTime j).trans hB, ciSup_le⟩

/-- Sharp Zeno dichotomy: an event schedule $\tau$ is Zeno if and only if $\tau_j$ does not diverge
to $+\infty$ as $j \to \infty$. -/
theorem IsEventSchedule.isZenoSchedule_iff_not_tendsto_atTop {τ : ℕ → ℝ} (hτ : IsEventSchedule τ) :
    IsZenoSchedule τ ↔ ¬ Filter.Tendsto τ Filter.atTop Filter.atTop := by
  rw [isZenoSchedule_iff, hτ.monotone.tendsto_atTop_atTop_iff]
  constructor
  · rintro ⟨_, M, hM⟩ hdiv
    obtain ⟨j, hj⟩ := hdiv (M + 1)
    linarith [hM (Set.mem_range_self j)]
  · intro hnot
    push Not at hnot
    rcases hnot with ⟨M, hM⟩
    exact ⟨hτ, M, by rintro _ ⟨j, rfl⟩; exact (hM j).le⟩

/-- An event schedule $\tau$ diverges to $+\infty$ as $j \to \infty$ if and only if it is not Zeno.
-/
theorem IsEventSchedule.tendsto_atTop_iff_not_isZenoSchedule {τ : ℕ → ℝ} (hτ : IsEventSchedule τ) :
    Filter.Tendsto τ Filter.atTop Filter.atTop ↔ ¬ IsZenoSchedule τ := by
  rw [hτ.isZenoSchedule_iff_not_tendsto_atTop, not_not]

/-- The geometric event schedule $\tau_j = \sum_{k=0}^{j-1} r^k$, exhibiting Zeno accumulation at
$(1 - r)^{-1}$ when $0 \le r < 1$. -/
@[expose] noncomputable def geomZenoSchedule (r : ℝ) (j : ℕ) : ℝ := ∑ k ∈ Finset.range j, r ^ k

@[simp] lemma geomZenoSchedule_zero (r : ℝ) : geomZenoSchedule r 0 = 0 := by
  simp [geomZenoSchedule]

/-- One-step recurrence $\tau_{j+1} = \tau_j + r^j$ for `geomZenoSchedule`. -/
lemma geomZenoSchedule_succ (r : ℝ) (j : ℕ) :
    geomZenoSchedule r (j + 1) = geomZenoSchedule r j + r ^ j := Finset.sum_range_succ _ j

/-- Closed-form geometric sum formula for `geomZenoSchedule r j` when $r \ne 1$. -/
lemma geomZenoSchedule_eq_div {r : ℝ} (hr : r ≠ 1) (j : ℕ) :
    geomZenoSchedule r j = (r ^ j - 1) / (r - 1) := geom_sum_eq hr j

/-- For every $r \ge 0$, `geomZenoSchedule r` is an event schedule. -/
lemma isEventSchedule_geomZenoSchedule {r : ℝ} (hr0 : 0 ≤ r) :
    IsEventSchedule (geomZenoSchedule r) := by
  refine ⟨geomZenoSchedule_zero r, monotone_nat_of_le_succ fun j ↦ ?_⟩
  rw [geomZenoSchedule_succ]
  exact le_add_of_nonneg_right (pow_nonneg hr0 j)

/-- For $0 \le r < 1$, `geomZenoSchedule r` is a Zeno schedule. -/
lemma isZenoSchedule_geomZenoSchedule {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsZenoSchedule (geomZenoSchedule r) := by
  refine ⟨isEventSchedule_geomZenoSchedule hr0, (1 - r)⁻¹, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact sum_le_hasSum (Finset.range j) (fun k _ ↦ pow_nonneg hr0 k)
    (hasSum_geometric_of_lt_one hr0 hr1)

/-- For $0 \le r < 1$, the Zeno accumulation time of `geomZenoSchedule r` equals $(1 - r)^{-1}$. -/
lemma zenoTime_geomZenoSchedule {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    zenoTime (geomZenoSchedule r) = (1 - r)⁻¹ :=
  tendsto_nhds_unique (isZenoSchedule_geomZenoSchedule hr0 hr1).tendsto_zenoTime
    (hasSum_geometric_of_lt_one hr0 hr1).tendsto_sum_nat

/-- An event schedule $\tau$ has *uniform dwell time* $\tau_d > 0$ if $\tau_{j+1} - \tau_j \ge
\tau_d$ for every $j \in \mathbb{N}$. -/
@[expose] def HasDwellTime (τ : ℕ → ℝ) (τ_d : ℝ) : Prop :=
  IsEventSchedule τ ∧ 0 < τ_d ∧ ∀ j : ℕ, τ_d ≤ τ (j + 1) - τ j

@[grind =] lemma hasDwellTime_iff {τ : ℕ → ℝ} {τ_d : ℝ} :
    HasDwellTime τ τ_d ↔ IsEventSchedule τ ∧ 0 < τ_d ∧ ∀ j : ℕ, τ_d ≤ τ (j + 1) - τ j := Iff.rfl

/-- Every schedule with uniform dwell time is an event schedule. -/
lemma HasDwellTime.isEventSchedule {τ : ℕ → ℝ} {τ_d : ℝ} (h : HasDwellTime τ τ_d) :
    IsEventSchedule τ := h.1

/-- The uniform dwell-time constant $\tau_d$ is strictly positive. -/
lemma HasDwellTime.pos {τ : ℕ → ℝ} {τ_d : ℝ} (h : HasDwellTime τ τ_d) : 0 < τ_d := h.2.1

/-- Every inter-event duration satisfies $\tau_{j+1} - \tau_j \ge \tau_d$. -/
lemma HasDwellTime.step_ge {τ : ℕ → ℝ} {τ_d : ℝ} (h : HasDwellTime τ τ_d) (j : ℕ) :
    τ_d ≤ τ (j + 1) - τ j := h.2.2 j

/-- Telescoping lower bound $(j - i) \tau_d \le \tau_j - \tau_i$ for $i \le j$ under uniform dwell
time $\tau_d$. -/
lemma HasDwellTime.mul_le_sub {τ : ℕ → ℝ} {τ_d : ℝ} (h : HasDwellTime τ τ_d)
    {i j : ℕ} (hij : i ≤ j) : ((j - i : ℕ) : ℝ) * τ_d ≤ τ j - τ i := by
  induction j with
  | zero => obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij; simp
  | succ k ih =>
    rcases Nat.of_le_succ hij with hik | rfl
    · rw [show (k + 1 - i : ℕ) = (k - i) + 1 by omega]
      push_cast; linarith [ih hik, h.step_ge k]
    · simp

/-- Linear growth lower bound $j \tau_d \le \tau_j$ under uniform dwell time $\tau_d$. -/
lemma HasDwellTime.mul_le_apply {τ : ℕ → ℝ} {τ_d : ℝ} (h : HasDwellTime τ τ_d) (j : ℕ) :
    (j : ℝ) * τ_d ≤ τ j := by simpa [h.isEventSchedule.zero_eq] using h.mul_le_sub (Nat.zero_le j)

/-- Every schedule with uniform dwell time diverges to $+\infty$. -/
lemma HasDwellTime.tendsto_atTop {τ : ℕ → ℝ} {τ_d : ℝ} (h : HasDwellTime τ τ_d) :
    Filter.Tendsto τ Filter.atTop Filter.atTop := by
  rw [h.isEventSchedule.monotone.tendsto_atTop_atTop_iff]
  intro b
  obtain ⟨j, hj⟩ := exists_nat_ge (b / τ_d)
  exact ⟨j, ((div_le_iff₀ h.pos).mp hj).trans (h.mul_le_apply j)⟩

/-- Uniform dwell time precludes Zeno behavior. -/
lemma HasDwellTime.not_isZenoSchedule {τ : ℕ → ℝ} {τ_d : ℝ} (h : HasDwellTime τ τ_d) :
    ¬ IsZenoSchedule τ := by
  rw [h.isEventSchedule.isZenoSchedule_iff_not_tendsto_atTop, not_not]; exact h.tendsto_atTop

/-- Hespanha–Morse *average dwell time*: an event schedule $\tau$ has average dwell time
$\tau_a > 0$ and chatter bound $N_0 \ge 0$ if $j - i \le N_0 + (\tau_j - \tau_i) / \tau_a$ for all
$i \le j$ in $\mathbb{N}$. -/
@[expose] def HasAverageDwellTime (τ : ℕ → ℝ) (τ_a N₀ : ℝ) : Prop :=
  IsEventSchedule τ ∧ 0 < τ_a ∧ 0 ≤ N₀ ∧
    ∀ ⦃i j : ℕ⦄, i ≤ j → ((j - i : ℕ) : ℝ) ≤ N₀ + (τ j - τ i) / τ_a

@[grind =] lemma hasAverageDwellTime_iff {τ : ℕ → ℝ} {τ_a N₀ : ℝ} :
    HasAverageDwellTime τ τ_a N₀ ↔
      IsEventSchedule τ ∧ 0 < τ_a ∧ 0 ≤ N₀ ∧
        ∀ ⦃i j : ℕ⦄, i ≤ j → ((j - i : ℕ) : ℝ) ≤ N₀ + (τ j - τ i) / τ_a := Iff.rfl

/-- Every schedule with average dwell time is an event schedule. -/
lemma HasAverageDwellTime.isEventSchedule {τ : ℕ → ℝ} {τ_a N₀ : ℝ}
    (h : HasAverageDwellTime τ τ_a N₀) : IsEventSchedule τ := h.1

/-- The average dwell-time constant $\tau_a$ is strictly positive. -/
lemma HasAverageDwellTime.pos {τ : ℕ → ℝ} {τ_a N₀ : ℝ}
    (h : HasAverageDwellTime τ τ_a N₀) : 0 < τ_a := h.2.1

/-- The chatter bound $N_0$ is nonnegative. -/
lemma HasAverageDwellTime.chatter_nonneg {τ : ℕ → ℝ} {τ_a N₀ : ℝ}
    (h : HasAverageDwellTime τ τ_a N₀) : 0 ≤ N₀ := h.2.2.1

/-- Discrete jump-difference bound $j - i \le N_0 + (\tau_j - \tau_i) / \tau_a$ for $i \le j$. -/
lemma HasAverageDwellTime.sub_le {τ : ℕ → ℝ} {τ_a N₀ : ℝ}
    (h : HasAverageDwellTime τ τ_a N₀) {i j : ℕ} (hij : i ≤ j) :
    ((j - i : ℕ) : ℝ) ≤ N₀ + (τ j - τ i) / τ_a := h.2.2.2 hij

/-- Uniform dwell time $\tau_d$ implies average dwell time $\tau_a = \tau_d$ with $N_0 = 0$. -/
lemma HasDwellTime.hasAverageDwellTime_zero {τ : ℕ → ℝ} {τ_d : ℝ} (h : HasDwellTime τ τ_d) :
    HasAverageDwellTime τ τ_d 0 := by
  refine ⟨h.isEventSchedule, h.pos, le_rfl, fun i j hij ↦ ?_⟩
  rw [zero_add, le_div_iff₀ h.pos]; exact h.mul_le_sub hij

/-- Monotonicity of `HasAverageDwellTime` in the chatter bound $N_0 \le N_1$. -/
lemma HasAverageDwellTime.mono_chatter {τ : ℕ → ℝ} {τ_a N₀ N₁ : ℝ}
    (h : HasAverageDwellTime τ τ_a N₀) (hN : N₀ ≤ N₁) : HasAverageDwellTime τ τ_a N₁ :=
  ⟨h.isEventSchedule, h.pos, h.chatter_nonneg.trans hN,
    fun _ _ hij ↦ (h.sub_le hij).trans (by linarith)⟩

/-- At any $(t, j) \in \mathrm{eventTimeDomain}(\tau)$, average dwell time yields
$j \le N_0 + t / \tau_a$. -/
lemma HasAverageDwellTime.cast_le_of_mem_eventTimeDomain {τ : ℕ → ℝ} {τ_a N₀ : ℝ}
    (h : HasAverageDwellTime τ τ_a N₀) {t : ℝ} {j : ℕ} (hp : (t, j) ∈ eventTimeDomain τ) :
    (j : ℝ) ≤ N₀ + t / τ_a := by
  have h0 : (j : ℝ) ≤ N₀ + τ j / τ_a := by
    simpa [h.isEventSchedule.zero_eq] using h.sub_le (Nat.zero_le j)
  exact h0.trans (add_le_add_right (div_le_div_of_nonneg_right hp.1 h.pos.le) N₀)

/-- Every schedule with average dwell time diverges to $+\infty$. -/
lemma HasAverageDwellTime.tendsto_atTop {τ : ℕ → ℝ} {τ_a N₀ : ℝ}
    (h : HasAverageDwellTime τ τ_a N₀) : Filter.Tendsto τ Filter.atTop Filter.atTop := by
  rw [h.isEventSchedule.monotone.tendsto_atTop_atTop_iff]
  intro b
  obtain ⟨j, hj⟩ := exists_nat_ge (N₀ + b / τ_a)
  have h0 : (j : ℝ) ≤ N₀ + τ j / τ_a := by
    simpa [h.isEventSchedule.zero_eq] using h.sub_le (Nat.zero_le j)
  exact ⟨j, (div_le_div_iff_of_pos_right h.pos).mp (by linarith)⟩

/-- Average dwell time precludes Zeno behavior. -/
lemma HasAverageDwellTime.not_isZenoSchedule {τ : ℕ → ℝ} {τ_a N₀ : ℝ}
    (h : HasAverageDwellTime τ τ_a N₀) : ¬ IsZenoSchedule τ := by
  rw [h.isEventSchedule.isZenoSchedule_iff_not_tendsto_atTop, not_not]; exact h.tendsto_atTop

/-- The active discrete jump epoch $\min \{k \in \mathbb{N} \mid t < \tau_{k+1}\}$ at continuous
time $t \in \mathbb{R}$ for $\tau : \mathbb{N} \to \mathbb{R}$ (defaulting to $0$ if none exists).
-/
@[expose] noncomputable def activeEpoch (τ : ℕ → ℝ) (t : ℝ) : ℕ := by
  classical exact if h : ∃ k : ℕ, t < τ (k + 1) then Nat.find h else 0

/-- The number of discrete jumps `activeEpoch τ t - activeEpoch τ s` elapsed between $s$ and $t$. -/
@[expose] noncomputable def jumpCountOn (τ : ℕ → ℝ) (s t : ℝ) : ℕ :=
  activeEpoch τ t - activeEpoch τ s

private lemma exists_lt_tau_succ_of_tendsto_atTop {τ : ℕ → ℝ}
    (hdiv : Filter.Tendsto τ Filter.atTop Filter.atTop) (t : ℝ) : ∃ k : ℕ, t < τ (k + 1) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hdiv.eventually_gt_atTop t)
  exact ⟨N, hN (N + 1) (Nat.le_succ N)⟩

/-- For any divergent event schedule $\tau$ and $t \ge 0$, $\tau_{\mathrm{activeEpoch}(\tau, t)}
\le t$. -/
lemma tau_activeEpoch_le {τ : ℕ → ℝ} (hτ : IsEventSchedule τ)
    (hdiv : Filter.Tendsto τ Filter.atTop Filter.atTop) {t : ℝ} (ht : 0 ≤ t) :
    τ (activeEpoch τ t) ≤ t := by
  classical
  have hex : ∃ k : ℕ, t < τ (k + 1) := exists_lt_tau_succ_of_tendsto_atTop hdiv t
  have heq : activeEpoch τ t = Nat.find hex := by simp [activeEpoch, hex]
  rw [heq]
  cases hfind : Nat.find hex with
  | zero => exact hτ.zero_eq.trans_le ht
  | succ m => exact not_lt.mp (Nat.find_min hex (hfind ▸ Nat.lt_succ_self m))

/-- For any divergent event schedule $\tau$ and $t \in \mathbb{R}$,
$t < \tau_{\mathrm{activeEpoch}(\tau, t) + 1}$. -/
lemma lt_tau_activeEpoch_succ {τ : ℕ → ℝ} (hτ : IsEventSchedule τ)
    (hdiv : Filter.Tendsto τ Filter.atTop Filter.atTop) (t : ℝ) :
    t < τ (activeEpoch τ t + 1) := by
  classical
  have hex : ∃ k : ℕ, t < τ (k + 1) := exists_lt_tau_succ_of_tendsto_atTop hdiv t
  have heq : activeEpoch τ t = Nat.find hex := by simp [activeEpoch, hex]
  rw [heq]; exact (Nat.find_spec hex).trans_le (hτ.monotone le_rfl)

/-- For any divergent event schedule $\tau$ and $t \ge 0$, $(t, \mathrm{activeEpoch}(\tau, t))$
belongs to `eventTimeDomain τ`. -/
lemma mem_eventTimeDomain_activeEpoch {τ : ℕ → ℝ} (hτ : IsEventSchedule τ)
    (hdiv : Filter.Tendsto τ Filter.atTop Filter.atTop) {t : ℝ} (ht : 0 ≤ t) :
    (t, activeEpoch τ t) ∈ eventTimeDomain τ :=
  ⟨tau_activeEpoch_le hτ hdiv ht, (lt_tau_activeEpoch_succ hτ hdiv t).le⟩

/-- For any divergent event schedule $\tau$, `activeEpoch τ` is monotone on $\mathbb{R}$. -/
lemma activeEpoch_mono {τ : ℕ → ℝ} (hτ : IsEventSchedule τ)
    (hdiv : Filter.Tendsto τ Filter.atTop Filter.atTop) {s t : ℝ} (hst : s ≤ t) :
    activeEpoch τ s ≤ activeEpoch τ t := by
  classical
  have hexs : ∃ k : ℕ, s < τ (k + 1) := exists_lt_tau_succ_of_tendsto_atTop hdiv s
  have hext : ∃ k : ℕ, t < τ (k + 1) := exists_lt_tau_succ_of_tendsto_atTop hdiv t
  have hs_eq : activeEpoch τ s = Nat.find hexs := by simp [activeEpoch, hexs]
  have ht_eq : activeEpoch τ t = Nat.find hext := by simp [activeEpoch, hext]
  rw [hs_eq, ht_eq]
  exact Nat.find_min' hexs ((hst.trans_lt (Nat.find_spec hext)).trans_le (hτ.monotone le_rfl))

/-- Continuous-time interval jump-count bound under average dwell time $(\tau_a, N_0)$: for all
$0 \le s \le t$, `jumpCountOn τ s t ≤ (N₀ + 1) + (t - s) / τ_a`. -/
theorem HasAverageDwellTime.jumpCountOn_le {τ : ℕ → ℝ} {τ_a N₀ : ℝ}
    (h : HasAverageDwellTime τ τ_a N₀) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (jumpCountOn τ s t : ℝ) ≤ (N₀ + 1) + (t - s) / τ_a := by
  have hdiv := h.tendsto_atTop
  have htau_t : τ (activeEpoch τ t) ≤ t := tau_activeEpoch_le h.isEventSchedule hdiv (hs.trans hst)
  have hmono : activeEpoch τ s ≤ activeEpoch τ t := activeEpoch_mono h.isEventSchedule hdiv hst
  rcases eq_or_lt_of_le hmono with heq | hlt
  · simp only [jumpCountOn, heq, tsub_self, Nat.cast_zero]
    linarith [div_nonneg (sub_nonneg.mpr hst) h.pos.le, h.chatter_nonneg]
  · have hsucc : activeEpoch τ s + 1 ≤ activeEpoch τ t := hlt
    have hsub_eq : (jumpCountOn τ s t : ℝ) =
        ((activeEpoch τ t - (activeEpoch τ s + 1) : ℕ) : ℝ) + 1 := by
      rw [jumpCountOn, show activeEpoch τ t - activeEpoch τ s =
        (activeEpoch τ t - (activeEpoch τ s + 1)) + 1 by omega]
      push_cast; rfl
    have htau_s : s ≤ τ (activeEpoch τ s + 1) :=
      (lt_tau_activeEpoch_succ h.isEventSchedule hdiv s).le
    have hdiff : (τ (activeEpoch τ t) - τ (activeEpoch τ s + 1)) / τ_a ≤ (t - s) / τ_a :=
      div_le_div_of_nonneg_right (by linarith) h.pos.le
    linarith [h.sub_le hsucc]

/-- Bursty event schedule with an instantaneous initial double jump $\tau_0 = \tau_1 = 0$ followed
by uniform spacing $\tau_{j+1} = j \tau_a$, separating average dwell time from uniform dwell time.
-/
@[expose] def burstySchedule (τ_a : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => j * τ_a

@[simp, grind =] lemma burstySchedule_zero (τ_a : ℝ) : burstySchedule τ_a 0 = 0 := rfl

@[simp, grind =]
lemma burstySchedule_succ (τ_a : ℝ) (j : ℕ) : burstySchedule τ_a (j + 1) = j * τ_a := rfl

/-- For every $\tau_a \ge 0$, `burstySchedule τ_a` is an event schedule. -/
lemma isEventSchedule_burstySchedule {τ_a : ℝ} (hτ : 0 ≤ τ_a) :
    IsEventSchedule (burstySchedule τ_a) := by
  refine ⟨rfl, monotone_nat_of_le_succ fun j ↦ ?_⟩
  cases j with
  | zero => simp
  | succ k => simp only [burstySchedule_succ]; push_cast; linarith

/-- For every $\tau_a > 0$, `burstySchedule τ_a` satisfies average dwell time $\tau_a$ with chatter
bound $N_0 = 1$. -/
lemma hasAverageDwellTime_burstySchedule {τ_a : ℝ} (hτ : 0 < τ_a) :
    HasAverageDwellTime (burstySchedule τ_a) τ_a 1 := by
  refine ⟨isEventSchedule_burstySchedule hτ.le, hτ, zero_le_one, fun i j hij ↦ ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le i |>.trans_lt hlt))
    cases i with
    | zero =>
      simp only [Nat.sub_zero, burstySchedule_succ, burstySchedule_zero, sub_zero]
      push_cast; rw [mul_div_cancel_right₀ _ hτ.ne']; linarith
    | succ m =>
      have hmk : m ≤ k := Nat.le_of_succ_le_succ hlt.le
      rw [Nat.succ_sub_succ_eq_sub, Nat.cast_sub hmk, burstySchedule_succ, burstySchedule_succ]
      have hdiv : ((k : ℝ) * τ_a - (m : ℝ) * τ_a) / τ_a = (k : ℝ) - (m : ℝ) := by
        rw [← sub_mul, mul_div_cancel_right₀ _ hτ.ne']
      linarith

/-- `burstySchedule τ_a` fails `HasDwellTime` for every $\tau_d \in \mathbb{R}$ because
$\tau_1 - \tau_0 = 0$. -/
lemma not_hasDwellTime_burstySchedule (τ_a τ_d : ℝ) :
    ¬ HasDwellTime (burstySchedule τ_a) τ_d := by
  intro h; have h0 := h.step_ge 0; simp at h0; linarith [h.pos]

end ZenoAndDwellTime

end PaperLib.Dynamics
