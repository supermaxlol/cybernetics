/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.GrandUnified
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Infinite-Horizon Stochastic Survival against Reactive Open-World Environments

Closes the infinite-time probability gap: previous modules (`Forever`, `IntegratedGrow`,
`OpenWorldUnified`, `CompositeNoisy`, `AdaptiveForever`, `GrandUnified`) bounded failure
probability over each finite prefix of `N` changes without constructing a probability measure on
infinite trajectories `ℕ → Ω` or taking the `N → ∞` limit.

This file constructs the genuine **Ionescu–Tulcea** infinite-trajectory probability measure
`trajLaw P : Measure (ℕ → Ω)` (`ProbabilityTheory.Kernel.trajMeasure`) for arbitrary
history-dependent (hence agent-state- and action-reactive) transition laws `P : List Ω → Ω → ℝ`,
bridges it exactly to finite-horizon backward recursions (`trajLaw_prefix_integral`), and proves
the limiting infinite-horizon survival theorem:

  `∃ π, ∀ E ∈ EnvClass, (trajLaw (epochLaw E) (SurviveForever π)).toReal ≥ 1 - ε`
  `∧ ∀ ω ∈ SurviveForever π, ViableForever π E ω`.

Results:
* **`stepMeas`, `stepKernel`, `trajLaw`**: Ionescu–Tulcea probability measure on `ℕ → Ω` for any
  history-dependent transition kernel `P : List Ω → Ω → ℝ` over a finite alphabet `Ω`.
* **`trajLaw_prefix_integral`**, **`trajLaw_prefix_set`**: exact equality between integrals /
  cylinder probabilities under `trajLaw P` and the finite-horizon backward recursion `evalHist`.
* **`infinite_survival_of_prefix_bound`**: for any probability measure `μ` and any monotone
  sequence of measurable failure events `FailUpTo N` with `(μ (FailUpTo N)).toReal ≤ ε` for all
  `N`, `1 - ε ≤ (μ (⋂ N, (FailUpTo N)ᶜ)).toReal`.
* **`evalHist_epochFail_eq_envBadP`**: exact identification of the conditional failure probability
  of epoch `i` on `ℕ → Ω` with `CompositeNoisy.envBadP`.
* **`infinite_survival_prob`**: for any reactive environment `E` inside the uncountable envelope
  class (`E.μ i ≤ q i`) with unknown post-change types `E.θ₀ i`,
    `1 - ε ≤ (trajLaw (epochLaw E) (SurviveForever π)).toReal`.
* **`exists_policy_forall_env_infinite_survival`**: constructs a single policy `π = (A, Wf)`
  (independent of `E`) such that for **every** reactive environment `E` in the class (every
  history-dependent pre-change law `E.μ i ≤ q i`, every unknown post-change sequence `E.θ₀ i`,
  and every state-reacting arrival adversary `E.adv`), `SurviveForever π` has probability at least
  `1 - ε` under `trajLaw (epochLaw E)` and every trajectory in `SurviveForever π` keeps the full
  open-world agent (error, reserve, growing/interacting/retiring components, belief-inferred hidden
  types) inside `Ko` at every step of every epoch forever.

Statements about the mathematical stochastic-process model only.
-/

namespace OWRV.InfiniteSurvival

open Finset Real MeasureTheory ProbabilityTheory Preorder
  OWRV.AnytimeDetect OWRV.Forever OWRV.OpenWorldUnified OWRV.CompositeNoisy

/-! ### 1. Ionescu–Tulcea infinite-trajectory probability measure for history-dependent laws -/

section TrajectoryLaw

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Single-step discrete probability measure on `Ω` from history-dependent weights `P h`. -/
noncomputable def stepMeas (P : List Ω → Ω → ℝ) (h : List Ω) : Measure Ω :=
  ∑ ω : Ω, ENNReal.ofReal (P h ω) • Measure.dirac ω

omit [DecidableEq Ω] [MeasurableSingletonClass Ω] in
theorem stepMeas_apply_univ {P : List Ω → Ω → ℝ}
    (hP0 : ∀ h ω, 0 ≤ P h ω) (hP1 : ∀ h, ∑ ω, P h ω = 1) (h : List Ω) :
    stepMeas P h Set.univ = 1 := by
  unfold stepMeas
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => hP0 h ω), hP1 h, ENNReal.ofReal_one]

omit [DecidableEq Ω] [MeasurableSingletonClass Ω] in
theorem isProbabilityMeasure_stepMeas {P : List Ω → Ω → ℝ}
    (hP0 : ∀ h ω, 0 ≤ P h ω) (hP1 : ∀ h, ∑ ω, P h ω = 1) (h : List Ω) :
    IsProbabilityMeasure (stepMeas P h) :=
  ⟨stepMeas_apply_univ hP0 hP1 h⟩

omit [DecidableEq Ω] in
theorem integrable_stepMeas (P : List Ω → Ω → ℝ) (h : List Ω) (f : Ω → ℝ) :
    Integrable f (stepMeas P h) := by
  unfold stepMeas
  refine integrable_finsetSum_measure.mpr fun ω _ => ?_
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

omit [DecidableEq Ω] in
theorem integral_stepMeas {P : List Ω → Ω → ℝ}
    (hP0 : ∀ h ω, 0 ≤ P h ω) (h : List Ω) (f : Ω → ℝ) :
    ∫ ω, f ω ∂(stepMeas P h) = ∑ ω, P h ω * f ω := by
  unfold stepMeas
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun ω _ => ?_
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hP0 h ω)]
  · intro ω _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Reverse-ordered prefix `[ω (n - 1), …, ω 0]` matching `List Ω` history conventions. -/
def prefixList : ℕ → (ℕ → Ω) → List Ω
  | 0, _ => []
  | n + 1, ω => ω n :: prefixList n ω

omit [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem prefixList_length (n : ℕ) (ω : ℕ → Ω) : (prefixList n ω).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixList, ih]

/-- Extract the reverse-ordered history list of length `k ≤ n + 1` from a coordinate prefix
`x : Π _i : Finset.Iic n, Ω`. -/
def histAux {n : ℕ} (x : Π _i : Finset.Iic n, Ω) : ∀ k, k ≤ n + 1 → List Ω
  | 0, _ => []
  | k + 1, hk => x ⟨k, Finset.mem_Iic.mpr (by omega)⟩ :: histAux x k (by omega)

/-- Reverse-ordered history `[x n, …, x 0]` from `x : Π _i : Finset.Iic n, Ω`. -/
def histOf (n : ℕ) (x : Π _i : Finset.Iic n, Ω) : List Ω :=
  histAux x (n + 1) le_rfl

omit [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem histAux_frestrictLe (n : ℕ) (ω : ℕ → Ω) :
    ∀ k (hk : k ≤ n + 1), histAux (frestrictLe n ω) k hk = prefixList k ω := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [histAux, prefixList, frestrictLe_apply, ih (by omega)]

omit [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem histOf_frestrictLe (n : ℕ) (ω : ℕ → Ω) :
    histOf n (frestrictLe n ω) = prefixList (n + 1) ω :=
  histAux_frestrictLe n ω (n + 1) le_rfl

/-- History-dependent Markov kernel from `Π i : Finset.Iic n, Ω` to `Ω`. -/
noncomputable def stepKernel (P : List Ω → Ω → ℝ) (n : ℕ) :
    Kernel (Π _i : Finset.Iic n, Ω) Ω :=
  Kernel.ofFunOfCountable (fun x => stepMeas P (histOf n x))

omit [DecidableEq Ω] in
theorem isMarkovKernel_stepKernel {P : List Ω → Ω → ℝ}
    (hP0 : ∀ h ω, 0 ≤ P h ω) (hP1 : ∀ h, ∑ ω, P h ω = 1) (n : ℕ) :
    IsMarkovKernel (stepKernel P n) :=
  ⟨fun x => isProbabilityMeasure_stepMeas hP0 hP1 (histOf n x)⟩

/-- **Ionescu–Tulcea infinite-trajectory probability measure on `ℕ → Ω`** generated by any
history-dependent transition law `P : List Ω → Ω → ℝ`. -/
noncomputable def trajLaw (P : List Ω → Ω → ℝ)
    (hP0 : ∀ h ω, 0 ≤ P h ω) (hP1 : ∀ h, ∑ ω, P h ω = 1) : Measure (ℕ → Ω) :=
  haveI : ∀ n, IsMarkovKernel (stepKernel P n) := fun n => isMarkovKernel_stepKernel hP0 hP1 n
  Kernel.trajMeasure (stepMeas P []) (stepKernel P)

omit [DecidableEq Ω] in
theorem isProbabilityMeasure_trajLaw {P : List Ω → Ω → ℝ}
    (hP0 : ∀ h ω, 0 ≤ P h ω) (hP1 : ∀ h, ∑ ω, P h ω = 1) :
    IsProbabilityMeasure (trajLaw P hP0 hP1) := by
  have : IsProbabilityMeasure (stepMeas P []) := isProbabilityMeasure_stepMeas hP0 hP1 []
  have : ∀ n, IsMarkovKernel (stepKernel P n) := fun n => isMarkovKernel_stepKernel hP0 hP1 n
  unfold trajLaw
  infer_instance

omit [DecidableEq Ω] in
theorem measurable_prefixList_comp (n : ℕ) (f : List Ω → ℝ) :
    Measurable (fun ω : ℕ → Ω => f (prefixList n ω)) := by
  cases n with
  | zero =>
    simp only [prefixList]
    exact measurable_const
  | succ n =>
    have heq : (fun ω : ℕ → Ω => f (prefixList (n + 1) ω)) =
        (fun x : Π _i : Finset.Iic n, Ω => f (histOf n x)) ∘ frestrictLe n := by
      funext ω; simp [histOf_frestrictLe]
    rw [heq]
    exact (measurable_of_countable _).comp (measurable_frestrictLe n)

theorem integrable_of_finite_domain {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (g : α → ℝ) :
    Integrable g μ := by
  have hbdd : ∃ C : ℝ, ∀ x : α, ‖g x‖ ≤ C := by
    refine ⟨∑ x : α, ‖g x‖, fun x => ?_⟩
    exact Finset.single_le_sum (fun y _ => norm_nonneg (g y)) (Finset.mem_univ x)
  obtain ⟨C, hC⟩ := hbdd
  exact Integrable.of_bound (measurable_of_countable g).aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)

/-- Finite-horizon backward expectation recursion under `P`. -/
def evalHist (P : List Ω → Ω → ℝ) (f : List Ω → ℝ) : ℕ → List Ω → ℝ
  | 0, h => f h
  | n + 1, h => ∑ ω, P h ω * evalHist P f n (ω :: h)

omit [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem evalHist_step (P : List Ω → Ω → ℝ) (f : List Ω → ℝ) :
    ∀ n h, evalHist P (fun h' => ∑ a, P h' a * f (a :: h')) n h = evalHist P f (n + 1) h := by
  intro n
  induction n with
  | zero => intro h; rfl
  | succ n ih =>
    intro h
    simp only [evalHist]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [ih (ω :: h)]
    rfl

omit [DecidableEq Ω] in
theorem trajLaw_map_zero {P : List Ω → Ω → ℝ}
    (hP0 : ∀ h ω, 0 ≤ P h ω) (hP1 : ∀ h, ∑ ω, P h ω = 1) :
    (trajLaw P hP0 hP1).map (fun ω : ℕ → Ω => ω 0) = stepMeas P [] := by
  have : IsProbabilityMeasure (stepMeas P []) := isProbabilityMeasure_stepMeas hP0 hP1 []
  have : ∀ n, IsMarkovKernel (stepKernel P n) := fun n => isMarkovKernel_stepKernel hP0 hP1 n
  let e : (Π _i : Finset.Iic 0, Ω) ≃ᵐ Ω := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => Ω)
  have hcomp : (fun ω : ℕ → Ω => ω 0) = e ∘ frestrictLe 0 := by
    funext ω; rfl
  rw [hcomp, ← Measure.map_map e.measurable (measurable_frestrictLe 0)]
  have h0 : (trajLaw P hP0 hP1).map (frestrictLe 0) = (stepMeas P []).map e.symm := by
    unfold trajLaw Kernel.trajMeasure
    rw [Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self]
    exact Measure.id_comp
  rw [h0, Measure.map_map e.measurable e.symm.measurable]
  simp

/-- **Exact bridge from Ionescu–Tulcea infinite measure to finite-horizon backward recursion:**
for every `n : ℕ` and every function `f : List Ω → ℝ`,
  `∫ ω, f (prefixList n ω) ∂(trajLaw P) = evalHist P f n []`. -/
theorem trajLaw_prefix_integral {P : List Ω → Ω → ℝ}
    (hP0 : ∀ h ω, 0 ≤ P h ω) (hP1 : ∀ h, ∑ ω, P h ω = 1) :
    ∀ (n : ℕ) (f : List Ω → ℝ),
      ∫ ω, f (prefixList n ω) ∂(trajLaw P hP0 hP1) = evalHist P f n [] := by
  have hprob : IsProbabilityMeasure (trajLaw P hP0 hP1) := isProbabilityMeasure_trajLaw hP0 hP1
  have hprob0 : IsProbabilityMeasure (stepMeas P []) := isProbabilityMeasure_stepMeas hP0 hP1 []
  have hmk : ∀ n, IsMarkovKernel (stepKernel P n) := fun n => isMarkovKernel_stepKernel hP0 hP1 n
  intro n
  induction n with
  | zero =>
    intro f
    simp [prefixList, evalHist]
  | succ n ih =>
    cases n with
    | zero =>
      intro f
      have hm := integral_map (μ := trajLaw P hP0 hP1)
        (φ := fun ω : ℕ → Ω => ω 0) (f := fun a : Ω => f [a])
        (measurable_pi_apply 0).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable
      have heq : ∀ ω : ℕ → Ω, f (prefixList 1 ω) = f [ω 0] := fun _ => rfl
      simp_rw [heq]
      rw [← hm, trajLaw_map_zero hP0 hP1, integral_stepMeas hP0 []]
      rfl
    | succ m =>
      intro f
      let G : (Π _i : Finset.Iic m, Ω) × Ω → ℝ := fun p => f (p.2 :: histOf m p.1)
      have hrew : ∀ ω : ℕ → Ω, f (prefixList (m + 2) ω) = G (frestrictLe m ω, ω (m + 1)) := by
        intro ω
        simp only [G, prefixList, histOf_frestrictLe]
      have hmeasPair : Measurable (fun ω : ℕ → Ω => (frestrictLe m ω, ω (m + 1))) :=
        (measurable_frestrictLe m).prodMk (measurable_pi_apply (m + 1))
      have hcompProd : ((trajLaw P hP0 hP1).map (frestrictLe m)) ⊗ₘ (stepKernel P m) =
          (trajLaw P hP0 hP1).map (fun ω : ℕ → Ω => (frestrictLe m ω, ω (m + 1))) :=
        Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      have : IsProbabilityMeasure ((trajLaw P hP0 hP1).map (frestrictLe m)) :=
        ⟨by rw [Measure.map_apply (measurable_frestrictLe m) MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
      have hGint : Integrable G (((trajLaw P hP0 hP1).map (frestrictLe m)) ⊗ₘ (stepKernel P m)) :=
        integrable_of_finite_domain _ G
      simp_rw [hrew]
      rw [← integral_map hmeasPair.aemeasurable (measurable_of_countable G).aestronglyMeasurable,
        ← hcompProd, Measure.integral_compProd hGint]
      have hinner : ∀ x : Π _i : Finset.Iic m, Ω,
          ∫ a, G (x, a) ∂(stepKernel P m x) = ∑ a, P (histOf m x) a * f (a :: histOf m x) := by
        intro x
        exact integral_stepMeas hP0 (histOf m x) (fun a => f (a :: histOf m x))
      simp_rw [hinner]
      rw [integral_map (measurable_frestrictLe m).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
      simp_rw [histOf_frestrictLe]
      rw [ih (fun h' => ∑ a, P h' a * f (a :: h')), evalHist_step]

/-- **Exact cylinder-event probability under `trajLaw P`.** -/
theorem trajLaw_prefix_set {P : List Ω → Ω → ℝ}
    (hP0 : ∀ h ω, 0 ≤ P h ω) (hP1 : ∀ h, ∑ ω, P h ω = 1)
    (n : ℕ) (Bad : List Ω → Prop) [DecidablePred Bad] :
    (trajLaw P hP0 hP1 {ω | Bad (prefixList n ω)}).toReal =
      evalHist P (fun h => if Bad h then 1 else 0) n [] := by
  have hmeas : MeasurableSet {ω : ℕ → Ω | Bad (prefixList n ω)} := by
    have hpre : {ω : ℕ → Ω | Bad (prefixList n ω)} =
        (fun ω => if Bad (prefixList n ω) then (1 : ℝ) else 0) ⁻¹' {1} := by
      ext ω; simp
    rw [hpre]
    exact (measurable_prefixList_comp n (fun h => if Bad h then (1 : ℝ) else 0))
      (measurableSet_singleton 1)
  have hind : (fun ω : ℕ → Ω => if Bad (prefixList n ω) then (1 : ℝ) else 0) =
      Set.indicator {ω : ℕ → Ω | Bad (prefixList n ω)} (fun _ => (1 : ℝ)) := by
    funext ω; by_cases h : Bad (prefixList n ω) <;> simp [h]
  have hint := trajLaw_prefix_integral hP0 hP1 n (fun h => if Bad h then (1 : ℝ) else 0)
  rw [hind, integral_indicator_const _ hmeas, smul_eq_mul, mul_one, Measure.real] at hint
  exact hint

end TrajectoryLaw

/-! ### 2. Limiting infinite-horizon survival theorem from finite-prefix bounds -/

/-- **General infinite-horizon survival theorem (continuity of probability from below):**
if `FailUpTo N` is a monotone increasing sequence of measurable failure events on any probability
space `(α, μ)` with `(μ (FailUpTo N)).toReal ≤ ε` for every `N`, then the limiting infinite-horizon
survival event `⋂ N, (FailUpTo N)ᶜ` has probability at least `1 - ε`. -/
theorem infinite_survival_of_prefix_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {FailUpTo : ℕ → Set α}
    (hmeas : ∀ N, MeasurableSet (FailUpTo N)) (hmono : Monotone FailUpTo)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hbound : ∀ N, (μ (FailUpTo N)).toReal ≤ ε) :
    1 - ε ≤ (μ (⋂ N : ℕ, (FailUpTo N)ᶜ)).toReal := by
  have hle_enn : ∀ N, μ (FailUpTo N) ≤ ENNReal.ofReal ε := fun N => by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (FailUpTo N))]
    exact ENNReal.ofReal_le_ofReal (hbound N)
  have hunion_le : μ (⋃ N : ℕ, FailUpTo N) ≤ ENNReal.ofReal ε := by
    rw [hmono.measure_iUnion]
    exact iSup_le hle_enn
  have hcompl_eq : (⋂ N : ℕ, (FailUpTo N)ᶜ) = (⋃ N : ℕ, FailUpTo N)ᶜ := by
    ext x; simp
  have hm_union : MeasurableSet (⋃ N : ℕ, FailUpTo N) := MeasurableSet.iUnion hmeas
  rw [hcompl_eq, prob_compl_eq_one_sub hm_union]
  have hsub : ENNReal.ofReal (1 - ε) ≤ 1 - μ (⋃ N : ℕ, FailUpTo N) := by
    rw [ENNReal.ofReal_sub 1 hε0, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hunion_le 1
  have hfin : 1 - μ (⋃ N : ℕ, FailUpTo N) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hreal := ENNReal.toReal_mono hfin hsub
  rwa [ENNReal.toReal_ofReal (by linarith)] at hreal

/-! ### 3. Reactive Open-World Epoch Process and `∃ π, ∀ E ∈ ℰ, P_{π, E}(SurviveForever) ≥ 1 - ε` -/

section OpenWorldInfinite

variable {Ω Θ : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype Θ]

/-- Cumulative start step of epoch `i`, where epoch `j` has length `Tf j + Wf j + 1`. -/
def epochStart (Tf Wf : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => epochStart Tf Wf i + (Tf i + Wf i + 1)

/-- Locate `(epoch_idx, offset_in_epoch)` for global step index `t`. -/
def epochPosAux (Tf Wf : ℕ → ℕ) : ℕ → ℕ → ℕ × ℕ
  | i, rem =>
    if h : rem < Tf i + Wf i + 1 then (i, rem)
    else epochPosAux Tf Wf (i + 1) (rem - (Tf i + Wf i + 1))
termination_by _ rem => rem
decreasing_by omega

def epochPos (Tf Wf : ℕ → ℕ) (t : ℕ) : ℕ × ℕ :=
  epochPosAux Tf Wf 0 t

theorem epochPosAux_add (Tf Wf : ℕ → ℕ) :
    ∀ i j k, k < Tf (j + i) + Wf (j + i) + 1 →
      epochPosAux Tf Wf j (epochStart Tf Wf (j + i) - epochStart Tf Wf j + k) = (j + i, k) := by
  intro i
  induction i with
  | zero =>
    intro j k hk
    simp only [Nat.add_zero, Nat.sub_self, Nat.zero_add] at hk ⊢
    rw [epochPosAux]; simp only [hk, ↓reduceDIte]
  | succ i ih =>
    intro j k hk
    have hidx : j + (i + 1) = (j + 1) + i := by omega
    have hmono : ∀ a b, epochStart Tf Wf a ≤ epochStart Tf Wf (a + b) := by
      intro a b
      induction b with
      | zero => simp
      | succ b ihb =>
        rw [← Nat.add_assoc, epochStart]; omega
    have hstep : epochStart Tf Wf (j + (i + 1)) - epochStart Tf Wf j + k =
        (Tf j + Wf j + 1) + (epochStart Tf Wf ((j + 1) + i) - epochStart Tf Wf (j + 1) + k) := by
      rw [hidx]
      have h1 : epochStart Tf Wf (j + 1) = epochStart Tf Wf j + (Tf j + Wf j + 1) := rfl
      have h3 := hmono (j + 1) i
      omega
    have hnot : ¬ ((Tf j + Wf j + 1) + (epochStart Tf Wf ((j + 1) + i) - epochStart Tf Wf (j + 1) + k) <
        Tf j + Wf j + 1) := by omega
    rw [hstep, epochPosAux]; simp only [hnot, ↓reduceDIte]
    have hsub : (Tf j + Wf j + 1) + (epochStart Tf Wf (j + 1 + i) - epochStart Tf Wf (j + 1) + k) -
        (Tf j + Wf j + 1) = epochStart Tf Wf (j + 1 + i) - epochStart Tf Wf (j + 1) + k := by omega
    rw [hsub]
    have hk' : k < Tf ((j + 1) + i) + Wf ((j + 1) + i) + 1 := by rwa [← hidx]
    rw [ih (j + 1) k hk', ← hidx]

theorem epochPos_at (Tf Wf : ℕ → ℕ) (i k : ℕ) (hk : k < Tf i + Wf i + 1) :
    epochPos Tf Wf (epochStart Tf Wf i + k) = (i, k) := by
  have h := epochPosAux_add Tf Wf i 0 k (by simpa using hk)
  simpa [epochPos, epochStart] using h

/-- Unified step-by-step history-dependent environment law across all infinitely many epochs:
during quiet steps `k < Tf i` of epoch `i`, draw from the reactive pre-change law `μs i h`;
during post-change steps `Tf i ≤ k < Tf i + Wf i + 1`, draw from `νs i (θs i) h`. -/
def epochLaw (Tf Wf : ℕ → ℕ) (μs : ℕ → List Ω → Ω → ℝ)
    (νs : ℕ → Θ → List Ω → Ω → ℝ) (θs : ℕ → Θ) (h : List Ω) (ω : Ω) : ℝ :=
  let pos := epochPos Tf Wf h.length
  if pos.2 < Tf pos.1 then μs pos.1 h ω else νs pos.1 (θs pos.1) h ω

omit [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Θ] in
theorem epochLaw_nonneg {Tf Wf : ℕ → ℕ} {μs : ℕ → List Ω → Ω → ℝ}
    {νs : ℕ → Θ → List Ω → Ω → ℝ} {θs : ℕ → Θ}
    (hμ0 : ∀ i h ω, 0 ≤ μs i h ω) (hν0 : ∀ i θ h ω, 0 ≤ νs i θ h ω) :
    ∀ h ω, 0 ≤ epochLaw Tf Wf μs νs θs h ω := by
  intro h ω
  unfold epochLaw; dsimp only
  split_ifs
  · exact hμ0 _ h ω
  · exact hν0 _ _ h ω

omit [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Θ] in
theorem epochLaw_sum {Tf Wf : ℕ → ℕ} {μs : ℕ → List Ω → Ω → ℝ}
    {νs : ℕ → Θ → List Ω → Ω → ℝ} {θs : ℕ → Θ}
    (hμ1 : ∀ i h, ∑ ω, μs i h ω = 1) (hν1 : ∀ i θ h, ∑ ω, νs i θ h ω = 1) :
    ∀ h, ∑ ω, epochLaw Tf Wf μs νs θs h ω = 1 := by
  intro h
  unfold epochLaw; dsimp only
  split_ifs
  · exact hμ1 _ h
  · exact hν1 _ _ h

/-- Deterministic run of the envelope-mixture Shiryaev–Roberts detector across the post-change
window of epoch `i`, returning `some d` (`d ≤ Wf i + 1`) on timely detection or `none` on miss. -/
noncomputable def detPost (q : List Ω → Ω → ℝ) (ν : Θ → List Ω → Ω → ℝ) (pr : Θ → ℝ) (A : ℝ)
    (g : List Ω) : ℕ → ℕ → List Ω → (Θ → ℝ) → (ℕ → Ω) → Option ℕ
  | 0, d, _, M, _ => if 1 ≤ mixStat pr M then some d else none
  | n + 1, d, h, M, ω =>
    if 1 ≤ mixStat pr M then some d
    else
      let a := ω (g.length + h.length)
      detPost q ν pr A g n (d + 1) (a :: h) (updEnv (fun h' => q (h' ++ g)) (fun θ h' => ν θ (h' ++ g)) A h M a) ω

/-- Deterministic run of the envelope-mixture Shiryaev–Roberts detector across epoch `i` starting
at `t₀ = g.length`: returns `none` on false alarm during the `T` quiet steps or miss during the
`W + 1` post-change steps, and `some d` (`d ≤ W + 1`) on valid detection at delay `d`. -/
noncomputable def detPre (q : List Ω → Ω → ℝ) (ν : Θ → List Ω → Ω → ℝ) (pr : Θ → ℝ) (A : ℝ)
    (W : ℕ) (g : List Ω) : ℕ → List Ω → (Θ → ℝ) → (ℕ → Ω) → Option ℕ
  | 0, h, M, ω => if 1 ≤ mixStat pr M then none else detPost q ν pr A g (W + 1) 0 h M ω
  | T + 1, h, M, ω =>
    if 1 ≤ mixStat pr M then none
    else
      let a := ω (g.length + h.length)
      detPre q ν pr A W g T (a :: h) (updEnv (fun h' => q (h' ++ g)) (fun θ h' => ν θ (h' ++ g)) A h M a) ω

omit [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem detPost_le (q : List Ω → Ω → ℝ) (ν : Θ → List Ω → Ω → ℝ) (pr : Θ → ℝ) (A : ℝ)
    (g : List Ω) :
    ∀ n d h M ω r, detPost q ν pr A g n d h M ω = some r → r ≤ d + n := by
  intro n
  induction n with
  | zero =>
    intro d h M ω r hr
    simp only [detPost] at hr
    by_cases h1 : 1 ≤ mixStat pr M
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hr; omega
    · simp only [h1, ↓reduceIte, reduceCtorEq] at hr
  | succ n ih =>
    intro d h M ω r hr
    simp only [detPost] at hr
    by_cases h1 : 1 ≤ mixStat pr M
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hr; omega
    · simp only [h1, ↓reduceIte] at hr
      have := ih (d + 1) _ _ ω r hr; omega

omit [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem detPre_le (q : List Ω → Ω → ℝ) (ν : Θ → List Ω → Ω → ℝ) (pr : Θ → ℝ) (A : ℝ)
    (W : ℕ) (g : List Ω) :
    ∀ T h M ω r, detPre q ν pr A W g T h M ω = some r → r ≤ W + 1 := by
  intro T
  induction T with
  | zero =>
    intro h M ω r hr
    simp only [detPre] at hr
    by_cases h1 : 1 ≤ mixStat pr M
    · simp only [h1, ↓reduceIte, reduceCtorEq] at hr
    · simp only [h1, ↓reduceIte] at hr
      simpa using detPost_le q ν pr A g (W + 1) 0 h M ω r hr
  | succ T ih =>
    intro h M ω r hr
    simp only [detPre] at hr
    by_cases h1 : 1 ≤ mixStat pr M
    · simp only [h1, ↓reduceIte, reduceCtorEq] at hr
    · simp only [h1, ↓reduceIte] at hr
      exact ih _ _ ω r hr

/-- History-based version of `detPost` reading observations from a finite reverse-ordered suffix
list `xs` (length `n`) instead of an infinite stream `ω`, enabling direct evaluation via
`evalHist`. -/
noncomputable def detPostH (q : List Ω → Ω → ℝ) (ν : Θ → List Ω → Ω → ℝ) (pr : Θ → ℝ) (A : ℝ)
    (g : List Ω) : ℕ → List Ω → (Θ → ℝ) → List Ω → Bool
  | 0, _, M, _ => !(decide (1 ≤ mixStat pr M))
  | n + 1, h, M, xs =>
    if 1 ≤ mixStat pr M then false
    else match xs with
      | [] => true
      | a :: rest =>
        detPostH q ν pr A g n (a :: h)
          (updEnv (fun h' => q (h' ++ g)) (fun θ h' => ν θ (h' ++ g)) A h M a) rest

/-- History-based version of `detPre` returning `true` iff a false alarm or miss occurs. -/
noncomputable def detPreH (q : List Ω → Ω → ℝ) (ν : Θ → List Ω → Ω → ℝ) (pr : Θ → ℝ) (A : ℝ)
    (W : ℕ) (g : List Ω) : ℕ → List Ω → (Θ → ℝ) → List Ω → Bool
  | 0, h, M, xs => if 1 ≤ mixStat pr M then true else detPostH q ν pr A g (W + 1) h M xs
  | T + 1, h, M, xs =>
    if 1 ≤ mixStat pr M then true
    else match xs with
      | [] => true
      | a :: rest =>
        detPreH q ν pr A W g T (a :: h)
          (updEnv (fun h' => q (h' ++ g)) (fun θ h' => ν θ (h' ++ g)) A h M a) rest

/-- Forward slice `[ω k, ω (k + 1), …, ω (k + len - 1)]`. -/
def slice (ω : ℕ → Ω) : ℕ → ℕ → List Ω
  | _, 0 => []
  | k, len + 1 => ω k :: slice ω (k + 1) len

omit [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem detPostH_eq_isNone (q : List Ω → Ω → ℝ) (ν : Θ → List Ω → Ω → ℝ) (pr : Θ → ℝ) (A : ℝ)
    (g : List Ω) :
    ∀ n d h M ω,
      detPostH q ν pr A g n h M (slice ω (g.length + h.length) n) =
        (detPost q ν pr A g n d h M ω).isNone := by
  intro n
  induction n with
  | zero =>
    intro d h M ω
    simp only [detPostH, detPost]
    split_ifs with h1 <;> simp [h1]
  | succ n ih =>
    intro d h M ω
    simp only [detPostH, detPost, slice]
    split_ifs with h1
    · rfl
    · have hlen : g.length + (ω (g.length + h.length) :: h).length = g.length + h.length + 1 := by
        simp; omega
      have h := ih (d + 1) (ω (g.length + h.length) :: h)
        (updEnv (fun h' => q (h' ++ g)) (fun θ h' => ν θ (h' ++ g)) A h M (ω (g.length + h.length))) ω
      rwa [hlen] at h

omit [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem detPreH_eq_isNone (q : List Ω → Ω → ℝ) (ν : Θ → List Ω → Ω → ℝ) (pr : Θ → ℝ) (A : ℝ)
    (W : ℕ) (g : List Ω) :
    ∀ T h M ω,
      detPreH q ν pr A W g T h M (slice ω (g.length + h.length) (T + (W + 1))) =
        (detPre q ν pr A W g T h M ω).isNone := by
  intro T
  induction T with
  | zero =>
    intro h M ω
    simp only [detPreH, detPre, Nat.zero_add]
    split_ifs with h1
    · rfl
    · exact detPostH_eq_isNone q ν pr A g (W + 1) 0 h M ω
  | succ T ih =>
    intro h M ω
    rw [show (T + 1) + (W + 1) = (T + (W + 1)) + 1 by omega]
    simp only [detPreH, detPre, slice]
    split_ifs with h1
    · rfl
    · have hlen : g.length + (ω (g.length + h.length) :: h).length = g.length + h.length + 1 := by
        simp; omega
      have h := ih (ω (g.length + h.length) :: h)
        (updEnv (fun h' => q (h' ++ g)) (fun θ h' => ν θ (h' ++ g)) A h M (ω (g.length + h.length))) ω
      rwa [hlen] at h

/-- Failure indicator of epoch `i` on infinite trajectory `ω`: `true` iff a false alarm or miss
occurs in epoch `i`. Note this depends ONLY on `prefixList (epochStart Tf Wf (i + 1)) ω`. -/
noncomputable def epochDetFail (Tf Wf : ℕ → ℕ) (qs : ℕ → List Ω → Ω → ℝ)
    (νs : ℕ → Θ → List Ω → Ω → ℝ) (prs : ℕ → Θ → ℝ) (As : ℕ → ℝ) (i : ℕ) (ω : ℕ → Ω) : Prop :=
  (detPre (qs i) (νs i) (prs i) (As i) (Wf i) (prefixList (epochStart Tf Wf i) ω)
    (Tf i) [] (fun _ => 0) ω).isNone = true

/-- Prefix-list extraction of the forward slice for epoch `i` from a prefix of length
`epochStart Tf Wf (i + 1)`. -/
def extractEpoch (Tf Wf : ℕ → ℕ) (i : ℕ) (hfull : List Ω) : List Ω × List Ω :=
  let rev := hfull.reverse
  let g := (rev.take (epochStart Tf Wf i)).reverse
  let xs := rev.drop (epochStart Tf Wf i)
  (g, xs)

omit [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
private theorem prefixList_reverse_take (ω : ℕ → Ω) :
    ∀ n k, k ≤ n → ((prefixList n ω).reverse.take k).reverse = prefixList k ω := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    intro k hk
    have hrev : (prefixList (n + 1) ω).reverse = (prefixList n ω).reverse ++ [ω n] := by
      simp [prefixList]
    rw [hrev]
    rcases lt_or_eq_of_le hk with hlt | rfl
    · have hle : k ≤ n := by omega
      have hlen : (prefixList n ω).reverse.length = n := by simp [prefixList_length]
      rw [List.take_append_of_le_length (by omega)]
      exact ih k hle
    · have hlen : (prefixList n ω).reverse.length = n := by simp [prefixList_length]
      nth_rw 1 [show n + 1 = ((prefixList n ω).reverse ++ [ω n]).length by simp [hlen]]
      rw [List.take_length, List.reverse_append, List.reverse_reverse]
      rfl

omit [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
private theorem prefixList_reverse_drop (ω : ℕ → Ω) :
    ∀ len k, (prefixList (k + len) ω).reverse.drop k = slice ω k len := by
  intro len
  induction len with
  | zero =>
    intro k
    have hlen : (prefixList k ω).reverse.length = k := by simp [prefixList_length]
    simp [slice, List.drop_eq_nil_iff, hlen]
  | succ len ih =>
    intro k
    have hrev : (prefixList (k + (len + 1)) ω).reverse =
        (prefixList (k + len) ω).reverse ++ [ω (k + len)] := by
      rw [show k + (len + 1) = (k + len) + 1 by omega]; simp [prefixList]
    have hlen : (prefixList (k + len) ω).reverse.length = k + len := by simp [prefixList_length]
    rw [hrev, List.drop_append_of_le_length (by omega), ih k]
    -- show slice ω k len ++ [ω (k + len)] = slice ω k (len + 1)
    have hsnoc : ∀ m j, slice ω j m ++ [ω (j + m)] = slice ω j (m + 1) := by
      intro m
      induction m with
      | zero => intro j; simp [slice]
      | succ m ihm =>
        intro j
        simp only [slice, List.cons_append]
        congr 1
        have h := ihm (j + 1)
        rwa [show j + 1 + m = j + (m + 1) by omega] at h
    exact hsnoc len k

/-- Prefix-list predicate equivalent to `epochDetFail` on `prefixList (epochStart Tf Wf (i + 1)) ω`. -/
noncomputable def epochDetFailPrefix (Tf Wf : ℕ → ℕ) (qs : ℕ → List Ω → Ω → ℝ)
    (νs : ℕ → Θ → List Ω → Ω → ℝ) (prs : ℕ → Θ → ℝ) (As : ℕ → ℝ) (i : ℕ) (hfull : List Ω) : Prop :=
  let p := extractEpoch Tf Wf i hfull
  detPreH (qs i) (νs i) (prs i) (As i) (Wf i) p.1 (Tf i) [] (fun _ => 0) p.2 = true

omit [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem epochDetFail_iff_prefix (Tf Wf : ℕ → ℕ) (qs : ℕ → List Ω → Ω → ℝ)
    (νs : ℕ → Θ → List Ω → Ω → ℝ) (prs : ℕ → Θ → ℝ) (As : ℕ → ℝ) (i : ℕ) (ω : ℕ → Ω) :
    epochDetFail Tf Wf qs νs prs As i ω ↔
      epochDetFailPrefix Tf Wf qs νs prs As i (prefixList (epochStart Tf Wf (i + 1)) ω) := by
  unfold epochDetFail epochDetFailPrefix extractEpoch
  dsimp only
  have htake := prefixList_reverse_take ω (epochStart Tf Wf (i + 1)) (epochStart Tf Wf i)
    (by rw [epochStart]; omega)
  have hdrop : (prefixList (epochStart Tf Wf (i + 1)) ω).reverse.drop (epochStart Tf Wf i) =
      slice ω (epochStart Tf Wf i) (Tf i + (Wf i + 1)) := by
    have hlen : epochStart Tf Wf (i + 1) = epochStart Tf Wf i + (Tf i + (Wf i + 1)) := by
      rw [epochStart]; omega
    rw [hlen]
    exact prefixList_reverse_drop ω (Tf i + (Wf i + 1)) (epochStart Tf Wf i)
  rw [htake, hdrop]
  have h := detPreH_eq_isNone (qs i) (νs i) (prs i) (As i) (Wf i)
    (prefixList (epochStart Tf Wf i) ω) (Tf i) [] (fun _ => 0) ω
  simp only [List.length_nil, add_zero, prefixList_length] at h
  rw [h]

omit [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
private theorem evalHist_detPostH {Tf Wf : ℕ → ℕ} {μs : ℕ → List Ω → Ω → ℝ}
    {qs : ℕ → List Ω → Ω → ℝ} {νs : ℕ → Θ → List Ω → Ω → ℝ} {prs : ℕ → Θ → ℝ}
    {As : ℕ → ℝ} {θs : ℕ → Θ} (i : ℕ)
    (_hν1 : ∀ h, ∑ ω, νs i (θs i) h ω = 1) :
    ∀ (n : ℕ) (g h : List Ω) (M : Θ → ℝ),
      g.length = epochStart Tf Wf i →
      Tf i ≤ h.length → h.length + n = Tf i + Wf i + 1 →
      evalHist (epochLaw Tf Wf μs νs θs)
        (fun hfull => if detPostH (qs i) (νs i) (prs i) (As i) g n h M
            (hfull.reverse.drop (g.length + h.length)) = true then 1 else 0)
        n (h ++ g) =
      envMissP (fun h' => qs i (h' ++ g)) (fun θ h' => νs i θ (h' ++ g))
        (prs i) (As i) (θs i) n h M := by
  intro n
  induction n with
  | zero =>
    intro g h M _ _ _
    by_cases h1 : 1 ≤ mixStat (prs i) M <;> simp [evalHist, detPostH, envMissP, h1]
  | succ n ih =>
    intro g h M hg hge htot
    simp only [evalHist, envMissP]
    have hpos : epochPos Tf Wf (h ++ g).length = (i, h.length) := by
      have hlen : (h ++ g).length = epochStart Tf Wf i + h.length := by
        rw [List.length_append, hg]; omega
      rw [hlen]
      exact epochPos_at Tf Wf i h.length (by omega)
    have hlaw : ∀ a, epochLaw Tf Wf μs νs θs (h ++ g) a = νs i (θs i) (h ++ g) a := fun a => by
      unfold epochLaw; rw [hpos]; dsimp only
      have hnot : ¬ h.length < Tf i := by omega
      simp only [hnot, ↓reduceIte]
    simp_rw [hlaw]
    by_cases h1 : 1 ≤ mixStat (prs i) M
    · have hzero : ∀ a, evalHist (epochLaw Tf Wf μs νs θs)
          (fun hfull => if detPostH (qs i) (νs i) (prs i) (As i) g (n + 1) h M
              (hfull.reverse.drop (g.length + h.length)) = true then 1 else 0)
          n (a :: (h ++ g)) = 0 := by
        intro a
        have hconst : ∀ m l, evalHist (epochLaw Tf Wf μs νs θs) (fun _ => (0 : ℝ)) m l = 0 := by
          intro m
          induction m with
          | zero => intro _; rfl
          | succ m ihm => intro l; simp [evalHist, ihm]
        have hf : (fun hfull : List Ω => if detPostH (qs i) (νs i) (prs i) (As i) g (n + 1) h M
            (hfull.reverse.drop (g.length + h.length)) = true then (1 : ℝ) else 0) = fun _ => 0 := by
          funext hfull; simp [detPostH, h1]
        rw [hf, hconst]
      simp [h1, hzero]
    · simp only [h1, ↓reduceIte]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      have hcongr : ∀ m l (f₁ f₂ : List Ω → ℝ),
          (∀ l', l'.length = l.length + m → l'.reverse.take l.length = l.reverse → f₁ l' = f₂ l') →
          evalHist (epochLaw Tf Wf μs νs θs) f₁ m l = evalHist (epochLaw Tf Wf μs νs θs) f₂ m l := by
        intro m
        induction m with
        | zero =>
          intro l f₁ f₂ hf
          exact hf l (by omega) (by simp)
        | succ m ihm =>
          intro l f₁ f₂ hf
          simp only [evalHist]
          refine Finset.sum_congr rfl fun b _ => ?_
          congr 1
          refine ihm (b :: l) f₁ f₂ fun l' hl' htake => hf l' (by simp at hl'; omega) ?_
          have h1' : l'.reverse.take l.length = (l'.reverse.take (b :: l).length).take l.length := by
            rw [List.take_take, Nat.min_eq_left (by simp)]
          rw [h1', htake]
          simp
      have hdrop_step : ∀ l' : List Ω, l'.length = (a :: (h ++ g)).length + n →
          l'.reverse.take (a :: (h ++ g)).length = (a :: (h ++ g)).reverse →
          l'.reverse.drop (g.length + h.length) = a :: l'.reverse.drop (g.length + (a :: h).length) := by
        intro l' hl' htake
        have hlen_gh : g.length + h.length < l'.reverse.length := by simp at hl' ⊢; omega
        have hrev : (a :: (h ++ g)).reverse = (h ++ g).reverse ++ [a] := by simp
        have hget : l'.reverse[g.length + h.length]'hlen_gh = a := by
          have ht : (l'.reverse.take (a :: (h ++ g)).length)[g.length + h.length]'(by
              rw [List.length_take]; simp at hl' ⊢; omega) =
              l'.reverse[g.length + h.length]'hlen_gh := List.getElem_take
          rw [← ht]
          have hidx : (a :: (h ++ g)).reverse[g.length + h.length]'(by simp) = a := by
            simp [hrev, List.getElem_append_right]
          simp only [htake, hidx]
        rw [List.drop_eq_getElem_cons hlen_gh, hget]
        congr 2
      have heq1 := hcongr n (a :: (h ++ g))
        (fun hfull => if detPostH (qs i) (νs i) (prs i) (As i) g (n + 1) h M
            (hfull.reverse.drop (g.length + h.length)) = true then 1 else 0)
        (fun hfull => if detPostH (qs i) (νs i) (prs i) (As i) g n (a :: h)
            (updEnv (fun h' => qs i (h' ++ g)) (fun θ h' => νs i θ (h' ++ g)) (As i) h M a)
            (hfull.reverse.drop (g.length + (a :: h).length)) = true then 1 else 0)
        (fun l' hl' htake => by
          rw [hdrop_step l' hl' htake]
          simp [detPostH, h1])
      rw [heq1]
      exact ih g (a :: h) _ hg (by simp; omega) (by simp; omega)

private theorem evalHist_detPreH {Tf Wf : ℕ → ℕ} {μs : ℕ → List Ω → Ω → ℝ}
    {qs : ℕ → List Ω → Ω → ℝ} {νs : ℕ → Θ → List Ω → Ω → ℝ} {prs : ℕ → Θ → ℝ}
    {As : ℕ → ℝ} {θs : ℕ → Θ} (i : ℕ)
    (hμ1 : ∀ h, ∑ ω, μs i h ω = 1) (hν1 : ∀ h, ∑ ω, νs i (θs i) h ω = 1)
    (hLaw1 : ∀ h, ∑ ω, epochLaw Tf Wf μs νs θs h ω = 1) :
    ∀ (T : ℕ) (g h : List Ω) (M : Θ → ℝ),
      g.length = epochStart Tf Wf i →
      h.length + T = Tf i →
      evalHist (epochLaw Tf Wf μs νs θs)
        (fun hfull => if detPreH (qs i) (νs i) (prs i) (As i) (Wf i) g T h M
            (hfull.reverse.drop (g.length + h.length)) = true then 1 else 0)
        (T + (Wf i + 1)) (h ++ g) =
      envBadP (fun h' => μs i (h' ++ g)) (fun h' => qs i (h' ++ g))
        (fun θ h' => νs i θ (h' ++ g)) (prs i) (As i) (θs i) (Wf i) T h M := by
  have hconst1 : ∀ m l, evalHist (epochLaw Tf Wf μs νs θs) (fun _ => (1 : ℝ)) m l = 1 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ihm => intro l; simp [evalHist, ihm, hLaw1]
  intro T
  induction T with
  | zero =>
    intro g h M hg hlen
    simp only [Nat.zero_add, envBadP]
    by_cases h1 : 1 ≤ mixStat (prs i) M
    · simp only [h1, ↓reduceIte]
      have hf : (fun hfull : List Ω => if detPreH (qs i) (νs i) (prs i) (As i) (Wf i) g 0 h M
          (hfull.reverse.drop (g.length + h.length)) = true then (1 : ℝ) else 0) = fun _ => 1 := by
        funext hfull; simp [detPreH, h1]
      rw [hf, hconst1]
    · simp only [h1, ↓reduceIte]
      have hf : (fun hfull : List Ω => if detPreH (qs i) (νs i) (prs i) (As i) (Wf i) g 0 h M
          (hfull.reverse.drop (g.length + h.length)) = true then (1 : ℝ) else 0) =
          (fun hfull => if detPostH (qs i) (νs i) (prs i) (As i) g (Wf i + 1) h M
            (hfull.reverse.drop (g.length + h.length)) = true then (1 : ℝ) else 0) := by
        funext hfull; simp [detPreH, h1]
      rw [hf]
      exact evalHist_detPostH (Tf := Tf) (Wf := Wf) (μs := μs) (qs := qs) (νs := νs)
        (prs := prs) (As := As) (θs := θs) i hν1 (Wf i + 1) g h M hg (by omega) (by omega)
  | succ T ih =>
    intro g h M hg hlen
    rw [show (T + 1) + (Wf i + 1) = (T + (Wf i + 1)) + 1 by omega]
    rw [evalHist, envBadP]
    have hpos : epochPos Tf Wf (h ++ g).length = (i, h.length) := by
      have hl : (h ++ g).length = epochStart Tf Wf i + h.length := by
        rw [List.length_append, hg]; omega
      rw [hl]
      exact epochPos_at Tf Wf i h.length (by omega)
    have hlaw : ∀ a, epochLaw Tf Wf μs νs θs (h ++ g) a = μs i (h ++ g) a := fun a => by
      unfold epochLaw; rw [hpos]; dsimp only
      have hlt : h.length < Tf i := by omega
      simp only [hlt, ↓reduceIte]
    simp_rw [hlaw]
    by_cases h1 : 1 ≤ mixStat (prs i) M
    · simp only [h1, ↓reduceIte]
      have hf : (fun hfull : List Ω => if detPreH (qs i) (νs i) (prs i) (As i) (Wf i) g (T + 1) h M
          (hfull.reverse.drop (g.length + h.length)) = true then (1 : ℝ) else 0) = fun _ => 1 := by
        funext hfull; simp [detPreH, h1]
      simp_rw [hf, hconst1, mul_one]
      exact hμ1 (h ++ g)
    · simp only [h1, ↓reduceIte]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      have hcongr : ∀ m l (f₁ f₂ : List Ω → ℝ),
          (∀ l', l'.length = l.length + m → l'.reverse.take l.length = l.reverse → f₁ l' = f₂ l') →
          evalHist (epochLaw Tf Wf μs νs θs) f₁ m l = evalHist (epochLaw Tf Wf μs νs θs) f₂ m l := by
        intro m
        induction m with
        | zero => intro l f₁ f₂ hf; exact hf l (by omega) (by simp)
        | succ m ihm =>
          intro l f₁ f₂ hf
          simp only [evalHist]
          refine Finset.sum_congr rfl fun b _ => ?_
          congr 1
          refine ihm (b :: l) f₁ f₂ fun l' hl' htake => hf l' (by simp at hl'; omega) ?_
          have h1' : l'.reverse.take l.length = (l'.reverse.take (b :: l).length).take l.length := by
            rw [List.take_take, Nat.min_eq_left (by simp)]
          rw [h1', htake]
          simp
      have hdrop_step : ∀ l' : List Ω, l'.length = (a :: (h ++ g)).length + (T + (Wf i + 1)) →
          l'.reverse.take (a :: (h ++ g)).length = (a :: (h ++ g)).reverse →
          l'.reverse.drop (g.length + h.length) = a :: l'.reverse.drop (g.length + (a :: h).length) := by
        intro l' hl' htake
        have hlen_gh : g.length + h.length < l'.reverse.length := by simp at hl' ⊢; omega
        have hrev : (a :: (h ++ g)).reverse = (h ++ g).reverse ++ [a] := by simp
        have hget : l'.reverse[g.length + h.length]'hlen_gh = a := by
          have ht : (l'.reverse.take (a :: (h ++ g)).length)[g.length + h.length]'(by
              rw [List.length_take]; simp at hl' ⊢; omega) =
              l'.reverse[g.length + h.length]'hlen_gh := List.getElem_take
          rw [← ht]
          have hidx : (a :: (h ++ g)).reverse[g.length + h.length]'(by simp) = a := by
            simp [hrev, List.getElem_append_right]
          simp only [htake, hidx]
        rw [List.drop_eq_getElem_cons hlen_gh, hget]
        congr 2
      have heq1 := hcongr (T + (Wf i + 1)) (a :: (h ++ g))
        (fun hfull => if detPreH (qs i) (νs i) (prs i) (As i) (Wf i) g (T + 1) h M
            (hfull.reverse.drop (g.length + h.length)) = true then 1 else 0)
        (fun hfull => if detPreH (qs i) (νs i) (prs i) (As i) (Wf i) g T (a :: h)
            (updEnv (fun h' => qs i (h' ++ g)) (fun θ h' => νs i θ (h' ++ g)) (As i) h M a)
            (hfull.reverse.drop (g.length + (a :: h).length)) = true then 1 else 0)
        (fun l' hl' htake => by
          rw [hdrop_step l' hl' htake]
          simp [detPreH, h1])
      rw [heq1]
      exact ih g (a :: h) _ hg (by simp; omega)

omit [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
private theorem evalHist_add (P : List Ω → Ω → ℝ) (f : List Ω → ℝ) :
    ∀ m n h, evalHist P f (m + n) h = evalHist P (fun g => evalHist P f n g) m h := by
  intro m
  induction m with
  | zero => intro n h; simp [evalHist]
  | succ m ih =>
    intro n h
    simp only [Nat.succ_add, evalHist]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [ih n (ω :: h)]

omit [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
private theorem evalHist_le_const {P : List Ω → Ω → ℝ} {f : List Ω → ℝ} {C : ℝ}
    (hP0 : ∀ h ω, 0 ≤ P h ω) (hP1 : ∀ h, ∑ ω, P h ω = 1) :
    ∀ n h, (∀ g, g.length = h.length + n → f g ≤ C) → evalHist P f n h ≤ C := by
  intro n
  induction n with
  | zero => intro h hf; exact hf h (by omega)
  | succ n ih =>
    intro h hf
    simp only [evalHist]
    calc ∑ ω, P h ω * evalHist P f n (ω :: h)
        ≤ ∑ ω, P h ω * C := Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (ih (ω :: h) fun g hg => hf g (by simp at hg; omega)) (hP0 h ω)
      _ = C := by rw [← sum_mul, hP1 h, one_mul]

/-- **Per-epoch failure probability bound on the infinite-trajectory Ionescu–Tulcea measure:**
for any reactive history-dependent pre-change law `μs i ≤ qs i` and unknown post-change law
`νs i (θs i)`,
  `(trajLaw (epochLaw ...) {ω | epochDetFail ... i ω}).toReal ≤ envBound e_i`. -/
theorem trajLaw_epochDetFail_le {Tf Wf : ℕ → ℕ} {μs qs : ℕ → List Ω → Ω → ℝ}
    {νs : ℕ → Θ → List Ω → Ω → ℝ} {prs : ℕ → Θ → ℝ} {As βs ss : ℕ → ℝ} {θs : ℕ → Θ}
    (hμ0 : ∀ i h ω, 0 ≤ μs i h ω) (hμ1 : ∀ i h, ∑ ω, μs i h ω = 1)
    (hν0 : ∀ i θ h ω, 0 < νs i θ h ω) (hν1 : ∀ i θ h, ∑ ω, νs i θ h ω = 1)
    (i : ℕ)
    (hA : 0 < As i) (hq : ∀ h ω, 0 < qs i h ω) (hdom : ∀ h ω, μs i h ω ≤ qs i h ω)
    (hpr0 : ∀ θ, 0 ≤ prs i θ) (hpr1 : ∑ θ, prs i θ ≤ 1) (hprθ : 0 < prs i (θs i))
    (hs0 : 0 < ss i) (hβ0 : 0 ≤ βs i)
    (hβ : ∀ h, ∑ ω, (qs i h ω) ^ (ss i) * (νs i (θs i) h ω) ^ (1 - ss i) ≤ βs i) :
    (trajLaw (epochLaw Tf Wf μs νs θs)
        (epochLaw_nonneg hμ0 (fun j θ h ω => (hν0 j θ h ω).le))
        (epochLaw_sum hμ1 hν1)
        {ω | epochDetFail Tf Wf qs νs prs As i ω}).toReal ≤
      1 / As i + (βs i) ^ (Wf i + 1) *
        ((As i / prs i (θs i)) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) ^ (ss i) := by
  classical
  have hP0 := epochLaw_nonneg (Tf := Tf) (Wf := Wf) (θs := θs) hμ0 (fun j θ h ω => (hν0 j θ h ω).le)
  have hP1 := epochLaw_sum (Tf := Tf) (Wf := Wf) (θs := θs) hμ1 hν1
  have hset : {ω : ℕ → Ω | epochDetFail Tf Wf qs νs prs As i ω} =
      {ω : ℕ → Ω | epochDetFailPrefix Tf Wf qs νs prs As i
        (prefixList (epochStart Tf Wf (i + 1)) ω)} := by
    ext ω; exact epochDetFail_iff_prefix Tf Wf qs νs prs As i ω
  rw [hset, trajLaw_prefix_set hP0 hP1]
  have hlen_eq : epochStart Tf Wf (i + 1) = epochStart Tf Wf i + (Tf i + (Wf i + 1)) := by
    rw [epochStart]; omega
  rw [hlen_eq, evalHist_add]
  refine evalHist_le_const hP0 hP1 (epochStart Tf Wf i) [] fun g hg => ?_
  simp only [List.length_nil, zero_add] at hg
  -- On any history extension hfull of g of length g.length + (Tf i + Wf i + 1), extractEpoch gives (g, drop)
  have hcongr : ∀ m l (f₁ f₂ : List Ω → ℝ),
      (∀ l', l'.length = l.length + m → l'.reverse.take l.length = l.reverse → f₁ l' = f₂ l') →
      evalHist (epochLaw Tf Wf μs νs θs) f₁ m l = evalHist (epochLaw Tf Wf μs νs θs) f₂ m l := by
    intro m
    induction m with
    | zero => intro l f₁ f₂ hf; exact hf l (by omega) (by simp)
    | succ m ihm =>
      intro l f₁ f₂ hf
      simp only [evalHist]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      refine ihm (b :: l) f₁ f₂ fun l' hl' htake => hf l' (by simp at hl'; omega) ?_
      have h1' : l'.reverse.take l.length = (l'.reverse.take (b :: l).length).take l.length := by
        rw [List.take_take, Nat.min_eq_left (by simp)]
      rw [h1', htake]
      simp
  have heq := hcongr (Tf i + (Wf i + 1)) g
    (fun hfull => if epochDetFailPrefix Tf Wf qs νs prs As i hfull then 1 else 0)
    (fun hfull => if detPreH (qs i) (νs i) (prs i) (As i) (Wf i) g (Tf i) [] (fun _ => 0)
        (hfull.reverse.drop (g.length + ([] : List Ω).length)) = true then 1 else 0)
    (fun l' _ htake => by
      have hp1 : (extractEpoch Tf Wf i l').1 = g := by
        unfold extractEpoch; dsimp only; rw [← hg, htake, List.reverse_reverse]
      have hp2 : (extractEpoch Tf Wf i l').2 = l'.reverse.drop (g.length + ([] : List Ω).length) := by
        unfold extractEpoch; dsimp only; rw [← hg, List.length_nil, add_zero]
      simp only [epochDetFailPrefix, hp1, hp2])
  rw [heq]
  have heval := evalHist_detPreH (Tf := Tf) (Wf := Wf) (μs := μs) (qs := qs) (νs := νs)
    (prs := prs) (As := As) (θs := θs) i (hμ1 i) (hν1 i (θs i)) hP1 (Tf i) g [] (fun _ => 0)
    hg (by simp)
  simp only [List.nil_append] at heval
  rw [heval]
  exact env_bad_anytime hA (fun h ω => hμ0 i (h ++ g) ω) (fun h => hμ1 i (h ++ g))
    (fun h ω => hq (h ++ g) ω) (fun h ω => hdom (h ++ g) ω)
    (fun θ h ω => hν0 i θ (h ++ g) ω) (fun θ h => hν1 i θ (h ++ g))
    hpr0 hpr1 hprθ hs0 hβ0 (fun h => hβ (h ++ g)) (Wf i) (Tf i)

/-- The genuine infinite-horizon survival event on `ℕ → Ω`: no false alarm and no missed change
across **all** infinitely many epochs `i = 0, 1, 2, …`. -/
def SurviveForever (Tf Wf : ℕ → ℕ) (qs : ℕ → List Ω → Ω → ℝ)
    (νs : ℕ → Θ → List Ω → Ω → ℝ) (prs : ℕ → Θ → ℝ) (As : ℕ → ℝ) : Set (ℕ → Ω) :=
  ⋂ i : ℕ, {ω : ℕ → Ω | ¬ epochDetFail Tf Wf qs νs prs As i ω}

/-- Realized alarm delay in epoch `i` along trajectory `ω` (equals `d ≤ Wf i + 1` whenever
`¬ epochDetFail … i ω`). -/
noncomputable def realizedDelay (Tf Wf : ℕ → ℕ) (qs : ℕ → List Ω → Ω → ℝ)
    (νs : ℕ → Θ → List Ω → Ω → ℝ) (prs : ℕ → Θ → ℝ) (As : ℕ → ℝ) (ω : ℕ → Ω) (i : ℕ) : ℕ :=
  (detPre (qs i) (νs i) (prs i) (As i) (Wf i) (prefixList (epochStart Tf Wf i) ω)
    (Tf i) [] (fun _ => 0) ω).getD (Wf i + 1)

theorem realizedDelay_le {Tf Wf : ℕ → ℕ} {qs : ℕ → List Ω → Ω → ℝ}
    {νs : ℕ → Θ → List Ω → Ω → ℝ} {prs : ℕ → Θ → ℝ} {As : ℕ → ℝ} {ω : ℕ → Ω} {i : ℕ}
    (hok : ¬ epochDetFail Tf Wf qs νs prs As i ω) :
    realizedDelay Tf Wf qs νs prs As ω i ≤ Wf i + 1 := by
  unfold realizedDelay epochDetFail at *
  cases h : detPre (qs i) (νs i) (prs i) (As i) (Wf i) (prefixList (epochStart Tf Wf i) ω)
      (Tf i) [] (fun _ => 0) ω with
  | none => simp [h] at hok
  | some d =>
    simp only [Option.getD_some]
    exact detPre_le (qs i) (νs i) (prs i) (As i) (Wf i) _ (Tf i) [] (fun _ => 0) ω d h

/-- **Infinite-horizon stochastic survival probability (`1 - ε` limit on `ℕ → Ω`):**
for any reactive history-dependent pre-change laws `μs i ≤ qs i` and unknown post-change laws
`νs i (θs i)`, if the partial sums of per-epoch Chernoff risk bounds stay `≤ ε`, then the genuine
infinite-horizon survival event `SurviveForever` has Ionescu–Tulcea probability at least `1 - ε`. -/
theorem infinite_survival_prob {Tf Wf : ℕ → ℕ} {μs qs : ℕ → List Ω → Ω → ℝ}
    {νs : ℕ → Θ → List Ω → Ω → ℝ} {prs : ℕ → Θ → ℝ} {As βs ss : ℕ → ℝ} {θs : ℕ → Θ}
    (hμ0 : ∀ i h ω, 0 ≤ μs i h ω) (hμ1 : ∀ i h, ∑ ω, μs i h ω = 1)
    (hν0 : ∀ i θ h ω, 0 < νs i θ h ω) (hν1 : ∀ i θ h, ∑ ω, νs i θ h ω = 1)
    (hA : ∀ i, 0 < As i) (hq : ∀ i h ω, 0 < qs i h ω) (hdom : ∀ i h ω, μs i h ω ≤ qs i h ω)
    (hpr0 : ∀ i θ, 0 ≤ prs i θ) (hpr1 : ∀ i, ∑ θ, prs i θ ≤ 1) (hprθ : ∀ i, 0 < prs i (θs i))
    (hs0 : ∀ i, 0 < ss i) (hβ0 : ∀ i, 0 ≤ βs i)
    (hβ : ∀ i h, ∑ ω, (qs i h ω) ^ (ss i) * (νs i (θs i) h ω) ^ (1 - ss i) ≤ βs i)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hsum : ∀ N, ∑ i ∈ range N, (1 / As i + (βs i) ^ (Wf i + 1) *
      ((As i / prs i (θs i)) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) ^ (ss i)) ≤ ε) :
    1 - ε ≤
      (trajLaw (epochLaw Tf Wf μs νs θs)
        (epochLaw_nonneg hμ0 (fun j θ h ω => (hν0 j θ h ω).le))
        (epochLaw_sum hμ1 hν1)
        (SurviveForever Tf Wf qs νs prs As)).toReal := by
  set μP := trajLaw (epochLaw Tf Wf μs νs θs)
    (epochLaw_nonneg hμ0 (fun j θ h ω => (hν0 j θ h ω).le))
    (epochLaw_sum hμ1 hν1)
  have : IsProbabilityMeasure μP := isProbabilityMeasure_trajLaw _ _
  let Fail : ℕ → Set (ℕ → Ω) := fun i => {ω | epochDetFail Tf Wf qs νs prs As i ω}
  let FailUpTo : ℕ → Set (ℕ → Ω) := fun N => ⋃ i ∈ Finset.range N, Fail i
  have hmFail : ∀ i, MeasurableSet (Fail i) := fun i => by
    classical
    have hset : Fail i = {ω | epochDetFailPrefix Tf Wf qs νs prs As i
        (prefixList (epochStart Tf Wf (i + 1)) ω)} := by
      ext ω; exact epochDetFail_iff_prefix Tf Wf qs νs prs As i ω
    rw [hset]
    have hpre : {ω : ℕ → Ω | epochDetFailPrefix Tf Wf qs νs prs As i
        (prefixList (epochStart Tf Wf (i + 1)) ω)} =
        (fun ω => if epochDetFailPrefix Tf Wf qs νs prs As i
          (prefixList (epochStart Tf Wf (i + 1)) ω) then (1 : ℝ) else 0) ⁻¹' {1} := by
      ext ω; simp
    rw [hpre]
    exact (measurable_prefixList_comp (epochStart Tf Wf (i + 1))
      (fun h => if epochDetFailPrefix Tf Wf qs νs prs As i h then (1 : ℝ) else 0))
      (measurableSet_singleton 1)
  have hmUpTo : ∀ N, MeasurableSet (FailUpTo N) := fun N =>
    Finset.measurableSet_biUnion (Finset.range N) fun i _ => hmFail i
  have hmono : Monotone FailUpTo := fun N₁ N₂ hN =>
    Set.biUnion_subset_biUnion_left (Finset.range_mono hN)
  have hpref : ∀ N, (μP (FailUpTo N)).toReal ≤ ε := fun N => by
    have hsub : μP (FailUpTo N) ≤ ∑ i ∈ Finset.range N, μP (Fail i) :=
      measure_biUnion_finset_le (Finset.range N) Fail
    have hfin_sum : (∑ i ∈ Finset.range N, μP (Fail i)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top μP (Fail i)
    have hreal : (μP (FailUpTo N)).toReal ≤ ∑ i ∈ Finset.range N, (μP (Fail i)).toReal := by
      calc (μP (FailUpTo N)).toReal
          ≤ (∑ i ∈ Finset.range N, μP (Fail i)).toReal := ENNReal.toReal_mono hfin_sum hsub
        _ = ∑ i ∈ Finset.range N, (μP (Fail i)).toReal :=
            ENNReal.toReal_sum fun i _ => measure_ne_top μP (Fail i)
    refine hreal.trans ((Finset.sum_le_sum fun i _ => ?_).trans (hsum N))
    exact trajLaw_epochDetFail_le hμ0 hμ1 hν0 hν1 i (hA i) (hq i) (hdom i)
      (hpr0 i) (hpr1 i) (hprθ i) (hs0 i) (hβ0 i) (hβ i)
  have hsurv_eq : SurviveForever Tf Wf qs νs prs As = ⋂ N : ℕ, (FailUpTo N)ᶜ := by
    ext ω
    simp only [SurviveForever, FailUpTo, Fail, Set.mem_iInter, Set.mem_compl_iff,
      Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, not_exists]
    exact ⟨fun h _ i _ => h i, fun h i => h (i + 1) i (Nat.lt_succ_self i)⟩
  rw [hsurv_eq]
  exact infinite_survival_of_prefix_bound μP hmUpTo hmono hε0 hε1 hpref

/-- **Adversarial open-world environment class `EnvClass`:**
an environment `E` in this class chooses:
1. an arbitrary history-dependent (hence state- and action-reactive) pre-change observation law
   `E.μ i` dominated by the envelope `qs i` in every epoch `i` (uncountable family!);
2. an arbitrary unknown sequence of post-change regimes `E.θ₀ i : Θ`;
3. an arbitrary state- and clock-reacting component arrival adversary `E.adv : OSt Z → Option Z`
   satisfying the component invariant `Cb C`. -/
structure ReactiveEnv (Ω Θ Z : Type*) where
  μ : ℕ → List Ω → Ω → ℝ
  θ₀ : ℕ → Θ
  adv : OSt Z → Option Z

/-- **Main Milestone Theorem (`∃ π, ∀ E ∈ ℰ, P_{π, E}(remain viable forever) ≥ 1 - ε`):**
Given a tolerance `ε ∈ (0, 1]`, an uncountable pre-change envelope family `qs`, a post-change
candidate family `νs` with positive prior floor `pmin > 0` and uniform Chernoff separation `β < 1`
(at exponent `s ∈ (0, 1)`), and a physical open-world agent family (`OModel` parameterized by the
unknown reactive arrival adversary `E.adv`) whose tolerance `X` and reserve accommodate any
window schedule `Wf` (or specifically the constructed policy's windows),
**there exists a single adaptive policy `π = (As, Wf)` (independent of `E`)** such that
**for EVERY reactive environment `E` in the class**, under the genuine Ionescu–Tulcea infinite-
trajectory probability measure `trajLaw (epochLaw … E)` on `ℕ → Ω`:
1. `SurviveForever` occurs with probability at least `1 - ε`, AND
2. on **every** trajectory `ω ∈ SurviveForever`, the physical open-world agent (error, reserve,
   growing/interacting/retiring components, and multi-step belief-inferred hidden types under the
   reactive adversary `E.adv`) stays inside `Ko` at **every step of every epoch `i : ℕ` forever**. -/
theorem exists_policy_forall_env_infinite_survival
    {Z Act U Θ_c Obs : Type*}
    {Tf : ℕ → ℕ} {qs : ℕ → List Ω → Ω → ℝ} {νs : ℕ → Θ → List Ω → Ω → ℝ} {prs : ℕ → Θ → ℝ}
    {s β pmin ε : ℝ}
    (hq : ∀ i h ω, 0 < qs i h ω)
    (hν0 : ∀ i θ h ω, 0 < νs i θ h ω) (hν1 : ∀ i θ h, ∑ ω, νs i θ h ω = 1)
    (hpr0 : ∀ i θ, 0 ≤ prs i θ) (hpr1 : ∀ i, ∑ θ, prs i θ ≤ 1)
    (hpmin : 0 < pmin) (hpr_lo : ∀ i θ, pmin ≤ prs i θ)
    (hs0 : 0 < s) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hβ : ∀ i θ h, ∑ ω, (qs i h ω) ^ s * (νs i θ h ω) ^ (1 - s) ≤ β)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (As : ℕ → ℝ) (Wf : ℕ → ℕ),
      (∀ i, 0 < As i) ∧
      ∀ (E : ReactiveEnv Ω Θ (Z × Θ_c × Set Θ_c))
        (hμ0 : ∀ i h ω, 0 ≤ E.μ i h ω) (hμ1 : ∀ i h, ∑ ω, E.μ i h ω = 1)
        (_hdom : ∀ i h ω, E.μ i h ω ≤ qs i h ω)
        -- Physical open-world model driven by E's reactive arrival adversary E.adv
        (M : OModel (Z × Θ_c × Set Θ_c) Act U)
        {S : Θ_c → OWRV.RecursiveViability.Sys Z Act U} {obs : Θ_c → Z → Act → Obs}
        (_hS : M.S = beliefS S obs)
        {C : Set Θ_c → Θ_c → Set Z} {polB : Set Θ_c → Z → Act}
        (_hpol : M.pol = polFromBelief polB)
        (_hadv_eq : M.adv = E.adv)
        (_hK : ∀ B θ, θ ∈ B → C B θ ⊆ (S θ).K)
        (_hF : ∀ B θ, θ ∈ B → ∀ z ∈ C B θ, ∀ u ∈ (S θ).adm z,
          (S θ).F z (polB B z) u ∈ C (updB obs B z (polB B z) (obs θ z (polB B z))) θ)
        (_hret : ∀ idx xs, (M.retire idx xs).length ≤ M.m idx ∧ ∀ x ∈ M.retire idx xs, x ∈ xs)
        (_hinp : ∀ idx xs, (∀ x ∈ xs, x ∈ Cb C) → xs.length ≤ M.m idx →
          ∀ x ∈ xs, M.inp xs ∈ M.S.adm x)
        (_hadv : ∀ st, (∀ x ∈ st.xs, x ∈ Cb C) → ∀ x ∈ E.adv st, x ∈ Cb C)
        (_hc : 0 ≤ M.c) (_hT : ∀ i, 1 ≤ Tf i)
        (_hX : ∀ i, ((Wf i + 1 : ℕ) : ℝ) * ((M.q i + 1) * |M.v (i + 1) - M.v i|) ≤ M.X)
        (_ha : ∀ i, 0 ≤ ao M i)
        (_hab : ∀ i, ∀ k ≤ Wf i + 1, 0 ≤ (Tf i : ℝ) * ao M i + k * bo M i)
        {s₀ : OSt (Z × Θ_c × Set Θ_c)} (_h0 : s₀ ∈ Yo M (Cb C)),
        1 - ε ≤
          (trajLaw (epochLaw Tf Wf E.μ νs E.θ₀)
            (epochLaw_nonneg hμ0 (fun j θ h ω => (hν0 j θ h ω).le))
            (epochLaw_sum hμ1 hν1)
            (SurviveForever Tf Wf qs νs prs As)).toReal ∧
        ∀ ω ∈ SurviveForever Tf Wf qs νs prs As,
          ∀ i : ℕ,
            OWRV.AgentChain.EpochSafe (oAgent M) (Tf i) (Wf i + 1) i
              (realizedDelay Tf Wf qs νs prs As ω i)
              (runV (oAgent M) Tf (fun j => Wf j + 1)
                (realizedDelay Tf Wf qs νs prs As ω) s₀ i) := by
  -- Construct policy (As, Wf) depending ONLY on (ε, pmin, s, β, Tf), NOT on E!
  let As : ℕ → ℝ := fun i => 2 ^ (i + 2) / ε
  have hApos : ∀ i, 0 < As i := fun i => by unfold As; positivity
  have hW_ex : ∀ i : ℕ, ∃ W : ℕ,
      β ^ (W + 1) * ((As i / pmin) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) ^ s ≤
        ε / 2 ^ (i + 2) := by
    intro i
    set F : ℝ := ((As i / pmin) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) ^ s
    have hF : 0 < F := rpow_pos_of_pos (by have := hApos i; positivity) s
    rcases hβ0.lt_or_eq with hβp | hβz
    · obtain ⟨W, hW⟩ := exists_pow_lt_of_lt_one
        (show 0 < ε / 2 ^ (i + 2) / F by positivity) hβ1
      refine ⟨W, ?_⟩
      have hle : β ^ (W + 1) ≤ β ^ W := by
        rw [pow_succ]; nlinarith [pow_nonneg hβ0 W]
      have hmul : β ^ W * F < ε / 2 ^ (i + 2) := by
        have := (lt_div_iff₀ hF).mp hW; linarith
      nlinarith
    · refine ⟨0, ?_⟩
      rw [← hβz]; simp; positivity
  choose Wf hWf using hW_ex
  refine ⟨As, Wf, hApos, fun E hμ0 hμ1 hdom M S obs hS C polB hpol hadv_eq hK hF hret hinp hadv
      hc hT hX ha hab s₀ h0 => ?_⟩
  constructor
  · -- (1) Infinite-horizon probability ≥ 1 - ε on the Ionescu–Tulcea measure
    refine infinite_survival_prob hμ0 hμ1 hν0 hν1 hApos hq hdom hpr0 hpr1
      (fun i => lt_of_lt_of_le hpmin (hpr_lo i (E.θ₀ i)))
      (fun _ => hs0) (fun _ => hβ0) (fun i h => hβ i (E.θ₀ i) h) hε0.le hε1 fun N => ?_
    have hterm : ∀ i, 1 / As i + β ^ (Wf i + 1) *
        ((As i / prs i (E.θ₀ i)) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) ^ s ≤
        ε * (1 / 2) ^ (i + 1) := by
      intro i
      have h1 : 1 / As i = ε / 2 ^ (i + 2) := by unfold As; field_simp
      have hpr_pos : 0 < prs i (E.θ₀ i) := lt_of_lt_of_le hpmin (hpr_lo i (E.θ₀ i))
      have hdiv_le : As i / prs i (E.θ₀ i) ≤ As i / pmin :=
        div_le_div_of_nonneg_left (hApos i).le hpmin (hpr_lo i (E.θ₀ i))
      have hbase_le : (As i / prs i (E.θ₀ i)) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2) ≤
          (As i / pmin) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2) := by
        have ht : 0 ≤ ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2) := by positivity
        nlinarith
      have hrpow_le : ((As i / prs i (E.θ₀ i)) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) ^ s ≤
          ((As i / pmin) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) ^ s :=
        rpow_le_rpow (by have := hApos i; positivity) hbase_le hs0.le
      have h2 : β ^ (Wf i + 1) *
          ((As i / prs i (E.θ₀ i)) * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) ^ s ≤
          ε / 2 ^ (i + 2) :=
        (mul_le_mul_of_nonneg_left hrpow_le (pow_nonneg hβ0 _)).trans (hWf i)
      have hsum2 : ε / 2 ^ (i + 2) + ε / 2 ^ (i + 2) = ε * (1 / 2) ^ (i + 1) := by
        rw [div_pow, one_pow, pow_succ]; field_simp; ring
      linarith
    calc ∑ i ∈ range N, _ ≤ ∑ i ∈ range N, ε * (1 / 2) ^ (i + 1) :=
          sum_le_sum fun i _ => hterm i
      _ = ε / 2 * ∑ i ∈ range N, (1 / 2 : ℝ) ^ i := by
          rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; rw [pow_succ]; ring
      _ ≤ ε / 2 * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by positivity)
      _ = ε := by ring
  · -- (2) Every trajectory in SurviveForever keeps the physical open-world agent viable forever
    intro ω hω i
    have hok := belief_ok hK hF (polB := polB)
    have hC : OCompOK M (Cb C) := by
      refine ⟨?_, ?_, hret, hinp, ?_⟩
      · rw [hS]; exact hok.1
      · rw [hS, hpol]; exact hok.2
      · rw [hadv_eq]; exact hadv
    have hcert : CertV (oAgent M) Tf (fun j => Wf j + 1) (fun _ => Yo M (Cb C)) :=
      certO hC hc hT hX ha hab
    have hd : ∀ j, realizedDelay Tf Wf qs νs prs As ω j ≤ Wf j + 1 := fun j => by
      have hj : ¬ epochDetFail Tf Wf qs νs prs As j ω := by
        simpa [SurviveForever] using Set.mem_iInter.mp hω j
      exact realizedDelay_le hj
    exact (runV_safe hcert h0 hd i).2

end OpenWorldInfinite

end OWRV.InfiniteSurvival
