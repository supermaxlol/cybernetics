/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.InfiniteSurvival
import OpenWorldRecursiveViability.Upstream.MeasureVille
import OpenWorldRecursiveViability.Upstream.EProcess
import OpenWorldRecursiveViability.Upstream.EProcessMixture
import OpenWorldRecursiveViability.Upstream.ConfidenceSequence
import OpenWorldRecursiveViability.Upstream.EDetector
import OpenWorldRecursiveViability.Upstream.MeasureChangePoint
import OpenWorldRecursiveViability.Upstream.LaiLowerBound

/-!
# General Measurable-Space Infinite-Horizon Survival and Quickest-Detection Viability

This module removes the finite-alphabet `[Fintype Ω]` assumption from anytime-valid survival and
quickest-detection bounds (directly addressing Open Problem 2 of `paper/owrv_infinite_survival.tex`).
Every theorem below holds on an **arbitrary measurable space `(Ω, mΩ)`** (including continuous,
Polish, and infinite-dimensional observation spaces):

1. **General-space Radon–Nikodym e-processes (`MeasureVille` + `EProcess`):**
   * `isTestSupermartingale_condRNProcess`, `isEProcess_condRNProcess`: for any probability
     measure `ν` and any `μ` with `[SigmaFiniteFiltration μ ℱ]`, the conditional Radon–Nikodym
     process `condRNProcess ν μ ℱ` is a test supermartingale and an e-process without assuming
     `ν ≪ μ` or finite alphabets.
   * `general_rn_mixture_infinite_survival`: a finite subconvex mixture of candidate alternative
     Radon–Nikodym density processes avoids crossing `1 / α` forever with probability at least
     `1 - α`.
2. **Composite-null infinite-horizon survival (`EProcessMixture` + `InfiniteSurvival`):**
   * `general_composite_null_infinite_survival`: across an arbitrary (possibly uncountable)
     composite null family `ℋ₀ : Set (Measure Ω)`, any subconvex finite mixture of e-processes
     keeps the infinite-horizon no-false-alarm event above `1 - α` uniformly over `P ∈ ℋ₀`.
3. **Countable multi-epoch infinite-horizon open-world survival on general spaces:**
   * `general_multi_epoch_infinite_survival`: given countably many epochs `i : ℕ`, per-epoch
     false-alarm e-processes `E i` at thresholds `1 / α i`, and measurable post-change miss events
     `Miss i` with `P.real (Miss i) ≤ β i` across an arbitrary family `ℋ : Set (Measure Ω)` whose
     partial sums stay within `ε`, the limiting infinite-horizon survival event
     `⋂ i, (AlarmEvent i ∪ Miss i)ᶜ` has probability at least `1 - ε` under every `P ∈ ℋ`.
   * `general_multi_epoch_open_world_viable`: joins `general_multi_epoch_infinite_survival` with
     `OWRV.Forever.CertV` and `OWRV.OpenWorldUnified.certO` so every trajectory in the general-space
     survival event keeps the physical open-world agent inside `Ko` at every step of every epoch
     forever.
4. **Quickest-detection ARL, CUSUM delay deadlines, and Lai's minimax converse
   (`EDetector` + `MeasureChangePoint` + `LaiLowerBound`):**
   * `general_edetector_sum_arl`: summing `m`-conditional e-processes produces a Shin–Ramdas–Rinaldo
     e-detector with universal ARL lower bound `B`.
   * `general_cusum_arl_and_deadline_miss`: Page's CUSUM at threshold `h = log γ` (`1 < γ`) achieves
     pre-change ARL `≥ γ`, post-change expected delay `≤ (log γ + M) / μ`, and post-change
     deadline-miss probability `P₁(τ > W) ≤ (log γ + M) / (μ * W)` for any window `W > 0`.
   * `general_lai_deadline_converse`: Lai's (1998) minimax lower bound shows no stopping time with
     pre-change ARL `≥ γ` can beat `(1 - ε) * (log γ / I)` asymptotic Lorden delay.

Statements about mathematical models only.
-/

namespace OWRV.GeneralSpaceSurvival

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology
open OWRV.Forever OWRV.AgentChain OWRV.OpenWorldUnified OWRV.InfiniteSurvival

/-! ### 1. General measurable-space Radon–Nikodym e-processes -/

section RNDensityEProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- On an arbitrary measurable space `(Ω, mΩ)`, the conditional Radon–Nikodym density process
`condRNProcess ν μ ℱ` of any probability measure `ν` against `μ` is a test supermartingale
(even without `ν ≪ μ`, by Lebesgue singular-defect domination). -/
theorem isTestSupermartingale_condRNProcess (ν μ : Measure Ω) [IsProbabilityMeasure ν]
    (ℱ : Filtration ℕ mΩ) [SigmaFiniteFiltration μ ℱ] :
    IsTestSupermartingale (condRNProcess ν μ ℱ) ℱ μ :=
  ⟨supermartingale_condRNProcess ν μ ℱ, ae_nonneg_condRNProcess ν μ ℱ,
    (integral_condRNProcess_le (ν := ν) (μ := μ) (ℱ := ℱ) 0).trans_eq probReal_univ⟩

/-- `condRNProcess ν μ ℱ` is an e-process on any measurable space `(Ω, mΩ)`. -/
theorem isEProcess_condRNProcess (ν μ : Measure Ω) [IsProbabilityMeasure ν]
    (ℱ : Filtration ℕ mΩ) [SigmaFiniteFiltration μ ℱ] :
    IsEProcess (condRNProcess ν μ ℱ) ℱ μ :=
  (isTestSupermartingale_condRNProcess ν μ ℱ).isEProcess

/-- **General-space Radon–Nikodym mixture survival:** for any reference probability measure `μ`,
any finite family of candidate alternative probability measures `ν j` (`j ∈ s`), and subconvex
weights `w`, the mixture Radon–Nikodym process stays strictly below `1 / α` at every time `n : ℕ`
with `μ`-probability at least `1 - α`. -/
theorem general_rn_mixture_infinite_survival {ι : Type*}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) [SigmaFiniteFiltration μ ℱ]
    {s : Finset ι} {w : ι → ℝ} (ν : ι → Measure Ω) [∀ j, IsProbabilityMeasure (ν j)]
    (hw_nn : ∀ j ∈ s, 0 ≤ w j) (hw_sum : ∑ j ∈ s, w j ≤ 1)
    {α : ℝ} (hα : 0 < α) :
    1 - α ≤ μ.real {ω | ∀ n : ℕ,
      finsetMixtureProcess s w (fun j ↦ condRNProcess (ν j) μ ℱ) n ω < 1 / α} := by
  let M := finsetMixtureProcess s w (fun j ↦ condRNProcess (ν j) μ ℱ)
  have hE : IsEProcess M ℱ μ :=
    IsEProcess.finsetMixtureProcess hw_nn hw_sum fun j _ ↦ isEProcess_condRNProcess (ν j) μ ℱ
  have hmeas_bad : MeasurableSet {ω | ∃ n : ℕ, 1 / α ≤ M n ω} := by
    have heq : {ω | ∃ n : ℕ, 1 / α ≤ M n ω} = ⋃ n : ℕ, {ω | 1 / α ≤ M n ω} := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦
      ℱ.le n _ ((hE.stronglyAdapted n).measurable measurableSet_Ici)
  have hcompl : {ω | ∀ n : ℕ, M n ω < 1 / α} = {ω | ∃ n : ℕ, 1 / α ≤ M n ω}ᶜ := by
    ext ω; simp [not_le]
  rw [hcompl, probReal_compl_eq_one_sub hmeas_bad]
  linarith [hE.measureReal_exists_one_div_le hα]

end RNDensityEProcess

/-! ### 2. General-space composite-null infinite-horizon survival -/

section CompositeNullSurvival

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **General-space composite-null anytime non-alarm survival:** over any (possibly uncountable)
composite null family `ℋ₀ : Set (Measure Ω)` of probability measures on an arbitrary measurable
space `(Ω, mΩ)`, if each `E j` (`j ∈ s`) is an e-process under every `P ∈ ℋ₀` and the mixture
weights are subconvex, then the first threshold crossing `τ = firstDecisionTime (1 / α ≤ mix)`
never fires (`τ ω = ⊤`) with probability at least `1 - α` under every `P ∈ ℋ₀`. -/
theorem general_composite_null_infinite_survival {ι : Type*}
    {ℱ : Filtration ℕ mΩ} {ℋ₀ : Set (Measure Ω)}
    (hprob : ∀ P ∈ ℋ₀, IsProbabilityMeasure P)
    {s : Finset ι} {w : ι → ℝ} {E : ι → ℕ → Ω → ℝ} {α : ℝ}
    (hα : 0 < α) (hw_nn : ∀ j ∈ s, 0 ≤ w j) (hw_sum : ∑ j ∈ s, w j ≤ 1)
    (hE : ∀ P ∈ ℋ₀, ∀ j ∈ s, IsEProcess (E j) ℱ P) :
    ∀ P ∈ ℋ₀,
      1 - α ≤ P.real {ω | firstDecisionTime
        (fun t ω ↦ 1 / α ≤ finsetMixtureProcess s w E t ω) ω = ⊤} := by
  intro P hP
  haveI : IsProbabilityMeasure P := hprob P hP
  let M := finsetMixtureProcess s w E
  let τ := firstDecisionTime (fun t ω ↦ 1 / α ≤ M t ω)
  have hmix : IsEProcess M ℱ P :=
    IsEProcess.finsetMixtureProcess hw_nn hw_sum (hE P hP)
  have hD_meas : ∀ t : ℕ, 1 ≤ t → MeasurableSet[ℱ t] {ω | 1 / α ≤ M t ω} := fun t _ ↦
    (hmix.stronglyAdapted t).measurable measurableSet_Ici
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_firstDecisionTime hD_meas
  have hmeas_ne : MeasurableSet {ω | τ ω ≠ ⊤} := hτ.measurableSet_eq_top.compl
  have hctrl : P.real {ω | τ ω ≠ ⊤} ≤ α :=
    IsEProcess.hasAnytimeTypeIControl_firstDecisionTime_finsetMixture hα hw_nn hw_sum hE P hP
  have hcompl : {ω | τ ω = ⊤} = {ω | τ ω ≠ ⊤}ᶜ := by ext ω; simp
  rw [hcompl, probReal_compl_eq_one_sub hmeas_ne]
  linarith

end CompositeNullSurvival

/-! ### 3. Countable multi-epoch infinite-horizon open-world survival on general spaces -/

section MultiEpochGeneralSpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Per-epoch false-alarm event: the epoch-`i` e-process `E i` crosses threshold `1 / α i` at some
time `n : ℕ`. -/
def epochAlarmEvent (E : ℕ → ℕ → Ω → ℝ) (α : ℕ → ℝ) (i : ℕ) : Set Ω :=
  {ω | ∃ n : ℕ, 1 / α i ≤ E i n ω}

/-- Finite-prefix failure event over epochs `0, …, N - 1`: either a false alarm or a post-change
miss occurs in some epoch `i < N`. -/
def prefixFailEvent (E : ℕ → ℕ → Ω → ℝ) (α : ℕ → ℝ) (Miss : ℕ → Set Ω) (N : ℕ) : Set Ω :=
  ⋃ i ∈ Finset.range N, (epochAlarmEvent E α i ∪ Miss i)

/-- Infinite-horizon survival event across all countably many epochs on general `(Ω, mΩ)`:
no epoch suffers a false alarm or a post-change miss. -/
def surviveAllEpochs (E : ℕ → ℕ → Ω → ℝ) (α : ℕ → ℝ) (Miss : ℕ → Set Ω) : Set Ω :=
  ⋂ i : ℕ, (epochAlarmEvent E α i ∪ Miss i)ᶜ

theorem measurableSet_epochAlarmEvent {ℱ : Filtration ℕ mΩ} {E : ℕ → ℕ → Ω → ℝ} {α : ℕ → ℝ}
    (hadapt : ∀ i, StronglyAdapted ℱ (E i)) (i : ℕ) :
    MeasurableSet (epochAlarmEvent E α i) := by
  have heq : epochAlarmEvent E α i = ⋃ n : ℕ, {ω | 1 / α i ≤ E i n ω} := by
    ext ω; simp [epochAlarmEvent]
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦
    ℱ.le n _ ((hadapt i n).measurable measurableSet_Ici)

theorem measurableSet_prefixFailEvent {ℱ : Filtration ℕ mΩ} {E : ℕ → ℕ → Ω → ℝ} {α : ℕ → ℝ}
    {Miss : ℕ → Set Ω} (hadapt : ∀ i, StronglyAdapted ℱ (E i))
    (hMiss : ∀ i, MeasurableSet (Miss i)) (N : ℕ) :
    MeasurableSet (prefixFailEvent E α Miss N) :=
  Finset.measurableSet_biUnion _ fun i _ ↦
    (measurableSet_epochAlarmEvent hadapt i).union (hMiss i)

theorem monotone_prefixFailEvent (E : ℕ → ℕ → Ω → ℝ) (α : ℕ → ℝ) (Miss : ℕ → Set Ω) :
    Monotone (prefixFailEvent E α Miss) := fun _ _ hmn _ hx ↦ by
  simp only [prefixFailEvent, mem_iUnion, Finset.mem_range] at hx ⊢
  obtain ⟨i, hi, hxi⟩ := hx
  exact ⟨i, lt_of_lt_of_le hi hmn, hxi⟩

theorem iInter_compl_prefixFailEvent_eq (E : ℕ → ℕ → Ω → ℝ) (α : ℕ → ℝ) (Miss : ℕ → Set Ω) :
    (⋂ N : ℕ, (prefixFailEvent E α Miss N)ᶜ) = surviveAllEpochs E α Miss := by
  ext ω
  simp only [mem_iInter, mem_compl_iff, prefixFailEvent, surviveAllEpochs, mem_iUnion,
    Finset.mem_range, not_exists, not_and]
  exact ⟨fun h i ↦ h (i + 1) i (Nat.lt_succ_self i), fun h N i _ ↦ h i⟩

/-- **General measurable-space multi-epoch infinite-horizon survival theorem (closes Open Problem 2
of `paper/owrv_infinite_survival.tex`):** on an arbitrary measurable space `(Ω, mΩ)` (no
`[Fintype Ω]` assumption), across any (possibly uncountable) family `ℋ` of probability measures, if
each epoch `i` has an e-process `E i` with threshold `1 / α i` and a measurable miss event `Miss i`
with `P.real (Miss i) ≤ β i` such that all finite budget sums stay within `ε ∈ [0, 1]`, then
`1 - ε ≤ P.real (surviveAllEpochs E α Miss)` for every `P ∈ ℋ`. -/
theorem general_multi_epoch_infinite_survival
    {ℱ : Filtration ℕ mΩ} {ℋ : Set (Measure Ω)}
    (hprob : ∀ P ∈ ℋ, IsProbabilityMeasure P)
    {E : ℕ → ℕ → Ω → ℝ} {α β : ℕ → ℝ} {Miss : ℕ → Set Ω}
    (hadapt : ∀ i, StronglyAdapted ℱ (E i))
    (hMiss_meas : ∀ i, MeasurableSet (Miss i))
    (hα : ∀ i, 0 < α i)
    (hE : ∀ P ∈ ℋ, ∀ i, IsEProcess (E i) ℱ P)
    (hMiss : ∀ P ∈ ℋ, ∀ i, P.real (Miss i) ≤ β i)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hsum : ∀ N : ℕ, ∑ i ∈ Finset.range N, (α i + β i) ≤ ε) :
    ∀ P ∈ ℋ, 1 - ε ≤ P.real (surviveAllEpochs E α Miss) := by
  intro P hP
  haveI : IsProbabilityMeasure P := hprob P hP
  rw [← iInter_compl_prefixFailEvent_eq, measureReal_def]
  refine infinite_survival_of_prefix_bound P
    (measurableSet_prefixFailEvent hadapt hMiss_meas)
    (monotone_prefixFailEvent E α Miss) hε0 hε1 fun N ↦ ?_
  rw [← measureReal_def]
  calc P.real (prefixFailEvent E α Miss N)
      ≤ ∑ i ∈ Finset.range N, P.real (epochAlarmEvent E α i ∪ Miss i) :=
        measureReal_biUnion_finset_le (Finset.range N) _
    _ ≤ ∑ i ∈ Finset.range N, (P.real (epochAlarmEvent E α i) + P.real (Miss i)) :=
        Finset.sum_le_sum fun i _ ↦ measureReal_union_le _ _
    _ ≤ ∑ i ∈ Finset.range N, (α i + β i) :=
        Finset.sum_le_sum fun i _ ↦
          add_le_add ((hE P hP i).measureReal_exists_one_div_le (hα i)) (hMiss P hP i)
    _ ≤ ε := hsum N

/-- **General measurable-space open-world infinite-horizon viability theorem:** joins
`general_multi_epoch_infinite_survival` with any physically certified agent (`CertV A Tf Wf Y`,
including `OWRV.OpenWorldUnified.certO` for the full open-world agent `oAgent M`). Whenever a
realized per-epoch detection delay `delay ω i` obeys `delay ω i ≤ Wf i` on `surviveAllEpochs`,
for EVERY environment law `P ∈ ℋ`:
1. `surviveAllEpochs` has `P`-probability at least `1 - ε`, AND
2. on every trajectory `ω ∈ surviveAllEpochs`, the physical agent stays inside its safe set at
   every step of every epoch forever (`EpochSafe A (Tf i) (Wf i) i (delay ω i) ...`). -/
theorem general_multi_epoch_open_world_viable
    {S : Type*} {A : Agent S} {Tf Wf : ℕ → ℕ} {Y : ℕ → Set S} {s₀ : S}
    (hcert : CertV A Tf Wf Y) (h0 : s₀ ∈ Y 0)
    {ℱ : Filtration ℕ mΩ} {ℋ : Set (Measure Ω)}
    (hprob : ∀ P ∈ ℋ, IsProbabilityMeasure P)
    {E : ℕ → ℕ → Ω → ℝ} {α β : ℕ → ℝ} {Miss : ℕ → Set Ω}
    (hadapt : ∀ i, StronglyAdapted ℱ (E i))
    (hMiss_meas : ∀ i, MeasurableSet (Miss i))
    (hα : ∀ i, 0 < α i)
    (hE : ∀ P ∈ ℋ, ∀ i, IsEProcess (E i) ℱ P)
    (hMiss : ∀ P ∈ ℋ, ∀ i, P.real (Miss i) ≤ β i)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hsum : ∀ N : ℕ, ∑ i ∈ Finset.range N, (α i + β i) ≤ ε)
    {delay : Ω → ℕ → ℕ}
    (hdelay : ∀ ω ∈ surviveAllEpochs E α Miss, ∀ i, delay ω i ≤ Wf i) :
    (∀ P ∈ ℋ, 1 - ε ≤ P.real (surviveAllEpochs E α Miss)) ∧
      ∀ ω ∈ surviveAllEpochs E α Miss, ∀ i : ℕ,
        runV A Tf Wf (delay ω) s₀ i ∈ Y i ∧
          EpochSafe A (Tf i) (Wf i) i (delay ω i) (runV A Tf Wf (delay ω) s₀ i) :=
  ⟨general_multi_epoch_infinite_survival hprob hadapt hMiss_meas hα hE hMiss hε0 hε1 hsum,
    fun ω hω ↦ runV_safe hcert h0 (hdelay ω hω)⟩

end MultiEpochGeneralSpace

/-! ### 4. Quickest-detection ARL, CUSUM delay deadlines, and Lai's minimax converse -/

section QuickestDetectionViability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}

/-- **Shin–Ramdas–Rinaldo e-detector ARL guarantee on general spaces:** summing a sequence of
`m`-conditional e-processes `E m` yields an e-detector `sumEDetector E` whose stopping time at
threshold `B` satisfies the universal ARL lower bound `ENNReal.ofReal B ≤ E_P[τ]`. -/
theorem general_edetector_sum_arl {P : Measure Ω} [IsProbabilityMeasure P]
    {E : ℕ → ℕ → Ω → ℝ} (hE : ∀ m, IsConditionalEProcess (E m) ℱ P m) (B : ℝ) :
    IsEDetector (sumEDetector E) ℱ P ∧
      ENNReal.ofReal B ≤ ∫⁻ ω, ENat.toENNReal (eDetectorStoppingTime (sumEDetector E) B ω) ∂P := by
  have hdet : IsEDetector (sumEDetector E) ℱ P := isEDetector_sumEDetector hE
  exact ⟨hdet, hdet.ofReal_le_lintegral_eDetectorStoppingTime B⟩

/-- **Page's CUSUM ARL–delay–deadline sandwich on general measurable spaces:** at logarithmic
threshold `h = Real.log γ` (`1 < γ`), under pre-change martingale factor domination
`P₀[exp(Z_n) | ℱ n] ≤ 1` and post-change positive drift `μ > 0` with overshoot bound `Z_n ≤ M`:
1. the pre-change ARL satisfies `ENNReal.ofReal γ ≤ E_{P₀}[τ]`;
2. the post-change expected delay satisfies `E_{P₁}[τ] ≤ (Real.log γ + M) / μ`;
3. for any OWRV detection-window deadline `W > 0`, the post-change miss probability
   `P₁.real {ω | (W : WithTop ℕ) < τ ω}` is at most `(Real.log γ + M) / (μ * W)`. -/
theorem general_cusum_arl_and_deadline_miss
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Z : ℕ → Ω → ℝ} {γ μ M : ℝ}
    (hγ : 1 < γ) (hμ : 0 < μ) (hM : 0 ≤ M)
    (hZ_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n))
    (hZ_exp_int : ∀ n, Integrable (fun ω ↦ Real.exp (Z n ω)) P₀)
    (hZ_cond : ∀ n, P₀[fun ω ↦ Real.exp (Z n ω) | ℱ n] ≤ᵐ[P₀] 1)
    (hZ_int : ∀ n, Integrable (Z n) P₁)
    (hZ_drift : ∀ n, (fun _ : Ω ↦ μ) ≤ᵐ[P₁] P₁[Z n | ℱ n])
    (hZ_bdd : ∀ n, Z n ≤ᵐ[P₁] fun _ ↦ M) :
    let τ := cusumStoppingTime Z (Real.log γ)
    ENNReal.ofReal γ ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ ∧
      ∫ ω, ((τ ω).untopA : ℝ) ∂P₁ ≤ (Real.log γ + M) / μ ∧
      ∀ W : ℕ, 0 < W →
        P₁.real {ω | (W : WithTop ℕ) < τ ω} ≤ (Real.log γ + M) / (μ * W) := by
  intro τ
  have hh : 0 < Real.log γ := Real.log_pos hγ
  have harl : ENNReal.ofReal γ ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ := by
    have h := ofReal_exp_le_lintegral_cusumStoppingTime hh hZ_meas hZ_exp_int hZ_cond
    rwa [Real.exp_log (zero_lt_one.trans hγ)] at h
  have hdel := integral_untopA_cusumStoppingTime_le hh hμ hM hZ_meas hZ_int hZ_drift hZ_bdd
  refine ⟨harl, hdel, fun W hW ↦ ?_⟩
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have hlint := lintegral_cusumStoppingTime_le_ofReal_div hh hμ hM hZ_meas hZ_int hZ_drift hZ_bdd
  have hsub : {ω | (W : WithTop ℕ) < τ ω} ⊆
      {ω | (W : ℝ≥0∞) ≤ ENat.toENNReal (τ ω)} := by
    intro ω hω
    have hle : (W : WithTop ℕ) ≤ τ ω := le_of_lt hω
    show (W : ℝ≥0∞) ≤ ENat.toENNReal (τ ω)
    rw [← ENat.toENNReal_coe]
    exact ENat.toENNReal_mono hle
  have hmarkov : (W : ℝ≥0∞) * P₁ {ω | (W : ℝ≥0∞) ≤ ENat.toENNReal (τ ω)} ≤
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₁ :=
    mul_meas_ge_le_lintegral₀
      (((measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
        (isStoppingTime_cusumStoppingTime hZ_meas (Real.log γ)).measurable').aemeasurable)
      (W : ℝ≥0∞)
  have hmul_enn : ENNReal.ofReal (W : ℝ) * P₁ {ω | (W : WithTop ℕ) < τ ω} ≤
      ENNReal.ofReal ((Real.log γ + M) / μ) := by
    calc ENNReal.ofReal (W : ℝ) * P₁ {ω | (W : WithTop ℕ) < τ ω}
        = (W : ℝ≥0∞) * P₁ {ω | (W : WithTop ℕ) < τ ω} := by rw [ENNReal.ofReal_natCast]
      _ ≤ (W : ℝ≥0∞) * P₁ {ω | (W : ℝ≥0∞) ≤ ENat.toENNReal (τ ω)} :=
          mul_le_mul_right (measure_mono hsub) _
      _ ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₁ := hmarkov
      _ ≤ ENNReal.ofReal ((Real.log γ + M) / μ) := hlint
  have hfin_lhs : ENNReal.ofReal (W : ℝ) * P₁ {ω | (W : WithTop ℕ) < τ ω} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₁ _)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hWpos.le,
    ENNReal.toReal_ofReal (div_nonneg (by linarith) hμ.le), ← measureReal_def] at hreal
  rw [le_div_iff₀ (mul_pos hμ hWpos)]
  have hmul_eq : P₁.real {ω | (W : WithTop ℕ) < τ ω} * (μ * W) =
      μ * ((W : ℝ) * P₁.real {ω | (W : WithTop ℕ) < τ ω}) := by ring
  rw [hmul_eq]
  have h1 := mul_le_mul_of_nonneg_left hreal hμ.le
  rwa [mul_div_cancel₀ _ hμ.ne'] at h1

/-- **Lai's minimax detection-window converse on general measurable spaces:** no stopping time
meeting pre-change ARL `≥ γ` (for sufficiently large `γ ≥ γ₀`) can achieve Lorden detection delay
below `(1 - ε) * (Real.log γ / I)`, proving asymptotic sharpness of `O(log γ / I)` OWRV windows. -/
theorem general_lai_deadline_converse
    {Pinf : Measure Ω} [IsProbabilityMeasure Pinf]
    {Pν : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (Pν ν)]
    {Z : ℕ → ℕ → Ω → ℝ} {I : ℝ} (hI : 0 < I)
    (hZ_meas : ∀ ν t, 1 ≤ ν → Measurable[ℱ (ν + t)] (Z ν t))
    (hagree : ∀ ν, 1 ≤ ν → ∀ E, MeasurableSet[ℱ (ν - 1)] E → Pν ν E = Pinf E)
    (hrn : ∀ ν t, 1 ≤ ν → ∀ A, MeasurableSet[ℱ (ν + t)] A →
      Pν ν A ≤ ∫⁻ ω in A, ENNReal.ofReal (Real.exp (Z ν t ω)) ∂Pinf)
    (htail : ∀ δ > 0, Tendsto (fun n : ℕ ↦
        ⨆ ν : ℕ, ⨆ (_ : 1 ≤ ν),
          essSup (Pν ν)⁻[{ω | ∃ t < n, I * (1 + δ) * n < Z ν t ω}.indicator 1 | ℱ (ν - 1)]
            (Pν ν)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ₀ : ℝ, 1 < γ₀ ∧ ∀ γ ≥ γ₀, ∀ T : Ω → WithTop ℕ, IsStoppingTime ℱ T →
      ENNReal.ofReal γ ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂Pinf →
      ENNReal.ofReal ((1 - ε) * (Real.log γ / I)) ≤
        PaperLib.ProbabilityTheory.lordenDelay ℱ Pν T :=
  PaperLib.ProbabilityTheory.lai_lorden_delay_lower_bound hI hZ_meas hagree hrn htail hε

end QuickestDetectionViability

end OWRV.GeneralSpaceSurvival
