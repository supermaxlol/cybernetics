/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Architectures.FiveOrgan.BrakeWatcherLatency
import OpenWorldRecursiveViability.Architectures.FiveOrgan.SkinViability
import OpenWorldRecursiveViability.Architectures.FiveOrgan.TwoSpeedViability
import OpenWorldRecursiveViability.Core.MemoryViability
import OpenWorldRecursiveViability.Information.SensingRate

/-!
# Requisite thresholds: each capacity has its own trigger

`OrganCount` and `OpenWorld` say which demands force which organs, but treat the demand list as
given. This module asks **when** a demand is switched on. The answer it formalises: capacity `k`
is necessary exactly when one feature `f k` of the environment passes its own threshold `θ k`.
There are several such thresholds, one per capacity. They are not one complexity cut-off.

Abstract part.

* `Demanded θ f k` is `θ k < f k`. `Adequate θ f S` means the capacity set `S` contains every
  demanded capacity.
* `necessary_iff`: `k` lies in every adequate set iff `k` is demanded. So the minimal capacity
  set is exactly the demanded set (`minimal_adequate`).
* `viable_iff`: with hazard `c > 0` whenever a demanded capacity is missing, survival stays 1
  forever iff the capacity set is adequate. (Thin step, like `TwoSpeedViability`: the hazard is
  defined from adequacy.)
* `profile_demanded`: every subset of capacities is the demanded set of some environment.
* `cutoff_nested`, `no_single_cutoff`: if necessity were fixed by one scalar score `C` of the
  environment, with capacity `k` needed iff `c k ≤ C f`, demanded sets would be nested (a chain).
  Separate thresholds give incomparable demanded sets as soon as there are two capacities, so
  **no single complexity score reproduces them.**

Bridges. Each is an "iff" (or a two-sided threshold) already proved for one organ, restated
with the feature and threshold made explicit.

* Brake, feature = loop delay `d`: `brake_delay_threshold`, `brake_threshold`. A fixed gain
  `k > 0` has a delay `D` such that below it `k ≤ kEdge d` and from it on the loop has an
  unbounded trajectory. `coupled_threshold`: a Watcher that gates the loop with latency `w`
  turns the condition into one on `d + w`.
* Sensing, feature = instability `|a|`: `sensing_demanded_iff`. Without any sensor (one
  message) survival forever fails iff `1 − d/r < |a|`.
* Watcher, feature = observation error `s`: `observation_demanded_iff`. A safe memoryless rule
  on a reading with error up to `s` fails iff `(r − d)/|a| < s`.
* `sensing_scale_free`: scaling the band and the disturbance by the same `l > 0` does not change
  whether `M` messages suffice. Growth alone does not trigger the sensing demand.
* Skin, feature = disturbance size `D`: `skin_demanded_iff`, `skin_threshold`, threshold
  `K(1 − μ)/ρ`.
* Two speeds, feature = required catch-up precision `ε` (smaller is harder):
  `single_rate_iff`. One rate meets both the catch-up and the ripple demand iff
  `(1 − 2δ/(σ + δ))^N ≤ ε`.
* Memory, feature = aliasing: `memoryless_iff`, `memory_demanded_iff`. A policy on observations
  is safe iff, for each observation, one action is safe after every history that shows it.

Scope. These are statements about the models in the cited modules (linear scalar dynamics,
worst-case disturbances, a fixed hazard when a demand is unmet). That real cells, firms or states
add organs at these thresholds is EMP?, not a consequence of the Lean statements.
-/

namespace OWRV.RequisiteThresholds
open OWRV.ViabilityStochastic

/-! ## Abstract thresholds -/

section Abstract
variable {ι : Type*}

/-- Capacity `k` is demanded when its environment feature passes its threshold. -/
def Demanded (θ f : ι → ℝ) (k : ι) : Prop := θ k < f k

/-- A capacity set is adequate when it contains every demanded capacity. -/
def Adequate (θ f : ι → ℝ) (S : Set ι) : Prop := ∀ k, Demanded θ f k → k ∈ S

theorem adequate_iff {θ f : ι → ℝ} {S : Set ι} :
    Adequate θ f S ↔ {k | Demanded θ f k} ⊆ S := Iff.rfl

theorem minimal_adequate (θ f : ι → ℝ) : Adequate θ f {k | Demanded θ f k} := fun _ h => h

/-- **A capacity is necessary (in every adequate set) iff its feature passes its threshold.** -/
theorem necessary_iff {θ f : ι → ℝ} {k : ι} :
    (∀ S, Adequate θ f S → k ∈ S) ↔ Demanded θ f k :=
  ⟨fun h => h _ (minimal_adequate θ f), fun hk _ hS => hS k hk⟩

open Classical in
/-- Hazard `c` in every step while some demanded capacity is missing. -/
noncomputable def hz (c : ℝ) (θ f : ι → ℝ) (S : Set ι) (_ : ℕ) : ℝ :=
  if Adequate θ f S then 0 else c

theorem adequate_survives {θ f : ι → ℝ} {S : Set ι} (h : Adequate θ f S) (c : ℝ) (n : ℕ) :
    surv (hz c θ f S) n = 1 := by
  have : hz c θ f S = fun _ => 0 := by funext i; simp [hz, h]
  rw [this, surv_const]; simp

theorem inadequate_dies {θ f : ι → ℝ} {S : Set ι} (h : ¬ Adequate θ f S) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1) {ε : ℝ} (hε : ε < 1) : ∃ n, surv (hz c θ f S) n < 1 - ε := by
  have : hz c θ f S = fun _ => c := by funext i; simp [hz, h]
  rw [this]; exact const_hazard_dies hc0 hc1 hε

/-- **Survival 1 forever iff the capacity set covers every demanded capacity.** -/
theorem viable_iff {θ f : ι → ℝ} {S : Set ι} {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (∀ n, surv (hz c θ f S) n = 1) ↔ Adequate θ f S := by
  refine ⟨fun h => ?_, fun h n => adequate_survives h c n⟩
  by_contra hA
  obtain ⟨n, hn⟩ := inadequate_dies hA hc0 hc1 (ε := 0) (by norm_num)
  rw [h n] at hn; norm_num at hn

/-- The environment that pushes exactly the capacities in `A` past their thresholds. -/
noncomputable def profile (θ : ι → ℝ) (A : Set ι) : ι → ℝ :=
  fun k => by classical exact if k ∈ A then θ k + 1 else θ k

/-- **Every subset of capacities is the demanded set of some environment.** -/
theorem profile_demanded (θ : ι → ℝ) (A : Set ι) : {k | Demanded θ (profile θ A) k} = A := by
  ext k
  by_cases hk : k ∈ A <;> simp [Demanded, profile, hk]

/-- One scalar complexity score `C` of the environment with per-capacity cut-offs `c`. -/
def SingleCutoff (θ : ι → ℝ) (E : Set (ι → ℝ)) : Prop :=
  ∃ (C : (ι → ℝ) → ℝ) (c : ι → ℝ), ∀ f ∈ E, ∀ k, Demanded θ f k ↔ c k ≤ C f

/-- Under a single cut-off, demanded sets are nested. -/
theorem cutoff_nested {θ : ι → ℝ} {E : Set (ι → ℝ)} (h : SingleCutoff θ E) {f g : ι → ℝ}
    (hf : f ∈ E) (hg : g ∈ E) :
    {k | Demanded θ f k} ⊆ {k | Demanded θ g k} ∨ {k | Demanded θ g k} ⊆ {k | Demanded θ f k} := by
  obtain ⟨C, c, hC⟩ := h
  rcases le_total (C f) (C g) with hfg | hgf
  · exact Or.inl fun k hk => (hC g hg k).2 (((hC f hf k).1 hk).trans hfg)
  · exact Or.inr fun k hk => (hC f hf k).2 (((hC g hg k).1 hk).trans hgf)

/-- **No single complexity cut-off.** With two distinct capacities, separate thresholds cannot be
reproduced by one scalar score of the environment. -/
theorem no_single_cutoff (θ : ι → ℝ) {i j : ι} (hij : i ≠ j) : ¬ SingleCutoff θ Set.univ := by
  intro h
  have hi := profile_demanded θ {i}
  have hj := profile_demanded θ {j}
  rcases cutoff_nested h (Set.mem_univ (profile θ {i})) (Set.mem_univ (profile θ {j})) with h1 | h1
  · rw [hi, hj, Set.singleton_subset_singleton] at h1; exact hij h1
  · rw [hi, hj, Set.singleton_subset_singleton] at h1; exact hij h1.symm

end Abstract

/-! ## Brake: delay -/

section Brake
open Real OWRV.BrakeDelayEdge OWRV.BrakeDelayExact OWRV.BrakeWatcherLatency

theorem exists_delay_below {k : ℝ} (hk : 0 < k) : ∃ d : ℕ, kEdge d < k := by
  obtain ⟨n, hn⟩ := exists_nat_gt (π / k)
  refine ⟨n, (kEdge_le n).trans_lt ?_⟩
  have h2 : (0 : ℝ) < 2 * n + 1 := by positivity
  rw [div_lt_iff₀ h2]
  rw [div_lt_iff₀ hk] at hn
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- **The delay threshold of a fixed brake gain.** For every gain `k > 0` there is a delay `D`:
below it `k` is at or inside the stable edge, from it on `k` is beyond the edge. -/
theorem brake_delay_threshold {k : ℝ} (hk : 0 < k) :
    ∃ D : ℕ, (∀ d, d < D → k ≤ kEdge d) ∧ (∀ d, D ≤ d → kEdge d < k) := by
  classical
  let D := Nat.find (exists_delay_below hk)
  refine ⟨D, fun d hd => not_lt.1 (Nat.find_min (exists_delay_below hk) hd), fun d hd => ?_⟩
  have hD : kEdge D < k := Nat.find_spec (exists_delay_below hk)
  rcases hd.eq_or_lt with h | h
  · rw [← h]; exact hD
  · exact (kEdge_strictAnti h).trans hD

/-- **Two-sided brake threshold.** Below `D` the gain is within the edge (strictly inside gives
bounded trajectories); from `D` on (`d ≥ 1`) there is an unbounded trajectory. -/
theorem brake_threshold {k : ℝ} (hk : 0 < k) :
    ∃ D : ℕ, (∀ d, d < D → k ≤ kEdge d) ∧
      (∀ d, 1 ≤ d → k < kEdge d → ∀ x : ℕ → ℝ, (∀ n, x (n + d + 1) = x (n + d) - k * x n) →
        ∃ B, ∀ n, |x n| ≤ B) ∧
      (∀ d, 1 ≤ d → D ≤ d → ∃ x : ℕ → ℝ, (∀ n, x (n + d + 1) = x (n + d) - k * x n) ∧
        ∀ B, ∃ n, B < |x n|) := by
  obtain ⟨D, hlo, hhi⟩ := brake_delay_threshold hk
  exact ⟨D, hlo, fun d hd hkd => (exact_window hd hk).1 hkd,
    fun d hd hDd => (exact_window hd hk).2 (hhi d hDd)⟩

/-- **Coupling.** A Watcher that gates the brake with latency `w` moves the delay condition from
`d` to `d + w`: the threshold on the base delay falls by `w`. -/
theorem coupled_threshold {k : ℝ} (hk : 0 < k) :
    ∃ D : ℕ, ∀ d w : ℕ, (d + w < D → k ≤ kEdge (d + w)) ∧ (D ≤ d + w → kEdge (d + w) < k) := by
  obtain ⟨D, hlo, hhi⟩ := brake_delay_threshold hk
  exact ⟨D, fun d w => ⟨hlo (d + w), hhi (d + w)⟩⟩

end Brake

/-! ## Sensing and observation: instability and observation error -/

section Sensing
open OWRV.SensingRate

/-- **A sensor is demanded iff the instability passes `1 − d/r`.** With one message (no
information) survival forever fails exactly then. -/
theorem sensing_demanded_iff {a r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    (¬ ∃ S : Strat 1, Viable a r d S) ↔ 1 - d / r < |a| := by
  rw [forever_iff one_pos hr hd, not_le]
  rw [show (1 : ℝ) - d / r = (r - d) / r by rw [sub_div, div_self hr.ne'], div_lt_iff₀ hr]
  push_cast
  constructor <;> intro h <;> linarith

/-- **Monitoring is demanded iff the observation error passes `(r − d)/|a|`.** -/
theorem observation_demanded_iff {a r d s : ℝ} (ha : a ≠ 0) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hsr : s ≤ r) :
    (¬ ∃ π : ℝ → ℝ, ∀ x, |x| ≤ r → ∀ e, |e| ≤ s → ∀ w, |w| ≤ d →
      |a * x + π (x + e) + w| ≤ r) ↔ (r - d) / |a| < s := by
  rw [critical_error ha hd hs hsr, not_le]

/-- **Growth alone does not trigger sensing.** Scaling band and disturbance by `l > 0` leaves
unchanged whether `M` messages suffice. -/
theorem sensing_scale_free {M : ℕ} {a r d l : ℝ} (hM : 0 < M) (hr : 0 < r) (hd : 0 ≤ d)
    (hl : 0 < l) :
    (∃ S : Strat M, Viable a (l * r) (l * d) S) ↔ ∃ S : Strat M, Viable a r d S := by
  rw [forever_iff hM (by positivity) (by positivity), forever_iff hM hr hd]
  constructor <;> intro h <;> nlinarith

end Sensing

/-! ## Skin: disturbance size -/

section SkinSec
open OWRV.SkinViability

theorem skin_demanded_iff {μ ρ K D : ℝ} (hρ : 0 < ρ) : K < μ * K + ρ * D ↔ K * (1 - μ) / ρ < D := by
  rw [div_lt_iff₀ hρ]
  constructor <;> intro h <;> linarith

/-- **Skin threshold.** Disturbances up to `K(1 − μ)/ρ` are survived with probability 1 from
every start in the band; above it the steady worst case kills. -/
theorem skin_threshold {c μ ρ K D : ℝ} (hμ : 0 ≤ μ) (hρ : 0 < ρ) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (D ≤ K * (1 - μ) / ρ → ∀ (s₀ : ℝ) (d : ℕ → ℝ), |s₀| ≤ K → (∀ n, |d n| ≤ D) →
        ∀ n, surv (hzSkin c μ ρ K s₀ d) n = 1) ∧
    (K * (1 - μ) / ρ < D → ∃ (s₀ : ℝ) (d : ℕ → ℝ), |s₀| ≤ K ∧ (∀ n, |d n| ≤ D) ∧
        ∃ n, surv (hzSkin c μ ρ K s₀ d) n < 1) := by
  refine ⟨fun hle s₀ d hs hdD n => ?_, fun hlt => ?_⟩
  · have : μ * K + ρ * D ≤ K := not_lt.1 fun h => absurd ((skin_demanded_iff hρ).1 h) (not_lt.2 hle)
    exact skin_in_window_safe hμ hρ.le this hdD hs n
  · obtain ⟨h1, h2, n, hn⟩ :=
      skin_out_of_window_dies hμ hK hD ((skin_demanded_iff hρ).2 hlt) hc0 hc1 (ε := 0) (by norm_num)
    exact ⟨K, fun _ => D, h1, h2, n, by simpa using hn⟩

end SkinSec

/-! ## Two speeds: catch-up precision -/

/-- **One rate suffices iff the catch-up precision is at most as strict as
`(1 − 2δ/(σ + δ))^N`.** Below that, a second speed is demanded. -/
theorem single_rate_iff {σ δ ε : ℝ} {N : ℕ} (hN : 1 ≤ N) (hε : 0 ≤ ε) (hσ : 0 ≤ σ)
    (hδ : 0 < δ) (hδσ : δ ≤ σ) :
    (∃ η : ℝ, 0 ≤ η ∧ η ≤ 1 ∧ (1 - η) ^ N ≤ ε ∧ η * σ / (2 - η) ≤ δ) ↔
      (1 - 2 * δ / (σ + δ)) ^ N ≤ ε := by
  constructor
  · rintro ⟨η, h0, h1, hl, hr⟩
    by_contra hlt
    exact TwoSpeed.single_rate_conflict hσ hδ hδσ (not_le.1 hlt) h0 h1 ⟨hl, hr⟩
  · intro h
    have hpos : 0 < σ + δ := by linarith
    refine ⟨2 * δ / (σ + δ), by positivity, ?_, h, (TwoSpeed.two_rates_suffice hN hε hσ hδ hδσ).2⟩
    rw [div_le_one hpos]; linarith

/-! ## Memory: aliasing -/

section MemorySec
variable {H O A : Type*}

/-- **A policy on observations is safe iff each observation admits one action safe after every
history that shows it.** -/
theorem memoryless_iff (safe : H → A → Prop) (observe : H → O) :
    (∃ π : O → A, ∀ h, safe h (π (observe h))) ↔ ∀ o, ∃ a, ∀ h, observe h = o → safe h a := by
  constructor
  · rintro ⟨π, hπ⟩ o
    exact ⟨π o, fun h ho => ho ▸ hπ h⟩
  · intro hall
    choose π hπ using hall
    exact ⟨π, fun h => hπ _ h rfl⟩

/-- **Memory is demanded iff some observation is shared by histories with no common safe
action.** -/
theorem memory_demanded_iff (safe : H → A → Prop) (observe : H → O) :
    (¬ ∃ π : O → A, ∀ h, safe h (π (observe h))) ↔
      ∃ o, ∀ a, ∃ h, observe h = o ∧ ¬ safe h a := by
  rw [memoryless_iff]
  push Not
  rfl

end MemorySec

end OWRV.RequisiteThresholds
