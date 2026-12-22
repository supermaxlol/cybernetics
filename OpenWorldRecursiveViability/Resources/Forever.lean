/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.AnytimeChain
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Indefinitely many changes

`AnytimeChain.agent_chain` bounds the failure probability over a finite list of changes, all with the
same quiet length `T₀` and window `W + 1`. With a fixed window the per-change term
`1/A + β^(W+1) √(A(T+1)(T+2))` is at least `min 1 (β^(W+1) √((T+1)(T+2)))` whatever `A` is
(`bound_floor`), so with `β > 0` the sum of terms grows without bound (`fixed_window_sum`): the bound
says nothing about indefinitely many changes. Here each change `i` has its own quiet length `Tf i`
and window `Wf i`.

* `runV`, `CertV`, `runV_safe`: `AgentChain.run`, `Cert`, `run_safe` with per-change lengths.
* `chain_le_var`: the chain bound when the `i`-th epoch's window is `Wf i`.
* `agent_chain_var`: the agent bound (false alarm, miss or unsafe state in some change)
  with per-change lengths.
* `agent_forever`: for an infinite sequence of changes, if every partial sum of the per-change terms
  is at most `ε`, then for **every horizon `N`** the probability of a failure within the first `N`
  changes is at most `ε`.
* `windows_exist`: with Bhattacharyya bound `β < 1` and any quiet lengths, thresholds
  `Aᵢ = 2^(i+2)/ε` and some windows `Wf i` make every partial sum at most `ε`. The window needed
  grows with `i` (about `i · log 2 / log(1/β)`, plus the quiet length's share).

What the agent must pay for growing windows is model-specific: the agent may stay blind for up to
`Wf i + 1` steps after change `i`, so its certificate (unmet demand, reserve) must hold for that
long. `IntegratedGrow.forever_survival` gives the conditions for the integrated agent. Statements
about the model. The probability statement is for each finite horizon; no limit is taken.
-/

namespace OWRV.Forever

open Finset Real OWRV.AnytimeDetect OWRV.AnytimeChain OWRV.AgentChain

section Agent

variable {S : Type*}

/-- The carried-forward state with per-change quiet lengths and windows. -/
def runV (A : Agent S) (Tf Wf : ℕ → ℕ) (ds : ℕ → ℕ) (s₀ : S) : ℕ → S
  | 0 => s₀
  | i + 1 => epochEnd A (Tf i) (Wf i) i (ds i) (runV A Tf Wf ds s₀ i)

/-- A certificate with per-change lengths. -/
def CertV (A : Agent S) (Tf Wf : ℕ → ℕ) (Y : ℕ → Set S) : Prop :=
  ∀ i, ∀ s ∈ Y i, ∀ d ≤ Wf i,
    EpochSafe A (Tf i) (Wf i) i d s ∧ epochEnd A (Tf i) (Wf i) i d s ∈ Y (i + 1)

/-- Constant lengths give the old certificate. -/
theorem certV_const {A : Agent S} {T W : ℕ} {Y : ℕ → Set S} :
    CertV A (fun _ => T) (fun _ => W) Y ↔ Cert A T W Y := Iff.rfl

/-- **The carried-forward state is safe in every change.** -/
theorem runV_safe {A : Agent S} {Tf Wf : ℕ → ℕ} {Y : ℕ → Set S} (hC : CertV A Tf Wf Y) {s₀ : S}
    (h0 : s₀ ∈ Y 0) {ds : ℕ → ℕ} (hd : ∀ i, ds i ≤ Wf i) :
    ∀ i, runV A Tf Wf ds s₀ i ∈ Y i ∧
      EpochSafe A (Tf i) (Wf i) i (ds i) (runV A Tf Wf ds s₀ i) := by
  have hY : ∀ i, runV A Tf Wf ds s₀ i ∈ Y i := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih => exact (hC i _ ih (ds i) (hd i)).2
  exact fun i => ⟨hY i, (hC i _ (hY i) (ds i) (hd i)).1⟩

end Agent

variable {Ω : Type*} [Fintype Ω]

/-- **Chain bound with per-change windows.** The `i`-th epoch (counting the delays already
recorded) has window `Wf i`; the loss is `≤ 0` whenever each recorded delay is within its window. -/
theorem chain_le_var {loss : List ℕ → ℝ} (Wf : ℕ → ℕ)
    (hloss : ∀ ds : List ℕ, (∀ i (h : i < ds.length), ds[i] ≤ Wf i + 1) → loss ds ≤ 0) :
    ∀ (es : List (Epoch Ω)) (g : List Ω) (ds : List ℕ), (∀ e ∈ es, Good e) →
      (∀ i (h : i < es.length), es[i].W = Wf (ds.length + i)) →
      (∀ i (h : i < ds.length), ds[i] ≤ Wf i + 1) →
      chainL loss es g ds ≤ (es.map bound).sum := by
  intro es
  induction es with
  | nil => intro g ds _ _ hds; simpa [chainL] using hloss ds hds
  | cons e es ih =>
    intro g ds hgood hW hds
    have hW0 : e.W = Wf ds.length := hW 0 (by simp)
    have hrest : ∀ e' ∈ es, Good e' := fun e' h' => hgood e' (by simp [h'])
    have hc0 : 0 ≤ (es.map bound).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
        exact bound_nonneg (hrest e' he')
    obtain ⟨hA, hμ, hν, hsμ, hsν, hβ0, hβ⟩ := good_shift (hgood e (by simp)) g
    simp only [chainL, List.map_cons, List.sum_cons]
    refine (pre_le (fun h ω => (hμ h ω).le) hsμ (fun h ω => (hν h ω).le) hsν hc0
      (fun j hj h => idle_le (fun h ω => (hν h ω).le) hsν
        (fun h' => ih _ _ hrest ?_ ?_) _ h) e.T [] 0).trans ?_
    · intro i hi
      have := hW (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [this, List.length_append, List.length_singleton]
      congr 1; omega
    · intro i hi
      rw [List.getElem_append]
      split_ifs with h1
      · exact hds i h1
      · simp only [List.length_append, List.length_singleton] at hi
        have : i = ds.length := by omega
        subst this
        simp only [Nat.sub_self, List.getElem_singleton]
        omega
    · have := bad_anytime hA hμ hν hsμ hsν hβ0 hβ e.W e.T
      unfold bound; linarith

open Classical in
/-- Loss for the agent with per-change lengths: `0` if every change so far was safe. -/
noncomputable def agentLossV {S : Type*} (Ag : Agent S) (Tf Wf : ℕ → ℕ) (s₀ : S)
    (ds : List ℕ) : ℝ :=
  if ∀ i < ds.length, EpochSafe Ag (Tf i) (Wf i + 1) i (ds.getD i 0)
      (runV Ag Tf (fun i => Wf i + 1) (fun i => ds.getD i 0) s₀ i)
  then 0 else 1

/-- **Agent through a finite list of changes with per-change lengths:** the probability that some
change has a false alarm, a miss or an unsafe agent is at most the sum of the per-change terms. -/
theorem agent_chain_var {S : Type*} {Ag : Agent S} {Tf Wf : ℕ → ℕ} {Y : ℕ → Set S}
    (hC : CertV Ag Tf (fun i => Wf i + 1) Y) {s₀ : S} (h0 : s₀ ∈ Y 0)
    (es : List (Epoch Ω))
    (hes : ∀ i (h : i < es.length), Good es[i] ∧ es[i].W = Wf i ∧ es[i].T = Tf i) :
    chainL (agentLossV Ag Tf Wf s₀) es [] [] ≤ (es.map bound).sum := by
  refine chain_le_var Wf ?_ es [] [] ?_ (fun i h => by simpa using (hes i h).2.1) (by simp)
  · intro ds hds
    have hd : ∀ i, ds.getD i 0 ≤ Wf i + 1 := by
      intro i
      by_cases hi : i < ds.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact hds i hi
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp
    have hsafe := runV_safe hC h0 hd
    unfold agentLossV
    split_ifs with hP
    · exact le_rfl
    · exact absurd (fun i _ => (hsafe i).2) hP
  · intro e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact (hes i hi).1

theorem sum_range_list (f : ℕ → ℝ) (N : ℕ) :
    ((List.range N).map f).sum = ∑ i ∈ range N, f i := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- **Indefinitely many changes:** for an infinite sequence of changes whose per-change terms have
all partial sums at most `ε`, the probability of a false alarm, a miss or an unsafe state within the
first `N` changes is at most `ε`, for every `N`. -/
theorem agent_forever {S : Type*} {Ag : Agent S} {Tf Wf : ℕ → ℕ} {Y : ℕ → Set S}
    (hC : CertV Ag Tf (fun i => Wf i + 1) Y) {s₀ : S} (h0 : s₀ ∈ Y 0)
    (es : ℕ → Epoch Ω) (hes : ∀ i, Good (es i) ∧ (es i).W = Wf i ∧ (es i).T = Tf i)
    {ε : ℝ} (hε : ∀ N, ∑ i ∈ range N, bound (es i) ≤ ε) (N : ℕ) :
    chainL (agentLossV Ag Tf Wf s₀) ((List.range N).map es) [] [] ≤ ε := by
  refine (agent_chain_var hC h0 _ (fun i h => ?_)).trans ?_
  · simp only [List.getElem_map, List.getElem_range]; exact hes i
  · rw [List.map_map]
    exact (sum_range_list (bound ∘ es) N).le.trans (hε N)

/-- **Growing windows make the sum small.** With `β < 1` and any quiet lengths, the thresholds
`Aᵢ = 2^(i+2)/ε` and suitable windows give every partial sum at most `ε`. -/
theorem windows_exist {β ε : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε : 0 < ε) (Tf : ℕ → ℕ) :
    ∃ Wf : ℕ → ℕ, ∀ N, ∑ i ∈ range N, (1 / (2 ^ (i + 2) / ε) +
      β ^ (Wf i + 1) * sqrt (2 ^ (i + 2) / ε * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2))) ≤ ε := by
  have hQ : ∀ i, 0 < sqrt (2 ^ (i + 2) / ε * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) :=
    fun i => sqrt_pos.mpr (by positivity)
  have hex : ∀ i, ∃ n : ℕ, β ^ n <
      ε / 2 ^ (i + 2) / sqrt (2 ^ (i + 2) / ε * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) :=
    fun i => by
      rcases hβ0.lt_or_eq with hβ | hβ
      · exact exists_pow_lt_of_lt_one (by have := hQ i; positivity) hβ1
      · exact ⟨1, by rw [← hβ]; have := hQ i; simp; positivity⟩
  choose Wf hW using hex
  refine ⟨Wf, fun N => ?_⟩
  have hterm : ∀ i, 1 / (2 ^ (i + 2) / ε) +
      β ^ (Wf i + 1) * sqrt (2 ^ (i + 2) / ε * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) ≤
      ε * (1 / 2) ^ (i + 1) := by
    intro i
    have hq := hQ i
    have h1 : β ^ (Wf i + 1) ≤ β ^ Wf i := pow_le_pow_of_le_one hβ0 hβ1.le (by omega)
    have h2 : β ^ (Wf i + 1) * sqrt (2 ^ (i + 2) / ε * ((Tf i : ℝ) + 1) * ((Tf i : ℝ) + 2)) ≤
        ε / 2 ^ (i + 2) := by
      have := (lt_div_iff₀ hq).mp (hW i)
      nlinarith
    have h3 : 1 / (2 ^ (i + 2) / ε) = ε / 2 ^ (i + 2) := by field_simp
    have h4 : ε * (1 / 2) ^ (i + 1) = 2 * (ε / 2 ^ (i + 2)) := by
      rw [div_pow, one_pow, pow_succ 2 (i + 1)]; field_simp
    linarith
  calc ∑ i ∈ range N, _ ≤ ∑ i ∈ range N, ε * (1 / 2) ^ (i + 1) := sum_le_sum fun i _ => hterm i
    _ = ε / 2 * ∑ i ∈ range N, (1 / 2 : ℝ) ^ i := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; rw [pow_succ]; ring
    _ ≤ ε / 2 * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by positivity)
    _ = ε := by ring

/-- **A fixed window has a floor:** whatever the threshold, the per-change term is at least
`min 1 (β^(W+1) √((T+1)(T+2)))`. -/
theorem bound_floor {e : Epoch Ω} (he : Good e) :
    min 1 (e.β ^ (e.W + 1) * sqrt (((e.T : ℝ) + 1) * ((e.T : ℝ) + 2))) ≤ bound e := by
  obtain ⟨hA, -, -, -, -, hβ, -⟩ := he
  unfold bound
  have hb : 0 ≤ e.β ^ (e.W + 1) := pow_nonneg hβ _
  rcases le_or_gt e.A 1 with h | h
  · refine (min_le_left _ _).trans ?_
    have : 1 ≤ 1 / e.A := by rw [le_div_iff₀ hA]; linarith
    have : 0 ≤ e.β ^ (e.W + 1) * sqrt (e.A * ((e.T : ℝ) + 1) * ((e.T : ℝ) + 2)) := by positivity
    linarith
  · refine (min_le_right _ _).trans ?_
    have hs : sqrt (((e.T : ℝ) + 1) * ((e.T : ℝ) + 2)) ≤
        sqrt (e.A * ((e.T : ℝ) + 1) * ((e.T : ℝ) + 2)) := by
      apply sqrt_le_sqrt
      have : (0 : ℝ) ≤ ((e.T : ℝ) + 1) * ((e.T : ℝ) + 2) := by positivity
      nlinarith
    have : 0 ≤ 1 / e.A := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hs hb]

/-- **With a fixed window the sum is unbounded:** if every change has window `W`, quiet length
`T` and `β ≥ β₀ > 0`, the sum of the per-change terms over `N` changes is at least `N` times a
positive constant. -/
theorem fixed_window_sum {W T : ℕ} {β₀ : ℝ} (hβ₀ : 0 < β₀) (es : ℕ → Epoch Ω)
    (hes : ∀ i, Good (es i) ∧ (es i).W = W ∧ (es i).T = T ∧ β₀ ≤ (es i).β) (N : ℕ) :
    N * min 1 (β₀ ^ (W + 1) * sqrt (((T : ℝ) + 1) * ((T : ℝ) + 2))) ≤
      ∑ i ∈ range N, bound (es i) := by
  have : ∀ i, min 1 (β₀ ^ (W + 1) * sqrt (((T : ℝ) + 1) * ((T : ℝ) + 2))) ≤ bound (es i) := by
    intro i
    obtain ⟨hg, hW, hT, hβ⟩ := hes i
    refine le_trans ?_ (bound_floor hg)
    rw [hW, hT]
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hβ₀.le hβ _) (sqrt_nonneg _))
  calc (N : ℝ) * _ = ∑ i ∈ range N, min 1 (β₀ ^ (W + 1) * sqrt (((T : ℝ) + 1) * ((T : ℝ) + 2))) := by
        simp
    _ ≤ _ := sum_le_sum fun i _ => this i

end OWRV.Forever
