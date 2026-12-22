/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.AnytimeDetect

/-!
# Several changes, anytime detector, one agent

`AnytimeDetect` handles one change. Here there are several, in sequence. Each epoch `e` has its own
laws `e.μ`, `e.ν` (functions of the whole history, latest first), threshold `e.A`, window `e.W`,
quiet length `e.T` and Bhattacharyya bound `e.β`. Within an epoch:
1. the detector restarts with statistic `0`;
2. `e.T` observations come from `e.μ`, then observations come from `e.ν`;
3. an alarm before the change is a failure; no alarm within `e.W + 1` post-change observations is a
   failure;
4. after an alarm at post-change observation `d`, `e.W + 1 - d` further observations come from `e.ν`
   with the detector idle, and the next epoch starts.

Every observation is drawn given the full past history, so dependence crosses epoch boundaries.

* `chain_le`: for any loss on the list of alarm delays that is `≤ 0` when every delay is at most
  `D` (and `e.W + 1 ≤ D` for each epoch), the expected outcome (`1` on a false alarm or a miss,
  the loss at the end otherwise) is at most `∑ₑ (1/Aₑ + √(Aₑ(Tₑ+1)(Tₑ+2)) βₑ^(Wₑ+1))`.
* `agent_chain`: with an `AgentChain.Cert` for quiet length `T₀` and window `W + 1`, the probability
  that some epoch has a false alarm, a miss, or an unsafe agent is at most that sum. The timing
  matches `AgentChain.run`: each epoch is `T₀` quiet steps then `W + 1` steps after the change. The
  thresholds `Aₑ` do not depend on `T₀`.

Probabilities are recursions over the next observation, as in `AnytimeDetect`.
-/

namespace OWRV.AnytimeChain

open Finset Real OWRV.AnytimeDetect

variable {Ω : Type*} [Fintype Ω]

/-- One epoch's data. -/
structure Epoch (Ω : Type*) where
  μ : List Ω → Ω → ℝ
  ν : List Ω → Ω → ℝ
  A : ℝ
  β : ℝ
  W : ℕ
  T : ℕ

/-- The conditions `AnytimeDetect.bad_anytime` needs. -/
def Good (e : Epoch Ω) : Prop :=
  0 < e.A ∧ (∀ h ω, 0 < e.μ h ω) ∧ (∀ h ω, 0 < e.ν h ω) ∧ (∀ h, ∑ ω, e.μ h ω = 1) ∧
    (∀ h, ∑ ω, e.ν h ω = 1) ∧ 0 ≤ e.β ∧ ∀ h, ∑ ω, sqrt (e.μ h ω * e.ν h ω) ≤ e.β

/-- The epoch's term in the bound. -/
noncomputable def bound (e : Epoch Ω) : ℝ :=
  1 / e.A + e.β ^ (e.W + 1) * sqrt (e.A * ((e.T : ℝ) + 1) * ((e.T : ℝ) + 2))

theorem bound_nonneg {e : Epoch Ω} (he : Good e) : 0 ≤ bound e := by
  obtain ⟨hA, -, -, -, -, hβ, -⟩ := he
  unfold bound; positivity

/-- After the change: alarm after `d` post-change observations ⇒ continue with `cont d h`. -/
noncomputable def postC (μ ν : List Ω → Ω → ℝ) (A : ℝ) (cont : ℕ → List Ω → ℝ) :
    ℕ → ℕ → List Ω → ℝ → ℝ
  | 0, d, h, M => if 1 ≤ M then cont d h else 1
  | n + 1, d, h, M => if 1 ≤ M then cont d h else
      ∑ ω, ν h ω * postC μ ν A cont n (d + 1) (ω :: h) (upd μ ν A h M ω)

/-- Before the change: an alarm is a failure. -/
noncomputable def preC (μ ν : List Ω → Ω → ℝ) (A : ℝ) (W : ℕ) (cont : ℕ → List Ω → ℝ) :
    ℕ → List Ω → ℝ → ℝ
  | 0, h, M => if 1 ≤ M then 1 else postC μ ν A cont (W + 1) 0 h M
  | T + 1, h, M => if 1 ≤ M then 1 else
      ∑ ω, μ h ω * preC μ ν A W cont T (ω :: h) (upd μ ν A h M ω)

/-- Idle observations from `ν` until the end of the epoch. -/
noncomputable def idleC (ν : List Ω → Ω → ℝ) (k : List Ω → ℝ) : ℕ → List Ω → ℝ
  | 0, h => k h
  | n + 1, h => ∑ ω, ν h ω * idleC ν k n (ω :: h)

/-- The whole run. `g` is the global history at the start of the epoch, `ds` the delays so far;
inside an epoch the history is local and the laws see `local ++ g`. -/
noncomputable def chainL (loss : List ℕ → ℝ) : List (Epoch Ω) → List Ω → List ℕ → ℝ
  | [], _, ds => loss ds
  | e :: es, g, ds =>
      preC (fun h => e.μ (h ++ g)) (fun h => e.ν (h ++ g)) e.A e.W
        (fun d h => idleC (fun h' => e.ν (h' ++ g))
          (fun h' => chainL loss es (h' ++ g) (ds ++ [d])) (e.W + 1 - d) h) e.T [] 0

variable {μ ν : List Ω → Ω → ℝ} {A : ℝ}

theorem idle_le {ν : List Ω → Ω → ℝ} (hν : ∀ h ω, 0 ≤ ν h ω) (hs : ∀ h, ∑ ω, ν h ω = 1)
    {k : List Ω → ℝ} {c : ℝ} (hk : ∀ h, k h ≤ c) (n : ℕ) : ∀ h, idleC ν k n h ≤ c := by
  induction n with
  | zero => exact hk
  | succ n ih =>
    intro h
    calc ∑ ω, ν h ω * idleC ν k n (ω :: h) ≤ ∑ ω, ν h ω * c :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ih _) (hν h ω)
      _ = c := by rw [← sum_mul, hs, one_mul]

theorem post_le (hν : ∀ h ω, 0 ≤ ν h ω) (hs : ∀ h, ∑ ω, ν h ω = 1)
    {cont : ℕ → List Ω → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (n : ℕ) :
    ∀ (d : ℕ) (h : List Ω) (M : ℝ), (∀ j ≤ d + n, ∀ h, cont j h ≤ c) →
      postC μ ν A cont n d h M ≤ missP μ ν A n h M + c := by
  induction n with
  | zero =>
    intro d h M hc
    simp only [postC, missP]
    split_ifs
    · linarith [hc d (by omega) h]
    · linarith
  | succ n ih =>
    intro d h M hc
    simp only [postC, missP]
    split_ifs
    · linarith [hc d (by omega) h]
    · calc ∑ ω, ν h ω * postC μ ν A cont n (d + 1) (ω :: h) (upd μ ν A h M ω)
          ≤ ∑ ω, ν h ω * (missP μ ν A n (ω :: h) (upd μ ν A h M ω) + c) :=
            sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
              (ih (d + 1) _ _ fun j hj => hc j (by omega)) (hν h ω)
        _ = ∑ ω, ν h ω * missP μ ν A n (ω :: h) (upd μ ν A h M ω) + c := by
            simp only [mul_add, sum_add_distrib, ← sum_mul, hs, one_mul]

theorem pre_le (hμ : ∀ h ω, 0 ≤ μ h ω) (hsμ : ∀ h, ∑ ω, μ h ω = 1) (hν : ∀ h ω, 0 ≤ ν h ω)
    (hsν : ∀ h, ∑ ω, ν h ω = 1) {W : ℕ} {cont : ℕ → List Ω → ℝ} {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ j ≤ W + 1, ∀ h, cont j h ≤ c) (T : ℕ) :
    ∀ (h : List Ω) (M : ℝ), preC μ ν A W cont T h M ≤ badP μ ν A W T h M + c := by
  induction T with
  | zero =>
    intro h M
    simp only [preC, badP]
    split_ifs
    · linarith
    · exact post_le hν hsν hc0 (W + 1) 0 h M fun j hj => hc j (by omega)
  | succ T ih =>
    intro h M
    simp only [preC, badP]
    split_ifs
    · linarith
    · calc ∑ ω, μ h ω * preC μ ν A W cont T (ω :: h) (upd μ ν A h M ω)
          ≤ ∑ ω, μ h ω * (badP μ ν A W T (ω :: h) (upd μ ν A h M ω) + c) :=
            sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ih _ _) (hμ h ω)
        _ = ∑ ω, μ h ω * badP μ ν A W T (ω :: h) (upd μ ν A h M ω) + c := by
            simp only [mul_add, sum_add_distrib, ← sum_mul, hsμ, one_mul]

/-- Shifting the laws by a fixed past keeps every condition. -/
theorem good_shift {e : Epoch Ω} (he : Good e) (g : List Ω) :
    Good ⟨fun h => e.μ (h ++ g), fun h => e.ν (h ++ g), e.A, e.β, e.W, e.T⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := he
  exact ⟨h1, fun h => h2 _, fun h => h3 _, fun h => h4 _, fun h => h5 _, h6, fun h => h7 _⟩

/-- **Several changes, anytime detector:** the failure probability is at most the sum of the
per-epoch bounds. -/
theorem chain_le {loss : List ℕ → ℝ} {D : ℕ} (hloss : ∀ ds, (∀ d ∈ ds, d ≤ D) → loss ds ≤ 0)
    (es : List (Epoch Ω)) (hes : ∀ e ∈ es, Good e ∧ e.W + 1 ≤ D) :
    ∀ (g : List Ω) (ds : List ℕ), (∀ d ∈ ds, d ≤ D) →
      chainL loss es g ds ≤ (es.map bound).sum := by
  induction es with
  | nil => intro g ds hds; simpa [chainL] using hloss ds hds
  | cons e es ih =>
    intro g ds hds
    have he := hes e (by simp)
    have hrest : ∀ e' ∈ es, Good e' ∧ e'.W + 1 ≤ D := fun e' h' => hes e' (by simp [h'])
    have hc0 : 0 ≤ (es.map bound).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
        exact bound_nonneg (hrest e' he').1
    obtain ⟨hA, hμ, hν, hsμ, hsν, hβ0, hβ⟩ := good_shift he.1 g
    simp only [chainL, List.map_cons, List.sum_cons]
    refine (pre_le (fun h ω => (hμ h ω).le) hsμ (fun h ω => (hν h ω).le) hsν hc0
      (fun j hj h => idle_le (fun h ω => (hν h ω).le) hsν (fun h' => ih hrest _ _ ?_) _ h)
      e.T [] 0).trans ?_
    · intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact hds d hd
      · simp only [List.mem_singleton] at hd; omega
    · have := bad_anytime hA hμ hν hsμ hsν hβ0 hβ e.W e.T
      unfold bound; linarith

open OWRV.AgentChain Classical in
/-- Loss for the agent: `0` if every epoch so far was safe for the agent. -/
noncomputable def agentLoss {S : Type*} (Ag : Agent S) (T₀ W : ℕ) (s₀ : S) (ds : List ℕ) : ℝ :=
  if ∀ i < ds.length, EpochSafe Ag T₀ W i (ds.getD i 0) (run Ag T₀ W (fun i => ds.getD i 0) s₀ i)
  then 0 else 1

/-- **Agent through several changes, anytime detector, dependent observations:** the probability
that some epoch has a false alarm, a miss or an unsafe agent is at most the sum of the
per-epoch bounds. -/
theorem agent_chain {S : Type*} {Ag : OWRV.AgentChain.Agent S} {T₀ W : ℕ} {Y : ℕ → Set S}
    (hC : OWRV.AgentChain.Cert Ag T₀ (W + 1) Y) {s₀ : S} (h0 : s₀ ∈ Y 0)
    (es : List (Epoch Ω)) (hes : ∀ e ∈ es, Good e ∧ e.W = W ∧ e.T = T₀) :
    chainL (agentLoss Ag T₀ (W + 1) s₀) es [] [] ≤ (es.map bound).sum := by
  refine chain_le (D := W + 1) ?_ es (fun e he => ⟨(hes e he).1, by rw [(hes e he).2.1]⟩) [] []
    (by simp)
  intro ds hds
  have hd : ∀ i, ds.getD i 0 ≤ W + 1 := by
    intro i
    rw [List.getD_eq_getElem?_getD]
    cases hget : ds[i]? with
    | none => simp
    | some v => simpa using hds v (List.mem_of_getElem? hget)
  have hsafe := OWRV.AgentChain.run_safe hC h0 hd
  unfold agentLoss
  split_ifs with hP
  · exact le_rfl
  · exact absurd (fun i _ => (hsafe i).2) hP

end OWRV.AnytimeChain
