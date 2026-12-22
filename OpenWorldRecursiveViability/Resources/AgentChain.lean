/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.MultiChange

/-!
# One agent through a sequence of changes, with its state carried forward

`ChangePoint` and `MultiChange` take the state at each change as given. Here one agent runs
through `m` epochs and its state is never reset. In epoch `i` the world is in regime `i` for `T`
steps and the agent plays `hold i` (its policy for regime `i`); then the world switches to regime
`i + 1` and the agent keeps playing its old policy (`blind i`) until its detector alarms after
`d` steps, and then plays `hold (i + 1)` for the rest of the `W`-step window. The state at the end
of epoch `i` is the state at the start of epoch `i + 1` (`run`). The alarm delay `d` in each epoch
is the CUSUM alarm time on that epoch's outcomes, so the state at epoch `i` depends on every
earlier alarm time.

* `run_safe`: if a certificate `Y` holds (from any state of `Y i`, every delay `d ≤ W` keeps the
  epoch safe and ends in `Y (i+1)`), then from `s₀ ∈ Y 0` the carried-forward state is safe at
  every step of every epoch, for every sequence of delays `≤ W`.
* `cert_of_robust`: a single set `Y` inside every safe set and mapped into itself by every
  `hold i` and `blind i` is a certificate.
* `chain_survive`: for the coupled run, `P(no false alarm, every change detected within W,
  and the agent safe at every step) ≥ 1 − ∑ᵢ ((T+1) e^{−Lᵢ} + e^{Lᵢ/2} BC(μ i, ν i)^W)`.
* `change_point_horizon`: if only a bound `T ≤ T_max` is known, the threshold
  `L = log((T_max+1)/α)` (computable without knowing `T`) keeps the false-alarm term `≤ α`.
* Instance (`upkeepSys`, no decay, fixed capacity `rb`): the agent answers its believed demand
  plus the current error (`dstep`). If demand jumps are at most `δ ≤ X`, demands stay within
  `rb − δ`, and income covers `κ rb + c rb`, then `Y = {|e| ≤ δ, R ≥ 0, ρ = rb}` is robust
  (`robust_instance`), so the chain theorem applies (`instance_chain`). Here error feedback alone
  absorbs bounded jumps: the agent stays safe even if it never detects a change
  (`instance_no_detection`). This instance shows the certificate can be met; it is not a case
  where detection is needed (that needs capacity purchases or open-loop play, not instanced).

Scope: the detector restarts at `0` at the start of each epoch's block (standard CUSUM restarts
after an alarm) and ignores outcomes after its alarm within the block; block lengths `T`, `W` are
fixed; a false alarm or a missed change counts as failure; i.i.d. finite alphabet with full
support. The safe set may change with the regime (`K i`), but the state space does not grow.
Statements about the model.
-/

namespace OWRV.AgentChain

open Finset Real OWRV.DetectSurvive OWRV.ExpTail OWRV.ChangePoint OWRV.MultiChange
  OWRV.RecursiveViability OWRV.UpkeepConvex OWRV.UpkeepKernel

attribute [local instance] Classical.propDecidable

/-- Policies and safe sets: `hold i` knows regime `i` and the world is in regime `i`;
`blind i` still plays regime `i` while the world is in regime `i + 1`. -/
structure Agent (S : Type*) where
  hold : ℕ → S → S
  blind : ℕ → S → S
  K : ℕ → Set S

variable {S : Type*}

/-- State at the end of epoch `i` with alarm delay `d`. -/
def epochEnd (A : Agent S) (T W i d : ℕ) (s : S) : S :=
  (A.hold (i + 1))^[W - d] ((A.blind i)^[d] ((A.hold i)^[T] s))

/-- Every state of epoch `i` is safe. -/
def EpochSafe (A : Agent S) (T W i d : ℕ) (s : S) : Prop :=
  (∀ k ≤ T, (A.hold i)^[k] s ∈ A.K i) ∧
  (∀ k ≤ d, (A.blind i)^[k] ((A.hold i)^[T] s) ∈ A.K (i + 1)) ∧
  (∀ k ≤ W - d, (A.hold (i + 1))^[k] ((A.blind i)^[d] ((A.hold i)^[T] s)) ∈ A.K (i + 1))

/-- The agent's state at the start of each epoch, carried forward. -/
def run (A : Agent S) (T W : ℕ) (ds : ℕ → ℕ) (s₀ : S) : ℕ → S
  | 0 => s₀
  | i + 1 => epochEnd A T W i (ds i) (run A T W ds s₀ i)

/-- A certificate: from `Y i`, every delay `≤ W` is safe and lands in `Y (i+1)`. -/
def Cert (A : Agent S) (T W : ℕ) (Y : ℕ → Set S) : Prop :=
  ∀ i, ∀ s ∈ Y i, ∀ d ≤ W, EpochSafe A T W i d s ∧ epochEnd A T W i d s ∈ Y (i + 1)

/-- **The carried-forward state is safe in every epoch.** -/
theorem run_safe {A : Agent S} {T W : ℕ} {Y : ℕ → Set S} (hC : Cert A T W Y) {s₀ : S}
    (h0 : s₀ ∈ Y 0) {ds : ℕ → ℕ} (hd : ∀ i, ds i ≤ W) :
    ∀ i, run A T W ds s₀ i ∈ Y i ∧ EpochSafe A T W i (ds i) (run A T W ds s₀ i) := by
  have hY : ∀ i, run A T W ds s₀ i ∈ Y i := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih => exact (hC i _ ih (ds i) (hd i)).2
  exact fun i => ⟨hY i, (hC i _ (hY i) (ds i) (hd i)).1⟩

/-- **A robust invariant set is a certificate.** -/
theorem cert_of_robust {A : Agent S} (T W : ℕ) {Y : Set S} (hK : ∀ i, Y ⊆ A.K i)
    (hh : ∀ i, Set.MapsTo (A.hold i) Y Y) (hb : ∀ i, Set.MapsTo (A.blind i) Y Y) :
    Cert A T W (fun _ => Y) := by
  intro i s hs d _
  have q : (A.hold i)^[T] s ∈ Y := (hh i).iterate T hs
  have b : (A.blind i)^[d] ((A.hold i)^[T] s) ∈ Y := (hb i).iterate d q
  refine ⟨⟨fun k _ => hK i ((hh i).iterate k hs), fun k _ => hK (i + 1) ((hb i).iterate k q),
    fun k _ => hK (i + 1) ((hh (i + 1)).iterate k b)⟩, ?_⟩
  exact (hh (i + 1)).iterate (W - d) b

variable {Ω : Type*} [Fintype Ω]

/-- Detection only (no false alarm, alarm within `W`) in one block. -/
theorem cp_detect {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω)
    (hsμ : ∑ ω, μ ω = 1) (hsν : ∑ ω, ν ω = 1) (L : ℝ) (T W : ℕ) :
    1 - (T + 1) * exp (-L) - exp (L / 2) * bc μ ν ^ W ≤
      probCP ν μ (fun (a : Fin T → Ω) (b : Fin W → Ω) =>
        ¬ calarm μ ν L T 0 a ∧ calarm μ ν L W (cstate μ ν T 0 a) b) := by
  set ε := exp (L / 2) * bc μ ν ^ W
  have hε : 0 ≤ ε := mul_nonneg (exp_pos _).le (pow_nonneg (bc_nonneg fun ω => (hμ ω).le) _)
  rw [probCP_eq]
  have hpt : ∀ a : Fin T → Ω, (∏ i, ν (a i)) * ((if ¬ calarm μ ν L T 0 a then 1 else 0) * (1 - ε))
      ≤ (∏ i, ν (a i)) * prob μ (fun b : Fin W → Ω =>
          ¬ calarm μ ν L T 0 a ∧ calarm μ ν L W (cstate μ ν T 0 a) b) :=
    fun a => by
      refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg (fun ω => (hν ω).le) a)
      by_cases ha : calarm μ ν L T 0 a
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr ha)), zero_mul]
        exact prob_nonneg (fun ω => (hμ ω).le) _
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ha), one_mul]
        exact (cusum_detect (fun ω => (hμ ω).le) hsμ L W
          (cstate_nonneg (μ := μ) (ν := ν) T 0 a le_rfl)).trans
          (prob_mono (fun ω => (hμ ω).le) fun b hb => ⟨ha, hb⟩)
  have hsum := sum_le_sum fun a (_ : a ∈ univ) => hpt a
  have e : ∑ a : Fin T → Ω, (∏ i, ν (a i)) * ((if ¬ calarm μ ν L T 0 a then 1 else 0) * (1 - ε))
      = (1 - ε) * prob ν (fun a : Fin T → Ω => ¬ calarm μ ν L T 0 a) := by
    unfold prob; rw [mul_sum]; exact sum_congr rfl fun a _ => by ring_nf
  rw [e, prob_compl hsν] at hsum
  have hf := cusum_false hμ hν hsμ hsν L T 0
  rw [zero_sub] at hf
  have hp0 := prob_nonneg (fun ω => (hν ω).le) (calarm μ ν L T 0)
  set q := prob ν (calarm μ ν L T 0)
  nlinarith [mul_nonneg hε hp0]

theorem probMulti_mono {m T W : ℕ} {ν μ : Fin m → Ω → ℝ} (hν : ∀ i ω, 0 ≤ ν i ω)
    (hμ : ∀ i ω, 0 ≤ μ i ω) {E F : (Fin m → (Fin T → Ω) × (Fin W → Ω)) → Prop}
    (h : ∀ x, E x → F x) : probMulti ν μ E ≤ probMulti ν μ F := by
  unfold probMulti
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_
    (prod_nonneg fun i _ => mul_nonneg (weight_nonneg (hν i) _) (weight_nonneg (hμ i) _))
  by_cases hE : E x
  · simp [hE, h x hE]
  · simp only [hE, ite_false]; split_ifs <;> norm_num

/-- Alarm delays read off the outcomes, epoch by epoch. -/
noncomputable def delays {m T W : ℕ} (μ ν : Fin m → Ω → ℝ) (L : Fin m → ℝ)
    (x : Fin m → (Fin T → Ω) × (Fin W → Ω)) (i : ℕ) : ℕ :=
  if h : i < m then
    ctime (μ ⟨i, h⟩) (ν ⟨i, h⟩) (L ⟨i, h⟩) W (cstate (μ ⟨i, h⟩) (ν ⟨i, h⟩) T 0 (x ⟨i, h⟩).1)
      (x ⟨i, h⟩).2
  else 0

omit [Fintype Ω] in
theorem delays_le {m T W : ℕ} (μ ν : Fin m → Ω → ℝ) (L : Fin m → ℝ)
    (x : Fin m → (Fin T → Ω) × (Fin W → Ω)) (i : ℕ) : delays μ ν L x i ≤ W := by
  unfold delays
  split_ifs
  · exact ctime_le _ _ _
  · exact Nat.zero_le _

/-- **One agent, state carried forward through `m` detected changes.** -/
theorem chain_survive {m T W : ℕ} {μ ν : Fin m → Ω → ℝ} (hμ : ∀ i ω, 0 < μ i ω)
    (hν : ∀ i ω, 0 < ν i ω) (hsμ : ∀ i, ∑ ω, μ i ω = 1) (hsν : ∀ i, ∑ ω, ν i ω = 1)
    (L : Fin m → ℝ) {A : Agent S} {Y : ℕ → Set S} (hC : Cert A T W Y) {s₀ : S} (h0 : s₀ ∈ Y 0) :
    1 - ∑ i, ((T + 1) * exp (-L i) + exp (L i / 2) * bc (μ i) (ν i) ^ W) ≤
      probMulti ν μ (fun x : Fin m → (Fin T → Ω) × (Fin W → Ω) => ∀ i : Fin m,
        (¬ calarm (μ i) (ν i) (L i) T 0 (x i).1 ∧
          calarm (μ i) (ν i) (L i) W (cstate (μ i) (ν i) T 0 (x i).1) (x i).2) ∧
        EpochSafe A T W i (delays μ ν L x i) (run A T W (delays μ ν L x) s₀ i)) := by
  have hsafe := fun x : Fin m → (Fin T → Ω) × (Fin W → Ω) => run_safe hC h0 (delays_le μ ν L x)
  refine le_trans ?_ (probMulti_mono (fun i ω => (hν i ω).le) (fun i ω => (hμ i ω).le)
    (E := fun x => ∀ i : Fin m, (fun i a b => ¬ calarm (μ i) (ν i) (L i) T 0 a ∧
      calarm (μ i) (ν i) (L i) W (cstate (μ i) (ν i) T 0 a) b) i (x i).1 (x i).2)
    fun x hx i => ⟨hx i, (hsafe x i).2⟩)
  rw [multi_factor ν μ (fun i a b => ¬ calarm (μ i) (ν i) (L i) T 0 a ∧
    calarm (μ i) (ν i) (L i) W (cstate (μ i) (ν i) T 0 a) b)]
  refine one_sub_sum_le_prod univ
    (fun i => probCP_nonneg (fun ω => (hν i ω).le) (fun ω => (hμ i ω).le) _)
    (fun i => add_nonneg (by positivity)
      (mul_nonneg (exp_pos _).le (pow_nonneg (bc_nonneg fun ω => (hμ i ω).le) _)))
    (fun i => ?_)
  have := cp_detect (hμ i) (hν i) (hsμ i) (hsν i) (L i) T W
  linarith

/-- **Calibration with a known horizon bound:** the threshold uses `T_max`, not `T`. -/
theorem change_point_horizon {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω)
    (hsμ : ∑ ω, μ ω = 1) (hsν : ∑ ω, ν ω = 1) {α : ℝ} (hα : 0 < α) {T Tmax : ℕ}
    (hT : T ≤ Tmax) (W : ℕ) :
    1 - α - exp (log ((Tmax + 1) / α) / 2) * bc μ ν ^ W ≤
      probCP ν μ (fun (a : Fin T → Ω) (b : Fin W → Ω) =>
        ¬ calarm μ ν (log ((Tmax + 1) / α)) T 0 a ∧
          calarm μ ν (log ((Tmax + 1) / α)) W (cstate μ ν T 0 a) b) := by
  have h := cp_detect hμ hν hsμ hsν (log ((Tmax + 1) / α)) T W
  have hT1 : (0 : ℝ) < Tmax + 1 := by positivity
  have e : (Tmax + 1) * exp (-log ((Tmax + 1) / α)) = α := by
    rw [exp_neg, exp_log (div_pos hT1 hα)]; field_simp
  have hle : ((T : ℝ) + 1) * exp (-log ((Tmax + 1) / α)) ≤
      (Tmax + 1) * exp (-log ((Tmax + 1) / α)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hT 1) (exp_pos _).le
  linarith

/-! ### An instance: `upkeepSys` without decay, fixed capacity, error feedback -/

/-- One step in a world with demand `w` by an agent that believes the demand is `v`:
answer `v + e` (clipped by capacity), keep capacity `rb`. -/
noncomputable def dstep (X κ g p : ℝ) (c : ℝ → ℝ) (rb : ℝ) (hρ : 0 ≤ rb) (w v : ℝ)
    (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (upkeepSys 0 w X κ g p c).F s (v + s.1, ⟨rb, hρ⟩) ()

/-- The instance agent over a demand sequence `v`. -/
noncomputable def dagent (X κ g p : ℝ) (c : ℝ → ℝ) (rb : ℝ) (hρ : 0 ≤ rb) (v : ℕ → ℝ) :
    Agent (ℝ × ℝ × ℝ) where
  hold i := dstep X κ g p c rb hρ (v i) (v i)
  blind i := dstep X κ g p c rb hρ (v (i + 1)) (v i)
  K i := (upkeepSys 0 (v i) X κ g p c).K

/-- The robust set. -/
def dY (δ rb : ℝ) : Set (ℝ × ℝ × ℝ) := {s | |s.1| ≤ δ ∧ 0 ≤ s.2.1 ∧ s.2.2 = rb}

theorem dstep_maps {X κ g p : ℝ} {c : ℝ → ℝ} {rb δ : ℝ} (hρ : 0 ≤ rb) (hκ : 0 ≤ κ)
    (hg : κ * rb + c rb ≤ g) {w v : ℝ} (hv : |v| + δ ≤ rb) (hwv : |w - v| ≤ δ) :
    Set.MapsTo (dstep X κ g p c rb hρ w v) (dY δ rb) (dY δ rb) := by
  rintro ⟨e, R, r⟩ ⟨he, hR, rfl⟩
  have hu : |v + e| ≤ r := (abs_add_le v e).trans (by linarith)
  simp only [dstep, F_eq, clip_of_abs_le hu, dY, Set.mem_ofPred_eq, sub_self, max_self,
    mul_zero, sub_zero, one_mul]
  refine ⟨?_, ?_, trivial⟩
  · rw [show e + w - (v + e) = w - v by ring]; exact hwv
  · nlinarith [mul_le_mul_of_nonneg_left hu hκ]

theorem robust_instance {X κ g p : ℝ} {c : ℝ → ℝ} {rb δ : ℝ} (hρ : 0 ≤ rb) (hκ : 0 ≤ κ)
    (hg : κ * rb + c rb ≤ g) (hδX : δ ≤ X) {v : ℕ → ℝ} (hv : ∀ i, |v i| + δ ≤ rb)
    (hjump : ∀ i, |v (i + 1) - v i| ≤ δ) (T W : ℕ) :
    Cert (dagent X κ g p c rb hρ v) T W (fun _ => dY δ rb) := by
  have hδ : ∀ i, 0 ≤ δ := fun i => le_trans (abs_nonneg _) (hjump i)
  refine cert_of_robust T W (fun i s hs => ?_) (fun i => ?_) (fun i => ?_)
  · obtain ⟨he, hR, h⟩ := hs
    exact ⟨he.trans hδX, hR, h ▸ hρ⟩
  · exact dstep_maps (X := X) hρ hκ hg (hv i) (by simpa using hδ 0)
  · exact dstep_maps (X := X) hρ hκ hg (hv i) (hjump i)

/-- **The instance satisfies the chain theorem.** -/
theorem instance_chain {m T W : ℕ} {μ ν : Fin m → Ω → ℝ} (hμ : ∀ i ω, 0 < μ i ω)
    (hν : ∀ i ω, 0 < ν i ω) (hsμ : ∀ i, ∑ ω, μ i ω = 1) (hsν : ∀ i, ∑ ω, ν i ω = 1)
    (L : Fin m → ℝ) {X κ g p : ℝ} {c : ℝ → ℝ} {rb δ : ℝ} (hρ : 0 ≤ rb) (hκ : 0 ≤ κ)
    (hg : κ * rb + c rb ≤ g) (hδX : δ ≤ X) {v : ℕ → ℝ} (hv : ∀ i, |v i| + δ ≤ rb)
    (hjump : ∀ i, |v (i + 1) - v i| ≤ δ) {s₀ : ℝ × ℝ × ℝ} (h0 : s₀ ∈ dY δ rb) :
    1 - ∑ i, ((T + 1) * exp (-L i) + exp (L i / 2) * bc (μ i) (ν i) ^ W) ≤
      probMulti ν μ (fun x : Fin m → (Fin T → Ω) × (Fin W → Ω) => ∀ i : Fin m,
        (¬ calarm (μ i) (ν i) (L i) T 0 (x i).1 ∧
          calarm (μ i) (ν i) (L i) W (cstate (μ i) (ν i) T 0 (x i).1) (x i).2) ∧
        EpochSafe (dagent X κ g p c rb hρ v) T W i (delays μ ν L x i)
          (run (dagent X κ g p c rb hρ v) T W (delays μ ν L x) s₀ i)) :=
  chain_survive hμ hν hsμ hsν L (robust_instance hρ hκ hg hδX hv hjump T W) h0

/-- **In the instance detection is not needed:** playing the old policy forever is safe. -/
theorem instance_no_detection {X κ g p : ℝ} {c : ℝ → ℝ} {rb δ : ℝ} (hρ : 0 ≤ rb) (hκ : 0 ≤ κ)
    (hg : κ * rb + c rb ≤ g) (hδX : δ ≤ X) {v₀ w : ℝ} (hv : |v₀| + δ ≤ rb) (hwv : |w - v₀| ≤ δ)
    {s : ℝ × ℝ × ℝ} (hs : s ∈ dY δ rb) (k : ℕ) :
    (dstep X κ g p c rb hρ w v₀)^[k] s ∈ (upkeepSys 0 w X κ g p c).K := by
  have h := (dstep_maps (X := X) (p := p) hρ hκ hg hv hwv).iterate k hs
  exact ⟨h.1.trans hδX, h.2.1, le_of_le_of_eq hρ h.2.2.symm⟩

end OWRV.AgentChain
