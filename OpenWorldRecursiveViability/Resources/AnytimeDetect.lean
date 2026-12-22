/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.DetectNecessary

/-!
# Detection with history-dependent observations, anytime false-alarm control

`ChangePoint` and `AgentChain` assume i.i.d. observations and a known bound `T ≤ T_max` on the
quiet period. Here both are dropped.

* Observations may depend on the whole past: before the change they come from `μ h`, after it
  from `ν h`, where `h` is the history (latest first). This covers Markov and higher-order
  dependence, and environments reacting to the agent, as long as the agent's actions are a function
  of past observations.
* The detector is a weighted Shiryaev–Roberts statistic: `M ← (M + w t) · ν h ω / μ h ω`, alarm when
  `M ≥ 1`, with weight `w t = 1 / (A (t+1)(t+2))` for a test started at time `t`.

Results:
* `fa_le`, `fa_anytime`: with no change, the probability of an alarm within `n` steps is at most
  `1/A` **for every `n`** (a finite-horizon Ville inequality for the martingale `M + 1/(A(t+1))`).
* `miss_le`, `miss_first`: after a change, the probability of no alarm within `W + 1` post-change
  observations is at most `√(A(T+1)(T+2)) β^(W+1)`, where `β` bounds the per-step Bhattacharyya
  coefficient `∑ √(μ h ω ν h ω)` uniformly in the history.
* `bad_anytime`: for a change at any time `T`, the probability of a false alarm before it or a miss
  after it is at most `1/A + √(A(T+1)(T+2)) β^(W+1)`. The same detector works for every `T`; the
  price of not knowing a bound on `T` is that the window must grow like `log T / log(1/β)`.
* `outcome_le`: any loss that is zero when the alarm lands inside the window and at most one
  otherwise has expectation at most that bound. With an `AgentChain.Cert` the agent's failure is
  such a loss, so the agent survives with at least the complementary probability.

Probabilities are defined by recursion over the next observation (the law of the absorbed chain),
so no measure theory is needed. Assumptions: finite alphabet, full support of `μ h` and `ν h`, a
uniform `β`. The detector needs to know `μ` and `ν` as functions of the history.
-/

namespace OWRV.AnytimeDetect

open Finset Real

variable {Ω : Type*} [Fintype Ω]

/-- Weight of the test started at time `t`. -/
noncomputable def wt (A : ℝ) (t : ℕ) : ℝ := 1 / (A * ((t : ℝ) + 1) * ((t : ℝ) + 2))

/-- Total weight of the tests not yet started at time `t`. -/
noncomputable def tail (A : ℝ) (t : ℕ) : ℝ := 1 / (A * ((t : ℝ) + 1))

theorem wt_eq {A : ℝ} (hA : 0 < A) (t : ℕ) : wt A t = tail A t - tail A (t + 1) := by
  unfold wt tail; push_cast
  have h1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  field_simp; ring

theorem wt_pos {A : ℝ} (hA : 0 < A) (t : ℕ) : 0 < wt A t := by unfold wt; positivity

theorem tail_nonneg {A : ℝ} (hA : 0 < A) (t : ℕ) : 0 ≤ tail A t := by unfold tail; positivity

/-- One update of the statistic after observing `ω` at history `h`. -/
noncomputable def upd (μ ν : List Ω → Ω → ℝ) (A : ℝ) (h : List Ω) (M : ℝ) (ω : Ω) : ℝ :=
  (M + wt A h.length) * (ν h ω / μ h ω)

/-- Probability under `μ` of an alarm within `n` further observations. -/
noncomputable def faP (μ ν : List Ω → Ω → ℝ) (A : ℝ) : ℕ → List Ω → ℝ → ℝ
  | 0, _, M => if 1 ≤ M then 1 else 0
  | n + 1, h, M => if 1 ≤ M then 1 else ∑ ω, μ h ω * faP μ ν A n (ω :: h) (upd μ ν A h M ω)

/-- Probability under `ν` of no alarm within `n` further observations. -/
noncomputable def missP (μ ν : List Ω → Ω → ℝ) (A : ℝ) : ℕ → List Ω → ℝ → ℝ
  | 0, _, M => if 1 ≤ M then 0 else 1
  | n + 1, h, M => if 1 ≤ M then 0 else ∑ ω, ν h ω * missP μ ν A n (ω :: h) (upd μ ν A h M ω)

/-- Probability of a false alarm in the `T` pre-change observations, or a miss in the `W + 1`
after the change. -/
noncomputable def badP (μ ν : List Ω → Ω → ℝ) (A : ℝ) (W : ℕ) : ℕ → List Ω → ℝ → ℝ
  | 0, h, M => if 1 ≤ M then 1 else missP μ ν A (W + 1) h M
  | T + 1, h, M => if 1 ≤ M then 1 else ∑ ω, μ h ω * badP μ ν A W T (ω :: h) (upd μ ν A h M ω)

variable {μ ν : List Ω → Ω → ℝ} {A : ℝ}

omit [Fintype Ω] in
theorem upd_nonneg (hμ : ∀ h ω, 0 < μ h ω) (hν : ∀ h ω, 0 ≤ ν h ω) (hA : 0 < A) {h : List Ω}
    {M : ℝ} (hM : 0 ≤ M) (ω : Ω) : 0 ≤ upd μ ν A h M ω := by
  unfold upd
  exact mul_nonneg (add_nonneg hM (wt_pos hA _).le) (div_nonneg (hν h ω) (hμ h ω).le)

/-- **Ville, finite horizon, dependent observations:** `faP ≤ M + tail`. -/
theorem fa_le (hA : 0 < A) (hμ : ∀ h ω, 0 < μ h ω) (hν : ∀ h ω, 0 ≤ ν h ω)
    (hsμ : ∀ h, ∑ ω, μ h ω = 1) (hsν : ∀ h, ∑ ω, ν h ω = 1) (n : ℕ) :
    ∀ (h : List Ω) (M : ℝ), 0 ≤ M → faP μ ν A n h M ≤ M + tail A h.length := by
  induction n with
  | zero =>
    intro h M hM
    have := tail_nonneg hA h.length
    simp only [faP]; split_ifs <;> linarith
  | succ n ih =>
    intro h M hM
    have ht := tail_nonneg hA h.length
    simp only [faP]
    split_ifs with h1
    · linarith
    · have hpt : ∀ ω, μ h ω * (upd μ ν A h M ω + tail A (ω :: h).length) =
          (M + wt A h.length) * ν h ω + tail A (h.length + 1) * μ h ω := by
        intro ω
        have := (hμ h ω).ne'
        simp only [upd, List.length_cons]
        field_simp
      calc ∑ ω, μ h ω * faP μ ν A n (ω :: h) (upd μ ν A h M ω)
          ≤ ∑ ω, μ h ω * (upd μ ν A h M ω + tail A (ω :: h).length) :=
            sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
              (ih _ _ (upd_nonneg hμ hν hA hM ω)) (hμ h ω).le
        _ = M + tail A h.length := by
            rw [sum_congr rfl fun ω _ => hpt ω, sum_add_distrib, ← mul_sum, ← mul_sum, hsν, hsμ,
              wt_eq hA]
            ring

/-- **Anytime false-alarm bound:** with no change, an alarm within `n` steps has probability at
most `1/A`, for every `n`. -/
theorem fa_anytime (hA : 0 < A) (hμ : ∀ h ω, 0 < μ h ω) (hν : ∀ h ω, 0 ≤ ν h ω)
    (hsμ : ∀ h, ∑ ω, μ h ω = 1) (hsν : ∀ h, ∑ ω, ν h ω = 1) (n : ℕ) :
    faP μ ν A n [] 0 ≤ 1 / A := by
  have := fa_le hA hμ hν hsμ hsν n [] 0 le_rfl
  simpa [tail] using this

/-- One Bhattacharyya step. -/
theorem bc_step {a b M x c : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) (hx : M * (b / a) ≤ x)
    (hc : 0 ≤ c) : b * (c / sqrt x) ≤ c / sqrt M * sqrt (a * b) := by
  have hm0 : 0 < M * (b / a) := by positivity
  have h1 : sqrt (M * (b / a)) ≤ sqrt x := Real.sqrt_le_sqrt hx
  have h2 : sqrt (M * (b / a)) = sqrt M * sqrt b / sqrt a := by
    rw [Real.sqrt_mul hM.le, Real.sqrt_div hb.le]; ring
  have sa := Real.sqrt_pos.mpr ha
  have sb := Real.sqrt_pos.mpr hb
  have sm := Real.sqrt_pos.mpr hM
  have hbb : b = sqrt b * sqrt b := (Real.mul_self_sqrt hb.le).symm
  rw [h2] at h1
  have hpos : 0 < sqrt M * sqrt b / sqrt a := by positivity
  calc b * (c / sqrt x) = b * c / sqrt x := by ring
    _ ≤ b * c / (sqrt M * sqrt b / sqrt a) :=
        div_le_div_of_nonneg_left (by positivity) hpos h1
    _ = c / sqrt M * sqrt (a * b) := by
        rw [Real.sqrt_mul ha.le]
        conv_lhs => rw [hbb]
        field_simp
        rw [Real.sqrt_sq sb.le]; ring

/-- **Miss bound:** from statistic `M > 0`, no alarm in `n` post-change steps has probability at
most `β^n / √M`. -/
theorem miss_le (hA : 0 < A) (hμ : ∀ h ω, 0 < μ h ω) (hν : ∀ h ω, 0 < ν h ω) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ : ∀ h, ∑ ω, sqrt (μ h ω * ν h ω) ≤ β) (n : ℕ) :
    ∀ (h : List Ω) (M : ℝ), 0 < M → missP μ ν A n h M ≤ β ^ n / sqrt M := by
  induction n with
  | zero =>
    intro h M hM
    simp only [missP, pow_zero]
    split_ifs with h1
    · positivity
    · have : sqrt M ≤ 1 := by
        rw [show (1 : ℝ) = sqrt 1 from Real.sqrt_one.symm]
        exact Real.sqrt_le_sqrt (by linarith)
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hM)]; linarith
  | succ n ih =>
    intro h M hM
    simp only [missP]
    split_ifs with h1
    · positivity
    · have hx : ∀ ω, M * (ν h ω / μ h ω) ≤ upd μ ν A h M ω := fun ω =>
        mul_le_mul_of_nonneg_right (by linarith [wt_pos hA h.length])
          (div_nonneg (hν h ω).le (hμ h ω).le)
      have hxpos : ∀ ω, 0 < upd μ ν A h M ω := fun ω =>
        lt_of_lt_of_le (mul_pos hM (div_pos (hν h ω) (hμ h ω))) (hx ω)
      calc ∑ ω, ν h ω * missP μ ν A n (ω :: h) (upd μ ν A h M ω)
          ≤ ∑ ω, ν h ω * (β ^ n / sqrt (upd μ ν A h M ω)) :=
            sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ih _ _ (hxpos ω)) (hν h ω).le
        _ ≤ ∑ ω, β ^ n / sqrt M * sqrt (μ h ω * ν h ω) :=
            sum_le_sum fun ω _ => bc_step (hμ h ω) (hν h ω) hM (hx ω) (by positivity)
        _ = β ^ n / sqrt M * ∑ ω, sqrt (μ h ω * ν h ω) := by rw [mul_sum]
        _ ≤ β ^ n / sqrt M * β := mul_le_mul_of_nonneg_left (hβ h) (by positivity)
        _ = β ^ (n + 1) / sqrt M := by ring

/-- From any statistic `M ≥ 0` at the change, the weight of the test started at the change time
gives `β^(n+1) / √(w t)`. -/
theorem miss_first (hA : 0 < A) (hμ : ∀ h ω, 0 < μ h ω) (hν : ∀ h ω, 0 < ν h ω) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ : ∀ h, ∑ ω, sqrt (μ h ω * ν h ω) ≤ β) (n : ℕ) (h : List Ω) {M : ℝ}
    (hM : 0 ≤ M) : missP μ ν A (n + 1) h M ≤ β ^ (n + 1) / sqrt (wt A h.length) := by
  have hw := wt_pos hA h.length
  simp only [missP]
  split_ifs with h1
  · positivity
  · have hx : ∀ ω, wt A h.length * (ν h ω / μ h ω) ≤ upd μ ν A h M ω := fun ω =>
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (hν h ω).le (hμ h ω).le)
    have hxpos : ∀ ω, 0 < upd μ ν A h M ω := fun ω =>
      lt_of_lt_of_le (mul_pos hw (div_pos (hν h ω) (hμ h ω))) (hx ω)
    calc ∑ ω, ν h ω * missP μ ν A n (ω :: h) (upd μ ν A h M ω)
        ≤ ∑ ω, ν h ω * (β ^ n / sqrt (upd μ ν A h M ω)) :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
            (miss_le hA hμ hν hβ0 hβ n _ _ (hxpos ω)) (hν h ω).le
      _ ≤ ∑ ω, β ^ n / sqrt (wt A h.length) * sqrt (μ h ω * ν h ω) :=
          sum_le_sum fun ω _ => bc_step (hμ h ω) (hν h ω) hw (hx ω) (by positivity)
      _ = β ^ n / sqrt (wt A h.length) * ∑ ω, sqrt (μ h ω * ν h ω) := by rw [mul_sum]
      _ ≤ β ^ n / sqrt (wt A h.length) * β := mul_le_mul_of_nonneg_left (hβ h) (by positivity)
      _ = β ^ (n + 1) / sqrt (wt A h.length) := by ring

theorem missP_nonneg (hν : ∀ h ω, 0 ≤ ν h ω) (n : ℕ) :
    ∀ (h : List Ω) (M : ℝ), 0 ≤ missP μ ν A n h M := by
  induction n with
  | zero => intro h M; simp only [missP]; split_ifs <;> norm_num
  | succ n ih =>
    intro h M; simp only [missP]; split_ifs
    · exact le_rfl
    · exact sum_nonneg fun ω _ => mul_nonneg (hν h ω) (ih _ _)

/-- **Joint bound, dependent observations:** false alarm before the change or miss after it. -/
theorem bad_le (hA : 0 < A) (hμ : ∀ h ω, 0 < μ h ω) (hν : ∀ h ω, 0 < ν h ω)
    (hsμ : ∀ h, ∑ ω, μ h ω = 1) (hsν : ∀ h, ∑ ω, ν h ω = 1) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ h, ∑ ω, sqrt (μ h ω * ν h ω) ≤ β) (W T : ℕ) :
    ∀ (h : List Ω) (M : ℝ), 0 ≤ M → badP μ ν A W T h M ≤
      M + tail A h.length + β ^ (W + 1) / sqrt (wt A (h.length + T)) := by
  induction T with
  | zero =>
    intro h M hM
    have ht := tail_nonneg hA h.length
    have hS : 0 ≤ β ^ (W + 1) / sqrt (wt A h.length) := by positivity
    simp only [badP, add_zero]
    split_ifs with h1
    · linarith
    · have := miss_first hA hμ hν hβ0 hβ W h hM
      linarith
  | succ T ih =>
    intro h M hM
    have ht := tail_nonneg hA h.length
    have hS : 0 ≤ β ^ (W + 1) / sqrt (wt A (h.length + (T + 1))) := by positivity
    simp only [badP]
    split_ifs with h1
    · linarith
    · set S := β ^ (W + 1) / sqrt (wt A (h.length + (T + 1)))
      have hlen : ∀ ω : Ω, (ω :: h).length + T = h.length + (T + 1) := by
        intro ω; simp only [List.length_cons]; omega
      have hpt : ∀ ω, μ h ω * (upd μ ν A h M ω + tail A (ω :: h).length + S) =
          (M + wt A h.length) * ν h ω + (tail A (h.length + 1) + S) * μ h ω := by
        intro ω
        have := (hμ h ω).ne'
        simp only [upd, List.length_cons]
        field_simp
        ring
      calc ∑ ω, μ h ω * badP μ ν A W T (ω :: h) (upd μ ν A h M ω)
          ≤ ∑ ω, μ h ω * (upd μ ν A h M ω + tail A (ω :: h).length + S) := by
            refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hμ h ω).le
            exact (ih (ω :: h) _ (upd_nonneg hμ (fun h ω => (hν h ω).le) hA hM ω)).trans
              (le_of_eq (by rw [hlen ω]))
        _ = M + tail A h.length + S := by
            rw [sum_congr rfl fun ω _ => hpt ω, sum_add_distrib, ← mul_sum, ← mul_sum, hsν, hsμ,
              wt_eq hA]
            ring

/-- **Anytime detect-and-survive bound** with dependent observations: one detector, every change
time `T`. -/
theorem bad_anytime (hA : 0 < A) (hμ : ∀ h ω, 0 < μ h ω) (hν : ∀ h ω, 0 < ν h ω)
    (hsμ : ∀ h, ∑ ω, μ h ω = 1) (hsν : ∀ h, ∑ ω, ν h ω = 1) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ h, ∑ ω, sqrt (μ h ω * ν h ω) ≤ β) (W T : ℕ) :
    badP μ ν A W T [] 0 ≤
      1 / A + β ^ (W + 1) * sqrt (A * ((T : ℝ) + 1) * ((T : ℝ) + 2)) := by
  have := bad_le hA hμ hν hsμ hsν hβ0 hβ W T [] 0 le_rfl
  have hsq : β ^ (W + 1) / sqrt (wt A T) = β ^ (W + 1) * sqrt (A * ((T : ℝ) + 1) * ((T : ℝ) + 2)) := by
    unfold wt; rw [one_div, Real.sqrt_inv, div_inv_eq_mul]
  simp only [List.length_nil, zero_add, tail, Nat.cast_zero, mul_one] at this
  rw [hsq] at this
  linarith

/-! ### Losses that depend on where the alarm lands -/

/-- Expected loss after the change: `gD d` if the alarm comes after `d` post-change observations,
`gL` if no alarm within `n`. -/
noncomputable def postE (μ ν : List Ω → Ω → ℝ) (A : ℝ) (gD : ℕ → ℝ) (gL : ℝ) :
    ℕ → ℕ → List Ω → ℝ → ℝ
  | 0, d, _, M => if 1 ≤ M then gD d else gL
  | n + 1, d, h, M => if 1 ≤ M then gD d else
      ∑ ω, ν h ω * postE μ ν A gD gL n (d + 1) (ω :: h) (upd μ ν A h M ω)

/-- Expected loss over the whole run: `gF` for a false alarm. -/
noncomputable def outE (μ ν : List Ω → Ω → ℝ) (A : ℝ) (W : ℕ) (gF gL : ℝ) (gD : ℕ → ℝ) :
    ℕ → List Ω → ℝ → ℝ
  | 0, h, M => if 1 ≤ M then gF else postE μ ν A gD gL (W + 1) 0 h M
  | T + 1, h, M => if 1 ≤ M then gF else
      ∑ ω, μ h ω * outE μ ν A W gF gL gD T (ω :: h) (upd μ ν A h M ω)

theorem post_le_miss (hν : ∀ h ω, 0 ≤ ν h ω) {gD : ℕ → ℝ} {gL : ℝ} (hgL : gL ≤ 1) (n : ℕ) :
    ∀ (d : ℕ) (h : List Ω) (M : ℝ), (∀ j ≤ d + n, gD j ≤ 0) →
      postE μ ν A gD gL n d h M ≤ missP μ ν A n h M := by
  induction n with
  | zero =>
    intro d h M hD
    simp only [postE, missP]
    split_ifs
    · exact hD d (by omega)
    · exact hgL
  | succ n ih =>
    intro d h M hD
    simp only [postE, missP]
    split_ifs
    · exact hD d (by omega)
    · exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
        (ih (d + 1) _ _ fun j hj => hD j (by omega)) (hν h ω)

/-- **Losses bounded by the joint bound:** zero loss for an alarm inside the window, at most one
otherwise. -/
theorem outcome_le (hμ : ∀ h ω, 0 < μ h ω) (hν : ∀ h ω, 0 ≤ ν h ω) {W : ℕ} {gF gL : ℝ}
    {gD : ℕ → ℝ} (hgF : gF ≤ 1) (hgL : gL ≤ 1) (hD : ∀ j ≤ W + 1, gD j ≤ 0) (T : ℕ) :
    ∀ (h : List Ω) (M : ℝ), outE μ ν A W gF gL gD T h M ≤ badP μ ν A W T h M := by
  induction T with
  | zero =>
    intro h M
    simp only [outE, badP]
    split_ifs
    · exact hgF
    · exact post_le_miss hν hgL (W + 1) 0 h M fun j hj => hD j (by omega)
  | succ T ih =>
    intro h M
    simp only [outE, badP]
    split_ifs
    · exact hgF
    · exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ih _ _) (hμ h ω).le

/-- **Agent survival with dependent observations, any change time.** If the agent's epoch is safe
for every alarm delay up to `W + 1` (as an `AgentChain.Cert` with window `W + 1` gives), the
expected failure indicator is at most `1/A + √(A(T+1)(T+2)) β^(W+1)`. -/
theorem agent_anytime {S : Type*} {W : ℕ} (Ag : OWRV.AgentChain.Agent S) {T₀ : ℕ} {Y : ℕ → Set S}
    (hC : OWRV.AgentChain.Cert Ag T₀ (W + 1) Y) {i : ℕ} {s : S} (hs : s ∈ Y i)
    [∀ d, Decidable (OWRV.AgentChain.EpochSafe Ag T₀ (W + 1) i d s)]
    (hA : 0 < A) (hμ : ∀ h ω, 0 < μ h ω) (hν : ∀ h ω, 0 < ν h ω)
    (hsμ : ∀ h, ∑ ω, μ h ω = 1) (hsν : ∀ h, ∑ ω, ν h ω = 1) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ h, ∑ ω, sqrt (μ h ω * ν h ω) ≤ β) (T : ℕ) :
    outE μ ν A W 1 1 (fun d => if OWRV.AgentChain.EpochSafe Ag T₀ (W + 1) i d s then 0 else 1)
      T [] 0 ≤ 1 / A + β ^ (W + 1) * sqrt (A * ((T : ℝ) + 1) * ((T : ℝ) + 2)) := by
  refine (outcome_le hμ (fun h ω => (hν h ω).le) le_rfl le_rfl ?_ T [] 0).trans
    (bad_anytime hA hμ hν hsμ hsν hβ0 hβ W T)
  intro j hj
  have := (hC i s hs j hj).1
  simp [this]

end OWRV.AnytimeDetect
