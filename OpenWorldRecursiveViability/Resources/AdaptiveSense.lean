/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.Integrated

/-!
# Choosing when to sense; no adaptive policy does much better

Two gaps left by `Integrated`.

**Choosing when to sense.** Sensing costs `σ` each time it is used. The agent senses once every
`q + 1` steps and runs blind in between (`stepS`, `blk`). A block of `q + 1` steps is exactly one step
of the `Integrated` model with rescaled parameters (`blk_eq`, `blockAgent_eq`), so the same failure
bound holds at sensing times (`sense_survival`), and states between sensing times are safe whenever
the two ends are (`between_safe`). Too dense and too sparse both fail:
* `dense_fails`: if one step's income does not cover upkeep plus `σ`, sensing every step drains the
  reserve even with matched capacity;
* `sparse_fails`: after a rise in demand the first new observation comes `q + 1` steps later; if the
  unmet demand of that block exceeds `X`, the agent fails whatever the detector does.
Instance (`inst_dense_fails`, `inst_period_two`, `inst_sparse_fails`): every step fails, every second
step has the bound, every `2W + 3`-th step or rarer fails.

**Best adaptive policy.** A policy may switch capacity at any time, as any function of the
observation history. Under the same convention as the detector (a switch in the unchanged world is a
false alarm, i.e. failure), `test_lower` shows for every such rule
`P_μ(switch within n) + P_ν(no switch within n) ≥ ρ^(2n) / 2`, where `ρ` is a lower bound on the
per-step Bhattacharyya coefficient. If `n + 1` steps without switching are fatal in the changed world
(`adaptive_lower`), no policy has total failure below `ρ^(2n)/2`. The detector of `Integrated` reaches
`1/A + √(A(T+1)(T+2)) β^(W+1)` with `β` an upper bound on the same coefficient. Both decay
exponentially in the window; the exponents differ (`ρ²` against `β`), so the detector is not shown to
be optimal, only within this gap of it.

Not covered: sensing on a fixed period (not on a schedule adapted to the history); changes aligned
with sensing times; the lower bound is for one change, two worlds. Statements about the model.
-/

namespace OWRV.AdaptiveSense

open Finset Real OWRV.AgentChain OWRV.AnytimeChain OWRV.Integrated

/-! ### Any policy: lower bound -/

section Lower

variable {Ω : Type*} [Fintype Ω]

/-- Probability under `μ` that the rule fires within `n` further observations. -/
noncomputable def fireP (μ : List Ω → Ω → ℝ) (stop : List Ω → Bool) : ℕ → List Ω → ℝ
  | 0, h => if stop h then 1 else 0
  | n + 1, h => if stop h then 1 else ∑ ω, μ h ω * fireP μ stop n (ω :: h)

/-- Probability under `ν` that the rule does not fire within `n` further observations. -/
noncomputable def quietP (ν : List Ω → Ω → ℝ) (stop : List Ω → Bool) : ℕ → List Ω → ℝ
  | 0, h => if stop h then 0 else 1
  | n + 1, h => if stop h then 0 else ∑ ω, ν h ω * quietP ν stop n (ω :: h)

theorem hm_le_left {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : p * q / (p + q) ≤ p := by
  rw [div_le_iff₀ (by linarith)]; nlinarith

theorem hm_le_right {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : p * q / (p + q) ≤ q := by
  rw [div_le_iff₀ (by linarith)]; nlinarith

/-- **Any test, weighted form:** for every rule and weights `p, q > 0`,
`p · P_μ(fire) + q · P_ν(quiet) ≥ ρ^(2n) · pq/(p+q)`. -/
theorem test_lower_w {μ ν : List Ω → Ω → ℝ} (hμ : ∀ h ω, 0 < μ h ω) (hν : ∀ h ω, 0 < ν h ω)
    (hμ1 : ∀ h, ∑ ω, μ h ω = 1) (hν1 : ∀ h, ∑ ω, ν h ω = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρ : ∀ h, ρ ≤ ∑ ω, sqrt (μ h ω * ν h ω)) (stop : List Ω → Bool) (n : ℕ) :
    ∀ (h : List Ω) (p q : ℝ), 0 < p → 0 < q →
      ρ ^ (2 * n) * (p * q / (p + q)) ≤ p * fireP μ stop n h + q * quietP ν stop n h := by
  have hpow : ∀ k : ℕ, ρ ^ k ≤ 1 := fun k => pow_le_one₀ hρ0 hρ1
  have hpow0 : ∀ k : ℕ, 0 ≤ ρ ^ k := fun k => pow_nonneg hρ0 k
  induction n with
  | zero =>
    intro h p q hp hq
    simp only [fireP, quietP, mul_zero, pow_zero, one_mul]
    cases stop h
    · simp; exact hm_le_right hp hq
    · simp; exact hm_le_left hp hq
  | succ n ih =>
    intro h p q hp hq
    simp only [fireP, quietP]
    cases hs : stop h
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hstep : ∀ ω, ρ ^ (2 * n) * (p * μ h ω * (q * ν h ω) / (p * μ h ω + q * ν h ω)) ≤
          p * μ h ω * fireP μ stop n (ω :: h) + q * ν h ω * quietP ν stop n (ω :: h) :=
        fun ω => ih (ω :: h) _ _ (mul_pos hp (hμ h ω)) (mul_pos hq (hν h ω))
      have hsum := sum_le_sum fun ω (_ : ω ∈ univ) => hstep ω
      rw [← mul_sum] at hsum
      have hg : ∀ ω ∈ (univ : Finset Ω), 0 < p * μ h ω + q * ν h ω :=
        fun ω _ => by have := hμ h ω; have := hν h ω; positivity
      have hsed := sq_sum_div_le_sum_sq_div univ
        (fun ω => sqrt (p * q) * sqrt (μ h ω * ν h ω)) hg
      have hf2 : ∀ ω, (sqrt (p * q) * sqrt (μ h ω * ν h ω)) ^ 2 / (p * μ h ω + q * ν h ω) =
          p * μ h ω * (q * ν h ω) / (p * μ h ω + q * ν h ω) := by
        intro ω
        rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by have := hμ h ω; have := hν h ω; positivity)]
        ring_nf
      simp only [hf2] at hsed
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, hμ1, hν1, mul_one, mul_one, mul_pow,
        sq_sqrt (by positivity)] at hsed
      have hbc : ρ ^ 2 ≤ (∑ ω, sqrt (μ h ω * ν h ω)) ^ 2 := pow_le_pow_left₀ hρ0 (hρ h) 2
      have hpq : 0 ≤ p * q / (p + q) := by positivity
      have key : ρ ^ 2 * (p * q / (p + q)) ≤
          ∑ ω, p * μ h ω * (q * ν h ω) / (p * μ h ω + q * ν h ω) := by
        refine le_trans ?_ hsed
        rw [mul_div_assoc', div_le_div_iff_of_pos_right (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left hbc (by positivity : (0 : ℝ) ≤ p * q)]
      calc ρ ^ (2 * (n + 1)) * (p * q / (p + q))
          = ρ ^ (2 * n) * (ρ ^ 2 * (p * q / (p + q))) := by ring
        _ ≤ ρ ^ (2 * n) * ∑ ω, p * μ h ω * (q * ν h ω) / (p * μ h ω + q * ν h ω) :=
            mul_le_mul_of_nonneg_left key (hpow0 _)
        _ ≤ _ := hsum
        _ = p * ∑ ω, μ h ω * fireP μ stop n (ω :: h) + q * ∑ ω, ν h ω * quietP ν stop n (ω :: h) := by
            rw [sum_add_distrib, mul_sum, mul_sum]; congr 1 <;> refine sum_congr rfl fun ω _ => ?_ <;> ring
    · simp only [↓reduceIte, mul_one, mul_zero, add_zero]
      calc ρ ^ (2 * (n + 1)) * (p * q / (p + q)) ≤ 1 * p :=
            mul_le_mul (hpow _) (hm_le_left hp hq) (by positivity) zero_le_one
        _ = p := one_mul p

/-- **Any test:** `P_μ(fire within n) + P_ν(quiet for n) ≥ ρ^(2n) / 2`. -/
theorem test_lower {μ ν : List Ω → Ω → ℝ} (hμ : ∀ h ω, 0 < μ h ω) (hν : ∀ h ω, 0 < ν h ω)
    (hμ1 : ∀ h, ∑ ω, μ h ω = 1) (hν1 : ∀ h, ∑ ω, ν h ω = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρ : ∀ h, ρ ≤ ∑ ω, sqrt (μ h ω * ν h ω)) (stop : List Ω → Bool) (n : ℕ) (h : List Ω) :
    ρ ^ (2 * n) / 2 ≤ fireP μ stop n h + quietP ν stop n h := by
  have := test_lower_w hμ hν hμ1 hν1 hρ0 hρ1 hρ stop n h 1 1 one_pos one_pos
  norm_num at this ⊢; linarith

/-- **No adaptive policy escapes:** in the `Integrated` dynamics, if demand rises from `v₀` to `v₁`
and `n + 1` steps at the old capacity are fatal, then for every switching rule (any function of the
history), false switches in the unchanged world plus missed switches in the changed world have
probability at least `ρ^(2n)/2`, and a missed switch is fatal. -/
theorem adaptive_lower (P : Params) {μ ν : List Ω → Ω → ℝ} (hμ : ∀ h ω, 0 < μ h ω)
    (hν : ∀ h ω, 0 < ν h ω) (hμ1 : ∀ h, ∑ ω, μ h ω = 1) (hν1 : ∀ h, ∑ ω, ν h ω = 1) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ : ∀ h, ρ ≤ ∑ ω, sqrt (μ h ω * ν h ω))
    {v₀ v₁ : ℝ} {m n : ℕ} {s : ℝ × ℝ} (hup : v₀ < v₁) (hfatal : P.X < s.1 + (n + 1) * (v₁ - v₀))
    (stop : List Ω → Bool) :
    ρ ^ (2 * n) / 2 ≤ fireP μ stop n [] + quietP ν stop n [] ∧
      (stepI P v₀ v₁ m)^[n + 1] s ∉ Kset P := by
  refine ⟨test_lower hμ hν hμ1 hν1 hρ0 hρ1 hρ stop n [], fun hK => ?_⟩
  have h1 := (abs_le.mp hK.1).2
  rw [iter_e_short hup] at h1
  push_cast at h1
  linarith

end Lower

/-! ### Choosing how often to sense -/

variable {P : Params}

/-- One real step, sensing or not. Sensing costs `σ`. -/
noncomputable def stepS (P : Params) (k v : ℝ) (m : ℕ) (sense : Bool) (s : ℝ × ℝ) : ℝ × ℝ :=
  (if v ≤ k then 0 else s.1 + (v - k),
    s.2 + (P.G v - P.κ * k - P.c * m - if sense then P.σ else 0))

/-- One sensing period: `q` blind steps, then one sensing step. -/
noncomputable def blk (P : Params) (q : ℕ) (k v : ℝ) (m : ℕ) : ℝ × ℝ → ℝ × ℝ :=
  stepS P k v m true ∘ (stepS P k v m false)^[q]

/-- The `Integrated` parameters for one block of `q + 1` real steps. -/
noncomputable def blockP (P : Params) (q : ℕ) : Params where
  v i := ((q : ℝ) + 1) * P.v i
  n := P.n
  G w := ((q : ℝ) + 1) * P.G (w / ((q : ℝ) + 1))
  κ := P.κ
  c := ((q : ℝ) + 1) * P.c
  σ := P.σ
  X := P.X

theorem iterS_r {k v : ℝ} {m : ℕ} (s : ℝ × ℝ) (j : ℕ) :
    ((stepS P k v m false)^[j] s).2 = s.2 + j * (P.G v - P.κ * k - P.c * m) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']; simp only [stepS, ih]; simp; ring

theorem iterS_e {k v : ℝ} {m : ℕ} (hv : k < v) (s : ℝ × ℝ) (j : ℕ) :
    ((stepS P k v m false)^[j] s).1 = s.1 + j * (v - k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simp only [stepS, not_le.mpr hv, ↓reduceIte, ih]; push_cast; ring

/-- **A sensing period is one `Integrated` step** with rescaled parameters. -/
theorem blk_eq (q : ℕ) (k v : ℝ) (m : ℕ) (s : ℝ × ℝ) :
    blk P q k v m s = stepI (blockP P q) (((q : ℝ) + 1) * k) (((q : ℝ) + 1) * v) m s := by
  have hq : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hiff : ((q : ℝ) + 1) * v ≤ ((q : ℝ) + 1) * k ↔ v ≤ k := mul_le_mul_iff_of_pos_left hq
  have hdiv : ((q : ℝ) + 1) * v / ((q : ℝ) + 1) = v := by field_simp
  simp only [blk, Function.comp, stepS, stepI, surplus, blockP, hiff, hdiv, iterS_r]
  refine Prod.ext ?_ ?_
  · simp only
    split_ifs with h
    · rfl
    · rw [iterS_e (not_le.mp h)]; ring
  · simp only [↓reduceIte]; ring

/-- The agent that senses once per block. -/
noncomputable def blockAgent (P : Params) (q : ℕ) : Agent (ℝ × ℝ) where
  hold i := blk P q (P.v i) (P.v i) (P.n i)
  blind i := blk P q (P.v i) (P.v (i + 1)) (P.n (i + 1))
  K _ := Kset P

theorem blockAgent_eq (q : ℕ) : blockAgent P q = agent (blockP P q) := by
  unfold blockAgent agent
  congr 1
  · funext i s; exact blk_eq q _ _ _ s
  · funext i s; exact blk_eq q _ _ _ s

/-- **Survival with periodic sensing:** the `Integrated` bound for the block agent, with the
block's budget conditions. -/
theorem sense_survival {Ω : Type*} [Fintype Ω] (q : ℕ) {T₀ W : ℕ} {D : ℝ} (hT : 1 ≤ T₀)
    (hD : ∀ i, |(blockP P q).v (i + 1) - (blockP P q).v i| ≤ D) (hBX : (W + 1 : ℕ) * D ≤ P.X)
    (ha : ∀ i, 0 ≤ a (blockP P q) i)
    (hab : ∀ i, ∀ k ≤ W + 1, 0 ≤ T₀ * a (blockP P q) i + k * b (blockP P q) i)
    {s₀ : ℝ × ℝ} (h0 : |s₀.1| ≤ (W + 1 : ℕ) * D ∧ 0 ≤ s₀.2)
    (es : List (Epoch Ω)) (hes : ∀ e ∈ es, Good e ∧ e.W = W ∧ e.T = T₀) :
    chainL (agentLoss (blockAgent P q) T₀ (W + 1) s₀) es [] [] ≤ (es.map bound).sum := by
  rw [blockAgent_eq]
  exact integrated_survival hT hD hBX ha hab h0 es hes

/-- **Between sensing times:** if a block starts and ends safe, every state inside it is safe. -/
theorem between_safe (hσ : 0 ≤ P.σ) {q : ℕ} {k v : ℝ} {m : ℕ} {s : ℝ × ℝ} (hs : s ∈ Kset P)
    (he : blk P q k v m s ∈ Kset P) {j : ℕ} (hj : j ≤ q) :
    (stepS P k v m false)^[j] s ∈ Kset P := by
  have hj' : (j : ℝ) ≤ q := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hend := he
  simp only [Kset, Set.mem_ofPred_eq, blk, Function.comp, stepS] at hend
  rw [iterS_r] at hend
  simp only [↓reduceIte] at hend
  obtain ⟨he1, he2⟩ := hend
  refine ⟨?_, ?_⟩
  · rcases le_or_gt v k with hv | hv
    · cases j with
      | zero => exact hs.1
      | succ j =>
        rw [Function.iterate_succ_apply']; simp only [stepS, hv, ↓reduceIte, abs_zero]
        exact (abs_nonneg _).trans hs.1
    · rw [iterS_e hv]
      simp only [not_le.mpr hv, ↓reduceIte, iterS_e hv] at he1
      have hs1 := abs_le.mp hs.1; have h1 := abs_le.mp he1
      rw [abs_le]; constructor <;> nlinarith
  · rw [iterS_r]
    have := hs.2
    rcases le_or_gt 0 (P.G v - P.κ * k - P.c * m) with h | h
    · positivity
    · nlinarith

/-- **Sensing every step can be too expensive:** if one step's income does not cover upkeep plus
`σ`, the reserve runs out even with matched capacity. -/
theorem dense_fails {i : ℕ} (ha : a P i < 0) (s : ℝ × ℝ) :
    ∃ k, ((agent P).hold i)^[k] s ∉ (agent P).K i := by
  obtain ⟨k, hk⟩ := exists_nat_gt (s.2 / (-a P i))
  refine ⟨k, fun h => ?_⟩
  have h2 := h.2
  change 0 ≤ ((stepI P (P.v i) (P.v i) (P.n i))^[k] s).2 at h2
  rw [iter_r] at h2
  rw [div_lt_iff₀ (by linarith)] at hk
  unfold a at hk
  linarith

/-- **Sensing too rarely fails:** after a rise in demand, the first new observation comes one block
later; if that block's unmet demand exceeds `X`, the agent fails whatever the detector does. -/
theorem sparse_fails {q : ℕ} {k v : ℝ} {m : ℕ} (hv : k < v) {s : ℝ × ℝ}
    (hX : P.X < s.1 + ((q : ℝ) + 1) * (v - k)) : blk P q k v m s ∉ Kset P := by
  intro h
  have h1 := (abs_le.mp h.1).2
  simp only [blk, Function.comp, stepS, not_le.mpr hv, ↓reduceIte, iterS_e hv] at h1
  linarith

/-! ### Instance: sensing cost `1`, other parameters as in `Integrated.instP` -/

/-- Like `instP` but sensing costs `1` and `X = 2(W+1)`. -/
noncomputable def instS (W : ℕ) : Params where
  v i := if i % 2 = 0 then 0 else 1
  n i := min (i + 1) 3
  G w := 1 + 2 * w
  κ := 1
  c := 1 / 10
  σ := 1
  X := 2 * (W + 1)

theorem instS_v (W i : ℕ) : 0 ≤ (instS W).v i ∧ (instS W).v i ≤ 1 := by
  simp only [instS]; split_ifs <;> norm_num

theorem instS_n (W i : ℕ) : ((instS W).n i : ℝ) ≤ 3 := by
  simp only [instS]; exact_mod_cast min_le_right _ _

/-- **Instance, every step:** sensing every step drains the reserve in the first epoch. -/
theorem inst_dense_fails (W : ℕ) (s : ℝ × ℝ) :
    ∃ k, ((agent (instS W)).hold 0)^[k] s ∉ (agent (instS W)).K 0 :=
  dense_fails (by unfold a surplus; simp [instS]) s

/-- **Instance, every second step:** with `T₀ ≥ 4(W+1)`, the bound holds. -/
theorem inst_period_two {Ω : Type*} [Fintype Ω] {T₀ W : ℕ} (hT : 1 ≤ T₀)
    (hTW : 4 * (W + 1) ≤ T₀) (es : List (Epoch Ω))
    (hes : ∀ e ∈ es, Good e ∧ e.W = W ∧ e.T = T₀) :
    chainL (agentLoss (blockAgent (instS W) 1) T₀ (W + 1) ((0 : ℝ), (0 : ℝ))) es [] [] ≤
      (es.map bound).sum := by
  have hG : ∀ w : ℝ, (blockP (instS W) 1).G w = 2 + 2 * w := by
    intro w; simp only [blockP, instS]; push_cast; ring
  have ha : ∀ i, (2 : ℝ) / 5 ≤ a (blockP (instS W) 1) i := by
    intro i
    have := instS_v W i; have := instS_n W i
    unfold a surplus; rw [hG]
    simp only [blockP, instS] at *; push_cast at *
    nlinarith
  have hb : ∀ i, -(8 : ℝ) / 5 ≤ b (blockP (instS W) 1) i := by
    intro i
    have := instS_v W i; have := instS_v W (i + 1); have := instS_n W (i + 1)
    unfold b surplus; rw [hG]
    simp only [blockP, instS] at *; push_cast at *
    nlinarith
  refine sense_survival (D := 2) 1 hT (fun i => ?_) ?_ (fun i => le_trans (by norm_num) (ha i))
    (fun i k hk => ?_) (by simp; positivity) es hes
  · have h1 := instS_v W i; have h2 := instS_v W (i + 1)
    simp only [blockP]; push_cast
    rw [abs_le]; constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  · simp [instS]; ring_nf; rfl
  · have hk' : (k : ℝ) ≤ W + 1 := by exact_mod_cast hk
    have hT' : (4 : ℝ) * (W + 1) ≤ T₀ := by exact_mod_cast hTW
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hT0 : (0 : ℝ) ≤ T₀ := Nat.cast_nonneg T₀
    nlinarith [mul_le_mul_of_nonneg_left (ha i) hT0, mul_le_mul_of_nonneg_left (hb i) hk0]

/-- **Instance, too rarely:** sensing every `q + 1 ≥ 2W + 3` steps, the first rise in demand
(epoch `0` to `1`) is fatal within one block. -/
theorem inst_sparse_fails (W q : ℕ) (hq : 2 * W + 2 < q + 1) (m : ℕ) :
    blk (instS W) q 0 1 m ((0 : ℝ), (0 : ℝ)) ∉ Kset (instS W) := by
  refine sparse_fails (by norm_num) ?_
  simp only [instS]
  have : ((2 * W + 2 : ℕ) : ℝ) < ((q + 1 : ℕ) : ℝ) := by exact_mod_cast hq
  push_cast at this
  linarith

end OWRV.AdaptiveSense
