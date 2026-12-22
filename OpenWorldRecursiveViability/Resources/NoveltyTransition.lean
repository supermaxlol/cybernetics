/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.UpkeepKernel

/-!
# Surviving a new demand: detect, buy, pay, stay viable through the transition

The world's drift jumps to a new value `v` (the new demand), for `UpkeepConvex.upkeepSys`
with error `e' = (1 − η) e + v − u`, reserve `R' = R + g − κ|u| − c(ρ) − p·max(ρ' − ρ, 0)`.
The agent holds capacity `ρ₀` and does not yet know the drift has changed. For `w` steps
(its detection delay) it keeps its capacity and answers with all of it (`blind`); then it
knows the new world and plays optimally in it. `Survives w s`: every blind state is safe and
the state at detection is in the new world's kernel.

* `blind_rho`, `blind_R`, `blind_e`, `blind_e_zero`: closed forms of the blind phase.
* **`survives_mono`**: earlier detection never hurts (`Survives w → Survives w'` for `w' ≤ w`),
  so the survivable delays form an initial segment `{0, …, W − 1}`.
* **`deadline`**: if the old capacity is below the new need (`ρ₀ < d = v − η X`, `0 ≤ η ≤ 1`),
  there is a finite detection deadline: no delay at or beyond some `W` is survivable.
  `never_identify`: an agent that never detects the change dies.
* **`edge_no_delay`**: an agent holding its error at the band edge (`e = X`, the lazy optimum of
  `UpkeepKernel`) survives only zero delay: running at the edge leaves no time to notice.
* **`margin_capacity`**: holding the error at `X − h` instead of `X` in the old world needs
  capacity `v₀ − η (X − h)`, i.e. `η h` more (more upkeep); without decay the margin is free.
* **`deadline_zero`** (`η = 0`, `ρ₀ ≤ v`): the blind phase is safe iff `e + w (v − ρ₀) ≤ X` and the
  reserve stays non-negative at both ends; with margin `h` at `ρ₀ = v₀` this is
  `w (v − v₀) ≤ h`: tolerable delay = margin / size of the new demand.
* **`transition_necessary`, `transition_sufficient`**: at detection the agent must afford the
  least response and upkeep (necessary) and, sufficiently, also the purchase `p (d − ρ₀)` of the
  missing capacity (`UpkeepKernel.kern_bracket`); **`transition_iff_free`**: exact when resizing
  is free (`p = 0`).

So the transition is survived iff (i) the change is identified before the deadline set by the
headroom, (ii) the reserve at detection pays for the least response, the upkeep and (up to the
`p (d − ρ₀)` gap of `UpkeepKernel`) the new capacity. The detection delay is a parameter here:
`WatcherSequential` bounds the expected delay of a sequential test by about `log(1/α)/KL`, but
the stochastic coupling of the two is not proved. The blind policy (keep capacity, answer fully)
is one fixed choice, not shown optimal among policies that do not know the change. Statements
about the model only.
-/

namespace OWRV.NoveltyTransition

open OWRV.RecursiveViability OWRV.UpkeepConvex OWRV.UpkeepKernel

variable {η v X κ g p : ℝ} {c : ℝ → ℝ}

/-- One blind step: answer with all of the current capacity, keep it. -/
noncomputable def blindStep (η v κ g : ℝ) (c : ℝ → ℝ) (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1 - η) * s.1 + v - s.2.2, s.2.1 + g - κ * s.2.2 - c s.2.2, s.2.2)

/-- `k` blind steps. -/
noncomputable def blind (η v κ g : ℝ) (c : ℝ → ℝ) (k : ℕ) (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (blindStep η v κ g c)^[k] s

theorem blind_succ (k : ℕ) (s : ℝ × ℝ × ℝ) :
    blind η v κ g c (k + 1) s = blindStep η v κ g c (blind η v κ g c k s) :=
  Function.iterate_succ_apply' _ _ _

/-- A blind step is a step of the system. -/
theorem blindStep_eq_F (s : ℝ × ℝ × ℝ) (hρ : 0 ≤ s.2.2) :
    blindStep η v κ g c s = (upkeepSys η v X κ g p c).F s (s.2.2, ⟨s.2.2, hρ⟩) () := by
  rw [F_eq, clip_of_abs_le (by rw [abs_of_nonneg hρ])]
  simp [blindStep, abs_of_nonneg hρ]

theorem blind_rho (k : ℕ) (s : ℝ × ℝ × ℝ) : (blind η v κ g c k s).2.2 = s.2.2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [blind_succ]; exact ih

theorem blind_R (k : ℕ) (s : ℝ × ℝ × ℝ) :
    (blind η v κ g c k s).2.1 = s.2.1 + k * (g - κ * s.2.2 - c s.2.2) := by
  induction k with
  | zero => simp [blind]
  | succ k ih =>
    rw [blind_succ]; simp only [blindStep]; rw [ih, blind_rho]; push_cast; ring

/-- With decay: the error relaxes geometrically to `e* = (v − ρ₀)/η`. -/
theorem blind_e (hη : η ≠ 0) (k : ℕ) (s : ℝ × ℝ × ℝ) :
    (blind η v κ g c k s).1 =
      (v - s.2.2) / η - (1 - η) ^ k * ((v - s.2.2) / η - s.1) := by
  induction k with
  | zero => simp [blind]
  | succ k ih =>
    rw [blind_succ]; simp only [blindStep]; rw [ih, blind_rho]
    field_simp; ring

/-- Without decay: the error climbs linearly. -/
theorem blind_e_zero (k : ℕ) (s : ℝ × ℝ × ℝ) :
    (blind 0 v κ g c k s).1 = s.1 + k * (v - s.2.2) := by
  induction k with
  | zero => simp [blind]
  | succ k ih =>
    rw [blind_succ]; simp only [blindStep]; rw [ih, blind_rho]; push_cast; ring

/-- Survive a delay of `w` blind steps, then be in the new world's kernel. -/
def Survives (η v X κ g p : ℝ) (c : ℝ → ℝ) (w : ℕ) (s : ℝ × ℝ × ℝ) : Prop :=
  (∀ k ≤ w, blind η v κ g c k s ∈ (upkeepSys η v X κ g p c).K) ∧
    blind η v κ g c w s ∈ Kern (upkeepSys η v X κ g p c)

/-- Zero delay: survival is membership of the new kernel. -/
theorem survives_zero (s : ℝ × ℝ × ℝ) :
    Survives η v X κ g p c 0 s ↔ s ∈ Kern (upkeepSys η v X κ g p c) := by
  refine ⟨fun h => h.2, fun h => ⟨fun k hk => ?_, h⟩⟩
  obtain rfl : k = 0 := Nat.le_zero.mp hk
  exact (kern_inv _).1 h

/-- One step less delay never hurts. -/
theorem survives_pred {w : ℕ} {s : ℝ × ℝ × ℝ} (h : Survives η v X κ g p c (w + 1) s) :
    Survives η v X κ g p c w s := by
  refine ⟨fun k hk => h.1 k (by omega), ?_⟩
  have hK := h.1 w (by omega)
  have hρ : 0 ≤ (blind η v κ g c w s).2.2 := hK.2.2
  refine kern_of_step hK ((blind η v κ g c w s).2.2, ⟨_, hρ⟩) ?_
  rw [← blindStep_eq_F _ hρ, ← blind_succ]; exact h.2

/-- **Earlier detection never hurts.** -/
theorem survives_mono {w w' : ℕ} (hw : w' ≤ w) {s : ℝ × ℝ × ℝ}
    (h : Survives η v X κ g p c w s) : Survives η v X κ g p c w' s := by
  induction hw with
  | refl => exact h
  | step _ ih => exact ih (survives_pred h)

/-- If some blind state leaves the band, every delay at or beyond it is fatal. -/
theorem dead_after {k : ℕ} {s : ℝ × ℝ × ℝ} (hk : X < (blind η v κ g c k s).1) {w : ℕ}
    (hw : k ≤ w) : ¬ Survives η v X κ g p c w s := fun h =>
  absurd (h.1 k hw).1 (by rw [not_le]; exact hk.trans_le (le_abs_self _))

/-- If the old capacity is below the new need, the blind error leaves the band in finite time. -/
theorem blind_exits (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {s : ℝ × ℝ × ℝ} (hgap : s.2.2 < v - η * X) :
    ∃ k : ℕ, X < (blind η v κ g c k s).1 := by
  by_cases hs : s.1 ≤ X
  swap
  · exact ⟨0, by simpa [blind] using not_le.mp hs⟩
  rcases hη0.lt_or_eq with hη | hη
  · set E := (v - s.2.2) / η
    have hE : X < E := by rw [lt_div_iff₀ hη]; linarith
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < (E - X) / (E - s.1) from
      div_pos (by linarith) (by linarith)) (show 1 - η < 1 by linarith)
    refine ⟨k, ?_⟩
    rw [blind_e hη.ne' k s]
    have hpos : 0 < E - s.1 := by linarith
    have : (1 - η) ^ k * (E - s.1) < E - X := by rwa [lt_div_iff₀ hpos] at hk
    linarith
  · subst hη
    obtain ⟨k, hk⟩ := exists_nat_gt ((X - s.1) / (v - s.2.2))
    refine ⟨k, ?_⟩
    rw [blind_e_zero]
    have hpos : 0 < v - s.2.2 := by linarith
    rw [div_lt_iff₀ hpos] at hk
    linarith

/-- **Detection deadline.** If the old capacity is below the new need, there is a delay `W`
beyond which survival is impossible. -/
theorem deadline (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {s : ℝ × ℝ × ℝ} (hgap : s.2.2 < v - η * X) :
    ∃ W : ℕ, ∀ w, W ≤ w → ¬ Survives η v X κ g p c w s := by
  obtain ⟨k, hk⟩ := blind_exits (κ := κ) (g := g) (c := c) hη0 hη1 hgap
  exact ⟨k, fun w hw => dead_after hk hw⟩

/-- **An agent that never identifies the change dies.** -/
theorem never_identify (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {s : ℝ × ℝ × ℝ}
    (hgap : s.2.2 < v - η * X) :
    ∃ k, blind η v κ g c k s ∉ (upkeepSys η v X κ g p c).K := by
  obtain ⟨k, hk⟩ := blind_exits (κ := κ) (g := g) (c := c) hη0 hη1 hgap
  exact ⟨k, fun h => absurd h.1 (by rw [not_le]; exact hk.trans_le (le_abs_self _))⟩

/-- **Running at the edge leaves no time to notice.** -/
theorem edge_no_delay {s : ℝ × ℝ × ℝ} (he : s.1 = X)
    (hgap : s.2.2 < v - η * X) {w : ℕ} (h : Survives η v X κ g p c w s) : w = 0 := by
  by_contra hw
  refine dead_after (k := 1) ?_ (Nat.one_le_iff_ne_zero.mpr hw) h
  show X < (blindStep η v κ g c s).1
  simp only [blindStep, he]; nlinarith

/-- **A margin costs capacity.** The error stays at `X − h` under full answer `ρ` in the world
with drift `v₀` iff `ρ = v₀ − η (X − h)`: `η h` more than at the edge. -/
theorem margin_capacity (v₀ h ρ : ℝ) :
    (1 - η) * (X - h) + v₀ - ρ = X - h ↔ ρ = v₀ - η * X + η * h := by
  constructor <;> intro H <;> linarith

/-- **Without decay: tolerable delay = margin / new demand.** -/
theorem deadline_zero {s : ℝ × ℝ × ℝ} (he : |s.1| ≤ X) (hρ : 0 ≤ s.2.2) (hv : s.2.2 ≤ v)
    (w : ℕ) :
    (∀ k ≤ w, blind 0 v κ g c k s ∈ (upkeepSys 0 v X κ g p c).K) ↔
      s.1 + w * (v - s.2.2) ≤ X ∧ 0 ≤ s.2.1 ∧ 0 ≤ s.2.1 + w * (g - κ * s.2.2 - c s.2.2) := by
  constructor
  · intro h
    have hw := h w le_rfl
    have h0 := h 0 (Nat.zero_le _)
    obtain ⟨hwe, hwR, -⟩ := hw
    rw [blind_e_zero] at hwe
    rw [blind_R] at hwR
    exact ⟨(abs_le.mp hwe).2, by simpa [blind] using h0.2.1, hwR⟩
  · rintro ⟨hX, hR0, hRw⟩ k hk
    have hk' : (k : ℝ) ≤ w := by exact_mod_cast hk
    have hw0 : (0 : ℝ) ≤ w := by positivity
    have hd : 0 ≤ v - s.2.2 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [blind_e_zero, abs_le]
      constructor
      · nlinarith [(abs_le.mp he).1, mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) hd]
      · nlinarith [mul_le_mul_of_nonneg_right hk' hd]
    · rw [blind_R]
      -- linear in k: between the two endpoints
      rcases le_total 0 (g - κ * s.2.2 - c s.2.2) with hr | hr
      · nlinarith [mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) hr]
      · nlinarith [mul_le_mul_of_nonpos_right hk' hr]
    · rw [blind_rho]; exact hρ

/-- **At detection: the least response and upkeep must be affordable** (necessary). -/
theorem transition_necessary (hκ : 0 ≤ κ) (hp : 0 ≤ p) {w : ℕ} {s : ℝ × ℝ × ℝ}
    (h : Survives η v X κ g p c w s) :
    m η v X (blind η v κ g c w s).1 ≤ s.2.2 ∧
      κ * m η v X (blind η v κ g c w s).1 + c s.2.2 ≤ (blind η v κ g c w s).2.1 + g := by
  obtain ⟨-, -, -, hm, hpay⟩ := kern_necessary hκ hp h.2
  rw [blind_rho] at hm hpay
  exact ⟨hm, hpay⟩

/-- **Sufficient:** safe blind phase, and at detection the reserve also pays for the missing
capacity `p (d − ρ₀)`. -/
theorem transition_sufficient (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hd : 0 ≤ v - η * X) (hκ : 0 ≤ κ)
    (hg : κ * (v - η * X) + c (v - η * X) ≤ g) {w : ℕ} {s : ℝ × ℝ × ℝ}
    (hsafe : ∀ k ≤ w, blind η v κ g c k s ∈ (upkeepSys η v X κ g p c).K)
    (hm : m η v X (blind η v κ g c w s).1 ≤ s.2.2)
    (hpay : κ * m η v X (blind η v κ g c w s).1 + c s.2.2 + p * max (v - η * X - s.2.2) 0 ≤
      (blind η v κ g c w s).2.1 + g) :
    Survives η v X κ g p c w s := by
  obtain ⟨he, hR, hρ⟩ := hsafe w le_rfl
  refine ⟨hsafe, kern_sufficient hη0 hη1 hd hκ hg he hR hρ ?_ ?_⟩ <;> rw [blind_rho]
  · exact hm
  · exact hpay

/-- **Exact when resizing is free.** -/
theorem transition_iff_free (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hd : 0 ≤ v - η * X) (hκ : 0 ≤ κ)
    (hg : κ * (v - η * X) + c (v - η * X) ≤ g) (w : ℕ) (s : ℝ × ℝ × ℝ) :
    Survives η v X κ g 0 c w s ↔
      (∀ k ≤ w, blind η v κ g c k s ∈ (upkeepSys η v X κ g 0 c).K) ∧
        m η v X (blind η v κ g c w s).1 ≤ s.2.2 ∧
        κ * m η v X (blind η v κ g c w s).1 + c s.2.2 ≤ (blind η v κ g c w s).2.1 + g := by
  refine ⟨fun h => ⟨h.1, transition_necessary hκ le_rfl h⟩, fun ⟨hs, hm, hpay⟩ =>
    transition_sufficient hη0 hη1 hd hκ hg hs hm (by simpa using hpay)⟩

end OWRV.NoveltyTransition
