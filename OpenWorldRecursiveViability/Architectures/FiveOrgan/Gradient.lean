/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Architectures.FiveOrgan.CoupledAblation

/-!
# The gradient is the budget, not a sixth organ (G16)

The coupled model already requires `cost ≤ income`. Income has to come from somewhere: a system
that draws heat `Q ≥ 0` from a hot reservoir at `T_h` and rejects it at `T_c` can turn at most
the Carnot fraction `η = 1 − T_c/T_h` of it into work.

**Physics input, assumed, not derived:** `income ≤ η · Q`. For chemical or redox life the right
cap is a free-energy flux (`ΔG` times rate), not Carnot. The results are therefore stated for an
abstract budget `G` first (`income ≤ G`), and Carnot is one instance.

* `carnot_nonneg`, `carnot_lt_one`, `carnot_eq_zero_iff`: `0 ≤ η < 1`, and `η = 0` exactly when
  there is no gradient.
* `budget_caps`, `no_budget_no_organs`: with a zero budget, only the configuration with no
  capacities can be viable (every capacity has positive price).
* `no_gradient_no_organs`: the same with Carnot and `T_c = T_h`.
* `hostileAt`, `hostile_survivable_iff`: the hostile world with income `g` has a viable
  configuration exactly when `g ≥ 1/2`, the price of all five.
* `no_gradient_hostile`: with no gradient, nothing survives `hostile`.
* `min_gradient`: for `Q > c > 0`, a budget of `c` is reachable iff `T_h/T_c ≥ Q/(Q − c)`;
  `hostile_min_gradient` is the case `c = 1/2`.
* `gradient_mono`: more income never breaks a viable configuration.

"Where to look" for self-sustaining systems is therefore where gradient × flow covers the price
of the functions that world demands. Which real places meet the bar is EMP?.
-/

namespace OWRV.Gradient
open OWRV.Coupled OWRV.CoupledAblation

/-- Carnot efficiency. -/
noncomputable def carnot (Tc Th : ℝ) : ℝ := 1 - Tc / Th

theorem carnot_nonneg {Tc Th : ℝ} (hc : 0 < Tc) (h : Tc ≤ Th) : 0 ≤ carnot Tc Th := by
  unfold carnot
  have : Tc / Th ≤ 1 := (div_le_one (hc.trans_le h)).2 h
  linarith

theorem carnot_lt_one {Tc Th : ℝ} (hc : 0 < Tc) (h : Tc ≤ Th) : carnot Tc Th < 1 := by
  unfold carnot
  have : 0 < Tc / Th := div_pos hc (hc.trans_le h)
  linarith

theorem carnot_eq_zero_iff {Tc Th : ℝ} (hc : 0 < Tc) (h : Tc ≤ Th) :
    carnot Tc Th = 0 ↔ Tc = Th := by
  have hh : 0 < Th := hc.trans_le h
  unfold carnot
  constructor
  · intro h0
    have : Tc / Th = 1 := by linarith
    rwa [div_eq_one_iff_eq hh.ne'] at this
  · rintro rfl; rw [div_self hc.ne']; ring

/-- Positive prices for every capacity. -/
structure Priced (E : Env) : Prop where
  S : 0 < E.cS
  M : 0 < E.cM
  P : 0 < E.cP
  B : 0 < E.cB
  W : 0 < E.cW

/-- The configuration with nothing switched on. -/
def none : Cfg := ⟨false, false, false, false, false⟩

/-- With priced capacities, a configuration that costs nothing has nothing switched on. -/
theorem cost_nonpos {E : Env} (hp : Priced E) {C : Cfg} (h : cost C E ≤ 0) : C = none := by
  have := hp.S; have := hp.M; have := hp.P; have := hp.B; have := hp.W
  rcases C with ⟨s, m, p, b, w⟩
  cases s <;> cases m <;> cases p <;> cases b <;> cases w <;>
    simp only [cost, none, ite_true, Bool.false_eq_true, ite_false] at h ⊢ <;> linarith

/-- The budget caps the cost of any viable configuration. -/
theorem budget_caps {E : Env} {C : Cfg} {G : ℝ} (hb : E.income ≤ G) (hv : Viable C E) :
    cost C E ≤ G :=
  hv.1.trans hb

/-- **A zero budget pays for nothing.** -/
theorem no_budget_no_organs {E : Env} (hp : Priced E) (hb : E.income ≤ 0) {C : Cfg}
    (hv : Viable C E) : C = none :=
  cost_nonpos hp (budget_caps hb hv)

/-- **No gradient, no organs** (Carnot budget with `T_c = T_h`). -/
theorem no_gradient_no_organs {E : Env} (hp : Priced E) {T Q : ℝ} (hT : 0 < T)
    (hb : E.income ≤ carnot T T * Q) {C : Cfg} (hv : Viable C E) : C = none := by
  have : carnot T T = 0 := (carnot_eq_zero_iff hT le_rfl).2 rfl
  rw [this, zero_mul] at hb
  exact no_budget_no_organs hp hb hv

/-- The hostile world with income `g`. -/
noncomputable def hostileAt (g : ℝ) : Env := mk 1 (1 / 4) (7 / 4) 3 true true g

theorem hostileAt_ok (g : ℝ) : (hostileAt g).Ok := mk_ok (by norm_num) (by norm_num) (by norm_num)

/-- Every configuration costs at most `1/2` here. -/
theorem cost_le_half (C : Cfg) (g : ℝ) : cost C (hostileAt g) ≤ 1 / 2 := by
  rcases C with ⟨s, m, p, b, w⟩
  cases s <;> cases m <;> cases p <;> cases b <;> cases w <;>
    norm_num [cost, hostileAt, mk]

theorem cost_five (g : ℝ) : cost ⟨true, true, true, true, true⟩ (hostileAt g) = 1 / 2 := by
  norm_num [cost, hostileAt, mk]

/-- Viability in `hostileAt g` is viability in `hostile` plus affordability. -/
theorem viable_hostileAt (C : Cfg) (g : ℝ) :
    Viable C (hostileAt g) ↔ cost C (hostileAt g) ≤ g ∧ Viable C hostile := by
  rw [viable_closed (hostileAt_ok g),
    viable_closed (show hostile.Ok from mk_ok (by norm_num) (by norm_num) (by norm_num))]
  have hc : cost C hostile = cost C (hostileAt g) := rfl
  have hs : Stable C hostile ↔ Stable C (hostileAt g) := Iff.rfl
  have hp : peakC C hostile = peakC C (hostileAt g) := rfl
  have h1 : cost C (hostileAt g) ≤ 1 := (cost_le_half C g).trans (by norm_num)
  have hX : (hostileAt g).X = hostile.X := rfl
  have hI : (hostileAt g).income = g := rfl
  have hI1 : hostile.income = 1 := rfl
  rw [hc, hp, hX, hI, hI1]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, h1, b, c⟩, fun ⟨a, _, b, c⟩ => ⟨a, b, c⟩⟩

/-- **The hostile world can be survived iff income covers all five (`1/2`).** -/
theorem hostile_survivable_iff (g : ℝ) : (∃ C, Viable C (hostileAt g)) ↔ 1 / 2 ≤ g := by
  constructor
  · rintro ⟨C, hv⟩
    obtain ⟨hc, hh⟩ := (viable_hostileAt C g).1 hv
    obtain ⟨hS, hM, hP, hB, hW⟩ := (hostile_table C).1 hh
    rcases C with ⟨s, m, p, b, w⟩
    simp only at hS hM hP hB hW
    subst hS hM hP hB hW
    rwa [cost_five] at hc
  · intro hg
    refine ⟨⟨true, true, true, true, true⟩, (viable_hostileAt _ g).2 ⟨?_, ?_⟩⟩
    · rw [cost_five]; exact hg
    · exact (hostile_table _).2 ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **No gradient: nothing survives the hostile world.** -/
theorem no_gradient_hostile {T Q : ℝ} (hT : 0 < T) (C : Cfg) :
    ¬ Viable C (hostileAt (carnot T T * Q)) := by
  intro hv
  have := (hostile_survivable_iff _).1 ⟨C, hv⟩
  rw [(carnot_eq_zero_iff hT le_rfl).2 rfl, zero_mul] at this
  norm_num at this

/-- **Minimum gradient:** a Carnot budget of `c` needs `T_h/T_c ≥ Q/(Q − c)`. -/
theorem min_gradient {Tc Th Q c : ℝ} (hc : 0 < Tc) (hT : Tc ≤ Th) (hQ : c < Q) :
    c ≤ carnot Tc Th * Q ↔ Q / (Q - c) ≤ Th / Tc := by
  have hh : 0 < Th := hc.trans_le hT
  have hq : 0 < Q - c := by linarith
  unfold carnot
  rw [div_le_div_iff₀ hq hc, sub_mul, div_mul_eq_mul_div]
  constructor
  · intro h
    have h2 : Tc * Q / Th ≤ Q - c := by linarith
    rw [div_le_iff₀ hh] at h2
    linarith
  · intro h
    have h2 : Tc * Q ≤ (Q - c) * Th := by linarith
    have : Tc * Q / Th ≤ Q - c := by rw [div_le_iff₀ hh]; linarith
    linarith

/-- **The hostile world's gradient bar:** for `Q > 1/2`, some configuration survives iff
`T_h/T_c ≥ Q/(Q − 1/2)`. -/
theorem hostile_min_gradient {Tc Th Q : ℝ} (hc : 0 < Tc) (hT : Tc ≤ Th) (hQ : 1 / 2 < Q) :
    (∃ C, Viable C (hostileAt (carnot Tc Th * Q))) ↔ Q / (Q - 1 / 2) ≤ Th / Tc := by
  rw [hostile_survivable_iff, min_gradient hc hT hQ]

/-- **More income never breaks a viable configuration.** -/
theorem gradient_mono {C : Cfg} {E : Env} {g : ℝ} (hg : E.income ≤ g) (hv : Viable C E) :
    Viable C { E with income := g } :=
  ⟨hv.1.trans hg, hv.2.1, hv.2.2⟩

end OWRV.Gradient
