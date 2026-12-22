/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Core.KernelBridges

/-!
# Capacity cost inside the dynamics (OWRV-3)

`KernelBridges` put the environment coordinate `e` and the resource coordinate `R` in one state, but
uncoupled. Here responding costs resource: an agent with error `e` and reserve `R` picks a response
`u` with `|u| ≤ r`; the error moves as before and the reserve earns income `g` and pays `κ·|u|`:

  e' = (1 − η)·e + v − u,   R' = R + g − κ·|u|,   viable while `|e| ≤ X` and `R ≥ 0`.

Write `d = v − η·X` for the response the band needs at its edge.

* `upkeep_necessary` — if the kernel is non-empty then `κ·d ≤ g`: in the long run the response
  the drift demands must be paid for out of income; reserves only buy time.
* `kern_nonempty_iff` — with `η·X ≤ v`: the kernel is non-empty **iff** `d ≤ r` and `κ·d ≤ g`.
  Capability and its upkeep are separate, jointly necessary conditions.
* `upkeep_shrinks` — a concrete case where the uncoupled drift kernel is non-empty but the coupled
  kernel is empty: response capability that cannot be paid for is worthless in the long run.
* `income_enlarges` — more income never shrinks the kernel.
-/

namespace OWRV.CapacityCost

open OWRV.RecursiveViability OWRV.KernelBridges

/-- The coupled system: state `(e, R)`, bounded response, cost `κ·|u|`, income `g`. -/
noncomputable def costSys (η v r X κ g : ℝ) : Sys (ℝ × ℝ) {u : ℝ // |u| ≤ r} Unit where
  F s u _ := ((1 - η) * s.1 + v - u.1, s.2 + g - κ * |u.1|)
  adm _ := Set.univ
  K := {s | |s.1| ≤ X ∧ 0 ≤ s.2}

/-- **Upkeep is necessary.** -/
theorem upkeep_necessary {η v r X κ g : ℝ} (hη0 : 0 ≤ η) (hκ : 0 < κ) (hr : 0 ≤ r)
    (hne : (Kern (costSys η v r X κ g)).Nonempty) : κ * (v - η * X) ≤ g := by
  have : Nonempty {u : ℝ // |u| ≤ r} := ⟨⟨0, by simpa using hr⟩⟩
  obtain ⟨s, hs⟩ := hne
  obtain ⟨z, a, -, hz, hK⟩ := (kern_iff_run _ (fun _ => Set.mem_univ _) s).mp hs
  have h1 : ∀ k, (z (k + 1)).1 = (1 - η) * (z k).1 + v - (a k).1 := fun k => by
    rw [hz k]; rfl
  have h2 : ∀ k, (z (k + 1)).2 = (z k).2 + g - κ * |(a k).1| := fun k => by
    rw [hz k]; rfl
  have hX : ∀ k, |(z k).1| ≤ X := fun k => (hK k).1
  have hR : ∀ k, 0 ≤ (z k).2 := fun k => (hK k).2
  set d := v - η * X with hd
  -- the error rises by at least `d − u` per step while in the band
  have he : ∀ n : ℕ, (z 0).1 + n * d - ∑ k ∈ Finset.range n, (a k).1 ≤ (z n).1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, h1 k]
      have hle : η * (z k).1 ≤ η * X := mul_le_mul_of_nonneg_left (abs_le.mp (hX k)).2 hη0
      push_cast; nlinarith
  have hres : ∀ n : ℕ,
      (z n).2 = (z 0).2 + n * g - κ * ∑ k ∈ Finset.range n, |(a k).1| := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, h2 k, ih]; push_cast; ring
  by_contra hc
  push Not at hc
  have hgap : 0 < κ * d - g := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (((z 0).2 + 2 * κ * X) / (κ * d - g))
  have hn' : (z 0).2 + 2 * κ * X < n * (κ * d - g) := by
    have := (div_lt_iff₀ hgap).mp hn; linarith
  have hsum : ∑ k ∈ Finset.range n, (a k).1 ≤ ∑ k ∈ Finset.range n, |(a k).1| :=
    Finset.sum_le_sum fun k _ => le_abs_self _
  have hlo : n * d - 2 * X ≤ ∑ k ∈ Finset.range n, |(a k).1| := by
    have := he n
    linarith [(abs_le.mp (hX n)).2, (abs_le.mp (hX 0)).1]
  have hk : κ * (n * d - 2 * X) ≤ κ * ∑ k ∈ Finset.range n, |(a k).1| :=
    mul_le_mul_of_nonneg_left hlo hκ.le
  have := hres n
  have := hR n
  nlinarith

/-- **Holding at the edge.** If `0 ≤ d ≤ r` and `κ·d ≤ g`, the state `(X, R)` with any reserve
`R ≥ 0` is viable: respond with exactly `d` every step. -/
theorem edge_viable {η v r X κ g R : ℝ} (hd0 : η * X ≤ v) (hdr : v - η * X ≤ r)
    (hup : κ * (v - η * X) ≤ g) (hX : 0 ≤ X) (hR : 0 ≤ R) :
    (X, R) ∈ Kern (costSys η v r X κ g) := by
  have hr : 0 ≤ r := by linarith
  have : Nonempty {u : ℝ // |u| ≤ r} := ⟨⟨0, by simpa using hr⟩⟩
  have hd : |v - η * X| ≤ r := by rw [abs_of_nonneg (by linarith)]; exact hdr
  rw [kern_iff_run _ (fun _ => Set.mem_univ _)]
  refine ⟨fun n => (X, R + n * (g - κ * (v - η * X))), fun _ => ⟨v - η * X, hd⟩, by simp,
    fun n => ?_, fun n => ⟨by simp [abs_of_nonneg hX], ?_⟩⟩
  · simp only [costSys, Prod.mk.injEq, abs_of_nonneg (show 0 ≤ v - η * X by linarith)]
    push_cast
    constructor <;> ring
  · have : (0 : ℝ) ≤ n := n.cast_nonneg
    show 0 ≤ R + n * (g - κ * (v - η * X))
    nlinarith

/-- **Capability and upkeep, jointly.** -/
theorem kern_nonempty_iff {η v r X κ g : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hv : η * X ≤ v)
    (hX : 0 ≤ X) (hr : 0 ≤ r) (hκ : 0 < κ) :
    (Kern (costSys η v r X κ g)).Nonempty ↔ v - η * X ≤ r ∧ κ * (v - η * X) ≤ g := by
  constructor
  · intro hne
    refine ⟨?_, upkeep_necessary hη0 hκ hr hne⟩
    -- project the coupled run onto the error coordinate and use the rate threshold
    have : Nonempty {u : ℝ // |u| ≤ r} := ⟨⟨0, by simpa using hr⟩⟩
    obtain ⟨s, hs⟩ := hne
    obtain ⟨z, a, -, hz, hK⟩ := (kern_iff_run _ (fun _ => Set.mem_univ _) s).mp hs
    have hv0 : 0 ≤ v := le_trans (mul_nonneg hη0 hX) hv
    have hdrift : (z 0).1 ∈ Kern (driftSys η v r X) := by
      rw [kern_iff_run _ (fun _ => Set.mem_univ _)]
      exact ⟨fun n => (z n).1, a, rfl, fun n => by simp only [hz n]; rfl, fun n => (hK n).1⟩
    have := ((drift_kern_iff hη0 hη1 hv0 hr).mp hdrift).2
    linarith
  · rintro ⟨hdr, hup⟩
    exact ⟨_, edge_viable hv hdr hup hX le_rfl⟩

/-- **Upkeep shrinks the kernel.** Drift `1`, response capability `1`, no shaping, band `1`, cost `1`,
income `1/2`: the uncoupled drift kernel contains `0`, the coupled kernel is empty. -/
theorem upkeep_shrinks :
    (0 : ℝ) ∈ Kern (driftSys 0 1 1 1) ∧ Kern (costSys 0 1 1 1 1 (1 / 2)) = ∅ := by
  constructor
  · rw [drift_kern_iff le_rfl zero_le_one zero_le_one zero_le_one]; norm_num
  · rw [Set.eq_empty_iff_forall_notMem]
    intro s hs
    have := upkeep_necessary le_rfl one_pos zero_le_one ⟨s, hs⟩
    norm_num at this

/-- **More income never hurts.** -/
theorem income_enlarges {η v r X κ g g' : ℝ} (hg : g ≤ g') (_hκ : 0 ≤ κ) :
    Kern (costSys η v r X κ g) ⊆ Kern (costSys η v r X κ g') := by
  rintro s ⟨C, ⟨hCK, hC⟩, hs⟩
  -- enlarge the reserve coordinate upward: states with at least the reserve of some state in C
  refine ⟨{t | ∃ c ∈ C, t.1 = c.1 ∧ c.2 ≤ t.2}, ⟨?_, ?_⟩, ⟨s, hs, rfl, le_rfl⟩⟩
  · rintro t ⟨c, hc, h1, h2⟩
    obtain ⟨hX, hR⟩ := hCK hc
    exact ⟨h1 ▸ hX, le_trans hR h2⟩
  · rintro t ⟨c, hc, h1, h2⟩
    obtain ⟨u, hu⟩ := hC c hc
    refine ⟨u, fun w _ => ⟨_, hu w (Set.mem_univ _), ?_, ?_⟩⟩
    · simp only [costSys, h1]
    · simp only [costSys]; linarith

/-! ## The whole kernel -/

/-- **The kernel is all or nothing.** With `η·X ≤ v`, the coupled kernel is the whole safe set when
`d ≤ r` and `κ·d ≤ g`, and empty otherwise. In this linear model reserves never decide viability:
the lazy policy (respond only as much as is needed to stay in the band) pays less than `d` per
step, so if upkeep is covered by income no state with `R ≥ 0` is lost, and if it is not, reserves
only delay failure. -/
theorem kern_eq {η v r X κ g : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hv : η * X ≤ v) (hX : 0 ≤ X)
    (hr : 0 ≤ r) (hκ : 0 < κ) :
    Kern (costSys η v r X κ g) =
      if v - η * X ≤ r ∧ κ * (v - η * X) ≤ g then (costSys η v r X κ g).K else ∅ := by
  split_ifs with hc
  · obtain ⟨hdr, hup⟩ := hc
    apply Set.Subset.antisymm (kern_inv _).1
    intro s hs
    refine ⟨(costSys η v r X κ g).K, ⟨le_rfl, ?_⟩, hs⟩
    rintro ⟨e, R⟩ ⟨he, hR⟩
    have he' := abs_le.mp he
    set m := (1 - η) * e + v - X with hm
    have hmd : m ≤ v - η * X := by
      have : (1 - η) * e ≤ (1 - η) * X := mul_le_mul_of_nonneg_left he'.2 (by linarith)
      linarith
    have hu0 : 0 ≤ max 0 m := le_max_left _ _
    have hud : max 0 m ≤ v - η * X := max_le (by linarith) hmd
    have hu : |max 0 m| ≤ r := by rw [abs_of_nonneg hu0]; linarith
    refine ⟨⟨max 0 m, hu⟩, fun w _ => ?_⟩
    simp only [costSys, Set.mem_ofPred_eq, abs_of_nonneg hu0]
    have hlow : -X ≤ (1 - η) * e + v := by
      have : (1 - η) * (-X) ≤ (1 - η) * e := mul_le_mul_of_nonneg_left he'.1 (by linarith)
      nlinarith [mul_nonneg hη0 hX]
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_⟩
    · rcases le_total m 0 with h | h
      · rw [max_eq_left h]; linarith
      · rw [max_eq_right h]; linarith
    · rcases le_total m 0 with h | h
      · rw [max_eq_left h]; linarith
      · rw [max_eq_right h]; linarith
    · have : κ * max 0 m ≤ κ * (v - η * X) := mul_le_mul_of_nonneg_left hud hκ.le
      linarith
  · rw [Set.eq_empty_iff_forall_notMem]
    intro s hs
    exact hc ((kern_nonempty_iff hη0 hη1 hv hX hr hκ).mp ⟨s, hs⟩)

/-! ## Reconfiguration -/

/-- **Reconfigurable capacity.** State `(e, R, ρ)` with current response capacity `ρ`. Action
`(u, j)`: requested response `u` (clipped to `ρ`) and investment `j ≥ 0`, which raises capacity by
`j` at price `p·j` from the reserve. -/
noncomputable def reconfSys (η v X κ g p : ℝ) :
    Sys (ℝ × ℝ × ℝ) (ℝ × {j : ℝ // 0 ≤ j}) Unit where
  F s a _ :=
    let u := CoupledEndogenous.clip s.2.2 a.1
    ((1 - η) * s.1 + v - u, s.2.1 + g - κ * |u| - p * a.2.1, s.2.2 + a.2.1)
  adm _ := Set.univ
  K := {s | |s.1| ≤ X ∧ 0 ≤ s.2.1}

/-- **Reconfiguration strictly enlarges viability.** Drift `1`, band `1`, cost `1`, income `1`,
capacity price `1`, starting capacity `1/2`. With capacity fixed at `1/2` no state is viable
(`d = 1 > r`). With the option to invest, the state `e = 0`, empty reserve, capacity `1/2` is
viable: invest `1/2` once while the error drifts to the edge, then hold the edge. -/
theorem reconfig_enlarges :
    Kern (costSys 0 1 (1 / 2) 1 1 1) = ∅ ∧ ((0 : ℝ), (0 : ℝ), (1 / 2 : ℝ)) ∈ Kern (reconfSys 0 1 1 1 1 1) := by
  constructor
  · rw [kern_eq le_rfl zero_le_one (by norm_num) zero_le_one (by norm_num) one_pos]
    norm_num
  · have : Nonempty (ℝ × {j : ℝ // 0 ≤ j}) := ⟨(0, ⟨0, le_rfl⟩)⟩
    rw [kern_iff_run _ (fun _ => Set.mem_univ _)]
    refine ⟨fun n => if n = 0 then (0, 0, 1 / 2) else (1, 1 / 2, 1),
      fun n => if n = 0 then (0, ⟨1 / 2, by norm_num⟩) else (1, ⟨0, le_rfl⟩), by simp,
      fun n => ?_, fun n => ?_⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [reconfSys, CoupledEndogenous.clip]; norm_num
      · simp [reconfSys, CoupledEndogenous.clip, hn.ne']
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [reconfSys]
      · simp [reconfSys, hn.ne']

/-! ## Reconfiguration: when the reserve decides -/

open CoupledEndogenous in
lemma clip_of_mem {r y : ℝ} (h0 : 0 ≤ y) (h : y ≤ r) : clip r y = y := by
  unfold clip; rw [min_eq_right h, max_eq_right (by linarith)]

open CoupledEndogenous in
lemma clip_le {r y : ℝ} (hr : 0 ≤ r) : clip r y ≤ r := by
  unfold clip; exact max_le (by linarith) (min_le_left _ _)

/-- **Buying capacity cannot replace income.** Even when capacity can be bought, a non-empty kernel
needs `κ·d ≤ g`. -/
theorem reconf_upkeep_necessary {η v X κ g p : ℝ} (hη0 : 0 ≤ η) (hκ : 0 < κ) (hp : 0 ≤ p)
    (hne : (Kern (reconfSys η v X κ g p)).Nonempty) : κ * (v - η * X) ≤ g := by
  have : Nonempty (ℝ × {j : ℝ // 0 ≤ j}) := ⟨(0, ⟨0, le_rfl⟩)⟩
  obtain ⟨s, hs⟩ := hne
  obtain ⟨z, a, -, hz, hK⟩ := (kern_iff_run _ (fun _ => Set.mem_univ _) s).mp hs
  set u : ℕ → ℝ := fun k => CoupledEndogenous.clip (z k).2.2 (a k).1 with hu
  have h1 : ∀ k, (z (k + 1)).1 = (1 - η) * (z k).1 + v - u k := fun k => by rw [hz k]; rfl
  have h2 : ∀ k, (z (k + 1)).2.1 ≤ (z k).2.1 + g - κ * |u k| := fun k => by
    rw [hz k]
    have : 0 ≤ p * (a k).2.1 := mul_nonneg hp (a k).2.2
    show (z k).2.1 + g - κ * |u k| - p * (a k).2.1 ≤ _
    linarith
  have hX : ∀ k, |(z k).1| ≤ X := fun k => (hK k).1
  have hR : ∀ k, 0 ≤ (z k).2.1 := fun k => (hK k).2
  set d := v - η * X with hd
  have he : ∀ n : ℕ, (z 0).1 + n * d - ∑ k ∈ Finset.range n, u k ≤ (z n).1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, h1 k]
      have hle : η * (z k).1 ≤ η * X := mul_le_mul_of_nonneg_left (abs_le.mp (hX k)).2 hη0
      push_cast; nlinarith
  have hres : ∀ n : ℕ,
      (z n).2.1 ≤ (z 0).2.1 + n * g - κ * ∑ k ∈ Finset.range n, |u k| := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ]; push_cast; linarith [h2 k]
  by_contra hc
  push Not at hc
  have hgap : 0 < κ * d - g := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (((z 0).2.1 + 2 * κ * X) / (κ * d - g))
  have hn' : (z 0).2.1 + 2 * κ * X < n * (κ * d - g) := by
    have := (div_lt_iff₀ hgap).mp hn; linarith
  have hsum : ∑ k ∈ Finset.range n, u k ≤ ∑ k ∈ Finset.range n, |u k| :=
    Finset.sum_le_sum fun k _ => le_abs_self _
  have hlo : n * d - 2 * X ≤ ∑ k ∈ Finset.range n, |u k| := by
    have := he n
    linarith [(abs_le.mp (hX n)).2, (abs_le.mp (hX 0)).1]
  have hk : κ * (n * d - 2 * X) ≤ κ * ∑ k ∈ Finset.range n, |u k| :=
    mul_le_mul_of_nonneg_left hlo hκ.le
  have := hres n
  have := hR n
  nlinarith

/-- **Sufficient condition with reconfiguration.** Write `m(e) = (1 − η)·e + v − X` for the response
needed now. If upkeep is covered (`κ·d ≤ g`), the current capacity covers the response needed now,
and this step's income plus the reserve, after paying for that response, buys the missing capacity
`(d − ρ)⁺`, the state is viable: respond lazily and buy the missing capacity at once. -/
theorem reconf_viable {η v X κ g p e R ρ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hv : η * X ≤ v)
    (hX : 0 ≤ X) (hκ : 0 ≤ κ) (_hp : 0 ≤ p) (hup : κ * (v - η * X) ≤ g) (he : |e| ≤ X) (hR0 : 0 ≤ R)
    (hρ : max 0 ((1 - η) * e + v - X) ≤ ρ)
    (hR : p * max 0 (v - η * X - ρ) ≤ R + g - κ * max 0 ((1 - η) * e + v - X)) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ g p) := by
  set d := v - η * X with hd
  have hd0 : 0 ≤ d := by linarith
  let m : ℝ → ℝ := fun e => (1 - η) * e + v - X
  have hmd : ∀ e, |e| ≤ X → m e ≤ d := fun e he => by
    have : (1 - η) * e ≤ (1 - η) * X :=
      mul_le_mul_of_nonneg_left (abs_le.mp he).2 (by linarith)
    show (1 - η) * e + v - X ≤ v - η * X; linarith
  let C : Set (ℝ × ℝ × ℝ) := {s | |s.1| ≤ X ∧ 0 ≤ s.2.1 ∧ max 0 (m s.1) ≤ s.2.2 ∧
    p * max 0 (d - s.2.2) ≤ s.2.1 + g - κ * max 0 (m s.1)}
  refine ⟨C, ⟨fun s hs => ⟨hs.1, hs.2.1⟩, ?_⟩, ⟨he, hR0, hρ, hR⟩⟩
  rintro ⟨e, R, ρ⟩ ⟨he, hR0, hρ, hR⟩
  have he' := abs_le.mp he
  set u := max 0 (m e) with huu
  have hu0 : 0 ≤ u := le_max_left _ _
  have hud : u ≤ d := max_le hd0 (hmd e he)
  have hclip : CoupledEndogenous.clip ρ u = u := clip_of_mem hu0 hρ
  refine ⟨(u, ⟨max 0 (d - ρ), le_max_left _ _⟩), fun w _ => ?_⟩
  simp only [reconfSys, hclip, abs_of_nonneg hu0]
  have hlow : -X ≤ (1 - η) * e + v := by
    have : (1 - η) * (-X) ≤ (1 - η) * e := mul_le_mul_of_nonneg_left he'.1 (by linarith)
    nlinarith [mul_nonneg hη0 hX]
  have he1 : |(1 - η) * e + v - u| ≤ X := by
    rw [abs_le]
    rcases le_total (m e) 0 with h | h
    · rw [huu, max_eq_left h]; constructor <;> [linarith; (show (1 - η) * e + v - 0 ≤ X; linarith [show m e ≤ 0 from h])]
    · rw [huu, max_eq_right h]; constructor <;> (show _ ≤ _; simp only [m]; linarith)
  have hρ1 : d ≤ ρ + max 0 (d - ρ) := by linarith [le_max_right 0 (d - ρ)]
  have hR1 : 0 ≤ R + g - κ * u - p * max 0 (d - ρ) := by linarith
  refine ⟨he1, hR1, ?_, ?_⟩
  · exact max_le (by linarith) (le_trans (hmd _ he1) hρ1)
  · have hz : max 0 (d - (ρ + max 0 (d - ρ))) = 0 := max_eq_left (by linarith)
    rw [hz, mul_zero]
    have : κ * max 0 (m ((1 - η) * e + v - u)) ≤ κ * d :=
      mul_le_mul_of_nonneg_left (max_le hd0 (hmd _ he1)) hκ
    linarith

/-- **The reserve decides.** Drift `1`, band `1`, cost `1`, income `1`, capacity price `4`, no
capacity yet, error `0`. Next step the error is at the edge and needs a response of `1`, so capacity
`1` must be bought now: the state is viable **iff** the reserve is at least `3`. Unlike the
fixed-capacity model (`kern_eq`), where the reserve never matters. -/
theorem reserve_decides (R : ℝ) :
    ((0 : ℝ), R, (0 : ℝ)) ∈ Kern (reconfSys 0 1 1 1 1 4) ↔ 3 ≤ R := by
  constructor
  · intro h
    have : Nonempty (ℝ × {j : ℝ // 0 ≤ j}) := ⟨(0, ⟨0, le_rfl⟩)⟩
    obtain ⟨z, a, h0, hz, hK⟩ := (kern_iff_run _ (fun _ => Set.mem_univ _) _).mp h
    have z1 := hz 0
    have z2 := hz 1
    rw [h0] at z1
    have hc0 : CoupledEndogenous.clip 0 (a 0).1 = 0 := by
      unfold CoupledEndogenous.clip; simp
    simp only [reconfSys, hc0] at z1
    simp only [reconfSys] at z2
    rw [z1] at z2
    have k1 := hK 1
    have k2 := hK 2
    rw [z1] at k1
    rw [z2] at k2
    simp only [reconfSys, Set.mem_ofPred_eq] at k1 k2
    have hj := (a 0).2.2
    have hcl := clip_le (y := (a 1).1) (show (0 : ℝ) ≤ 0 + (a 0).2.1 by linarith)
    have := (abs_le.mp k2.1).2
    norm_num at k1 this hcl ⊢
    linarith
  · intro h
    apply reconf_viable le_rfl zero_le_one (by norm_num) zero_le_one zero_le_one (by norm_num)
      (by norm_num) (by simp) (by linarith) (by norm_num)
    norm_num; linarith

end OWRV.CapacityCost
