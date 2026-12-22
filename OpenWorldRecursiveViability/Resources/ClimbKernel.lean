/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.EdgeClimb

/-!
# The buyable-capacity kernel with decay, below the edge (OWRV-3f)

Same model as `EdgeSlack` and `EdgeClimb`: `reconfSys` with `0 ≤ η ≤ 1`, zero slack `g = κ d`,
`d = v − η X`. Write `ē_k = climb η v e k` for the error path with no response.

* `climb_necessary`: every viable state with `ρ ≥ 0` satisfies, for every `N`,

    `p (d − ρ) ≤ R + κ (X − e) − κ η ∑_{k ≤ N} (X − ē_k)`.

  `N = 0` is `EdgeSlack.capacity_necessary_eta`. The proof is an induction on `N` with the
  potential `Φ_N` on the right: one step with response `u` gives
  `Φ_{N+1}(x) − Φ_N(x') = κ (|u| − u (1 − η)^{N+1}) ≥ 0`. A push up the slope (`u < 0`) costs `2κ|u|`
  and saves at most `κ|u|` of decay later, so it never pays; holding back (`u > 0`) delays the climb
  and pays more decay. The bound is tightest at the last `N` with `ē_N ≤ X`.
* `climb_telescope`: the closed form `η ∑_{k<n} (X − ē_k) = (X − e) − (X − ē_n) − n d`.
* `climb_kern_iff`: if the no-response path stays in the band up to the first `m` from which one
  step reaches the edge, and the capacity to land from `ē_m` is already held, then `(e, R, ρ)` is
  viable iff `|e| ≤ X`, `R ≥ 0` and `p · max 0 (d − ρ) ≤ R + κ (X − e) − κ η ∑_{k ≤ m} (X − ē_k)`.
  So the strategy "climb with no response, land, buy the rest, hold the edge" is optimal.

* `timing_necessary`, `climb_kern_iff_buy`: when the landing capacity is not held it must be bought
  during the climb. Exact kernel: viable iff `|e| ≤ X`, `R ≥ 0`, the potential bound at the landing
  horizon, and `p (o − ρ) ≤ R + (m + 1) κ d`, where `o` is the capacity needed to land from
  `ē_{m+1}`: buy it on the last climbing step. If `p (1 − η) ≤ κ` this is necessary by a second
  potential (`Θ_k = R + k κ d − p (o(ē_k) − ρ)`, one step changes it by `κ|u| − p(1−η)^{k+1} u ≥ 0`).
  If `κ ≤ p (1 − η)` it follows from the potential bound, since `d − o = (1 − η)(X − ē_{m+1})`.

So below the edge, at zero slack, the kernel is closed: climb with no response, buy the landing
capacity on the last step, land, buy the rest, hold. Not covered: `g > κ d` (positive slack), and
a no-response path that never reaches the one-step region (`d ≤ 0`). This is a statement about
the model only.
-/

namespace OWRV.ClimbKernel

open Finset OWRV.RecursiveViability OWRV.KernelBridges OWRV.CapacityCost OWRV.EdgeClimb

lemma climb_succ' (η v e : ℝ) (k : ℕ) : climb η v ((1 - η) * e + v) k = climb η v e (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [climb] at ih ⊢; rw [ih]

lemma climb_sub (η v x u : ℝ) (k : ℕ) : climb η v (x - u) k = climb η v x k - (1 - η) ^ k * u := by
  induction k with
  | zero => simp [climb]
  | succ k ih => simp only [climb]; rw [ih]; ring

/-- **Closed form of the decay sum along the no-response path.** -/
lemma climb_telescope (η v X e : ℝ) (n : ℕ) :
    η * ∑ k ∈ range n, (X - climb η v e k) = (X - e) - (X - climb η v e n) - n * (v - η * X) := by
  induction n with
  | zero => simp [climb]
  | succ n ih => rw [sum_range_succ, mul_add, ih]; simp only [climb]; push_cast; ring

/-- **Necessary condition below the edge, for every horizon `N`.** -/
theorem climb_necessary {η v X κ p : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hp : 0 < p) (hκ : 0 ≤ κ) :
    ∀ (N : ℕ) (e R ρ : ℝ), 0 ≤ ρ → (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X)) p) →
      p * (v - η * X - ρ) ≤
        R + κ * (X - e) - κ * η * ∑ k ∈ range (N + 1), (X - climb η v e k) := by
  intro N
  induction N with
  | zero =>
    intro e R ρ hρ h
    have := EdgeSlack.capacity_necessary_eta hη0 hη1 hp hκ hρ h
    simp only [zero_add, range_one, sum_singleton, climb]
    linarith
  | succ N ih =>
    intro e R ρ hρ h
    obtain ⟨a, ha⟩ := (kern_inv _).2 _ h
    have h' := ha () (Set.mem_univ _)
    set u := CoupledEndogenous.clip ρ a.1 with hu
    have hF : (reconfSys η v X κ (κ * (v - η * X)) p).F (e, R, ρ) a () =
        ((1 - η) * e + v - u, R + κ * (v - η * X) - κ * |u| - p * a.2.1, ρ + a.2.1) := rfl
    rw [hF] at h'
    have hIH := ih _ _ _ (by linarith [a.2.2]) h'
    -- shift the no-response path of the successor
    have hpath : ∀ k, climb η v ((1 - η) * e + v - u) k = climb η v e (k + 1) - (1 - η) ^ k * u :=
      fun k => by rw [climb_sub, climb_succ']
    have hsum : ∑ k ∈ range (N + 1), (X - climb η v ((1 - η) * e + v - u) k)
        = ∑ k ∈ range (N + 1), (X - climb η v e (k + 1)) + u * ∑ k ∈ range (N + 1), (1 - η) ^ k := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by rw [hpath]; ring
    have hgeom : η * ∑ k ∈ range (N + 1), (1 - η) ^ k = 1 - (1 - η) ^ (N + 1) := by
      have := geom_sum_mul (1 - η) (N + 1); linarith
    have hsplit : ∑ k ∈ range (N + 1 + 1), (X - climb η v e k)
        = ∑ k ∈ range (N + 1), (X - climb η v e (k + 1)) + (X - e) := by
      rw [sum_range_succ']; simp [climb]
    rw [hsplit]
    rw [hsum] at hIH
    -- κ (|u| − u c) ≥ 0 with c = (1 − η)^(N+1) ∈ [0, 1]
    have hc0 : 0 ≤ (1 - η) ^ (N + 1) := pow_nonneg (by linarith) _
    have hc1 : (1 - η) ^ (N + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have huc : u * (1 - η) ^ (N + 1) ≤ |u| := by
      rcases le_total 0 u with hu0 | hu0
      · rw [abs_of_nonneg hu0]; nlinarith
      · nlinarith [abs_nonneg u]
    have hk : 0 ≤ κ * (|u| - u * (1 - η) ^ (N + 1)) := mul_nonneg hκ (by linarith)
    have e1 : κ * η * (u * ∑ k ∈ range (N + 1), (1 - η) ^ k)
        = κ * u * (η * ∑ k ∈ range (N + 1), (1 - η) ^ k) := by ring
    have E1 : κ * η * (∑ k ∈ range (N + 1), (X - climb η v e (k + 1))
        + u * ∑ k ∈ range (N + 1), (1 - η) ^ k)
        = κ * η * ∑ k ∈ range (N + 1), (X - climb η v e (k + 1))
          + (κ * u - κ * u * (1 - η) ^ (N + 1)) := by rw [mul_add, e1, hgeom]; ring
    have E2 : κ * η * (∑ k ∈ range (N + 1), (X - climb η v e (k + 1)) + (X - e))
        = κ * η * ∑ k ∈ range (N + 1), (X - climb η v e (k + 1)) + κ * η * (X - e) := by ring
    have hk' : 0 ≤ κ * |u| - κ * u * (1 - η) ^ (N + 1) := by nlinarith [hk]
    rw [E1] at hIH
    rw [E2]
    nlinarith [hIH, hk']

/-- **Exact kernel below the edge** when the landing capacity is already held. -/
theorem climb_kern_iff {η v X κ p e R ρ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hp : 0 < p)
    (hκ : 0 ≤ κ) (hd : η * X ≤ v) (hρ : 0 ≤ ρ) (m : ℕ)
    (hpath : ∀ i ≤ m, |climb η v e i| ≤ X) (hreg : X - v ≤ (1 - η) * climb η v e m)
    (hland : (1 - η) * climb η v e m + v - X ≤ ρ) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X)) p) ↔
      |e| ≤ X ∧ 0 ≤ R ∧
        p * max 0 (v - η * X - ρ) ≤
          R + κ * (X - e) - κ * η * ∑ k ∈ range (m + 1), (X - climb η v e k) := by
  -- the right side equals R + m κ d + κ (1 − η)(X − ē_m)
  have htel := climb_telescope η v X e (m + 1)
  have hrhs : R + κ * (X - e) - κ * η * ∑ k ∈ range (m + 1), (X - climb η v e k)
      = R + m * (κ * (v - η * X)) + κ * (1 - η) * (X - climb η v e m) := by
    have e2 : κ * η * ∑ k ∈ range (m + 1), (X - climb η v e k)
        = κ * (η * ∑ k ∈ range (m + 1), (X - climb η v e k)) := by ring
    rw [e2, htel]; simp only [climb]; push_cast; ring
  have hκd : 0 ≤ κ * (v - η * X) := mul_nonneg hκ (by linarith)
  have hm := (abs_le.mp (hpath m le_rfl)).2
  constructor
  · intro h
    have hK := (kern_inv _).1 h
    refine ⟨hK.1, hK.2, ?_⟩
    rcases le_total (v - η * X - ρ) 0 with hneg | hpos
    · rw [max_eq_left hneg, mul_zero, hrhs]
      have : 0 ≤ κ * (1 - η) * (X - climb η v e m) :=
        mul_nonneg (mul_nonneg hκ (by linarith)) (by linarith)
      have : (0 : ℝ) ≤ m * (κ * (v - η * X)) := mul_nonneg (Nat.cast_nonneg _) hκd
      linarith [hK.2]
    · rw [max_eq_right hpos]; exact climb_necessary hη0 hη1 hp hκ m e R ρ hρ h
  · rintro ⟨he, hR, hbuy⟩
    refine climb_sufficient hρ hκd m e R (fun i hi => hpath i hi.le) hR ?_
    refine EdgeSlack.edge_sufficient_eta hκ hd hreg (hpath m le_rfl)
      (add_nonneg hR (mul_nonneg (Nat.cast_nonneg _) hκd)) hland ?_
    rw [hrhs] at hbuy; linarith

/-- **The landing capacity must be affordable in time** (when `p (1 − η) ≤ κ`). For every `k`,
the capacity needed to land from `ē_k` cannot cost more than the reserve plus `k` steps of income. -/
theorem timing_necessary {η v X κ p : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hp : 0 ≤ p)
    (hpκ : p * (1 - η) ≤ κ) :
    ∀ (k : ℕ) (e R ρ : ℝ), 0 ≤ ρ → (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X)) p) →
      p * ((1 - η) * climb η v e k + v - X - ρ) ≤ R + k * (κ * (v - η * X)) := by
  intro k
  induction k with
  | zero =>
    intro e R ρ hρ h
    obtain ⟨a, ha⟩ := (kern_inv _).2 _ h
    have h' := (kern_inv _).1 (ha () (Set.mem_univ _))
    have hR := ((kern_inv _).1 h).2
    have hcl : CoupledEndogenous.clip ρ a.1 ≤ ρ := clip_le hρ
    have he' : (1 - η) * e + v - CoupledEndogenous.clip ρ a.1 ≤ X := (abs_le.mp h'.1).2
    simp only [climb, Nat.cast_zero, zero_mul, add_zero]
    nlinarith
  | succ k ih =>
    intro e R ρ hρ h
    obtain ⟨a, ha⟩ := (kern_inv _).2 _ h
    have h' := ha () (Set.mem_univ _)
    set u := CoupledEndogenous.clip ρ a.1 with hu
    have hF : (reconfSys η v X κ (κ * (v - η * X)) p).F (e, R, ρ) a () =
        ((1 - η) * e + v - u, R + κ * (v - η * X) - κ * |u| - p * a.2.1, ρ + a.2.1) := rfl
    rw [hF] at h'
    have hIH := ih _ _ _ (by linarith [a.2.2]) h'
    rw [climb_sub, climb_succ'] at hIH
    have hc0 : 0 ≤ (1 - η) ^ k := pow_nonneg (by linarith) _
    have hc1 : (1 - η) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    -- p (1 − η)^(k+1) u ≤ κ |u|
    have hq0 : 0 ≤ p * (1 - η) * (1 - η) ^ k := mul_nonneg (mul_nonneg hp (by linarith)) hc0
    have hq1 : p * (1 - η) * (1 - η) ^ k ≤ κ :=
      (mul_le_of_le_one_right (mul_nonneg hp (by linarith)) hc1).trans hpκ
    have hpu : p * (1 - η) * (1 - η) ^ k * u ≤ κ * |u| := by
      have := le_abs_self u
      nlinarith [abs_nonneg u]
    push_cast
    nlinarith [hpu]

/-- **Climb one step with no response and buy capacity `j`.** -/
theorem buy_step {η v X κ p e R ρ j : ℝ} (hj : 0 ≤ j) (he : |e| ≤ X) (hR : 0 ≤ R) (hρ : 0 ≤ ρ)
    (hnext : ((1 - η) * e + v, R + κ * (v - η * X) - p * j, ρ + j) ∈
      Kern (reconfSys η v X κ (κ * (v - η * X)) p)) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X)) p) := by
  refine ⟨insert (e, R, ρ) (Kern (reconfSys η v X κ (κ * (v - η * X)) p)), ⟨?_, ?_⟩,
    Set.mem_insert _ _⟩
  · rintro s (rfl | hs)
    · exact ⟨he, hR⟩
    · exact (kern_inv _).1 hs
  · rintro s (rfl | hs)
    · refine ⟨(0, ⟨j, hj⟩), fun _ _ => Set.mem_insert_of_mem _ ?_⟩
      have hcl : CoupledEndogenous.clip ρ 0 = 0 := clip_of_mem le_rfl hρ
      simp only [reconfSys, hcl, abs_zero, mul_zero, sub_zero]
      exact hnext
    · obtain ⟨a, ha⟩ := (kern_inv _).2 s hs
      exact ⟨a, fun w hw => Set.mem_insert_of_mem _ (ha w hw)⟩

/-- **Exact kernel below the edge.** The no-response path stays in the band up to step `m + 1`,
from which one step reaches the edge. Then `(e, R, ρ)` is viable iff `|e| ≤ X`, `R ≥ 0`, the
potential bound holds at horizon `m + 1`, and the capacity to land from `ē_{m+1}` is affordable by
then. When `κ ≤ p (1 − η)` the last condition follows from the potential bound. -/
theorem climb_kern_iff_buy {η v X κ p e R ρ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hp : 0 < p)
    (hκ : 0 ≤ κ) (hd : η * X ≤ v) (hρ : 0 ≤ ρ) (m : ℕ)
    (hpath : ∀ i ≤ m + 1, |climb η v e i| ≤ X) (hreg : X - v ≤ (1 - η) * climb η v e (m + 1)) :
    (e, R, ρ) ∈ Kern (reconfSys η v X κ (κ * (v - η * X)) p) ↔
      |e| ≤ X ∧ 0 ≤ R ∧
        p * max 0 (v - η * X - ρ) ≤
          R + κ * (X - e) - κ * η * ∑ k ∈ range (m + 1 + 1), (X - climb η v e k) ∧
        p * ((1 - η) * climb η v e (m + 1) + v - X - ρ) ≤ R + (m + 1 : ℕ) * (κ * (v - η * X)) := by
  set y := climb η v e (m + 1) with hy
  have htel := climb_telescope η v X e (m + 1 + 1)
  have hrhs : R + κ * (X - e) - κ * η * ∑ k ∈ range (m + 1 + 1), (X - climb η v e k)
      = R + (m + 1 : ℕ) * (κ * (v - η * X)) + κ * (1 - η) * (X - y) := by
    have e2 : κ * η * ∑ k ∈ range (m + 1 + 1), (X - climb η v e k)
        = κ * (η * ∑ k ∈ range (m + 1 + 1), (X - climb η v e k)) := by ring
    rw [e2, htel]; simp only [climb, hy]; push_cast; ring
  have hκd : 0 ≤ κ * (v - η * X) := mul_nonneg hκ (by linarith)
  have hyX : y ≤ X := (abs_le.mp (hpath (m + 1) le_rfl)).2
  have hXy : 0 ≤ (1 - η) * (X - y) := mul_nonneg (by linarith) (by linarith)
  have hmg : (0 : ℝ) ≤ (m + 1 : ℕ) * (κ * (v - η * X)) := mul_nonneg (Nat.cast_nonneg _) hκd
  constructor
  · intro h
    have hK := (kern_inv _).1 h
    have hΦ : p * (v - η * X - ρ) ≤ R + (m + 1 : ℕ) * (κ * (v - η * X)) + κ * (1 - η) * (X - y) := by
      rw [← hrhs]; exact climb_necessary hη0 hη1 hp hκ (m + 1) e R ρ hρ h
    refine ⟨hK.1, hK.2, ?_, ?_⟩
    · rw [hrhs]
      rcases le_total (v - η * X - ρ) 0 with hneg | hpos
      · rw [max_eq_left hneg, mul_zero]
        have : 0 ≤ κ * (1 - η) * (X - y) := by rw [mul_assoc]; exact mul_nonneg hκ hXy
        linarith [hK.2]
      · rw [max_eq_right hpos]; exact hΦ
    · rcases le_total (p * (1 - η)) κ with hpκ | hκp
      · exact timing_necessary hη0 hη1 hp.le hpκ (m + 1) e R ρ hρ h
      · have : κ * ((1 - η) * (X - y)) ≤ p * (1 - η) * ((1 - η) * (X - y)) :=
          mul_le_mul_of_nonneg_right hκp hXy
        have hm1 : p * (1 - η) * ((1 - η) * (X - y)) ≤ p * ((1 - η) * (X - y)) := by
          have : (1 - η) * ((1 - η) * (X - y)) ≤ (1 - η) * (X - y) := by
            have := mul_le_mul_of_nonneg_right (show 1 - η ≤ 1 by linarith) hXy; linarith
          nlinarith
        nlinarith [hΦ]
  · rintro ⟨he, hR, hbuy, htime⟩
    rw [hrhs] at hbuy
    refine climb_sufficient hρ hκd m e R (fun i hi => hpath i (by omega)) hR ?_
    set o := (1 - η) * y + v - X with ho
    have hj : 0 ≤ max 0 (o - ρ) := le_max_left _ _
    refine buy_step hj (hpath m (by omega)) (add_nonneg hR (mul_nonneg (Nat.cast_nonneg _) hκd))
      hρ ?_
    have hy' : (1 - η) * climb η v e m + v = y := rfl
    rw [hy']
    have hdo : v - η * X - o = (1 - η) * (X - y) := by rw [ho]; ring
    have hcast : R + m * (κ * (v - η * X)) + κ * (v - η * X)
        = R + (m + 1 : ℕ) * (κ * (v - η * X)) := by push_cast; ring
    rcases le_total (o - ρ) 0 with hneg | hpos
    · rw [max_eq_left hneg, mul_zero, sub_zero, add_zero, hcast]
      refine EdgeSlack.edge_sufficient_eta hκ hd hreg (hpath (m + 1) le_rfl)
        (by linarith) (by linarith) ?_
      linarith
    · rw [max_eq_right hpos, hcast]
      refine EdgeSlack.edge_sufficient_eta hκ hd hreg (hpath (m + 1) le_rfl)
        (by linarith) (by linarith) ?_
      have hdρ : 0 ≤ v - η * X - ρ := by nlinarith
      rw [max_eq_right hdρ] at hbuy
      have : v - η * X - (ρ + (o - ρ)) = (1 - η) * (X - y) := by rw [← hdo]; ring
      rw [this, max_eq_right hXy]
      linarith

end OWRV.ClimbKernel
