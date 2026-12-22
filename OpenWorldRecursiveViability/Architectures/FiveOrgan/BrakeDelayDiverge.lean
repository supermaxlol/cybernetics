/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Architectures.FiveOrgan.BrakeDelayExact
import OpenWorldRecursiveViability.Architectures.FiveOrgan.BrakeDelayUnstable

/-!
# Delayed Brake: explicit divergence from concrete starts for every delay `d ≥ 1`

Closes Open Question 6 (`README.md`). `BrakeDelayExact.exact_window` proved the exact stability
edge `kEdge d = 2 sin(π / (2(2d + 1)))` for every `d ≥ 1`, showing that above `kEdge d` *some*
real trajectory is unbounded, while divergence from a *specific* start was previously proved only
for `d = 1` (`BrakeDelay`) and `d = 2` (`BrakeDelay2`).

Method: every solution `x` of `x(n + d + 1) = x(n + d) - k * x(n)` is a linear combination of the
`d + 1` shifts `imp(n + j)` (`0 ≤ j ≤ d`) of the fundamental impulse trajectory `imp` started at
`(0, …, 0, 1)` (`repr_by_imp`), because the matrix of initial values of `imp(· + j)` is
anti-triangular with `1`s on the anti-diagonal. Hence if `imp` were bounded, every trajectory
would be bounded, contradicting `BrakeDelayExact.exact_edge_unstable`.

Results for every delay `d ≥ 1` and every gain `k > kEdge d`:
* **`imp_unbounded`**: the fundamental impulse start `(0, …, 0, 1)` diverges (`∀ B, ∃ n, B < |x n|`).
* **`basis_unbounded`**: every standard basis start `e_j` (`0 ≤ j ≤ d`, including `(1, 0, …, 0)` and
  `(0, …, 0, 1)`) diverges.
* **`const_unbounded`**: every nonzero constant start `(c, c, …, c)` (`c ≠ 0`) diverges.
* **`exists_decaying_nonzero`**: explains why `d = 1` ("every nonzero start diverges") does not
  extend to `d ≥ 2`: for every `d ≥ 2` and every `k ∈ (kEdge d, 1)` (non-empty by `kEdge_lt_one`),
  there exists a nonzero trajectory with `x 0 = 1` that decays exponentially to `0`.

Statements about the discrete recurrence only.
-/

namespace OWRV.BrakeDelayDiverge

open OWRV.BrakeDelayEdge OWRV.BrakeDelayExact OWRV.BrakeDelayUnstable Polynomial Real Finset

/-- One step on the `(d + 1)`-window state vector for `x(n + d + 1) = x(n + d) - k * x(n)`. -/
def stepVec (d : ℕ) (k : ℝ) (v : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  fun i =>
    if h : i.1 < d then v ⟨i.1 + 1, by omega⟩
    else v ⟨d, Nat.lt_succ_self d⟩ - k * v ⟨0, Nat.zero_lt_succ d⟩

/-- Trajectory of the delay-`d` brake recurrence from initial `(d + 1)`-window `init`. -/
def traj (d : ℕ) (k : ℝ) (init : Fin (d + 1) → ℝ) (n : ℕ) : ℝ :=
  ((stepVec d k)^[n] init) ⟨0, Nat.zero_lt_succ d⟩

theorem stepVec_iter (d : ℕ) (k : ℝ) (init : Fin (d + 1) → ℝ) :
    ∀ (m : ℕ) (n : ℕ) (i : Fin (d + 1)), i.1 = m →
      ((stepVec d k)^[n] init) i = traj d k init (n + m) := by
  intro m
  induction m with
  | zero =>
    intro n i hi
    have h0 : i = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext hi
    subst h0
    rfl
  | succ m ih =>
    intro n i hi
    have hmd : m < d := by have := i.2; omega
    have h1 := ih (n + 1) ⟨m, by omega⟩ rfl
    rw [Function.iterate_succ_apply'] at h1
    have hstep : stepVec d k ((stepVec d k)^[n] init) ⟨m, by omega⟩ =
        ((stepVec d k)^[n] init) ⟨m + 1, by omega⟩ := by
      simp [stepVec, hmd]
    rw [hstep] at h1
    have hi_eq : (⟨m + 1, by omega⟩ : Fin (d + 1)) = i := Fin.ext hi.symm
    rw [hi_eq] at h1
    rw [h1]
    congr 1; omega

theorem traj_init (d : ℕ) (k : ℝ) (init : Fin (d + 1) → ℝ) (i : Fin (d + 1)) :
    traj d k init i.1 = init i := by
  have h := stepVec_iter d k init i.1 0 i rfl
  simpa using h.symm

theorem traj_rec (d : ℕ) (k : ℝ) (init : Fin (d + 1) → ℝ) (n : ℕ) :
    traj d k init (n + d + 1) = traj d k init (n + d) - k * traj d k init n := by
  have h1 := stepVec_iter d k init d (n + 1) ⟨d, Nat.lt_succ_self d⟩ rfl
  have h2 := stepVec_iter d k init d n ⟨d, Nat.lt_succ_self d⟩ rfl
  have h0 := stepVec_iter d k init 0 n ⟨0, Nat.zero_lt_succ d⟩ rfl
  rw [Function.iterate_succ_apply'] at h1
  have hstep : stepVec d k ((stepVec d k)^[n] init) ⟨d, Nat.lt_succ_self d⟩ =
      ((stepVec d k)^[n] init) ⟨d, Nat.lt_succ_self d⟩ -
        k * ((stepVec d k)^[n] init) ⟨0, Nat.zero_lt_succ d⟩ := by
    simp [stepVec]
  rw [hstep] at h1
  have hidx : n + 1 + d = n + d + 1 := by omega
  rw [hidx] at h1
  rw [← h1, h2, h0, add_zero]

/-- Uniqueness: any sequence satisfying the delay-`d` recurrence equals `traj` from its first
`d + 1` values. -/
theorem eq_traj {d : ℕ} {k : ℝ} {x : ℕ → ℝ}
    (hrec : ∀ n, x (n + d + 1) = x (n + d) - k * x n) :
    ∀ n, x n = traj d k (fun i => x i.1) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n (d + 1) with hlt | hge
    · have := traj_init d k (fun i => x i.1) ⟨n, hlt⟩
      simpa using this.symm
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + d + 1 := ⟨n - (d + 1), by omega⟩
      rw [hrec m, traj_rec d k _ m, ih (m + d) (by omega), ih m (by omega)]

/-- Standard basis initial window `e_j` (`1` at coordinate `j`, `0` elsewhere). -/
def basisInit (d : ℕ) (j : Fin (d + 1)) : Fin (d + 1) → ℝ :=
  fun i => if i = j then 1 else 0

/-- Fundamental impulse initial window `(0, …, 0, 1)`. -/
def impInit (d : ℕ) : Fin (d + 1) → ℝ := basisInit d ⟨d, Nat.lt_succ_self d⟩

/-- Fundamental impulse trajectory started at `(0, …, 0, 1)`. -/
def imp (d : ℕ) (k : ℝ) : ℕ → ℝ := traj d k (impInit d)

theorem imp_lt (d : ℕ) (k : ℝ) {n : ℕ} (hn : n < d) : imp d k n = 0 := by
  have h := traj_init d k (impInit d) ⟨n, by omega⟩
  simpa [imp, impInit, basisInit, Fin.ext_iff, hn.ne] using h

theorem imp_eq_d (d : ℕ) (k : ℝ) : imp d k d = 1 := by
  have h := traj_init d k (impInit d) ⟨d, Nat.lt_succ_self d⟩
  simpa [imp, impInit, basisInit] using h

theorem imp_rec (d : ℕ) (k : ℝ) (n : ℕ) :
    imp d k (n + d + 1) = imp d k (n + d) - k * imp d k n :=
  traj_rec d k (impInit d) n

/-- **Every solution of the delay-`d` recurrence is a linear combination of shifts of `imp`.** -/
theorem repr_by_imp {d : ℕ} {k : ℝ} {x : ℕ → ℝ}
    (hrec : ∀ n, x (n + d + 1) = x (n + d) - k * x n) :
    ∃ c : Fin (d + 1) → ℝ, ∀ n, x n = ∑ j : Fin (d + 1), c j * imp d k (n + j.1) := by
  -- Match the first m values by back-substitution (anti-triangular with 1s on anti-diagonal)
  have hmatch : ∀ m ≤ d + 1,
      ∃ c : Fin (d + 1) → ℝ, ∀ i < m, x i = ∑ j : Fin (d + 1), c j * imp d k (i + j.1) := by
    intro m
    induction m with
    | zero =>
      intro _; exact ⟨fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ m ih =>
      intro hm
      obtain ⟨c, hc⟩ := ih (by omega)
      set idx : Fin (d + 1) := ⟨d - m, by omega⟩
      set S : ℝ := ∑ j ∈ univ.erase idx, c j * imp d k (m + j.1)
      let c' : Fin (d + 1) → ℝ := fun j => if j = idx then x m - S else c j
      refine ⟨c', fun i hi => ?_⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | hi_eq
      · -- For i < m, imp d k (i + (d - m)) = 0, so changing c at idx does not affect index i
        rw [hc i hilt]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = idx
        · subst hj
          have hlt : i + idx.1 < d := by dsimp only [idx]; omega
          simp [c', imp_lt d k hlt]
        · simp [c', hj]
      · -- For i = m, imp d k (m + (d - m)) = imp d k d = 1
        rw [hi_eq, ← Finset.add_sum_erase univ _ (Finset.mem_univ idx)]
        have hmidx : m + idx.1 = d := by dsimp only [idx]; omega
        have hterm : c' idx * imp d k (m + idx.1) = x m - S := by
          rw [hmidx, imp_eq_d]; simp [c']
        have hrest : ∑ j ∈ univ.erase idx, c' j * imp d k (m + j.1) = S := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ idx := (Finset.mem_erase.mp hj).1
          simp [c', hne]
        rw [hterm, hrest]; ring
  obtain ⟨c, hc⟩ := hmatch (d + 1) le_rfl
  refine ⟨c, fun n => ?_⟩
  set y : ℕ → ℝ := fun n => ∑ j : Fin (d + 1), c j * imp d k (n + j.1)
  have hy_rec : ∀ m, y (m + d + 1) = y (m + d) - k * y m := by
    intro m
    dsimp only [y]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : m + d + 1 + j.1 = (m + j.1) + d + 1 := by omega
    have h2 : m + d + j.1 = (m + j.1) + d := by omega
    rw [h1, h2, imp_rec d k (m + j.1)]
    ring
  have hx := eq_traj hrec n
  have hy := eq_traj hy_rec n
  have hinit : (fun i : Fin (d + 1) => x i.1) = (fun i : Fin (d + 1) => y i.1) := by
    funext i; exact hc i.1 i.2
  change x n = y n
  rw [hx, hy, hinit]

/-- **Fundamental impulse start `(0, …, 0, 1)` diverges for every `d ≥ 1` and `k > kEdge d`.** -/
theorem imp_unbounded {d : ℕ} (hd : 1 ≤ d) {k : ℝ} (hk : kEdge d < k) :
    ∀ B, ∃ n, B < |imp d k n| := by
  by_contra hno
  push Not at hno
  obtain ⟨B, hB⟩ := hno
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  obtain ⟨x, hrec, hunb⟩ := exact_edge_unstable hd hk
  obtain ⟨c, hc⟩ := repr_by_imp hrec
  obtain ⟨n, hn⟩ := hunb ((∑ j : Fin (d + 1), |c j|) * B)
  have hle : |x n| ≤ (∑ j : Fin (d + 1), |c j|) * B := by
    rw [hc n, Finset.sum_mul]
    calc |∑ j : Fin (d + 1), c j * imp d k (n + j.1)|
        ≤ ∑ j : Fin (d + 1), |c j * imp d k (n + j.1)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin (d + 1), |c j| * |imp d k (n + j.1)| := by
            refine Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j : Fin (d + 1), |c j| * B :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
  linarith

/-- For any basis index `j < d`, shifting `traj d k (basisInit d j)` by `j + 1` gives `-k * imp`. -/
theorem basis_shift_eq_imp {d : ℕ} {k : ℝ} (j : Fin (d + 1)) (hj : j.1 < d) :
    ∀ n, traj d k (basisInit d j) (n + j.1 + 1) = (-k) * imp d k n := by
  set z : ℕ → ℝ := traj d k (basisInit d j)
  -- First show z m = 0 for all j.1 < m ≤ d + j.1
  have hzero : ∀ m, j.1 < m → m ≤ d + j.1 → z m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hgt hle
      rcases lt_or_ge m (d + 1) with hlt | hge
      · have hi := traj_init d k (basisInit d j) ⟨m, hlt⟩
        have hne : (⟨m, hlt⟩ : Fin (d + 1)) ≠ j := by
          intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
        simpa [z, basisInit, hne] using hi
      · obtain ⟨r, rfl⟩ : ∃ r, m = r + d + 1 := ⟨m - (d + 1), by omega⟩
        have hr_lt_j : r < j.1 := by omega
        have hzr : z r = 0 := by
          have hi := traj_init d k (basisInit d j) ⟨r, by omega⟩
          have hne : (⟨r, by omega⟩ : Fin (d + 1)) ≠ j := by
            intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
          simpa [z, basisInit, hne] using hi
        have hzrd : z (r + d) = 0 := ih (r + d) (by omega) (by omega) (by omega)
        have hrec := traj_rec d k (basisInit d j) r
        change z (r + d + 1) = z (r + d) - k * z r at hrec
        rw [hrec, hzrd, hzr]; ring
  set y : ℕ → ℝ := fun n => z (n + j.1 + 1)
  set w : ℕ → ℝ := fun n => (-k) * imp d k n
  have hy_rec : ∀ n, y (n + d + 1) = y (n + d) - k * y n := by
    intro n
    dsimp only [y]
    have h1 : n + d + 1 + j.1 + 1 = (n + j.1 + 1) + d + 1 := by omega
    have h2 : n + d + j.1 + 1 = (n + j.1 + 1) + d := by omega
    rw [h1, h2]
    exact traj_rec d k (basisInit d j) (n + j.1 + 1)
  have hw_rec : ∀ n, w (n + d + 1) = w (n + d) - k * w n := by
    intro n; dsimp only [w]; rw [imp_rec d k n]; ring
  have hinit : (fun i : Fin (d + 1) => y i.1) = (fun i : Fin (d + 1) => w i.1) := by
    funext i
    dsimp only [y, w]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with hilt | hi_eq
    · rw [imp_lt d k hilt, mul_zero]
      exact hzero (i.1 + j.1 + 1) (by omega) (by omega)
    · rw [hi_eq, imp_eq_d, mul_one]
      have hrec := traj_rec d k (basisInit d j) j.1
      change z (j.1 + d + 1) = z (j.1 + d) - k * z j.1 at hrec
      have hcomm1 : d + j.1 + 1 = j.1 + d + 1 := by omega
      have hz_jd : z (j.1 + d) = 0 := hzero (j.1 + d) (by omega) (by omega)
      have hz_j : z j.1 = 1 := by
        have hi := traj_init d k (basisInit d j) j
        simpa [z, basisInit] using hi
      rw [hcomm1, hrec, hz_jd, hz_j]; ring
  intro n
  change y n = w n
  rw [eq_traj hy_rec n, eq_traj hw_rec n, hinit]

/-- **Every standard basis start `e_j` (`0 ≤ j ≤ d`) diverges for every `d ≥ 1` and `k > kEdge d`.**
Covers `(1, 0, …, 0)`, `(0, …, 0, 1)`, and every intermediate single-step impulse. -/
theorem basis_unbounded {d : ℕ} (hd : 1 ≤ d) {k : ℝ} (hk : kEdge d < k) (j : Fin (d + 1)) :
    ∀ B, ∃ n, B < |traj d k (basisInit d j) n| := by
  have hkpos : 0 < k := (edge_pos d).trans hk
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2) with hjlt | hj_eq
  · intro B
    obtain ⟨n, hn⟩ := imp_unbounded hd hk (max B 0 / k)
    refine ⟨n + j.1 + 1, ?_⟩
    rw [basis_shift_eq_imp j hjlt n, abs_mul, abs_neg, abs_of_pos hkpos]
    have hlt : max B 0 < k * |imp d k n| := by
      have := (div_lt_iff₀ hkpos).mp hn; linarith
    exact lt_of_le_of_lt (le_max_left B 0) hlt
  · have hj : j = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hj_eq
    subst hj
    exact imp_unbounded hd hk

/-- **Every nonzero constant start `(c, c, …, c)` diverges for every `d ≥ 1` and `k > kEdge d`.** -/
theorem const_unbounded {d : ℕ} (hd : 1 ≤ d) {k c : ℝ} (hk : kEdge d < k) (hc : c ≠ 0) :
    ∀ B, ∃ n, B < |traj d k (fun _ => c) n| := by
  have hkpos : 0 < k := (edge_pos d).trans hk
  set z : ℕ → ℝ := traj d k (fun _ => c)
  set Δ : ℕ → ℝ := fun n => z (n + 1) - z n
  set w : ℕ → ℝ := fun n => (-k * c) * imp d k n
  have hΔ_rec : ∀ n, Δ (n + d + 1) = Δ (n + d) - k * Δ n := by
    intro n
    dsimp only [Δ]
    have h1 := traj_rec d k (fun _ => c) (n + 1)
    have h0 := traj_rec d k (fun _ => c) n
    have he1 : n + d + 1 + 1 = n + 1 + d + 1 := by omega
    have he2 : n + d + 1 = n + 1 + d := by omega
    change z (n + d + 1 + 1) - z (n + d + 1) = (z (n + d + 1) - z (n + d)) - k * (z (n + 1) - z n)
    change z (n + 1 + d + 1) = z (n + 1 + d) - k * z (n + 1) at h1
    change z (n + d + 1) = z (n + d) - k * z n at h0
    rw [he1, h1, ← he2, h0]; ring
  have hw_rec : ∀ n, w (n + d + 1) = w (n + d) - k * w n := by
    intro n; dsimp only [w]; rw [imp_rec d k n]; ring
  have hinit : (fun i : Fin (d + 1) => Δ i.1) = (fun i : Fin (d + 1) => w i.1) := by
    funext i
    dsimp only [Δ, w]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with hilt | hi_eq
    · rw [imp_lt d k hilt, mul_zero]
      have h1 : z (i.1 + 1) = c := traj_init d k (fun _ => c) ⟨i.1 + 1, by omega⟩
      have h0 : z i.1 = c := traj_init d k (fun _ => c) i
      rw [h1, h0, sub_self]
    · rw [hi_eq, imp_eq_d, mul_one]
      have hrec := traj_rec d k (fun _ => c) 0
      change z (0 + d + 1) = z (0 + d) - k * z 0 at hrec
      simp only [zero_add] at hrec
      have hz0 : z 0 = c := traj_init d k (fun _ => c) ⟨0, Nat.zero_lt_succ d⟩
      rw [hrec, hz0]; ring
  have hΔ_eq : ∀ n, Δ n = (-k * c) * imp d k n := fun n => by
    change Δ n = w n
    rw [eq_traj hΔ_rec n, eq_traj hw_rec n, hinit]
  by_contra hno
  push Not at hno
  obtain ⟨B, hB⟩ := hno
  have hkc : 0 < k * |c| := mul_pos hkpos (abs_pos.mpr hc)
  obtain ⟨n, hn⟩ := imp_unbounded hd hk (2 * max B 0 / (k * |c|))
  have h1 : 2 * max B 0 < (k * |c|) * |imp d k n| := by
    have := (div_lt_iff₀ hkc).mp hn; linarith
  have h2 : |Δ n| = (k * |c|) * |imp d k n| := by
    rw [hΔ_eq n, abs_mul, abs_mul, abs_neg, abs_of_pos hkpos]
  have h3 : |Δ n| ≤ |z (n + 1)| + |z n| := abs_sub _ _
  have h4 : |z (n + 1)| ≤ max B 0 := (hB (n + 1)).trans (le_max_left B 0)
  have h5 : |z n| ≤ max B 0 := (hB n).trans (le_max_left B 0)
  linarith

/-! ### Why `d ≥ 2` differs from `d = 1`: decaying nonzero trajectories exist above the edge -/

/-- For every delay `d ≥ 2`, the stability edge `kEdge d` lies strictly below `1`. -/
theorem kEdge_lt_one {d : ℕ} (hd : 2 ≤ d) : kEdge d < 1 := by
  unfold kEdge θ
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have harg_pos : 0 < π / (2 * (2 * (d : ℝ) + 1)) := by positivity
  have harg : π / (2 * (2 * (d : ℝ) + 1)) < π / 6 := by
    apply div_lt_div_of_pos_left pi_pos (by positivity)
    linarith
  have hsin : sin (π / (2 * (2 * (d : ℝ) + 1))) < sin (π / 6) :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos, harg_pos]) (by linarith [pi_pos]) harg
  rw [sin_pi_div_six] at hsin
  have heq : π / (2 * (d : ℝ) + 1) / 2 = π / (2 * (2 * (d : ℝ) + 1)) := by
    rw [div_div, mul_comm]
  rw [heq]
  linarith

private theorem one_le_norm_prod (s : Multiset ℂ) (h : ∀ z ∈ s, 1 ≤ ‖z‖) : 1 ≤ ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih (fun z hz => h z (Multiset.mem_cons_of_mem hz))
    nlinarith [norm_nonneg a, norm_nonneg s.prod]

/-- **Why `d = 1` is special:** for every `d ≥ 2` and every `k` with `0 < k < 1` (in particular
for every `k ∈ (kEdge d, 1)`), there exists a nonzero real trajectory starting at `x 0 = 1` that
decays geometrically to `0`. Thus "every nonzero start diverges above `kEdge d`" holds only at
`d = 1`, whereas every basis start and every nonzero constant start diverge for all `d ≥ 1`. -/
theorem exists_decaying_nonzero {d : ℕ} (hd : 1 ≤ d) {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ∃ x : ℕ → ℝ, x 0 = 1 ∧ (∀ n, x (n + d + 1) = x (n + d) - k * x n) ∧
      ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ n, |x n| ≤ r ^ n := by
  set P : ℂ[X] := X ^ (d + 1) - X ^ d + C (k : ℂ) with hP
  have hdeg : (X ^ d - C (k : ℂ) : ℂ[X]).degree < (X ^ (d + 1) : ℂ[X]).degree := by
    rw [degree_X_pow]
    calc (X ^ d - C (k : ℂ) : ℂ[X]).degree ≤ d := by
          refine (degree_sub_le _ _).trans (max_le (degree_X_pow_le d) ?_)
          exact degree_C_le.trans (by exact_mod_cast Nat.zero_le d)
      _ < (d + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self d
  have hm : P.Monic := by
    have : P = X ^ (d + 1) - (X ^ d - C (k : ℂ)) := by rw [hP]; ring
    rw [this]
    exact (monic_X_pow (d + 1)).sub_of_left hdeg
  have hc : P.coeff 0 = (k : ℂ) := by
    simp [hP, coeff_X_pow, show d ≠ 0 by omega, show (0 : ℕ) ≠ d by omega]
  have hv := (IsAlgClosed.splits P).coeff_zero_eq_prod_roots_of_monic hm
  rw [hc] at hv
  have hnorm : ‖P.roots.prod‖ = k := by
    have h1 := congrArg norm hv
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk0] at h1
    exact h1.symm
  have hsmall : ∃ w : ℂ, ‖w‖ < 1 ∧ w ^ (d + 1) - w ^ d + (k : ℂ) = 0 := by
    by_contra hno
    push Not at hno
    have hge : 1 ≤ ‖P.roots.prod‖ := one_le_norm_prod _ fun z hz => by
      have hr : P.IsRoot z := (mem_roots hm.ne_zero).mp hz
      by_contra hz1
      push Not at hz1
      exact hno z hz1 (by simpa [hP] using hr)
    linarith
  obtain ⟨w, hw, hroot⟩ := hsmall
  refine ⟨fun n => (w ^ n).re, by simp, fun n => ?_, ‖w‖, norm_nonneg w, hw, fun n => ?_⟩
  · dsimp only
    have hpow : w ^ (n + d + 1) = w ^ (n + d) - (k : ℂ) * w ^ n := by
      have : w ^ (n + d + 1) - w ^ (n + d) + (k : ℂ) * w ^ n =
          w ^ n * (w ^ (d + 1) - w ^ d + (k : ℂ)) := by ring
      rw [hroot, mul_zero] at this
      linear_combination this
    rw [hpow, Complex.sub_re, Complex.re_ofReal_mul]
  · calc |(w ^ n).re| ≤ ‖w ^ n‖ := Complex.abs_re_le_norm (w ^ n)
      _ = ‖w‖ ^ n := norm_pow w n

end OWRV.BrakeDelayDiverge
