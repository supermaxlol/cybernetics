/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Core.RecursiveViability
import OpenWorldRecursiveViability.Dynamics.CoupledEndogenous
import OpenWorldRecursiveViability.Resources.ResourceEcology

/-!
# Kernel bridges (OWRV-2)

The environment-drift threshold (`CoupledEndogenous.rate_iff`) and the resource line
(`ResourceEcology.sustain_iff`) were proved about explicit paths. Here both are restated as
viability kernels of `RecursiveViability.Sys` instances, so the environment coordinate `e` and the
resource coordinate `R` sit in the same kind of object as the rest of the framework.

* `kern_iff_run` — for a deterministic system (one world move), a state is in the kernel iff some
  action sequence keeps its trajectory in `K` forever.
* `drift_kern_iff` — the kernel of the drift system is `{e | |e| ≤ X}` when `v ≤ r + η·X`, and empty
  otherwise.
* `resource_kern_iff` — the kernel of the resource system is exactly the sustainable states, i.e.
  `S ≥ 0` and the line `γS + (1+γ)(q − q*) ≥ 0`.
-/

namespace OWRV.KernelBridges

open OWRV.RecursiveViability

variable {X A : Type*}

/-- **Deterministic kernel = an infinite safe run exists.** -/
theorem kern_iff_run [Nonempty A] (S : Sys X A Unit) (hadm : ∀ x, () ∈ S.adm x) (x : X) :
    x ∈ Kern S ↔ ∃ (z : ℕ → X) (a : ℕ → A), z 0 = x ∧
      (∀ n, z (n + 1) = S.F (z n) (a n) ()) ∧ ∀ n, z n ∈ S.K := by
  classical
  constructor
  · intro hx
    have hstep : ∀ y ∈ Kern S, ∃ b, S.F y b () ∈ Kern S := fun y hy => by
      obtain ⟨b, hb⟩ := (kern_inv S).2 y hy
      exact ⟨b, hb () (hadm y)⟩
    let sel : X → A := fun y =>
      if h : ∃ b, S.F y b () ∈ Kern S then h.choose else Classical.arbitrary A
    let z : ℕ → X := fun n => (fun y => S.F y (sel y) ())^[n] x
    have hz : ∀ n, z (n + 1) = S.F (z n) (sel (z n)) () := fun n =>
      Function.iterate_succ_apply' _ n x
    have hk : ∀ n, z n ∈ Kern S := by
      intro n
      induction n with
      | zero => exact hx
      | succ k ih =>
        rw [hz k]
        have h := hstep _ ih
        simp only [sel, dite_eq_left_of_eq_true (eq_true h)]
        exact h.choose_spec
    exact ⟨z, fun n => sel (z n), rfl, hz, fun n => (kern_inv S).1 (hk n)⟩
  · rintro ⟨z, a, h0, hz, hK⟩
    refine ⟨Set.range z, ⟨?_, ?_⟩, ⟨0, h0⟩⟩
    · rintro _ ⟨n, rfl⟩; exact hK n
    · rintro _ ⟨n, rfl⟩
      refine ⟨a n, fun w _ => ?_⟩
      cases w
      exact ⟨n + 1, hz n⟩

/-! ## Environment drift -/

/-- Error `e`, bounded response `u` with `|u| ≤ r`, drift `v`, shaping `η`, tolerance band `|e| ≤ X`. -/
noncomputable def driftSys (η v r X : ℝ) : Sys ℝ {u : ℝ // |u| ≤ r} Unit where
  F e u _ := (1 - η) * e + v - u.1
  adm _ := Set.univ
  K := {e | |e| ≤ X}

/-- **The drift threshold is a kernel.** -/
theorem drift_kern_iff {η v r X e0 : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hv0 : 0 ≤ v) (hr : 0 ≤ r) :
    e0 ∈ Kern (driftSys η v r X) ↔ |e0| ≤ X ∧ v ≤ r + η * X := by
  have : Nonempty {u : ℝ // |u| ≤ r} := ⟨⟨0, by simpa using hr⟩⟩
  rw [kern_iff_run _ (fun _ => Set.mem_univ _)]
  constructor
  · rintro ⟨z, a, h0, hz, hK⟩
    have hK' : ∀ n, |z n| ≤ X := hK
    refine ⟨h0 ▸ hK' 0, ?_⟩
    exact (CoupledEndogenous.rate_iff hη0 hη1 hv0 hr (h0 ▸ hK' 0)).mp
      ⟨z, fun n => (a n).1, ⟨fun n => hz n, fun n => (a n).2⟩, rfl, hK'⟩
  · rintro ⟨h0, hv⟩
    obtain ⟨_, u, hp, he0, hall⟩ :=
      (CoupledEndogenous.rate_iff hη0 hη1 hv0 hr h0).mpr hv
    exact ⟨_, fun n => ⟨u n, hp.bound n⟩, he0, fun n => hp.step n, hall⟩

/-- Faster drift than response plus shaping: the kernel is empty. -/
theorem drift_kern_empty {η v r X : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hv0 : 0 ≤ v) (hr : 0 ≤ r)
    (hv : r + η * X < v) : Kern (driftSys η v r X) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _e he =>
    absurd ((drift_kern_iff hη0 hη1 hv0 hr).mp he).2 (not_le.mpr hv)

/-! ## Resource stock and regeneration -/

/-- State `(S, q)`: stock and regeneration. Action `(c, i)`: use `c ≥ m` and restoration `i ≥ 0`. -/
def resourceSys (β γ m : ℝ) : Sys (ℝ × ℝ) {p : ℝ × ℝ // m ≤ p.1 ∧ 0 ≤ p.2} Unit where
  F s a _ := (s.1 + s.2 - a.1.1 - a.1.2, s.2 - β * a.1.1 + γ * a.1.2)
  adm _ := Set.univ
  K := {s | 0 ≤ s.1}

/-- **The resource kernel is the set of sustainable states.** -/
theorem resource_kern_iff_sustainable (β γ m S0 q0 : ℝ) :
    (S0, q0) ∈ Kern (resourceSys β γ m) ↔ ResourceEcology.Sustainable β γ m S0 q0 := by
  have : Nonempty {p : ℝ × ℝ // m ≤ p.1 ∧ 0 ≤ p.2} := ⟨⟨(m, 0), le_rfl, le_rfl⟩⟩
  rw [kern_iff_run _ (fun _ => Set.mem_univ _)]
  constructor
  · rintro ⟨z, a, h0, hz, hK⟩
    refine ⟨fun n => (z n).1, fun n => (z n).2, fun n => (a n).1.1, fun n => (a n).1.2,
      ⟨fun n => by rw [hz n]; rfl, fun n => by rw [hz n]; rfl, fun n => (a n).2.1,
        fun n => (a n).2.2⟩, by simp [h0], by simp [h0], fun n => hK n⟩
  · rintro ⟨S, q, c, i, h, hS, hq, hall⟩
    refine ⟨fun n => (S n, q n), fun n => ⟨(c n, i n), h.need n, h.inv n⟩, by simp [hS, hq], ?_,
      fun n => hall n⟩
    intro n
    simp only [resourceSys, Prod.mk.injEq]
    exact ⟨h.stock n, h.regen n⟩

/-- **The resource line is a kernel.** -/
theorem resource_kern_iff {β γ m S0 q0 : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) (hm : 0 ≤ m) :
    (S0, q0) ∈ Kern (resourceSys β γ m) ↔
      0 ≤ S0 ∧ 0 ≤ γ * S0 + (1 + γ) * (q0 - ResourceEcology.qstar β γ m) := by
  rw [resource_kern_iff_sustainable]
  constructor
  · intro h
    have hS0 : 0 ≤ S0 := by obtain ⟨S, -, -, -, -, rfl, -, hS⟩ := h; exact hS 0
    exact ⟨hS0, (ResourceEcology.sustain_iff hγ hβ hm hS0).mp h⟩
  · rintro ⟨hS0, hl⟩
    exact (ResourceEcology.sustain_iff hγ hβ hm hS0).mpr hl

/-- **One state, two coordinates.** The product system (environment error and resource state
evolving side by side, each with its own action) has as kernel exactly the product of the two
kernels: viability needs both thresholds at once. -/
def prodSys {X₁ X₂ A₁ A₂ : Type*} (S₁ : Sys X₁ A₁ Unit) (S₂ : Sys X₂ A₂ Unit) :
    Sys (X₁ × X₂) (A₁ × A₂) Unit where
  F x a w := (S₁.F x.1 a.1 w, S₂.F x.2 a.2 w)
  adm _ := Set.univ
  K := S₁.K ×ˢ S₂.K

theorem prod_kern {X₁ X₂ A₁ A₂ : Type*} [Nonempty A₁] [Nonempty A₂] (S₁ : Sys X₁ A₁ Unit)
    (S₂ : Sys X₂ A₂ Unit) (h₁ : ∀ x, () ∈ S₁.adm x) (h₂ : ∀ x, () ∈ S₂.adm x) (x : X₁ × X₂) :
    x ∈ Kern (prodSys S₁ S₂) ↔ x.1 ∈ Kern S₁ ∧ x.2 ∈ Kern S₂ := by
  rw [kern_iff_run _ (fun _ => Set.mem_univ _), kern_iff_run _ h₁, kern_iff_run _ h₂]
  constructor
  · rintro ⟨z, a, h0, hz, hK⟩
    exact ⟨⟨fun n => (z n).1, fun n => (a n).1, by simp [h0], fun n => by simp only [hz n]; rfl,
        fun n => (hK n).1⟩,
      ⟨fun n => (z n).2, fun n => (a n).2, by simp [h0], fun n => by simp only [hz n]; rfl,
        fun n => (hK n).2⟩⟩
  · rintro ⟨⟨z₁, a₁, h01, hz1, hK1⟩, ⟨z₂, a₂, h02, hz2, hK2⟩⟩
    refine ⟨fun n => (z₁ n, z₂ n), fun n => (a₁ n, a₂ n), by simp [h01, h02], fun n => ?_,
      fun n => ⟨hK1 n, hK2 n⟩⟩
    simp only [prodSys, hz1 n, hz2 n]

/-- **Both thresholds at once.** An agent facing drift and running down a resource is viable iff it is
inside the drift band with `v ≤ r + η·X` and on the right side of the resource line. -/
theorem env_resource_kern_iff {η v r X β γ m e0 S0 q0 : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hv0 : 0 ≤ v) (hr : 0 ≤ r) (hγ : 0 < γ) (hβ : 0 ≤ β) (hm : 0 ≤ m) :
    (e0, (S0, q0)) ∈ Kern (prodSys (driftSys η v r X) (resourceSys β γ m)) ↔
      (|e0| ≤ X ∧ v ≤ r + η * X) ∧
        (0 ≤ S0 ∧ 0 ≤ γ * S0 + (1 + γ) * (q0 - ResourceEcology.qstar β γ m)) := by
  have : Nonempty {u : ℝ // |u| ≤ r} := ⟨⟨0, by simpa using hr⟩⟩
  have : Nonempty {p : ℝ × ℝ // m ≤ p.1 ∧ 0 ≤ p.2} := ⟨⟨(m, 0), le_rfl, le_rfl⟩⟩
  rw [prod_kern _ _ (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)]
  exact and_congr (drift_kern_iff hη0 hη1 hv0 hr) (resource_kern_iff hγ hβ hm)

end OWRV.KernelBridges
