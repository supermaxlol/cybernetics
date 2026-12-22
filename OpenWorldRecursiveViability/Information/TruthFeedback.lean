/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Union

/-!
# Feedback against separately measured outcomes

A hypothesis describes a complete candidate history. Observations may have
bounded error. The filter keeps only candidates consistent with every supplied
measurement. The connection between a real world and a candidate, and the
accuracy and provenance of measurements, are external assumptions.
-/

namespace RDS.TruthFeedback
noncomputable section
open scoped Classical

variable {H I W : Type*}

def agrees (predict : H → I → ℝ) (tolerance : I → ℝ)
    (h : H) (sample : I × ℝ) : Prop :=
  |predict h sample.1 - sample.2| ≤ tolerance sample.1

def update (predict : H → I → ℝ) (tolerance : I → ℝ)
    (S : Finset H) (sample : I × ℝ) : Finset H :=
  S.filter (fun h => agrees predict tolerance h sample)

def review (predict : H → I → ℝ) (tolerance : I → ℝ)
    (S : Finset H) : List (I × ℝ) → Finset H
  | [] => S
  | sample :: rest => review predict tolerance (update predict tolerance S sample) rest

theorem review_mem (predict : H → I → ℝ) (tolerance : I → ℝ)
    (S : Finset H) (samples : List (I × ℝ)) (h : H) :
    h ∈ review predict tolerance S samples ↔
      h ∈ S ∧ ∀ z ∈ samples, agrees predict tolerance h z := by
  induction samples generalizing S with
  | nil => simp [review]
  | cons z zs ih =>
    rw [review, ih]
    simp only [update, Finset.mem_filter, List.mem_cons]
    constructor
    · rintro ⟨⟨hh, hz⟩, hzs⟩
      refine ⟨hh, ?_⟩
      intro y hy
      rcases hy with hy | hy
      · subst y
        exact hz
      · exact hzs y hy
    · rintro ⟨hh, hall⟩
      exact ⟨⟨hh, hall z (Or.inl rfl)⟩, fun y hy => hall y (Or.inr hy)⟩

/-- Correct bounded measurements cannot eliminate a represented truth. -/
theorem truth_retained (predict : H → I → ℝ) (tolerance : I → ℝ)
    {S : Finset H} {truth : H} (samples : List (I × ℝ))
    (hin : truth ∈ S) (haccurate : ∀ z ∈ samples, agrees predict tolerance truth z) :
    truth ∈ review predict tolerance S samples :=
  (review_mem predict tolerance S samples truth).2 ⟨hin, haccurate⟩

/-- A measured world retains its represented candidate when each supplied
measurement lies within the justified prediction tolerance. -/
theorem measured_truth_retained (predict : H → I → ℝ) (tolerance : I → ℝ)
    (measure : W → I → ℝ) (world : W) (queries : List I)
    {S : Finset H} {truth : H} (hin : truth ∈ S)
    (bounds : ∀ i ∈ queries, |predict truth i - measure world i| ≤ tolerance i) :
    truth ∈ review predict tolerance S (queries.map (fun i => (i, measure world i))) := by
  apply truth_retained predict tolerance _ hin
  intro z hz
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
  exact bounds i hi

/-- An empty review means the initial catalog and all supplied measurements
cannot jointly be correct for any single candidate. -/
theorem empty_explained (predict : H → I → ℝ) (tolerance : I → ℝ)
    {S : Finset H} {samples : List (I × ℝ)}
    (hempty : review predict tolerance S samples = ∅) (h : H) :
    ¬ (h ∈ S ∧ ∀ z ∈ samples, agrees predict tolerance h z) := by
  intro hh
  have hm := (review_mem predict tolerance S samples h).2 hh
  rw [hempty] at hm
  exact Finset.notMem_empty h hm

/-- A certificate must have at least one surviving candidate. -/
def Certified (S : Finset H) (safe : H → Prop) : Prop :=
  S.Nonempty ∧ ∀ h ∈ S, safe h

theorem empty_not_certified (safe : H → Prop) : ¬ Certified (∅ : Finset H) safe := by
  intro h
  exact Finset.not_nonempty_empty h.1

/-- Certification transfers to a physical claim only with a separate
representation-to-world implication and a retained true candidate. -/
theorem physical_certificate
    (predict : H → I → ℝ) (tolerance : I → ℝ)
    {S : Finset H} {samples : List (I × ℝ)} {truth : H} {world : W}
    {safe : H → Prop} {physicalSafe : W → Prop} {represents : W → H → Prop}
    (hin : truth ∈ S) (haccurate : ∀ z ∈ samples, agrees predict tolerance truth z)
    (rep : represents world truth)
    (bridge : ∀ w h, represents w h → safe h → physicalSafe w)
    (cert : Certified (review predict tolerance S samples) safe) :
    physicalSafe world :=
  bridge world truth rep (cert.2 truth (truth_retained predict tolerance samples hin haccurate))

/-- Even perfect agreement with the supplied measurements can certify the
wrong world when the true candidate is absent. The two candidates predict
the same reading. -/
theorem omitted_world_counterexample :
    ∃ (S : Finset Bool) (truth : Bool) (samples : List (Unit × ℝ)),
      truth ∉ S ∧
      Certified (review (fun (_ : Bool) (_ : Unit) => (0 : ℝ)) (fun _ => 0) S samples)
        (fun b => b = true) ∧
      truth ≠ true ∧
      (∀ z ∈ samples, agrees (fun (_ : Bool) (_ : Unit) => (0 : ℝ)) (fun _ => 0) truth z) := by
  refine ⟨{true}, false, [((), 0)], ?_⟩
  simp [Certified, review, update, agrees]

/-- Review only removes candidates. A missing truth requires revising the
catalog or the assumptions, followed by a new check. -/
theorem review_cannot_add (predict : H → I → ℝ) (tolerance : I → ℝ)
    (S : Finset H) (samples : List (I × ℝ)) :
    review predict tolerance S samples ⊆ S :=
  fun h hh => ((review_mem predict tolerance S samples h).1 hh).1

/-- If a true candidate was initially absent, a nonempty surviving catalog
need not contain it. The filtering mechanism cannot repair that omission. -/
theorem omitted_truth_stays_omitted (predict : H → I → ℝ) (tolerance : I → ℝ)
    {S : Finset H} {truth : H} (samples : List (I × ℝ)) (h : truth ∉ S) :
    truth ∉ review predict tolerance S samples :=
  fun hm => h (review_cannot_add predict tolerance S samples hm)

/-- Advance each surviving candidate to its possible successors and include
newly proposed candidates. This permits a change of representation type. -/
def advance {H H' : Type*} (next : H → Finset H') (added : Finset H')
    (current : Finset H) : Finset H' := by
  classical
  exact current.biUnion next ∪ added

/-- Alternate candidate expansion and measurement review across versions. -/
def revisionLoop {Hs Is : ℕ → Type*}
    (predict : (n : ℕ) → Hs n → Is n → ℝ) (tol : (n : ℕ) → Is n → ℝ)
    (samples : (n : ℕ) → List (Is n × ℝ))
    (next : (n : ℕ) → Hs n → Finset (Hs (n+1)))
    (added : (n : ℕ) → Finset (Hs (n+1))) (initial : Finset (Hs 0)) :
    (n : ℕ) → Finset (Hs n)
  | 0 => review (predict 0) (tol 0) initial (samples 0)
  | n+1 => review (predict (n+1)) (tol (n+1))
      (advance (next n) (added n) (revisionLoop predict tol samples next added initial n))
      (samples (n+1))

/-- A changing true state survives every revision if it starts represented,
each transition or addition includes its successor, and each measurement
respects the stated bound. No hypothesis here proves those premises in a
real application. -/
theorem revisionLoop_retains {Hs Is : ℕ → Type*}
    (predict : (n : ℕ) → Hs n → Is n → ℝ) (tol : (n : ℕ) → Is n → ℝ)
    (samples : (n : ℕ) → List (Is n × ℝ))
    (next : (n : ℕ) → Hs n → Finset (Hs (n+1)))
    (added : (n : ℕ) → Finset (Hs (n+1))) (initial : Finset (Hs 0))
    (truth : (n : ℕ) → Hs n) (h0 : truth 0 ∈ initial)
    (hstep : ∀ n, truth (n+1) ∈ next n (truth n) ∨ truth (n+1) ∈ added n)
    (hacc : ∀ n, ∀ z ∈ samples n, agrees (predict n) (tol n) (truth n) z) :
    ∀ n, truth n ∈ revisionLoop predict tol samples next added initial n := by
  classical
  intro n
  induction n with
  | zero => exact truth_retained (predict 0) (tol 0) (samples 0) h0 (hacc 0)
  | succ n ih =>
    change truth (n+1) ∈ review (predict (n+1)) (tol (n+1))
      (advance (next n) (added n) (revisionLoop predict tol samples next added initial n))
      (samples (n+1))
    apply truth_retained (predict (n+1)) (tol (n+1)) (samples (n+1)) ?_ (hacc (n+1))
    unfold advance
    rcases hstep n with h | h
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨truth n, ih, h⟩)
    · exact Finset.mem_union_right _ h

end
end RDS.TruthFeedback
