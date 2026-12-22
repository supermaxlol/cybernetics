/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Adapted for OWRV by: Shehzad Ahmed
Adapted from TauCetiProject/TauCeti (TauCeti/Geometry/Convex/ConvexSpace/LocallyPathConnectedSpaceStdSimplex.lean @ d91980bdc255e6e50506be147ad9bcb88eb9fcc0).
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Topology.Algebra.Module.LocallyConvex
import OpenWorldRecursiveViability.Upstream.TauStdSimplex

/-!
# The standard simplex on a finite type is locally path connected

For a finite type `M`, the weights embed `StdSimplex ℝ M` onto the convex set
`stdSimplex ℝ M ⊆ M → ℝ`, and convex subsets of locally convex spaces are locally path connected.
Together with simple connectedness, this is the hypothesis under which maps out of a standard
simplex lift uniquely through covering maps (`IsCoveringMap.existsUnique_continuousMap_lifts`).
-/

public section

namespace Convexity.StdSimplex

/-- The standard simplex on a finite type is locally path connected, being homeomorphic to a
convex subset of `M → ℝ`. -/
instance locallyPathConnectedSpace (M : Type*) [Finite M] :
    LocallyPathConnectedSpace (StdSimplex ℝ M) := by
  have := Fintype.ofFinite M
  have := (convex_range_toFun_comp_weights ℝ M).locallyPathConnectedSpace
  exact (isEmbedding_toFun_comp_weights ℝ M).toHomeomorph.symm.locallyPathConnectedSpace

end Convexity.StdSimplex
