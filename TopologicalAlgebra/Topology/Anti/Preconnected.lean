/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Anti.Property

/-!
# Preconnectedness: spectrum and anti-property

## Main results

* `inSpectrum_preconnectedSpace_iff`: the spectrum consists of the types with at most one point.
* `anti_preconnectedSpace_iff`: the anti-preconnected spaces are the totally disconnected ones.
-/

open Set

namespace TopologicalAlgebra

universe u

variable {X : Type u}

/-- Every topology on `X` is preconnected if and only if `X` has at most one point. -/
theorem inSpectrum_preconnectedSpace_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ PreconnectedSpace Y) X ↔ Subsingleton X := by
  constructor
  · intro h
    -- A preconnected discrete space has at most one point.
    let _ : TopologicalSpace X := ⊥
    have : DiscreteTopology X := ⟨rfl⟩
    have : PreconnectedSpace X := h ⊥
    exact ⟨fun x y ↦ (continuous_id (X := X)).isConst_of_preconnectedSpace x y⟩
  · intro _ t
    exact ⟨subsingleton_univ.isPreconnected⟩

/-- A space is anti-preconnected if and only if it is totally disconnected. -/
theorem anti_preconnectedSpace_iff [TopologicalSpace X] :
    Anti (fun Y [TopologicalSpace Y] ↦ PreconnectedSpace Y) X ↔ TotallyDisconnectedSpace X := by
  constructor
  · intro h
    refine ⟨fun s _ hs ↦ (Set.subsingleton_coe s).1 ?_⟩
    exact inSpectrum_preconnectedSpace_iff.1 (h s (isPreconnected_iff_preconnectedSpace.1 hs))
  · intro _ s hs
    refine inSpectrum_preconnectedSpace_iff.2 ((Set.subsingleton_coe s).2 ?_)
    exact (isPreconnected_iff_preconnectedSpace.2 hs).subsingleton

end TopologicalAlgebra
