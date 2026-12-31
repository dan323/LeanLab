/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Anti.Normal
import TopologicalAlgebra.Topology.Anti.Separation
import TopologicalAlgebra.Topology.Examples.Partition

/-!
# Semiregular spaces

A set is *regular open* if it is the interior of its closure. A space is *semiregular* if the
regular open sets form a base.

## Main results

* Regular spaces are semiregular, so partition spaces are.
* The spectrum of semiregularity consists of the types with at most one point.
-/

open Set Topology

namespace TopologicalAlgebra

universe u

variable {X : Type u}

/-- A space is semiregular if every open neighbourhood of a point contains a regular open one. -/
class SemiregularSpace (X : Type u) [TopologicalSpace X] : Prop where
  exists_regularOpen : ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
    ∃ V : Set X, interior (closure V) = V ∧ x ∈ V ∧ V ⊆ U

instance (priority := 100) [TopologicalSpace X] [RegularSpace X] : SemiregularSpace X := by
  refine ⟨fun x U hU hx ↦ ?_⟩
  obtain ⟨K, hK, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hx)
  -- The interior of the closure of `interior K` lies in the closed set `K`.
  have hsub : interior (closure (interior K)) ⊆ U :=
    interior_subset.trans ((closure_minimal interior_subset hKc).trans hKU)
  refine ⟨interior (closure (interior K)), ?_, ?_, hsub⟩
  · refine Subset.antisymm (interior_mono ?_) (interior_maximal ?_ isOpen_interior)
    · exact closure_minimal interior_subset isClosed_closure
    · exact subset_closure
  · exact interior_maximal subset_closure isOpen_interior (mem_interior_iff_mem_nhds.2 hK)

theorem semiregularSpace_partitionTopology (r : Setoid X) :
    @SemiregularSpace X (partitionTopology r) := by
  let _ := partitionTopology r
  have := regularSpace_partitionTopology r
  infer_instance

/-- Every topology on `X` is semiregular if and only if `X` has at most one point. -/
theorem inSpectrum_semiregularSpace_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ SemiregularSpace Y) X ↔ Subsingleton X := by
  constructor
  · intro h
    refine ⟨fun a b ↦ by_contra fun hab ↦ ?_⟩
    -- In the particular point topology at `a`, the open set `{a}` is dense.
    let _ := particularPoint a
    have : SemiregularSpace X := h _
    have hopen : IsOpen ({a} : Set X) := fun _ ↦ rfl
    obtain ⟨V, hV, haV, hVa⟩ := SemiregularSpace.exists_regularOpen a {a} hopen rfl
    have hdense : Dense V := dense_iff_inter_open.2 fun W hW hne ↦ ⟨a, hW hne, haV⟩
    rw [hdense.closure_eq, interior_univ] at hV
    exact hab (hVa (hV ▸ mem_univ b)).symm
  · intro _ t
    refine ⟨fun x U _ hx ↦ ⟨univ, by rw [closure_univ, interior_univ], mem_univ x, fun y _ ↦ ?_⟩⟩
    exact Subsingleton.elim x y ▸ hx

end TopologicalAlgebra
