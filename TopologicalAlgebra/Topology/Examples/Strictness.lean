/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Compactness.Pseudocompact
import TopologicalAlgebra.Topology.Examples.SetTopologies
import TopologicalAlgebra.Topology.Separation.Semiregular

/-!
# Examples showing that implications are strict

## Main results

* An infinite particular point space is feebly compact but not countably compact.
* An excluded point space with three points or more is semiregular but not regular.
-/

open Set Topology

namespace TopologicalAlgebra

universe u

variable {X : Type u}

/-- Particular point spaces are feebly compact: every nonempty open set contains the point. -/
theorem feeblyCompactSpace_includedSet_singleton (a : X) :
    @FeeblyCompactSpace X (includedSet {a}) := by
  let _ := includedSet ({a} : Set X)
  refine ⟨fun U hU hne hlf ↦ ?_⟩
  obtain ⟨V, hV, hfin⟩ := hlf a
  refine infinite_univ (α := ℕ) (hfin.subset fun n _ ↦ ?_)
  exact ⟨a, hU n (hne n) rfl, mem_of_mem_nhds hV⟩

/-- An infinite particular point space is not countably compact. -/
theorem not_countablyCompactSpace_includedSet_singleton [Infinite X] (a : X) :
    ¬ @CountablyCompactSpace X (includedSet {a}) := by
  intro _
  let _ := includedSet ({a} : Set X)
  have : Infinite ({a}ᶜ : Set X) := (finite_singleton a).infinite_compl.to_subtype
  let e := Infinite.natEmbedding ({a}ᶜ : Set X)
  -- A sequence of other points has no cluster point, as `{a, y}` is a neighbourhood of `y`.
  obtain ⟨y, -, hy⟩ := isCountablyCompact_iff_seq_clusterPt.1
    CountablyCompactSpace.isCountablyCompact_univ (fun n ↦ (e n).val)
    (Filter.Eventually.of_forall fun _ ↦ mem_univ _)
  have hopen : IsOpen ({y, a} : Set X) := fun _ ↦
    singleton_subset_iff.2 (mem_insert_of_mem _ rfl)
  have hfreq := mapClusterPt_iff_frequently.1 hy _ (hopen.mem_nhds (mem_insert _ _))
  have hfin : {n : ℕ | (e n).val ∈ ({y, a} : Set X)}.Finite := by
    refine ((finite_singleton y).preimage
      (Subtype.val_injective.comp e.injective).injOn).subset fun n hn ↦ ?_
    exact hn.resolve_right (e n).property
  exact Nat.frequently_atTop_iff_infinite.1 hfreq hfin

/-- With two other points, the excluded point topology is semiregular. -/
theorem semiregularSpace_excludedSet_singleton {a : X} (h : ∀ x, ∃ y, y ≠ x ∧ y ≠ a) :
    @SemiregularSpace X (excludedSet {a}) := by
  let _ := excludedSet ({a} : Set X)
  refine ⟨fun x U hU hx ↦ ?_⟩
  by_cases hxa : x = a
  · -- The only open set containing `a` is the whole space.
    have : U = univ := hU ⟨x, hx, hxa⟩
    exact ⟨univ, by rw [closure_univ, interior_univ], mem_univ x, this.symm.subset⟩
  refine ⟨{x}, ?_, rfl, singleton_subset_iff.2 hx⟩
  obtain ⟨y, hyx, hya⟩ := h x
  rw [closure_excludedSet _ (singleton_nonempty x), interior_excludedSet]
  · ext z
    refine ⟨fun ⟨hz, hza⟩ ↦ hz.resolve_right hza, fun hz ↦ ⟨Or.inl hz, fun hza ↦ hxa ?_⟩⟩
    exact (mem_singleton_iff.1 hz).symm.trans hza
  · intro huniv
    exact (huniv ▸ mem_univ y : y ∈ ({x} ∪ {a} : Set X)).elim hyx hya

/-- With another point, the excluded point topology is not regular. -/
theorem not_regularSpace_excludedSet_singleton {a b : X} (hab : b ≠ a) :
    ¬ @RegularSpace X (excludedSet {a}) := by
  intro _
  let _ := excludedSet ({a} : Set X)
  have hopen : IsOpen ({b} : Set X) := fun ⟨x, hxb, hxa⟩ ↦ (hab (hxb.symm.trans hxa)).elim
  -- A closed neighbourhood of `b` contains `a`.
  obtain ⟨K, hK, hKc, hKb⟩ := exists_mem_nhds_isClosed_subset (hopen.mem_nhds rfl)
  have ha : a ∈ K :=
    (isClosed_excludedSet_iff _).1 hKc ⟨b, mem_of_mem_nhds hK⟩ rfl
  exact hab (hKb ha).symm

end TopologicalAlgebra
