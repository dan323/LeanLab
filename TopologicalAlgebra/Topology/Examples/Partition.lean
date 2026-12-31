/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import Mathlib

/-!
# Partition topologies

The partition topology of an equivalence relation: the open sets are the unions of classes.

## Main results

* Open and closed sets coincide, and the closure of a set is its saturation.
* A partition topology is regular, and it is T₀ only if all classes are points.
* A subspace of a partition space is a partition space.
-/

open Set Topology Filter

namespace TopologicalAlgebra

universe u

variable {X : Type u} (r : Setoid X)

/-- The topology whose open sets are the unions of equivalence classes of `r`. -/
@[reducible] def partitionTopology : TopologicalSpace X where
  IsOpen s := ∀ x y, r x y → x ∈ s → y ∈ s
  isOpen_univ _ _ _ _ := mem_univ _
  isOpen_inter _ _ hs ht x y h hx := ⟨hs x y h hx.1, ht x y h hx.2⟩
  isOpen_sUnion _ hS x y h := fun ⟨s, hs, hx⟩ ↦ ⟨s, hs, hS s hs x y h hx⟩

theorem isClosed_partitionTopology_iff_isOpen {s : Set X} :
    IsClosed[partitionTopology r] s ↔ IsOpen[partitionTopology r] s := by
  let _ := partitionTopology r
  rw [← isOpen_compl_iff]
  change (∀ x y, r x y → x ∈ sᶜ → y ∈ sᶜ) ↔ ∀ x y, r x y → x ∈ s → y ∈ s
  exact ⟨fun h x y hxy hx ↦ by_contra fun hy ↦ h y x (r.symm hxy) hy hx,
    fun h x y hxy hx hy ↦ hx (h y x (r.symm hxy) hy)⟩

/-- The closure of a set is the union of the classes which meet it. -/
theorem closure_partitionTopology (s : Set X) :
    closure[partitionTopology r] s = {x | ∃ y ∈ s, r x y} := by
  let _ := partitionTopology r
  have hopen : IsOpen {x | ∃ y ∈ s, r x y} :=
    fun x z hxz ⟨y, hy, hxy⟩ ↦ ⟨y, hy, r.trans (r.symm hxz) hxy⟩
  refine Subset.antisymm (closure_minimal (fun x hx ↦ ⟨x, hx, r.refl x⟩)
    ((isClosed_partitionTopology_iff_isOpen r).2 hopen)) fun x ⟨y, hy, hxy⟩ ↦ ?_
  have h : IsOpen (closure s) :=
    (isClosed_partitionTopology_iff_isOpen r).1 isClosed_closure
  exact h y x (r.symm hxy) (subset_closure hy)

theorem regularSpace_partitionTopology : @RegularSpace X (partitionTopology r) := by
  let _ := partitionTopology r
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun x s hs ↦ ?_
  -- The class of `x` is a clopen set inside every neighbourhood of `x`.
  have hopen : IsOpen {y | r x y} := fun a b hab ha ↦ r.trans ha hab
  refine ⟨{y | r x y}, hopen.mem_nhds (r.refl x),
    (isClosed_partitionTopology_iff_isOpen r).2 hopen, fun y hy ↦ ?_⟩
  obtain ⟨U, hUs, hU, hxU⟩ := mem_nhds_iff.1 hs
  exact hUs (hU x y hy hxU)

theorem t0Space_partitionTopology_iff : @T0Space X (partitionTopology r) ↔ r = ⊥ := by
  let _ := partitionTopology r
  have h : ∀ x y : X, Inseparable x y ↔ r x y := by
    intro x y
    rw [inseparable_iff_forall_isOpen]
    refine ⟨fun h ↦ ?_, fun hxy U hU ↦ ⟨hU x y hxy, hU y x (r.symm hxy)⟩⟩
    have hopen : IsOpen {z | r x z} := fun a b hab ha ↦ r.trans ha hab
    exact (h _ hopen).1 (r.refl x)
  constructor
  · intro _
    refine le_antisymm (fun x y hxy ↦ ?_) bot_le
    exact ((h x y).2 hxy).eq
  · rintro rfl
    exact ⟨fun x y hxy ↦ (h x y).1 hxy⟩

/-- A subspace of a partition space is a partition space. -/
theorem subtype_partitionTopology (t : Set X) :
    TopologicalSpace.induced ((↑) : t → X) (partitionTopology r) =
      partitionTopology (r.comap (↑)) := by
  let _ := partitionTopology r
  refine TopologicalSpace.ext_iff.2 fun s ↦ ?_
  rw [isOpen_induced_iff]
  constructor
  · rintro ⟨U, hU, rfl⟩ x y hxy hx
    exact hU x y hxy hx
  · intro hs
    -- Saturate `s` in the whole space.
    refine ⟨{x | ∃ y ∈ s, r y x}, fun a b hab ⟨y, hy, hya⟩ ↦ ⟨y, hy, r.trans hya hab⟩, ?_⟩
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hs y x hyx hy, fun hx ↦ ⟨x, hx, r.refl _⟩⟩

end TopologicalAlgebra
