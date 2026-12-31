/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Anti.Compact

/-!
# H-closed spaces

A space is *H-closed* (here `QuasiHClosedSpace`, since no separation is assumed) if every open
cover has finitely many members whose union is dense.

## Main results

* Compact spaces are H-closed, and regular H-closed spaces are compact.
* Continuous images of H-closed spaces are H-closed.
* The spectrum of H-closedness consists of the finite types.
* A Hausdorff H-closed space is closed in every Hausdorff space containing it.
-/

open Set Topology

namespace TopologicalAlgebra

universe u

/-- Every open cover has a finite subfamily with dense union. -/
class QuasiHClosedSpace (X : Type u) [TopologicalSpace X] : Prop where
  exists_finset_dense : ∀ {ι : Type u} (U : ι → Set X), (∀ i, IsOpen (U i)) → ⋃ i, U i = univ →
    ∃ t : Finset ι, Dense (⋃ i ∈ t, U i)

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

instance (priority := 100) [CompactSpace X] : QuasiHClosedSpace X := by
  refine ⟨fun U hU hcover ↦ ?_⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU hcover.symm.subset
  exact ⟨t, dense_univ.mono ht⟩

instance (priority := 100) [RegularSpace X] [QuasiHClosedSpace X] : CompactSpace X := by
  refine ⟨isCompact_of_finite_subcover fun U hU hcover ↦ ?_⟩
  -- Cover the space by open sets whose closures are inside members of the cover.
  have shrink : ∀ x : X, ∃ i, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U i := by
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover (mem_univ x))
    obtain ⟨K, hK, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset ((hU i).mem_nhds hi)
    exact ⟨i, interior K, isOpen_interior, mem_interior_iff_mem_nhds.2 hK,
      (closure_minimal interior_subset hKc).trans hKU⟩
  choose i V hV hxV hVU using shrink
  obtain ⟨t, ht⟩ := QuasiHClosedSpace.exists_finset_dense V hV
    (eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨x, hxV x⟩)
  classical
  refine ⟨t.image i, fun y _ ↦ ?_⟩
  have hy : y ∈ ⋃ x ∈ t, closure (V x) := by
    rw [← t.closure_biUnion]
    exact ht y
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
  exact mem_iUnion₂.2 ⟨i x, Finset.mem_image_of_mem _ hx, hVU x hyx⟩

theorem QuasiHClosedSpace.of_surjective [QuasiHClosedSpace X] {f : X → Y} (hf : Continuous f)
    (hs : Function.Surjective f) : QuasiHClosedSpace Y := by
  refine ⟨fun U hU hcover ↦ ?_⟩
  obtain ⟨t, ht⟩ := QuasiHClosedSpace.exists_finset_dense (fun i ↦ f ⁻¹' U i)
    (fun i ↦ (hU i).preimage hf) (by rw [← preimage_iUnion, hcover, preimage_univ])
  refine ⟨t, (hs.denseRange.dense_image hf ht).mono ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
  exact mem_iUnion₂.2 ⟨i, hi, hxi⟩

omit [TopologicalSpace X] in
/-- Every topology on `X` is H-closed iff `X` is finite. -/
theorem inSpectrum_quasiHClosedSpace_iff :
    InSpectrum (fun Z [TopologicalSpace Z] ↦ QuasiHClosedSpace Z) X ↔ Finite X := by
  constructor
  · intro h
    let _ : TopologicalSpace X := ⊥
    have : DiscreteTopology X := ⟨rfl⟩
    have : QuasiHClosedSpace X := h ⊥
    -- In a discrete space a dense set is everything.
    obtain ⟨t, ht⟩ := QuasiHClosedSpace.exists_finset_dense (fun x : X ↦ ({x} : Set X))
      (fun _ ↦ isOpen_discrete _) (iUnion_of_singleton X)
    refine finite_univ_iff.1 (t.finite_toSet.subset fun x _ ↦ ?_)
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (show x ∈ ⋃ i ∈ t, ({i} : Set X) from
      (dense_discrete.1 ht).symm ▸ mem_univ x)
    exact (show x = y from hxy) ▸ hy
  · intro _ t
    infer_instance

/-- A Hausdorff H-closed space has closed image in every Hausdorff space. -/
theorem isClosed_range_of_quasiHClosed [QuasiHClosedSpace X] [T2Space Y] {f : X → Y}
    (hf : Continuous f) : IsClosed (range f) := by
  refine isClosed_of_closure_subset fun y hy ↦ by_contra fun hyf ↦ ?_
  -- Separate `y` from each point of the image.
  have sep : ∀ x : X, ∃ U V : Set Y, IsOpen U ∧ IsOpen V ∧ f x ∈ U ∧ y ∈ V ∧ Disjoint U V :=
    fun x ↦ t2_separation fun h ↦ hyf ⟨x, h⟩
  choose U V hU hV hxU hyV hUV using sep
  obtain ⟨t, ht⟩ := QuasiHClosedSpace.exists_finset_dense (fun x ↦ f ⁻¹' U x)
    (fun x ↦ (hU x).preimage hf) (eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨x, hxU x⟩)
  -- The intersection of the corresponding neighbourhoods of `y` misses the image.
  obtain ⟨_, hz, z, rfl⟩ := mem_closure_iff.1 hy (⋂ x ∈ t, V x)
    (isOpen_biInter_finset fun x _ ↦ hV x) (mem_iInter₂.2 fun x _ ↦ hyV x)
  obtain ⟨w, hwV, hwU⟩ := ht.inter_open_nonempty (f ⁻¹' ⋂ x ∈ t, V x)
    ((isOpen_biInter_finset fun x _ ↦ hV x).preimage hf) ⟨z, hz⟩
  obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 hwU
  exact disjoint_left.1 (hUV x) hwx (mem_iInter₂.1 hwV x hx)

/-- Anti-H-closed spaces are anti-compact. -/
theorem antiCompactSpace_of_anti_quasiHClosedSpace
    (h : Anti (fun Z [TopologicalSpace Z] ↦ QuasiHClosedSpace Z) X) : AntiCompactSpace X :=
  antiCompactSpace_iff.2 fun s hs ↦ by
    have := isCompact_iff_compactSpace.1 hs
    exact finite_coe_iff.1 (inSpectrum_quasiHClosedSpace_iff.1 (h s inferInstance))

end TopologicalAlgebra
