/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Anti.Hyperconnected

/-!
# Local versions of topological properties

A space is *locally `P`* if every point has a base of neighbourhoods which, as subspaces, have `P`.

## Main definitions

* `Locally P`: the local version of the property `P`.
* `IsOpenHereditary P`: every open subspace of a space with `P` has `P`.

## Main results

* `locally_iff_exists_isOpen`: if `P` passes to open subspaces, one open neighbourhood of each
  point with `P` is enough.
* `locally_locally`: taking the local version twice gives nothing new.
* `locally_iff_nhds_one`: in a group with continuous multiplication it is enough to look at `1`.
* `locally_compactSpace_iff`, `locally_connectedSpace_iff`, `locally_t2Space_iff`: the operator
  recovers local compactness, local connectedness and local Hausdorffness.
-/

open Set Topology Filter

namespace TopologicalAlgebra

universe u

variable {P Q : SpaceProperty.{u}} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A space is locally `P` if every point has a base of neighbourhoods with `P`. -/
def Locally (P : SpaceProperty.{u}) : SpaceProperty.{u} :=
  fun X _ ↦ ∀ x : X, ∀ U ∈ 𝓝 x, ∃ s ∈ 𝓝 x, s ⊆ U ∧ P s

/-- A property is open-hereditary if every open subspace of a space with the property has it. -/
def IsOpenHereditary (P : SpaceProperty.{u}) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (U : Set X), IsOpen U → P X → P U

theorem IsHereditary.isOpenHereditary (h : IsHereditary P) : IsOpenHereditary P :=
  fun X _ U _ ↦ h X U

/-- `Locally` preserves implications between properties. -/
theorem Locally.mono (hPQ : ∀ (X : Type u) [TopologicalSpace X], P X → Q X)
    (h : Locally P X) : Locally Q X := by
  intro x U hU
  obtain ⟨s, hs, hsU, hPs⟩ := h x U hU
  exact ⟨s, hs, hsU, hPQ s hPs⟩

/-- Being locally `P` is a topological property. -/
theorem isHomeoInvariant_locally (hP : IsHomeoInvariant P) : IsHomeoInvariant (Locally P) := by
  intro X Y _ _ e h y U hU
  have hy : e (e.symm y) = y := e.apply_symm_apply y
  obtain ⟨s, hs, hsU, hPs⟩ := h (e.symm y) (e ⁻¹' U)
    (e.continuous.continuousAt.preimage_mem_nhds (hy.symm ▸ hU))
  exact ⟨e '' s, hy ▸ e.isOpenEmbedding.isOpenMap.image_mem_nhds hs, image_subset_iff.2 hsU,
    hP _ _ (e.image s) hPs⟩

/-- A subset of `t` which is open in `t` inherits an open-hereditary property from `t`. -/
private theorem of_isOpen_preimage (hP : IsHomeoInvariant P) (hO : IsOpenHereditary P)
    {s t : Set X} (hst : s ⊆ t) (hs : IsOpen ((↑) ⁻¹' s : Set t)) (ht : P t) : P s := by
  have himage : (↑) '' ((↑) ⁻¹' s : Set t) = s := by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hst]
  exact hP _ _ ((Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
    (Homeomorph.setCongr himage)) (hO t _ hs ht)

/-- For an open-hereditary property, a space with the property is locally so. -/
theorem locally_of_isOpenHereditary (hO : IsOpenHereditary P)
    (hX : P X) : Locally P X := by
  intro x U hU
  refine ⟨interior U, interior_mem_nhds.2 hU, interior_subset, ?_⟩
  exact hO X _ isOpen_interior hX

/-- For an open-hereditary property it is enough that each point has one open neighbourhood with
the property. -/
theorem locally_iff_exists_isOpen (hP : IsHomeoInvariant P) (hO : IsOpenHereditary P) :
    Locally P X ↔ ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ P U := by
  constructor
  · intro h x
    obtain ⟨s, hs, -, hPs⟩ := h x univ univ_mem
    exact ⟨interior s, isOpen_interior, mem_interior_iff_mem_nhds.2 hs,
      of_isOpen_preimage hP hO interior_subset
        (isOpen_interior.preimage continuous_subtypeVal) hPs⟩
  · intro h x V hV
    obtain ⟨U, hU, hxU, hPU⟩ := h x
    refine ⟨U ∩ interior V, inter_mem (hU.mem_nhds hxU) (interior_mem_nhds.2 hV),
      inter_subset_right.trans interior_subset, ?_⟩
    refine of_isOpen_preimage hP hO inter_subset_left ?_ hPU
    rw [Subtype.preimage_coe_self_inter]
    exact isOpen_interior.preimage continuous_subtypeVal

/-- Open subspaces of locally `P` spaces are locally `P`. -/
theorem isOpenHereditary_locally (hP : IsHomeoInvariant P) : IsOpenHereditary (Locally P) := by
  intro X _ U hU h x V hV
  have hV' : (↑) '' V ∈ 𝓝 (x : X) := hU.isOpenMap_subtypeVal.image_mem_nhds hV
  obtain ⟨s, hs, hsV, hPs⟩ := h x _ hV'
  have hsU : s ⊆ U := hsV.trans (Subtype.coe_image_subset U V)
  have himage : (↑) '' ((↑) ⁻¹' s : Set U) = s := by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hsU]
  refine ⟨(↑) ⁻¹' s, continuous_subtypeVal.continuousAt.preimage_mem_nhds hs, fun y hy ↦ ?_,
    hP _ _ ((Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr himage)).symm hPs⟩
  obtain ⟨z, hz, hzy⟩ := hsV hy
  exact Subtype.val_injective hzy ▸ hz

/-- Taking the local version of a property twice gives nothing new. -/
theorem locally_locally (hP : IsHomeoInvariant P) :
    Locally (Locally P) X ↔ Locally P X := by
  refine ⟨fun h x U hU ↦ ?_, locally_of_isOpenHereditary
    (isOpenHereditary_locally hP)⟩
  obtain ⟨s, hs, hsU, hPs⟩ := h x U hU
  obtain ⟨t, ht, -, hPt⟩ := hPs ⟨x, mem_of_mem_nhds hs⟩ univ univ_mem
  refine ⟨(↑) '' t, ?_, (Subtype.coe_image_subset s t).trans hsU,
    hP _ _ (Topology.IsEmbedding.subtypeVal.homeomorphImage t) hPt⟩
  rwa [mem_nhds_subtype_iff_nhdsWithin, nhdsWithin_eq_nhds.2 hs] at ht

/-- In a group with continuous multiplication, it is enough to check a topological property at
the neutral element. -/
theorem locally_iff_nhds_one {G : Type u} [TopologicalSpace G] [Group G] [ContinuousMul G]
    (hP : IsHomeoInvariant P) :
    Locally P G ↔ ∀ U ∈ 𝓝 (1 : G), ∃ s ∈ 𝓝 (1 : G), s ⊆ U ∧ P s := by
  refine ⟨fun h ↦ h 1, fun h x U hU ↦ ?_⟩
  let e : G ≃ₜ G := Homeomorph.mulLeft x
  have he : e 1 = x := mul_one x
  obtain ⟨s, hs, hsU, hPs⟩ := h (e ⁻¹' U)
    (e.continuous.continuousAt.preimage_mem_nhds (he.symm ▸ hU))
  exact ⟨e '' s, he ▸ e.isOpenEmbedding.isOpenMap.image_mem_nhds hs, image_subset_iff.2 hsU,
    hP _ _ (e.image s) hPs⟩

/-! ### Examples of local properties -/

/-- A discrete space is locally finite. -/
theorem locally_finite_of_discreteTopology [DiscreteTopology X] :
    Locally (fun Y [TopologicalSpace Y] ↦ Finite Y) X := fun x _ hU ↦
  ⟨{x}, (isOpen_discrete _).mem_nhds rfl, singleton_subset_iff.2 (mem_of_mem_nhds hU),
    inferInstance⟩

/-- `Locally` applied to compactness is local compactness. -/
theorem locally_compactSpace_iff :
    Locally (fun Y [TopologicalSpace Y] ↦ CompactSpace Y) X ↔ LocallyCompactSpace X := by
  constructor
  · intro h
    refine ⟨fun x U hU ↦ ?_⟩
    obtain ⟨s, hs, hsU, _⟩ := h x U hU
    exact ⟨s, hs, hsU, isCompact_iff_compactSpace.2 ‹_›⟩
  · intro _ x U hU
    obtain ⟨s, hs, hsU, hsc⟩ := local_compact_nhds hU
    exact ⟨s, hs, hsU, isCompact_iff_compactSpace.1 hsc⟩

/-- `Locally` applied to connectedness is local connectedness. -/
theorem locally_connectedSpace_iff :
    Locally (fun Y [TopologicalSpace Y] ↦ ConnectedSpace Y) X ↔ LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  constructor
  · intro h x U hU
    obtain ⟨s, hs, hsU, hsc⟩ := h x U hU
    exact ⟨s, hs, (isConnected_iff_connectedSpace.2 hsc).isPreconnected, hsU⟩
  · intro h x U hU
    obtain ⟨s, hs, hsc, hsU⟩ := h x U hU
    exact ⟨s, hs, hsU, isConnected_iff_connectedSpace.1 ⟨⟨x, mem_of_mem_nhds hs⟩, hsc⟩⟩

theorem isHomeoInvariant_t2Space :
    IsHomeoInvariant.{u} fun Y [TopologicalSpace Y] ↦ T2Space Y :=
  fun _ _ _ _ e _ ↦ e.t2Space

theorem isHereditary_t2Space : IsHereditary.{u} fun Y [TopologicalSpace Y] ↦ T2Space Y :=
  fun _ _ _ _ ↦ inferInstance

/-- `Locally` applied to the Hausdorff property is `LocallyT2Space`. -/
theorem locally_t2Space_iff :
    Locally (fun Y [TopologicalSpace Y] ↦ T2Space Y) X ↔ LocallyT2Space X := by
  rw [locally_iff_exists_isOpen isHomeoInvariant_t2Space isHereditary_t2Space.isOpenHereditary]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.exists_isOpen_t2Space⟩

theorem isHomeoInvariant_regularSpace :
    IsHomeoInvariant.{u} fun Y [TopologicalSpace Y] ↦ RegularSpace Y :=
  fun _ _ _ _ e _ ↦ e.symm.isInducing.regularSpace

theorem isHereditary_regularSpace :
    IsHereditary.{u} fun Y [TopologicalSpace Y] ↦ RegularSpace Y :=
  fun _ _ _ _ ↦ inferInstance

/-- A space is locally regular if and only if each point has a regular open neighbourhood. -/
theorem locally_regularSpace_iff :
    Locally (fun Y [TopologicalSpace Y] ↦ RegularSpace Y) X ↔
      ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ RegularSpace U :=
  locally_iff_exists_isOpen isHomeoInvariant_regularSpace
    isHereditary_regularSpace.isOpenHereditary

/-- Regular spaces are locally regular. -/
theorem locally_regularSpace_of_regularSpace [RegularSpace X] :
    Locally (fun Y [TopologicalSpace Y] ↦ RegularSpace Y) X :=
  locally_of_isOpenHereditary
    isHereditary_regularSpace.isOpenHereditary ‹_›

end TopologicalAlgebra
