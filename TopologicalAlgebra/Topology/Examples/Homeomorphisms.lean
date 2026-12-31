/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Examples.Cocountable

/-!
# Homeomorphisms of some example topologies

## Main definitions

* `excludedSet A`: the nontrivial open sets are those which miss `A`.
* `includedSet A`: the nonempty open sets are those which contain `A`.

## Main results

* Every bijection is a homeomorphism of the cofinite, and of the cocountable, topologies.
* The homeomorphisms of the excluded set and included set topologies are the bijections `e` with
  `e '' A = A`.
-/

open Set Topology

namespace TopologicalAlgebra

universe u

variable {X Y : Type u}

/-! ### Cofinite and cocountable topologies -/

/-- A bijection is a homeomorphism of the cofinite topologies. -/
def cofiniteHomeomorph (e : X ≃ Y) : CofiniteTopology X ≃ₜ CofiniteTopology Y where
  toEquiv := CofiniteTopology.of.symm.trans (e.trans CofiniteTopology.of)
  continuous_toFun := by
    refine ⟨fun s hs ↦ CofiniteTopology.isOpen_iff.2 fun ⟨x, hx⟩ ↦ ?_⟩
    exact (CofiniteTopology.isOpen_iff.1 hs ⟨_, hx⟩).preimage
      (CofiniteTopology.of.symm.trans (e.trans CofiniteTopology.of)).injective.injOn
  continuous_invFun := by
    refine ⟨fun s hs ↦ CofiniteTopology.isOpen_iff.2 fun ⟨x, hx⟩ ↦ ?_⟩
    exact (CofiniteTopology.isOpen_iff.1 hs ⟨_, hx⟩).preimage
      (CofiniteTopology.of.symm.trans (e.trans CofiniteTopology.of)).symm.injective.injOn

/-- A bijection is a homeomorphism of the cocountable topologies. -/
def cocountableHomeomorph (e : X ≃ Y) : CocountableTopology X ≃ₜ CocountableTopology Y where
  toEquiv := CocountableTopology.of.symm.trans (e.trans CocountableTopology.of)
  continuous_toFun := by
    refine ⟨fun s hs ↦ CocountableTopology.isOpen_iff.2 fun ⟨x, hx⟩ ↦ ?_⟩
    exact (CocountableTopology.isOpen_iff.1 hs ⟨_, hx⟩).preimage
      (CocountableTopology.of.symm.trans (e.trans CocountableTopology.of)).injective
  continuous_invFun := by
    refine ⟨fun s hs ↦ CocountableTopology.isOpen_iff.2 fun ⟨x, hx⟩ ↦ ?_⟩
    exact (CocountableTopology.isOpen_iff.1 hs ⟨_, hx⟩).preimage
      (CocountableTopology.of.symm.trans (e.trans CocountableTopology.of)).symm.injective

/-! ### Excluded set and included set topologies -/

/-- The topology whose open sets are the sets missing `A`, together with the whole space. -/
@[reducible] def excludedSet (A : Set X) : TopologicalSpace X where
  IsOpen s := (s ∩ A).Nonempty → s = univ
  isOpen_univ _ := rfl
  isOpen_inter s t hs ht := fun ⟨x, ⟨hxs, hxt⟩, hxA⟩ ↦ by
    rw [hs ⟨x, hxs, hxA⟩, ht ⟨x, hxt, hxA⟩, inter_univ]
  isOpen_sUnion S hS := fun ⟨x, ⟨s, hsS, hxs⟩, hxA⟩ ↦
    univ_subset_iff.1 (hS s hsS ⟨x, hxs, hxA⟩ ▸ subset_sUnion_of_mem hsS)

/-- The topology whose open sets are the sets containing `A`, together with the empty set. -/
@[reducible] def includedSet (A : Set X) : TopologicalSpace X where
  IsOpen s := s.Nonempty → A ⊆ s
  isOpen_univ _ := subset_univ _
  isOpen_inter _ _ hs ht := fun ⟨x, hx⟩ ↦ subset_inter (hs ⟨x, hx.1⟩) (ht ⟨x, hx.2⟩)
  isOpen_sUnion _ hS := fun ⟨x, s, hs, hx⟩ ↦
    (hS s hs ⟨x, hx⟩).trans (subset_sUnion_of_mem hs)

private theorem continuous_excludedSet {A : Set X} {f : X → X} (hf : MapsTo f A A)
    : Continuous[excludedSet A, excludedSet A] f := by
  let _ := excludedSet A
  refine ⟨fun U hU ⟨x, hxU, hxA⟩ ↦ ?_⟩
  rw [hU ⟨f x, hxU, hf hxA⟩, preimage_univ]

private theorem mapsTo_of_continuous_excludedSet {A : Set X} (e : X ≃ X)
    (h : Continuous[excludedSet A, excludedSet A] e) : MapsTo e A A := by
  intro a ha
  by_contra hea
  let _ := excludedSet A
  -- `{e a}` misses `A`, so it is open; its preimage `{a}` meets `A`.
  have hopen : IsOpen ({e a} : Set X) := fun ⟨x, hx, hxA⟩ ↦ (hea (hx ▸ hxA)).elim
  have huniv := hopen.preimage h ⟨a, rfl, ha⟩
  have : e.symm a ∈ e ⁻¹' {e a} := huniv ▸ mem_univ _
  rw [mem_preimage, e.apply_symm_apply, mem_singleton_iff] at this
  exact hea (this ▸ ha)

/-- A bijection is a homeomorphism of the excluded set topology iff it preserves the set. -/
theorem isHomeomorph_excludedSet_iff {A : Set X} (e : X ≃ X) :
    (Continuous[excludedSet A, excludedSet A] e ∧
      Continuous[excludedSet A, excludedSet A] e.symm) ↔ e '' A = A := by
  constructor
  · rintro ⟨h, h'⟩
    refine Subset.antisymm (mapsTo_of_continuous_excludedSet e h).image_subset fun a ha ↦ ?_
    exact ⟨e.symm a, mapsTo_of_continuous_excludedSet e.symm h' ha, e.apply_symm_apply a⟩
  · intro h
    refine ⟨continuous_excludedSet (mapsTo_iff_image_subset.2 h.subset),
      continuous_excludedSet (fun a ha ↦ ?_)⟩
    obtain ⟨b, hb, rfl⟩ := h.symm ▸ ha
    rwa [e.symm_apply_apply]

private theorem continuous_includedSet {A : Set X} {f : X → X} (hf : MapsTo f A A) :
    Continuous[includedSet A, includedSet A] f := by
  let _ := includedSet A
  exact ⟨fun U hU ⟨x, hx⟩ a ha ↦ hU ⟨f x, hx⟩ (hf ha)⟩

private theorem mapsTo_of_continuous_includedSet {A : Set X} (e : X ≃ X)
    (h : Continuous[includedSet A, includedSet A] e) : MapsTo e A A := by
  intro a ha
  let _ := includedSet A
  -- `A` is open, so its preimage, which is not empty, contains `A`.
  have hopen : IsOpen A := fun _ ↦ Subset.rfl
  exact hopen.preimage h ⟨e.symm a, by rwa [mem_preimage, e.apply_symm_apply]⟩ ha

/-- A bijection is a homeomorphism of the included set topology iff it preserves the set. -/
theorem isHomeomorph_includedSet_iff {A : Set X} (e : X ≃ X) :
    (Continuous[includedSet A, includedSet A] e ∧
      Continuous[includedSet A, includedSet A] e.symm) ↔ e '' A = A := by
  constructor
  · rintro ⟨h, h'⟩
    refine Subset.antisymm (mapsTo_of_continuous_includedSet e h).image_subset fun a ha ↦ ?_
    exact ⟨e.symm a, mapsTo_of_continuous_includedSet e.symm h' ha, e.apply_symm_apply a⟩
  · intro h
    refine ⟨continuous_includedSet (mapsTo_iff_image_subset.2 h.subset),
      continuous_includedSet fun a ha ↦ ?_⟩
    obtain ⟨b, hb, rfl⟩ := h.symm ▸ ha
    rwa [e.symm_apply_apply]

end TopologicalAlgebra
