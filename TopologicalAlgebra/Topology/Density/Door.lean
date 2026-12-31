/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Anti.Spectra
import TopologicalAlgebra.Topology.Examples.SetTopologies

/-!
# Door spaces and nodec spaces

A space is *door* if every set is open or closed, and *nodec* if every nowhere dense set is closed.

## Main results

* Door spaces are submaximal, and submaximal spaces are nodec.
* Subspaces of door spaces are door.
* Particular point and excluded point spaces are door.
* The spectrum of the door property is the types with at most one point, and that of nodec is the
  types with at most two.
* A space is anti-resolvable iff every nonempty subspace is irresolvable.
-/

open Set Topology

namespace TopologicalAlgebra

universe u

variable {X : Type u}

/-- A space is door if every subset is open or closed. -/
class DoorSpace (X : Type u) [TopologicalSpace X] : Prop where
  isOpen_or_isClosed : ∀ s : Set X, IsOpen s ∨ IsClosed s

/-- A space is nodec if every nowhere dense subset is closed. -/
class NodecSpace (X : Type u) [TopologicalSpace X] : Prop where
  isClosed_of_isNowhereDense : ∀ s : Set X, IsNowhereDense s → IsClosed s

section

variable [TopologicalSpace X]

/-- Door spaces are submaximal. -/
instance (priority := 100) [DoorSpace X] : SubmaximalSpace X := by
  refine ⟨fun s hs ↦ (DoorSpace.isOpen_or_isClosed s).elim id fun h ↦ ?_⟩
  -- A closed dense set is everything.
  rw [← h.closure_eq, hs.closure_eq]
  exact isOpen_univ

/-- Submaximal spaces are nodec. -/
instance (priority := 100) [SubmaximalSpace X] : NodecSpace X := by
  refine ⟨fun s hs ↦ isOpen_compl_iff.1 (SubmaximalSpace.isOpen_of_dense _ ?_)⟩
  exact (interior_eq_empty_iff_dense_compl.1 hs).mono (compl_subset_compl.2 subset_closure)

instance [DoorSpace X] (s : Set X) : DoorSpace s := by
  refine ⟨fun t ↦ (DoorSpace.isOpen_or_isClosed ((↑) '' t : Set X)).imp (fun h ↦ ?_) fun h ↦ ?_⟩
  · simpa only [preimage_image_eq _ Subtype.val_injective] using
      h.preimage (continuous_subtypeVal (p := (· ∈ s)))
  · simpa only [preimage_image_eq _ Subtype.val_injective] using
      h.preimage (continuous_subtypeVal (p := (· ∈ s)))

/-- A space is anti-resolvable if and only if no nonempty subspace is resolvable. -/
theorem antiResolvableSpace_iff :
    AntiResolvableSpace X ↔ ∀ s : Set X, s.Nonempty → ¬ ResolvableSpace s := by
  constructor
  · intro h s hs hres
    have := inSpectrum_resolvableSpace_iff.1 (h s hres)
    exact this.false ⟨_, hs.some_mem⟩
  · intro h s hs
    refine inSpectrum_resolvableSpace_iff.2 ⟨fun x ↦ h s ⟨x, x.property⟩ hs⟩

end

/-! ### Examples -/

theorem doorSpace_includedSet_singleton (a : X) : @DoorSpace X (includedSet {a}) := by
  let _ := includedSet ({a} : Set X)
  refine ⟨fun s ↦ ?_⟩
  by_cases ha : a ∈ s
  · exact Or.inl fun _ ↦ singleton_subset_iff.2 ha
  · exact Or.inr ((isClosed_includedSet_iff _).2 fun ⟨x, hx, hxa⟩ ↦ (ha (hxa ▸ hx)).elim)

theorem doorSpace_excludedSet_singleton (a : X) : @DoorSpace X (excludedSet {a}) := by
  let _ := excludedSet ({a} : Set X)
  refine ⟨fun s ↦ ?_⟩
  by_cases ha : a ∈ s
  · exact Or.inr ((isClosed_excludedSet_iff _).2 fun _ ↦ singleton_subset_iff.2 ha)
  · exact Or.inl fun ⟨x, hx, hxa⟩ ↦ (ha (hxa ▸ hx)).elim

/-! ### Spectra -/

theorem inSpectrum_doorSpace_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ DoorSpace Y) X ↔ Subsingleton X := by
  refine inSpectrum_iff_subsingleton (fun Y _ _ ↦ ⟨fun s ↦ Or.inl ?_⟩)
    (by intro Y _ _; infer_instance)
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact isOpen_empty
  · have : s = univ := eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
    exact this ▸ isOpen_univ

/-- Every topology on `X` is nodec if and only if `X` has at most two points. -/
theorem inSpectrum_nodecSpace_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ NodecSpace Y) X ↔
      ∀ x y z : X, x = y ∨ x = z ∨ y = z := by
  constructor
  · intro h a b c
    by_contra! hne
    obtain ⟨hab, hac, hbc⟩ := hne
    -- With `a` as the only open point, `{b}` is nowhere dense but not closed.
    let _ := excludedSet ({a}ᶜ : Set X)
    have : NodecSpace X := h _
    have hsub : ({b} : Set X) ⊆ {a}ᶜ := singleton_subset_iff.2 (Ne.symm hab)
    have hcl : closure ({b} : Set X) = {a}ᶜ :=
      (closure_excludedSet _ (singleton_nonempty b)).trans (union_eq_right.2 hsub)
    have hnd : IsNowhereDense ({b} : Set X) := by
      have hne : ({a}ᶜ : Set X) ≠ univ := fun e ↦ (e ▸ mem_univ a : a ∈ ({a}ᶜ : Set X)) rfl
      rw [IsNowhereDense, hcl, interior_excludedSet _ hne, sdiff_self]
    have hclosed := NodecSpace.isClosed_of_isNowhereDense _ hnd
    rw [hclosed.closure_eq] at hcl
    have hc : c ∈ ({b} : Set X) := hcl ▸ Ne.symm hac
    exact hbc hc.symm
  · intro h t
    refine ⟨fun s hs ↦ closure_eq_iff_isClosed.1 (by_contra fun hne ↦ ?_)⟩
    obtain ⟨z, hz, hzs⟩ := not_subset.1 fun hle ↦ hne (hle.antisymm subset_closure)
    obtain ⟨x, hx⟩ : s.Nonempty := closure_nonempty_iff.1 ⟨z, hz⟩
    -- Two points fill the space, so the closure of `s` is everything.
    have huniv : closure s = univ := eq_univ_of_forall fun w ↦ by
      rcases h x z w with e | e | e
      · exact (hzs (e ▸ hx)).elim
      · exact e ▸ subset_closure hx
      · exact e ▸ hz
    rw [IsNowhereDense, huniv, interior_univ] at hs
    exact (hs ▸ mem_univ x : x ∈ (∅ : Set X))

end TopologicalAlgebra
