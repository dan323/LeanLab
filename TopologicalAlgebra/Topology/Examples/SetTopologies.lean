/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Anti.Connected
import TopologicalAlgebra.Topology.Anti.Normal

/-!
# Excluded set and included set topologies

## Main definitions

* `excludedSet A`: the open sets other than the whole space are those which miss `A`.
* `includedSet A`: the open sets other than the empty set are those which contain `A`.

## Main results

* Closure and interior in both topologies, and their subspaces.
* Either topology is T₀ if and only if `A` has at most one point.
* For nonempty `A`, excluded set spaces are ultraconnected and included set spaces are
  hyperconnected.
* The particular point topology of `a` is the included set topology of `{a}`.
-/

open Set Topology

namespace TopologicalAlgebra

universe u

variable {X : Type u}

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

theorem particularPoint_eq_includedSet (a : X) : particularPoint a = includedSet {a} :=
  TopologicalSpace.ext_iff.2 fun s ↦
    show (s.Nonempty → a ∈ s) ↔ (s.Nonempty → {a} ⊆ s) by rw [singleton_subset_iff]

/-! ### Excluded set -/

section Excluded

variable (A : Set X)

/-- The closed sets are those which contain `A`, together with the empty set. -/
theorem isClosed_excludedSet_iff {s : Set X} :
    IsClosed[excludedSet A] s ↔ (s.Nonempty → A ⊆ s) := by
  let _ := excludedSet A
  rw [← isOpen_compl_iff]
  change ((sᶜ ∩ A).Nonempty → sᶜ = univ) ↔ _
  constructor
  · intro h hs a ha
    by_contra has
    exact hs.ne_empty (compl_univ_iff.1 (h ⟨a, has, ha⟩))
  · rintro h ⟨a, has, ha⟩
    exact compl_univ_iff.2 (not_nonempty_iff_eq_empty.1 fun hs ↦ has (h hs ha))

theorem closure_excludedSet {s : Set X} (hs : s.Nonempty) :
    closure[excludedSet A] s = s ∪ A := by
  let _ := excludedSet A
  refine Subset.antisymm (closure_minimal subset_union_left ?_) (union_subset subset_closure ?_)
  · exact (isClosed_excludedSet_iff A).2 fun _ ↦ subset_union_right
  · exact (isClosed_excludedSet_iff A).1 isClosed_closure (hs.mono subset_closure)

theorem interior_excludedSet {s : Set X} (hs : s ≠ univ) :
    @interior X (excludedSet A) s = s \ A := by
  let _ := excludedSet A
  refine Subset.antisymm (fun x hx ↦ ⟨interior_subset hx, fun hxA ↦ hs ?_⟩)
    (interior_maximal sdiff_subset fun ⟨x, hx, hxA⟩ ↦ (hx.2 hxA).elim)
  have h : IsOpen (interior s) := isOpen_interior
  exact univ_subset_iff.1 (h ⟨x, hx, hxA⟩ ▸ interior_subset)

/-- A subspace of an excluded set space is an excluded set space. -/
theorem subtype_excludedSet (t : Set X) :
    TopologicalSpace.induced ((↑) : t → X) (excludedSet A) = excludedSet ((↑) ⁻¹' A) := by
  let _ := excludedSet A
  refine TopologicalSpace.ext_iff.2 fun s ↦ ?_
  rw [isOpen_induced_iff]
  constructor
  · rintro ⟨U, hU, rfl⟩ ⟨x, hxU, hxA⟩
    rw [hU ⟨x, hxU, hxA⟩, preimage_univ]
  · intro hs
    by_cases h : (s ∩ (↑) ⁻¹' A).Nonempty
    · exact ⟨univ, isOpen_univ, by rw [preimage_univ, hs h]⟩
    refine ⟨(↑) '' s, fun ⟨x, ⟨y, hy, hyx⟩, hxA⟩ ↦ (h ⟨y, hy, ?_⟩).elim,
      preimage_image_eq _ Subtype.val_injective⟩
    rwa [mem_preimage, hyx]

theorem t0Space_excludedSet_iff : @T0Space X (excludedSet A) ↔ A.Subsingleton := by
  let _ := excludedSet A
  constructor
  · intro _ a ha b hb
    -- The only neighbourhood of a point of `A` is the whole space.
    refine (inseparable_iff_forall_isOpen.2 fun U hU ↦ ?_).eq
    exact ⟨fun h ↦ hU ⟨a, h, ha⟩ ▸ mem_univ b, fun h ↦ hU ⟨b, h, hb⟩ ▸ mem_univ a⟩
  · intro hA
    refine ⟨fun x y hxy ↦ by_contra fun hne ↦ ?_⟩
    -- One of the two points is outside `A`, so it is open.
    have key : ∀ a b : X, a ∉ A → Inseparable a b → a = b := by
      intro a b ha hab
      have hopen : IsOpen ({a} : Set X) := fun ⟨z, hz, hzA⟩ ↦ (ha (hz ▸ hzA)).elim
      exact ((inseparable_iff_forall_isOpen.1 hab _ hopen).1 rfl).symm
    by_cases hx : x ∈ A
    · exact hne (key y x (fun hy ↦ hne (hA hx hy)) hxy.symm).symm
    · exact hne (key x y hx hxy)

theorem ultraconnectedSpace_excludedSet (hA : A.Nonempty) :
    @UltraconnectedSpace X (excludedSet A) := by
  let _ := excludedSet A
  obtain ⟨a, ha⟩ := hA
  exact ⟨fun s t hs ht hs' ht' ↦
    ⟨a, (isClosed_excludedSet_iff A).1 hs hs' ha, (isClosed_excludedSet_iff A).1 ht ht' ha⟩⟩

end Excluded

/-! ### Included set -/

section Included

variable (A : Set X)

/-- The closed sets are those which miss `A`, together with the whole space. -/
theorem isClosed_includedSet_iff {s : Set X} :
    IsClosed[includedSet A] s ↔ ((s ∩ A).Nonempty → s = univ) := by
  let _ := includedSet A
  rw [← isOpen_compl_iff]
  change (sᶜ.Nonempty → A ⊆ sᶜ) ↔ _
  constructor
  · rintro h ⟨a, has, ha⟩
    exact compl_empty_iff.1 (not_nonempty_iff_eq_empty.1 fun hs ↦ h hs ha has)
  · intro h hs a ha has
    exact hs.ne_empty (compl_empty_iff.2 (h ⟨a, has, ha⟩))

theorem closure_includedSet {s : Set X} (hs : (s ∩ A).Nonempty) :
    closure[includedSet A] s = univ := by
  let _ := includedSet A
  exact (isClosed_includedSet_iff A).1 isClosed_closure
    (hs.mono (inter_subset_inter_left _ subset_closure))

theorem interior_includedSet {s : Set X} (hs : ¬ A ⊆ s) : @interior X (includedSet A) s = ∅ := by
  let _ := includedSet A
  have h : IsOpen (interior s) := isOpen_interior
  exact not_nonempty_iff_eq_empty.1 fun hne ↦ hs ((h hne).trans interior_subset)

/-- A subspace of an included set space is an included set space. -/
theorem subtype_includedSet (t : Set X) :
    TopologicalSpace.induced ((↑) : t → X) (includedSet A) = includedSet ((↑) ⁻¹' A) := by
  let _ := includedSet A
  refine TopologicalSpace.ext_iff.2 fun s ↦ ?_
  rw [isOpen_induced_iff]
  constructor
  · rintro ⟨U, hU, rfl⟩ ⟨x, hx⟩ a ha
    exact hU ⟨x, hx⟩ ha
  · intro hs
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, isOpen_empty, preimage_empty⟩
    refine ⟨(↑) '' s ∪ A, fun _ ↦ subset_union_right, ?_⟩
    rw [preimage_union, preimage_image_eq _ Subtype.val_injective, union_eq_left.2 (hs hne)]

theorem t0Space_includedSet_iff : @T0Space X (includedSet A) ↔ A.Subsingleton := by
  let _ := includedSet A
  constructor
  · intro _ a ha b hb
    -- A nonempty open set contains all of `A`.
    refine (inseparable_iff_forall_isOpen.2 fun U hU ↦ ?_).eq
    exact ⟨fun h ↦ hU ⟨a, h⟩ hb, fun h ↦ hU ⟨b, h⟩ ha⟩
  · intro hA
    refine ⟨fun x y hxy ↦ by_contra fun hne ↦ ?_⟩
    -- `A` together with a point outside `A` separates that point from the other one.
    have key : ∀ a b : X, a ∉ A → a ≠ b → Inseparable a b → False := by
      intro a b ha hab h
      have hopen : ∀ c : X, IsOpen (insert c A) := fun c _ ↦ subset_insert _ _
      have hbA : b ∈ A :=
        ((inseparable_iff_forall_isOpen.1 h _ (hopen a)).1 (mem_insert _ _)).resolve_left
          hab.symm
      have hAopen : IsOpen A := fun _ ↦ Subset.rfl
      exact ha ((inseparable_iff_forall_isOpen.1 h _ hAopen).2 hbA)
    by_cases hx : x ∈ A
    · exact key y x (fun hy ↦ hne (hA hx hy)) (Ne.symm hne) hxy.symm
    · exact key x y hx hne hxy

theorem preirreducibleSpace_includedSet (hA : A.Nonempty) :
    @PreirreducibleSpace X (includedSet A) := by
  let _ := includedSet A
  obtain ⟨a, ha⟩ := hA
  exact ⟨fun u v hu hv ⟨x, _, hx⟩ ⟨y, _, hy⟩ ↦
    ⟨a, mem_univ a, hu ⟨x, hx⟩ ha, hv ⟨y, hy⟩ ha⟩⟩

end Included

end TopologicalAlgebra
