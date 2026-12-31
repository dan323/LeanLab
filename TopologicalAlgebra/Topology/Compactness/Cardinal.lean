/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Anti.Property

/-!
# Compactness of cardinal `κ`

A set is *`κ`-compact* if every open cover has a subcover with fewer than `κ` members. Ordinary
compactness is the case `κ = ℵ₀`.

## Main results

* Closed subsets, finite unions (for infinite `κ`) and continuous images of `κ`-compact sets are
  `κ`-compact.
* A coarser topology has more `κ`-compact sets.
* `inSpectrum_cardinalCompactSpace_iff`: the spectrum consists of the types smaller than `κ`.
-/

open Set Topology Cardinal

namespace TopologicalAlgebra

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {κ μ : Cardinal.{u}}
  {s t : Set X}

/-- Every open cover of `s` has a subcover with fewer than `κ` members. -/
def IsCardinalCompact (κ : Cardinal.{u}) (s : Set X) : Prop :=
  ∀ {ι : Type u} (U : ι → Set X), (∀ i, IsOpen (U i)) → s ⊆ ⋃ i, U i →
    ∃ J : Set ι, #J < κ ∧ s ⊆ ⋃ i ∈ J, U i

theorem isCardinalCompact_aleph0_iff : IsCardinalCompact ℵ₀ s ↔ IsCompact s := by
  rw [isCompact_iff_finite_subcover]
  constructor
  · intro h ι U hU hs
    obtain ⟨J, hJ, hsJ⟩ := h U hU hs
    have hfin : J.Finite := mk_set_lt_aleph0_iff.1 hJ
    exact ⟨hfin.toFinset, by simpa using hsJ⟩
  · intro h ι U hU hs
    obtain ⟨J, hsJ⟩ := h U hU hs
    exact ⟨J, mk_set_lt_aleph0_iff.2 J.finite_toSet, by simpa using hsJ⟩

theorem IsCardinalCompact.mono_cardinal (h : IsCardinalCompact κ s) (hκ : κ ≤ μ) :
    IsCardinalCompact μ s := by
  intro ι U hU hs
  obtain ⟨J, hJ, hsJ⟩ := h U hU hs
  exact ⟨J, hJ.trans_le hκ, hsJ⟩

/-- The intersection of a `κ`-compact set and a closed set is `κ`-compact. -/
theorem IsCardinalCompact.inter_right (h : IsCardinalCompact κ s) (ht : IsClosed t) :
    IsCardinalCompact κ (s ∩ t) := by
  intro ι U hU hs
  -- Add the complement of `t` to the cover, indexed by `none`.
  let V : Option ι → Set X := fun o ↦ o.elim tᶜ U
  have hV : ∀ o, IsOpen (V o) := fun o ↦ by
    cases o
    exacts [ht.isOpen_compl, hU _]
  have hcover : s ⊆ ⋃ o, V o := by
    intro x hx
    by_cases hxt : x ∈ t
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hs ⟨hx, hxt⟩)
      exact mem_iUnion.2 ⟨some i, hi⟩
    · exact mem_iUnion.2 ⟨none, hxt⟩
  obtain ⟨J, hJ, hsJ⟩ := h V hV hcover
  refine ⟨some ⁻¹' J, (mk_preimage_of_injective _ _ (Option.some_injective ι)).trans_lt hJ, ?_⟩
  rintro x ⟨hx, hxt⟩
  obtain ⟨o, ho, hxo⟩ := mem_iUnion₂.1 (hsJ hx)
  cases o with
  | none => exact (hxo hxt).elim
  | some i => exact mem_iUnion₂.2 ⟨i, ho, hxo⟩

theorem IsCardinalCompact.union (hκ : ℵ₀ ≤ κ) (hs : IsCardinalCompact κ s)
    (ht : IsCardinalCompact κ t) : IsCardinalCompact κ (s ∪ t) := by
  intro ι U hU hst
  obtain ⟨J, hJ, hsJ⟩ := hs U hU (subset_union_left.trans hst)
  obtain ⟨K, hK, htK⟩ := ht U hU (subset_union_right.trans hst)
  refine ⟨J ∪ K, (mk_union_le J K).trans_lt (add_lt_of_lt hκ hJ hK), ?_⟩
  rw [biUnion_union]
  exact union_subset_union hsJ htK

theorem IsCardinalCompact.image {f : X → Y} (h : IsCardinalCompact κ s) (hf : Continuous f) :
    IsCardinalCompact κ (f '' s) := by
  intro ι U hU hs
  obtain ⟨J, hJ, hsJ⟩ := h (fun i ↦ f ⁻¹' U i) (fun i ↦ (hU i).preimage hf)
    (by rw [← preimage_iUnion]; exact image_subset_iff.1 hs)
  refine ⟨J, hJ, image_subset_iff.2 ?_⟩
  simpa only [preimage_iUnion] using hsJ

omit [TopologicalSpace X] in
/-- A set which is `κ`-compact for a topology is so for every coarser one. -/
theorem IsCardinalCompact.coarser {t₁ t₂ : TopologicalSpace X} (hle : t₁ ≤ t₂)
    (h : @IsCardinalCompact X t₁ κ s) : @IsCardinalCompact X t₂ κ s :=
  fun U hU hs ↦ h U (fun i ↦ hle _ (hU i)) hs

/-- A space is `κ`-compact if every open cover has a subcover with fewer than `κ` members. -/
def CardinalCompactSpace (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] : Prop :=
  IsCardinalCompact κ (Set.univ : Set X)

omit [TopologicalSpace X] in
/-- Every topology on `X` is `κ`-compact if and only if `X` has fewer than `κ` points. -/
theorem inSpectrum_cardinalCompactSpace_iff :
    InSpectrum (fun Z [TopologicalSpace Z] ↦ CardinalCompactSpace κ Z) X ↔ #X < κ := by
  constructor
  · intro h
    -- The cover of a discrete space by points has no proper subcover.
    let _ : TopologicalSpace X := ⊥
    have : DiscreteTopology X := ⟨rfl⟩
    obtain ⟨J, hJ, hcover⟩ := h ⊥ (fun x : X ↦ ({x} : Set X)) (fun _ ↦ isOpen_discrete _)
      (fun x _ ↦ mem_iUnion.2 ⟨x, rfl⟩)
    have : J = Set.univ := eq_univ_of_forall fun x ↦ by
      obtain ⟨y, hy, rfl : x = y⟩ := mem_iUnion₂.1 (hcover (mem_univ x))
      exact hy
    rwa [this, Cardinal.mk_univ] at hJ
  · intro hX t ι U _ hcover
    choose f hf using fun x : X ↦ mem_iUnion.1 (hcover (mem_univ x))
    exact ⟨range f, mk_range_le.trans_lt hX,
      fun x _ ↦ mem_iUnion₂.2 ⟨f x, mem_range_self x, hf x⟩⟩

end TopologicalAlgebra
