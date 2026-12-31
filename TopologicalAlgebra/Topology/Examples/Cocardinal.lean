/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Compactness.Cardinal
import TopologicalAlgebra.Topology.Examples.Cocountable
import TopologicalAlgebra.Topology.Examples.SetTopologies

/-!
# The cocardinal topology

For an infinite cardinal `κ`, the nonempty open sets are those whose complement has fewer than `κ`
elements. This covers the cofinite (`κ = ℵ₀`) and cocountable (`κ = ℵ₁`) topologies.

## Main results

* Closed sets, closure, interior and subspaces.
* The space is T₁. It is discrete if `#X < κ` and hyperconnected if `κ ≤ #X`.
* Every subset is `κ`-compact, and if `ℵ₀ < κ` the compact subsets are finite.
-/

open Set Topology Cardinal

namespace TopologicalAlgebra

universe u

variable (X : Type u) (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ)

/-- The topology whose nonempty open sets have complements of cardinality less than `κ`. -/
@[reducible] def cocardinalTopology : TopologicalSpace X where
  IsOpen s := s.Nonempty → #(sᶜ : Set X) < κ
  isOpen_univ _ := by simpa using aleph0_pos.trans_le hκ
  isOpen_inter s t hs ht := fun ⟨x, hx⟩ ↦ by
    rw [compl_inter]
    exact (mk_union_le _ _).trans_lt (add_lt_of_lt hκ (hs ⟨x, hx.1⟩) (ht ⟨x, hx.2⟩))
  isOpen_sUnion S hS := fun ⟨x, s, hsS, hxs⟩ ↦
    (mk_le_mk_of_subset (compl_subset_compl.2 (subset_sUnion_of_mem hsS))).trans_lt
      (hS s hsS ⟨x, hxs⟩)

/-- For `κ = ℵ₀` this is the cofinite topology. -/
theorem cocardinalTopology_aleph0 :
    cocardinalTopology (CofiniteTopology X) ℵ₀ le_rfl =
      inferInstanceAs (TopologicalSpace (CofiniteTopology X)) := by
  refine TopologicalSpace.ext_iff.2 fun s ↦ ?_
  rw [CofiniteTopology.isOpen_iff]
  change (s.Nonempty → #(sᶜ : Set (CofiniteTopology X)) < ℵ₀) ↔ _
  rw [mk_lt_aleph0_iff, finite_coe_iff]

/-- For `κ = ℵ₁` this is the cocountable topology. -/
theorem cocardinalTopology_aleph_one :
    cocardinalTopology (CocountableTopology X) (ℵ_ 1) (aleph0_le_aleph 1) =
      inferInstanceAs (TopologicalSpace (CocountableTopology X)) := by
  refine TopologicalSpace.ext_iff.2 fun s ↦ ?_
  change (s.Nonempty → #(sᶜ : Set (CocountableTopology X)) < ℵ_ 1) ↔ (s.Nonempty → sᶜ.Countable)
  rw [lt_aleph_one_iff, le_aleph0_iff_set_countable]

/-- A set is closed if it is the whole space or has fewer than `κ` elements. -/
theorem isClosed_cocardinal_iff {s : Set X} :
    IsClosed[cocardinalTopology X κ hκ] s ↔ s ≠ Set.univ → #s < κ := by
  let _ := cocardinalTopology X κ hκ
  rw [← isOpen_compl_iff]
  change (sᶜ.Nonempty → #(sᶜᶜ : Set X) < κ) ↔ _
  rw [compl_compl, nonempty_compl]

theorem closure_cocardinal_of_lt {s : Set X} (hs : #s < κ) :
    closure[cocardinalTopology X κ hκ] s = s := by
  let _ := cocardinalTopology X κ hκ
  exact ((isClosed_cocardinal_iff X κ hκ).2 fun _ ↦ hs).closure_eq

theorem closure_cocardinal_of_le {s : Set X} (hs : κ ≤ #s) :
    closure[cocardinalTopology X κ hκ] s = Set.univ := by
  let _ := cocardinalTopology X κ hκ
  by_contra h
  exact ((mk_le_mk_of_subset subset_closure).trans_lt
    ((isClosed_cocardinal_iff X κ hκ).1 isClosed_closure h)).not_ge hs

theorem interior_cocardinal_of_le {s : Set X} (hs : κ ≤ #(sᶜ : Set X)) :
    @interior X (cocardinalTopology X κ hκ) s = ∅ := by
  let _ := cocardinalTopology X κ hκ
  refine not_nonempty_iff_eq_empty.1 fun hne ↦ ?_
  have h : IsOpen (interior s) := isOpen_interior
  exact ((mk_le_mk_of_subset (compl_subset_compl.2 interior_subset)).trans_lt (h hne)).not_ge hs

/-- A subspace of a cocardinal space is a cocardinal space. -/
theorem subtype_cocardinalTopology (t : Set X) :
    TopologicalSpace.induced ((↑) : t → X) (cocardinalTopology X κ hκ) =
      cocardinalTopology t κ hκ := by
  let _ := cocardinalTopology X κ hκ
  refine TopologicalSpace.ext_iff.2 fun s ↦ ?_
  rw [isOpen_induced_iff]
  constructor
  · rintro ⟨U, hU, rfl⟩ ⟨x, hx⟩
    rw [← preimage_compl]
    exact (mk_preimage_of_injective _ _ Subtype.val_injective).trans_lt (hU ⟨x, hx⟩)
  · intro hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨∅, isOpen_empty, preimage_empty⟩
    refine ⟨((↑) '' sᶜ)ᶜ, fun _ ↦ ?_, ?_⟩
    · rw [compl_compl, mk_image_eq Subtype.val_injective]
      exact hs ⟨x, hx⟩
    · rw [preimage_compl, preimage_image_eq _ Subtype.val_injective, compl_compl]

theorem t1Space_cocardinal : @T1Space X (cocardinalTopology X κ hκ) := by
  let _ := cocardinalTopology X κ hκ
  refine ⟨fun x ↦ (isClosed_cocardinal_iff X κ hκ).2 fun _ ↦ ?_⟩
  rw [mk_singleton]
  exact one_lt_aleph0.trans_le hκ

theorem discreteTopology_cocardinal (h : #X < κ) :
    @DiscreteTopology X (cocardinalTopology X κ hκ) := by
  let _ := cocardinalTopology X κ hκ
  exact discreteTopology_iff_forall_isOpen.2 fun s _ ↦ (mk_set_le _).trans_lt h

theorem preirreducibleSpace_cocardinal (h : κ ≤ #X) :
    @PreirreducibleSpace X (cocardinalTopology X κ hκ) := by
  let _ := cocardinalTopology X κ hκ
  refine ⟨fun u v hu hv ⟨x, _, hx⟩ ⟨y, _, hy⟩ ↦ ?_⟩
  rw [univ_inter]
  by_contra huv
  -- The complements of two disjoint nonempty open sets cover the space.
  have hcover : uᶜ ∪ vᶜ = Set.univ := by
    rw [← compl_inter, not_nonempty_iff_eq_empty.1 huv, compl_empty]
  have := (mk_union_le uᶜ vᶜ).trans_lt (add_lt_of_lt hκ (hu ⟨x, hx⟩) (hv ⟨y, hy⟩))
  rw [hcover, mk_univ] at this
  exact this.not_ge h

/-- Every subset of a cocardinal space is `κ`-compact. -/
theorem isCardinalCompact_cocardinal (s : Set X) :
    @IsCardinalCompact X (cocardinalTopology X κ hκ) κ s := by
  let _ := cocardinalTopology X κ hκ
  intro ι U hU hs
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨∅, by simpa using aleph0_pos.trans_le hκ, empty_subset _⟩
  -- One member of the cover misses fewer than `κ` points; cover those one by one.
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hs hx)
  choose f hf using fun y : (s \ U i : Set X) ↦ mem_iUnion.1 (hs y.property.1)
  have hsmall : #(s \ U i : Set X) < κ :=
    (mk_le_mk_of_subset (show s \ U i ⊆ (U i)ᶜ from fun _ hy ↦ hy.2)).trans_lt (hU i ⟨x, hi⟩)
  refine ⟨insert i (range f), mk_insert_le.trans_lt
    (add_lt_of_lt hκ (mk_range_le.trans_lt hsmall) (one_lt_aleph0.trans_le hκ)), fun y hy ↦ ?_⟩
  by_cases hyi : y ∈ U i
  · exact mem_iUnion₂.2 ⟨i, mem_insert _ _, hyi⟩
  · exact mem_iUnion₂.2 ⟨f ⟨y, hy, hyi⟩, mem_insert_of_mem _ (mem_range_self _), hf ⟨y, hy, hyi⟩⟩

/-- If `ℵ₀ < κ`, the compact subsets of a cocardinal space are finite. -/
theorem finite_of_isCompact_cocardinal (h : ℵ₀ < κ) {s : Set X}
    (hs : @IsCompact X (cocardinalTopology X κ hκ) s) : s.Finite := by
  let _ := cocardinalTopology X κ hκ
  by_contra hinf
  let f := Set.Infinite.natEmbedding s hinf
  let c : Set X := range fun n ↦ (f n).val
  have hc : c.Countable := countable_range _
  -- Every subset of `c` is closed, so `c` is compact and discrete.
  have hclosed : ∀ d ⊆ c, IsClosed d := fun d hd ↦
    (isClosed_cocardinal_iff X κ hκ).2 fun _ ↦
      ((hc.mono hd).le_aleph0).trans_lt h
  have hcomp : IsCompact c :=
    hs.of_isClosed_subset (hclosed c Subset.rfl) (range_subset_iff.2 fun n ↦ (f n).property)
  have : DiscreteTopology c := discreteTopology_iff_forall_isClosed.2 fun d ↦ by
    have := (hclosed _ (Subtype.coe_image_subset c d)).preimage
      (continuous_subtypeVal (p := (· ∈ c)))
    rwa [preimage_image_eq _ Subtype.val_injective] at this
  have := isCompact_iff_compactSpace.1 hcomp
  have hfin : c.Finite := finite_coe_iff.1 finite_of_compact_of_discrete
  exact (infinite_range_of_injective (Subtype.val_injective.comp f.injective)) hfin

/-! ### Compactness of the excluded set and included set topologies -/

variable {X κ}

/-- With a nonempty excluded set, every open cover has a member which is the whole space. -/
theorem cardinalCompactSpace_excludedSet {A : Set X} (hA : A.Nonempty) (h1 : 1 < κ) :
    @CardinalCompactSpace κ X (excludedSet A) := by
  let _ := excludedSet A
  intro ι U hU hs
  obtain ⟨a, ha⟩ := hA
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hs (mem_univ a))
  refine ⟨{i}, by rwa [mk_singleton], ?_⟩
  rw [biUnion_singleton, hU i ⟨a, hi, ha⟩]

/-- With a nonempty included set `A`, the space is `κ`-compact iff `Aᶜ` is smaller than `κ`. -/
theorem cardinalCompactSpace_includedSet_iff {A : Set X} (hA : A.Nonempty) (hκ : ℵ₀ ≤ κ) :
    @CardinalCompactSpace κ X (includedSet A) ↔ #(Aᶜ : Set X) < κ := by
  let _ := includedSet A
  obtain ⟨a, ha⟩ := hA
  constructor
  · intro h
    obtain ⟨J, hJ, hs⟩ := h (fun x : X ↦ insert x A) (fun _ _ ↦ subset_insert _ _)
      (fun x _ ↦ mem_iUnion.2 ⟨x, mem_insert _ _⟩)
    refine (mk_le_mk_of_subset fun x hx ↦ ?_).trans_lt hJ
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs (mem_univ x))
    rcases hxy with rfl | hxA
    exacts [hy, (hx hxA).elim]
  · intro h ι U hU hs
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hs (mem_univ a))
    choose f hf using fun y : (Aᶜ : Set X) ↦ mem_iUnion.1 (hs (mem_univ y.val))
    refine ⟨insert i (range f), mk_insert_le.trans_lt
      (add_lt_of_lt hκ (mk_range_le.trans_lt h) (one_lt_aleph0.trans_le hκ)), fun x _ ↦ ?_⟩
    by_cases hx : x ∈ A
    · exact mem_iUnion₂.2 ⟨i, mem_insert _ _, hU i ⟨a, hi⟩ hx⟩
    · exact mem_iUnion₂.2 ⟨f ⟨x, hx⟩, mem_insert_of_mem _ (mem_range_self _), hf ⟨x, hx⟩⟩

end TopologicalAlgebra
