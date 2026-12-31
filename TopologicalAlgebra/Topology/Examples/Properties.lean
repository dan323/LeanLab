/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Density.Scattered
import TopologicalAlgebra.Topology.Examples.Cocardinal
import TopologicalAlgebra.Topology.Examples.Partition
import TopologicalAlgebra.Topology.Local.Property

/-!
# Properties of the example topologies

## Main results

* Excluded set, included set and partition topologies are always locally compact.
* A partition space is `κ`-compact iff it has fewer than `κ` classes.
* Excluded set and included set spaces are scattered iff the set has at most one point; partition
  spaces are scattered, or totally disconnected, only when they are discrete.
* Cocardinal spaces are locally `κ`-compact.
-/

open Set Topology Cardinal

namespace TopologicalAlgebra

universe u

variable {X : Type u}

/-! ### Local compactness -/

theorem locallyCompactSpace_excludedSet (A : Set X) :
    @LocallyCompactSpace X (excludedSet A) := by
  let _ := excludedSet A
  refine ⟨fun x n hn ↦ ?_⟩
  by_cases hx : x ∈ A
  · -- The only neighbourhood of a point of `A` is the whole space, which is compact.
    obtain ⟨U, hUn, hU, hxU⟩ := mem_nhds_iff.1 hn
    have huniv : n = Set.univ := univ_subset_iff.1 (hU ⟨x, hxU, hx⟩ ▸ hUn)
    refine ⟨Set.univ, Filter.univ_mem, huniv ▸ Subset.rfl, isCompact_of_finite_subcover ?_⟩
    intro ι V hV hcover
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover (mem_univ x))
    exact ⟨{i}, by simp [hV i ⟨x, hi, hx⟩]⟩
  · have hopen : IsOpen ({x} : Set X) := fun ⟨y, hy, hyA⟩ ↦ (hx (hy ▸ hyA)).elim
    exact ⟨{x}, hopen.mem_nhds rfl, singleton_subset_iff.2 (mem_of_mem_nhds hn),
      isCompact_singleton⟩

theorem locallyCompactSpace_includedSet (A : Set X) :
    @LocallyCompactSpace X (includedSet A) := by
  let _ := includedSet A
  refine ⟨fun x n hn ↦ ?_⟩
  -- `A` with `x` added is the smallest open neighbourhood of `x`.
  have hopen : IsOpen (insert x A) := fun _ ↦ subset_insert _ _
  obtain ⟨U, hUn, hU, hxU⟩ := mem_nhds_iff.1 hn
  refine ⟨insert x A, hopen.mem_nhds (mem_insert _ _),
    (insert_subset hxU (hU ⟨x, hxU⟩)).trans hUn, isCompact_of_finite_subcover ?_⟩
  intro ι V hV hcover
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover (mem_insert _ _))
  refine ⟨{i}, fun y hy ↦ mem_iUnion₂.2 ⟨i, Finset.mem_singleton_self _, ?_⟩⟩
  rcases hy with rfl | hy
  exacts [hi, hV i ⟨x, hi⟩ hy]

theorem locallyCompactSpace_partitionTopology (r : Setoid X) :
    @LocallyCompactSpace X (partitionTopology r) := by
  let _ := partitionTopology r
  refine ⟨fun x n hn ↦ ?_⟩
  -- The class of `x` is open and compact.
  have hopen : IsOpen {y | r x y} := fun a b hab ha ↦ r.trans ha hab
  obtain ⟨U, hUn, hU, hxU⟩ := mem_nhds_iff.1 hn
  refine ⟨{y | r x y}, hopen.mem_nhds (r.refl x), fun y hy ↦ hUn (hU x y hy hxU),
    isCompact_of_finite_subcover ?_⟩
  intro ι V hV hcover
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover (r.refl x))
  exact ⟨{i}, fun y hy ↦ mem_iUnion₂.2 ⟨i, Finset.mem_singleton_self _, hV i x y hy hi⟩⟩

/-- A partition space is `κ`-compact if and only if it has fewer than `κ` classes. -/
theorem cardinalCompactSpace_partitionTopology_iff (r : Setoid X) {κ : Cardinal.{u}} :
    @CardinalCompactSpace κ X (partitionTopology r) ↔ #(Quotient r) < κ := by
  let _ := partitionTopology r
  have hopen : ∀ q : Quotient r, IsOpen {x : X | Quotient.mk r x = q} :=
    fun q a b hab ha ↦ (Quotient.sound (r.symm hab)).trans ha
  constructor
  · intro h
    -- The cover by the classes has no proper subcover.
    obtain ⟨J, hJ, hs⟩ := h (fun x : X ↦ {y | Quotient.mk r y = Quotient.mk r x})
      (fun x ↦ hopen _) (fun x _ ↦ mem_iUnion.2 ⟨x, rfl⟩)
    have hsurj : Function.Surjective fun j : J ↦ Quotient.mk r j.val := by
      intro q
      induction q using Quotient.inductionOn with
      | h x =>
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (hs (mem_univ x))
        exact ⟨⟨j, hj⟩, Eq.symm hxj⟩
    exact (mk_le_of_surjective hsurj).trans_lt hJ
  · intro h ι U hU hs
    choose f hf using fun q : Quotient r ↦ mem_iUnion.1 (hs (mem_univ q.out))
    refine ⟨range f, mk_range_le.trans_lt h, fun x _ ↦
      mem_iUnion₂.2 ⟨f (Quotient.mk r x), mem_range_self _, ?_⟩⟩
    exact hU _ _ x (Quotient.mk_out x) (hf _)

/-! ### Scattered and totally disconnected examples -/

theorem scatteredSpace_excludedSet_iff (A : Set X) :
    @ScatteredSpace X (excludedSet A) ↔ A.Subsingleton := by
  let _ := excludedSet A
  refine ⟨fun h ↦ (t0Space_excludedSet_iff A).1 h.t0Space, fun hA ↦ ?_⟩
  refine scatteredSpace_iff.2 fun s ⟨x, hx⟩ ↦ ?_
  by_cases h : ∃ y ∈ s, y ∉ A
  · obtain ⟨y, hys, hyA⟩ := h
    have hopen : IsOpen ({y} : Set X) := fun ⟨z, hz, hzA⟩ ↦ (hyA (hz ▸ hzA)).elim
    exact ⟨y, hys, {y}, hopen, inter_eq_left.2 (singleton_subset_iff.2 hys)⟩
  -- Otherwise `s` lies in `A`, so it is a single point.
  push Not at h
  exact ⟨x, hx, Set.univ, isOpen_univ, (univ_inter s).trans
    (Subset.antisymm (fun y hy ↦ hA (h y hy) (h x hx)) (singleton_subset_iff.2 hx))⟩

theorem scatteredSpace_includedSet_iff (A : Set X) :
    @ScatteredSpace X (includedSet A) ↔ A.Subsingleton := by
  let _ := includedSet A
  refine ⟨fun h ↦ (t0Space_includedSet_iff A).1 h.t0Space, fun hA ↦ ?_⟩
  refine scatteredSpace_iff.2 fun s ⟨x, hx⟩ ↦ ?_
  have hopen : ∀ y : X, IsOpen (insert y A) := fun _ _ ↦ subset_insert _ _
  by_cases h : ∃ a ∈ s, a ∈ A
  · obtain ⟨a, has, haA⟩ := h
    refine ⟨a, has, A, fun _ ↦ Subset.rfl, Subset.antisymm (fun y hy ↦ hA hy.1 haA) ?_⟩
    exact singleton_subset_iff.2 ⟨haA, has⟩
  · refine ⟨x, hx, insert x A, hopen x, Subset.antisymm (fun y hy ↦ ?_) ?_⟩
    · exact hy.1.resolve_right fun hyA ↦ h ⟨y, hy.2, hyA⟩
    · exact singleton_subset_iff.2 ⟨mem_insert _ _, hx⟩

theorem scatteredSpace_partitionTopology_iff (r : Setoid X) :
    @ScatteredSpace X (partitionTopology r) ↔ r = ⊥ := by
  let _ := partitionTopology r
  refine ⟨fun h ↦ (t0Space_partitionTopology_iff r).1 h.t0Space, ?_⟩
  rintro rfl
  have : @DiscreteTopology X (partitionTopology ⊥) :=
    discreteTopology_iff_forall_isOpen.2 fun s x y (hxy : x = y) hx ↦ hxy ▸ hx
  exact scatteredSpace_of_discreteTopology

theorem totallyDisconnectedSpace_partitionTopology_iff (r : Setoid X) :
    @TotallyDisconnectedSpace X (partitionTopology r) ↔ r = ⊥ := by
  let _ := partitionTopology r
  constructor
  · intro _
    refine le_antisymm (fun x y hxy ↦ ?_) bot_le
    -- Two points of a class form a preconnected set.
    have hpre : IsPreconnected ({x, y} : Set X) := by
      rintro u v hu hv hcover ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩
      have hab : r a b := by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        exacts [r.refl _, hxy, r.symm hxy, r.refl _]
      exact ⟨a, ha, hau, hv b a (r.symm hab) hbv⟩
    exact TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _) hpre
      (mem_insert _ _) (mem_insert_of_mem _ rfl)
  · rintro rfl
    have : @DiscreteTopology X (partitionTopology ⊥) :=
      discreteTopology_iff_forall_isOpen.2 fun s x y (hxy : x = y) hx ↦ hxy ▸ hx
    infer_instance

/-! ### Cocardinal spaces -/

/-- Cocardinal spaces are locally `κ`-compact, since each of their subspaces is `κ`-compact. -/
theorem locally_cardinalCompactSpace_cocardinal (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    @Locally (fun Y [TopologicalSpace Y] ↦ CardinalCompactSpace κ Y) X
      (cocardinalTopology X κ hκ) := by
  let _ := cocardinalTopology X κ hκ
  refine fun x U hU ↦ ⟨U, hU, Subset.rfl, ?_⟩
  change @IsCardinalCompact U (TopologicalSpace.induced (↑) (cocardinalTopology X κ hκ)) κ Set.univ
  rw [subtype_cocardinalTopology X κ hκ U]
  exact isCardinalCompact_cocardinal U κ hκ Set.univ

end TopologicalAlgebra
