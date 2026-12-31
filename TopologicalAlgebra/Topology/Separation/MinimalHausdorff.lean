/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Compactness.HClosed
import TopologicalAlgebra.Topology.Separation.Semiregularization

/-!
# Minimal Hausdorff spaces

A Hausdorff space is *minimal Hausdorff* if no strictly coarser topology is Hausdorff.

## Main results

* The semiregularization of a Hausdorff space is Hausdorff.
* Katětov's theorem: a Hausdorff space is minimal Hausdorff if and only if it is H-closed and
  semiregular.
* Compact Hausdorff spaces are minimal Hausdorff, and regular minimal Hausdorff spaces are
  compact.
-/

open Set Topology TopologicalSpace

namespace TopologicalAlgebra

universe u

variable (X : Type u) [t : TopologicalSpace X]

/-- A Hausdorff space such that no strictly coarser topology is Hausdorff. -/
class MinimalT2Space : Prop extends T2Space X where
  eq_of_le : ∀ t' : TopologicalSpace X, t ≤ t' → @T2Space X t' → t' = t

variable {X}

theorem t2Space_semiregularization [T2Space X] : @T2Space X (semiregularization X) := by
  refine @T2Space.mk X (semiregularization X) fun x y hxy ↦ ?_
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
  -- The interiors of the closures of disjoint open sets are still disjoint.
  have hreg : ∀ W : Set X, interior (closure (interior (closure W))) = interior (closure W) :=
    fun W ↦ Subset.antisymm
      (interior_mono (closure_minimal interior_subset isClosed_closure))
      (interior_maximal subset_closure isOpen_interior)
  refine ⟨interior (closure U), interior (closure V), isOpen_generateFrom_of_mem (hreg U),
    isOpen_generateFrom_of_mem (hreg V), interior_maximal subset_closure hU hxU,
    interior_maximal subset_closure hV hyV, ?_⟩
  have h1 : Disjoint (closure U) V := hUV.closure_left hV
  have h2 : Disjoint (interior (closure U)) (closure V) :=
    (h1.mono_left interior_subset).closure_right isOpen_interior
  exact h2.mono_right interior_subset

/-- A minimal Hausdorff space is semiregular. -/
instance (priority := 100) [MinimalT2Space X] : SemiregularSpace X :=
  semiregularSpace_iff_semiregularization_eq.2
    (MinimalT2Space.eq_of_le _ le_semiregularization t2Space_semiregularization)

open Classical in
/-- The open sets containing `p` are required to contain the complement of the closure of a finite
union of members of `U`. -/
@[reducible] private noncomputable def clusterTopology {ι : Type u} (U : ι → Set X) (p : X) :
    TopologicalSpace X :=
    { IsOpen := fun V ↦ IsOpen V ∧ (p ∈ V → ∃ s : Finset ι, (closure (⋃ i ∈ s, U i))ᶜ ⊆ V)
      isOpen_univ := ⟨isOpen_univ, fun _ ↦ ⟨∅, subset_univ _⟩⟩
      isOpen_inter := fun A B hA hB ↦ by
        refine ⟨hA.1.inter hB.1, fun hp ↦ ?_⟩
        obtain ⟨a, ha⟩ := hA.2 hp.1
        obtain ⟨b, hb⟩ := hB.2 hp.2
        refine ⟨a ∪ b, subset_inter (Subset.trans ?_ ha) (Subset.trans ?_ hb)⟩
        · exact compl_subset_compl.2 (closure_mono (biUnion_subset_biUnion_left
            (Finset.coe_subset.2 Finset.subset_union_left)))
        · exact compl_subset_compl.2 (closure_mono (biUnion_subset_biUnion_left
            (Finset.coe_subset.2 Finset.subset_union_right)))
      isOpen_sUnion := fun S hS ↦ by
        refine ⟨isOpen_sUnion fun A hA ↦ (hS A hA).1, fun ⟨A, hA, hp⟩ ↦ ?_⟩
        obtain ⟨s, hs⟩ := (hS A hA).2 hp
        exact ⟨s, hs.trans (subset_sUnion_of_mem hA)⟩ }

/-- A minimal Hausdorff space is H-closed. -/
instance (priority := 100) [MinimalT2Space X] : QuasiHClosedSpace X := by
  refine ⟨fun {ι} U hU hcover ↦ by_contra fun hnd ↦ ?_⟩
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨p⟩⟩
  · exact hnd ⟨∅, fun x ↦ isEmptyElim x⟩
  -- Make the complements of the closures of finite unions converge to `p`.
  let W : Finset ι → Set X := fun s ↦ ⋃ i ∈ s, U i
  have hle : t ≤ clusterTopology U p := fun V hV ↦ hV.1
  have hW : ∀ j, closure (W {j}) = closure (U j) := fun j ↦ by simp [W]
  have hmem : ∀ x : X, ∃ j, x ∈ U j := fun x ↦ mem_iUnion.1 (hcover.symm ▸ mem_univ x)
  -- A point other than `p` is separated from `p` by the new topology.
  have sep : ∀ y, y ≠ p → ∃ A B : Set X, IsOpen[clusterTopology U p] A ∧
      IsOpen[clusterTopology U p] B ∧ p ∈ A ∧ y ∈ B ∧
      Disjoint A B := by
    intro y hy
    obtain ⟨j, hj⟩ := hmem y
    obtain ⟨A, B, hA, hB, hpA, hyB, hAB⟩ := t2_separation hy.symm
    have hpU : p ∉ B ∩ U j := fun h ↦ disjoint_left.1 hAB hpA h.1
    refine ⟨A ∪ (closure (U j))ᶜ, B ∩ U j,
      ⟨hA.union isClosed_closure.isOpen_compl, fun _ ↦ ⟨{j}, hW j ▸ subset_union_right⟩⟩,
      ⟨hB.inter (hU j), fun h ↦ (hpU h).elim⟩, Or.inl hpA, ⟨hyB, hj⟩, ?_⟩
    exact disjoint_union_left.2 ⟨hAB.mono_right inter_subset_left,
      disjoint_compl_left.mono_right (inter_subset_right.trans subset_closure)⟩
  have ht2 : @T2Space X (clusterTopology U p) := by
    refine @T2Space.mk X (clusterTopology U p) fun x y hxy ↦ ?_
    by_cases hx : x = p
    · subst hx
      exact sep y hxy.symm
    by_cases hy : y = p
    · subst hy
      obtain ⟨A, B, hA, hB, hpA, hxB, hAB⟩ := sep x hx
      exact ⟨B, A, hB, hA, hxB, hpA, hAB.symm⟩
    obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation hxy
    refine ⟨A ∩ {p}ᶜ, B ∩ {p}ᶜ, ⟨hA.inter isOpen_compl_singleton, fun h ↦ (h.2 rfl).elim⟩,
      ⟨hB.inter isOpen_compl_singleton, fun h ↦ (h.2 rfl).elim⟩, ⟨hxA, hx⟩, ⟨hyB, hy⟩,
      hAB.mono inter_subset_left inter_subset_left⟩
  -- But a member of the cover containing `p` is not open in the new topology.
  obtain ⟨j, hj⟩ := hmem p
  have hjo : IsOpen[clusterTopology U p] (U j) :=
    (MinimalT2Space.eq_of_le (clusterTopology U p) hle ht2).symm ▸ hU j
  obtain ⟨s, hs⟩ := hjo.2 hj
  refine hnd ⟨insert j s, fun x ↦ ?_⟩
  change x ∈ closure (W (insert j s))
  have : W (insert j s) = U j ∪ W s := Finset.set_biUnion_insert j s U
  rw [this, closure_union]
  by_cases hx : x ∈ closure (W s)
  · exact Or.inr hx
  · exact Or.inl (subset_closure (hs hx))

/-- A continuous bijection from an H-closed semiregular space onto a Hausdorff space is open. -/
theorem isOpenMap_of_quasiHClosed [QuasiHClosedSpace X] [SemiregularSpace X] {Y : Type u}
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) (hb : Function.Bijective f) :
    IsOpenMap f := by
  -- It is enough that regular open sets have open images.
  have key : ∀ U : Set X, interior (closure U) = U → IsOpen (f '' U) := by
    intro U hU
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have hUo : IsOpen U := hU ▸ isOpen_interior
    have sep : ∀ y : {y // y ∉ U}, ∃ A B : Set Y, IsOpen A ∧ IsOpen B ∧ f x ∈ A ∧
        f y.val ∈ B ∧ Disjoint A B :=
      fun y ↦ t2_separation fun h ↦ y.property (hb.injective h ▸ hx)
    choose A B hA hB hxA hyB hAB using sep
    -- Cover the space by `U` and the neighbourhoods of the points outside it.
    obtain ⟨s, hs⟩ := QuasiHClosedSpace.exists_finset_dense
      (fun o : Option {y // y ∉ U} ↦ o.elim U fun y ↦ f ⁻¹' B y)
      (fun o ↦ by
        cases o with
        | none => exact hUo
        | some y => exact (hB y).preimage hf)
      (eq_univ_of_forall fun y ↦ by
        by_cases hy : y ∈ U
        · exact mem_iUnion.2 ⟨none, hy⟩
        · exact mem_iUnion.2 ⟨some ⟨y, hy⟩, hyB _⟩)
    classical
    set F := s.eraseNone
    have hsub : (⋃ o ∈ s, o.elim U fun y ↦ f ⁻¹' B y) ⊆ U ∪ ⋃ y ∈ F, f ⁻¹' B y := by
      refine iUnion₂_subset fun o ho ↦ ?_
      cases o with
      | none => exact subset_union_left
      | some y =>
        exact (subset_biUnion_of_mem (u := fun y ↦ f ⁻¹' B y)
          (Finset.mem_eraseNone.2 ho)).trans subset_union_right
    -- The complement of `U` is the closure of its interior.
    have hreg : Uᶜ ⊆ closure (⋃ y ∈ F, f ⁻¹' B y) := by
      have hcl : closure (closure U)ᶜ = Uᶜ := by rw [closure_compl, hU]
      rw [← hcl]
      refine closure_minimal (fun y hy ↦ ?_) isClosed_closure
      have h := closure_mono hsub (hs y)
      rw [closure_union] at h
      exact h.resolve_left hy
    refine ⟨⋂ y ∈ F, A y, fun z hz ↦ ?_, isOpen_biInter_finset fun y _ ↦ hA y,
      mem_iInter₂.2 fun y _ ↦ hxA y⟩
    obtain ⟨w, rfl⟩ := hb.surjective z
    refine ⟨w, by_contra fun hwU ↦ ?_, rfl⟩
    have hopen : IsOpen (f ⁻¹' ⋂ y ∈ F, A y) :=
      (isOpen_biInter_finset fun y _ ↦ hA y).preimage hf
    have hdisj : Disjoint (f ⁻¹' ⋂ y ∈ F, A y) (⋃ y ∈ F, f ⁻¹' B y) :=
      disjoint_iUnion₂_right.2 fun y hy ↦
        ((hAB y).mono_left (biInter_subset_of_mem hy)).preimage f
    exact disjoint_left.1 (hdisj.closure_right hopen) hz (hreg hwU)
  intro V hV
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨U, hU, hxU, hUV⟩ := SemiregularSpace.exists_regularOpen x V hV hx
  exact ⟨f '' U, image_mono hUV, key U hU, mem_image_of_mem f hxU⟩

/-- An H-closed semiregular Hausdorff space is minimal Hausdorff. -/
theorem minimalT2Space_of_quasiHClosed [T2Space X] [QuasiHClosedSpace X] [SemiregularSpace X] :
    MinimalT2Space X := by
  refine ⟨fun t' hle ht2 ↦ le_antisymm (fun V hV ↦ ?_) hle⟩
  have h := @isOpenMap_of_quasiHClosed X t _ _ X t' ht2 id (continuous_id_of_le hle)
    Function.bijective_id V hV
  rwa [image_id] at h

/-- **Katětov**: minimal Hausdorff means Hausdorff, H-closed and semiregular. -/
theorem minimalT2Space_iff [T2Space X] :
    MinimalT2Space X ↔ QuasiHClosedSpace X ∧ SemiregularSpace X :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦ minimalT2Space_of_quasiHClosed⟩

instance (priority := 100) [CompactSpace X] [T2Space X] : MinimalT2Space X :=
  minimalT2Space_of_quasiHClosed

instance (priority := 100) [RegularSpace X] [MinimalT2Space X] : CompactSpace X :=
  inferInstance

end TopologicalAlgebra
