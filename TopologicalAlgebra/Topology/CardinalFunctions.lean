/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import Mathlib

/-!
# Cardinal functions: weight, density and cellularity

## Main results

* `cellularity X ≤ density X ≤ weight X`, and `density X ≤ #X`.
* `density X ≤ ℵ₀` iff `X` is separable, and `weight X ≤ ℵ₀` iff `X` is second countable.
* A T₀ space has at most `2 ^ weight X` points.
* Continuous surjections do not increase density.
* In a discrete space all three equal `#X`.
-/

open Set Topology TopologicalSpace Cardinal

namespace TopologicalAlgebra

universe u

variable (X : Type u) [TopologicalSpace X]

/-- The least cardinality of a base. -/
noncomputable def weight : Cardinal.{u} :=
  sInf ((fun B : Set (Set X) ↦ #B) '' {B : Set (Set X) | IsTopologicalBasis B})

/-- The least cardinality of a dense subset. -/
noncomputable def density : Cardinal.{u} :=
  sInf ((fun s : Set X ↦ #s) '' {s : Set X | Dense s})

/-- A family of pairwise disjoint nonempty open sets. -/
def IsCellularFamily (C : Set (Set X)) : Prop :=
  C.PairwiseDisjoint id ∧ ∀ U ∈ C, IsOpen U ∧ U.Nonempty

/-- The supremum of the cardinalities of the cellular families. -/
noncomputable def cellularity : Cardinal.{u} :=
  sSup ((fun C : Set (Set X) ↦ #C) '' {C : Set (Set X) | IsCellularFamily X C})

theorem exists_isTopologicalBasis_mk_eq_weight :
    ∃ B : Set (Set X), IsTopologicalBasis B ∧ #B = weight X :=
  csInf_mem (s := (fun B : Set (Set X) ↦ #B) '' {B : Set (Set X) | IsTopologicalBasis B})
    ⟨_, mem_image_of_mem _ isTopologicalBasis_opens⟩

theorem exists_dense_mk_eq_density : ∃ s : Set X, Dense s ∧ #s = density X :=
  csInf_mem (s := (fun s : Set X ↦ #s) '' {s : Set X | Dense s})
    ⟨_, mem_image_of_mem _ (dense_univ (X := X))⟩

variable {X}

theorem weight_le_of_isTopologicalBasis {B : Set (Set X)} (hB : IsTopologicalBasis B) :
    weight X ≤ #B :=
  csInf_le' (mem_image_of_mem (fun B : Set (Set X) ↦ #B) hB)

theorem density_le_of_dense {s : Set X} (hs : Dense s) : density X ≤ #s :=
  csInf_le' (mem_image_of_mem (fun s : Set X ↦ #s) hs)

variable (X)

theorem density_le_mk : density X ≤ #X :=
  (density_le_of_dense dense_univ).trans_eq mk_univ

theorem density_le_weight : density X ≤ weight X := by
  obtain ⟨B, hB, hcard⟩ := exists_isTopologicalBasis_mk_eq_weight X
  -- Choose a point in every nonempty member of a base.
  have hne : ∀ U : {U : Set X // U ∈ B ∧ U.Nonempty}, ∃ x, x ∈ U.val := fun U ↦ U.property.2
  choose f hf using hne
  have hdense : Dense (range f) := hB.dense_iff.2 fun U hU hUne ↦
    ⟨f ⟨U, hU, hUne⟩, hf ⟨U, hU, hUne⟩, mem_range_self _⟩
  exact (density_le_of_dense hdense).trans (mk_range_le.trans
    (hcard ▸ mk_le_mk_of_subset (s := {U | U ∈ B ∧ U.Nonempty}) fun _ h ↦ h.1))

theorem cellularity_le_density : cellularity X ≤ density X := by
  obtain ⟨s, hs, hcard⟩ := exists_dense_mk_eq_density X
  refine csSup_le' ?_
  rintro _ ⟨C, ⟨hdisj, hC⟩, rfl⟩
  -- Each member of the family contains its own point of the dense set.
  have hmeet : ∀ U : C, ∃ x : s, (x : X) ∈ (U : Set X) := fun U ↦ by
    obtain ⟨x, hxU, hxs⟩ := hs.inter_open_nonempty _ (hC U U.property).1 (hC U U.property).2
    exact ⟨⟨x, hxs⟩, hxU⟩
  choose f hf using hmeet
  refine hcard ▸ mk_le_of_injective (f := f) fun U V h ↦ Subtype.ext ?_
  refine hdisj.elim U.property V.property fun hd ↦ ?_
  exact disjoint_left.1 hd (hf U) (h ▸ hf V)

theorem density_le_aleph0_iff : density X ≤ ℵ₀ ↔ SeparableSpace X := by
  constructor
  · intro h
    obtain ⟨s, hs, hcard⟩ := exists_dense_mk_eq_density X
    exact ⟨s, le_aleph0_iff_set_countable.1 (hcard ▸ h), hs⟩
  · rintro ⟨s, hsc, hs⟩
    exact (density_le_of_dense hs).trans (le_aleph0_iff_set_countable.2 hsc)

theorem weight_le_aleph0_iff : weight X ≤ ℵ₀ ↔ SecondCountableTopology X := by
  constructor
  · intro h
    obtain ⟨B, hB, hcard⟩ := exists_isTopologicalBasis_mk_eq_weight X
    exact hB.secondCountableTopology (le_aleph0_iff_set_countable.1 (hcard ▸ h))
  · intro _
    exact (weight_le_of_isTopologicalBasis (isBasis_countableBasis X)).trans
      (le_aleph0_iff_set_countable.2 (countable_countableBasis X))

/-- A T₀ space has at most `2 ^ weight` points. -/
theorem mk_le_two_power_weight [T0Space X] : #X ≤ 2 ^ weight X := by
  obtain ⟨B, hB, hcard⟩ := exists_isTopologicalBasis_mk_eq_weight X
  -- A point is determined by the members of the base which contain it.
  have hinj : Function.Injective fun x : X ↦ {U : B | x ∈ (U : Set X)} := by
    intro x y h
    refine (hB.inseparable_iff.2 fun U hU ↦ ?_).eq
    exact Set.ext_iff.1 h ⟨U, hU⟩
  exact (mk_le_of_injective hinj).trans_eq (by rw [mk_set, hcard])

theorem density_le_of_surjective {Y : Type u} [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    (hs : Function.Surjective f) : density Y ≤ density X := by
  obtain ⟨s, hsd, hcard⟩ := exists_dense_mk_eq_density X
  exact (density_le_of_dense (hs.denseRange.dense_image hf hsd)).trans (hcard ▸ mk_image_le)

/-! ### Discrete spaces -/

variable [DiscreteTopology X]

theorem density_eq_mk_of_discreteTopology : density X = #X := by
  refine le_antisymm (density_le_mk X) ?_
  obtain ⟨s, hs, hcard⟩ := exists_dense_mk_eq_density X
  rw [← hcard, dense_discrete.1 hs, mk_univ]

theorem weight_eq_mk_of_discreteTopology : weight X = #X := by
  refine le_antisymm ?_
    ((density_eq_mk_of_discreteTopology X).symm.le.trans (density_le_weight X))
  have hbasis : IsTopologicalBasis (range fun x : X ↦ ({x} : Set X)) :=
    isTopologicalBasis_of_isOpen_of_nhds (fun _ _ ↦ isOpen_discrete _) fun x U hx _ ↦
      ⟨{x}, mem_range_self x, rfl, singleton_subset_iff.2 hx⟩
  exact (weight_le_of_isTopologicalBasis hbasis).trans mk_range_le

theorem cellularity_eq_mk_of_discreteTopology : cellularity X = #X := by
  refine le_antisymm ((cellularity_le_density X).trans (density_le_mk X)) ?_
  have hfam : IsCellularFamily X (range fun x : X ↦ ({x} : Set X)) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
      exact disjoint_singleton.2 fun h ↦ hne (by rw [h])
    · rintro _ ⟨x, rfl⟩
      exact ⟨isOpen_discrete _, singleton_nonempty x⟩
  refine le_csSup bddAbove_of_small ⟨_, hfam, ?_⟩
  exact mk_range_eq _ singleton_injective

end TopologicalAlgebra
