/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Anti.Normal
import TopologicalAlgebra.Topology.Density.Resolvable
import TopologicalAlgebra.Topology.Examples.Cocountable

/-!
# Luzin spaces

A space is *Luzin* if every nowhere dense subset is countable.

## Main results

* `inSpectrum_luzinSpace_iff`: the spectrum consists of the countable types.
* The cofinite topology on any type is Luzin, and so is the cocountable topology.
* On an uncountable type the cocountable topology is a perfect Luzin space.
-/

open Set Topology

namespace TopologicalAlgebra

universe u

variable {X : Type u} [TopologicalSpace X]

/-- A space is Luzin if every nowhere dense subset is countable. -/
class LuzinSpace (X : Type u) [TopologicalSpace X] : Prop where
  countable_of_isNowhereDense : ∀ s : Set X, IsNowhereDense s → s.Countable

omit [TopologicalSpace X] in
/-- Every topology on `X` is Luzin if and only if `X` is countable. -/
theorem inSpectrum_luzinSpace_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ LuzinSpace Y) X ↔ Countable X := by
  constructor
  · intro h
    rcases isEmpty_or_nonempty X with _ | ⟨⟨a⟩⟩
    · infer_instance
    -- In the particular point topology at `a`, the complement of `{a}` is nowhere dense.
    let _ := particularPoint a
    have : LuzinSpace X := h _
    have hdense : Dense ({a} : Set X) :=
      dense_iff_inter_open.2 fun U hU hne ↦ ⟨a, hU hne, rfl⟩
    have hclosed : IsClosed ({a}ᶜ : Set X) :=
      isOpen_compl_iff.1 ((compl_compl ({a} : Set X)).symm ▸ fun _ ↦ rfl)
    have hnd : IsNowhereDense ({a}ᶜ : Set X) := by
      rw [IsNowhereDense, hclosed.closure_eq, interior_compl, hdense.closure_eq, compl_univ]
    refine countable_univ_iff.1 ?_
    rw [← union_compl_self {a}]
    exact (countable_singleton a).union (LuzinSpace.countable_of_isNowhereDense _ hnd)
  · intro _ t
    exact ⟨fun s _ ↦ s.to_countable⟩

/-- The cofinite topology is Luzin. -/
instance : LuzinSpace (CofiniteTopology X) := by
  refine ⟨fun s hs ↦ ?_⟩
  by_contra hc
  have hinf : s.Infinite := fun h ↦ hc h.countable
  rw [IsNowhereDense, (dense_of_infinite_cofinite hinf).closure_eq, interior_univ,
    univ_eq_empty_iff] at hs
  exact hc (to_countable s)

/-- The cocountable topology is Luzin. -/
instance : LuzinSpace (CocountableTopology X) := by
  refine ⟨fun s hs ↦ by_contra fun hc ↦ ?_⟩
  -- An uncountable set is dense.
  have hdense : Dense s := by
    refine dense_iff_inter_open.2 fun U hU hne ↦ by_contra fun h ↦ hc ?_
    exact (CocountableTopology.isOpen_iff.1 hU hne).mono
      (show s ⊆ Uᶜ from fun x hx hxU ↦ h ⟨x, hxU, hx⟩)
  rw [IsNowhereDense, hdense.closure_eq, interior_univ, univ_eq_empty_iff] at hs
  exact hc (to_countable s)

/-- On an uncountable type the cocountable topology is perfect. -/
instance [Uncountable X] : PerfectSpace (CocountableTopology X) := by
  refine perfectSpace_iff_forall_not_isOpen.2 fun x hx ↦ ?_
  have h := CocountableTopology.isOpen_iff.1 hx (singleton_nonempty x)
  refine not_countable (α := CocountableTopology X) (countable_univ_iff.1 ?_)
  rw [← union_compl_self {x}]
  exact (countable_singleton x).union h

end TopologicalAlgebra
