/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Density.Scattered

/-!
# Resolvable and submaximal spaces

A space is *resolvable* if it has two disjoint dense subsets, and *submaximal* if every dense
subset is open. A space is anti-resolvable and perfect exactly when it is *strongly irresolvable*
in the terminology used here.

## Main results

* Resolvable spaces are perfect, so scattered spaces are anti-resolvable.
* `IsOpen`-ness of dense sets passes to subspaces: submaximality is hereditary.
* Submaximal spaces are anti-resolvable and T₀.
* `resolvableSpace_cofinite`: the cofinite topology on an infinite type is resolvable.
-/

open Set Topology

namespace TopologicalAlgebra

universe u

variable {X : Type u} [TopologicalSpace X]

/-- A space is resolvable if it has a dense subset with dense complement. -/
class ResolvableSpace (X : Type u) [TopologicalSpace X] : Prop where
  exists_dense_compl : ∃ s : Set X, Dense s ∧ Dense sᶜ

/-- A space is submaximal if every dense subset is open. -/
class SubmaximalSpace (X : Type u) [TopologicalSpace X] : Prop where
  isOpen_of_dense : ∀ s : Set X, Dense s → IsOpen s

/-- A space is anti-resolvable if it is anti-`P` for `P` resolvability. -/
def AntiResolvableSpace (X : Type u) [TopologicalSpace X] : Prop :=
  Anti (fun Y [TopologicalSpace Y] ↦ ResolvableSpace Y) X

/-- Resolvable spaces are perfect. -/
instance (priority := 100) [ResolvableSpace X] : PerfectSpace X := by
  refine perfectSpace_iff_forall_not_isOpen.2 fun x hx ↦ ?_
  obtain ⟨s, hs, hsc⟩ := ResolvableSpace.exists_dense_compl (X := X)
  -- An isolated point would belong to both dense sets.
  obtain ⟨y, hy, hys⟩ := hs.inter_open_nonempty _ hx (singleton_nonempty x)
  obtain ⟨z, hz, hzs⟩ := hsc.inter_open_nonempty _ hx (singleton_nonempty x)
  exact hzs ((hz.trans hy.symm) ▸ hys)

theorem isHomeoInvariant_resolvableSpace :
    IsHomeoInvariant.{u} fun Y [TopologicalSpace Y] ↦ ResolvableSpace Y := by
  intro X Y _ _ e _
  obtain ⟨s, hs, hsc⟩ := ResolvableSpace.exists_dense_compl (X := X)
  refine ⟨e '' s, e.surjective.denseRange.dense_image e.continuous hs, ?_⟩
  rw [← image_compl_eq e.bijective]
  exact e.surjective.denseRange.dense_image e.continuous hsc

omit [TopologicalSpace X] in
/-- Every topology on `X` is resolvable if and only if `X` is empty. -/
theorem inSpectrum_resolvableSpace_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ ResolvableSpace Y) X ↔ IsEmpty X := by
  constructor
  · intro h
    refine inSpectrum_perfectSpace_iff.1 (h.mono (by intro Y _ _; infer_instance))
  · intro _ t
    exact ⟨∅, fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩

/-- Scattered spaces are anti-resolvable. -/
theorem ScatteredSpace.antiResolvableSpace (h : ScatteredSpace X) : AntiResolvableSpace X := by
  refine Anti.of_imp (by intro Y _ _; infer_instance) (fun Y hY ↦ ?_) h
  exact inSpectrum_resolvableSpace_iff.2 (inSpectrum_perfectSpace_iff.1 hY)

/-- Subspaces of submaximal spaces are submaximal. -/
instance [SubmaximalSpace X] (s : Set X) : SubmaximalSpace s := by
  refine ⟨fun d hd ↦ ?_⟩
  -- Adding everything outside `s` to `d` gives a dense subset of `X`.
  have hsub : s ⊆ closure ((↑) '' d) := fun x hx ↦ closure_subtype.1 (hd ⟨x, hx⟩)
  have hdense : Dense ((↑) '' d ∪ sᶜ) := by
    intro x
    rw [closure_union]
    by_cases hx : x ∈ s
    exacts [Or.inl (hsub hx), Or.inr (subset_closure hx)]
  refine isOpen_induced_iff.2 ⟨_, SubmaximalSpace.isOpen_of_dense _ hdense, ?_⟩
  rw [preimage_union, preimage_image_eq _ Subtype.val_injective, preimage_compl,
    Subtype.coe_preimage_self, compl_univ, union_empty]

/-- Submaximal spaces are anti-resolvable. -/
theorem antiResolvableSpace_of_submaximalSpace [SubmaximalSpace X] : AntiResolvableSpace X := by
  intro s _
  refine inSpectrum_resolvableSpace_iff.2 ?_
  obtain ⟨d, hd, hdc⟩ := ResolvableSpace.exists_dense_compl (X := s)
  -- `d` and its complement are both dense, hence both open, hence `dᶜ` is empty.
  have hempty : dᶜ = ∅ := by
    by_contra hne
    obtain ⟨x, hx, hxd⟩ := hd.inter_open_nonempty _ (SubmaximalSpace.isOpen_of_dense _ hdc)
      (ne_empty_iff_nonempty.1 hne)
    exact hx hxd
  rw [hempty] at hdc
  exact ⟨fun x ↦ by simpa using hdc x⟩

/-- Submaximal spaces are T₀. -/
instance (priority := 100) [SubmaximalSpace X] : T0Space X := by
  refine ⟨fun x y hxy ↦ by_contra fun hne ↦ ?_⟩
  -- The complement of `{x}` is dense, so it is open, but it cannot separate `x` from `y`.
  have hdense : Dense ({x}ᶜ : Set X) := by
    refine dense_iff_inter_open.2 fun U hU ⟨z, hz⟩ ↦ ?_
    by_cases hzx : z = x
    · exact ⟨y, (inseparable_iff_forall_isOpen.1 hxy U hU).1 (hzx ▸ hz), Ne.symm hne⟩
    · exact ⟨z, hz, hzx⟩
  have hopen := SubmaximalSpace.isOpen_of_dense _ hdense
  exact (inseparable_iff_forall_isOpen.1 hxy _ hopen).2 (Ne.symm hne) rfl

omit [TopologicalSpace X] in
/-- In the cofinite topology every infinite set is dense. -/
theorem dense_of_infinite_cofinite {s : Set (CofiniteTopology X)} (hs : s.Infinite) : Dense s := by
  refine dense_iff_inter_open.2 fun U hU hne ↦ ?_
  have hfin : Uᶜ.Finite := CofiniteTopology.isOpen_iff.1 hU hne
  obtain ⟨x, hxs, hx⟩ := (hs.sdiff hfin).nonempty
  exact ⟨x, not_not.1 hx, hxs⟩

/-- The cofinite topology on an infinite type is resolvable. -/
instance resolvableSpace_cofinite [Infinite X] : ResolvableSpace (CofiniteTopology X) := by
  have : Infinite (CofiniteTopology X) := Infinite.of_injective _ CofiniteTopology.of.injective
  -- An infinite type is in bijection with two disjoint copies of itself.
  obtain ⟨e⟩ : Nonempty (CofiniteTopology X ⊕ CofiniteTopology X ≃ CofiniteTopology X) :=
    Cardinal.eq.1 (by simp)
  refine ⟨range (e ∘ Sum.inl), dense_of_infinite_cofinite
    (infinite_range_of_injective (e.injective.comp Sum.inl_injective)), ?_⟩
  refine (dense_of_infinite_cofinite
    (infinite_range_of_injective (e.injective.comp Sum.inr_injective))).mono ?_
  rintro _ ⟨y, rfl⟩ ⟨x, hx⟩
  exact Sum.inl_ne_inr (e.injective hx)

end TopologicalAlgebra
