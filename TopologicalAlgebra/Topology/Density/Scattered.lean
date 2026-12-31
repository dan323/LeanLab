/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Anti.Property

/-!
# Scattered spaces

A space is *scattered* if it is anti-perfect: it has no nonempty subspace without isolated points.

## Main results

* `inSpectrum_perfectSpace_iff`: only the empty type is in the spectrum of perfectness.
* `scatteredSpace_iff`: a space is scattered iff every nonempty subset has an isolated point.
* Discrete spaces are scattered, and scattered spaces are T₀.
-/

open Set Topology Filter

namespace TopologicalAlgebra

universe u

variable {X : Type u} [TopologicalSpace X]

/-- A space is scattered if it is anti-`P` for `P` perfectness. -/
def ScatteredSpace (X : Type u) [TopologicalSpace X] : Prop :=
  Anti (fun Y [TopologicalSpace Y] ↦ PerfectSpace Y) X

/-- A space is perfect if and only if no point is isolated. -/
theorem perfectSpace_iff_forall_not_isOpen : PerfectSpace X ↔ ∀ x : X, ¬ IsOpen ({x} : Set X) := by
  rw [perfectSpace_def, preperfect_iff_nhds]
  constructor
  · intro h x hx
    obtain ⟨y, ⟨hy, -⟩, hne⟩ := h x (mem_univ x) {x} (hx.mem_nhds rfl)
    exact hne hy
  · intro h x _ U hU
    by_contra! hc
    obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
    have : V = {x} := Subset.antisymm (fun y hy ↦ hc y ⟨hVU hy, mem_univ y⟩)
      (singleton_subset_iff.2 hxV)
    exact h x (this ▸ hV)

/-- A subspace is perfect if and only if none of its points is isolated in it. -/
theorem perfectSpace_subtype_iff {s : Set X} :
    PerfectSpace s ↔ ∀ x ∈ s, ∀ U : Set X, IsOpen U → U ∩ s ≠ {x} := by
  rw [perfectSpace_iff_forall_not_isOpen]
  constructor
  · intro h x hx U hU hUs
    refine h ⟨x, hx⟩ (isOpen_induced_iff.2 ⟨U, hU, ?_⟩)
    ext ⟨y, hy⟩
    rw [mem_preimage, mem_singleton_iff, Subtype.mk_eq_mk]
    exact ⟨fun hyU ↦ (Set.ext_iff.1 hUs y).1 ⟨hyU, hy⟩,
      fun e ↦ ((Set.ext_iff.1 hUs y).2 e).1⟩
  · rintro h ⟨x, hx⟩ ho
    obtain ⟨U, hU, hUx⟩ := isOpen_induced_iff.1 ho
    refine h x hx U hU (Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.2 ?_))
    · have : (⟨y, hy.2⟩ : s) ∈ ((↑) ⁻¹' U : Set s) := hy.1
      rw [hUx] at this
      exact congrArg Subtype.val this
    · have : (⟨x, hx⟩ : s) ∈ ((↑) ⁻¹' U : Set s) := hUx ▸ rfl
      exact ⟨this, hx⟩

theorem isHomeoInvariant_perfectSpace :
    IsHomeoInvariant.{u} fun Y [TopologicalSpace Y] ↦ PerfectSpace Y := by
  intro X Y _ _ e _
  refine perfectSpace_iff_forall_not_isOpen.2 fun y hy ↦
    perfectSpace_iff_forall_not_isOpen.1 ‹PerfectSpace X› (e.symm y) ?_
  have : e ⁻¹' {y} = {e.symm y} := by
    ext x
    exact e.toEquiv.eq_symm_apply.symm
  exact this ▸ hy.preimage e.continuous

omit [TopologicalSpace X] in
/-- Every topology on `X` is perfect if and only if `X` is empty. -/
theorem inSpectrum_perfectSpace_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ PerfectSpace Y) X ↔ IsEmpty X := by
  constructor
  · intro h
    -- No point of a discrete space may exist.
    let _ : TopologicalSpace X := ⊥
    have : DiscreteTopology X := ⟨rfl⟩
    exact ⟨fun x ↦ perfectSpace_iff_forall_not_isOpen.1 (h ⊥) x (isOpen_discrete _)⟩
  · intro _ t
    exact perfectSpace_iff_forall_not_isOpen.2 fun x ↦ isEmptyElim x

/-- A space is scattered if and only if every nonempty subset has an isolated point. -/
theorem scatteredSpace_iff :
    ScatteredSpace X ↔
      ∀ s : Set X, s.Nonempty → ∃ x ∈ s, ∃ U : Set X, IsOpen U ∧ U ∩ s = {x} := by
  constructor
  · intro h s hs
    by_contra! hc
    have := inSpectrum_perfectSpace_iff.1 (h s (perfectSpace_subtype_iff.2 hc))
    exact this.false ⟨_, hs.some_mem⟩
  · intro h s hs
    refine inSpectrum_perfectSpace_iff.2 ⟨fun a ↦ ?_⟩
    obtain ⟨x, hx, U, hU, hUs⟩ := h s ⟨a, a.property⟩
    exact perfectSpace_subtype_iff.1 hs x hx U hU hUs

/-- Discrete spaces are scattered. -/
theorem scatteredSpace_of_discreteTopology [DiscreteTopology X] : ScatteredSpace X :=
  scatteredSpace_iff.2 fun _ ⟨x, hx⟩ ↦
    ⟨x, hx, {x}, isOpen_discrete _, inter_eq_left.2 (singleton_subset_iff.2 hx)⟩

/-- Scattered spaces are T₀. -/
theorem ScatteredSpace.t0Space (h : ScatteredSpace X) : T0Space X := by
  refine ⟨fun x y hxy ↦ ?_⟩
  -- One of the two points is isolated in `{x, y}`.
  obtain ⟨z, hz, U, hU, hUs⟩ := scatteredSpace_iff.1 h {x, y} (insert_nonempty _ _)
  have hzU : z ∈ U := ((Set.ext_iff.1 hUs z).2 rfl).1
  have hmem := inseparable_iff_forall_isOpen.1 hxy U hU
  have hx : x ∈ U := by
    rcases hz with rfl | rfl
    exacts [hzU, hmem.2 hzU]
  have h1 : x = z := (Set.ext_iff.1 hUs x).1 ⟨hx, mem_insert _ _⟩
  have h2 : y = z := (Set.ext_iff.1 hUs y).1 ⟨hmem.1 hx, mem_insert_of_mem _ rfl⟩
  exact h1.trans h2.symm

end TopologicalAlgebra
