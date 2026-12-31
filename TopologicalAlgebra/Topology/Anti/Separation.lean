/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Anti.Property

/-!
# Spectra and anti-properties of separation axioms

## Main results

* `inSpectrum_iff_subsingleton`: a property between "subsingleton" and T₀ has the types with at
  most one point as spectrum. This covers T₀, T₁, T₂, T₃ and T₄.
* `anti_t0Space_iff`: anti-T₀ spaces are the indiscrete ones.
* `anti_indiscrete_iff`: anti-indiscrete spaces are the T₀ ones.
* `anti_iff_nestedOpens`: for T₁, T₂, T₃ and T₄, the anti-property says that the open sets are
  linearly ordered by inclusion.
* `anti_nestedOpens_iff`: anti-(nested open sets) spaces are the T₁ ones.
-/

open Set Topology

namespace TopologicalAlgebra

universe u

variable {P : SpaceProperty.{u}} {X : Type u}

/-! ### Spectra -/

/-- If every space with at most one point has `P`, and `P` implies T₀, then the spectrum of `P`
consists of the types with at most one point. -/
theorem inSpectrum_iff_subsingleton
    (hsub : ∀ (Y : Type u) [TopologicalSpace Y] [Subsingleton Y], P Y)
    (ht0 : ∀ (Y : Type u) [TopologicalSpace Y], P Y → T0Space Y) :
    InSpectrum P X ↔ Subsingleton X := by
  constructor
  · intro h
    -- In the indiscrete topology no two points can be told apart.
    let _ : TopologicalSpace X := ⊤
    have : T0Space X := ht0 X (h ⊤)
    exact ⟨fun x y ↦ (inseparable_iff_forall_isOpen.2 fun U hU ↦ by
      rcases (TopologicalSpace.isOpen_top_iff U).1 hU with rfl | rfl <;> simp).eq⟩
  · intro _ t
    exact hsub X

theorem inSpectrum_t0Space_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ T0Space Y) X ↔ Subsingleton X :=
  inSpectrum_iff_subsingleton (fun _ _ _ ↦ inferInstance) (fun _ _ h ↦ h)

theorem inSpectrum_t1Space_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ T1Space Y) X ↔ Subsingleton X :=
  inSpectrum_iff_subsingleton (fun _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance)

theorem inSpectrum_t2Space_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ T2Space Y) X ↔ Subsingleton X :=
  inSpectrum_iff_subsingleton (fun _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance)

theorem inSpectrum_t3Space_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ T3Space Y) X ↔ Subsingleton X :=
  inSpectrum_iff_subsingleton (fun _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance)

theorem inSpectrum_t4Space_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ T4Space Y) X ↔ Subsingleton X :=
  inSpectrum_iff_subsingleton (fun _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance)

variable [TopologicalSpace X]

/-! ### Anti-T₀ and anti-indiscrete spaces -/

/-- A space is anti-T₀ if and only if it is indiscrete. -/
theorem anti_t0Space_iff :
    Anti (fun Y [TopologicalSpace Y] ↦ T0Space Y) X ↔ ∀ x y : X, Inseparable x y := by
  constructor
  · intro h x y
    by_contra hxy
    -- Two distinguishable points form a T₀ subspace.
    have ht0 : T0Space ({x, y} : Set X) := by
      refine ⟨fun a b hab ↦ Subtype.ext ?_⟩
      rw [subtype_inseparable_iff] at hab
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [rfl, (hxy hab).elim, (hxy hab.symm).elim, rfl]
    have := inSpectrum_t0Space_iff.1 (h _ ht0)
    exact hxy (Set.subsingleton_coe _ |>.1 this (mem_insert _ _)
      (mem_insert_of_mem _ rfl) ▸ Inseparable.refl _)
  · intro h s _
    refine inSpectrum_t0Space_iff.2 ⟨fun a b ↦ ?_⟩
    exact ((subtype_inseparable_iff _ _).2 (h a b)).eq

/-- Every topology on `X` is indiscrete if and only if `X` has at most one point. -/
theorem inSpectrum_indiscrete_iff {Y : Type u} :
    InSpectrum (fun Z [TopologicalSpace Z] ↦ ∀ x y : Z, Inseparable x y) Y ↔ Subsingleton Y := by
  constructor
  · intro h
    let _ : TopologicalSpace Y := ⊥
    have : DiscreteTopology Y := ⟨rfl⟩
    exact ⟨fun x y ↦ (h ⊥ x y).eq⟩
  · intro _ t x y
    exact Subsingleton.elim x y ▸ Inseparable.refl _

/-- A space is anti-indiscrete if and only if it is T₀. -/
theorem anti_indiscrete_iff :
    Anti (fun Y [TopologicalSpace Y] ↦ ∀ x y : Y, Inseparable x y) X ↔ T0Space X := by
  constructor
  · intro h
    refine ⟨fun x y hxy ↦ ?_⟩
    have hind : ∀ a b : ({x, y} : Set X), Inseparable a b := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      rw [subtype_inseparable_iff]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [Inseparable.refl _, hxy, hxy.symm, Inseparable.refl _]
    have := inSpectrum_indiscrete_iff.1 (h _ hind)
    exact (Set.subsingleton_coe _).1 this (mem_insert _ _) (mem_insert_of_mem _ rfl)
  · intro _ s hs
    refine inSpectrum_indiscrete_iff.2 ⟨fun a b ↦ Subtype.ext ?_⟩
    exact ((subtype_inseparable_iff _ _).1 (hs a b)).eq

/-! ### Nested open sets -/

/-- The open sets of `X` are linearly ordered by inclusion. -/
def NestedOpens (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ U V : Set X, IsOpen U → IsOpen V → U ⊆ V ∨ V ⊆ U

/-- Let `P` hold for finite discrete spaces and imply T₁, and have the types with at most one
point as spectrum. Then a space is anti-`P` if and only if its open sets are nested. -/
theorem anti_iff_nestedOpens
    (hfin : ∀ (Y : Type u) [TopologicalSpace Y] [Finite Y] [DiscreteTopology Y], P Y)
    (ht1 : ∀ (Y : Type u) [TopologicalSpace Y], P Y → T1Space Y)
    (hspec : ∀ Y : Type u, InSpectrum P Y ↔ Subsingleton Y) :
    Anti P X ↔ NestedOpens X := by
  constructor
  · intro h U V hU hV
    by_contra! hc
    obtain ⟨x, hxU, hxV⟩ := not_subset.1 hc.1
    obtain ⟨y, hyV, hyU⟩ := not_subset.1 hc.2
    have hxy : x ≠ y := fun e ↦ hyU (e ▸ hxU)
    -- `{x, y}` is a discrete subspace.
    have : T1Space ({x, y} : Set X) := by
      refine ⟨fun a ↦ ?_⟩
      have key : ∀ W : Set X, IsOpen W → (∀ b : ({x, y} : Set X), b.val ∈ W ↔ b ≠ a) →
          IsClosed ({a} : Set ({x, y} : Set X)) := by
        intro W hW hmem
        refine ⟨?_⟩
        have : ({a}ᶜ : Set ({x, y} : Set X)) = (↑) ⁻¹' W := by
          ext b
          exact (hmem b).symm
        exact this ▸ hW.preimage continuous_subtypeVal
      obtain ⟨a, rfl | rfl⟩ := a
      · refine key V hV fun ⟨b, hb⟩ ↦ ?_
        rcases hb with rfl | rfl
        · exact iff_of_false hxV fun h ↦ h rfl
        · exact iff_of_true hyV fun h ↦ hxy (congrArg Subtype.val h).symm
      · refine key U hU fun ⟨b, hb⟩ ↦ ?_
        rcases hb with rfl | rfl
        · exact iff_of_true hxU fun h ↦ hxy (congrArg Subtype.val h)
        · exact iff_of_false hyU fun h ↦ h rfl
    have := (hspec _).1 (h _ (hfin ({x, y} : Set X)))
    exact hxy ((Set.subsingleton_coe _).1 this (mem_insert _ _) (mem_insert_of_mem _ rfl))
  · intro h s hs
    have := ht1 s hs
    refine (hspec _).2 ⟨fun a b ↦ by_contra fun hab ↦ ?_⟩
    -- Each of `a` and `b` has an open neighbourhood avoiding the other one.
    obtain ⟨U, hU, hUb⟩ := isOpen_induced_iff.1 (isOpen_compl_singleton (x := b))
    obtain ⟨V, hV, hVa⟩ := isOpen_induced_iff.1 (isOpen_compl_singleton (x := a))
    have haU : a.val ∈ U := (Set.ext_iff.1 hUb a).2 hab
    have hbV : b.val ∈ V := (Set.ext_iff.1 hVa b).2 (Ne.symm hab)
    rcases h U V hU hV with hle | hle
    · exact (Set.ext_iff.1 hVa a).1 (hle haU) rfl
    · exact (Set.ext_iff.1 hUb b).1 (hle hbV) rfl

theorem anti_t1Space_iff :
    Anti (fun Y [TopologicalSpace Y] ↦ T1Space Y) X ↔ NestedOpens X :=
  anti_iff_nestedOpens (fun _ _ _ _ ↦ inferInstance) (fun _ _ h ↦ h)
    fun _ ↦ inSpectrum_t1Space_iff

theorem anti_t2Space_iff :
    Anti (fun Y [TopologicalSpace Y] ↦ T2Space Y) X ↔ NestedOpens X :=
  anti_iff_nestedOpens (fun _ _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance)
    fun _ ↦ inSpectrum_t2Space_iff

theorem anti_t3Space_iff :
    Anti (fun Y [TopologicalSpace Y] ↦ T3Space Y) X ↔ NestedOpens X :=
  anti_iff_nestedOpens (fun _ _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance)
    fun _ ↦ inSpectrum_t3Space_iff

theorem anti_t4Space_iff :
    Anti (fun Y [TopologicalSpace Y] ↦ T4Space Y) X ↔ NestedOpens X :=
  anti_iff_nestedOpens (fun _ _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance)
    fun _ ↦ inSpectrum_t4Space_iff

/-- Every topology on `X` has nested open sets if and only if `X` has at most one point. -/
theorem inSpectrum_nestedOpens_iff {Y : Type u} :
    InSpectrum NestedOpens Y ↔ Subsingleton Y := by
  constructor
  · intro h
    let _ : TopologicalSpace Y := ⊥
    have : DiscreteTopology Y := ⟨rfl⟩
    refine ⟨fun x y ↦ ?_⟩
    rcases h ⊥ {x} {y} (isOpen_discrete _) (isOpen_discrete _) with hle | hle
    · exact hle rfl
    · exact (hle rfl).symm
  · intro _ t U V _ _
    rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact Or.inl (empty_subset _)
    · exact Or.inr fun y _ ↦ Subsingleton.elim x y ▸ hx

/-- A space is anti-(nested open sets) if and only if it is T₁. -/
theorem anti_nestedOpens_iff : Anti NestedOpens X ↔ T1Space X := by
  constructor
  · intro h
    refine t1Space_iff_specializes_imp_eq.2 fun x y hxy ↦ ?_
    -- If every neighbourhood of `y` contains `x`, the open sets of `{x, y}` are nested.
    have hnest : NestedOpens ({x, y} : Set X) := by
      intro U V hU hV
      have key : ∀ W : Set ({x, y} : Set X), IsOpen W →
          (⟨y, mem_insert_of_mem _ rfl⟩ : ({x, y} : Set X)) ∈ W → W = univ := by
        intro W hW hyW
        have hxW : (⟨x, mem_insert _ _⟩ : ({x, y} : Set X)) ∈ W :=
          ((subtype_specializes_iff _ _).2 hxy).mem_open hW hyW
        refine eq_univ_of_forall fun ⟨z, hz⟩ ↦ ?_
        rcases hz with rfl | rfl
        exacts [hxW, hyW]
      by_cases hyU : (⟨y, mem_insert_of_mem _ rfl⟩ : ({x, y} : Set X)) ∈ U
      · exact Or.inr ((key U hU hyU).symm ▸ subset_univ _)
      by_cases hyV : (⟨y, mem_insert_of_mem _ rfl⟩ : ({x, y} : Set X)) ∈ V
      · exact Or.inl ((key V hV hyV).symm ▸ subset_univ _)
      -- Otherwise both sets are contained in `{x}`.
      have only : ∀ W : Set ({x, y} : Set X),
          (⟨y, mem_insert_of_mem _ rfl⟩ : ({x, y} : Set X)) ∉ W → ∀ a ∈ W, a.val = x := by
        rintro W hyW ⟨a, rfl | rfl⟩ haW
        exacts [rfl, (hyW haW).elim]
      rcases U.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · exact Or.inl (empty_subset _)
      refine Or.inr fun b hb ↦ ?_
      have : a = b := Subtype.ext ((only U hyU a ha).trans (only V hyV b hb).symm)
      exact this ▸ ha
    have := inSpectrum_nestedOpens_iff.1 (h _ hnest)
    exact (Set.subsingleton_coe _).1 this (mem_insert _ _) (mem_insert_of_mem _ rfl)
  · intro _ s hs
    refine inSpectrum_nestedOpens_iff.2 ⟨fun a b ↦ by_contra fun hab ↦ ?_⟩
    rcases hs {b}ᶜ {a}ᶜ isOpen_compl_singleton isOpen_compl_singleton with hle | hle
    · exact hle (show a ∈ ({b}ᶜ : Set s) from hab) rfl
    · exact hle (show b ∈ ({a}ᶜ : Set s) from Ne.symm hab) rfl

end TopologicalAlgebra
