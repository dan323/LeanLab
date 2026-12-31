/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import Mathlib

/-!
# Spectra and anti-properties of topological spaces

The *spectrum* of a topological property `P` is the class of types on which every topology has `P`:
for these, `P` carries no topological information. A space is *anti-`P`* if the only subspaces
with `P` are those whose underlying type is in the spectrum of `P`.

## Main definitions

* `SpaceProperty`: a property of topological spaces.
* `InSpectrum P X`: every topology on `X` has `P`.
* `Anti P`: the anti-property of `P`.

## Main results

* `inSpectrum_congr`: the spectrum only depends on the cardinality.
* `isHereditary_anti`: anti-properties are hereditary.
* `anti_anti_of_isHereditary`: a space with a hereditary property `P` is anti-anti-`P`.
* `inSpectrum_compactSpace_iff`: the spectrum of compactness consists of the finite types.
-/

namespace TopologicalAlgebra

universe u

/-- A property of topological spaces. -/
abbrev SpaceProperty : Type (u + 1) := ∀ (X : Type u) [TopologicalSpace X], Prop

variable {P Q : SpaceProperty.{u}} {X Y : Type u}

/-- A property is topological if it is preserved by homeomorphisms. -/
def IsHomeoInvariant (P : SpaceProperty.{u}) : Prop :=
  ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y], (X ≃ₜ Y) → P X → P Y

/-- A property is hereditary if every subspace of a space with the property has it. -/
def IsHereditary (P : SpaceProperty.{u}) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (s : Set X), P X → P s

/-- `X` is in the spectrum of `P` if every topology on `X` has `P`. -/
def InSpectrum (P : SpaceProperty.{u}) (X : Type u) : Prop := ∀ t : TopologicalSpace X, @P X t

/-- A space is anti-`P` if every subspace with `P` is in the spectrum of `P`. -/
def Anti (P : SpaceProperty.{u}) : SpaceProperty.{u} :=
  fun X _ ↦ ∀ s : Set X, P s → InSpectrum P s

/-! ### Spectra -/

theorem InSpectrum.of_equiv (hP : IsHomeoInvariant P) (e : X ≃ Y) (h : InSpectrum P X) :
    InSpectrum P Y := by
  intro t
  let tX : TopologicalSpace X := t.induced e
  exact hP X Y (e.toHomeomorphOfIsInducing ⟨rfl⟩) (h tX)

/-- Types with the same cardinality lie in the same spectra. -/
theorem inSpectrum_congr (hP : IsHomeoInvariant P) (e : X ≃ Y) :
    InSpectrum P X ↔ InSpectrum P Y :=
  ⟨InSpectrum.of_equiv hP e, InSpectrum.of_equiv hP e.symm⟩

/-- A weaker property has a larger spectrum. -/
theorem InSpectrum.mono (hPQ : ∀ (X : Type u) [TopologicalSpace X], P X → Q X)
    (h : InSpectrum P X) : InSpectrum Q X :=
  fun t ↦ @hPQ X t (h t)

/-! ### Anti-properties -/

/-- Being anti-`P` is a topological property. -/
theorem isHomeoInvariant_anti (hP : IsHomeoInvariant P) : IsHomeoInvariant (Anti P) := by
  intro X Y _ _ e hX s hs
  -- `s` is homeomorphic to its preimage in `X`.
  let f : e.symm '' s ≃ₜ s := (e.symm.image s).symm
  exact (hX _ (hP _ _ f.symm hs)).of_equiv hP f.toEquiv

/-- Anti-properties are hereditary. -/
theorem isHereditary_anti (hP : IsHomeoInvariant P) : IsHereditary (Anti P) := by
  intro X _ s hX t ht
  -- A subspace `t` of the subspace `s` is homeomorphic to a subspace of `X`.
  let f : t ≃ₜ Subtype.val '' t := Topology.IsEmbedding.subtypeVal.homeomorphImage t
  exact (hX _ (hP _ _ f ht)).of_equiv hP f.symm.toEquiv

/-- If `Q` is hereditary, and `P` and `Q` together only hold in the spectrum of `P`, then every
space with `Q` is anti-`P`. -/
theorem anti_of_isHereditary (hQ : IsHereditary Q)
    (h : ∀ (X : Type u) [TopologicalSpace X], P X → Q X → InSpectrum P X)
    [TopologicalSpace X] (hX : Q X) : Anti P X :=
  fun s hs ↦ h s hs (hQ X s hX)

/-- If `P` implies `Q` and both have the same spectrum, then anti-`Q` implies anti-`P`. -/
theorem Anti.of_imp (hPQ : ∀ (X : Type u) [TopologicalSpace X], P X → Q X)
    (hspec : ∀ X : Type u, InSpectrum Q X → InSpectrum P X)
    [TopologicalSpace X] (hX : Anti Q X) : Anti P X :=
  fun s hs ↦ hspec s (hX s (hPQ s hs))

/-- A space with a hereditary property `P` is anti-anti-`P`. -/
theorem anti_anti_of_isHereditary (hP : IsHereditary P) [TopologicalSpace X] (hX : P X) :
    Anti (Anti P) X := by
  intro s hs t u hu
  -- `u` carries the topology `t`, but it is in the spectrum of `P` because of its own type.
  let _ : TopologicalSpace s := instTopologicalSpaceSubtype
  exact hs u (hP s u (hP X s hX))

/-- An anti-`P` space is anti-anti-anti-`P`. -/
theorem Anti.anti_anti (hP : IsHomeoInvariant P) [TopologicalSpace X] (hX : Anti P X) :
    Anti (Anti (Anti P)) X :=
  anti_anti_of_isHereditary (isHereditary_anti hP) hX

/-! ### The spectrum of compactness -/

theorem isHomeoInvariant_compactSpace :
    IsHomeoInvariant.{u} fun X [TopologicalSpace X] ↦ CompactSpace X :=
  fun _ _ _ _ e _ ↦ e.compactSpace

/-- Every topology on `X` is compact if and only if `X` is finite. -/
theorem inSpectrum_compactSpace_iff :
    InSpectrum (fun X [TopologicalSpace X] ↦ CompactSpace X) X ↔ Finite X := by
  constructor
  · intro h
    -- The discrete topology is compact only on finite types.
    let _ : TopologicalSpace X := ⊥
    have : DiscreteTopology X := ⟨rfl⟩
    have : CompactSpace X := h ⊥
    exact finite_of_compact_of_discrete
  · intro _ t
    exact Finite.compactSpace

end TopologicalAlgebra
