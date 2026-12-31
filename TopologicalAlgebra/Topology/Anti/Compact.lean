/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Anti.Property

/-!
# Anti-compact spaces

A space is *anti-compact* if it is anti-`P` for `P` compactness. Since the spectrum of compactness
consists of the finite types, this means that its only compact sets are the finite ones.

## Main definitions

* `AntiCompactSpace X`: every compact subspace of `X` is in the spectrum of compactness.

## Main results

* `antiCompactSpace_iff`: anti-compact means that compact sets are finite.
* Discrete spaces are anti-compact. For a non-discrete example see `CocountableTopology`.
-/

open Set

namespace TopologicalAlgebra

universe u

variable {X : Type u}

/-- A space is anti-compact if it is anti-`P` for `P` compactness. -/
def AntiCompactSpace (X : Type u) [TopologicalSpace X] : Prop :=
  Anti (fun Y [TopologicalSpace Y] ↦ CompactSpace Y) X

section

variable [TopologicalSpace X]

/-- A space is anti-compact if and only if its compact sets are finite. -/
theorem antiCompactSpace_iff : AntiCompactSpace X ↔ ∀ s : Set X, IsCompact s → s.Finite := by
  refine forall_congr' fun s ↦ ?_
  rw [isCompact_iff_compactSpace, inSpectrum_compactSpace_iff, finite_coe_iff]

theorem AntiCompactSpace.finite_of_isCompact (h : AntiCompactSpace X) {s : Set X}
    (hs : IsCompact s) : s.Finite :=
  antiCompactSpace_iff.1 h s hs

/-- A compact anti-compact space is finite. -/
theorem AntiCompactSpace.finite [CompactSpace X] (h : AntiCompactSpace X) : Finite X :=
  finite_univ_iff.1 (h.finite_of_isCompact isCompact_univ)

/-- Subspaces of anti-compact spaces are anti-compact. -/
theorem AntiCompactSpace.subtype (h : AntiCompactSpace X) (s : Set X) : AntiCompactSpace s :=
  isHereditary_anti isHomeoInvariant_compactSpace X s h

/-- Anti-compactness is a topological property. -/
theorem AntiCompactSpace.of_homeomorph {Y : Type u} [TopologicalSpace Y] (e : X ≃ₜ Y)
    (h : AntiCompactSpace X) : AntiCompactSpace Y :=
  isHomeoInvariant_anti isHomeoInvariant_compactSpace X Y e h

/-- Discrete spaces are anti-compact. -/
theorem antiCompactSpace_of_discreteTopology [DiscreteTopology X] : AntiCompactSpace X :=
  antiCompactSpace_iff.2 fun _ hs ↦ hs.finite_of_discrete

end

end TopologicalAlgebra
