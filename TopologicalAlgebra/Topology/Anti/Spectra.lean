/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Anti.Normal
import TopologicalAlgebra.Topology.Anti.Separation
import TopologicalAlgebra.Topology.Density.Resolvable
import TopologicalAlgebra.Topology.Local.Property

/-!
# More spectra

## Main results

* Submaximal and scattered spaces have the types with at most one point as spectrum.
* So do regular and completely regular spaces.
* The spectrum of local finiteness consists of the finite types.
-/

open Set Topology

namespace TopologicalAlgebra

universe u

variable {X : Type u}

theorem inSpectrum_submaximalSpace_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ SubmaximalSpace Y) X ↔ Subsingleton X := by
  refine inSpectrum_iff_subsingleton (fun Y _ _ ↦ ⟨fun s _ ↦ ?_⟩) (by intro Y _ _; infer_instance)
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact isOpen_empty
  · have : s = univ := eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
    exact this ▸ isOpen_univ

theorem inSpectrum_scatteredSpace_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ ScatteredSpace Y) X ↔ Subsingleton X := by
  refine inSpectrum_iff_subsingleton (fun Y _ _ ↦ ?_) (fun _ _ h ↦ h.t0Space)
  exact scatteredSpace_of_discreteTopology

/-- Every topology on `X` is regular if and only if `X` has at most one point. -/
theorem inSpectrum_regularSpace_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ RegularSpace Y) X ↔ Subsingleton X := by
  constructor
  · intro h
    refine ⟨fun a b ↦ by_contra fun hab ↦ ?_⟩
    -- In the particular point topology at `a`, the closed set `{a}ᶜ` cannot be separated from `a`.
    let _ := particularPoint a
    have : RegularSpace X := h _
    have hclosed : IsClosed ({a}ᶜ : Set X) :=
      isOpen_compl_iff.1 ((compl_compl ({a} : Set X)).symm ▸ fun _ ↦ rfl)
    obtain ⟨U, V, hU, hV, haU, hsV, hUV⟩ :=
      SeparatedNhds.of_isCompact_isClosed (isCompact_singleton (x := a)) hclosed
        (disjoint_compl_right)
    exact disjoint_left.1 hUV (haU rfl) (hV ⟨b, hsV (Ne.symm hab)⟩)
  · intro _ t
    refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun x s hs ↦
      ⟨univ, Filter.univ_mem, isClosed_univ, fun y _ ↦ ?_⟩
    exact Subsingleton.elim x y ▸ mem_of_mem_nhds hs

theorem inSpectrum_completelyRegularSpace_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ CompletelyRegularSpace Y) X ↔ Subsingleton X := by
  constructor
  · intro h
    exact inSpectrum_regularSpace_iff.1 (h.mono (by intro Y _ _; infer_instance))
  · intro _ t
    refine ⟨fun x K _ hx ↦ ⟨fun _ ↦ 0, continuous_const, rfl, fun y hy ↦ ?_⟩⟩
    exact (hx (Subsingleton.elim y x ▸ hy)).elim

/-- Every topology on `X` is locally finite if and only if `X` is finite. -/
theorem inSpectrum_locally_finite_iff :
    InSpectrum (Locally fun Y [TopologicalSpace Y] ↦ Finite Y) X ↔ Finite X := by
  constructor
  · intro h
    rcases isEmpty_or_nonempty X with _ | ⟨⟨x⟩⟩
    · infer_instance
    -- In the indiscrete topology the only neighbourhood of a point is the whole space.
    let _ : TopologicalSpace X := ⊤
    obtain ⟨s, hs, -, hfin⟩ := h ⊤ x univ Filter.univ_mem
    have : s = univ := by
      rw [nhds_top, Filter.mem_top] at hs
      exact hs
    subst this
    exact finite_univ_iff.1 (finite_coe_iff.1 hfin)
  · intro _ t x U hU
    exact ⟨U, hU, Subset.rfl, inferInstance⟩

end TopologicalAlgebra
