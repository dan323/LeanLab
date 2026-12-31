/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Anti.Normal
import TopologicalAlgebra.Topology.Anti.Separation
import TopologicalAlgebra.Topology.Examples.SetTopologies

/-!
# Spectra of disconnectedness and perfect normality

## Main results

* Extremally disconnected spaces have the types with at most two points as spectrum.
* Totally separated and perfectly normal spaces have the types with at most one point.
* The anti-totally separated spaces are those whose open sets are nested.
-/

open Set Topology

namespace TopologicalAlgebra

universe u

variable {X : Type u}

/-- Every topology on `X` is extremally disconnected iff `X` has at most two points. -/
theorem inSpectrum_extremallyDisconnected_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ ExtremallyDisconnected Y) X ↔
      ∀ x y z : X, x = y ∨ x = z ∨ y = z := by
  constructor
  · intro h a b c
    by_contra! hne
    obtain ⟨hab, hac, hbc⟩ := hne
    -- With `c` excluded, the closure of the open set `{a}` is `{a, c}`, which is not open.
    let _ := excludedSet ({c} : Set X)
    have : ExtremallyDisconnected X := h _
    have hopen : IsOpen ({a} : Set X) := fun ⟨x, hxa, hxc⟩ ↦ (hac (hxa.symm.trans hxc)).elim
    have hcl := ExtremallyDisconnected.open_closure _ hopen
    rw [closure_excludedSet _ (singleton_nonempty a)] at hcl
    have huniv : ({a} ∪ {c} : Set X) = univ := hcl ⟨c, Or.inr rfl, rfl⟩
    rcases (huniv ▸ mem_univ b : b ∈ ({a} ∪ {c} : Set X)) with hb | hb
    exacts [hab hb.symm, hbc hb]
  · intro h t
    refine ⟨fun U hU ↦ ?_⟩
    by_cases hcl : closure U ⊆ U
    · rwa [hcl.antisymm subset_closure]
    obtain ⟨z, hz, hzU⟩ := not_subset.1 hcl
    obtain ⟨x, hx⟩ : U.Nonempty := closure_nonempty_iff.1 ⟨z, hz⟩
    have huniv : closure U = univ := eq_univ_of_forall fun w ↦ by
      rcases h x z w with e | e | e
      · exact (hzU (e ▸ hx)).elim
      · exact e ▸ subset_closure hx
      · exact e ▸ hz
    exact huniv ▸ isOpen_univ

theorem inSpectrum_totallySeparatedSpace_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ TotallySeparatedSpace Y) X ↔ Subsingleton X :=
  inSpectrum_iff_subsingleton (fun _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance)

theorem anti_totallySeparatedSpace_iff [TopologicalSpace X] :
    Anti (fun Y [TopologicalSpace Y] ↦ TotallySeparatedSpace Y) X ↔ NestedOpens X :=
  anti_iff_nestedOpens (fun _ _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance)
    fun _ ↦ inSpectrum_totallySeparatedSpace_iff

/-- Every topology on `X` is perfectly normal iff `X` has at most one point. -/
theorem inSpectrum_perfectlyNormalSpace_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ PerfectlyNormalSpace Y) X ↔ Subsingleton X := by
  constructor
  · intro h
    refine ⟨fun a b ↦ by_contra fun hab ↦ ?_⟩
    -- In the particular point topology at `a`, the closed set `{a}ᶜ` is not a Gδ.
    let _ := particularPoint a
    have : PerfectlyNormalSpace X := h _
    have hclosed : IsClosed ({a}ᶜ : Set X) :=
      isOpen_compl_iff.1 ((compl_compl ({a} : Set X)).symm ▸ fun _ ↦ rfl)
    obtain ⟨T, hTo, -, hT⟩ := PerfectlyNormalSpace.closed_gdelta hclosed
    have haT : a ∈ ⋂₀ T := mem_sInter.2 fun U hU ↦
      hTo U hU ⟨b, mem_sInter.1 (hT ▸ Ne.symm hab : b ∈ ⋂₀ T) U hU⟩
    exact (hT.symm ▸ haT : a ∈ ({a}ᶜ : Set X)) rfl
  · intro _ t
    have hopen : ∀ s : Set X, IsOpen s := fun s ↦ by
      rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact isOpen_empty
      · have : s = univ := eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
        exact this ▸ isOpen_univ
    have : DiscreteTopology X := discreteTopology_iff_forall_isOpen.2 hopen
    exact { closed_gdelta := fun s _ ↦ (hopen s).isGδ }

end TopologicalAlgebra
