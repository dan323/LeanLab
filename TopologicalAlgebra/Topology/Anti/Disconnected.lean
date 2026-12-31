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
* The anti-perfectly normal spaces are the T₀ spaces in which any two points are comparable in the
  specialization order.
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

/-- A space is anti-perfectly normal iff it is T₀ and specialization compares any two points. -/
theorem anti_perfectlyNormalSpace_iff [TopologicalSpace X] :
    Anti (fun Y [TopologicalSpace Y] ↦ PerfectlyNormalSpace Y) X ↔
      T0Space X ∧ ∀ x y : X, x ⤳ y ∨ y ⤳ x := by
  constructor
  · intro h
    -- A two-point subspace which is indiscrete or discrete is perfectly normal.
    have pair : ∀ x y : X, x ≠ y →
        ¬ PerfectlyNormalSpace ({x, y} : Set X) := fun x y hxy hpn ↦ by
      have := inSpectrum_perfectlyNormalSpace_iff.1 (h _ hpn)
      exact hxy ((Set.subsingleton_coe _).1 this (mem_insert _ _) (mem_insert_of_mem _ rfl))
    refine ⟨⟨fun x y hxy ↦ by_contra fun hne ↦ pair x y hne ?_⟩, fun x y ↦ ?_⟩
    · have hall : ∀ a b : ({x, y} : Set X), Inseparable a b := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        rw [subtype_inseparable_iff]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        exacts [Inseparable.refl _, hxy, hxy.symm, Inseparable.refl _]
      -- In an indiscrete space every closed set is empty or everything.
      have hclosed : ∀ C : Set ({x, y} : Set X), IsClosed C → C = ∅ ∨ C = univ := by
        intro C hC
        rcases C.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
        · exact Or.inl rfl
        exact Or.inr (eq_univ_of_forall fun d ↦ (hall c d).specializes.mem_closed hC hc)
      have : NormalSpace ({x, y} : Set X) := by
        refine ⟨fun C D hC hD hCD ↦ ?_⟩
        rcases hclosed C hC with rfl | rfl
        · exact ⟨∅, univ, isOpen_empty, isOpen_univ, Subset.rfl, subset_univ _, empty_disjoint _⟩
        rw [univ_disjoint] at hCD
        subst hCD
        exact ⟨univ, ∅, isOpen_univ, isOpen_empty, Subset.rfl, Subset.rfl, disjoint_empty _⟩
      refine { closed_gdelta := fun C hC ↦ ?_ }
      rcases hclosed C hC with rfl | rfl
      exacts [isOpen_empty.isGδ, isOpen_univ.isGδ]
    · by_cases hxy : x = y
      · exact Or.inl (hxy ▸ specializes_refl x)
      by_contra hc
      rw [not_or] at hc
      refine pair x y hxy ?_
      -- Neither point specializes to the other, so the subspace is T₁, hence discrete.
      have : T1Space ({x, y} : Set X) := by
        refine t1Space_iff_specializes_imp_eq.2 fun a b hab ↦ ?_
        rw [subtype_specializes_iff] at hab
        obtain ⟨a, ha⟩ := a
        obtain ⟨b, hb⟩ := b
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        exacts [rfl, (hc.1 hab).elim, (hc.2 hab).elim, rfl]
      have : DiscreteTopology ({x, y} : Set X) := inferInstance
      exact { closed_gdelta := fun C _ ↦ (isOpen_discrete C).isGδ }
  · rintro ⟨_, hcomp⟩ s hs
    refine inSpectrum_perfectlyNormalSpace_iff.2 ⟨fun a b ↦ by_contra fun hab ↦ ?_⟩
    -- The closure of the more special point is a Gδ set, so it contains the other point too.
    have key : ∀ a b : s, a ≠ b → (a : X) ⤳ b → False := by
      intro a b hab h
      have hsp : a ⤳ b := (subtype_specializes_iff a b).2 h
      obtain ⟨T, hTo, -, hT⟩ := PerfectlyNormalSpace.closed_gdelta
        (isClosed_closure (s := ({b} : Set s)))
      have ha : a ∈ closure ({b} : Set s) := by
        rw [hT]
        refine mem_sInter.2 fun U hU ↦ hsp.mem_open (hTo U hU) ?_
        exact mem_sInter.1 (hT ▸ subset_closure rfl : b ∈ ⋂₀ T) U hU
      exact hab (hsp.antisymm (specializes_iff_mem_closure.2 ha)).eq
    rcases hcomp a b with h | h
    exacts [key a b hab h, key b a (Ne.symm hab) h]

end TopologicalAlgebra
