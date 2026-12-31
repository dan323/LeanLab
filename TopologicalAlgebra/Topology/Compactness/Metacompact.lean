/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Anti.Compact
import TopologicalAlgebra.Topology.Examples.SetTopologies

/-!
# Metacompact spaces

A space is *metacompact* if every open cover has a point-finite open refinement.

## Main results

* Paracompact spaces, and hence compact ones, are metacompact.
* Closed subspaces of metacompact spaces are metacompact.
* Metacompactness and paracompactness both have the finite types as spectrum.
* Anti-metacompact and anti-paracompact spaces are anti-compact.
-/

open Set Topology

namespace TopologicalAlgebra

universe u

/-- A space is metacompact if every open cover has a point-finite open refinement. -/
class MetacompactSpace (X : Type u) [TopologicalSpace X] : Prop where
  exists_pointFinite_refinement : ∀ (α : Type u) (U : α → Set X), (∀ a, IsOpen (U a)) →
    ⋃ a, U a = univ → ∃ (β : Type u) (V : β → Set X), (∀ b, IsOpen (V b)) ∧ ⋃ b, V b = univ ∧
      (∀ x, {b | x ∈ V b}.Finite) ∧ ∀ b, ∃ a, V b ⊆ U a

variable {X : Type u}

section

variable [TopologicalSpace X]

instance (priority := 100) [ParacompactSpace X] : MetacompactSpace X := by
  refine ⟨fun α U hU hcover ↦ ?_⟩
  obtain ⟨β, V, hV, hVc, hlf, hsub⟩ := ParacompactSpace.locallyFinite_refinement α U hU hcover
  exact ⟨β, V, hV, hVc, fun x ↦ hlf.point_finite x, hsub⟩

theorem MetacompactSpace.of_isClosed [MetacompactSpace X] {s : Set X} (hs : IsClosed s) :
    MetacompactSpace s := by
  refine ⟨fun α U hU hcover ↦ ?_⟩
  choose W hW hWU using fun a ↦ isOpen_induced_iff.1 (hU a)
  -- Add the complement of `s` to the cover.
  let W' : Option α → Set X := fun o ↦ o.elim sᶜ W
  have hW' : ∀ o, IsOpen (W' o) := fun o ↦ by
    cases o
    exacts [hs.isOpen_compl, hW _]
  have hcover' : ⋃ o, W' o = univ := eq_univ_of_forall fun x ↦ by
    by_cases hx : x ∈ s
    · obtain ⟨a, ha⟩ := mem_iUnion.1 (hcover ▸ mem_univ (⟨x, hx⟩ : s))
      exact mem_iUnion.2 ⟨some a, show x ∈ W a from (hWU a ▸ ha : (⟨x, hx⟩ : s) ∈ (↑) ⁻¹' W a)⟩
    · exact mem_iUnion.2 ⟨none, hx⟩
  obtain ⟨β, V, hV, hVc, hfin, hsub⟩ :=
    MetacompactSpace.exists_pointFinite_refinement _ W' hW' hcover'
  -- Keep the members which meet `s`, traced on `s`.
  refine ⟨{b : β // (V b ∩ s).Nonempty}, fun b ↦ (↑) ⁻¹' V b.val,
    fun b ↦ (hV _).preimage continuous_subtypeVal, eq_univ_of_forall fun x ↦ ?_,
    fun x ↦ (hfin x.val).preimage Subtype.val_injective.injOn, fun b ↦ ?_⟩
  · obtain ⟨b, hb⟩ := mem_iUnion.1 (hVc ▸ mem_univ x.val)
    exact mem_iUnion.2 ⟨⟨b, x.val, hb, x.property⟩, hb⟩
  obtain ⟨o, ho⟩ := hsub b.val
  cases o with
  | none =>
    obtain ⟨y, hyV, hys⟩ := b.property
    exact (ho hyV hys).elim
  | some a =>
    refine ⟨a, fun y hy ↦ ?_⟩
    rw [← hWU a]
    exact ho hy

end

/-- An infinite particular point space is not metacompact. -/
private theorem finite_of_metacompactSpace_includedSet (a : X)
    (h : @MetacompactSpace X (includedSet {a})) : Finite X := by
  let _ := includedSet ({a} : Set X)
  -- Refine the cover by the sets `{a, x}`.
  obtain ⟨β, V, hV, hVc, hfin, hsub⟩ := h.exists_pointFinite_refinement X (fun x ↦ {x, a})
    (fun x _ ↦ singleton_subset_iff.2 (mem_insert_of_mem _ rfl))
    (eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨x, mem_insert _ _⟩)
  -- Every nonempty member contains `a`, so there are finitely many of them.
  have hcover : (univ : Set X) ⊆ ⋃ b ∈ {b | a ∈ V b}, V b := fun x _ ↦ by
    obtain ⟨b, hb⟩ := mem_iUnion.1 (hVc ▸ mem_univ x)
    exact mem_iUnion₂.2 ⟨b, hV b ⟨x, hb⟩ rfl, hb⟩
  have hsmall : ∀ b, (V b).Finite := fun b ↦ by
    obtain ⟨x, hx⟩ := hsub b
    exact (toFinite ({x, a} : Set X)).subset hx
  exact finite_univ_iff.1 (((hfin a).biUnion fun b _ ↦ hsmall b).subset hcover)

/-- Every topology on `X` is metacompact iff `X` is finite. -/
theorem inSpectrum_metacompactSpace_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ MetacompactSpace Y) X ↔ Finite X := by
  constructor
  · intro h
    rcases isEmpty_or_nonempty X with _ | ⟨⟨a⟩⟩
    · infer_instance
    exact finite_of_metacompactSpace_includedSet a (h _)
  · intro _ t
    infer_instance

/-- Every topology on `X` is paracompact iff `X` is finite. -/
theorem inSpectrum_paracompactSpace_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ ParacompactSpace Y) X ↔ Finite X := by
  constructor
  · intro h
    exact inSpectrum_metacompactSpace_iff.1 (h.mono (by intro Y _ _; infer_instance))
  · intro _ t
    infer_instance

/-- Anti-metacompact spaces are anti-compact. -/
theorem antiCompactSpace_of_anti_metacompactSpace [TopologicalSpace X]
    (h : Anti (fun Y [TopologicalSpace Y] ↦ MetacompactSpace Y) X) : AntiCompactSpace X :=
  antiCompactSpace_iff.2 fun s hs ↦ by
    have := isCompact_iff_compactSpace.1 hs
    exact finite_coe_iff.1 (inSpectrum_metacompactSpace_iff.1 (h s inferInstance))

/-- Anti-paracompact spaces are anti-compact. -/
theorem antiCompactSpace_of_anti_paracompactSpace [TopologicalSpace X]
    (h : Anti (fun Y [TopologicalSpace Y] ↦ ParacompactSpace Y) X) : AntiCompactSpace X :=
  antiCompactSpace_iff.2 fun s hs ↦ by
    have := isCompact_iff_compactSpace.1 hs
    exact finite_coe_iff.1 (inSpectrum_paracompactSpace_iff.1 (h s inferInstance))

end TopologicalAlgebra
