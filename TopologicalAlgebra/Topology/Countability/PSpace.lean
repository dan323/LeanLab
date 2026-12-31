/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Anti.Compact
import TopologicalAlgebra.Topology.Examples.Cocardinal
import Mathlib.Topology.Bases

/-!
# P-spaces

A space is a *P-space* if every countable intersection of open sets is open.

## Main results

* Discrete spaces are P-spaces, and subspaces and quotients of P-spaces are P-spaces.
* In a T₁ P-space countable sets are closed, so compact sets are finite: T₁ P-spaces are
  anti-compact.
* A first countable T₁ P-space is discrete.
* The cocountable topology is a P-space.
* Every topology on `X` is a P-space if and only if `X` is finite.
-/

open Set Topology Cardinal

namespace TopologicalAlgebra

universe u

/-- Every countable intersection of open sets is open. -/
class PSpace (X : Type u) [TopologicalSpace X] : Prop where
  isOpen_iInter : ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → IsOpen (⋂ n, U n)

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

theorem isOpen_sInter_of_countable [PSpace X] {S : Set (Set X)} (hS : S.Countable)
    (h : ∀ U ∈ S, IsOpen U) : IsOpen (⋂₀ S) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨f, rfl⟩ := hS.exists_eq_range hne
    rw [sInter_range]
    exact PSpace.isOpen_iInter f fun n ↦ h _ (mem_range_self n)

theorem isClosed_iUnion_of_pSpace [PSpace X] {F : ℕ → Set X} (hF : ∀ n, IsClosed (F n)) :
    IsClosed (⋃ n, F n) := by
  rw [← isOpen_compl_iff, compl_iUnion]
  exact PSpace.isOpen_iInter _ fun n ↦ (hF n).isOpen_compl

instance (priority := 100) [DiscreteTopology X] : PSpace X :=
  ⟨fun _ _ ↦ isOpen_discrete _⟩

theorem PSpace.of_isInducing [PSpace Y] {f : X → Y} (hf : IsInducing f) : PSpace X := by
  refine ⟨fun U hU ↦ ?_⟩
  choose V hV hVU using fun n ↦ hf.isOpen_iff.1 (hU n)
  refine hf.isOpen_iff.2 ⟨⋂ n, V n, PSpace.isOpen_iInter V hV, ?_⟩
  rw [preimage_iInter]
  exact iInter_congr hVU

instance [PSpace X] (s : Set X) : PSpace s := PSpace.of_isInducing IsInducing.subtypeVal

theorem PSpace.of_isQuotientMap [PSpace X] {f : X → Y} (hf : IsQuotientMap f) : PSpace Y := by
  refine ⟨fun U hU ↦ hf.isOpen_preimage.1 ?_⟩
  rw [preimage_iInter]
  exact PSpace.isOpen_iInter _ fun n ↦ (hU n).preimage hf.continuous

theorem isClosed_of_countable_of_pSpace [T1Space X] [PSpace X] {s : Set X} (hs : s.Countable) :
    IsClosed s := by
  rw [← biUnion_of_singleton s, ← isOpen_compl_iff, compl_iUnion₂, ← sInter_image]
  refine isOpen_sInter_of_countable (hs.image _) ?_
  rintro _ ⟨x, _, rfl⟩
  exact isClosed_singleton.isOpen_compl

/-- In a T₁ P-space every compact set is finite. -/
theorem finite_of_isCompact_of_pSpace [T1Space X] [PSpace X] {K : Set X} (hK : IsCompact K) :
    K.Finite := by
  by_contra hinf
  -- A countably infinite part of `K` is closed and discrete, so finite.
  have f := Set.Infinite.natEmbedding K hinf
  have hinj : Function.Injective fun n ↦ (f n : X) := Subtype.val_injective.comp f.injective
  set S := range fun n ↦ (f n : X)
  have hS : S.Countable := countable_range _
  have hSK : S ⊆ K := range_subset_iff.2 fun n ↦ (f n).property
  have hScomp : IsCompact S := hK.of_isClosed_subset (isClosed_of_countable_of_pSpace hS) hSK
  have : DiscreteTopology S := by
    refine discreteTopology_iff_forall_isClosed.2 fun t ↦ ?_
    have ht : IsClosed (((↑) : S → X) '' t) :=
      isClosed_of_countable_of_pSpace (hS.mono (Subtype.coe_image_subset S t))
    simpa only [preimage_image_eq _ Subtype.val_injective] using
      ht.preimage (continuous_subtypeVal (p := (· ∈ S)))
  exact infinite_range_of_injective hinj
    (hScomp.finite (isDiscrete_iff_discreteTopology.2 this))

theorem antiCompactSpace_of_pSpace [T1Space X] [PSpace X] : AntiCompactSpace X :=
  antiCompactSpace_iff.2 fun _ ↦ finite_of_isCompact_of_pSpace

/-- A first countable T₁ P-space is discrete. -/
theorem discreteTopology_of_pSpace [T1Space X] [PSpace X] [FirstCountableTopology X] :
    DiscreteTopology X := by
  refine discreteTopology_iff_isOpen_singleton.2 fun x ↦ ?_
  obtain ⟨U, hU⟩ := (nhds_basis_opens x).exists_antitone_subbasis
  have hx : (⋂ n, U n) = {x} := by
    refine Subset.antisymm (fun y hy ↦ by_contra fun hne ↦ ?_)
      (singleton_subset_iff.2 (mem_iInter.2 fun n ↦ (hU.1 n).1))
    obtain ⟨n, hn⟩ := hU.2.mem_iff.1 (isOpen_ne.mem_nhds (Ne.symm hne))
    exact hn (mem_iInter.1 hy n) rfl
  exact hx ▸ PSpace.isOpen_iInter U fun n ↦ (hU.1 n).2

omit [TopologicalSpace X] in
/-- The cocountable topology is a P-space. -/
theorem pSpace_cocardinal_aleph_one (h : ℵ₀ ≤ ℵ_ 1) :
    @PSpace X (cocardinalTopology X (ℵ_ 1) h) := by
  let _ := cocardinalTopology X (ℵ_ 1) h
  refine ⟨fun U hU ↦ isClosed_compl_iff.1 ((isClosed_cocardinal_iff X (ℵ_ 1) h).2 fun hne ↦ ?_)⟩
  have hU' : ∀ n, (U n).Nonempty := fun n ↦ by
    refine ne_empty_iff_nonempty.1 fun e ↦ hne (compl_univ_iff.2 ?_)
    exact subset_empty_iff.1 ((iInter_subset U n).trans e.subset)
  have hc : ∀ n, (U n)ᶜ.Countable := fun n ↦ by
    have hcl := (isClosed_cocardinal_iff X (ℵ_ 1) h).1 (hU n).isClosed_compl
    exact le_aleph0_iff_set_countable.1
      (lt_aleph_one_iff.1 (hcl fun e ↦ (hU' n).ne_empty (compl_univ_iff.1 e)))
  rw [compl_iInter]
  exact lt_aleph_one_iff.2 (le_aleph0_iff_set_countable.2 (countable_iUnion hc))

omit [TopologicalSpace X] in
/-- Every topology on `X` is a P-space if and only if `X` is finite. -/
theorem inSpectrum_pSpace_iff :
    InSpectrum (fun Z [TopologicalSpace Z] ↦ PSpace Z) X ↔ Finite X := by
  constructor
  · intro h
    by_contra hfin
    rw [not_finite_iff_infinite] at hfin
    let _ := cocardinalTopology X ℵ₀ le_rfl
    have : PSpace X := h _
    have : T1Space X := t1Space_cocardinal X ℵ₀ le_rfl
    have f := Infinite.natEmbedding X
    -- The points `f 1, f 2, …` form a countable set which is not closed.
    have hinj : Function.Injective fun n ↦ f (n + 1) := f.injective.comp (add_left_injective 1)
    have hclosed : IsClosed (range fun n ↦ f (n + 1)) :=
      isClosed_of_countable_of_pSpace (countable_range _)
    have hne : (range fun n ↦ f (n + 1)) ≠ Set.univ := fun huniv ↦ by
      obtain ⟨n, hn⟩ := (huniv.symm ▸ mem_univ (f 0) : f 0 ∈ range fun n ↦ f (n + 1))
      exact n.succ_ne_zero (f.injective hn)
    exact infinite_range_of_injective hinj
      (mk_set_lt_aleph0_iff.1 ((isClosed_cocardinal_iff X ℵ₀ le_rfl).1 hclosed hne))
  · intro _ t
    refine ⟨fun U hU ↦ ?_⟩
    rw [← sInter_range]
    exact (toFinite (range U)).isOpen_sInter (forall_mem_range.2 hU)

end TopologicalAlgebra
