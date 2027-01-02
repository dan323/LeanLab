/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import LeanLab.TopologicalAlgebra.Loop.Metrizability

/-!
# Loop-valued pseudometric spaces are paracompact

With a countable scale the space is pseudometrizable, and this is Mathlib's paracompactness of
metric spaces. Without one the equivalence entourages can be chosen decreasing along a smallest
scale, and every open cover is refined by a partition into open sets.

## Main results

* `LoopPseudometric.exists_antitone_equivalence`: without a countable scale, there is a well-ordered
  decreasing family of equivalence entourages which is a base of the uniformity.
* `LoopPseudometric.exists_partition_refinement`: hence every open cover has a refinement which is a
  partition into open sets.
* `LoopPseudometric.paracompactSpace`: every loop-valued pseudometric space is paracompact.
-/

open Filter Set Topology Uniformity Cardinal

namespace LeanLab

universe u v

variable {α : Type u} {X : Type v} [UnitalQuasigroup α] [LinearOrder α] [IsOrderedLoop α]

namespace LoopPseudometric

variable (d : LoopPseudometric X α) [Nontrivial α]

/-- Without a countable scale, some decreasing family of equivalence entourages, indexed by a
well-order, is a base of the uniformity. -/
theorem exists_antitone_equivalence (h : ¬HasCountableScale α) :
    ∃ (ι : Type u) (_ : LinearOrder ι) (_ : WellFoundedLT ι) (R : ι → Set (X × X)),
      (∀ i, R i ∈ 𝓤[d.uniformSpace]) ∧ (∀ i, Equivalence fun x y ↦ (x, y) ∈ R i) ∧ Antitone R ∧
      ∀ V ∈ 𝓤[d.uniformSpace], ∃ i, R i ⊆ V := by
  -- A coinitial set of least cardinality among the elements above `1`.
  let C : Set (Set α) := {W | (∀ w ∈ W, 1 < w) ∧ ∀ ε, 1 < ε → ∃ w ∈ W, w ≤ ε}
  have hC : C.Nonempty := ⟨Ioi 1, fun _ hw ↦ hw, fun ε hε ↦ ⟨ε, hε, le_rfl⟩⟩
  obtain ⟨W, hW, hmin⟩ : ∃ W ∈ C, ∀ W' ∈ C, #W ≤ #W' := by
    obtain ⟨W, hW, hcard⟩ := csInf_mem (hC.image fun W : Set α ↦ #W)
    exact ⟨W, hW, fun W' hW' ↦ hcard.le.trans (csInf_le' (mem_image_of_mem _ hW'))⟩
  have hunc : ℵ₀ < #W := by
    refine lt_of_not_ge fun hle ↦ h ?_
    obtain ⟨ε, hε⟩ : ∃ ε : α, 1 < ε := by
      obtain ⟨a, ha⟩ := exists_ne (1 : α)
      rcases ha.lt_or_gt with ha | ha
      · exact ⟨_, one_lt_leftDiv_iff.2 ha⟩
      · exact ⟨a, ha⟩
    have hne : W.Nonempty := let ⟨w, hw, _⟩ := hW.2 ε hε; ⟨w, hw⟩
    obtain ⟨f, hf⟩ := (le_aleph0_iff_set_countable.1 hle).exists_eq_range hne
    refine ⟨f, fun n ↦ hW.1 _ (hf ▸ mem_range_self n), fun δ hδ ↦ ?_⟩
    obtain ⟨w, hw, hwδ⟩ := hW.2 δ hδ
    obtain ⟨n, rfl⟩ := hf.subset hw
    exact ⟨n, hwδ⟩
  -- Enumerate it along the initial ordinal of its cardinality.
  let ι := (#W).ord.ToType
  have hι : #ι = #W := mk_ord_toType _
  obtain ⟨e⟩ := Cardinal.eq.1 hι
  have hE : ∀ w : W, ∃ E ∈ 𝓤[d.uniformSpace], Equivalence (fun x y ↦ (x, y) ∈ E) ∧
      E ⊆ {p | d.dist p.1 p.2 < w.val} := fun w ↦
    d.exists_equivalence_subset h (d.hasBasis_uniformity.mem_of_mem (hW.1 _ w.property))
  choose E hEu hEeq hEsub using hE
  let R : ι → Set (X × X) := fun i ↦ ⋂ j ∈ Iic i, E (e j)
  refine ⟨ι, inferInstance, inferInstance, R, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_,
    fun V hV ↦ ?_⟩
  · -- Fewer than `#W` entourages have an entourage in common.
    have hsmall : #(Iic i) < #W := by
      have hlt : #(Iio i) < #W := (mk_Iio_lt i (by simp [ι])).trans_eq hι
      rw [← Set.insert_Iio]
      exact mk_insert_le.trans_lt (add_lt_of_lt hunc.le hlt (one_lt_aleph0.trans hunc))
    choose δ hδ hsub using fun j : Iic i ↦ d.hasBasis_uniformity.mem_iff.1 (hEu (e j))
    obtain ⟨ε, hε, hlt⟩ : ∃ ε : α, 1 < ε ∧ ∀ j, ε < δ j := by
      by_contra! hc
      have : range δ ∈ C := ⟨forall_mem_range.2 hδ, fun ε hε ↦
        let ⟨j, hj⟩ := hc ε hε
        ⟨δ j, mem_range_self j, hj⟩⟩
      exact ((hmin _ this).trans mk_range_le).not_gt hsmall
    exact d.hasBasis_uniformity.mem_iff.2 ⟨ε, hε, fun p hp ↦
      mem_iInter₂.2 fun j hj ↦ hsub ⟨j, hj⟩ (lt_trans hp (hlt ⟨j, hj⟩))⟩
  · refine ⟨fun x ↦ mem_iInter₂.2 fun j _ ↦ (hEeq (e j)).refl x, fun hxy ↦ ?_,
      fun hxy hyz ↦ ?_⟩
    · exact mem_iInter₂.2 fun j hj ↦ (hEeq (e j)).symm (mem_iInter₂.1 hxy j hj)
    · exact mem_iInter₂.2 fun j hj ↦
        (hEeq (e j)).trans (mem_iInter₂.1 hxy j hj) (mem_iInter₂.1 hyz j hj)
  · exact biInter_subset_biInter_left (Iic_subset_Iic.2 hij)
  · obtain ⟨ε, hε, hsub⟩ := d.hasBasis_uniformity.mem_iff.1 hV
    obtain ⟨w, hw, hwε⟩ := hW.2 ε hε
    refine ⟨e.symm ⟨w, hw⟩, fun p hp ↦ hsub ?_⟩
    have := hEsub _ (mem_iInter₂.1 hp _ self_mem_Iic)
    rw [e.apply_symm_apply] at this
    exact lt_of_lt_of_le this hwε

/-- Without a countable scale, every open cover has a refinement which is a partition into open
sets. -/
theorem exists_partition_refinement (h : ¬HasCountableScale α) {β : Type*} (s : β → Set X)
    (ho : ∀ b, IsOpen[d.uniformSpace.toTopologicalSpace] (s b)) (hcov : ⋃ b, s b = Set.univ) :
    ∃ P : Set (Set X), (∀ t ∈ P, IsOpen[d.uniformSpace.toTopologicalSpace] t) ∧ ⋃₀ P = Set.univ ∧
      P.PairwiseDisjoint id ∧ ∀ t ∈ P, ∃ b, t ⊆ s b := by
  let _ := d.uniformSpace
  obtain ⟨ι, _, _, R, hu, heq, hanti, hbase⟩ := d.exists_antitone_equivalence h
  let cl : ι → X → Set X := fun i x ↦ {y | (x, y) ∈ R i}
  -- For each point, take the first class around it which lies in a member of the cover.
  have hex : ∀ x, {i : ι | ∃ b, cl i x ⊆ s b}.Nonempty := fun x ↦ by
    obtain ⟨b, hb⟩ := mem_iUnion.1 (hcov.symm.subset (mem_univ x))
    obtain ⟨i, hi⟩ := hbase _ (mem_nhds_uniformity_iff_right.1 ((ho b).mem_nhds hb))
    exact ⟨i, b, fun y hy ↦ hi hy rfl⟩
  let m : X → ι := fun x ↦ wellFounded_lt.min _ (hex x)
  have hm : ∀ x, ∃ b, cl (m x) x ⊆ s b := fun x ↦ wellFounded_lt.min_mem _ (hex x)
  have key : ∀ x y z, m x ≤ m y → z ∈ cl (m x) x → z ∈ cl (m y) y → cl (m x) x = cl (m y) y := by
    intro x y z hle hzx hzy
    -- The smaller class lies in the larger one, so both points stop at the same index.
    have hyx : (x, y) ∈ R (m x) :=
      (heq _).trans hzx ((heq _).symm (hanti hle hzy))
    have hcl : cl (m x) y = cl (m x) x := Set.ext fun w ↦
      ⟨fun hw ↦ (heq _).trans hyx hw, fun hw ↦ (heq _).trans ((heq _).symm hyx) hw⟩
    have hmy : m y = m x := by
      refine le_antisymm (not_lt.1 fun hlt ↦ ?_) hle
      exact wellFounded_lt.not_lt_min {i : ι | ∃ b, cl i y ⊆ s b}
        (show m x ∈ {i : ι | ∃ b, cl i y ⊆ s b} from
          (hm x).imp fun _ hb ↦ hcl.subset.trans hb) hlt
    rw [hmy, hcl]
  have hself : ∀ x, x ∈ cl (m x) x := fun x ↦ (heq _).refl x
  refine ⟨range fun x ↦ cl (m x) x, forall_mem_range.2 fun x ↦ ?_,
    eq_univ_of_forall fun x ↦ ⟨_, mem_range_self x, hself x⟩, ?_, forall_mem_range.2 hm⟩
  · refine isOpen_iff_mem_nhds.2 fun y hy ↦ mem_nhds_uniformity_iff_right.2 ?_
    refine mem_of_superset (hu (m x)) fun p hp hpy ↦ ?_
    obtain ⟨a, b⟩ := p
    subst hpy
    exact (heq _).trans hy hp
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    refine disjoint_left.2 fun z hzx hzy ↦ hne ?_
    rcases le_total (m x) (m y) with hle | hle
    exacts [key x y z hle hzx hzy, (key y x z hle hzy hzx).symm]

/-- Every loop-valued pseudometric space is paracompact. -/
theorem paracompactSpace : @ParacompactSpace X d.uniformSpace.toTopologicalSpace := by
  let _ := d.uniformSpace
  by_cases h : HasCountableScale α
  · have := d.pseudoMetrizableSpace h
    let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
    infer_instance
  refine ⟨fun β s ho hcov ↦ ?_⟩
  obtain ⟨P, hPo, hPcov, hPd, href⟩ := d.exists_partition_refinement h s ho hcov
  refine ⟨P, Subtype.val, fun t ↦ hPo _ t.property, by rwa [← sUnion_eq_iUnion], fun x ↦ ?_,
    fun t ↦ href _ t.property⟩
  -- A partition into open sets is locally finite.
  obtain ⟨t, ht, hxt⟩ := hPcov.symm.subset (mem_univ x)
  refine ⟨t, (hPo t ht).mem_nhds hxt, (finite_singleton (⟨t, ht⟩ : P)).subset ?_⟩
  rintro ⟨t', ht'⟩ ⟨z, hz', hz⟩
  exact Subtype.ext (hPd.elim ht' ht fun hd ↦ disjoint_left.1 hd hz' hz)

end LoopPseudometric

end LeanLab
