/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Separation.KC
import TopologicalAlgebra.Topology.Anti.Hyperconnected

/-!
# A sequence with two limits

`DoubledSequence` is locally T₂, hence T₁, but neither T₂ nor US. Its countable power is
anti-hyperconnected but not locally T₂.
-/

open Set Filter Topology Function

namespace TopologicalAlgebra

/-- A sequence of isolated points `inl n` with two limits, `inr false` and `inr true`. -/
def DoubledSequence : Type := ℕ ⊕ Bool

namespace DoubledSequence

/-- The `n`-th point of the sequence. -/
def point (n : ℕ) : DoubledSequence := Sum.inl n

/-- The two limits of the sequence. -/
def limit (b : Bool) : DoubledSequence := Sum.inr b

instance : TopologicalSpace DoubledSequence where
  IsOpen s := ∀ b, limit b ∈ s → (point ⁻¹' s)ᶜ.Finite
  isOpen_univ _ _ := by simp
  isOpen_inter s t hs ht b h := by
    rw [preimage_inter, compl_inter]
    exact (hs b h.1).union (ht b h.2)
  isOpen_sUnion S hS := by
    rintro b ⟨s, hsS, h⟩
    exact (hS s hsS b h).subset
      (compl_subset_compl.2 (preimage_mono (subset_sUnion_of_mem hsS)))

theorem isOpen_iff {s : Set DoubledSequence} :
    IsOpen s ↔ ∀ b, limit b ∈ s → (point ⁻¹' s)ᶜ.Finite :=
  Iff.rfl

private lemma point_injective : Injective point := fun _ _ h ↦ Sum.inl_injective h

private lemma limit_injective : Injective limit := fun _ _ h ↦ Sum.inr_injective h

private lemma point_ne_limit (n : ℕ) (b : Bool) : point n ≠ limit b := Sum.inl_ne_inr

private lemma eq_point_or_limit (x : DoubledSequence) :
    (∃ n, x = point n) ∨ ∃ b, x = limit b := by
  rcases x with n | b
  · exact Or.inl ⟨n, rfl⟩
  · exact Or.inr ⟨b, rfl⟩

/-- The points of the sequence are isolated and closed. -/
private lemma isClopen_point (n : ℕ) : IsClopen {point n} := by
  refine ⟨⟨isOpen_iff.2 fun b _ ↦ ?_⟩, isOpen_iff.2 fun b h ↦ ?_⟩
  · rw [preimage_compl, compl_compl, ← image_singleton, point_injective.preimage_image]
    exact finite_singleton n
  · exact (point_ne_limit n b (Set.mem_singleton_iff.1 h).symm).elim

instance : LocallyT2Space DoubledSequence := by
  refine ⟨fun x ↦ ?_⟩
  -- The whole sequence together with one of its limits is Hausdorff.
  obtain ⟨b, hx⟩ : ∃ b, x ∈ insert (limit b) (range point) := by
    rcases eq_point_or_limit x with ⟨n, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨false, mem_insert_of_mem _ (mem_range_self n)⟩
    · exact ⟨b, mem_insert _ _⟩
  refine ⟨_, isOpen_iff.2 fun _ _ ↦ ?_, hx, ⟨fun y z hyz ↦ ?_⟩⟩
  · have : point ⁻¹' insert (limit b) (range point) = univ :=
      eq_univ_of_forall fun n ↦ mem_insert_of_mem _ (mem_range_self n)
    simp [this]
  -- One of two different points belongs to the sequence.
  have sep : ∀ (n : ℕ) (w : (insert (limit b) (range point) : Set DoubledSequence)),
      w.val = point n → IsClopen {w} := by
    intro n w hw
    have : {w} = Subtype.val ⁻¹' {point n} := by
      ext v
      simp [← hw, Subtype.val_inj]
    rw [this]
    exact (isClopen_point n).preimage continuous_subtypeVal
  obtain ⟨n, hn⟩ | ⟨n, hn⟩ : (∃ n, y.val = point n) ∨ ∃ n, z.val = point n := by
    rcases y.property with hy | ⟨n, hn⟩
    · rcases z.property with hz | ⟨n, hn⟩
      · exact (hyz (Subtype.ext (hy.trans hz.symm))).elim
      · exact Or.inr ⟨n, hn.symm⟩
    · exact Or.inl ⟨n, hn.symm⟩
  · exact ⟨{y}, {y}ᶜ, (sep n y hn).isOpen, (sep n y hn).compl.isOpen, rfl, Ne.symm hyz,
      disjoint_compl_right⟩
  · exact ⟨{z}ᶜ, {z}, (sep n z hn).compl.isOpen, (sep n z hn).isOpen, hyz, rfl,
      disjoint_compl_left⟩

theorem tendsto_point (b : Bool) : Tendsto point atTop (𝓝 (limit b)) := by
  refine tendsto_nhds.2 fun s hs hb ↦ ?_
  rw [← Nat.cofinite_eq_atTop]
  exact isOpen_iff.1 hs b hb

theorem not_usSpace : ¬ USSpace DoubledSequence := fun _ ↦
  Bool.false_ne_true (limit_injective
    (USSpace.eq_of_tendsto point _ _ (tendsto_point false) (tendsto_point true)))

theorem not_t2Space : ¬ T2Space DoubledSequence := fun _ ↦
  not_usSpace inferInstance

theorem antiHyperconnectedSpace_pi : AntiHyperconnectedSpace (ℕ → DoubledSequence) :=
  TopologicalAlgebra.antiHyperconnectedSpace_pi fun _ ↦
    antiHyperconnectedSpace_of_locallyT2Space

theorem not_locallyT2Space_pi : ¬ LocallyT2Space (ℕ → DoubledSequence) := by
  intro _
  let x : ℕ → DoubledSequence := fun _ ↦ limit false
  obtain ⟨U, hU, hxU, _⟩ := LocallyT2Space.exists_isOpen_t2Space x
  -- `U` restricts only finitely many coordinates, so it contains a copy of the whole factor.
  obtain ⟨I, V, hV, hsub⟩ := isOpen_pi_iff.1 hU x hxU
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset I
  have hmem : ∀ d, update x i d ∈ U := fun d ↦ hsub fun j hj ↦ by
    rw [update_of_ne (ne_of_mem_of_not_mem (Finset.mem_coe.1 hj) hi)]
    exact (hV j hj).2
  let g : DoubledSequence → U := fun d ↦ ⟨update x i d, hmem d⟩
  have hupd : Continuous fun d : DoubledSequence ↦ update x i d :=
    continuous_const.update i continuous_id
  have hg : Continuous g := hupd.subtype_mk hmem
  have hinj : Injective g := fun _ _ h ↦ update_injective x i (congrArg Subtype.val h)
  exact not_t2Space (T2Space.of_injective_continuous hinj hg)

end DoubledSequence

end TopologicalAlgebra
