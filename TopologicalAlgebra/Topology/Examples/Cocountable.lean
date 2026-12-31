/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Separation.KC

/-!
# The cocountable topology

`CocountableTopology X` is anti-compact and KC. If `X` is uncountable it is neither discrete
nor T₂, so KC does not imply T₂.
-/

open Set

namespace TopologicalAlgebra

universe u

variable {X : Type u}

/-- A type synonym carrying the cocountable topology. -/
def CocountableTopology (X : Type u) : Type u := X

namespace CocountableTopology

/-- The identity map from `X` to `CocountableTopology X`. -/
def of : X ≃ CocountableTopology X := Equiv.refl X

instance [Uncountable X] : Uncountable (CocountableTopology X) := ‹Uncountable X›

/-- The nonempty open sets are those with countable complement. -/
instance : TopologicalSpace (CocountableTopology X) where
  IsOpen s := s.Nonempty → sᶜ.Countable
  isOpen_univ _ := by simp
  isOpen_inter s t hs ht hst := by
    rw [compl_inter]
    exact (hs hst.left).union (ht hst.right)
  isOpen_sUnion S hS := by
    rintro ⟨x, s, hsS, hxs⟩
    exact (hS s hsS ⟨x, hxs⟩).mono (compl_subset_compl.2 (subset_sUnion_of_mem hsS))

theorem isOpen_iff {s : Set (CocountableTopology X)} : IsOpen s ↔ (s.Nonempty → sᶜ.Countable) :=
  Iff.rfl

/-- The compact sets of the cocountable topology are finite. -/
theorem finite_of_isCompact {s : Set (CocountableTopology X)} (hs : IsCompact s) : s.Finite := by
  by_contra hinf
  -- Take distinct points `f 0`, `f 1`, ... of `s`, and remove all but the first `n` of them.
  let f : ℕ → CocountableTopology X := fun n ↦ (Set.Infinite.natEmbedding s hinf n).val
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (Set.Infinite.natEmbedding s hinf).injective
  let U : ℕ → Set (CocountableTopology X) := fun n ↦ (f '' Ici n)ᶜ
  have hUo : ∀ n, IsOpen (U n) := fun n ↦ isOpen_iff.2 fun _ ↦ by
    rw [compl_compl]
    exact (to_countable (Ici n)).image f
  have hcover : s ⊆ ⋃ n, U n := by
    intro x _
    rw [mem_iUnion]
    by_cases hx : ∃ k, f k = x
    · obtain ⟨k, rfl⟩ := hx
      refine ⟨k + 1, fun ⟨m, hm, hmk⟩ ↦ ?_⟩
      rw [hf hmk] at hm
      exact Nat.not_succ_le_self k hm
    · exact ⟨0, fun ⟨m, _, hm⟩ ↦ hx ⟨m, hm⟩⟩
  have hmono : Monotone U := fun _ _ h ↦
    compl_subset_compl.2 (image_mono (Ici_subset_Ici.2 h))
  obtain ⟨n, hn⟩ := hs.elim_directed_cover U hUo hcover hmono.directed_le
  exact hn (Set.Infinite.natEmbedding s hinf n).property ⟨n, self_mem_Ici, rfl⟩

/-- The cocountable topology is anti-compact. -/
theorem antiCompactSpace : AntiCompactSpace (CocountableTopology X) :=
  antiCompactSpace_iff.2 fun _ ↦ finite_of_isCompact

/-- On an uncountable type the cocountable topology is not discrete, so it is an anti-compact
space which is not an example for trivial reasons. -/
theorem not_discreteTopology [Uncountable X] : ¬ DiscreteTopology (CocountableTopology X) := by
  intro _
  obtain ⟨x⟩ : Nonempty (CocountableTopology X) := inferInstance
  have h := isOpen_iff.1 (isOpen_discrete {x}) (singleton_nonempty x)
  refine not_countable (α := CocountableTopology X) (countable_univ_iff.1 ?_)
  rw [← union_compl_self {x}]
  exact (countable_singleton x).union h

instance : T1Space (CocountableTopology X) :=
  ⟨fun x ↦ isOpen_compl_iff.1 <| isOpen_iff.2 fun _ ↦ by
    rw [compl_compl]
    exact countable_singleton x⟩

instance : KCSpace (CocountableTopology X) :=
  antiCompactSpace.kcSpace_iff_t1Space.2 inferInstance

theorem not_t2Space [Uncountable X] : ¬ T2Space (CocountableTopology X) := by
  intro _
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (CocountableTopology X)
  obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation hxy
  -- The complements of two disjoint nonempty open sets cover the space.
  refine not_countable (α := CocountableTopology X) (countable_univ_iff.1 ?_)
  rw [← compl_empty, ← disjoint_iff_inter_eq_empty.1 hUV, compl_inter]
  exact (isOpen_iff.1 hU ⟨x, hx⟩).union (isOpen_iff.1 hV ⟨y, hy⟩)

end CocountableTopology

end TopologicalAlgebra
