/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Separation.KC

/-!
# A space with one non-isolated point, and countable complements around it

`CocountablePoint X` is anti-compact and T₂. If `X` is uncountable it is not discrete, so its
one-point compactification is US but not KC.
-/

open Set Function

namespace TopologicalAlgebra

universe u

variable {X : Type u}

/-- `Option X` where `some x` is isolated and the neighbourhoods of `none` have countable
complement. -/
def CocountablePoint (X : Type u) : Type u := Option X

namespace CocountablePoint

/-- The point which is not isolated. -/
def base : CocountablePoint X := (none : Option X)

instance : TopologicalSpace (CocountablePoint X) where
  IsOpen s := base ∈ s → sᶜ.Countable
  isOpen_univ _ := by simp
  isOpen_inter s t hs ht h := by
    rw [compl_inter]
    exact (hs h.1).union (ht h.2)
  isOpen_sUnion S hS := by
    rintro ⟨s, hsS, h⟩
    exact (hS s hsS h).mono (compl_subset_compl.2 (subset_sUnion_of_mem hsS))

theorem isOpen_iff {s : Set (CocountablePoint X)} : IsOpen s ↔ (base ∈ s → sᶜ.Countable) :=
  Iff.rfl

private lemma isOpen_singleton {x : CocountablePoint X} (hx : x ≠ base) : IsOpen {x} :=
  isOpen_iff.2 fun h ↦ (hx (Set.mem_singleton_iff.1 h).symm).elim

private lemma isOpen_compl_point (x : CocountablePoint X) : IsOpen ({x}ᶜ) :=
  isOpen_iff.2 fun _ ↦ by
    rw [compl_compl]
    exact countable_singleton x

instance : T2Space (CocountablePoint X) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  -- At least one of two different points is isolated, and it is also closed.
  by_cases hx : x = base
  · have hy : y ≠ base := fun hy ↦ hxy (hx.trans hy.symm)
    exact ⟨{y}ᶜ, {y}, isOpen_compl_point y, isOpen_singleton hy, hxy, rfl,
      disjoint_compl_left⟩
  · exact ⟨{x}, {x}ᶜ, isOpen_singleton hx, isOpen_compl_point x, rfl, Ne.symm hxy,
      disjoint_compl_right⟩

theorem antiCompactSpace : AntiCompactSpace (CocountablePoint X) := by
  refine antiCompactSpace_iff.2 fun s hs ↦ by_contra fun hinf ↦ ?_
  -- Take distinct points `f n` of `s`, all of them isolated.
  have hinf' : (s \ {base}).Infinite := Set.Infinite.sdiff hinf (finite_singleton _)
  let e := Set.Infinite.natEmbedding _ hinf'
  let f : ℕ → CocountablePoint X := fun n ↦ (e n).val
  have hf : Injective f := Subtype.val_injective.comp e.injective
  let U : Option ℕ → Set (CocountablePoint X) := fun i ↦ i.elim (range f)ᶜ fun n ↦ {f n}
  have hUo : ∀ i, IsOpen (U i) := by
    rintro (_ | n)
    · refine isOpen_iff.2 fun _ ↦ ?_
      change ((range f)ᶜ)ᶜ.Countable
      rw [compl_compl]
      exact countable_range f
    · exact isOpen_singleton (e n).property.2
  have hcover : s ⊆ ⋃ i, U i := by
    intro x _
    rw [mem_iUnion]
    by_cases hx : x ∈ range f
    · obtain ⟨n, rfl⟩ := hx
      exact ⟨some n, rfl⟩
    · exact ⟨none, hx⟩
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover U hUo hcover
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset t.eraseNone
  obtain ⟨i, hi, hfi⟩ := mem_iUnion₂.1 (ht (e n).property.1)
  cases i with
  | none => exact hfi (mem_range_self n)
  | some m =>
    obtain rfl : n = m := hf hfi
    exact hn (Finset.mem_eraseNone.2 hi)

theorem not_discreteTopology [Uncountable X] : ¬ DiscreteTopology (CocountablePoint X) := by
  intro _
  have h : ({base} : Set (CocountablePoint X))ᶜ.Countable :=
    isOpen_iff.1 (isOpen_discrete {base}) rfl
  have : Uncountable (CocountablePoint X) := inferInstanceAs (Uncountable (Option X))
  refine not_countable (α := CocountablePoint X) (countable_univ_iff.1 ?_)
  rw [← union_compl_self {base}]
  exact (countable_singleton _).union h

theorem not_kcSpace_onePoint [Uncountable X] : ¬ KCSpace (OnePoint (CocountablePoint X)) :=
  TopologicalAlgebra.not_kcSpace_onePoint antiCompactSpace not_discreteTopology

end CocountablePoint

end TopologicalAlgebra
