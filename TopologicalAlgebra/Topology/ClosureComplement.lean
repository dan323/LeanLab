/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import Mathlib

/-!
# The Kuratowski closure-complement theorem

Starting from one subset of a topological space, closures and complements give at most 14 sets.
The bound is attained: on a suitable space with seven points there is a set which gives exactly 14.
-/

open Set

namespace TopologicalAlgebra

variable {X : Type*} [TopologicalSpace X]

/-- The sets obtained from `s` by repeatedly taking closures and complements. -/
inductive ClosureComplement (s : Set X) : Set X → Prop
  | base : ClosureComplement s s
  | closure {t} : ClosureComplement s t → ClosureComplement s (closure t)
  | compl {t} : ClosureComplement s t → ClosureComplement s tᶜ

/-- Alternating closure and interior stabilises. -/
theorem closure_interior_closure_interior (s : Set X) :
    closure (interior (closure (interior s))) = closure (interior s) := by
  refine Subset.antisymm ?_ (closure_mono (interior_maximal subset_closure isOpen_interior))
  exact closure_minimal interior_subset isClosed_closure

theorem interior_closure_interior_closure (s : Set X) :
    interior (closure (interior (closure s))) = interior (closure s) := by
  refine Subset.antisymm (interior_mono ?_) (interior_maximal subset_closure isOpen_interior)
  exact closure_minimal interior_subset isClosed_closure

/-- The seven sets obtained from `s` by closures and interiors. -/
private def seven (s : Set X) : List (Set X) :=
  [s, closure s, interior s, closure (interior s), interior (closure s),
    closure (interior (closure s)), interior (closure (interior s))]

/-- The seven sets and their complements. -/
private def fourteen (s : Set X) : List (Set X) := seven s ++ (seven s).map (·ᶜ)

private theorem closure_mem {s t : Set X} (h : t ∈ fourteen s) : closure t ∈ fourteen s := by
  simp only [fourteen, seven, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [closure_closure, closure_compl, interior_interior,
      closure_interior_closure_interior, interior_closure_interior_closure, true_or, or_true]

private theorem compl_mem {s t : Set X} (h : t ∈ fourteen s) : tᶜ ∈ fourteen s := by
  rcases List.mem_append.1 h with h | h
  · exact List.mem_append_right _ (List.mem_map_of_mem h)
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
    exact List.mem_append_left _ ((compl_compl u).symm ▸ hu)

/-- **Kuratowski's closure-complement theorem**: at most 14 different sets can be obtained from
one set by taking closures and complements. -/
theorem ncard_closureComplement_le (s : Set X) : {t | ClosureComplement s t}.ncard ≤ 14 := by
  classical
  have hsub : {t | ClosureComplement s t} ⊆ ((fourteen s).toFinset : Set (Set X)) := by
    intro t ht
    rw [List.coe_toFinset]
    induction ht with
    | base => exact List.mem_append_left _ List.mem_cons_self
    | closure _ ih => exact closure_mem ih
    | compl _ ih => exact compl_mem ih
  refine (ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [ncard_coe_finset]
  exact (List.toFinset_card_le _).trans_eq rfl

/-! ### The bound is attained -/

namespace Kuratowski

/-- `le i j` says that `i` lies in the closure of `j`. -/
private def le (i j : Fin 7) : Bool :=
  i == j || (i, j) ∈ [((0 : Fin 7), (6 : Fin 7)), (1, 2), (4, 0), (4, 2), (4, 3), (4, 6), (5, 3),
    (6, 0)]

private theorem le_refl : ∀ i, le i i = true := by decide

private theorem le_trans : ∀ i j k, le i j = true → le j k = true → le i k = true := by decide

/-- A space with seven points; its closed sets are those closed downwards for `le`. -/
@[reducible] def sevenPoints : TopologicalSpace (Fin 7) where
  IsOpen s := ∀ i j, le i j = true → i ∈ s → j ∈ s
  isOpen_univ _ _ _ _ := mem_univ _
  isOpen_inter _ _ hs ht i j h hi := ⟨hs i j h hi.1, ht i j h hi.2⟩
  isOpen_sUnion _ hS i j h := fun ⟨s, hs, hi⟩ ↦ ⟨s, hs, hS s hs i j h hi⟩

/-- The closure in `sevenPoints`, computed on finite sets. -/
private def cl (s : Finset (Fin 7)) : Finset (Fin 7) :=
  Finset.univ.filter fun i ↦ ∃ j ∈ s, le i j = true

private theorem coe_cl (s : Finset (Fin 7)) :
    (cl s : Set (Fin 7)) = @closure (Fin 7) sevenPoints (s : Set (Fin 7)) := by
  let _ := sevenPoints
  have mem : ∀ i, i ∈ (cl s : Set (Fin 7)) ↔ ∃ j ∈ s, le i j = true := by simp [cl]
  refine Subset.antisymm (fun i hi ↦ ?_) (closure_minimal (fun i hi ↦ ?_) ?_)
  · obtain ⟨j, hj, hij⟩ := (mem i).1 hi
    by_contra h
    have hopen : IsOpen (closure (s : Set (Fin 7)))ᶜ := isClosed_closure.isOpen_compl
    exact hopen i j hij h (subset_closure hj)
  · exact (mem i).2 ⟨i, hi, le_refl i⟩
  · refine isOpen_compl_iff.1 fun i j hij hi hj ↦ hi ?_
    obtain ⟨k, hk, hjk⟩ := (mem j).1 hj
    exact (mem i).2 ⟨k, hk, le_trans i j k hij hjk⟩

/-- A set which generates 14 sets. -/
private def start : Finset (Fin 7) := {0, 1, 3}

private def int (s : Finset (Fin 7)) : Finset (Fin 7) := (cl sᶜ)ᶜ

private def sevenSets : List (Finset (Fin 7)) :=
  [start, cl start, int start, cl (int start), int (cl start), cl (int (cl start)),
    int (cl (int start))]

private def allSets : List (Finset (Fin 7)) := sevenSets ++ sevenSets.map (·ᶜ)

private theorem nodup_allSets : allSets.Nodup := by decide

/-- **The bound 14 is attained**. -/
theorem exists_ncard_closureComplement_eq :
    ∃ s : Set (Fin 7), {t | @ClosureComplement (Fin 7) sevenPoints s t}.ncard = 14 := by
  let _ := sevenPoints
  refine ⟨(start : Set (Fin 7)), le_antisymm (ncard_closureComplement_le _) ?_⟩
  let G : Finset (Fin 7) → Prop := fun F ↦ ClosureComplement (start : Set (Fin 7)) F
  have hcl : ∀ F, G F → G (cl F) := fun F h ↦ by
    change ClosureComplement _ (cl F : Set (Fin 7))
    rw [coe_cl]
    exact .closure h
  have hco : ∀ F, G F → G Fᶜ := fun F h ↦ by
    change ClosureComplement _ ((Fᶜ : Finset (Fin 7)) : Set (Fin 7))
    rw [Finset.coe_compl]
    exact .compl h
  have hint : ∀ F, G F → G (int F) := fun F h ↦ hco _ (hcl _ (hco _ h))
  have h0 : G start := .base
  have hseven : ∀ F ∈ sevenSets, G F := by
    simp only [sevenSets, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    exact ⟨h0, hcl _ h0, hint _ h0, hcl _ (hint _ h0), hint _ (hcl _ h0),
      hcl _ (hint _ (hcl _ h0)), hint _ (hcl _ (hint _ h0))⟩
  have hall : ∀ F ∈ allSets, G F := fun F hF ↦ by
    rcases List.mem_append.1 hF with h | h
    · exact hseven F h
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
      exact hco _ (hseven u hu)
  have hsub : (fun F : Finset (Fin 7) ↦ (F : Set (Fin 7))) '' (allSets.toFinset : Set _) ⊆
      {t | ClosureComplement (start : Set (Fin 7)) t} := by
    rintro _ ⟨F, hF, rfl⟩
    exact hall F (List.mem_toFinset.1 hF)
  have hcard : allSets.toFinset.card = 14 :=
    (List.toFinset_card_of_nodup nodup_allSets).trans rfl
  have := ncard_le_ncard hsub (toFinite _)
  rwa [ncard_image_of_injective _ Finset.coe_injective, ncard_coe_finset, hcard] at this

end Kuratowski

end TopologicalAlgebra
