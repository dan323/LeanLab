/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import Mathlib

/-!
# The Kuratowski closure-complement theorem

Starting from one subset of a topological space, closures and complements give at most 14 sets.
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

end TopologicalAlgebra
