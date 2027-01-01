/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import LeanLab.Algebra.Kleene.Basic

/-!
# Binary relations form a Kleene algebra

Sum is union, product is composition and star is the reflexive transitive closure.
The instance is scoped: use `open scoped LeanLab.RelationKleene`.
-/

open Computability

namespace LeanLab

namespace RelationKleene

variable {α : Type*}

/-- Relations under union and composition. -/
@[reducible]
def idemSemiring : IdemSemiring (SetRel α α) :=
  { (inferInstance : SemilatticeSup (Set (α × α))), (inferInstance : OrderBot (Set (α × α))) with
    add := fun R S ↦ R ∪ S
    zero := (∅ : Set (α × α))
    one := SetRel.id
    mul := fun R S ↦ R.comp S
    add_assoc := Set.union_assoc
    zero_add := Set.empty_union
    add_zero := Set.union_empty
    add_comm := Set.union_comm
    nsmul := @nsmulRec _ ⟨(∅ : Set (α × α))⟩ ⟨fun R S ↦ R ∪ S⟩
    nsmul_zero := fun _ ↦ rfl
    nsmul_succ := fun _ _ ↦ rfl
    mul_assoc := SetRel.comp_assoc
    one_mul := SetRel.id_comp
    mul_one := SetRel.comp_id
    zero_mul := SetRel.empty_comp
    mul_zero := SetRel.comp_empty
    left_distrib := fun R S T ↦ by
      ext ⟨x, z⟩
      exact ⟨fun ⟨y, h, h'⟩ ↦ h'.imp (fun k ↦ ⟨y, h, k⟩) (fun k ↦ ⟨y, h, k⟩),
        fun k ↦ k.elim (fun ⟨y, h, h'⟩ ↦ ⟨y, h, Or.inl h'⟩) (fun ⟨y, h, h'⟩ ↦ ⟨y, h, Or.inr h'⟩)⟩
    right_distrib := fun R S T ↦ by
      ext ⟨x, z⟩
      exact ⟨fun ⟨y, h, h'⟩ ↦ h.imp (fun k ↦ ⟨y, k, h'⟩) (fun k ↦ ⟨y, k, h'⟩),
        fun k ↦ k.elim (fun ⟨y, h, h'⟩ ↦ ⟨y, Or.inl h, h'⟩) (fun ⟨y, h, h'⟩ ↦ ⟨y, Or.inr h, h'⟩)⟩
    add_eq_sup := fun _ _ ↦ rfl }

scoped instance : IdemSemiring (SetRel α α) := idemSemiring

theorem mem_add {R S : SetRel α α} {p : α × α} : p ∈ R + S ↔ p ∈ R ∨ p ∈ S := Iff.rfl

theorem mem_mul {R S : SetRel α α} {x z : α} :
    (x, z) ∈ R * S ↔ ∃ y, (x, y) ∈ R ∧ (y, z) ∈ S := Iff.rfl

theorem mem_one {x y : α} : (x, y) ∈ (1 : SetRel α α) ↔ x = y := Iff.rfl

theorem notMem_zero (p : α × α) : p ∉ (0 : SetRel α α) := id

/-- The reflexive transitive closure of a relation. -/
def closure (R : SetRel α α) : SetRel α α :=
  {p | Relation.ReflTransGen (fun x y ↦ (x, y) ∈ R) p.1 p.2}

theorem mem_closure_iff_exists_pow {R : SetRel α α} {x y : α} :
    (x, y) ∈ closure R ↔ ∃ n : ℕ, (x, y) ∈ R ^ n := by
  constructor
  · intro h
    change Relation.ReflTransGen (fun x y ↦ (x, y) ∈ R) x y at h
    induction h with
    | refl => exact ⟨0, by rw [pow_zero]; exact mem_one.2 rfl⟩
    | tail _ h ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by rw [pow_succ]; exact mem_mul.2 ⟨_, hn, h⟩⟩
  · rintro ⟨n, hn⟩
    induction n generalizing y with
    | zero =>
      rw [pow_zero, mem_one] at hn
      exact hn ▸ Relation.ReflTransGen.refl
    | succ n ih =>
      rw [pow_succ, mem_mul] at hn
      obtain ⟨z, hz, hzy⟩ := hn
      exact (ih hz).tail hzy

scoped instance : KleeneAlgebra (SetRel α α) :=
  kleeneAlgebraOfIsLUB closure
    (fun R ↦ by
      constructor
      · rintro _ ⟨n, rfl⟩ ⟨x, y⟩ h
        exact mem_closure_iff_exists_pow.2 ⟨n, h⟩
      · rintro S hS ⟨x, y⟩ h
        obtain ⟨n, hn⟩ := mem_closure_iff_exists_pow.1 h
        exact hS ⟨n, rfl⟩ hn)
    (fun R S s hs ↦ by
      constructor
      · rintro _ ⟨T, hT, rfl⟩ ⟨x, z⟩ ⟨y, h, h'⟩
        exact ⟨y, h, hs.1 hT h'⟩
      · rintro U hU ⟨x, z⟩ ⟨y, h, h'⟩
        have : S ≤ {p | (x, p.1) ∈ R → (x, p.2) ∈ U ∨ p.1 ≠ y} := hs.2 fun T hT p hp ↦ by
          by_cases hy : p.1 = y
          · exact fun hx ↦ Or.inl (hU ⟨T, hT, rfl⟩ ⟨p.1, hx, hp⟩)
          · exact fun _ ↦ Or.inr hy
        exact (this h' h).resolve_right (not_not_intro rfl))
    (fun R S s hs ↦ by
      constructor
      · rintro _ ⟨T, hT, rfl⟩ ⟨x, z⟩ ⟨y, h, h'⟩
        exact ⟨y, hs.1 hT h, h'⟩
      · rintro U hU ⟨x, z⟩ ⟨y, h, h'⟩
        have : S ≤ {p | (p.2, z) ∈ R → (p.1, z) ∈ U ∨ p.2 ≠ y} := hs.2 fun T hT p hp ↦ by
          by_cases hy : p.2 = y
          · exact fun hz ↦ Or.inl (hU ⟨T, hT, rfl⟩ ⟨p.2, hp, hz⟩)
          · exact fun _ ↦ Or.inr hy
        exact (this h h').resolve_right (not_not_intro rfl))

theorem kstar_eq_closure (R : SetRel α α) : R∗ = closure R := rfl

theorem mem_kstar_iff_exists_pow {R : SetRel α α} {x y : α} :
    (x, y) ∈ R∗ ↔ ∃ n : ℕ, (x, y) ∈ R ^ n :=
  mem_closure_iff_exists_pow

end RelationKleene

end LeanLab
