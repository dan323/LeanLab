/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import LeanLab.Algebra.Kleene.Tests

/-!
# Guarded strings

A guarded string `α₀ p₁ α₁ … pₙ αₙ` alternates atoms and actions. Sets of guarded strings are the
language model of Kleene algebra with tests. Here the atoms form any type, and a test is a set of
atoms; Kozen and Smith take the atoms to be the truth assignments to the basic tests.
-/

open Computability

namespace LeanLab

/-- A guarded string over atoms `α` and actions `A`. -/
structure GuardedString (α A : Type*) where
  /-- The first atom. -/
  head : α
  /-- The actions, each with the atom that follows it. -/
  tail : List (A × α)

namespace GuardedString

variable {α A : Type*}

/-- The last atom. -/
def last (x : GuardedString α A) : α := (x.tail.map Prod.snd).getLastD x.head

/-- Concatenation, sharing the middle atom. It is meaningful when `x.last = y.head`. -/
def fuse (x y : GuardedString α A) : GuardedString α A := ⟨x.head, x.tail ++ y.tail⟩

@[simp] theorem head_fuse (x y : GuardedString α A) : (x.fuse y).head = x.head := rfl

theorem last_fuse {x y : GuardedString α A} (h : x.last = y.head) : (x.fuse y).last = y.last := by
  have key : ∀ (l m : List α) (d : α), (l ++ m).getLastD d = m.getLastD (l.getLastD d) := by
    intro l
    induction l with
    | nil => intro m d; rfl
    | cons a l ih =>
      intro m d
      rw [List.cons_append, List.getLastD_cons, List.getLastD_cons, ih]
  unfold last fuse at *
  rw [List.map_append, key, h]

theorem fuse_assoc (x y z : GuardedString α A) : (x.fuse y).fuse z = x.fuse (y.fuse z) := by
  simp [fuse, List.append_assoc]

/-- The guarded string with no actions. -/
def atom (a : α) : GuardedString α A := ⟨a, []⟩

@[simp] theorem head_atom (a : α) : (atom a : GuardedString α A).head = a := rfl

@[simp] theorem last_atom (a : α) : (atom a : GuardedString α A).last = a := rfl

@[simp] theorem atom_fuse (x : GuardedString α A) : (atom x.head).fuse x = x := by
  simp [fuse, atom]

@[simp] theorem fuse_atom (x : GuardedString α A) (a : α) : x.fuse (atom a) = x := by
  simp [fuse, atom]

end GuardedString

namespace GuardedKleene

open GuardedString

variable {α A : Type*}

/-- Fusion of languages. -/
def mul (L M : Set (GuardedString α A)) : Set (GuardedString α A) :=
  {z | ∃ x ∈ L, ∃ y ∈ M, x.last = y.head ∧ x.fuse y = z}

/-- The guarded strings with no actions whose atom passes the test. -/
def testSet (s : Set α) : Set (GuardedString α A) := atom '' s

/-- Sets of guarded strings under union and fusion. -/
@[reducible]
def idemSemiring : IdemSemiring (Set (GuardedString α A)) :=
  { (inferInstance : SemilatticeSup (Set (GuardedString α A))),
    (inferInstance : OrderBot (Set (GuardedString α A))) with
    add := fun L M ↦ L ∪ M
    zero := (∅ : Set (GuardedString α A))
    one := testSet Set.univ
    mul := mul
    add_assoc := Set.union_assoc
    zero_add := Set.empty_union
    add_zero := Set.union_empty
    add_comm := Set.union_comm
    nsmul := @nsmulRec _ ⟨(∅ : Set (GuardedString α A))⟩ ⟨fun L M ↦ L ∪ M⟩
    nsmul_zero := fun _ ↦ rfl
    nsmul_succ := fun _ _ ↦ rfl
    mul_assoc := fun L M N ↦ by
      ext w
      constructor
      · rintro ⟨_, ⟨x, hx, y, hy, hxy, rfl⟩, z, hz, h, rfl⟩
        rw [last_fuse hxy] at h
        exact ⟨x, hx, y.fuse z, ⟨y, hy, z, hz, h, rfl⟩, hxy, (fuse_assoc x y z).symm⟩
      · rintro ⟨x, hx, _, ⟨y, hy, z, hz, hyz, rfl⟩, h, rfl⟩
        refine ⟨x.fuse y, ⟨x, hx, y, hy, h, rfl⟩, z, hz, ?_, fuse_assoc x y z⟩
        rwa [last_fuse (y := y) h]
    one_mul := fun L ↦ by
      ext w
      constructor
      · rintro ⟨_, ⟨a, -, rfl⟩, y, hy, h, rfl⟩
        rw [last_atom] at h
        rwa [h, atom_fuse]
      · exact fun hw ↦ ⟨atom w.head, ⟨_, trivial, rfl⟩, w, hw, rfl, atom_fuse w⟩
    mul_one := fun L ↦ by
      ext w
      constructor
      · rintro ⟨x, hx, _, ⟨a, -, rfl⟩, -, rfl⟩
        rwa [fuse_atom]
      · exact fun hw ↦ ⟨w, hw, atom w.last, ⟨_, trivial, rfl⟩, rfl, fuse_atom w _⟩
    zero_mul := fun L ↦ by
      ext w
      exact ⟨fun ⟨_, h, _⟩ ↦ h.elim, fun h ↦ h.elim⟩
    mul_zero := fun L ↦ by
      ext w
      exact ⟨fun ⟨_, _, _, h, _⟩ ↦ h.elim, fun h ↦ h.elim⟩
    left_distrib := fun L M N ↦ by
      ext w
      constructor
      · rintro ⟨x, hx, y, hy | hy, h⟩
        exacts [Or.inl ⟨x, hx, y, hy, h⟩, Or.inr ⟨x, hx, y, hy, h⟩]
      · rintro (⟨x, hx, y, hy, h⟩ | ⟨x, hx, y, hy, h⟩)
        exacts [⟨x, hx, y, Or.inl hy, h⟩, ⟨x, hx, y, Or.inr hy, h⟩]
    right_distrib := fun L M N ↦ by
      ext w
      constructor
      · rintro ⟨x, hx | hx, h⟩
        exacts [Or.inl ⟨x, hx, h⟩, Or.inr ⟨x, hx, h⟩]
      · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
        exacts [⟨x, Or.inl hx, h⟩, ⟨x, Or.inr hx, h⟩]
    add_eq_sup := fun _ _ ↦ rfl }

scoped instance : IdemSemiring (Set (GuardedString α A)) := idemSemiring

theorem mem_mul {L M : Set (GuardedString α A)} {z : GuardedString α A} :
    z ∈ L * M ↔ ∃ x ∈ L, ∃ y ∈ M, x.last = y.head ∧ x.fuse y = z := Iff.rfl

/-- The language model of Kleene algebra with tests. -/
scoped instance : KleeneAlgebraWithTests (Set α) (Set (GuardedString α A)) :=
  { kleeneAlgebraOfIsLUB (fun L : Set (GuardedString α A) ↦ ⋃ n : ℕ, L ^ n)
      (fun L ↦ isLUB_iSup)
      (fun L M s hs ↦ by
        constructor
        · rintro _ ⟨N, hN, rfl⟩ w ⟨x, hx, y, hy, h⟩
          exact ⟨x, hx, y, hs.1 hN hy, h⟩
        · rintro U hU w ⟨x, hx, y, hy, h, rfl⟩
          have : M ≤ {y | x.last = y.head → x.fuse y ∈ U} := hs.2 fun N hN y hy h ↦
            hU ⟨N, hN, rfl⟩ ⟨x, hx, y, hy, h, rfl⟩
          exact this hy h)
      (fun L M s hs ↦ by
        constructor
        · rintro _ ⟨N, hN, rfl⟩ w ⟨x, hx, y, hy, h⟩
          exact ⟨x, hs.1 hN hx, y, hy, h⟩
        · rintro U hU w ⟨x, hx, y, hy, h, rfl⟩
          have : M ≤ {x | x.last = y.head → x.fuse y ∈ U} := hs.2 fun N hN x hx h ↦
            hU ⟨N, hN, rfl⟩ ⟨x, hx, y, hy, h, rfl⟩
          exact this hx h) with
    test := testSet
    test_bot := Set.image_empty _
    test_top := rfl
    test_sup := fun s u ↦ Set.image_union _ s u
    test_inf := fun s u ↦ by
      ext w
      constructor
      · rintro ⟨a, ⟨hs, hu⟩, rfl⟩
        exact ⟨atom a, ⟨a, hs, rfl⟩, atom a, ⟨a, hu, rfl⟩, rfl, fuse_atom _ _⟩
      · rintro ⟨_, ⟨a, hs, rfl⟩, _, ⟨b, hu, rfl⟩, h, rfl⟩
        obtain rfl : a = b := h
        exact ⟨a, ⟨hs, hu⟩, (fuse_atom _ _).symm⟩ }

end GuardedKleene

end LeanLab
