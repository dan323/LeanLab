/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import Mathlib

/-!
# Quasigroups and loops

Ported from `Quasigroup_ZF` and `Loop_ZF` in IsarMathLib. The definitions are a first
proposal: discuss them on the Lean Zulip before building much on top.
-/

namespace TopologicalAlgebra

/-- A quasigroup: every equation `a * x = b` or `x * a = b` has a unique solution. -/
class Quasigroup (α : Type*) extends Mul α where
  /-- `leftDiv a b` solves `a * x = b`. -/
  leftDiv : α → α → α
  /-- `rightDiv b a` solves `x * a = b`. -/
  rightDiv : α → α → α
  mul_leftDiv : ∀ a b : α, a * leftDiv a b = b
  leftDiv_mul : ∀ a b : α, leftDiv a (a * b) = b
  rightDiv_mul : ∀ a b : α, rightDiv a b * b = a
  mul_rightDiv : ∀ a b : α, rightDiv (a * b) b = a

/-- A loop is a quasigroup with a neutral element. `Loop` alone is taken by Lean syntax
and graph theory, hence the name. -/
class UnitalQuasigroup (α : Type*) extends Quasigroup α, MulOneClass α

variable {α : Type*}

/-- In a quasigroup, `a * x = b` has exactly one solution. -/
theorem existsUnique_mul_left [Quasigroup α] (a b : α) : ∃! x, a * x = b :=
  ⟨Quasigroup.leftDiv a b, Quasigroup.mul_leftDiv a b,
    fun x hx ↦ by rw [← hx, Quasigroup.leftDiv_mul]⟩

/-- In a quasigroup, `x * a = b` has exactly one solution. -/
theorem existsUnique_mul_right [Quasigroup α] (a b : α) : ∃! x, x * a = b :=
  ⟨Quasigroup.rightDiv b a, Quasigroup.rightDiv_mul b a,
    fun x hx ↦ by rw [← hx, Quasigroup.mul_rightDiv]⟩

/-- An associative loop is a group. -/
theorem exists_inv_of_assoc [UnitalQuasigroup α]
    (assoc : ∀ a b c : α, a * b * c = a * (b * c)) (a : α) :
    ∃ b : α, b * a = 1 ∧ a * b = 1 := by
  -- Take the left inverse `b` of `a`; associativity shows that it is also a right inverse.
  obtain ⟨b, hb, -⟩ := existsUnique_mul_right a (1 : α)
  refine ⟨b, hb, (existsUnique_mul_right a a).unique ?_ (one_mul a)⟩
  rw [assoc, hb, mul_one]

end TopologicalAlgebra
