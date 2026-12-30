/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Loop.Basic

/-!
# Ordered loops

Ported from `OrderedLoop_ZF` in IsarMathLib (Copyright (C) 2021-2026 Slawomir Kolodynski),
written multiplicatively.

An ordered loop is `[UnitalQuasigroup α] [PartialOrder α] [IsOrderedLoop α]`. Because
`IsOrderedLoop` gives Mathlib's monotonicity classes, lemmas such as `mul_le_mul'`,
`mul_lt_mul_of_lt_of_lt`, `one_le_mul` and `le_of_mul_le_mul_left'` apply directly and are not
restated here.

## Main results

* `loopPow_unbounded`: in a complete ordered loop the powers of an element `> 1` are unbounded.
* `exists_lt_loopPow`: such a loop is Archimedean if its positive elements are totally ordered.
* `isLUB_mul`, `isGLB_mul`: `sup (s * t) = sup s * sup t`, and the same for infima.
-/

open scoped Pointwise

namespace TopologicalAlgebra

variable {α : Type*}

/-- Quasigroups are cancellative. -/
instance [Quasigroup α] : IsCancelMul α where
  mul_left_cancel a b c (h : a * b = a * c) := by
    rw [← Quasigroup.leftDiv_mul a b, h, Quasigroup.leftDiv_mul]
  mul_right_cancel a b c (h : b * a = c * a) := by
    rw [← Quasigroup.mul_rightDiv b a, h, Quasigroup.mul_rightDiv]

/-- An order on a loop is compatible if multiplying on either side preserves and reflects it. -/
class IsOrderedLoop (α : Type*) [Mul α] [LE α] : Prop where
  le_iff_mul_left : ∀ a b c : α, a * b ≤ a * c ↔ b ≤ c
  le_iff_mul_right : ∀ a b c : α, b * a ≤ c * a ↔ b ≤ c

section Instances

variable [Mul α] [LE α] [IsOrderedLoop α]

instance : MulLeftMono α := ⟨fun a _ _ h ↦ (IsOrderedLoop.le_iff_mul_left a _ _).2 h⟩

instance : MulRightMono α := ⟨fun a _ _ h ↦ (IsOrderedLoop.le_iff_mul_right a _ _).2 h⟩

instance : MulLeftReflectLE α := ⟨fun h ↦ (IsOrderedLoop.le_iff_mul_left _ _ _).1 h⟩

instance : MulRightReflectLE α := ⟨fun h ↦ (IsOrderedLoop.le_iff_mul_right _ _ _).1 h⟩

end Instances

variable [UnitalQuasigroup α] [PartialOrder α] [IsOrderedLoop α]

/-! ### Division and order -/

/-- Left multiplication as an order isomorphism. -/
def loopMulLeft (x : α) : α ≃o α where
  toFun y := x * y
  invFun y := Quasigroup.leftDiv x y
  left_inv y := Quasigroup.leftDiv_mul x y
  right_inv y := Quasigroup.mul_leftDiv x y
  map_rel_iff' := mul_le_mul_iff_left x

/-- Right multiplication as an order isomorphism. -/
def loopMulRight (x : α) : α ≃o α where
  toFun y := y * x
  invFun y := Quasigroup.rightDiv y x
  left_inv y := Quasigroup.mul_rightDiv y x
  right_inv y := Quasigroup.rightDiv_mul y x
  map_rel_iff' := mul_le_mul_iff_right x

theorem le_leftDiv_iff {x y z : α} : y ≤ Quasigroup.leftDiv x z ↔ x * y ≤ z :=
  (loopMulLeft x).le_symm_apply

theorem leftDiv_le_iff {x y z : α} : Quasigroup.leftDiv x z ≤ y ↔ z ≤ x * y :=
  (loopMulLeft x).symm_apply_le

theorem le_rightDiv_iff {x y z : α} : x ≤ Quasigroup.rightDiv z y ↔ x * y ≤ z :=
  (loopMulRight y).le_symm_apply

theorem rightDiv_le_iff {x y z : α} : Quasigroup.rightDiv z y ≤ x ↔ z ≤ x * y :=
  (loopMulRight y).symm_apply_le

theorem one_le_leftDiv_iff {x y : α} : 1 ≤ Quasigroup.leftDiv x y ↔ x ≤ y := by
  rw [le_leftDiv_iff, mul_one]

theorem one_le_rightDiv_iff {x y : α} : 1 ≤ Quasigroup.rightDiv y x ↔ x ≤ y := by
  rw [le_rightDiv_iff, one_mul]

theorem one_lt_leftDiv_iff {x y : α} : 1 < Quasigroup.leftDiv x y ↔ x < y := by
  rw [← (loopMulLeft x).lt_iff_lt]
  change x * 1 < x * Quasigroup.leftDiv x y ↔ x < y
  rw [mul_one, Quasigroup.mul_leftDiv]

theorem one_lt_rightDiv_iff {x y : α} : 1 < Quasigroup.rightDiv y x ↔ x < y := by
  rw [← (loopMulRight x).lt_iff_lt]
  change 1 * x < Quasigroup.rightDiv y x * x ↔ x < y
  rw [one_mul, Quasigroup.rightDiv_mul]

/-! ### Multiplying and dividing by positive elements -/

theorem lt_mul_of_one_lt_right_loop (x : α) {y : α} (hy : 1 < y) : x < x * y := by
  have h : x * 1 < x * y := (loopMulLeft x).lt_iff_lt.2 hy
  rwa [mul_one] at h

theorem lt_mul_of_one_lt_left_loop (x : α) {y : α} (hy : 1 < y) : x < y * x := by
  have h : 1 * x < y * x := (loopMulRight x).lt_iff_lt.2 hy
  rwa [one_mul] at h

theorem rightDiv_lt_self (x : α) {y : α} (hy : 1 < y) : Quasigroup.rightDiv x y < x := by
  rw [← (loopMulRight y).lt_iff_lt]
  change Quasigroup.rightDiv x y * y < x * y
  rw [Quasigroup.rightDiv_mul]
  exact lt_mul_of_one_lt_right_loop x hy

theorem leftDiv_lt_self (x : α) {y : α} (hy : 1 < y) : Quasigroup.leftDiv y x < x := by
  rw [← (loopMulLeft y).lt_iff_lt]
  change y * Quasigroup.leftDiv y x < y * x
  rw [Quasigroup.mul_leftDiv]
  exact lt_mul_of_one_lt_left_loop x hy

/-! ### Completeness and the Archimedean property -/

/-- The powers of a loop element, bracketed to the left: `x ^ (n + 1) = x ^ n * x`. -/
def loopPow (x : α) : ℕ → α
  | 0 => 1
  | n + 1 => loopPow x n * x

theorem one_lt_loopPow {x : α} (hx : 1 < x) {n : ℕ} (hn : n ≠ 0) : 1 < loopPow x n := by
  induction n with
  | zero => exact absurd rfl hn
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | h
    · change 1 < 1 * x
      rwa [one_mul]
    · exact (ih h).trans (lt_mul_of_one_lt_right_loop _ hx)

/-- If every nonempty set which is bounded above has a supremum, then the powers of an element
greater than `1` are not bounded above. -/
theorem loopPow_unbounded
    (complete : ∀ s : Set α, s.Nonempty → BddAbove s → ∃ a, IsLUB s a)
    {x : α} (hx : 1 < x) : ¬ BddAbove (loopPow x '' {n | n ≠ 0}) := by
  intro hbdd
  obtain ⟨a, ha⟩ := complete (loopPow x '' {n | n ≠ 0}) ⟨_, 1, one_ne_zero, rfl⟩ hbdd
  -- `a / x` is a smaller upper bound.
  have h : a ≤ Quasigroup.rightDiv a x := by
    refine ha.2 ?_
    rintro _ ⟨n, -, rfl⟩
    exact le_rightDiv_iff.2 (ha.1 ⟨n + 1, Nat.succ_ne_zero n, rfl⟩)
  exact (h.trans_lt (rightDiv_lt_self a hx)).false

/-- A complete ordered loop whose positive elements are totally ordered is Archimedean. -/
theorem exists_lt_loopPow
    (complete : ∀ s : Set α, s.Nonempty → BddAbove s → ∃ a, IsLUB s a)
    (total : ∀ a b : α, 1 < a → 1 < b → a ≤ b ∨ b ≤ a)
    {x y : α} (hx : 1 < x) (hy : 1 < y) : ∃ n ≠ 0, y < loopPow x n := by
  obtain ⟨_, ⟨n, hn, rfl⟩, h⟩ := not_bddAbove_iff'.1 (loopPow_unbounded complete hx) y
  refine ⟨n, hn, lt_of_le_not_ge ?_ h⟩
  exact (total _ _ (one_lt_loopPow hx hn) hy).resolve_left h

/-! ### Suprema and infima -/

theorem isLUB_mul_left {s : Set α} {a : α} (h : IsLUB s a) (x : α) :
    IsLUB ((x * ·) '' s) (x * a) :=
  (loopMulLeft x).isLUB_image'.2 h

theorem isLUB_mul_right {s : Set α} {a : α} (h : IsLUB s a) (x : α) :
    IsLUB ((· * x) '' s) (a * x) :=
  (loopMulRight x).isLUB_image'.2 h

theorem isGLB_mul_left {s : Set α} {a : α} (h : IsGLB s a) (x : α) :
    IsGLB ((x * ·) '' s) (x * a) :=
  (loopMulLeft x).isGLB_image'.2 h

theorem isGLB_mul_right {s : Set α} {a : α} (h : IsGLB s a) (x : α) :
    IsGLB ((· * x) '' s) (a * x) :=
  (loopMulRight x).isGLB_image'.2 h

/-- The supremum of a product of sets is the product of the suprema. -/
theorem isLUB_mul {s t : Set α} {a b : α} (hs : IsLUB s a) (ht : IsLUB t b) :
    IsLUB (s * t) (a * b) := by
  constructor
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact mul_le_mul' (hs.1 hx) (ht.1 hy)
  · intro c hc
    refine le_rightDiv_iff.1 (hs.2 fun x hx ↦ le_rightDiv_iff.2 ?_)
    refine (isLUB_mul_left ht x).2 ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hc (Set.mul_mem_mul hx hy)

/-- The infimum of a product of sets is the product of the infima. -/
theorem isGLB_mul {s t : Set α} {a b : α} (hs : IsGLB s a) (ht : IsGLB t b) :
    IsGLB (s * t) (a * b) := by
  constructor
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact mul_le_mul' (hs.1 hx) (ht.1 hy)
  · intro c hc
    refine rightDiv_le_iff.1 (hs.2 fun x hx ↦ rightDiv_le_iff.2 ?_)
    refine (isGLB_mul_left ht x).2 ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hc (Set.mul_mem_mul hx hy)

end TopologicalAlgebra
