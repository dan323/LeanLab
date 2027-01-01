/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import Mathlib

/-!
# More on Kleene algebras

* `kleeneAlgebraOfIsLUB` builds a Kleene algebra whose star is the supremum of the powers.
* `kstar_mul_eq_mul_kstar` (sliding) and `add_kstar` (denesting).
* `KleeneLinear.solve`: a finite right-linear system `∑ j, a i j * x j + b i ≤ x i` has a least
  solution, built from the coefficients with `+`, `*` and `∗`.
-/

open Computability

namespace LeanLab

/-- An idempotent semiring in which every element has a supremum of its powers, and multiplication
preserves suprema, is a Kleene algebra. -/
@[reducible]
def kleeneAlgebraOfIsLUB {K : Type*} [IdemSemiring K] (star : K → K)
    (hstar : ∀ a : K, IsLUB (Set.range (a ^ ·)) (star a))
    (hleft : ∀ (a x : K) (s : Set K), IsLUB s x → IsLUB ((a * ·) '' s) (a * x))
    (hright : ∀ (a x : K) (s : Set K), IsLUB s x → IsLUB ((· * a) '' s) (x * a)) :
    KleeneAlgebra K :=
  { ‹IdemSemiring K› with
    kstar := star
    one_le_kstar := fun a ↦ (hstar a).1 ⟨0, pow_zero a⟩
    mul_kstar_le_kstar := fun a ↦ by
      refine (hleft a _ _ (hstar a)).2 ?_
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact (hstar a).1 ⟨n + 1, pow_succ' a n⟩
    kstar_mul_le_kstar := fun a ↦ by
      refine (hright a _ _ (hstar a)).2 ?_
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact (hstar a).1 ⟨n + 1, pow_succ a n⟩
    mul_kstar_le_self := fun a b h ↦ by
      refine (hleft b _ _ (hstar a)).2 ?_
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      induction n with
      | zero => simp
      | succ n ih =>
        calc b * a ^ (n + 1) = b * a ^ n * a := by rw [pow_succ, mul_assoc]
          _ ≤ b * a := mul_le_mul_left ih a
          _ ≤ b := h
    kstar_mul_le_self := fun a b h ↦ by
      refine (hright b _ _ (hstar a)).2 ?_
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      induction n with
      | zero => simp
      | succ n ih =>
        calc a ^ (n + 1) * b = a * (a ^ n * b) := by rw [pow_succ', mul_assoc]
          _ ≤ a * b := mul_le_mul_right ih a
          _ ≤ b := h }

variable {K : Type*} [KleeneAlgebra K]

/-- Sliding rule. -/
theorem kstar_mul_eq_mul_kstar (a b : K) : (a * b)∗ * a = a * (b * a)∗ := by
  apply le_antisymm
  · refine kstar_mul_le (le_mul_of_one_le_right' one_le_kstar) ?_
    rw [mul_assoc, ← mul_assoc b, ← mul_assoc]
    rw [mul_assoc a (b * a)]
    exact mul_le_mul_right mul_kstar_le_kstar a
  · refine mul_kstar_le (le_mul_of_one_le_left' one_le_kstar) ?_
    rw [mul_assoc, ← mul_assoc a, ← mul_assoc]
    exact mul_le_mul_left kstar_mul_le_kstar a

/-- Denesting rule. -/
theorem add_kstar (a b : K) : (a + b)∗ = a∗ * (b * a∗)∗ := by
  have ha : a ≤ a + b := by rw [add_eq_sup]; exact le_sup_left
  have hb : b ≤ a + b := by rw [add_eq_sup]; exact le_sup_right
  apply le_antisymm
  · refine kstar_le_of_mul_le_right (one_le_mul one_le_kstar one_le_kstar) ?_
    rw [add_mul, add_eq_sup, sup_le_iff]
    constructor
    · rw [← mul_assoc]
      exact mul_le_mul_left mul_kstar_le_kstar _
    · rw [← mul_assoc]
      exact le_trans mul_kstar_le_kstar (le_mul_of_one_le_left' one_le_kstar)
  · calc a∗ * (b * a∗)∗ ≤ (a + b)∗ * ((a + b)∗)∗ := by
          refine mul_le_mul' (kstar_mono ha) (kstar_mono ?_)
          calc b * a∗ ≤ (a + b)∗ * (a + b)∗ :=
                mul_le_mul' (hb.trans le_kstar) (kstar_mono ha)
            _ = (a + b)∗ := kstar_mul_kstar _
      _ = (a + b)∗ := by rw [kstar_idem, kstar_mul_kstar]

namespace KleeneLinear

variable {T : Type*} (add mul : T → T → T) (star : T → T) (zero : T)

/-- The least solution of the system `∑ j < n, a i j * x j + b i ≤ x i`, as an expression in the
coefficients, found by eliminating the last unknown. `T` is any type of expressions. -/
def solve : ℕ → (ℕ → ℕ → T) → (ℕ → T) → ℕ → T
  | 0, _, _ => fun _ ↦ zero
  | n + 1, a, b => fun i ↦
    let s := star (a n n)
    let y := solve n (fun i j ↦ add (a i j) (mul (mul (a i n) s) (a n j)))
      (fun i ↦ add (b i) (mul (mul (a i n) s) (b n)))
    if i < n then y i
    else mul s ((List.range n).foldr (fun j r ↦ add (mul (a n j) (y j)) r) (b n))

variable {add mul star zero} (h : T → K) (hadd : ∀ s t, h (add s t) = h s + h t)
  (hmul : ∀ s t, h (mul s t) = h s * h t) (hstar : ∀ s, h (star s) = (h s)∗)

include hadd hmul in
private theorem map_foldr (c y : ℕ → T) (d : T) (n : ℕ) :
    h ((List.range n).foldr (fun j r ↦ add (mul (c j) (y j)) r) d) =
      ∑ j ∈ Finset.range n, h (c j) * h (y j) + h d := by
  have key : ∀ l : List ℕ, h (l.foldr (fun j r ↦ add (mul (c j) (y j)) r) d) =
      (l.map fun j ↦ h (c j) * h (y j)).sum + h d := by
    intro l
    induction l with
    | nil => simp only [List.foldr_nil, List.map_nil, List.sum_nil, zero_add]
    | cons j l ih =>
      rw [List.foldr_cons, hadd, hmul, ih, List.map_cons, List.sum_cons, add_assoc]
  rw [key]
  rfl

private theorem elim_sum (c y r : ℕ → K) (u d e : K) (n : ℕ) :
    ∑ j ∈ Finset.range n, (c j + u * r j) * y j + (d + u * e) =
      ∑ j ∈ Finset.range n, c j * y j + d +
        u * (∑ j ∈ Finset.range n, r j * y j + e) := by
  simp only [add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum, mul_assoc]
  abel

include hadd hmul hstar in
/-- `solve` satisfies the system, and lies below every solution of it. -/
theorem solve_spec (n : ℕ) (a : ℕ → ℕ → T) (b : ℕ → T) :
    (∀ i < n, ∑ j ∈ Finset.range n, h (a i j) * h (solve add mul star zero n a b j) + h (b i) ≤
        h (solve add mul star zero n a b i)) ∧
      ∀ x : ℕ → K, (∀ i < n, ∑ j ∈ Finset.range n, h (a i j) * x j + h (b i) ≤ x i) →
        ∀ i < n, h (solve add mul star zero n a b i) ≤ x i := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    set a' : ℕ → ℕ → T := fun i j ↦ add (a i j) (mul (mul (a i n) (star (a n n))) (a n j))
      with ha'
    set b' : ℕ → T := fun i ↦ add (b i) (mul (mul (a i n) (star (a n n))) (b n)) with hb'
    set y := solve add mul star zero n a' b' with hy
    have hlt : ∀ i < n, solve add mul star zero (n + 1) a b i = y i := fun i hi ↦ by
      simp only [solve, ite_eq_left hi, ← ha', ← hb', ← hy]
    have hn : h (solve add mul star zero (n + 1) a b n) =
        (h (a n n))∗ * (∑ j ∈ Finset.range n, h (a n j) * h (y j) + h (b n)) := by
      simp only [solve, lt_irrefl, ite_false, ← ha', ← hb', ← hy]
      rw [hmul, hstar, map_foldr h hadd hmul]
    have hsum : ∀ i, ∑ j ∈ Finset.range n, h (a i j) * h (solve add mul star zero (n + 1) a b j) =
        ∑ j ∈ Finset.range n, h (a i j) * h (y j) := fun i ↦
      Finset.sum_congr rfl fun j hj ↦ by rw [hlt j (Finset.mem_range.1 hj)]
    have ha'h : ∀ i j, h (a' i j) = h (a i j) + h (a i n) * (h (a n n))∗ * h (a n j) :=
      fun i j ↦ by simp only [ha', hadd, hmul, hstar]
    have hb'h : ∀ i, h (b' i) = h (b i) + h (a i n) * (h (a n n))∗ * h (b n) :=
      fun i ↦ by simp only [hb', hadd, hmul, hstar]
    obtain ⟨hsol, hleast⟩ := ih a' b'
    rw [← hy] at hsol hleast
    constructor
    · intro i hi
      rw [Finset.sum_range_succ, hsum]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · have := hsol i hi
        simp only [ha'h, hb'h] at this
        rw [elim_sum (fun j ↦ h (a i j)) (fun j ↦ h (y j)) (fun j ↦ h (a n j)), mul_assoc,
          ← hn] at this
        rw [hlt i hi, add_right_comm]
        exact this
      · rw [add_right_comm, hn, ← mul_assoc]
        conv_rhs => rw [← one_add_mul_kstar, add_mul, one_mul]
    · intro x hx i hi
      have hrow := hx n n.lt_succ_self
      rw [Finset.sum_range_succ, add_right_comm, add_comm] at hrow
      have hxn : (h (a n n))∗ * (∑ j ∈ Finset.range n, h (a n j) * x j + h (b n)) ≤ x n := by
        rw [add_eq_sup, sup_le_iff] at hrow
        exact kstar_mul_le hrow.2 hrow.1
      have hyx : ∀ j < n, h (y j) ≤ x j := by
        refine hleast x fun k hk ↦ ?_
        simp only [ha'h, hb'h]
        rw [elim_sum (fun j ↦ h (a k j)) x (fun j ↦ h (a n j)), mul_assoc]
        refine le_trans (add_le_add_right (mul_le_mul_right hxn _) _) ?_
        have := hx k (Nat.lt_succ_of_lt hk)
        rwa [Finset.sum_range_succ, add_right_comm] at this
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hlt i hi]
        exact hyx i hi
      · rw [hn]
        refine le_trans (mul_le_mul_right (add_le_add_left (Finset.sum_le_sum fun j hj ↦ ?_) _) _)
          hxn
        exact mul_le_mul_right (hyx j (Finset.mem_range.1 hj)) _

end KleeneLinear

end LeanLab
