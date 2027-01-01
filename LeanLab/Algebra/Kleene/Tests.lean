/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import LeanLab.Algebra.Kleene.Relation

/-!
# Kleene algebra with tests

A Kleene algebra `K` with a Boolean algebra `B` of tests (Kozen, *Kleene algebra with tests*).
While programs are expressions in `K`, and Hoare triples are equations.

* `whileDo_unroll`, `whileDo_mul_whileDo`, `whileDo_denest`: program equivalences.
* `Hoare.seq`, `Hoare.ite`, `Hoare.whileDo`, `Hoare.consequence`: the rules of Hoare logic.
* Binary relations, with sets of states as tests, are a model.
-/

open Computability

namespace LeanLab

/-- A Kleene algebra with tests: a Boolean algebra `B` sits inside `K`, with join as sum and meet
as product. -/
class KleeneAlgebraWithTests (B K : Type*) [BooleanAlgebra B] extends KleeneAlgebra K where
  /-- The element of `K` that checks the test and does nothing else. -/
  test : B → K
  test_bot : test ⊥ = 0
  test_top : test ⊤ = 1
  test_sup : ∀ b c : B, test (b ⊔ c) = test b + test c
  test_inf : ∀ b c : B, test (b ⊓ c) = test b * test c

namespace KleeneAlgebraWithTests

variable {B K : Type*} [BooleanAlgebra B] [KleeneAlgebraWithTests B K]

local notation "t" => (test : B → K)

theorem test_mul_test (b c : B) : t b * t c = t (b ⊓ c) := (test_inf b c).symm

theorem test_mul_test_compl (b : B) : t b * t bᶜ = 0 := by
  rw [test_mul_test, inf_compl_eq_bot, test_bot]

theorem test_add_test_compl (b : B) : t b + t bᶜ = 1 := by
  rw [← test_sup, sup_compl_eq_top, test_top]

theorem test_le_one (b : B) : t b ≤ 1 := by
  rw [← test_add_test_compl (K := K) b, add_eq_sup]
  exact le_sup_left

/-- `if b then p else q` -/
def ite (b : B) (p q : K) : K := t b * p + t bᶜ * q

/-- `while b do p` -/
def whileDo (b : B) (p : K) : K := (t b * p)∗ * t bᶜ

theorem whileDo_unroll (b : B) (p : K) : whileDo b p = ite b (p * whileDo b p) 1 := by
  unfold ite whileDo
  conv_lhs => rw [← one_add_mul_kstar]
  rw [add_mul, one_mul, mul_one, add_comm]
  simp only [mul_assoc]

theorem test_compl_mul_whileDo (b : B) (p : K) : t bᶜ * whileDo b p = t bᶜ := by
  rw [whileDo_unroll, ite, mul_one, mul_add, ← mul_assoc, test_mul_test, compl_inf_eq_bot,
    test_bot, zero_mul, zero_add, test_mul_test, inf_idem]

/-- Running a loop twice is the same as running it once. -/
theorem whileDo_mul_whileDo (b : B) (p : K) : whileDo b p * whileDo b p = whileDo b p := by
  conv_lhs => arg 1; rw [whileDo]
  rw [mul_assoc, test_compl_mul_whileDo, whileDo]

/-- A loop nested at the end of a loop body can be merged into a single loop. -/
theorem whileDo_denest (b c : B) (p q : K) :
    whileDo b (p * whileDo c q) = ite b (p * whileDo (b ⊔ c) (ite c q p)) 1 := by
  set u := t c * q with hu
  set v := t cᶜ * t b * p with hv
  have hbody : t (b ⊔ c) * ite c q p = u + v := by
    have h1 : (b ⊔ c) ⊓ c = c := inf_eq_right.2 le_sup_right
    have h2 : (b ⊔ c) ⊓ cᶜ = cᶜ ⊓ b := by
      rw [inf_sup_right, inf_compl_eq_bot, sup_bot_eq, inf_comm]
    rw [ite, mul_add, ← mul_assoc, ← mul_assoc, test_mul_test, test_mul_test, h1, h2, test_inf,
      ← hu, ← hv]
  have hbody' : t b * (p * whileDo c q) = t b * p * u∗ * t cᶜ := by
    simp only [whileDo, ← hu, mul_assoc]
  have hloop : (t b * p * u∗ * t cᶜ) * (t b * p * u∗ * t cᶜ)∗ =
      t b * p * (u + v)∗ * t cᶜ := by
    rw [add_kstar, mul_assoc (t b * p * u∗), ← kstar_mul_eq_mul_kstar]
    have : t cᶜ * (t b * p * u∗) = v * u∗ := by simp only [hv, mul_assoc]
    rw [this]
    simp only [mul_assoc]
  have hexit : t cᶜ * t bᶜ = t (b ⊔ c)ᶜ := by rw [test_mul_test, compl_sup, inf_comm]
  rw [ite, mul_one]
  conv_lhs => rw [whileDo, hbody', ← one_add_mul_kstar, add_mul, one_mul, hloop]
  rw [whileDo, hbody, add_comm]
  simp only [mul_assoc, hexit]

/-- The Hoare triple `{b} p {c}`: no run of `p` starts in `b` and ends outside `c`. -/
def Hoare (b : B) (p : K) (c : B) : Prop := t b * p * t cᶜ = 0

namespace Hoare

theorem skip (b : B) : Hoare b (1 : K) b := by
  rw [Hoare, mul_one, test_mul_test_compl]

theorem abort (b c : B) : Hoare b (0 : K) c := by
  rw [Hoare, mul_zero, zero_mul]

theorem seq {b c d : B} {p q : K} (hp : Hoare b p c) (hq : Hoare c q d) :
    Hoare b (p * q) d := by
  unfold Hoare at *
  calc t b * (p * q) * t dᶜ = t b * p * (t c + t cᶜ) * q * t dᶜ := by
        rw [test_add_test_compl, mul_one]
        simp only [mul_assoc]
    _ = t b * p * (t c * q * t dᶜ) + t b * p * t cᶜ * q * t dᶜ := by
        simp only [mul_add, add_mul, mul_assoc]
    _ = 0 := by rw [hp, hq, mul_zero, zero_mul, zero_mul, add_zero]

theorem ite {a b c : B} {p q : K} (hp : Hoare (a ⊓ b) p c) (hq : Hoare (a ⊓ bᶜ) q c) :
    Hoare a (ite b p q) c := by
  unfold Hoare at *
  rw [KleeneAlgebraWithTests.ite, mul_add, add_mul, ← mul_assoc, ← mul_assoc, test_mul_test,
    test_mul_test, hp, hq, add_zero]

/-- The loop rule, with invariant `i`. -/
theorem whileDo {i b : B} {p : K} (hp : Hoare (i ⊓ b) p i) :
    Hoare i (whileDo b p) (i ⊓ bᶜ) := by
  unfold Hoare at *
  set x := t i with hx
  set y := t b * p with hy
  have hxy : x * y * t iᶜ = 0 := by rw [hx, hy, ← mul_assoc, test_mul_test, hp]
  have hinv : x * y = x * y * x := by
    conv_lhs => rw [← mul_one (x * y), ← test_add_test_compl (K := K) i, mul_add, hxy, add_zero]
  have hstar : x * y∗ ≤ y∗ * x := by
    have h : x * y∗ ≤ (x * y)∗ * x := by
      refine mul_kstar_le (le_mul_of_one_le_left' one_le_kstar) ?_
      calc (x * y)∗ * x * y = (x * y)∗ * (x * y) := mul_assoc _ _ _
        _ = (x * y)∗ * (x * y * x) := congrArg _ hinv
        _ = (x * y)∗ * (x * y) * x := (mul_assoc _ _ _).symm
        _ ≤ (x * y)∗ * x := mul_le_mul_left kstar_mul_le_kstar x
    refine h.trans (mul_le_mul_left (kstar_mono ?_) x)
    exact (mul_le_mul_left (test_le_one i) y).trans_eq (one_mul y)
  refine le_antisymm ?_ zero_le
  have hexit : x * t bᶜ * t (i ⊓ bᶜ)ᶜ = 0 := by
    rw [hx, test_mul_test, test_mul_test_compl]
  calc x * KleeneAlgebraWithTests.whileDo b p * t (i ⊓ bᶜ)ᶜ
      = x * y∗ * t bᶜ * t (i ⊓ bᶜ)ᶜ := by
        simp only [KleeneAlgebraWithTests.whileDo, ← hy, mul_assoc]
    _ ≤ y∗ * x * t bᶜ * t (i ⊓ bᶜ)ᶜ := mul_le_mul_left (mul_le_mul_left hstar _) _
    _ = 0 := by rw [mul_assoc y∗, mul_assoc y∗, hexit, mul_zero]

theorem consequence {b b' c c' : B} {p : K} (h : Hoare b p c) (hb : b' ≤ b) (hc : c ≤ c') :
    Hoare b' p c' := by
  have hb' : t b' = t b' * t b := by rw [test_mul_test, inf_eq_left.2 hb]
  have hc' : t c'ᶜ = t cᶜ * t c'ᶜ := by
    rw [test_mul_test, inf_eq_right.2 (compl_le_compl hc)]
  unfold Hoare at *
  rw [hb', hc']
  calc t b' * t b * p * (t cᶜ * t c'ᶜ) = t b' * (t b * p * t cᶜ) * t c'ᶜ := by
        simp only [mul_assoc]
    _ = 0 := by rw [h, mul_zero, zero_mul]

end Hoare

end KleeneAlgebraWithTests

namespace RelationKleene

variable {α : Type*}

/-- The test of a set of states: stay where you are, if the state belongs to the set. -/
def testRel (s : Set α) : SetRel α α := {p | p.1 = p.2 ∧ p.1 ∈ s}

theorem mem_testRel {s : Set α} {x y : α} : (x, y) ∈ testRel s ↔ x = y ∧ x ∈ s := Iff.rfl

/-- The relational model of Kleene algebra with tests. -/
scoped instance : KleeneAlgebraWithTests (Set α) (SetRel α α) :=
  { (inferInstance : KleeneAlgebra (SetRel α α)) with
    test := testRel
    test_bot := by
      ext ⟨x, y⟩
      exact ⟨fun h ↦ h.2.elim, fun h ↦ h.elim⟩
    test_top := by
      ext ⟨x, y⟩
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩
    test_sup := fun s u ↦ by
      ext ⟨x, y⟩
      exact and_or_left
    test_inf := fun s u ↦ by
      ext ⟨x, y⟩
      constructor
      · rintro ⟨h, hs, hu⟩
        change x = y at h
        subst h
        exact ⟨x, ⟨rfl, hs⟩, rfl, hu⟩
      · rintro ⟨z, ⟨h, hs⟩, h', hu⟩
        change x = z at h
        change z = y at h'
        subst h h'
        exact ⟨rfl, hs, hu⟩ }

end RelationKleene

end LeanLab
