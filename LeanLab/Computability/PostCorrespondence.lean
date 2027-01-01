/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import Mathlib

/-!
# String rewriting as a correspondence problem

Given tiles with a top and a bottom word, and two words `s` and `t`, ask for a sequence of tiles
`I` with `s ++ bottom I = top I ++ t`. This is Post's correspondence problem with a start and an end
word.

* `Correspondence.solvable_iff`: rewriting `u` to `v` in a string rewriting system is such a
  problem. The tiles depend only on the rules, and `u` and `v` only enter through `s` and `t`.
-/

namespace LeanLab

/-- There are tiles that, placed after `s` on one side and before `t` on the other, give the same
word. -/
def Correspondence {ι γ : Type*} (top bot : ι → List γ) (s t : List γ) : Prop :=
  ∃ I : List ι, s ++ I.flatMap bot = I.flatMap top ++ t

variable {β : Type*} {rules : Set (List β × List β)}

/-- One step of string rewriting: replace a factor by the other side of a rule. -/
def Rewrite (rules : Set (List β × List β)) (u v : List β) : Prop :=
  ∃ p l r q, (l, r) ∈ rules ∧ u = p ++ l ++ q ∧ v = p ++ r ++ q

namespace Correspondence

/-- The tiles: copy one letter, where `none` separates the end of the word from its start, or apply
a rule. -/
def top : Option β ⊕ rules → List (Option β)
  | .inl x => [x]
  | .inr r => r.val.1.map some

/-- The bottom words of the tiles. -/
def bot : Option β ⊕ rules → List (Option β)
  | .inl x => [x]
  | .inr r => r.val.2.map some

/-- A word followed by the separator. -/
def marked (u : List β) : List (Option β) := u.map some ++ [none]

private theorem split_prefix (l a : List β) (x y : List (Option β))
    (h : l.map some ++ x = a.map some ++ none :: y) :
    ∃ a', a = l ++ a' ∧ x = a'.map some ++ none :: y := by
  induction l generalizing a with
  | nil => exact ⟨a, rfl, h⟩
  | cons c l ih =>
    cases a with
    | nil => simp at h
    | cons d a =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at h
      obtain ⟨a', rfl, hx⟩ := ih a h.2
      exact ⟨a', by rw [h.1, List.cons_append], hx⟩

/-- A state of a solution is a rotation `a # b` of the word `b ++ a`. -/
private theorem sound (v : List β) (I : List (Option β ⊕ rules)) (a b : List β)
    (h : (a.map some ++ none :: b.map some) ++ I.flatMap bot = I.flatMap top ++ marked v) :
    Relation.ReflTransGen (Rewrite rules) (b ++ a) v := by
  induction I generalizing a b with
  | nil =>
    rw [List.flatMap_nil, List.flatMap_nil, List.append_nil, List.nil_append, marked] at h
    obtain ⟨a', ha, hx⟩ := split_prefix v a [none] (b.map some) h.symm
    cases a' with
    | nil =>
      have hb : b = [] := List.map_eq_nil_iff.1 (List.cons.inj hx).2.symm
      rw [ha, hb, List.append_nil, List.nil_append]
    | cons c a' =>
      have := congrArg List.length hx
      simp at this
  | cons i I ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc (top i), List.append_assoc,
      List.cons_append] at h
    rcases i with (_ | c) | r
    · -- copy the separator
      cases a with
      | cons d a => simp [top] at h
      | nil =>
        simp only [top, bot, List.map_nil, List.nil_append, List.cons_append,
          List.cons.injEq, true_and] at h
        rw [List.append_nil]
        exact ih b [] (by simpa using h)
    · -- copy a letter
      obtain ⟨a', rfl, h'⟩ := split_prefix [c] a _ _ h.symm
      have := ih a' (b ++ [c]) (by simpa [bot] using h'.symm)
      simpa using this
    · -- apply a rule
      obtain ⟨a', rfl, h'⟩ := split_prefix r.val.1 a _ _ h.symm
      have := ih a' (b ++ r.val.2) (by simpa [bot] using h'.symm)
      refine Relation.ReflTransGen.head ?_ this
      exact ⟨b, r.val.1, r.val.2, a', r.property, by simp, by simp⟩

private abbrev Reach (rules : Set (List β × List β)) (s t : List (Option β)) : Prop :=
  Correspondence (top (rules := rules)) bot s t

private theorem Reach.trans {s t w : List (Option β)} (h : Reach rules s t)
    (h' : Reach rules t w) : Reach rules s w := by
  obtain ⟨I, h⟩ := h
  obtain ⟨J, h'⟩ := h'
  refine ⟨I ++ J, ?_⟩
  rw [List.flatMap_append, List.flatMap_append, ← List.append_assoc, h, List.append_assoc, h',
    List.append_assoc]

private theorem rotate (a c : List (Option β)) : Reach rules (a ++ c) (c ++ a) := by
  refine ⟨a.map Sum.inl, ?_⟩
  have htop : (a.map Sum.inl).flatMap (top (rules := rules)) = a := by
    induction a with
    | nil => rfl
    | cons x a ih => simp [top, ih]
  have hbot : (a.map Sum.inl).flatMap (bot (rules := rules)) = a := by
    clear htop
    induction a with
    | nil => rfl
    | cons x a ih => simp [bot, ih]
  rw [htop, hbot, List.append_assoc]

private theorem apply_rule {l r : List β} (h : (l, r) ∈ rules) (c : List (Option β)) :
    Reach rules (l.map some ++ c) (c ++ r.map some) :=
  ⟨[.inr ⟨(l, r), h⟩], by simp [top, bot]⟩

private theorem complete {u v : List β} (h : Relation.ReflTransGen (Rewrite rules) u v) :
    Reach rules (marked u) (marked v) := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | tail _ hstep ih =>
    obtain ⟨p, l, r, q, hr, rfl, rfl⟩ := hstep
    refine ih.trans ?_
    have h₁ := rotate (rules := rules) (p.map some) (l.map some ++ marked q)
    have h₂ := apply_rule hr (marked q ++ p.map some)
    have h₃ := rotate (rules := rules) (marked q) ((p ++ r).map some)
    simp only [marked, List.map_append, List.append_assoc] at h₁ h₂ h₃ ⊢
    exact h₁.trans (h₂.trans h₃)

/-- String rewriting is a correspondence problem. -/
theorem solvable_iff (u v : List β) :
    Correspondence (top (rules := rules)) bot (marked u) (marked v) ↔
      Relation.ReflTransGen (Rewrite rules) u v := by
  refine ⟨fun ⟨I, h⟩ ↦ ?_, complete⟩
  exact sound v I u [] h

end Correspondence

end LeanLab
