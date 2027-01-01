/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import LeanLab.Algebra.Kleene.GuardedString

/-!
# Relational models and guarded strings prove the same equations

Expressions of Kleene algebra with tests denote a language of guarded strings, and a relation in
every model where each state satisfies an atom.

* `KATExpr.mem_rel`: the relation of an expression is the union of the paths of its strings.
* `KATExpr.rel_le_iff`, `KATExpr.rel_eq_iff`: an inclusion or equation holds in all relational
  models exactly when it holds for the languages.

This is one half of Kozen and Smith's completeness theorem. The other half, that the axioms prove
every equation between languages, is not formalised.
-/

open Computability
open scoped LeanLab.RelationKleene LeanLab.GuardedKleene

universe u v

namespace LeanLab

/-- Expressions of Kleene algebra with tests, over atoms `α` and actions `A`. A test is a set of
atoms. -/
inductive KATExpr (α : Type u) (A : Type v) : Type (max u v) where
  /-- An action. -/
  | act (a : A)
  /-- A test. -/
  | test (s : Set α)
  /-- Choice. -/
  | add (e f : KATExpr α A)
  /-- Composition. -/
  | mul (e f : KATExpr α A)
  /-- Iteration. -/
  | star (e : KATExpr α A)

namespace KATExpr

variable {α : Type u} {A : Type v} {W : Type*}

/-- The guarded strings of an expression. -/
def lang : KATExpr α A → Set (GuardedString α A)
  | .act a => {g | ∃ x y, g = ⟨x, [(a, y)]⟩}
  | .test s => GuardedKleene.testSet s
  | .add e f => e.lang + f.lang
  | .mul e f => e.lang * f.lang
  | .star e => (e.lang)∗

/-- The relation of an expression, when `obs` says which atom each state satisfies. -/
def rel (act : A → SetRel W W) (obs : W → α) : KATExpr α A → SetRel W W
  | .act a => act a
  | .test s => RelationKleene.testRel (obs ⁻¹' s)
  | .add e f => e.rel act obs + f.rel act obs
  | .mul e f => e.rel act obs * f.rel act obs
  | .star e => (e.rel act obs)∗

/-- There is a path from `x` to `y` that performs the actions and meets the atoms of the list. -/
def steps (act : A → SetRel W W) (obs : W → α) : List (A × α) → W → W → Prop
  | [], x, y => x = y
  | (a, b) :: l, x, y => ∃ z, (x, z) ∈ act a ∧ obs z = b ∧ steps act obs l z y

/-- There is a path from `x` to `y` that follows the guarded string. -/
def path (act : A → SetRel W W) (obs : W → α) (g : GuardedString α A) (x y : W) : Prop :=
  obs x = g.head ∧ steps act obs g.tail x y

variable {act : A → SetRel W W} {obs : W → α}

private theorem steps_append (l m : List (A × α)) (x y : W) :
    steps act obs (l ++ m) x y ↔ ∃ z, steps act obs l x z ∧ steps act obs m z y := by
  induction l generalizing x with
  | nil => exact ⟨fun h ↦ ⟨x, rfl, h⟩, fun ⟨_, h, h'⟩ ↦ (show x = _ from h) ▸ h'⟩
  | cons s l ih =>
    constructor
    · rintro ⟨w, h, hw, hs⟩
      obtain ⟨z, h₁, h₂⟩ := (ih w).1 hs
      exact ⟨z, ⟨w, h, hw, h₁⟩, h₂⟩
    · rintro ⟨z, ⟨w, h, hw, h₁⟩, h₂⟩
      exact ⟨w, h, hw, (ih w).2 ⟨z, h₁, h₂⟩⟩

/-- A path ends in a state satisfying the last atom of the string. -/
private theorem obs_of_steps (l : List (A × α)) (x y : W) (h : steps act obs l x y) :
    obs y = (l.map Prod.snd).getLastD (obs x) := by
  induction l generalizing x with
  | nil => exact congrArg obs (show x = y from h).symm
  | cons s l ih =>
    obtain ⟨z, -, hz, hs⟩ := h
    rw [List.map_cons, List.getLastD_cons, ← hz]
    exact ih z hs

private theorem obs_of_path {g : GuardedString α A} {x y : W} (h : path act obs g x y) :
    obs y = g.last := by
  rw [GuardedString.last, ← h.1]
  exact obs_of_steps _ _ _ h.2

private theorem path_atom (a : α) (x y : W) :
    path act obs (GuardedString.atom a) x y ↔ obs x = a ∧ x = y := Iff.rfl

/-- The union of the paths of the strings of a language. -/
private def paths (act : A → SetRel W W) (obs : W → α) (L : Set (GuardedString α A)) :
    SetRel W W :=
  {p | ∃ g ∈ L, path act obs g p.1 p.2}

private theorem paths_mul (L M : Set (GuardedString α A)) :
    paths act obs (L * M) = paths act obs L * paths act obs M := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨_, ⟨g, hg, k, hk, hgk, rfl⟩, hx, hs⟩
    obtain ⟨z, h₁, h₂⟩ := (steps_append _ _ _ _).1 hs
    have hg₁ : path act obs g x z := ⟨hx, h₁⟩
    have hz : obs z = k.head := (obs_of_path hg₁).trans hgk
    exact RelationKleene.mem_mul.2 ⟨z, ⟨g, hg, hx, h₁⟩, k, hk, hz, h₂⟩
  · intro h
    obtain ⟨z, ⟨g, hg, h₁⟩, k, hk, h₂⟩ := RelationKleene.mem_mul.1 h
    refine ⟨g.fuse k, ⟨g, hg, k, hk, ?_, rfl⟩, h₁.1, (steps_append _ _ _ _).2 ⟨z, h₁.2, h₂.2⟩⟩
    exact (obs_of_path h₁).symm.trans h₂.1

private theorem paths_one :
    paths act obs (1 : Set (GuardedString α A)) = 1 := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨_, ⟨a, -, rfl⟩, h⟩
    exact ((path_atom _ _ _).1 h).2
  · intro h
    exact ⟨GuardedString.atom (obs x), ⟨_, trivial, rfl⟩, rfl, h⟩

private theorem paths_pow (L : Set (GuardedString α A)) (n : ℕ) :
    paths act obs (L ^ n) = paths act obs L ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, paths_one]
  | succ n ih => rw [pow_succ, pow_succ, paths_mul, ih]

private theorem paths_kstar (L : Set (GuardedString α A)) :
    paths act obs L∗ = (paths act obs L)∗ := by
  have hstar : L∗ = ⋃ n : ℕ, L ^ n := rfl
  ext ⟨x, y⟩
  rw [RelationKleene.mem_kstar_iff_exists_pow]
  simp only [← paths_pow, hstar]
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hg
    exact ⟨n, g, hn, h⟩
  · rintro ⟨n, g, hg, h⟩
    exact ⟨g, Set.mem_iUnion.2 ⟨n, hg⟩, h⟩

private theorem rel_eq_paths (e : KATExpr α A) : e.rel act obs = paths act obs e.lang := by
  induction e with
  | act a =>
    ext ⟨x, y⟩
    constructor
    · intro h
      exact ⟨⟨obs x, [(a, obs y)]⟩, ⟨_, _, rfl⟩, rfl, y, h, rfl, rfl⟩
    · rintro ⟨_, ⟨b, c, rfl⟩, -, z, h, -, hz⟩
      exact (show z = y from hz) ▸ h
  | test s =>
    ext ⟨x, y⟩
    constructor
    · rintro ⟨h, hs⟩
      exact ⟨GuardedString.atom (obs x), ⟨_, hs, rfl⟩, rfl, h⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
      obtain ⟨hx, hxy⟩ := (path_atom _ _ _).1 h
      exact ⟨hxy, show obs x ∈ s from hx ▸ ha⟩
  | add e f ihe ihf =>
    rw [rel, lang, ihe, ihf]
    ext p
    constructor
    · rintro (⟨g, hg, h⟩ | ⟨g, hg, h⟩)
      exacts [⟨g, Or.inl hg, h⟩, ⟨g, Or.inr hg, h⟩]
    · rintro ⟨g, hg | hg, h⟩
      exacts [Or.inl ⟨g, hg, h⟩, Or.inr ⟨g, hg, h⟩]
  | mul e f ihe ihf => rw [rel, lang, paths_mul, ihe, ihf]
  | star e ih => rw [rel, lang, paths_kstar, ih]

/-- The relation of an expression is the union of the paths of its guarded strings. -/
theorem mem_rel {e : KATExpr α A} {x y : W} :
    (x, y) ∈ e.rel act obs ↔ ∃ g ∈ e.lang, path act obs g x y := by
  rw [rel_eq_paths]
  exact Iff.rfl

/-! ## The model of guarded strings as states -/

/-- In this model an action appends itself and any atom. -/
private def traceAct (a : A) : SetRel (GuardedString α A) (GuardedString α A) :=
  {p | ∃ b, p.2 = ⟨p.1.head, p.1.tail ++ [(a, b)]⟩}

private theorem last_snoc (w : GuardedString α A) (a : A) (b : α) :
    (⟨w.head, w.tail ++ [(a, b)]⟩ : GuardedString α A).last = b := by
  simp [GuardedString.last]

private theorem steps_trace (l : List (A × α)) (w : GuardedString α A) :
    steps traceAct GuardedString.last l w ⟨w.head, w.tail ++ l⟩ := by
  induction l generalizing w with
  | nil => simp [steps]
  | cons s l ih =>
    refine ⟨⟨w.head, w.tail ++ [s]⟩, ⟨s.2, rfl⟩, last_snoc _ _ _, ?_⟩
    simpa using ih ⟨w.head, w.tail ++ [s]⟩

private theorem eq_of_steps_trace (l : List (A × α)) (w v : GuardedString α A)
    (h : steps traceAct GuardedString.last l w v) : v = ⟨w.head, w.tail ++ l⟩ := by
  induction l generalizing w with
  | nil => simp [show w = v from h]
  | cons s l ih =>
    obtain ⟨z, ⟨b, hb⟩, hz, hs⟩ := h
    have hbs : b = s.2 := by
      rw [show z = _ from hb, last_snoc] at hz
      exact hz
    rw [ih z hs, show z = _ from hb, hbs]
    simp

/-- A guarded string belongs to an expression exactly when the model of traces can perform it. -/
private theorem mem_lang_iff (e : KATExpr α A) (g : GuardedString α A) :
    g ∈ e.lang ↔ (GuardedString.atom g.head, g) ∈ e.rel traceAct GuardedString.last := by
  rw [mem_rel]
  constructor
  · exact fun hg ↦ ⟨g, hg, rfl, steps_trace g.tail (GuardedString.atom g.head)⟩
  · rintro ⟨k, hk, h₁, h₂⟩
    have := eq_of_steps_trace _ _ _ h₂
    have hkg : k = g := by
      obtain ⟨b, l⟩ := k
      obtain rfl : g.head = b := h₁
      exact this.symm
    exact hkg ▸ hk

/-- An inclusion holds in all relational models exactly when it holds for guarded strings. -/
theorem rel_le_iff (e f : KATExpr α A) :
    (∀ (W : Type (max u v)) (act : A → SetRel W W) (obs : W → α),
      e.rel act obs ≤ f.rel act obs) ↔ e.lang ⊆ f.lang := by
  constructor
  · intro h g hg
    rw [mem_lang_iff] at hg ⊢
    exact h _ _ _ hg
  · intro h W act obs ⟨x, y⟩ hp
    obtain ⟨g, hg, hpath⟩ := mem_rel.1 hp
    exact mem_rel.2 ⟨g, h hg, hpath⟩

/-- An equation holds in all relational models exactly when it holds for guarded strings. -/
theorem rel_eq_iff (e f : KATExpr α A) :
    (∀ (W : Type (max u v)) (act : A → SetRel W W) (obs : W → α),
      e.rel act obs = f.rel act obs) ↔ e.lang = f.lang := by
  rw [Set.Subset.antisymm_iff, ← rel_le_iff, ← rel_le_iff]
  exact ⟨fun h ↦ ⟨fun W a o ↦ (h W a o).le, fun W a o ↦ (h W a o).ge⟩,
    fun h W a o ↦ le_antisymm (h.1 W a o) (h.2 W a o)⟩

end KATExpr

end LeanLab
