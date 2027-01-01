/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import LeanLab.Computability.PostCorrespondence

/-!
# Halting of Turing machines as string rewriting

A configuration of a Turing machine is a word, and each step of the machine is a rewrite of it.
After halting, the word can be erased down to a single letter.

* `TuringRewriting.halts_iff`: a machine halts on an input exactly when the word of the initial
  configuration rewrites to that letter.
* `TuringRewriting.finite_rules`: the rules are finitely many.
-/

open Turing

namespace LeanLab.TuringRewriting

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] {M : TM0.Machine Γ Λ} {S : Set Λ}

/-- The letters: the two ends of the tape, a mark that the machine halted, a cell of the tape, and
the cell under the head together with the state. -/
inductive Sym (Γ : Type*) (S : Type*) where
  | left
  | right
  | done
  | cell (a : Γ)
  | head (q : S) (a : Γ)

instance [Finite Γ] {T : Type*} [Finite T] : Finite (Sym Γ T) := by
  refine Finite.of_surjective
    (α := Unit ⊕ Unit ⊕ Unit ⊕ Γ ⊕ T × Γ) (fun x ↦ match x with
      | .inl _ => .left
      | .inr (.inl _) => .right
      | .inr (.inr (.inl _)) => .done
      | .inr (.inr (.inr (.inl a))) => .cell a
      | .inr (.inr (.inr (.inr p))) => .head p.1 p.2) fun y ↦ ?_
  cases y with
  | left => exact ⟨.inl (), rfl⟩
  | right => exact ⟨.inr (.inl ()), rfl⟩
  | done => exact ⟨.inr (.inr (.inl ())), rfl⟩
  | cell a => exact ⟨.inr (.inr (.inr (.inl a))), rfl⟩
  | head q a => exact ⟨.inr (.inr (.inr (.inr (q, a)))), rfl⟩

open LeanLab.TuringRewriting.Sym

/-- The rewrite rules of a machine whose states stay in `S`. -/
inductive Rule (M : TM0.Machine Γ Λ) (S : Set Λ) : List (Sym Γ S) → List (Sym Γ S) → Prop
  | halt (q : S) (a : Γ) (h : M q.val a = none) : Rule M S [head q a] [done]
  | write (q q' : S) (a b : Γ) (h : M q.val a = some (q'.val, .write b)) :
      Rule M S [head q a] [head q' b]
  | right (q q' : S) (a c : Γ) (h : M q.val a = some (q'.val, .move .right)) :
      Rule M S [head q a, cell c] [cell a, head q' c]
  | rightEnd (q q' : S) (a : Γ) (h : M q.val a = some (q'.val, .move .right)) :
      Rule M S [head q a, .right] [cell a, head q' default, .right]
  | left (q q' : S) (a c : Γ) (h : M q.val a = some (q'.val, .move .left)) :
      Rule M S [cell c, head q a] [head q' c, cell a]
  | leftEnd (q q' : S) (a : Γ) (h : M q.val a = some (q'.val, .move .left)) :
      Rule M S [.left, head q a] [.left, head q' default, cell a]
  | eraseBefore (x : Sym Γ S) : Rule M S [x, done] [done]
  | eraseAfter (x : Sym Γ S) : Rule M S [done, x] [done]

/-- The rules as a set of pairs. -/
def rules (M : TM0.Machine Γ Λ) (S : Set Λ) : Set (List (Sym Γ S) × List (Sym Γ S)) :=
  {p | Rule M S p.1 p.2}

theorem finite_rules [Finite Γ] (hS : S.Finite) : (rules M S).Finite := by
  have := hS.to_subtype
  refine Set.Finite.subset ((List.finite_length_le (Sym Γ S) 3).prod
    (List.finite_length_le (Sym Γ S) 3)) fun p hp ↦ ?_
  obtain ⟨l, r⟩ := p
  cases hp <;> exact ⟨by simp, by simp⟩

/-- The word of a configuration, with the cells to the left and to the right of the head. -/
def word (A : List Γ) (q : S) (a : Γ) (B : List Γ) : List (Sym Γ S) :=
  .left :: A.map cell ++ head q a :: (B.map cell ++ [.right])

/-- The word of the initial configuration. -/
def initWord (h : default ∈ S) (l : List Γ) : List (Sym Γ S) :=
  word [] ⟨default, h⟩ l.headI l.tail

private def Represents (w : List (Sym Γ S)) (c : TM0.Cfg Γ Λ) : Prop :=
  ∃ (A : List Γ) (q : S) (a : Γ) (B : List Γ), w = word A q a B ∧
    c = ⟨q.val, Tape.mk' (ListBlank.mk A.reverse) (ListBlank.mk (a :: B))⟩

private theorem step_eq (q : Λ) (L R : ListBlank Γ) (a : Γ) :
    TM0.step M ⟨q, Tape.mk' L (R.cons a)⟩ =
      (M q a).map fun p ↦ ⟨p.1, match p.2 with
        | .move d => (Tape.mk' L (R.cons a)).move d
        | .write b => (Tape.mk' L (R.cons a)).write b⟩ := by
  simp only [TM0.step, Tape.mk'_head, ListBlank.head_cons]
  rfl

private theorem mk_default : ListBlank.mk [(default : Γ)] = ListBlank.mk [] :=
  Quotient.sound' (Or.inr ⟨1, rfl⟩)

private abbrev Derives (M : TM0.Machine Γ Λ) (S : Set Λ) :=
  Relation.ReflTransGen (Rewrite (rules M S))

private theorem rewrite_of_rule {l r : List (Sym Γ S)} (h : Rule M S l r)
    (p q : List (Sym Γ S)) : Rewrite (rules M S) (p ++ l ++ q) (p ++ r ++ q) :=
  ⟨p, l, r, q, h, rfl, rfl⟩

private theorem erase (x y : List (Sym Γ S)) : Derives M S (x ++ done :: y) [done] := by
  induction x using List.reverseRecOn with
  | nil =>
    induction y with
    | nil => exact .refl
    | cons c y ih =>
      refine .head ?_ ih
      exact rewrite_of_rule (.eraseAfter c) [] y
  | append_singleton x c ih =>
    refine .head ?_ ih
    simpa using rewrite_of_rule (M := M) (.eraseBefore c) x y

/-- Each step of the machine is a rewrite of its word. -/
private theorem forward (ss : TM0.Supports M S) {w : List (Sym Γ S)} {c c' : TM0.Cfg Γ Λ}
    (hw : Represents w c) (hc : TM0.step M c = some c') :
    ∃ w', Represents w' c' ∧ Derives M S w w' := by
  obtain ⟨A, q, a, B, rfl, rfl⟩ := hw
  rw [← ListBlank.cons_mk, step_eq] at hc
  obtain ⟨⟨q', s⟩, hM, rfl⟩ := Option.map_eq_some_iff.1 hc
  have hq' : q' ∈ S := ss.2 hM q.property
  cases s with
  | write b =>
    refine ⟨word A ⟨q', hq'⟩ b B, ⟨A, _, b, B, rfl, ?_⟩, .single ?_⟩
    · dsimp only
      rw [Tape.write_mk', ListBlank.tail_cons, ListBlank.cons_mk]
    · simpa [word] using rewrite_of_rule (M := M) (.write q ⟨q', hq'⟩ a b hM)
        (.left :: A.map cell) (B.map cell ++ [.right])
  | move d =>
    cases d with
    | right =>
      cases B with
      | nil =>
        refine ⟨word (A ++ [a]) ⟨q', hq'⟩ default [], ⟨_, _, _, _, rfl, ?_⟩, .single ?_⟩
        · dsimp only
          rw [Tape.move_right_mk', ListBlank.head_cons, ListBlank.tail_cons, ListBlank.cons_mk,
            List.reverse_append, List.reverse_singleton, List.singleton_append, mk_default]
        · simpa [word] using rewrite_of_rule (M := M) (.rightEnd q ⟨q', hq'⟩ a hM)
            (.left :: A.map cell) []
      | cons b B =>
        refine ⟨word (A ++ [a]) ⟨q', hq'⟩ b B, ⟨_, _, _, _, rfl, ?_⟩, .single ?_⟩
        · dsimp only
          rw [Tape.move_right_mk', ListBlank.head_cons, ListBlank.tail_cons, ListBlank.cons_mk,
            List.reverse_append, List.reverse_singleton, List.singleton_append]
        · simpa [word] using rewrite_of_rule (M := M) (.right q ⟨q', hq'⟩ a b hM)
            (.left :: A.map cell) (B.map cell ++ [.right])
    | left =>
      rcases List.eq_nil_or_concat A with rfl | ⟨A, b, rfl⟩
      · refine ⟨word [] ⟨q', hq'⟩ default (a :: B), ⟨_, _, _, _, rfl, ?_⟩, .single ?_⟩
        · dsimp only
          rw [Tape.move_left_mk', List.reverse_nil, ListBlank.cons_mk]
          rfl
        · simpa [word] using rewrite_of_rule (M := M) (.leftEnd q ⟨q', hq'⟩ a hM)
            [] (B.map cell ++ [.right])
      · refine ⟨word A ⟨q', hq'⟩ b (a :: B), ⟨_, _, _, _, rfl, ?_⟩, .single ?_⟩
        · dsimp only
          rw [List.concat_eq_append, List.reverse_append, List.reverse_singleton,
            List.singleton_append, ← ListBlank.cons_mk b, Tape.move_left_mk', ListBlank.head_cons,
            ListBlank.tail_cons, ListBlank.cons_mk a, ListBlank.cons_mk]
        · simpa [word] using rewrite_of_rule (M := M) (.left q ⟨q', hq'⟩ a b hM)
            (.left :: A.map cell) (B.map cell ++ [.right])

/-- Is this the letter under the head? -/
private def IsHead {T : Type*} : Sym Γ T → Prop
  | head _ _ => True
  | _ => False

private theorem unique_head {α : Type*} (P : α → Prop) (x y p s : List α) (h k : α)
    (hx : ∀ z ∈ x, ¬P z) (hy : ∀ z ∈ y, ¬P z) (hk : P k) (e : x ++ h :: y = p ++ k :: s) :
    p = x ∧ k = h ∧ s = y := by
  induction x generalizing p with
  | nil =>
    cases p with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact ⟨rfl, rfl, rfl⟩
    | cons c p =>
      injection e with _ e'
      subst e'
      exact (hy k (by simp) hk).elim
  | cons d x ih =>
    cases p with
    | nil =>
      obtain ⟨rfl, -⟩ := List.cons.inj e
      exact (hx d List.mem_cons_self hk).elim
    | cons c p =>
      injection e with hdc e'
      subst hdc
      obtain ⟨rfl, h₁, h₂⟩ := ih p (fun z hz ↦ hx z (List.mem_cons_of_mem _ hz)) e'
      exact ⟨rfl, h₁, h₂⟩

/-- A rewrite of the word of a configuration is a step of the machine, or the machine has
halted. -/
private theorem backward {w w' : List (Sym Γ S)} {c : TM0.Cfg Γ Λ} (hw : Represents w c)
    (h : Rewrite (rules M S) w w') :
    TM0.step M c = none ∨ ∃ c', TM0.step M c = some c' ∧ Represents w' c' := by
  obtain ⟨A, q, a, B, rfl, rfl⟩ := hw
  obtain ⟨p, l, r, s, hr, hw, rfl⟩ := h
  rw [← ListBlank.cons_mk, step_eq]
  have hdone : done ∉ word A q a B := by simp [word]
  have hpre : ∀ z ∈ (.left :: A.map cell : List (Sym Γ S)), ¬IsHead z := fun z hz h ↦ by
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hz
      exact h
  have hpost : ∀ z ∈ (B.map cell ++ [.right] : List (Sym Γ S)), ¬IsHead z := fun z hz h ↦ by
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hz
      exact h
    · obtain rfl := List.mem_singleton.1 hz
      exact h
  have key : ∀ (p' s' : List (Sym Γ S)) (q₀ : S) (a₀ : Γ),
      word A q a B = p' ++ head q₀ a₀ :: s' →
        p' = .left :: A.map cell ∧ q₀ = q ∧ a₀ = a ∧ s' = B.map cell ++ [.right] := by
    intro p' s' q₀ a₀ e
    obtain ⟨h₁, h₂, h₃⟩ := unique_head IsHead _ _ _ _ _ (head q₀ a₀) hpre hpost trivial e
    injection h₂ with h₄ h₅
    exact ⟨h₁, h₄, h₅, h₃⟩
  replace hr : Rule M S l r := hr
  cases hr with
  | halt q₀ a₀ hM =>
    obtain ⟨-, rfl, rfl, -⟩ := key p s q₀ a₀ (by simpa using hw)
    exact Or.inl (by rw [hM]; rfl)
  | write q₀ q' a₀ b hM =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := key p s q₀ a₀ (by simpa using hw)
    refine Or.inr ⟨_, by rw [hM]; rfl, A, q', b, B, by simp [word], ?_⟩
    dsimp only
    rw [Tape.write_mk', ListBlank.tail_cons, ListBlank.cons_mk]
  | right q₀ q' a₀ b hM =>
    obtain ⟨rfl, rfl, rfl, hs⟩ := key p (cell b :: s) q₀ a₀ (by simpa using hw)
    cases B with
    | nil => simp at hs
    | cons b' B =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, cell.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      refine Or.inr ⟨_, by rw [hM]; rfl, A ++ [a₀], q', b, B, by simp [word], ?_⟩
      dsimp only
      rw [Tape.move_right_mk', ListBlank.head_cons, ListBlank.tail_cons, ListBlank.cons_mk,
        List.reverse_append, List.reverse_singleton, List.singleton_append]
  | rightEnd q₀ q' a₀ hM =>
    obtain ⟨rfl, rfl, rfl, hs⟩ := key p (.right :: s) q₀ a₀ (by simpa using hw)
    cases B with
    | cons b' B => simp at hs
    | nil =>
      simp only [List.map_nil, List.nil_append, List.cons.injEq, true_and] at hs
      subst hs
      refine Or.inr ⟨_, by rw [hM]; rfl, A ++ [a₀], q', default, [], by simp [word], ?_⟩
      dsimp only
      rw [Tape.move_right_mk', ListBlank.head_cons, ListBlank.tail_cons, ListBlank.cons_mk,
        List.reverse_append, List.reverse_singleton, List.singleton_append, mk_default]
  | left q₀ q' a₀ b hM =>
    obtain ⟨hp, rfl, rfl, rfl⟩ := key (p ++ [cell b]) s q₀ a₀ (by simpa using hw)
    rcases List.eq_nil_or_concat A with rfl | ⟨A, b', rfl⟩
    · cases p <;> simp at hp
    · rw [List.concat_eq_append, List.map_append, ← List.cons_append] at hp
      obtain ⟨rfl, h⟩ := List.append_inj' hp rfl
      obtain rfl : b = b' := by simpa using h
      refine Or.inr ⟨_, by rw [hM]; rfl, A, q', b, a₀ :: B, by simp [word], ?_⟩
      dsimp only
      rw [List.concat_eq_append, List.reverse_append, List.reverse_singleton,
        List.singleton_append, ← ListBlank.cons_mk b, Tape.move_left_mk', ListBlank.head_cons,
        ListBlank.tail_cons, ListBlank.cons_mk a₀, ListBlank.cons_mk]
  | leftEnd q₀ q' a₀ hM =>
    obtain ⟨hp, rfl, rfl, rfl⟩ := key (p ++ [.left]) s q₀ a₀ (by simpa using hw)
    rcases List.eq_nil_or_concat A with rfl | ⟨A, b', rfl⟩
    · obtain rfl : p = [] := by
        cases p with
        | nil => rfl
        | cons x p => simp at hp
      refine Or.inr ⟨_, by rw [hM]; rfl, [], q', default, a₀ :: B, by simp [word], ?_⟩
      dsimp only
      rw [Tape.move_left_mk', List.reverse_nil, ListBlank.cons_mk]
      rfl
    · rw [List.concat_eq_append, List.map_append, ← List.cons_append] at hp
      have h := (List.append_inj' hp rfl).2
      simp at h
  | eraseBefore x => exact (hdone (by rw [hw]; simp)).elim
  | eraseAfter x => exact (hdone (by rw [hw]; simp)).elim

/-- A machine halts exactly when the word of its initial configuration can be erased. -/
theorem halts_iff (ss : TM0.Supports M S) (l : List Γ) :
    (TM0.eval M l).Dom ↔
      Relation.ReflTransGen (Rewrite (rules M S)) (initWord ss.1 l) [done] := by
  have hinit : Represents (initWord ss.1 l) (TM0.init l : TM0.Cfg Γ Λ) := by
    refine ⟨[], ⟨default, ss.1⟩, l.headI, l.tail, rfl, ?_⟩
    have : ListBlank.mk (l.headI :: l.tail) = ListBlank.mk l := by
      cases l with
      | nil => exact mk_default
      | cons => rfl
    rw [this]
    rfl
  change (StateTransition.eval (TM0.step M) (TM0.init l)).Dom ↔ _
  generalize (TM0.init l : TM0.Cfg Γ Λ) = c at hinit ⊢
  generalize initWord ss.1 l = w at hinit ⊢
  constructor
  · intro h
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 h
    obtain ⟨hr, hnone⟩ := StateTransition.mem_eval.1 hb
    clear hb h
    induction hr using Relation.ReflTransGen.head_induction_on generalizing w with
    | refl =>
      obtain ⟨A, q, a, B, rfl, rfl⟩ := hinit
      rw [← ListBlank.cons_mk, step_eq, Option.map_eq_none_iff] at hnone
      refine .head ?_ (erase (M := M) (.left :: A.map cell) (B.map cell ++ [.right]))
      simpa [word] using rewrite_of_rule (.halt q a hnone) (.left :: A.map cell)
        (B.map cell ++ [.right])
    | head hstep _ ih =>
      obtain ⟨w', hw', hd⟩ := forward ss hinit hstep
      exact hd.trans (ih w' hw')
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on generalizing c with
    | refl =>
      obtain ⟨A, q, a, B, h, -⟩ := hinit
      simp [word] at h
    | head hstep _ ih =>
      rcases backward hinit hstep with hnone | ⟨c', hc, hw'⟩
      · exact Part.dom_iff_mem.2 ⟨c, StateTransition.mem_eval.2 ⟨.refl, hnone⟩⟩
      · obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 (ih c' hw')
        obtain ⟨hr, hnone⟩ := StateTransition.mem_eval.1 hb
        exact Part.dom_iff_mem.2 ⟨b, StateTransition.mem_eval.2 ⟨.head hc hr, hnone⟩⟩

end LeanLab.TuringRewriting
