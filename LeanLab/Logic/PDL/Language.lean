/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import LeanLab.Logic.PDL.Basic

/-!
# Recursive programs and context-free languages

A program with procedures generates a language of words over actions and tests.

* `PDL.grammar_language`: that language is the language of a context-free grammar.
* `PDL.rel_eq_interp`: the relation of a program is the union of the relations of its words.
-/

open Computability
open scoped LeanLab.RelationKleene

namespace LeanLab.PDL

variable {F A W : Type*}

namespace Term

/-- The words over actions and tests that a program can perform, when the procedures perform
the languages `ρ`. -/
def lang (ρ : ℕ → Language (A ⊕ F)) : Term F A → Language (A ⊕ F)
  | .act a => {[Sum.inl a]}
  | .call i => ρ i
  | .test φ => {[Sum.inr φ]}
  | .seq s t => s.lang ρ * t.lang ρ
  | .choice s t => s.lang ρ + t.lang ρ
  | .star t => (t.lang ρ)∗

theorem lang_mono (t : Term F A) : Monotone fun ρ ↦ t.lang ρ := by
  intro ρ σ h
  induction t with
  | act a => exact le_rfl
  | call i => exact h i
  | test φ => exact le_rfl
  | seq s t ihs iht => exact mul_le_mul' ihs iht
  | choice s t ihs iht => exact add_le_add ihs iht
  | star t ih => exact kstar_mono ih

end Term

/-- One unfolding of every procedure, on languages. -/
def langStep (procs : List (Term F A)) :
    (ℕ → Language (A ⊕ F)) →o (ℕ → Language (A ⊕ F)) where
  toFun ρ i := (procs[i]?).elim ⊥ (Term.lang ρ)
  monotone' ρ σ h i := by
    change (procs[i]?).elim ⊥ (Term.lang ρ) ≤ (procs[i]?).elim ⊥ (Term.lang σ)
    cases procs[i]? with
    | none => exact le_rfl
    | some t => exact t.lang_mono h

/-- The languages of the procedures: the least fixed point of unfolding them. -/
def langDenot (procs : List (Term F A)) : ℕ → Language (A ⊕ F) := (langStep procs).lfp

theorem langDenot_eq (procs : List (Term F A)) (i : ℕ) :
    langDenot procs i = (procs[i]?).elim ⊥ (Term.lang (langDenot procs)) :=
  (congrFun (langStep procs).map_lfp i).symm

/-! ## The context-free grammar -/

namespace Grammar

/-- A nonterminal is a position: which program (`none` for the main one), and the path to a
subprogram. -/
abbrev Pos := Option ℕ × List Bool

/-- The position one step further down. -/
def child (p : Pos) (b : Bool) : Pos := (p.1, p.2 ++ [b])

/-- The subprogram at the end of a path. -/
def subterm : Term F A → List Bool → Option (Term F A)
  | t, [] => some t
  | .seq s t, b :: path => subterm (bif b then t else s) path
  | .choice s t, b :: path => subterm (bif b then t else s) path
  | .star t, false :: path => subterm t path
  | _, _ => none

/-- The rules for the program `t` placed at position `p`. -/
def rules (p : Pos) : Term F A → List (ContextFreeRule (A ⊕ F) Pos)
  | .act a => [⟨p, [.terminal (.inl a)]⟩]
  | .call i => [⟨p, [.nonterminal (some i, [])]⟩]
  | .test φ => [⟨p, [.terminal (.inr φ)]⟩]
  | .seq s t =>
    ⟨p, [.nonterminal (child p false), .nonterminal (child p true)]⟩ ::
      (rules (child p false) s ++ rules (child p true) t)
  | .choice s t =>
    ⟨p, [.nonterminal (child p false)]⟩ :: ⟨p, [.nonterminal (child p true)]⟩ ::
      (rules (child p false) s ++ rules (child p true) t)
  | .star t =>
    ⟨p, []⟩ :: ⟨p, [.nonterminal (child p false), .nonterminal p]⟩ :: rules (child p false) t

/-- All the rules of a program with procedures. -/
def allRules (procs : List (Term F A)) (main : Term F A) :
    List (ContextFreeRule (A ⊕ F) Pos) :=
  rules (none, []) main ++ procs.zipIdx.flatMap fun q ↦ rules (some q.2, []) q.1

end Grammar

open Grammar ContextFreeGrammar

/-- The context-free grammar of a program with procedures. -/
@[reducible] noncomputable def grammar (procs : List (Term F A)) (main : Term F A) :
    ContextFreeGrammar (A ⊕ F) where
  NT := Pos
  initial := (none, [])
  rules := @List.toFinset _ (Classical.decEq _) (allRules procs main)

theorem mem_grammar_rules {procs : List (Term F A)} {main : Term F A}
    {r : ContextFreeRule (A ⊕ F) Pos} :
    r ∈ (grammar procs main).rules ↔ r ∈ allRules procs main :=
  @List.mem_toFinset _ (Classical.decEq _) _ _

section Soundness

private def symbolsLang (V : Pos → Language (A ⊕ F)) (w : List (Symbol (A ⊕ F) Pos)) :
    Language (A ⊕ F) :=
  (w.map fun
    | .terminal x => ({[x]} : Language (A ⊕ F))
    | .nonterminal n => V n).prod

private theorem symbolsLang_append (V : Pos → Language (A ⊕ F)) (u v) :
    symbolsLang V (u ++ v) = symbolsLang V u * symbolsLang V v := by
  simp [symbolsLang]

private theorem symbolsLang_terminals (V : Pos → Language (A ⊕ F)) (w : List (A ⊕ F)) :
    symbolsLang V (w.map .terminal) = ({w} : Language (A ⊕ F)) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    change ({[x]} : Language (A ⊕ F)) * symbolsLang V (w.map .terminal) = {x :: w}
    rw [ih]
    ext u
    rw [Language.mem_mul]
    constructor
    · rintro ⟨_, rfl, _, rfl, rfl⟩
      rfl
    · rintro rfl
      exact ⟨_, rfl, _, rfl, rfl⟩

private def root (procs : List (Term F A)) (main : Term F A) : Option ℕ → Option (Term F A)
  | none => some main
  | some i => procs[i]?

/-- The language that the nonterminal at a position should generate. -/
private def value (procs : List (Term F A)) (main : Term F A) (p : Pos) :
    Language (A ⊕ F) :=
  ((root procs main p.1).bind fun u ↦ subterm u p.2).elim ⊥ (Term.lang (langDenot procs))

/-- The program `t` sits at position `p`. -/
private def At (procs : List (Term F A)) (main t : Term F A) (p : Pos) : Prop :=
  ∀ path, ((root procs main p.1).bind fun u ↦ subterm u (p.2 ++ path)) = subterm t path

private theorem subterm_nil (t : Term F A) : subterm t [] = some t := by
  cases t <;> rfl

private theorem value_of_at {procs : List (Term F A)} {main t : Term F A} {p : Pos}
    (h : At procs main t p) : value procs main p = t.lang (langDenot procs) := by
  have := h []
  rw [List.append_nil, subterm_nil] at this
  rw [value, this]
  rfl

private theorem At.child {procs : List (Term F A)} {main t s : Term F A} {p : Pos}
    (h : At procs main t p) (b : Bool)
    (hs : ∀ path, subterm t (b :: path) = subterm s path) : At procs main s (child p b) := by
  intro path
  rw [← hs path, ← h (b :: path)]
  simp [Grammar.child]

private theorem rules_sound (procs : List (Term F A)) (main t : Term F A) (p : Pos)
    (hp : At procs main t p) :
    ∀ r ∈ rules p t, symbolsLang (value procs main) r.output ≤ value procs main r.input := by
  induction t generalizing p with
  | act a =>
    intro r hr
    obtain rfl := List.mem_singleton.1 hr
    rw [value_of_at hp]
    exact (mul_one _).le
  | call i =>
    intro r hr
    obtain rfl := List.mem_singleton.1 hr
    have hcall : value procs main (some i, []) = langDenot procs i := by
      rw [langDenot_eq]
      change (procs[i]?.bind fun u ↦ subterm u []).elim ⊥ _ = _
      cases procs[i]? with
      | none => rfl
      | some u => simp only [Option.bind_some, subterm_nil]
    rw [value_of_at hp]
    exact ((mul_one _).trans hcall).le
  | test φ =>
    intro r hr
    obtain rfl := List.mem_singleton.1 hr
    rw [value_of_at hp]
    exact (mul_one _).le
  | seq s t ihs iht =>
    have hs := hp.child (s := s) false fun _ ↦ rfl
    have ht := hp.child (s := t) true fun _ ↦ rfl
    intro r hr
    rw [Grammar.rules, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | hr | hr
    · change value procs main (child p false) * (value procs main (child p true) * 1) ≤
        value procs main p
      rw [mul_one, value_of_at hp, value_of_at hs, value_of_at ht, Term.lang]
    · exact ihs _ hs r hr
    · exact iht _ ht r hr
  | choice s t ihs iht =>
    have hs := hp.child (s := s) false fun _ ↦ rfl
    have ht := hp.child (s := t) true fun _ ↦ rfl
    intro r hr
    rw [Grammar.rules, List.mem_cons, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | rfl | hr | hr
    · change value procs main (child p false) * 1 ≤ value procs main p
      rw [mul_one, value_of_at hp, value_of_at hs, Term.lang, add_eq_sup]
      exact le_sup_left
    · change value procs main (child p true) * 1 ≤ value procs main p
      rw [mul_one, value_of_at hp, value_of_at ht, Term.lang, add_eq_sup]
      exact le_sup_right
    · exact ihs _ hs r hr
    · exact iht _ ht r hr
  | star t ih =>
    have ht := hp.child (s := t) false fun _ ↦ rfl
    intro r hr
    rw [Grammar.rules, List.mem_cons, List.mem_cons] at hr
    rcases hr with rfl | rfl | hr
    · change 1 ≤ value procs main p
      rw [value_of_at hp, Term.lang]
      exact one_le_kstar
    · change value procs main (child p false) * (value procs main p * 1) ≤ value procs main p
      rw [mul_one, value_of_at hp, value_of_at ht, Term.lang]
      exact mul_kstar_le_kstar
    · exact ih _ ht r hr

private theorem allRules_sound (procs : List (Term F A)) (main : Term F A) :
    ∀ r ∈ allRules procs main,
      symbolsLang (value procs main) r.output ≤ value procs main r.input := by
  intro r hr
  rw [allRules, List.mem_append, List.mem_flatMap] at hr
  rcases hr with hr | ⟨⟨t, i⟩, hq, hr⟩
  · exact rules_sound procs main main (none, []) (fun _ ↦ rfl) r hr
  · rw [List.mem_zipIdx_iff_getElem?] at hq
    refine rules_sound procs main t (some i, []) (fun path ↦ ?_) r hr
    change (procs[i]?.bind fun u ↦ subterm u path) = _
    rw [hq]
    rfl

private theorem derives_sound {procs : List (Term F A)} {main : Term F A}
    {u v : List (Symbol (A ⊕ F) Pos)} (h : (grammar procs main).Derives u v) :
    symbolsLang (value procs main) v ≤ symbolsLang (value procs main) u := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    refine le_trans ?_ ih
    obtain ⟨r, hr, hrw⟩ := hstep
    obtain ⟨x, y, rfl, rfl⟩ := hrw.exists_parts
    have := allRules_sound procs main r (mem_grammar_rules.1 hr)
    simp only [symbolsLang_append]
    refine mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl
    exact this.trans (mul_one _).ge

end Soundness

section Completeness

variable (g : ContextFreeGrammar (A ⊕ F))

/-- The words that a nonterminal derives. -/
private def words (n : g.NT) : Language (A ⊕ F) :=
  {w | g.Derives [.nonterminal n] (w.map .terminal)}

private theorem produces {r : ContextFreeRule (A ⊕ F) g.NT} (hr : r ∈ g.rules) :
    g.Produces [.nonterminal r.input] r.output :=
  ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩

private theorem derives_pair {a b : g.NT} {u v : List (A ⊕ F)} (hu : u ∈ words g a)
    (hv : v ∈ words g b) :
    g.Derives [.nonterminal a, .nonterminal b] ((u ++ v).map .terminal) := by
  rw [List.map_append]
  exact (Derives.append_right hu [.nonterminal b]).trans (Derives.append_left hv _)

private theorem lang_le_words (procs : List (Term F A)) (main t : Term F A) (p : Pos)
    (hp : ∀ r ∈ Grammar.rules p t, r ∈ allRules procs main) :
    t.lang (fun i ↦ words (grammar procs main) (some i, [])) ≤
      words (grammar procs main) p := by
  have step : ∀ r ∈ Grammar.rules p t,
      (grammar procs main).Produces [.nonterminal r.input] r.output := fun r hr ↦
    produces (grammar procs main) (mem_grammar_rules.2 (hp r hr))
  induction t generalizing p with
  | act a =>
    rintro w rfl
    exact (step _ List.mem_cons_self).single
  | call i =>
    intro w hw
    exact (step _ List.mem_cons_self).trans_derives hw
  | test φ =>
    rintro w rfl
    exact (step _ List.mem_cons_self).single
  | seq s t ihs iht =>
    intro w hw
    obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.1 hw
    have hs : ∀ r ∈ Grammar.rules (child p false) s,
        r ∈ Grammar.rules p (.seq s t) := fun r hr ↦ by
      simp [Grammar.rules, hr]
    have ht : ∀ r ∈ Grammar.rules (child p true) t,
        r ∈ Grammar.rules p (.seq s t) := fun r hr ↦ by
      simp [Grammar.rules, hr]
    refine (step _ List.mem_cons_self).trans_derives (derives_pair _
      (ihs _ (fun r hr ↦ hp r (hs r hr)) (fun r hr ↦ step r (hs r hr)) hu)
      (iht _ (fun r hr ↦ hp r (ht r hr)) (fun r hr ↦ step r (ht r hr)) hv))
  | choice s t ihs iht =>
    intro w hw
    have hs : ∀ r ∈ Grammar.rules (child p false) s,
        r ∈ Grammar.rules p (.choice s t) := fun r hr ↦ by
      simp [Grammar.rules, hr]
    have ht : ∀ r ∈ Grammar.rules (child p true) t,
        r ∈ Grammar.rules p (.choice s t) := fun r hr ↦ by
      simp [Grammar.rules, hr]
    rcases hw with hw | hw
    · exact (step _ List.mem_cons_self).trans_derives
        (ihs _ (fun r hr ↦ hp r (hs r hr)) (fun r hr ↦ step r (hs r hr)) hw)
    · exact (step _ (List.mem_cons_of_mem _ List.mem_cons_self)).trans_derives
        (iht _ (fun r hr ↦ hp r (ht r hr)) (fun r hr ↦ step r (ht r hr)) hw)
  | star t ih =>
    intro w hw
    obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.1 hw
    have ht : ∀ r ∈ Grammar.rules (child p false) t,
        r ∈ Grammar.rules p (.star t) := fun r hr ↦ by
      simp [Grammar.rules, hr]
    have iht := ih _ (fun r hr ↦ hp r (ht r hr)) (fun r hr ↦ step r (ht r hr))
    clear hw
    induction L with
    | nil => exact (step _ List.mem_cons_self).single
    | cons u L ihL =>
      rw [List.flatten_cons]
      exact (step _ (List.mem_cons_of_mem _ List.mem_cons_self)).trans_derives
        (derives_pair _ (iht (hL u List.mem_cons_self))
          (ihL fun v hv ↦ hL v (List.mem_cons_of_mem _ hv)))

end Completeness

/-- The grammar of a program generates exactly the language of the program. -/
theorem grammar_language (procs : List (Term F A)) (main : Term F A) :
    (grammar procs main).language = main.lang (langDenot procs) := by
  apply le_antisymm
  · intro w hw
    have h := derives_sound (procs := procs) (main := main) hw
    rw [symbolsLang_terminals] at h
    have hv : value procs main (none, []) = main.lang (langDenot procs) :=
      value_of_at (fun _ ↦ rfl)
    have hs : symbolsLang (value procs main) [.nonterminal (none, [])] =
        value procs main (none, []) := mul_one _
    exact hv ▸ hs ▸ h rfl
  · have hdenot : ∀ i, langDenot procs i ≤ words (grammar procs main) (some i, []) := by
      intro i
      refine OrderHom.lfp_le (langStep procs)
        (a := fun i ↦ words (grammar procs main) (some i, [])) (fun j ↦ ?_) i
      change (procs[j]?).elim ⊥ (Term.lang _) ≤ words (grammar procs main) (some j, [])
      cases hj : procs[j]? with
      | none => exact bot_le
      | some t =>
        refine lang_le_words procs main t (some j, []) fun r hr ↦ ?_
        rw [allRules, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨(t, j), List.mem_zipIdx_iff_getElem?.2 hj, hr⟩
    refine le_trans (main.lang_mono hdenot) (lang_le_words procs main main (none, []) ?_)
    intro r hr
    exact List.mem_append_left _ hr

/-- The language of a program with procedures is context-free. -/
theorem isContextFree_lang (procs : List (Term F A)) (main : Term F A) :
    (main.lang (langDenot procs)).IsContextFree :=
  ⟨grammar procs main, grammar_language procs main⟩

/-! ## Relations are unions over words -/

/-- The relation of a word: its actions and tests, one after another. -/
def wordRel (act : A → SetRel W W) : List (A ⊕ Set W) → SetRel W W
  | [] => 1
  | l :: w => Sum.elim act RelationKleene.testRel l * wordRel act w

/-- The union of the relations of the words of a language. -/
def interp (act : A → SetRel W W) (L : Language (A ⊕ Set W)) : SetRel W W :=
  {p | ∃ w ∈ L, p ∈ wordRel act w}

section Interp

variable (act : A → SetRel W W)

theorem wordRel_append (u v : List (A ⊕ Set W)) :
    wordRel act (u ++ v) = wordRel act u * wordRel act v := by
  induction u with
  | nil => rw [List.nil_append, wordRel, one_mul]
  | cons l u ih => rw [List.cons_append, wordRel, wordRel, ih, mul_assoc]

theorem interp_mono : Monotone (interp act) := fun _ _ h _ ⟨w, hw, hp⟩ ↦ ⟨w, h hw, hp⟩

theorem interp_singleton (w : List (A ⊕ Set W)) : interp act {w} = wordRel act w := by
  ext p
  exact ⟨fun ⟨_, h, hp⟩ ↦ h ▸ hp, fun hp ↦ ⟨w, rfl, hp⟩⟩

theorem interp_add (L M : Language (A ⊕ Set W)) :
    interp act (L + M) = interp act L + interp act M := by
  ext p
  constructor
  · rintro ⟨w, hw | hw, hp⟩
    exacts [Or.inl ⟨w, hw, hp⟩, Or.inr ⟨w, hw, hp⟩]
  · rintro (⟨w, hw, hp⟩ | ⟨w, hw, hp⟩)
    exacts [⟨w, Or.inl hw, hp⟩, ⟨w, Or.inr hw, hp⟩]

theorem interp_mul (L M : Language (A ⊕ Set W)) :
    interp act (L * M) = interp act L * interp act M := by
  ext ⟨x, z⟩
  constructor
  · rintro ⟨w, hw, hp⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.1 hw
    rw [wordRel_append] at hp
    obtain ⟨y, h, h'⟩ := RelationKleene.mem_mul.1 hp
    exact RelationKleene.mem_mul.2 ⟨y, ⟨u, hu, h⟩, v, hv, h'⟩
  · intro h
    obtain ⟨y, ⟨u, hu, h⟩, v, hv, h'⟩ := RelationKleene.mem_mul.1 h
    refine ⟨u ++ v, Language.append_mem_mul hu hv, ?_⟩
    rw [wordRel_append]
    exact RelationKleene.mem_mul.2 ⟨y, h, h'⟩

theorem interp_pow (L : Language (A ⊕ Set W)) (n : ℕ) :
    interp act (L ^ n) = interp act L ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact interp_singleton act []
  | succ n ih => rw [pow_succ, pow_succ, interp_mul, ih]

theorem interp_kstar (L : Language (A ⊕ Set W)) : interp act L∗ = (interp act L)∗ := by
  ext ⟨x, y⟩
  rw [RelationKleene.mem_kstar_iff_exists_pow]
  simp only [← interp_pow]
  rw [Language.kstar_eq_iSup_pow]
  constructor
  · rintro ⟨w, hw, hp⟩
    obtain ⟨n, hn⟩ := Language.mem_iSup.1 hw
    exact ⟨n, w, hn, hp⟩
  · rintro ⟨n, w, hw, hp⟩
    exact ⟨w, Language.mem_iSup.2 ⟨n, hw⟩, hp⟩

theorem rel_eq_interp_lang (ρ : ℕ → Language (A ⊕ Set W)) (t : Term (Set W) A) :
    t.rel act (fun i ↦ interp act (ρ i)) = interp act (t.lang ρ) := by
  induction t with
  | act a => exact ((interp_singleton act _).trans (mul_one _)).symm
  | call i => rfl
  | test s => exact ((interp_singleton act _).trans (mul_one _)).symm
  | seq s t ihs iht => rw [Term.rel, Term.lang, interp_mul, ihs, iht]
  | choice s t ihs iht => rw [Term.rel, Term.lang, interp_add, ihs, iht]
  | star t ih => rw [Term.rel, Term.lang, interp_kstar, ih]

end Interp

/-- A procedure relates two states exactly when one of its words does. -/
theorem denot_eq_interp (act : A → SetRel W W) (procs : List (Term (Set W) A)) (i : ℕ) :
    denot act procs i = interp act (langDenot procs i) := by
  apply le_antisymm
  · refine denot_le_of_preserves (R := fun i ↦ interp act (langDenot procs i))
      (fun j t hj ↦ ?_) i
    rw [rel_eq_interp_lang, langDenot_eq procs j, hj]
    exact le_rfl
  · have h : langDenot procs i ≤ {w | wordRel act w ≤ denot act procs i} := by
      refine OrderHom.lfp_le (langStep procs)
        (a := fun i ↦ {w | wordRel act w ≤ denot act procs i}) (fun j ↦ ?_) i
      change (procs[j]?).elim ⊥ (Term.lang _) ≤
        ({w | wordRel act w ≤ denot act procs j} : Language (A ⊕ Set W))
      cases hj : procs[j]? with
      | none => exact bot_le
      | some t =>
        intro w hw
        refine Set.Subset.trans (b := interp act (t.lang _)) (fun p hp ↦ ⟨w, hw, hp⟩) ?_
        refine le_of_eq_of_le (rel_eq_interp_lang act _ t).symm ?_
        rw [denot_of_getElem? hj]
        exact t.rel_mono act fun k p ⟨v, hv, hp⟩ ↦ hv hp
    rintro p ⟨w, hw, hp⟩
    exact h hw hp

/-- The relation of a program is the union of the relations of the words it can perform. -/
theorem rel_eq_interp (act : A → SetRel W W) (procs : List (Term (Set W) A))
    (main : Term (Set W) A) :
    main.rel act (denot act procs) = interp act (main.lang (langDenot procs)) := by
  rw [← rel_eq_interp_lang]
  congr 1
  funext i
  exact denot_eq_interp act procs i

end LeanLab.PDL
