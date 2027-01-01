/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import LeanLab.Logic.PDL.Language

/-!
# What recursive programs can express

* `PDL.exists_procs_language`: every context-free language is the language of a recursive program.
* `PDL.box_subset_box_iff`: for programs without tests, `[s]p` implies `[t]p` in all models exactly
  when every word of `t` is a word of `s`.
* `PDL.progRel_eq_iff`: two such programs mean the same in all models exactly when their languages
  are equal.
* `PDL.box_grammar_iff`: so validity in this logic decides inclusion of context-free languages.
-/

open Computability
open scoped LeanLab.RelationKleene

universe u

namespace LeanLab.PDL

/-! ## Renaming tests -/

section Map

variable {F G A : Type*} (f : F → G)

theorem lang_map (ρ : ℕ → Language (A ⊕ F)) (t : Term F A) :
    (t.map f).lang (fun i ↦ Language.map (Sum.map id f) (ρ i)) =
      Language.map (Sum.map id f) (t.lang ρ) := by
  have single : ∀ x : A ⊕ F,
      Language.map (Sum.map id f) {[x]} = ({[Sum.map id f x]} : Language (A ⊕ G)) :=
    fun x ↦ Set.image_singleton
  induction t with
  | act a => exact (single (.inl a)).symm
  | call i => rfl
  | test φ => exact (single (.inr φ)).symm
  | seq s t ihs iht => simp only [Term.map, Term.lang, map_mul, ihs, iht]
  | choice s t ihs iht => simp only [Term.map, Term.lang, map_add, ihs, iht]
  | star t ih => simp only [Term.map, Term.lang, Language.map_kstar, ih]

theorem langDenot_map (procs : List (Term F A)) (i : ℕ) :
    langDenot (procs.map (Term.map f)) i = Language.map (Sum.map id f) (langDenot procs i) := by
  apply le_antisymm
  · refine OrderHom.lfp_le (langStep (procs.map (Term.map f)))
      (a := fun i ↦ Language.map (Sum.map id f) (langDenot procs i)) (fun j ↦ ?_) i
    change ((procs.map (Term.map f))[j]?).elim ⊥ (Term.lang _) ≤
      Language.map (Sum.map id f) (langDenot procs j)
    rw [List.getElem?_map, langDenot_eq procs j]
    cases procs[j]? with
    | none => exact bot_le
    | some t => exact (lang_map f _ t).le
  · have h : langDenot procs i ≤
        {w | w.map (Sum.map id f) ∈ langDenot (procs.map (Term.map f)) i} := by
      refine OrderHom.lfp_le (langStep procs)
        (a := fun i ↦ {w | w.map (Sum.map id f) ∈ langDenot (procs.map (Term.map f)) i})
        (fun j ↦ ?_) i
      change (procs[j]?).elim ⊥ (Term.lang _) ≤
        ({w | w.map (Sum.map id f) ∈ langDenot (procs.map (Term.map f)) j} : Language (A ⊕ F))
      cases hj : procs[j]? with
      | none => exact bot_le
      | some t =>
        intro w hw
        change w.map (Sum.map id f) ∈ langDenot (procs.map (Term.map f)) j
        rw [langDenot_eq, List.getElem?_map, hj]
        have key := lang_map f (fun k ↦ ({w | w.map (Sum.map id f) ∈
          langDenot (procs.map (Term.map f)) k} : Language (A ⊕ F))) t
        refine (t.map f).lang_mono
          (a := fun k ↦ Language.map (Sum.map id f) ({w | w.map (Sum.map id f) ∈
            langDenot (procs.map (Term.map f)) k} : Language (A ⊕ F)))
          (b := langDenot (procs.map (Term.map f))) ?_ (key.ge ⟨w, hw, rfl⟩)
        rintro k v ⟨u, hu, rfl⟩
        exact hu
    rintro v ⟨w, hw, rfl⟩
    exact h hw

end Map

/-! ## Every context-free language is recursive -/

section Grammar

open ContextFreeGrammar

variable {F A : Type*} (g : ContextFreeGrammar A)

/-- A program that never returns. -/
private def fail (k : ℕ) : Term F A := .call k

private def symbolTerm (idx : g.NT → ℕ) : Symbol A g.NT → Term F A
  | .terminal a => .act a
  | .nonterminal n => .call (idx n)

/-- The symbols of a string one after another. The empty string is `fail∗`. -/
private def wordTerm (idx : g.NT → ℕ) (k : ℕ) : List (Symbol A g.NT) → Term F A
  | [] => .star (fail k)
  | x :: w => .seq (symbolTerm g idx x) (wordTerm idx k w)

/-- The choice between the right-hand sides of some rules. -/
private def choices (idx : g.NT → ℕ) (k : ℕ) : List (ContextFreeRule A g.NT) → Term F A
  | [] => fail k
  | r :: l => .choice (wordTerm g idx k r.output) (choices idx k l)

private theorem lang_wordTerm_nil (idx : g.NT → ℕ) (k : ℕ) {ρ : ℕ → Language (A ⊕ F)}
    (hk : ρ k = 0) : (wordTerm g idx k []).lang ρ = 1 := by
  change (ρ k)∗ = 1
  rw [hk, kstar_zero]

private theorem lang_choices (idx : g.NT → ℕ) (k : ℕ) {ρ : ℕ → Language (A ⊕ F)}
    (hk : ρ k = 0) (l : List (ContextFreeRule A g.NT)) (w : List (A ⊕ F)) :
    w ∈ (choices g idx k l).lang ρ ↔ ∃ r ∈ l, w ∈ (wordTerm g idx k r.output).lang ρ := by
  induction l with
  | nil =>
    change w ∈ ρ k ↔ _
    rw [hk]
    exact ⟨fun h ↦ (Language.notMem_zero _ h).elim, fun ⟨_, h, _⟩ ↦ (List.not_mem_nil h).elim⟩
  | cons r l ih =>
    rw [choices, Term.lang, Language.mem_add, ih, List.exists_mem_cons_iff]

private theorem lang_wordTerm_append (idx : g.NT → ℕ) (k : ℕ) {ρ : ℕ → Language (A ⊕ F)}
    (hk : ρ k = 0) (u v : List (Symbol A g.NT)) :
    (wordTerm g idx k (u ++ v)).lang ρ =
      (wordTerm g idx k u).lang ρ * (wordTerm g idx k v).lang ρ := by
  induction u with
  | nil => rw [List.nil_append, lang_wordTerm_nil g idx k hk, one_mul]
  | cons x u ih => simp only [List.cons_append, wordTerm, Term.lang, ih, mul_assoc]

/-- Every context-free language is the language of a program with procedures and no tests. -/
theorem exists_procs_language :
    ∃ (procs : List (Term F A)) (main : Term F A),
      main.lang (langDenot procs) = Language.map Sum.inl g.language := by
  classical
  let nts : List g.NT := g.initial :: g.rules.toList.flatMap fun r ↦
    r.input :: r.output.filterMap fun
      | .terminal _ => none
      | .nonterminal n => some n
  let idx : g.NT → ℕ := fun n ↦ nts.idxOf n
  let k := nts.length
  let body : g.NT → Term F A := fun n ↦
    choices g idx k (g.rules.toList.filter fun r ↦ r.input = n)
  let procs := nts.map body
  have hidx : ∀ n ∈ nts, nts[idx n]? = some n := fun n hn ↦ by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 hn), List.getElem_idxOf]
  have hinput : ∀ r ∈ g.rules, r.input ∈ nts := fun r hr ↦
    List.mem_cons_of_mem _ <| List.mem_flatMap.2
      ⟨r, Finset.mem_toList.2 hr, List.mem_cons_self⟩
  have houtput : ∀ r ∈ g.rules, ∀ n, Symbol.nonterminal n ∈ r.output → n ∈ nts :=
    fun r hr n hn ↦ List.mem_cons_of_mem _ <| List.mem_flatMap.2
      ⟨r, Finset.mem_toList.2 hr, List.mem_cons_of_mem _ (List.mem_filterMap.2 ⟨_, hn, rfl⟩)⟩
  have hget : ∀ i, procs[i]? = (nts[i]?).map body := fun i ↦ List.getElem?_map ..
  have hlen : nts[k]? = none := List.getElem?_eq_none le_rfl
  refine ⟨procs, .call (idx g.initial), le_antisymm ?_ ?_⟩
  · -- every word of the program is derived by the grammar
    let words : g.NT → Language A := fun n ↦
      {w | g.Derives [.nonterminal n] (w.map .terminal)}
    let R : ℕ → Language (A ⊕ F) := fun i ↦
      (nts[i]?).elim ⊥ fun n ↦ Language.map Sum.inl (words n)
    have hk : R k = 0 := by simp only [R, hlen]; rfl
    have hR : ∀ n ∈ nts, R (idx n) = Language.map Sum.inl (words n) := fun n hn ↦ by
      simp only [R, hidx n hn, Option.elim_some]
    have hword : ∀ u : List (Symbol A g.NT), (∀ n, Symbol.nonterminal n ∈ u → n ∈ nts) →
        (wordTerm g idx k u).lang R ≤
          Language.map Sum.inl {w | g.Derives u (w.map .terminal)} := by
      intro u
      induction u with
      | nil =>
        intro _ w hw
        rw [lang_wordTerm_nil g idx k hk] at hw
        exact ⟨[], Derives.refl _, ((Language.mem_one _).1 hw).symm⟩
      | cons x u ih =>
        intro hu w hw
        obtain ⟨w₁, h₁, w₂, h₂, rfl⟩ := Language.mem_mul.1 hw
        obtain ⟨v₂, hv₂, rfl⟩ := ih (fun n hn ↦ hu n (List.mem_cons_of_mem _ hn)) h₂
        have head : ∃ v₁ : List A, g.Derives [x] (v₁.map .terminal) ∧ v₁.map Sum.inl = w₁ := by
          cases x with
          | terminal a => exact ⟨[a], Derives.refl _, (show w₁ = [Sum.inl a] from h₁).symm⟩
          | nonterminal n =>
            change w₁ ∈ R (idx n) at h₁
            rw [hR n (hu n List.mem_cons_self)] at h₁
            exact h₁
        obtain ⟨v₁, hv₁, rfl⟩ := head
        refine ⟨v₁ ++ v₂, ?_, List.map_append ..⟩
        change g.Derives ([x] ++ u) _
        rw [List.map_append]
        exact (Derives.append_right hv₁ u).trans (Derives.append_left hv₂ _)
    have hdenot : ∀ i, langDenot procs i ≤ R i := by
      intro i
      refine OrderHom.lfp_le (langStep procs) (a := R) (fun j ↦ ?_) i
      change (procs[j]?).elim ⊥ (Term.lang R) ≤ R j
      rw [hget]
      cases hj : nts[j]? with
      | none => exact bot_le
      | some n =>
        intro w hw
        obtain ⟨r, hr, hw⟩ := (lang_choices g idx k hk _ _).1 hw
        rw [List.mem_filter, Finset.mem_toList, decide_eq_true_eq] at hr
        obtain ⟨v, hv, rfl⟩ := hword r.output (houtput r hr.1) hw
        have : g.Derives [.nonterminal n] (v.map .terminal) := by
          refine Produces.trans_derives ⟨r, hr.1, ?_⟩ hv
          rw [← hr.2]
          exact ContextFreeRule.Rewrites.input_output
        change _ ∈ R j
        simp only [R, hj, Option.elim_some]
        exact ⟨v, this, rfl⟩
    have := hdenot (idx g.initial)
    rwa [hR _ List.mem_cons_self] at this
  · -- every derived word is a word of the program
    let ρ := langDenot (A := A) (F := F) procs
    have hk : ρ k = 0 := by
      simp only [ρ]
      rw [langDenot_eq, hget, hlen]
      rfl
    have hstep : ∀ u v : List (Symbol A g.NT), g.Produces u v →
        (wordTerm g idx k v).lang ρ ≤ (wordTerm g idx k u).lang ρ := by
      rintro u v ⟨r, hr, hrw⟩
      obtain ⟨x, y, rfl, rfl⟩ := hrw.exists_parts
      simp only [lang_wordTerm_append g idx k hk]
      refine mul_le_mul' (mul_le_mul' le_rfl fun w hw ↦ ?_) le_rfl
      refine Language.mem_mul.2 ⟨w, ?_, [], ?_, List.append_nil _⟩
      · change w ∈ ρ (idx r.input)
        simp only [ρ]
        rw [langDenot_eq, hget, hidx _ (hinput r hr)]
        refine (lang_choices g idx k hk _ _).2 ⟨r, ?_, hw⟩
        rw [List.mem_filter, Finset.mem_toList, decide_eq_true_eq]
        exact ⟨hr, rfl⟩
      · rw [lang_wordTerm_nil g idx k hk]
        exact Language.nil_mem_one
    have hterm : ∀ w : List A, w.map Sum.inl ∈ (wordTerm g idx k (w.map .terminal)).lang ρ := by
      intro w
      induction w with
      | nil =>
        rw [List.map_nil, lang_wordTerm_nil g idx k hk]
        exact Language.nil_mem_one
      | cons a w ih => exact Language.mem_mul.2 ⟨[Sum.inl a], rfl, _, ih, rfl⟩
    have hsound : ∀ u v : List (Symbol A g.NT), g.Derives u v →
        (wordTerm g idx k v).lang ρ ≤ (wordTerm g idx k u).lang ρ := by
      intro u v h
      induction h with
      | refl => exact le_rfl
      | tail _ h ih => exact (hstep _ _ h).trans ih
    rintro _ ⟨w, hw, rfl⟩
    have h := hsound _ _ hw (hterm w)
    obtain ⟨w₁, h₁, w₂, h₂, happ⟩ := Language.mem_mul.1 h
    rw [lang_wordTerm_nil g idx k hk, Language.mem_one] at h₂
    rw [h₂, List.append_nil] at happ
    exact happ ▸ h₁

end Grammar

/-! ## Equivalence of programs is equality of languages -/

section Equivalence

variable {P A W : Type u}

/-- A program without tests, as a program of the logic. -/
abbrev testFree (P : Type u) (t : Term Empty A) : Term (Formula P A) A := t.map Empty.elim

private theorem map_map {F G H : Type*} (f : F → G) (g : G → H) (t : Term F A) :
    (t.map f).map g = t.map (g ∘ f) := by
  induction t <;> simp only [Term.map, Function.comp_apply, *]

/-- A program without tests means the union of the relations of its words. -/
theorem progRel_testFree (M : Model P A W) (procs : List (Term Empty A))
    (main : Term Empty A) :
    progRel M (procs.map (testFree P)) (testFree P main) =
      interp M.act (Language.map (Sum.map id Empty.elim) (main.lang (langDenot procs))) := by
  have key : ∀ t : Term Empty A, evalTerm M (testFree P t) = t.map Empty.elim := fun t ↦ by
    rw [evalTerm, testFree, map_map]
    exact congrArg (t.map) (funext fun e ↦ e.elim)
  have hprocs : evalTerms M (procs.map (testFree P)) = procs.map (Term.map Empty.elim) := by
    rw [evalTerms, List.map_map]
    exact List.map_congr_left fun t _ ↦ key t
  rw [progRel, key, hprocs, rel_eq_interp, ← lang_map]
  exact congrArg (fun ρ ↦ interp M.act ((main.map _).lang ρ)) (funext (langDenot_map _ procs))

/-- The model whose states are words, where an action appends its letter. -/
def wordModel (val : P → Set (List A)) : Model P A (List A) :=
  ⟨val, fun a ↦ {p | p.2 = p.1 ++ [a]}⟩

/-- A word without tests, as a word over the actions. -/
abbrev letters (w : List (A ⊕ Empty)) : List A := w.map (Sum.elim id Empty.elim)

private theorem mem_wordRel_wordModel (val : P → Set (List A)) (w : List (A ⊕ Empty))
    (x y : List A) :
    (x, y) ∈ wordRel (wordModel val).act (w.map (Sum.map id Empty.elim)) ↔
      y = x ++ letters w := by
  induction w generalizing x with
  | nil =>
    rw [letters, List.map_nil, List.map_nil, List.append_nil]
    exact eq_comm
  | cons l w ih =>
    rcases l with a | e
    · change (∃ z, z = x ++ [a] ∧ (z, y) ∈ wordRel _ _) ↔ y = x ++ (a :: letters w)
      simp [ih]
    · exact e.elim

/-- In the model of words, a program appends one of its words. -/
theorem mem_progRel_wordModel (val : P → Set (List A)) (procs : List (Term Empty A))
    (main : Term Empty A) (x y : List A) :
    (x, y) ∈ progRel (wordModel val) (procs.map (testFree P)) (testFree P main) ↔
      ∃ w ∈ main.lang (langDenot procs), y = x ++ letters w := by
  rw [progRel_testFree]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
    exact ⟨w, hw, (mem_wordRel_wordModel val w x y).1 h⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨_, ⟨w, hw, rfl⟩, (mem_wordRel_wordModel val w x y).2 h⟩

theorem letters_injective : Function.Injective (letters (A := A)) :=
  List.map_injective_iff.2 fun a b h ↦ by
    rcases a with a | e
    · rcases b with b | e
      · exact congrArg Sum.inl h
      · exact e.elim
    · exact e.elim

/-- `[s]p` implies `[t]p` in every model exactly when each word of `t` is a word of `s`. -/
theorem box_subset_box_iff (p : P) (ps qs : List (Term Empty A)) (s t : Term Empty A) :
    (∀ (W : Type u) (M : Model P A W),
      (Formula.box (ps.map (testFree P)) (testFree P s) (.atom p)).sat M ⊆
        (Formula.box (qs.map (testFree P)) (testFree P t) (.atom p)).sat M) ↔
      t.lang (langDenot qs) ≤ s.lang (langDenot ps) := by
  constructor
  · intro h w hw
    let val : P → Set (List A) := fun _ ↦ letters '' s.lang (langDenot ps)
    have hs : ([] : List A) ∈
        (Formula.box (ps.map (testFree P)) (testFree P s) (.atom p)).sat (wordModel val) := by
      rw [Formula.mem_sat_box]
      intro y hy
      obtain ⟨v, hv, rfl⟩ := (mem_progRel_wordModel val ps s _ _).1 hy
      rw [Formula.sat]
      exact ⟨v, hv, rfl⟩
    have ht := h _ (wordModel val) hs
    rw [Formula.mem_sat_box] at ht
    have := ht (letters w) ((mem_progRel_wordModel val qs t _ _).2 ⟨w, hw, rfl⟩)
    rw [Formula.sat] at this
    obtain ⟨v, hv, hvw⟩ := this
    exact letters_injective hvw ▸ hv
  · intro h W M x hx
    rw [Formula.mem_sat_box] at hx ⊢
    intro y hy
    rw [progRel_testFree] at hy
    refine hx y ?_
    rw [progRel_testFree]
    exact interp_mono M.act (Set.image_mono h) hy

/-- Programs without tests mean the same in every model exactly when their languages are
equal. -/
theorem progRel_eq_iff (ps qs : List (Term Empty A)) (s t : Term Empty A) :
    (∀ (W : Type u) (M : Model P A W), progRel M (ps.map (testFree P)) (testFree P s) =
      progRel M (qs.map (testFree P)) (testFree P t)) ↔
      s.lang (langDenot ps) = t.lang (langDenot qs) := by
  constructor
  · intro h
    have key : ∀ w : List (A ⊕ Empty),
        w ∈ s.lang (langDenot ps) ↔ w ∈ t.lang (langDenot qs) := fun w ↦ by
      have hmem : ∀ (rs : List (Term Empty A)) (r : Term Empty A),
          ([], letters w) ∈ progRel (wordModel fun _ : P ↦ ∅)
            (rs.map (testFree P)) (testFree P r) ↔ w ∈ r.lang (langDenot rs) := fun rs r ↦ by
        rw [mem_progRel_wordModel]
        exact ⟨fun ⟨v, hv, e⟩ ↦ letters_injective e ▸ hv, fun hw ↦ ⟨w, hw, rfl⟩⟩
      rw [← hmem ps s, ← hmem qs t, h]
    exact Set.ext key
  · intro h W M
    rw [progRel_testFree, progRel_testFree, h]

/-- Validity in PDL with recursion decides inclusion of context-free languages. -/
theorem box_grammar_iff (p : P) (g h : ContextFreeGrammar A) :
    ∃ (ps qs : List (Term Empty A)) (s t : Term Empty A),
      (∀ (W : Type u) (M : Model P A W),
        (Formula.box (ps.map (testFree P)) (testFree P s) (.atom p)).sat M ⊆
          (Formula.box (qs.map (testFree P)) (testFree P t) (.atom p)).sat M) ↔
        h.language ≤ g.language := by
  obtain ⟨ps, s, hs⟩ := exists_procs_language (F := Empty) g
  obtain ⟨qs, t, ht⟩ := exists_procs_language (F := Empty) h
  refine ⟨ps, qs, s, t, ?_⟩
  rw [box_subset_box_iff, hs, ht]
  exact Set.image_subset_image_iff (List.map_injective_iff.2 Sum.inl_injective)

end Equivalence

end LeanLab.PDL
