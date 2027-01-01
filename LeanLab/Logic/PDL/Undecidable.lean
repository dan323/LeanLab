/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import LeanLab.Computability.Undecidable
import LeanLab.Logic.PDL.Expressive

/-!
# PDL with recursive procedures is undecidable

* `PDL.satisfiable_separator_iff`: a formula that is satisfiable exactly when two programs without
  tests have no word in common.
* `PDL.satisfiable_hard_iff`: with programs built from tiles, that is when the correspondence
  problem has no solution.
* `PDL.exists_not_computablePred_disjoint`: so disjointness of recursive programs, which is
  disjointness of context-free languages, is undecidable.
* `PDL.exists_halting_iff_not_satisfiable`: for each program there is a formula that is
  unsatisfiable exactly when the program halts.
* `PDL.exists_not_rePred_satisfiable`: so satisfiability is not even semi-decidable.
* `PDL.exists_not_computablePred_satisfiable`, `PDL.exists_not_computablePred_valid`: and so are
  satisfiability and validity.
-/

open Computability
open scoped LeanLab.RelationKleene

namespace LeanLab.PDL

/-- A formula is satisfiable if it holds in some state of some model. -/
def Satisfiable {A : Type} (φ : Formula Unit A) : Prop :=
  ∃ (W : Type) (M : Model Unit A W), (φ.sat M).Nonempty

/-! ## Disjointness as satisfiability -/

section Separator

variable {A : Type} [Fintype A]

/-- Any one action. The call fails, as there are no procedures. -/
private noncomputable def anyAction : Term (Formula Unit A) A :=
  Finset.univ.toList.foldr (fun a t ↦ .choice (.act a) t) (.call 0)

/-- Every action is possible. -/
private noncomputable def total : Formula Unit A :=
  Finset.univ.toList.foldr (fun a φ ↦ .conj (.can (.act a)) φ) (.neg .falsum)

/-- Every action is possible everywhere, `p` holds after `s` and fails after `t`. -/
noncomputable def separator (ps : List (Term Empty A)) (s : Term Empty A)
    (qs : List (Term Empty A)) (t : Term Empty A) : Formula Unit A :=
  .conj (.box [] (.star anyAction) total)
    (.conj (.box (ps.map (testFree Unit)) (testFree Unit s) (.atom ()))
      (.box (qs.map (testFree Unit)) (testFree Unit t) (.neg (.atom ()))))

variable {W : Type} (M : Model Unit A W)

private theorem act_le_anyAction (a : A) : M.act a ≤ progRel M [] anyAction := by
  have : ∀ l : List A, a ∈ l → M.act a ≤
      progRel M [] (l.foldr (fun a t ↦ .choice (.act a) t) (.call 0)) := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      intro h p hp
      rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl hp
      · exact Or.inr (ih h hp)
  exact this _ (Finset.mem_toList.2 (Finset.mem_univ a))

private theorem mem_sat_total (x : W) :
    x ∈ (total (A := A)).sat M ↔ ∀ a, ∃ y, (x, y) ∈ M.act a := by
  have : ∀ l : List A, x ∈ (l.foldr (fun a φ ↦ .conj (.can (.act a)) φ)
      (.neg .falsum) : Formula Unit A).sat M ↔ ∀ a ∈ l, ∃ y, (x, y) ∈ M.act a := by
    intro l
    induction l with
    | nil => simp [Formula.mem_sat_neg, Formula.sat]
    | cons b l ih =>
      rw [List.foldr_cons, Formula.mem_sat_conj, ih, Formula.mem_sat_can, List.forall_mem_cons]
      exact Iff.rfl
  rw [total, this]
  simp

/-- The formula is satisfiable exactly when the two programs have no word in common. -/
theorem satisfiable_separator_iff (ps qs : List (Term Empty A)) (s t : Term Empty A) :
    Satisfiable (separator ps s qs t) ↔
      Disjoint (α := Set (List (A ⊕ Empty))) (s.lang (langDenot ps))
        (t.lang (langDenot qs)) := by
  refine Iff.trans ?_ Set.disjoint_left.symm
  constructor
  · rintro ⟨W, M, x, hx⟩ w hs ht
    rw [separator, Formula.mem_sat_conj, Formula.mem_sat_conj, Formula.mem_sat_box,
      Formula.mem_sat_box, Formula.mem_sat_box] at hx
    obtain ⟨htotal, hp, hnp⟩ := hx
    let R := progRel M [] (anyAction (A := A))
    have hstar : progRel M [] (.star anyAction) = R∗ := rfl
    have run : ∀ (v : List (A ⊕ Empty)) y, (x, y) ∈ R∗ →
        ∃ z, (y, z) ∈ wordRel M.act (v.map (Sum.map id Empty.elim)) := by
      intro v
      induction v with
      | nil => exact fun y _ ↦ ⟨y, RelationKleene.mem_one.2 rfl⟩
      | cons l v ih =>
        intro y hy
        rcases l with a | e
        · obtain ⟨u, hu⟩ := (mem_sat_total M y).1 (htotal y (hstar ▸ hy)) a
          have hxu : (x, u) ∈ R∗ := by
            have : R∗ * R ≤ R∗ := kstar_mul_le_kstar
            exact this (RelationKleene.mem_mul.2 ⟨y, hy, act_le_anyAction M a hu⟩)
          obtain ⟨z, hz⟩ := ih u hxu
          exact ⟨z, RelationKleene.mem_mul.2 ⟨u, hu, hz⟩⟩
        · exact e.elim
    have hx : (x, x) ∈ R∗ :=
      (one_le_kstar : 1 ≤ R∗) (RelationKleene.mem_one.2 rfl)
    obtain ⟨z, hz⟩ := run w x hx
    have reach : ∀ (rs : List (Term Empty A)) (r : Term Empty A), w ∈ r.lang (langDenot rs) →
        (x, z) ∈ progRel M (rs.map (testFree Unit)) (testFree Unit r) := fun rs r hw ↦ by
      rw [progRel_testFree]
      exact ⟨_, ⟨w, hw, rfl⟩, hz⟩
    have h₁ := hp z (reach ps s hs)
    have h₂ := hnp z (reach qs t ht)
    rw [Formula.mem_sat_neg] at h₂
    exact h₂ h₁
  · intro h
    let val : Unit → Set (List A) := fun _ ↦ letters '' s.lang (langDenot ps)
    refine ⟨List A, wordModel val, [], ?_⟩
    rw [separator, Formula.mem_sat_conj, Formula.mem_sat_conj, Formula.mem_sat_box,
      Formula.mem_sat_box, Formula.mem_sat_box]
    refine ⟨fun y _ ↦ (mem_sat_total _ y).2 fun a ↦ ⟨y ++ [a], rfl⟩, fun y hy ↦ ?_,
      fun y hy ↦ ?_⟩
    · obtain ⟨w, hw, rfl⟩ := (mem_progRel_wordModel val ps s _ _).1 hy
      rw [Formula.sat]
      exact ⟨w, hw, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := (mem_progRel_wordModel val qs t _ _).1 hy
      rw [Formula.mem_sat_neg, Formula.sat]
      rintro ⟨v, hv, hvw⟩
      exact h (letters_injective hvw ▸ hv) hw

end Separator

/-! ## Programs for the tiles -/

section Tiles

variable {m k : ℕ}

/-- The letters of the programs: the number of a tile, or a letter of its words. -/
abbrev TileLetter (k m : ℕ) := Fin k ⊕ Fin m

/-- The program that performs a word. The call fails, as there are only two procedures. -/
def wordTerm (u : List (TileLetter k m)) : Term Empty (TileLetter k m) :=
  u.foldr (fun a t ↦ .seq (.act a) t) (.star (.call 2))

/-- Either perform `base`, or announce a tile, call procedure `j`, and write the word of the
tile. -/
def body (j : ℕ) (tile : Fin k → List (Fin m)) (base : List (Fin m)) :
    Term Empty (TileLetter k m) :=
  (List.finRange k).foldr (fun i t ↦ .choice
    (.seq (.act (.inl i)) (.seq (.call j) (wordTerm ((tile i).map .inr)))) t)
    (wordTerm (base.map .inr))

/-- Procedure `0` writes the start word and the bottom words, procedure `1` the top words. -/
def tileProcs (top bot : Fin k → List (Fin m)) (w : List (Fin m)) :
    List (Term Empty (TileLetter k m)) :=
  [body 0 bot w, body 1 top []]

/-- The program that writes tiles and then the end word. -/
def endProg (t : List (Fin m)) : Term Empty (TileLetter k m) :=
  .seq (.call 1) (wordTerm (t.map .inr))

/-- The word of a sequence of tiles, followed by `x`. -/
private def code (I : List (Fin k)) (x : List (Fin m)) : List (TileLetter k m ⊕ Empty) :=
  (I.reverse.map Sum.inl ++ x.map Sum.inr).map Sum.inl

private theorem code_inj {I J : List (Fin k)} {x y : List (Fin m)} (h : code I x = code J y) :
    I = J ∧ x = y := by
  have h' := List.map_injective_iff.2 Sum.inl_injective h
  have left : ∀ (J : List (Fin k)) (z : List (Fin m)),
      (J.map Sum.inl ++ z.map Sum.inr).filterMap Sum.getLeft? = J := fun J z ↦ by
    simp [List.filterMap_append, List.filterMap_map, Function.comp_def]
  have right : ∀ (J : List (Fin k)) (z : List (Fin m)),
      (J.map Sum.inl ++ z.map Sum.inr).filterMap Sum.getRight? = z := fun J z ↦ by
    simp [List.filterMap_append, List.filterMap_map, Function.comp_def]
  have h₁ := congrArg (List.filterMap Sum.getLeft?) h'
  have h₂ := congrArg (List.filterMap Sum.getRight?) h'
  rw [left, left, List.reverse_inj] at h₁
  rw [right, right] at h₂
  exact ⟨h₁, h₂⟩

private theorem lang_wordTerm {ρ : ℕ → Language (TileLetter k m ⊕ Empty)} (h : ρ 2 = 0)
    (u : List (TileLetter k m)) : (wordTerm u).lang ρ = {u.map .inl} := by
  induction u with
  | nil =>
    change (ρ 2)∗ = _
    rw [h, kstar_zero]
    rfl
  | cons a u ih =>
    change ({[.inl a]} : Language (TileLetter k m ⊕ Empty)) * (wordTerm u).lang ρ = _
    rw [ih]
    exact Set.image2_singleton

private theorem mem_lang_body {ρ : ℕ → Language (TileLetter k m ⊕ Empty)} (h : ρ 2 = 0) (j : ℕ)
    (tile : Fin k → List (Fin m)) (base : List (Fin m)) (v : List (TileLetter k m ⊕ Empty)) :
    v ∈ (body j tile base).lang ρ ↔ v = code [] base ∨ ∃ i, ∃ u ∈ ρ j,
      v = .inl (.inl i) :: (u ++ ((tile i).map .inr).map .inl) := by
  have key : ∀ l : List (Fin k), v ∈ (l.foldr (fun i t ↦ .choice
      (.seq (.act (.inl i)) (.seq (.call j) (wordTerm ((tile i).map .inr)))) t)
      (wordTerm (base.map .inr)) : Term Empty (TileLetter k m)).lang ρ ↔
      v = code [] base ∨ ∃ i ∈ l, ∃ u ∈ ρ j,
        v = .inl (.inl i) :: (u ++ ((tile i).map .inr).map .inl) := by
    intro l
    induction l with
    | nil =>
      rw [List.foldr_nil, lang_wordTerm h]
      simp only [List.not_mem_nil, false_and, exists_false, or_false]
      exact Set.mem_singleton_iff
    | cons i l ih =>
      have hi : v ∈ (Term.seq (.act (.inl i)) (.seq (.call j) (wordTerm ((tile i).map .inr)))
          : Term Empty (TileLetter k m)).lang ρ ↔
          ∃ u ∈ ρ j, v = .inl (.inl i) :: (u ++ ((tile i).map .inr).map .inl) := by
        rw [Term.lang, Term.lang, Term.lang, lang_wordTerm h]
        constructor
        · rintro ⟨_, rfl, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
          exact ⟨u, hu, rfl⟩
        · rintro ⟨u, hu, rfl⟩
          exact ⟨_, rfl, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
      rw [List.foldr_cons, Term.lang, Language.mem_add, hi, ih, List.exists_mem_cons_iff]
      exact or_left_comm
  rw [body, key]
  simp only [List.mem_finRange, true_and]

private theorem code_cons (i : Fin k) (I : List (Fin k)) (x y : List (Fin m)) :
    .inl (.inl i) :: (code I.reverse x ++ (y.map .inr).map .inl) =
      code (i :: I).reverse (x ++ y) := by
  simp [code]

/-- The words of a procedure that writes tiles. -/
private theorem mem_langDenot (top bot : Fin k → List (Fin m)) (w : List (Fin m))
    (j : ℕ) (tile : Fin k → List (Fin m)) (base : List (Fin m))
    (hjt : j = 0 ∧ tile = bot ∧ base = w ∨ j = 1 ∧ tile = top ∧ base = [])
    (v : List (TileLetter k m ⊕ Empty)) :
    v ∈ langDenot (tileProcs top bot w) j ↔
      ∃ J, v = code J (base ++ J.flatMap tile) := by
  let S : (Fin k → List (Fin m)) → List (Fin m) → Language (TileLetter k m ⊕ Empty) :=
    fun tile base ↦ {v | ∃ J, v = code J (base ++ J.flatMap tile)}
  let R : ℕ → Language (TileLetter k m ⊕ Empty)
    | 0 => S bot w
    | 1 => S top []
    | _ => 0
  have step : ∀ (j : ℕ) (tile : Fin k → List (Fin m)) (base : List (Fin m)),
      R j = S tile base → (body j tile base).lang R ≤ S tile base := by
    intro j tile base hR v hv
    rcases (mem_lang_body rfl _ _ _ _).1 hv with rfl | ⟨i, u, hu, rfl⟩
    · exact ⟨[], by rw [List.flatMap_nil, List.append_nil]⟩
    · rw [hR] at hu
      obtain ⟨J, rfl⟩ := hu
      refine ⟨J ++ [i], ?_⟩
      simp [code]
  constructor
  · intro hv
    have hle : ∀ n, langDenot (tileProcs top bot w) n ≤ R n := by
      intro n
      refine OrderHom.lfp_le (langStep (tileProcs top bot w)) (a := R) (fun n ↦ ?_) n
      match n with
      | 0 => exact step 0 bot w rfl
      | 1 => exact step 1 top [] rfl
      | _ + 2 => exact bot_le
    rcases hjt with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    exacts [hle 0 hv, hle 1 hv]
  · rintro ⟨J, rfl⟩
    have hj : (tileProcs top bot w)[j]? = some (body j tile base) := by
      rcases hjt with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl
    have h2 : langDenot (tileProcs top bot w) 2 = 0 := by
      rw [langDenot_eq]
      rfl
    induction J using List.reverseRecOn with
    | nil =>
      rw [langDenot_eq, hj, List.flatMap_nil, List.append_nil]
      exact (mem_lang_body h2 _ _ _ _).2 (Or.inl rfl)
    | append_singleton J i ih =>
      rw [langDenot_eq, hj]
      refine (mem_lang_body h2 _ _ _ _).2 (Or.inr ⟨i, _, ih, ?_⟩)
      simp [code]

private theorem mem_lang_start (top bot : Fin k → List (Fin m)) (w : List (Fin m))
    (v : List (TileLetter k m ⊕ Empty)) :
    v ∈ (Term.call 0 : Term Empty (TileLetter k m)).lang (langDenot (tileProcs top bot w)) ↔
      ∃ J, v = code J (w ++ J.flatMap bot) :=
  mem_langDenot top bot w 0 bot w (Or.inl ⟨rfl, rfl, rfl⟩) v

private theorem mem_lang_end (top bot : Fin k → List (Fin m)) (w t : List (Fin m))
    (v : List (TileLetter k m ⊕ Empty)) :
    v ∈ (endProg t).lang (langDenot (tileProcs top bot w)) ↔
      ∃ J, v = code J (J.flatMap top ++ t) := by
  have h2 : langDenot (tileProcs top bot w) 2 = 0 := by
    rw [langDenot_eq]
    rfl
  have h1 := mem_langDenot top bot w 1 top [] (Or.inr ⟨rfl, rfl, rfl⟩)
  rw [endProg, Term.lang, Term.lang, lang_wordTerm h2, Language.mem_mul]
  constructor
  · rintro ⟨u, hu, _, rfl, rfl⟩
    obtain ⟨J, rfl⟩ := (h1 u).1 hu
    exact ⟨J, by simp [code]⟩
  · rintro ⟨J, rfl⟩
    exact ⟨_, (h1 _).2 ⟨J, rfl⟩, _, rfl, by simp [code]⟩

/-- The two programs have a word in common exactly when the tiles have a solution. -/
theorem disjoint_tiles_iff (top bot : Fin k → List (Fin m)) (w t : List (Fin m)) :
    Disjoint (α := Set (List (TileLetter k m ⊕ Empty)))
        ((Term.call 0 : Term Empty (TileLetter k m)).lang (langDenot (tileProcs top bot w)))
        ((endProg t).lang (langDenot (tileProcs top bot w))) ↔
      ¬Correspondence top bot w t := by
  refine Set.disjoint_left.trans ?_
  constructor
  · rintro h ⟨I, hI⟩
    exact h ((mem_lang_start top bot w _).2 ⟨I, rfl⟩)
      ((mem_lang_end top bot w t _).2 ⟨I, by rw [hI]⟩)
  · intro h v hs ht
    obtain ⟨I, rfl⟩ := (mem_lang_start top bot w v).1 hs
    obtain ⟨J, hJ⟩ := (mem_lang_end top bot w t _).1 ht
    obtain ⟨rfl, e⟩ := code_inj hJ
    exact h ⟨I, e⟩

/-- The formula for the tiles, with start word `w` and end word `t`. -/
noncomputable def hardFormula (top bot : Fin k → List (Fin m)) (t w : List (Fin m)) :
    Formula Unit (TileLetter k m) :=
  separator (tileProcs top bot w) (.call 0) (tileProcs top bot w) (endProg t)

/-- The formula is satisfiable exactly when the tiles have no solution. -/
theorem satisfiable_hard_iff (top bot : Fin k → List (Fin m)) (t w : List (Fin m)) :
    Satisfiable (hardFormula top bot t w) ↔ ¬Correspondence top bot w t := by
  rw [hardFormula, satisfiable_separator_iff, disjoint_tiles_iff]

end Tiles

/-! ## Undecidability -/

/-- Disjointness of recursive programs is undecidable, even when only the start word of the
procedures varies. -/
theorem exists_not_computablePred_disjoint :
    ∃ (m k : ℕ) (top bot : Fin k → List (Fin m)) (t : List (Fin m)),
      ¬ComputablePred fun w ↦ Disjoint (α := Set (List (TileLetter k m ⊕ Empty)))
        ((Term.call 0 : Term Empty (TileLetter k m)).lang (langDenot (tileProcs top bot w)))
        ((endProg t).lang (langDenot (tileProcs top bot w))) := by
  obtain ⟨m, k, top, bot, t, h⟩ := exists_not_computablePred_correspondence
  refine ⟨m, k, top, bot, t, fun hd ↦ h ?_⟩
  exact hd.not.of_eq fun w ↦ by rw [disjoint_tiles_iff, not_not]

/-- The halting problem in PDL with recursive procedures: the `n`-th program halts exactly when
the formula of a word computable from `n` is unsatisfiable, that is, its negation is valid. -/
theorem exists_halting_iff_not_satisfiable :
    ∃ (m k : ℕ) (top bot : Fin k → List (Fin m)) (t : List (Fin m)) (s : ℕ → List (Fin m)),
      Computable s ∧ ∀ n, Halting n ↔ ¬Satisfiable (hardFormula top bot t (s n)) := by
  obtain ⟨m, k, top, bot, t, s, hs, h⟩ := exists_correspondence_of_halting
  exact ⟨m, k, top, bot, t, s, hs, fun n ↦ by rw [satisfiable_hard_iff, not_not, h]⟩

/-- Satisfiability in PDL with recursive procedures is not semi-decidable. -/
theorem exists_not_rePred_satisfiable :
    ∃ (m k : ℕ) (top bot : Fin k → List (Fin m)) (t : List (Fin m)),
      ¬REPred fun w ↦ Satisfiable (hardFormula top bot t w) := by
  obtain ⟨m, k, top, bot, t, s, hs, h⟩ := exists_halting_iff_not_satisfiable
  exact ⟨m, k, top, bot, t, not_rePred_of_not_halting hs fun n ↦ by rw [h, not_not]⟩

/-- Satisfiability in PDL with recursive procedures is undecidable. -/
theorem exists_not_computablePred_satisfiable :
    ∃ (m k : ℕ) (top bot : Fin k → List (Fin m)) (t : List (Fin m)),
      ¬ComputablePred fun w ↦ Satisfiable (hardFormula top bot t w) := by
  obtain ⟨m, k, top, bot, t, h⟩ := exists_not_computablePred_correspondence
  refine ⟨m, k, top, bot, t, fun hd ↦ h ?_⟩
  exact hd.not.of_eq fun w ↦ by rw [satisfiable_hard_iff, not_not]

/-- Validity in PDL with recursive procedures is undecidable. -/
theorem exists_not_computablePred_valid :
    ∃ (m k : ℕ) (top bot : Fin k → List (Fin m)) (t : List (Fin m)),
      ¬ComputablePred fun w ↦ ∀ (W : Type) (M : Model Unit (TileLetter k m) W) (x : W),
        x ∈ (Formula.neg (hardFormula top bot t w)).sat M := by
  obtain ⟨m, k, top, bot, t, h⟩ := exists_not_computablePred_correspondence
  refine ⟨m, k, top, bot, t, fun hd ↦ h (hd.of_eq fun w ↦ ?_)⟩
  rw [← not_not (a := Correspondence top bot w t), ← satisfiable_hard_iff]
  simp only [Formula.mem_sat_neg, Satisfiable, Set.Nonempty, not_exists]

end LeanLab.PDL
