/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import LeanLab.Algebra.Kleene.Tests

/-!
# Propositional dynamic logic with recursive procedures

Programs are regular programs that may also call procedures. A formula `[procs; main] φ` carries its
own list of procedures, which may call each other. Tests inside them are formulas, and these carry
their own procedures, so a test never refers to the procedures around it. This keeps the meaning of
the procedures monotone: it is their least fixed point.

* `PDL.Formula.sat`: the states of a model in which a formula holds.
* `PDL.denot_eq`: a procedure means the same as its body.
* `PDL.denot_le_of_preserves`: the recursion rule, for proving properties of all runs.
* `PDL.sat_box_call`, `PDL.sat_box_seq`, …: the axioms of PDL.
-/

open Computability
open scoped LeanLab.RelationKleene

namespace LeanLab.PDL

/-- Programs over atomic actions `A`, with tests in `F` and procedure calls by number. -/
inductive Term (F A : Type*) where
  /-- An atomic action. -/
  | act (a : A)
  /-- A call of the `i`-th procedure. A call of a procedure that does not exist never returns. -/
  | call (i : ℕ)
  /-- Continue if the test holds. -/
  | test (φ : F)
  /-- Sequential composition. -/
  | seq (s t : Term F A)
  /-- Nondeterministic choice. -/
  | choice (s t : Term F A)
  /-- Iteration. -/
  | star (t : Term F A)

/-- Formulas over atomic propositions `P` and atomic actions `A`. -/
inductive Formula (P A : Type*) where
  /-- An atomic proposition. -/
  | atom (p : P)
  /-- Falsity. -/
  | falsum
  /-- Implication. -/
  | imp (φ ψ : Formula P A)
  /-- `φ` holds after every run of `main`, where `main` may call the procedures `procs`. -/
  | box (procs : List (Term (Formula P A) A)) (main : Term (Formula P A) A) (φ : Formula P A)

/-- A Kripke model with states `W`. -/
structure Model (P A W : Type*) where
  /-- Where each atomic proposition holds. -/
  val : P → Set W
  /-- What each atomic action does. -/
  act : A → SetRel W W

namespace Term

variable {F G A W : Type*}

/-- Replace every test. -/
def map (f : F → G) : Term F A → Term G A
  | .act a => .act a
  | .call i => .call i
  | .test φ => .test (f φ)
  | .seq s t => .seq (s.map f) (t.map f)
  | .choice s t => .choice (s.map f) (t.map f)
  | .star t => .star (t.map f)

/-- The relation of a program whose tests are sets of states, when the procedures mean `ρ`. -/
def rel (act : A → SetRel W W) (ρ : ℕ → SetRel W W) : Term (Set W) A → SetRel W W
  | .act a => act a
  | .call i => ρ i
  | .test s => RelationKleene.testRel s
  | .seq s t => s.rel act ρ * t.rel act ρ
  | .choice s t => s.rel act ρ + t.rel act ρ
  | .star t => (t.rel act ρ)∗

theorem rel_mono (act : A → SetRel W W) (t : Term (Set W) A) :
    Monotone fun ρ ↦ t.rel act ρ := by
  intro ρ σ h
  induction t with
  | act a => exact le_rfl
  | call i => exact h i
  | test s => exact le_rfl
  | seq s t ihs iht => exact mul_le_mul' ihs iht
  | choice s t ihs iht => exact add_le_add ihs iht
  | star t ih => exact kstar_mono ih

end Term

variable {P A W : Type*}

/-- One unfolding of every procedure. -/
def step (act : A → SetRel W W) (procs : List (Term (Set W) A)) :
    (ℕ → SetRel W W) →o (ℕ → SetRel W W) where
  toFun ρ i := (procs[i]?).elim ∅ (Term.rel act ρ)
  monotone' ρ σ h i := by
    change (procs[i]?).elim ∅ (Term.rel act ρ) ≤ (procs[i]?).elim ∅ (Term.rel act σ)
    cases hi : procs[i]? with
    | none => exact le_rfl
    | some t => exact Term.rel_mono act t h

/-- The meaning of the procedures: the least fixed point of unfolding them. -/
def denot (act : A → SetRel W W) (procs : List (Term (Set W) A)) : ℕ → SetRel W W :=
  (step act procs).lfp

/-- A procedure means the same as its body. -/
theorem denot_eq (act : A → SetRel W W) (procs : List (Term (Set W) A)) (i : ℕ) :
    denot act procs i = (procs[i]?).elim ∅ (Term.rel act (denot act procs)) :=
  (congrFun (step act procs).map_lfp i).symm

theorem denot_of_getElem? {act : A → SetRel W W} {procs : List (Term (Set W) A)} {i : ℕ}
    {t : Term (Set W) A} (h : procs[i]? = some t) :
    denot act procs i = t.rel act (denot act procs) := by
  rw [denot_eq, h]; rfl

/-- The recursion rule: if unfolding any body preserves the bounds `R`, then `R` bounds the
procedures. This is Scott induction. -/
theorem denot_le_of_preserves {act : A → SetRel W W} {procs : List (Term (Set W) A)}
    {R : ℕ → SetRel W W} (h : ∀ i t, procs[i]? = some t → t.rel act R ≤ R i) (i : ℕ) :
    denot act procs i ≤ R i := by
  refine OrderHom.lfp_le (step act procs) (a := R) (fun j ↦ ?_) i
  change (procs[j]?).elim ∅ (Term.rel act R) ≤ R j
  cases hj : procs[j]? with
  | none => exact Set.empty_subset _
  | some t => exact h j t hj

mutual

/-- The states of `M` in which a formula holds. The procedures mean the intersection of all
assignments that unfolding does not enlarge, which is their least fixed point. -/
def Formula.sat (M : Model P A W) : Formula P A → Set W
  | .atom p => M.val p
  | .falsum => ∅
  | .imp φ ψ => (φ.sat M)ᶜ ∪ ψ.sat M
  | .box procs main φ =>
    (termRel M main (sInf {ρ | ∀ i, ((termRels M procs)[i]?).elim ∅ (· ρ) ≤ ρ i})).core (φ.sat M)

/-- The relation of a program, when the procedures mean `ρ`. -/
def termRel (M : Model P A W) : Term (Formula P A) A → (ℕ → SetRel W W) → SetRel W W
  | .act a => fun _ ↦ M.act a
  | .call i => fun ρ ↦ ρ i
  | .test φ => fun _ ↦ RelationKleene.testRel (φ.sat M)
  | .seq s t => fun ρ ↦ termRel M s ρ * termRel M t ρ
  | .choice s t => fun ρ ↦ termRel M s ρ + termRel M t ρ
  | .star t => fun ρ ↦ (termRel M t ρ)∗

/-- `termRel` on a list of programs. -/
def termRels (M : Model P A W) :
    List (Term (Formula P A) A) → List ((ℕ → SetRel W W) → SetRel W W)
  | [] => []
  | t :: l => termRel M t :: termRels M l

end

/-- The program with each test replaced by the set of states of `M` where it holds. -/
abbrev evalTerm (M : Model P A W) (t : Term (Formula P A) A) : Term (Set W) A :=
  t.map (Formula.sat M)

/-- `evalTerm` on a list of procedures. -/
abbrev evalTerms (M : Model P A W) (l : List (Term (Formula P A) A)) : List (Term (Set W) A) :=
  l.map (evalTerm M)

theorem termRel_eq (M : Model P A W) (t : Term (Formula P A) A) (ρ : ℕ → SetRel W W) :
    termRel M t ρ = (evalTerm M t).rel M.act ρ := by
  induction t <;> simp only [termRel, evalTerm, Term.map, Term.rel, *]

theorem termRels_getElem? (M : Model P A W) (l : List (Term (Formula P A) A)) (i : ℕ) :
    (termRels M l)[i]? = (l[i]?).map (termRel M) := by
  induction l generalizing i with
  | nil => simp [termRels]
  | cons t l ih => cases i <;> simp [termRels, ih]

theorem sInf_eq_denot (M : Model P A W) (procs : List (Term (Formula P A) A)) :
    sInf {ρ | ∀ i, ((termRels M procs)[i]?).elim ∅ (· ρ) ≤ ρ i} =
      denot M.act (evalTerms M procs) := by
  have key : ∀ (ρ : ℕ → SetRel W W) (i : ℕ), ((termRels M procs)[i]?).elim ∅ (· ρ) =
      step M.act (evalTerms M procs) ρ i := fun ρ i ↦ by
    change _ = ((evalTerms M procs)[i]?).elim ∅ (Term.rel M.act ρ)
    rw [termRels_getElem?, List.getElem?_map]
    cases procs[i]? with
    | none => rfl
    | some t => exact termRel_eq M t ρ
  simp only [key]
  rfl

/-- The relation of the program `main` with procedures `procs` in the model `M`. -/
def progRel (M : Model P A W) (procs : List (Term (Formula P A) A))
    (main : Term (Formula P A) A) : SetRel W W :=
  (evalTerm M main).rel M.act (denot M.act (evalTerms M procs))

namespace Formula

variable (M : Model P A W) (procs : List (Term (Formula P A) A)) (s t : Term (Formula P A) A)
  (φ ψ : Formula P A)

theorem mem_sat_box (x : W) :
    x ∈ (box procs t φ).sat M ↔ ∀ y, (x, y) ∈ progRel M procs t → y ∈ φ.sat M := by
  rw [sat, sInf_eq_denot, termRel_eq]
  exact Iff.rfl

theorem sat_box : (box procs t φ).sat M = (progRel M procs t).core (φ.sat M) := by
  rw [sat, sInf_eq_denot, termRel_eq, progRel]

/-- A call may be replaced by the body of the procedure. -/
theorem sat_box_call {i : ℕ} (h : procs[i]? = some t) :
    (box procs (.call i) φ).sat M = (box procs t φ).sat M := by
  have key : progRel M procs (.call i) = progRel M procs t := by
    exact denot_of_getElem? (by rw [List.getElem?_map, h]; rfl)
  rw [sat_box, sat_box, key]

theorem sat_box_seq :
    (box procs (.seq s t) φ).sat M = (box procs s (box procs t φ)).sat M := by
  simp only [sat_box, progRel, evalTerm, Term.map, Term.rel]
  exact SetRel.core_comp _ _ _

theorem sat_box_choice :
    (box procs (.choice s t) φ).sat M = (box procs s φ).sat M ∩ (box procs t φ).sat M := by
  ext x
  simp only [Set.mem_inter_iff, mem_sat_box, progRel, evalTerm, Term.map, Term.rel,
    RelationKleene.mem_add, or_imp, forall_and]

theorem sat_box_test : (box procs (.test ψ) φ).sat M = (imp ψ φ).sat M := by
  have key : progRel M procs (.test ψ) = RelationKleene.testRel (ψ.sat M) := rfl
  rw [sat_box, key, sat]
  ext x
  constructor
  · intro h
    by_cases hx : x ∈ ψ.sat M
    · exact Or.inr (h (RelationKleene.mem_testRel.2 ⟨rfl, hx⟩))
    · exact Or.inl hx
  · intro h y hy
    obtain ⟨rfl, hx⟩ := RelationKleene.mem_testRel.1 hy
    exact h.resolve_left (not_not_intro hx)

/-- The unfolding axiom of iteration. -/
theorem sat_box_star :
    (box procs (.star t) φ).sat M = φ.sat M ∩ (box procs t (box procs (.star t) φ)).sat M := by
  have key : progRel M procs (.star t) =
      1 + progRel M procs t * progRel M procs (.star t) := by
    simp only [progRel, evalTerm, Term.map, Term.rel, one_add_mul_kstar]
  ext x
  rw [Set.mem_inter_iff, mem_sat_box, mem_sat_box]
  simp only [mem_sat_box]
  conv_lhs => rw [key]
  simp only [RelationKleene.mem_add, RelationKleene.mem_one, RelationKleene.mem_mul, or_imp,
    forall_and, forall_exists_index, and_imp]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h x rfl, fun y hy z hz ↦ h' z y hy hz⟩
  · rintro ⟨h, h'⟩
    exact ⟨fun y hy ↦ hy ▸ h, fun z y hy hz ↦ h' y hy z hz⟩

/-- Negation. -/
def neg (φ : Formula P A) : Formula P A := .imp φ .falsum

/-- Conjunction. -/
def conj (φ ψ : Formula P A) : Formula P A := neg (.imp φ (neg ψ))

/-- Some run of the program, without procedures, exists. -/
def can (t : Term (Formula P A) A) : Formula P A := neg (.box [] t .falsum)

theorem mem_sat_neg (x : W) : x ∈ (neg φ).sat M ↔ x ∉ φ.sat M := by
  rw [neg, sat, sat, Set.union_empty, Set.mem_compl_iff]

theorem mem_sat_conj (x : W) : x ∈ (conj φ ψ).sat M ↔ x ∈ φ.sat M ∧ x ∈ ψ.sat M := by
  rw [conj, mem_sat_neg, sat, Set.mem_union, Set.mem_compl_iff, mem_sat_neg, not_or, not_not,
    not_not]

theorem mem_sat_can (t : Term (Formula P A) A) (x : W) :
    x ∈ (can t).sat M ↔ ∃ y, (x, y) ∈ progRel M [] t := by
  rw [can, mem_sat_neg, mem_sat_box]
  simp only [sat, Set.mem_empty_iff_false]
  exact ⟨fun k ↦ by_contra fun hn ↦ k fun y hy ↦ hn ⟨y, hy⟩, fun ⟨y, hy⟩ k ↦ k y hy⟩

end Formula

end LeanLab.PDL
