/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import LeanLab.Logic.PDL.Basic

/-!
# Tail recursion adds nothing to PDL

A program is tail recursive if procedure calls only occur as the last thing that it does.

* `PDL.exists_regular`: tail recursive programs with procedures are equivalent, in every model, to
  programs without calls.
* `PDL.exists_regular_box`: so every tail recursive `[procs; main] φ` is equivalent to a formula of
  ordinary PDL.

The proof solves the right-linear system of the procedures with `KleeneLinear.solve`.
-/

open Computability
open scoped LeanLab.RelationKleene

namespace LeanLab.PDL

universe w

namespace Term

variable {F A W : Type*}

/-- The program calls no procedure. -/
def CallFree : Term F A → Prop
  | .act _ => True
  | .call _ => False
  | .test _ => True
  | .seq s t => s.CallFree ∧ t.CallFree
  | .choice s t => s.CallFree ∧ t.CallFree
  | .star t => t.CallFree

/-- Calls only occur in tail position. -/
def Tail : Term F A → Prop
  | .act _ => True
  | .call _ => True
  | .test _ => True
  | .seq s t => s.CallFree ∧ t.Tail
  | .choice s t => s.Tail ∧ t.Tail
  | .star t => t.CallFree

/-- What a call-free program does does not depend on the procedures. -/
theorem rel_callFree (act : A → SetRel W W) (e : F → Set W) {t : Term F A} (h : t.CallFree)
    (ρ σ : ℕ → SetRel W W) : (t.map e).rel act ρ = (t.map e).rel act σ := by
  induction t with
  | act a => rfl
  | call i => exact h.elim
  | test φ => rfl
  | seq s t ihs iht => simp only [map, rel, ihs h.1, iht h.2]
  | choice s t ihs iht => simp only [map, rel, ihs h.1, iht h.2]
  | star t ih => simp only [map, rel, ih h]

variable (z o : F)

/-- The coefficient of a call of the `j`-th procedure in a tail recursive program: what is done
before calling it. `z` is a test that never holds and `o` one that always holds. -/
def coeff (j : ℕ) : Term F A → Term F A
  | .call i => if i = j then .test o else .test z
  | .seq s t => .seq s (coeff j t)
  | .choice s t => .choice (coeff j s) (coeff j t)
  | _ => .test z

/-- The part of a tail recursive program that ends without a call. -/
def base : Term F A → Term F A
  | .call _ => .test z
  | .seq s t => .seq s (base t)
  | .choice s t => .choice (base s) (base t)
  | t => t

theorem callFree_coeff (j : ℕ) {t : Term F A} (h : t.Tail) : (t.coeff z o j).CallFree := by
  induction t with
  | act a => trivial
  | call i =>
    rw [coeff]
    split <;> trivial
  | test φ => trivial
  | seq s t _ iht => exact ⟨h.1, iht h.2⟩
  | choice s t ihs iht => exact ⟨ihs h.1, iht h.2⟩
  | star t _ => trivial

theorem callFree_base {t : Term F A} (h : t.Tail) : (t.base z).CallFree := by
  induction t with
  | act a => trivial
  | call i => trivial
  | test φ => trivial
  | seq s t _ iht => exact ⟨h.1, iht h.2⟩
  | choice s t ihs iht => exact ⟨ihs h.1, iht h.2⟩
  | star t _ => exact h

end Term

variable {F A W : Type*}

open Term KleeneLinear

private theorem testRel_empty {e : F → Set W} {z : F} (hz : e z = ∅) :
    RelationKleene.testRel (e z) = (0 : SetRel W W) := by
  rw [hz]
  exact (KleeneAlgebraWithTests.test_bot (B := Set W) (K := SetRel W W))

private theorem testRel_univ {e : F → Set W} {o : F} (ho : e o = Set.univ) :
    RelationKleene.testRel (e o) = (1 : SetRel W W) := by
  rw [ho]
  exact (KleeneAlgebraWithTests.test_top (B := Set W) (K := SetRel W W))

/-- A tail recursive program is linear in the meanings of the procedures. -/
theorem rel_eq_sum {act : A → SetRel W W} {e : F → Set W} {z o : F} (hz : e z = ∅)
    (ho : e o = Set.univ) {n : ℕ} {ρ : ℕ → SetRel W W} (hρ : ∀ j, n ≤ j → ρ j = 0)
    {t : Term F A} (ht : t.Tail) :
    (t.map e).rel act ρ =
      ∑ j ∈ Finset.range n, ((t.coeff z o j).map e).rel act ρ * ρ j +
        ((t.base z).map e).rel act ρ := by
  have hzero : ∑ j ∈ Finset.range n, ((Term.test z : Term F A).map e).rel act ρ * ρ j = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [map, rel, testRel_empty hz, zero_mul]
  induction t with
  | act a => simp only [coeff, base]; rw [hzero, zero_add]
  | test φ => simp only [coeff, base]; rw [hzero, zero_add]
  | star t _ => simp only [coeff, base]; rw [hzero, zero_add]
  | call i =>
    have key : ∀ j, (((Term.call i : Term F A).coeff z o j).map e).rel act ρ * ρ j =
        if i = j then ρ j else 0 := fun j ↦ by
      rw [coeff]
      split
      · rw [map, rel, testRel_univ ho, one_mul]
      · rw [map, rel, testRel_empty hz, zero_mul]
    simp only [key, Finset.sum_ite_eq, Finset.mem_range, base, map, rel, testRel_empty hz,
      add_zero]
    split
    · rfl
    · exact hρ i (not_lt.1 ‹_›)
  | seq s t _ iht =>
    simp only [coeff, base, map, rel]
    conv_lhs => rw [iht ht.2]
    simp only [mul_add, Finset.mul_sum, mul_assoc]
  | choice s t ihs iht =>
    simp only [coeff, base, map, rel]
    conv_lhs => rw [ihs ht.1, iht ht.2]
    simp only [add_mul, Finset.sum_add_distrib]
    abel

private theorem callFree_foldr {c y : ℕ → Term F A} {d : Term F A} (hd : d.CallFree) :
    ∀ l : List ℕ, (∀ j ∈ l, (c j).CallFree ∧ (y j).CallFree) →
      (l.foldr (fun j r ↦ Term.choice (.seq (c j) (y j)) r) d).CallFree
  | [], _ => hd
  | j :: l, h =>
    ⟨h j List.mem_cons_self, callFree_foldr hd l fun k hk ↦ h k (List.mem_cons_of_mem _ hk)⟩

private theorem callFree_solve {z : F} (n : ℕ) :
    ∀ (a : ℕ → ℕ → Term F A) (b : ℕ → Term F A), (∀ i j, (a i j).CallFree) →
      (∀ i, (b i).CallFree) →
      ∀ i, (solve Term.choice Term.seq Term.star (.test z) n a b i).CallFree := by
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro a b ha hb i
    have hy := ih (fun i j ↦ .choice (a i j) (.seq (.seq (a i n) (.star (a n n))) (a n j)))
      (fun i ↦ .choice (b i) (.seq (.seq (a i n) (.star (a n n))) (b n)))
      (fun i j ↦ ⟨ha i j, ⟨ha i n, ha n n⟩, ha n j⟩)
      (fun i ↦ ⟨hb i, ⟨ha i n, ha n n⟩, hb n⟩)
    simp only [solve]
    split
    · exact hy i
    · exact ⟨ha n n, callFree_foldr (hb n) _ fun j _ ↦ ⟨ha n j, hy j⟩⟩

/-- Tail recursive procedures can be replaced by programs without calls, the same ones in every
model. -/
theorem exists_regular_procs (z o : F) {procs : List (Term F A)} (h : ∀ t ∈ procs, t.Tail) :
    ∃ u : ℕ → Term F A, (∀ i, (u i).CallFree) ∧
      ∀ (W : Type w) (act : A → SetRel W W) (e : F → Set W), e z = ∅ → e o = Set.univ →
        ∀ i (σ : ℕ → SetRel W W),
          denot act (procs.map (Term.map e)) i = ((u i).map e).rel act σ := by
  set n := procs.length with hn
  set a : ℕ → ℕ → Term F A := fun i j ↦ (procs[i]?).elim (.test z) (coeff z o j) with ha
  set b : ℕ → Term F A := fun i ↦ (procs[i]?).elim (.test z) (base z) with hb
  have hcfa : ∀ i j, (a i j).CallFree := fun i j ↦ by
    simp only [ha]
    cases hi : procs[i]? with
    | none => trivial
    | some t => exact callFree_coeff z o j (h t (List.mem_of_getElem? hi))
  have hcfb : ∀ i, (b i).CallFree := fun i ↦ by
    simp only [hb]
    cases hi : procs[i]? with
    | none => trivial
    | some t => exact callFree_base z (h t (List.mem_of_getElem? hi))
  set s := solve Term.choice Term.seq Term.star (.test z) n a b with hs
  set u : ℕ → Term F A := fun i ↦ if i < n then s i else .test z with hu
  have hcfs : ∀ i, (s i).CallFree := callFree_solve n a b hcfa hcfb
  have hcfu : ∀ i, (u i).CallFree := fun i ↦ by
    simp only [hu]
    split
    · exact hcfs i
    · trivial
  refine ⟨u, hcfu, fun W act e hz ho i σ ↦ ?_⟩
  rw [rel_callFree act e (hcfu i) σ 0]
  let eval : Term F A → SetRel W W := fun t ↦ (t.map e).rel act 0
  obtain ⟨hsol, hleast⟩ := solve_spec (add := Term.choice) (mul := Term.seq) (star := Term.star)
    (zero := .test z) eval (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) n a b
  rw [← hs] at hsol hleast
  have hnone : ∀ j, n ≤ j → denot act (procs.map (Term.map e)) j = 0 := fun j hj ↦ by
    rw [denot_eq, List.getElem?_eq_none (by rwa [List.length_map, ← hn])]
    rfl
  have hout : ∀ j, n ≤ j → eval (u j) = 0 := fun j hj ↦ by
    simp only [eval, hu, ite_eq_right (not_lt.2 hj), map, rel, testRel_empty hz]
  have hin : ∀ j < n, eval (u j) = eval (s j) := fun j hj ↦ by simp only [hu, ite_eq_left hj]
  -- A tail recursive body, in terms of the coefficients.
  have hbody : ∀ (ρ : ℕ → SetRel W W), (∀ j, n ≤ j → ρ j = 0) → ∀ j < n, ∀ t,
      procs[j]? = some t →
        (t.map e).rel act ρ = ∑ k ∈ Finset.range n, eval (a j k) * ρ k + eval (b j) := by
    intro ρ hρ j _ t ht
    have htail := h t (List.mem_of_getElem? ht)
    have haj : ∀ k, a j k = t.coeff z o k := fun k ↦ by simp only [ha, ht, Option.elim_some]
    have hbj : b j = t.base z := by simp only [hb, ht, Option.elim_some]
    rw [rel_eq_sum hz ho hρ htail, hbj]
    simp only [eval, haj]
    rw [rel_callFree act e (callFree_base z htail) ρ 0]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [rel_callFree act e (callFree_coeff z o k htail) ρ 0]
  apply le_antisymm
  · refine denot_le_of_preserves (R := fun j ↦ eval (u j)) (fun j t ht ↦ ?_) i
    rw [List.getElem?_map, Option.map_eq_some_iff] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    have hj : j < n := (List.getElem?_eq_some_iff.1 ht').1
    rw [hbody _ hout j hj t' ht', hin j hj,
      Finset.sum_congr rfl fun k hk ↦ by rw [hin k (Finset.mem_range.1 hk)]]
    exact hsol j hj
  · change eval (u i) ≤ _
    by_cases hi : i < n
    · rw [hin i hi]
      refine hleast _ (fun j hj ↦ ?_) i hi
      have ht : procs[j]? = some procs[j] := List.getElem?_eq_getElem hj
      rw [← hbody _ hnone j hj _ ht, denot_of_getElem? (t := procs[j].map e)
        (by rw [List.getElem?_map, ht]; rfl)]
    · rw [hout i (not_lt.1 hi)]
      exact Set.empty_subset _

/-- A tail recursive program with procedures is equivalent to one without calls. -/
theorem exists_regular (z o : F) {procs : List (Term F A)} (h : ∀ t ∈ procs, t.Tail)
    {main : Term F A} (hm : main.Tail) :
    ∃ v : Term F A, v.CallFree ∧
      ∀ (W : Type w) (act : A → SetRel W W) (e : F → Set W), e z = ∅ → e o = Set.univ →
        ∀ σ : ℕ → SetRel W W,
          (main.map e).rel act (denot act (procs.map (Term.map e))) = (v.map e).rel act σ := by
  obtain ⟨u, hcf, hu⟩ := exists_regular_procs.{w} z o h
  set n := procs.length with hn
  set v := (List.range n).foldr (fun j r ↦ Term.choice (.seq (main.coeff z o j) (u j)) r)
    (main.base z) with hv
  have hcfv : v.CallFree := callFree_foldr (callFree_base z hm) _ fun j _ ↦
    ⟨callFree_coeff z o j hm, hcf j⟩
  refine ⟨v, hcfv, fun W act e hz ho σ ↦ ?_⟩
  set ρ := denot act (procs.map (Term.map e)) with hρ
  rw [rel_callFree act e hcfv σ ρ]
  have hnone : ∀ j, n ≤ j → ρ j = 0 := fun j hj ↦ by
    rw [hρ, denot_eq, List.getElem?_eq_none (by rwa [List.length_map, ← hn])]
    rfl
  have hfold : ∀ l : List ℕ,
      ((l.foldr (fun j r ↦ Term.choice (.seq (main.coeff z o j) (u j)) r)
        (main.base z)).map e).rel act ρ =
      (l.map fun j ↦ ((main.coeff z o j).map e).rel act ρ * ρ j).sum +
        ((main.base z).map e).rel act ρ := by
    intro l
    induction l with
    | nil => simp only [List.foldr_nil, List.map_nil, List.sum_nil, zero_add]
    | cons j l ih =>
      rw [List.foldr_cons, List.map_cons, List.sum_cons, add_assoc, ← ih, map, rel, map, rel,
        ← hu W act e hz ho j ρ]
  rw [hv, hfold, rel_eq_sum hz ho hnone hm]
  rfl

/-- Every tail recursive formula `[procs; main] φ` is equivalent to a formula of ordinary PDL. -/
theorem exists_regular_box {P A : Type*} {procs : List (Term (Formula P A) A)}
    (h : ∀ t ∈ procs, t.Tail) {main : Term (Formula P A) A} (hm : main.Tail) :
    ∃ v : Term (Formula P A) A, v.CallFree ∧
      ∀ (W : Type w) (M : Model P A W) (φ : Formula P A),
        (Formula.box procs main φ).sat M = (Formula.box [] v φ).sat M := by
  obtain ⟨v, hv, h'⟩ := exists_regular.{w} Formula.falsum (.imp .falsum .falsum) h hm
  refine ⟨v, hv, fun W M φ ↦ ?_⟩
  have key : progRel M procs main = progRel M [] v :=
    h' W M.act (Formula.sat M) (by rw [Formula.sat])
      (by rw [Formula.sat, Formula.sat, Set.compl_empty, Set.union_empty]) _
  rw [Formula.sat_box, Formula.sat_box, key]

end LeanLab.PDL
