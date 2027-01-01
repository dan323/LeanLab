/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import LeanLab.Computability.TuringRewriting

/-!
# The correspondence problem is undecidable

One fixed machine halts on the input `n` exactly when the `n`-th program halts. Its halting is a
correspondence problem whose tiles do not depend on `n`.

* `exists_correspondence_of_halting`: fixed tiles, and start words computable from `n`, which have a
  solution exactly when the `n`-th program halts.
* `not_computablePred_of_halting`: so any property of words that answers this is undecidable.
* `not_rePred_of_not_halting`: a property of words that answers non-halting is not even
  semi-decidable.
* `exists_not_computablePred_correspondence`: there are fixed tiles for which no algorithm tells,
  from the start word, whether there is a solution.
-/

open Turing Turing.ToPartrec Turing.PartrecToTM2

namespace LeanLab

/-- The `n`-th program halts on the input `0`. -/
def Halting (n : ℕ) : Prop :=
  (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom

/-- A property of words that answers the halting problem on computable words is undecidable. -/
theorem not_computablePred_of_halting {α : Type*} [Primcodable α] {s : ℕ → α}
    (hs : Computable s) {p : α → Prop} (h : ∀ n, p (s n) ↔ Halting n) : ¬ComputablePred p := by
  intro hp
  obtain ⟨f, hf, e⟩ := ComputablePred.computable_iff.1 hp
  refine ComputablePred.halting_problem 0 (ComputablePred.computable_iff.2
    ⟨fun c ↦ f (s (Encodable.encode c)), hf.comp (hs.comp Computable.encode),
      funext fun c ↦ propext ?_⟩)
  have := h (Encodable.encode c)
  rw [Halting, Denumerable.ofNat_encode, e] at this
  exact this.symm

/-- A property of words that answers whether programs run forever is not even semi-decidable. -/
theorem not_rePred_of_not_halting {α : Type*} [Primcodable α] {s : ℕ → α} (hs : Computable s)
    {p : α → Prop} (h : ∀ n, p (s n) ↔ ¬Halting n) : ¬REPred p := by
  intro hp
  have key : REPred fun c : Nat.Partrec.Code ↦ p (s (Encodable.encode c)) :=
    Partrec.comp hp (hs.comp Computable.encode)
  refine ComputablePred.halting_problem_not_re 0 ?_
  have e : (fun c : Nat.Partrec.Code ↦ p (s (Encodable.encode c))) =
      fun c ↦ ¬(c.eval 0).Dom :=
    funext fun c ↦ propext <| by rw [h, Halting, Denumerable.ofNat_encode]
  exact e ▸ key

/-- The correspondence problem does not change when tiles are renumbered and letters renamed. -/
theorem correspondence_map {ι κ γ δ : Type*} (top bot : ι → List γ) (s t : List γ) (f : κ ≃ ι)
    {g : γ → δ} (hg : Function.Injective g) :
    Correspondence (fun k ↦ (top (f k)).map g) (fun k ↦ (bot (f k)).map g) (s.map g) (t.map g) ↔
      Correspondence top bot s t := by
  constructor
  · rintro ⟨I, h⟩
    refine ⟨I.map f, List.map_injective_iff.2 hg ?_⟩
    simpa only [List.map_append, List.map_flatMap, List.flatMap_map] using h
  · rintro ⟨I, h⟩
    refine ⟨I.map f.symm, ?_⟩
    have := congrArg (List.map g) h
    simpa only [List.map_append, List.map_flatMap, List.flatMap_map,
      Equiv.apply_symm_apply] using this

/-! ## A universal machine -/

private theorem exists_universal : ∃ c : Code, ∀ n, (c.eval [n]).Dom ↔ Halting n := by
  have hf : Partrec fun n : ℕ ↦
      Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0 :=
    Nat.Partrec.Code.eval_part.comp (Computable.ofNat _) (Computable.const 0)
  obtain ⟨c, hc⟩ := Code.exists_code (Nat.Partrec'.part_iff₁.2 hf)
  refine ⟨c, fun n ↦ ?_⟩
  rw [show c.eval [n] = _ from hc (n ::ᵥ List.Vector.nil)]
  exact Iff.rfl

private noncomputable def universal : Code := exists_universal.choose

private noncomputable local instance startLabel : Inhabited PartrecToTM2.Λ' :=
  ⟨trNormal universal Cont'.halt⟩

private local instance : Fintype K' :=
  ⟨{.main, .rev, .aux, .stack}, fun k ↦ by cases k <;> simp⟩

/-- The alphabet of the one-tape machine. -/
private abbrev Letter := TM2to1.Γ' K' fun _ ↦ Γ'

private noncomputable local instance : Fintype Letter :=
  inferInstanceAs (Fintype (TM2to1.Γ' K' fun _ ↦ Γ'))

private noncomputable abbrev machine₁ := TM2to1.tr PartrecToTM2.tr

private noncomputable abbrev machine := TM1to0.tr machine₁

/-- The initial tape of the machine on input `n`. -/
private def tape (n : ℕ) : List Letter :=
  TM2to1.trInit (Γ := fun _ : K' ↦ Γ') K'.main (trList [n])

private theorem machine_halts (n : ℕ) : (TM0.eval machine (tape n)).Dom ↔ Halting n := by
  have hinit : (TM2.init K'.main (trList [n]) : Cfg') = PartrecToTM2.init universal [n] := by
    refine congrArg (TM2.Cfg.mk _ _) (funext fun k ↦ ?_)
    cases k <;> rfl
  rw [TM1to0.tr_eval, tape]
  refine (TM2to1.tr_eval_dom PartrecToTM2.tr K'.main (trList [n])).trans ?_
  change (StateTransition.eval (TM2.step PartrecToTM2.tr)
    (TM2.init K'.main (trList [n]) : Cfg')).Dom ↔ _
  rw [hinit, PartrecToTM2.tr_eval]
  exact exists_universal.choose_spec n

private theorem exists_supports : ∃ S : Set (TM1to0.Λ' machine₁),
    S.Finite ∧ TM0.Supports machine S := by
  have h₂ := PartrecToTM2.tr_supports universal Cont'.halt
  have h₁ := TM2to1.tr_supports PartrecToTM2.tr h₂
  exact ⟨_, Finset.finite_toSet _, TM1to0.tr_supports machine₁ h₁⟩

/-! ## The starting word is computable -/

private noncomputable local instance : Primcodable Γ' :=
  Primcodable.ofEquiv _ (Fintype.equivFin Γ')

private noncomputable local instance : Primcodable Letter :=
  Primcodable.ofEquiv _ (Fintype.equivFin Letter)

/-- Adding one to a number written in binary. -/
private def inc : List Γ' → List Γ'
  | [] => [.bit1]
  | .bit0 :: l => .bit1 :: l
  | .bit1 :: l => .bit0 :: inc l
  | _ :: _ => [.bit1]

private theorem trNat_succ (n : ℕ) : trNat (n + 1) = inc (trNat n) := by
  have key : ∀ p : PosNum, trPosNum p.succ = inc (trPosNum p) := fun p ↦ by
    induction p with
    | one => rfl
    | bit1 p ih => exact congrArg (Γ'.bit0 :: ·) ih
    | bit0 p => rfl
  rw [trNat, trNat, Nat.cast_succ, Num.add_one]
  cases (n : Num) with
  | zero => rfl
  | pos p => exact key p

private theorem primrec_inc : Primrec inc := by
  have h : Primrec₂ fun (_ : List Γ') (p : Γ' × List Γ' × List Γ') ↦
      bif decide (p.1 = .bit0) then .bit1 :: p.2.1
      else bif decide (p.1 = .bit1) then .bit0 :: p.2.2 else [.bit1] := by
    have head : Primrec fun q : List Γ' × Γ' × List Γ' × List Γ' ↦ q.2.1 :=
      Primrec.fst.comp Primrec.snd
    refine Primrec.cond ((Primrec.dom_finite fun a : Γ' ↦ decide (a = .bit0)).comp head)
      (Primrec.list_cons.comp (Primrec.const _)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.cond ((Primrec.dom_finite fun a : Γ' ↦ decide (a = .bit1)).comp head)
        (Primrec.list_cons.comp (Primrec.const _)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const _))
  refine (Primrec.list_rec Primrec.id (Primrec.const [Γ'.bit1]) h).of_eq fun l ↦ ?_
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a
    · rfl
    · rfl
    · rfl
    · exact congrArg (Γ'.bit0 :: ·) ih

private theorem primrec_trNat : Primrec trNat := by
  refine (Primrec.nat_rec₁ ([] : List Γ')
    (primrec_inc.comp Primrec.snd).to₂).of_eq fun n ↦ ?_
  induction n with
  | zero => exact trNat_zero.symm
  | succ n ih => rw [trNat_succ, ← ih]

private theorem primrec_tape : Primrec tape := by
  let cellOf : Γ' → Letter := fun a ↦ (false, Function.update (fun _ ↦ none) K'.main (some a))
  let mark : Letter → Letter := fun x ↦ (true, x.2)
  have hl : Primrec fun n ↦ (trList [n]).reverse.map cellOf := by
    refine Primrec.list_map (Primrec.list_reverse.comp ?_)
      ((Primrec.dom_finite cellOf).comp Primrec.snd).to₂
    exact Primrec.list_append.comp primrec_trNat (Primrec.const [Γ'.cons])
  exact Primrec.list_cons.comp
    ((Primrec.dom_finite mark).comp (Primrec.list_headI.comp hl)) (Primrec.list_tail.comp hl)

/-! ## The reduction -/

/-- There are fixed tiles, and start words computable from `n`, which have a solution exactly when
the `n`-th program halts. -/
theorem exists_correspondence_of_halting :
    ∃ (m k : ℕ) (top bot : Fin k → List (Fin m)) (t : List (Fin m)) (s : ℕ → List (Fin m)),
      Computable s ∧ ∀ n, Correspondence top bot (s n) t ↔ Halting n := by
  classical
  obtain ⟨S, hS, ss⟩ := exists_supports
  have := hS.to_subtype
  have := (TuringRewriting.finite_rules (M := machine) hS).to_subtype
  let β := TuringRewriting.Sym Letter S
  let R := TuringRewriting.rules machine S
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Option β)
  obtain ⟨k, ⟨f⟩⟩ := Finite.exists_equiv_fin (Option β ⊕ R)
  let start : ℕ → List β := fun n ↦ TuringRewriting.initWord ss.1 (tape n)
  refine ⟨m, k, fun i ↦ (Correspondence.top (f.symm i)).map e,
    fun i ↦ (Correspondence.bot (f.symm i)).map e, (Correspondence.marked [.done]).map e,
    fun n ↦ (Correspondence.marked (start n)).map e, ?_, fun n ↦ ?_⟩
  · have key : ∀ n, (Correspondence.marked (start n)).map e =
        e (some .left) :: e (some (.head ⟨default, ss.1⟩ (tape n).headI)) ::
          ((tape n).tail.map (fun a ↦ e (some (.cell a))) ++ [e (some .right), e none]) :=
      fun n ↦ by
        simp only [start, Correspondence.marked, TuringRewriting.initWord, TuringRewriting.word,
          List.map_nil, List.cons_append, List.nil_append, List.map_cons, List.map_append,
          List.map_map, List.append_assoc]
        rfl
    refine (Primrec.of_eq ?_ fun n ↦ (key n).symm).to_comp
    refine Primrec.list_cons.comp (Primrec.const _) (Primrec.list_cons.comp
      ((Primrec.dom_finite fun a ↦ e (some (.head ⟨default, ss.1⟩ a))).comp
        (Primrec.list_headI.comp primrec_tape))
      (Primrec.list_append.comp (Primrec.list_map (Primrec.list_tail.comp primrec_tape)
        ((Primrec.dom_finite fun a ↦ e (some (.cell a))).comp Primrec.snd).to₂)
        (Primrec.const _)))
  · rw [correspondence_map _ _ _ _ _ e.injective, Correspondence.solvable_iff,
      ← TuringRewriting.halts_iff ss, machine_halts]

/-- There are fixed tiles for which no algorithm tells, from the start word, whether there is a
solution. -/
theorem exists_not_computablePred_correspondence :
    ∃ (m k : ℕ) (top bot : Fin k → List (Fin m)) (t : List (Fin m)),
      ¬ComputablePred fun w ↦ Correspondence top bot w t := by
  obtain ⟨m, k, top, bot, t, s, hs, h⟩ := exists_correspondence_of_halting
  exact ⟨m, k, top, bot, t, not_computablePred_of_halting hs h⟩

end LeanLab
