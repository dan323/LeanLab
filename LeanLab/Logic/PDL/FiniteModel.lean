/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import LeanLab.Logic.PDL.Basic

/-!
# PDL with recursion has no finite model property

There is a formula that holds in some state of an infinite model, but in no state of any finite
model. It uses the programs `X` for the words `aⁿbⁿ` and `Y` for the words `aⁿbᵐ` with `m < n`,
and says:

* after any number of `a`s another `a` is possible,
* after `Y` another `b` is possible,
* after `X` no `b` is possible.

* `PDL.satisfiable_infinite`: the formula holds in an infinite model.
* `PDL.unsatisfiable_finite`: it holds in no finite model.
-/

open Computability
open scoped LeanLab.RelationKleene

namespace LeanLab.PDL

namespace NoFiniteModel

/-- The action `a`. -/
private abbrev a : Term (Formula Empty Bool) Bool := .act false

/-- The action `b`. -/
private abbrev b : Term (Formula Empty Bool) Bool := .act true

/-- `X = skip + a X b` and `Y = a + a Y + a Y b`, as procedures `0` and `1`. -/
private def procs : List (Term (Formula Empty Bool) Bool) :=
  [.choice (.star (.call 2)) (.seq a (.seq (.call 0) b)),
    .choice a (.choice (.seq a (.call 1)) (.seq a (.seq (.call 1) b)))]

private def neg (φ : Formula Empty Bool) : Formula Empty Bool := .imp φ .falsum

private def and' (φ ψ : Formula Empty Bool) : Formula Empty Bool := neg (.imp φ (neg ψ))

/-- Some run of the program exists. -/
private def can (t : Term (Formula Empty Bool) Bool) : Formula Empty Bool :=
  neg (.box [] t .falsum)

/-- The formula with only infinite models. -/
def formula : Formula Empty Bool :=
  and' (.box [] (.star a) (can a))
    (and' (.box procs (.call 1) (can b)) (.box procs (.call 0) (.box [] b .falsum)))

variable {W : Type} (M : Model Empty Bool W)

private abbrev ra : SetRel W W := M.act false

private abbrev rb : SetRel W W := M.act true

private abbrev rX : SetRel W W := progRel M procs (.call 0)

private abbrev rY : SetRel W W := progRel M procs (.call 1)

private theorem progRel_a (ps : List (Term (Formula Empty Bool) Bool)) :
    progRel M ps a = ra M := rfl

private theorem progRel_b (ps : List (Term (Formula Empty Bool) Bool)) :
    progRel M ps b = rb M := rfl

private theorem progRel_star (ps : List (Term (Formula Empty Bool) Bool)) :
    progRel M ps (.star a) = (ra M)∗ := rfl

private theorem sat_neg (φ : Formula Empty Bool) (x : W) :
    x ∈ (neg φ).sat M ↔ x ∉ φ.sat M := by
  rw [neg, Formula.sat, Formula.sat, Set.union_empty, Set.mem_compl_iff]

private theorem sat_and (φ ψ : Formula Empty Bool) (x : W) :
    x ∈ (and' φ ψ).sat M ↔ x ∈ φ.sat M ∧ x ∈ ψ.sat M := by
  rw [and', sat_neg, Formula.sat, Set.mem_union, Set.mem_compl_iff, sat_neg, not_or, not_not,
    not_not]

private theorem sat_can (ps : List (Term (Formula Empty Bool) Bool))
    (t : Term (Formula Empty Bool) Bool) (x : W) (h : progRel M [] t = progRel M ps t) :
    x ∈ (can t).sat M ↔ ∃ y, (x, y) ∈ progRel M ps t := by
  rw [can, sat_neg, Formula.mem_sat_box, h]
  simp only [Formula.sat, Set.mem_empty_iff_false]
  exact ⟨fun k ↦ by_contra fun hn ↦ k fun y hy ↦ hn ⟨y, hy⟩, fun ⟨y, hy⟩ k ↦ k y hy⟩

private theorem sat_formula (x : W) :
    x ∈ formula.sat M ↔
      (∀ y, (x, y) ∈ (ra M)∗ → ∃ z, (y, z) ∈ ra M) ∧
      (∀ y, (x, y) ∈ rY M → ∃ z, (y, z) ∈ rb M) ∧
      (∀ y, (x, y) ∈ rX M → ∀ z, (y, z) ∉ rb M) := by
  have hbot : ∀ y : W, y ∈ (Formula.box [] b .falsum).sat M ↔ ∀ z, (y, z) ∉ rb M := fun y ↦ by
    rw [Formula.mem_sat_box, progRel_b]
    simp only [Formula.sat, Set.mem_empty_iff_false]
  rw [formula, sat_and, sat_and, Formula.mem_sat_box, Formula.mem_sat_box, Formula.mem_sat_box,
    progRel_star]
  refine and_congr (forall₂_congr fun y _ ↦ ?_) (and_congr (forall₂_congr fun y _ ↦ ?_)
    (forall₂_congr fun y _ ↦ hbot y))
  · exact sat_can M [] a y rfl
  · exact sat_can M [] b y rfl

/-! ## No finite model -/

private theorem X_eq :
    rX M = (progRel M procs (.star (.call 2))) + ra M * (rX M * rb M) :=
  denot_of_getElem? (act := M.act) (procs := evalTerms M procs) (i := 0) rfl

private theorem Y_eq : rY M = ra M + (ra M * rY M + ra M * (rY M * rb M)) :=
  denot_of_getElem? (act := M.act) (procs := evalTerms M procs) (i := 1) rfl

private theorem one_le_X : 1 ≤ rX M := by
  rw [X_eq]
  exact le_trans (b := progRel M procs (.star (.call 2))) one_le_kstar
    (by rw [add_eq_sup]; exact le_sup_left)

private theorem pow_le_X (n : ℕ) : ra M ^ n * rb M ^ n ≤ rX M := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul]; exact one_le_X M
  | succ n ih =>
    have : ra M ^ (n + 1) * rb M ^ (n + 1) = ra M * ((ra M ^ n * rb M ^ n) * rb M) := by
      rw [pow_succ' (ra M), pow_succ (rb M)]
      simp only [mul_assoc]
    rw [this]
    refine le_trans (b := ra M * (rX M * rb M)) (mul_le_mul' le_rfl (mul_le_mul' ih le_rfl)) ?_
    conv_rhs => rw [X_eq]
    rw [add_eq_sup]
    exact le_sup_right

private theorem pow_le_Y (m k : ℕ) : ra M ^ (m + k + 1) * rb M ^ m ≤ rY M := by
  have h₁ : ra M ≤ rY M := by
    conv_rhs => rw [Y_eq]
    exact le_sup_left
  have h₂ : ra M * rY M ≤ rY M := by
    conv_rhs => rw [Y_eq]
    exact le_trans le_sup_left (le_sup_right (a := ra M))
  have h₃ : ra M * (rY M * rb M) ≤ rY M := by
    conv_rhs => rw [Y_eq]
    exact le_trans le_sup_right (le_sup_right (a := ra M))
  induction m with
  | zero =>
    rw [pow_zero, mul_one, Nat.zero_add]
    induction k with
    | zero => rw [Nat.zero_add, pow_one]; exact h₁
    | succ k ih => rw [pow_succ']; exact le_trans (mul_le_mul' le_rfl ih) h₂
  | succ m ih =>
    have : ra M ^ (m + 1 + k + 1) * rb M ^ (m + 1) =
        ra M * ((ra M ^ (m + k + 1) * rb M ^ m) * rb M) := by
      rw [show m + 1 + k + 1 = (m + k + 1) + 1 by omega, pow_succ' (ra M), pow_succ (rb M)]
      simp only [mul_assoc]
    rw [this]
    exact le_trans (mul_le_mul' le_rfl (mul_le_mul' ih le_rfl)) h₃

private theorem false_of_finite [Finite W] (x : W) (hx : x ∈ formula.sat M) : False := by
  classical
  rw [sat_formula] at hx
  obtain ⟨hA, hY, hX⟩ := hx
  -- an infinite path of `a`s
  let f : W → W := fun w ↦ if h : ∃ z, (w, z) ∈ ra M then h.choose else w
  let s : ℕ → W := fun n ↦ f^[n] x
  have hf : ∀ n, (x, s n) ∈ ra M ^ n → (s n, s (n + 1)) ∈ ra M := fun n hn ↦ by
    have h := hA (s n) (RelationKleene.mem_kstar_iff_exists_pow.2 ⟨n, hn⟩)
    have : s (n + 1) = h.choose := by
      change f^[n + 1] x = _
      rw [Function.iterate_succ_apply']
      exact dite_eq_left h
    rw [this]
    exact h.choose_spec
  have hs : ∀ n, (x, s n) ∈ ra M ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact RelationKleene.mem_one.2 rfl
    | succ n ih =>
      rw [pow_succ]
      exact RelationKleene.mem_mul.2 ⟨s n, ih, hf n ih⟩
  -- after `n` `a`s there are at least `n` `b`s
  have hb : ∀ n m, m ≤ n → ∃ t, (s n, t) ∈ rb M ^ m := by
    intro n m
    induction m with
    | zero => exact fun _ ↦ ⟨s n, by rw [pow_zero]; exact RelationKleene.mem_one.2 rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨t, ht⟩ := ih (by omega)
      have hxt : (x, t) ∈ rY M := by
        obtain ⟨k, rfl⟩ : ∃ k, n = m + k + 1 := ⟨n - m - 1, by omega⟩
        exact pow_le_Y M m k (RelationKleene.mem_mul.2 ⟨_, hs _, ht⟩)
      obtain ⟨u, hu⟩ := hY t hxt
      exact ⟨u, by rw [pow_succ]; exact RelationKleene.mem_mul.2 ⟨t, ht, hu⟩⟩
  -- two states of the path coincide
  obtain ⟨i, j, hij, heq⟩ : ∃ i j, i < j ∧ s i = s j := by
    obtain ⟨i, j, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite s
    rcases hne.lt_or_gt with h' | h'
    exacts [⟨i, j, h', h⟩, ⟨j, i, h', h.symm⟩]
  obtain ⟨t, ht⟩ := hb j (i + 1) hij
  rw [← heq, pow_succ] at ht
  obtain ⟨u, hu, hut⟩ := RelationKleene.mem_mul.1 ht
  exact hX u (pow_le_X M i (RelationKleene.mem_mul.2 ⟨_, hs i, hu⟩)) t hut

/-! ## An infinite model -/

/-- The state `(n, m)` is reached by `aⁿbᵐ`, and `m` never exceeds `n`. -/
private def model : Model Empty Bool (ℕ × ℕ) :=
  ⟨fun e ↦ e.elim, fun l ↦ bif l then {p | p.1.2 < p.1.1 ∧ p.2 = (p.1.1, p.1.2 + 1)}
    else {p | p.1.2 = 0 ∧ p.2 = (p.1.1 + 1, 0)}⟩

private theorem mem_ra {s t : ℕ × ℕ} : (s, t) ∈ ra model ↔ s.2 = 0 ∧ t = (s.1 + 1, 0) := Iff.rfl

private theorem mem_rb {s t : ℕ × ℕ} :
    (s, t) ∈ rb model ↔ s.2 < s.1 ∧ t = (s.1, s.2 + 1) := Iff.rfl

/-- Upper bounds for the two procedures. -/
private def bound : ℕ → SetRel (ℕ × ℕ) (ℕ × ℕ)
  | 0 => {p | p.2 = p.1 ∨ p.1.2 = 0 ∧ ∃ k, p.2 = (p.1.1 + k, k)}
  | 1 => {p | p.1.2 = 0 ∧ ∃ n m, m < n ∧ p.2 = (p.1.1 + n, m)}
  | _ => ∅

private theorem mem_bound_zero {s t : ℕ × ℕ} :
    (s, t) ∈ bound 0 ↔ t = s ∨ s.2 = 0 ∧ ∃ k, t = (s.1 + k, k) := Iff.rfl

private theorem mem_bound_one {s t : ℕ × ℕ} :
    (s, t) ∈ bound 1 ↔ s.2 = 0 ∧ ∃ n m, m < n ∧ t = (s.1 + n, m) := Iff.rfl

private theorem denot_le_bound (i : ℕ) :
    denot model.act (evalTerms model procs) i ≤ bound i := by
  refine denot_le_of_preserves (R := bound) (fun j t hj ↦ ?_) i
  match j, hj with
  | 0, hj =>
    obtain rfl := Option.some.inj hj
    rintro ⟨s, t⟩ (h | h)
    · change (s, t) ∈ (∅ : SetRel (ℕ × ℕ) (ℕ × ℕ))∗ at h
      have h0 : (∅ : SetRel (ℕ × ℕ) (ℕ × ℕ)) = 0 := rfl
      rw [h0, kstar_zero] at h
      exact Or.inl (RelationKleene.mem_one.1 h).symm
    · obtain ⟨u, hu, v, hv, hb⟩ := h
      obtain ⟨hs, rfl⟩ := mem_ra.1 hu
      obtain ⟨-, rfl⟩ := mem_rb.1 hb
      refine Or.inr ⟨hs, ?_⟩
      rcases mem_bound_zero.1 hv with rfl | ⟨-, k, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨k + 1, Prod.ext (by simp; omega) rfl⟩
  | 1, hj =>
    obtain rfl := Option.some.inj hj
    rintro ⟨s, t⟩ (h | h | h)
    · obtain ⟨hs, rfl⟩ := mem_ra.1 h
      exact ⟨hs, 1, 0, Nat.one_pos, rfl⟩
    · obtain ⟨u, hu, hv⟩ := h
      obtain ⟨hs, rfl⟩ := mem_ra.1 hu
      obtain ⟨-, n, m, hm, rfl⟩ := mem_bound_one.1 hv
      exact ⟨hs, n + 1, m, by omega, Prod.ext (by simp; omega) rfl⟩
    · obtain ⟨u, hu, v, hv, hb⟩ := h
      obtain ⟨hs, rfl⟩ := mem_ra.1 hu
      obtain ⟨-, n, m, hm, rfl⟩ := mem_bound_one.1 hv
      obtain ⟨-, rfl⟩ := mem_rb.1 hb
      exact ⟨hs, n + 1, m + 1, by omega, Prod.ext (by simp; omega) rfl⟩

private theorem mem_star_a {s t : ℕ × ℕ} (h : (s, t) ∈ (ra model)∗) (hs : s.2 = 0) :
    t.2 = 0 := by
  obtain ⟨n, hn⟩ := RelationKleene.mem_kstar_iff_exists_pow.1 h
  cases n with
  | zero => rw [pow_zero, RelationKleene.mem_one] at hn; exact hn ▸ hs
  | succ n =>
    rw [pow_succ, RelationKleene.mem_mul] at hn
    obtain ⟨u, -, hu⟩ := hn
    rw [(mem_ra.1 hu).2]

private theorem model_sat : ((0, 0) : ℕ × ℕ) ∈ formula.sat model := by
  rw [sat_formula]
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy z hz ↦ ?_⟩
  · exact ⟨_, mem_ra.2 ⟨mem_star_a hy rfl, rfl⟩⟩
  · obtain ⟨-, n, m, hm, rfl⟩ := mem_bound_one.1 (denot_le_bound 1 hy)
    exact ⟨_, mem_rb.2 ⟨by simpa using hm, rfl⟩⟩
  · have hlt := (mem_rb.1 hz).1
    rcases mem_bound_zero.1 (denot_le_bound 0 hy) with rfl | ⟨-, k, rfl⟩
    · exact lt_irrefl _ hlt
    · simp at hlt

end NoFiniteModel

/-- The formula holds in some state of an infinite model. -/
theorem satisfiable_infinite :
    ∃ (M : Model Empty Bool (ℕ × ℕ)) (x : ℕ × ℕ), x ∈ NoFiniteModel.formula.sat M :=
  ⟨_, _, NoFiniteModel.model_sat⟩

/-- The formula holds in no state of any finite model. -/
theorem unsatisfiable_finite (W : Type) [Finite W] (M : Model Empty Bool W) :
    NoFiniteModel.formula.sat M = ∅ :=
  Set.eq_empty_of_forall_notMem (NoFiniteModel.false_of_finite M)

end LeanLab.PDL
