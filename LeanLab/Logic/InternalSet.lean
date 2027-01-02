/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import Mathlib

/-!
# Internal sets of an ultraproduct

An *internal* set of an ultraproduct is one given by a family of sets of the factors.

## Main results

* `internalSet_compl`, `internalSet_inter`, `internalSet_union`, `isInternal_of_finite`: the
  internal sets form a Boolean algebra containing the finite sets.
* `nonempty_iInter_internalSet`: countable saturation. Over a nonprincipal ultrafilter on `ℕ`, a
  decreasing sequence of nonempty internal sets has a common point.
* `IsInternal.finite_of_countable`: hence a countable internal set is finite.
* `IsInternal.exists_isLeast`, `not_isInternal_range_const`: a nonempty internal set of
  hypernaturals has a least element, so the standard naturals are not an internal set.
* `exists_bijOn_Iio`: a hyperfinite set is in bijection with the hypernaturals below one of them.
-/

open Filter Set

namespace LeanLab

variable {ι : Type*} {β : ι → Type*} (U : Ultrafilter ι)

/-- The internal set given by a family of sets. -/
def internalSet (S : ∀ i, Set (β i)) : Set ((U : Filter ι).Product β) :=
  {x | Quotient.liftOn' x (fun f ↦ ∀ᶠ i in (U : Filter ι), f i ∈ S i) fun _ _ h ↦
    propext (eventually_congr (h.mono fun i hi ↦ by rw [hi]))}

/-- A set is internal when it is given by a family of sets. -/
def IsInternal (A : Set ((U : Filter ι).Product β)) : Prop :=
  ∃ S : ∀ i, Set (β i), A = internalSet U S

variable {U} {S T : ∀ i, Set (β i)}

@[simp]
theorem mem_internalSet {f : ∀ i, β i} :
    (f : (U : Filter ι).Product β) ∈ internalSet U S ↔ ∀ᶠ i in (U : Filter ι), f i ∈ S i :=
  Iff.rfl

theorem isInternal_internalSet : IsInternal U (internalSet U S) := ⟨S, rfl⟩

/-! ### The Boolean algebra of internal sets -/

theorem internalSet_univ : internalSet U (fun i ↦ (univ : Set (β i))) = univ :=
  eq_univ_of_forall fun x ↦ Quotient.inductionOn x fun _ ↦ Eventually.of_forall fun _ ↦ trivial

theorem internalSet_empty : internalSet U (fun i ↦ (∅ : Set (β i))) = ∅ :=
  eq_empty_of_forall_notMem fun x ↦ Quotient.inductionOn x fun _ h ↦
    (Eventually.exists (f := (U : Filter ι)) h).elim fun _ hi ↦ hi

theorem internalSet_compl : internalSet U (fun i ↦ (S i)ᶜ) = (internalSet U S)ᶜ := by
  ext x
  induction x using Quotient.inductionOn with
  | h f => exact Ultrafilter.eventually_not

theorem internalSet_inter :
    internalSet U (fun i ↦ S i ∩ T i) = internalSet U S ∩ internalSet U T := by
  ext x
  induction x using Quotient.inductionOn with
  | h f => exact eventually_and

theorem internalSet_union :
    internalSet U (fun i ↦ S i ∪ T i) = internalSet U S ∪ internalSet U T := by
  ext x
  induction x using Quotient.inductionOn with
  | h f => exact Ultrafilter.eventually_or

theorem internalSet_singleton (f : ∀ i, β i) :
    internalSet U (fun i ↦ {f i}) = {(f : (U : Filter ι).Product β)} := by
  ext x
  induction x using Quotient.inductionOn with
  | h g => exact (Quotient.eq'' (s₁ := productSetoid (U : Filter ι) β)).symm

theorem IsInternal.compl {A : Set ((U : Filter ι).Product β)} (hA : IsInternal U A) :
    IsInternal U Aᶜ := by
  obtain ⟨S, rfl⟩ := hA
  exact ⟨_, internalSet_compl.symm⟩

theorem IsInternal.inter {A B : Set ((U : Filter ι).Product β)} (hA : IsInternal U A)
    (hB : IsInternal U B) : IsInternal U (A ∩ B) := by
  obtain ⟨S, rfl⟩ := hA
  obtain ⟨T, rfl⟩ := hB
  exact ⟨_, internalSet_inter.symm⟩

theorem IsInternal.union {A B : Set ((U : Filter ι).Product β)} (hA : IsInternal U A)
    (hB : IsInternal U B) : IsInternal U (A ∪ B) := by
  obtain ⟨S, rfl⟩ := hA
  obtain ⟨T, rfl⟩ := hB
  exact ⟨_, internalSet_union.symm⟩

theorem isInternal_of_finite {A : Set ((U : Filter ι).Product β)} (hA : A.Finite) :
    IsInternal U A := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨_, internalSet_empty.symm⟩
  | @insert x A _ _ ih =>
    refine IsInternal.union (A := {x}) ?_ ih
    induction x using Quotient.inductionOn with
    | h f => exact ⟨_, (internalSet_singleton f).symm⟩

/-- Inclusion of internal sets is inclusion almost everywhere. -/
theorem internalSet_subset_iff [∀ i, Nonempty (β i)] :
    internalSet U S ⊆ internalSet U T ↔ ∀ᶠ i in (U : Filter ι), S i ⊆ T i := by
  constructor
  · intro h
    -- Choose a point of the difference wherever there is one.
    have hex : ∀ i, ∃ x : β i, ¬S i ⊆ T i → x ∈ S i ∧ x ∉ T i := fun i ↦ by
      by_cases hi : S i ⊆ T i
      · exact ⟨Classical.arbitrary _, fun h ↦ absurd hi h⟩
      · obtain ⟨x, hx⟩ := not_subset.1 hi
        exact ⟨x, fun _ ↦ hx⟩
    choose f hf using hex
    by_contra hc
    rw [← Ultrafilter.eventually_not] at hc
    have hS : (f : (U : Filter ι).Product β) ∈ internalSet U S :=
      mem_internalSet.2 (hc.mono fun i hi ↦ (hf i hi).1)
    obtain ⟨i, hi, hiT⟩ := ((hc.and (mem_internalSet.1 (h hS))).exists)
    exact (hf i hi).2 hiT
  · intro h x
    induction x using Quotient.inductionOn with
    | h f => exact fun hf ↦ (h.and hf).mono fun _ hi ↦ hi.1 hi.2

theorem internalSet_nonempty_iff [∀ i, Nonempty (β i)] :
    (internalSet U S).Nonempty ↔ ∀ᶠ i in (U : Filter ι), (S i).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    induction x using Quotient.inductionOn with
    | h f => exact (show ∀ᶠ i in (U : Filter ι), f i ∈ S i from hx).mono fun i hi ↦ ⟨_, hi⟩
  · intro h
    have hex : ∀ i, ∃ x : β i, (S i).Nonempty → x ∈ S i := fun i ↦ by
      by_cases hi : (S i).Nonempty
      · exact hi.imp fun _ hx _ ↦ hx
      · exact ⟨Classical.arbitrary _, fun h ↦ absurd h hi⟩
    choose f hf using hex
    exact ⟨(f : (U : Filter ι).Product β), mem_internalSet.2 (h.mono fun i hi ↦ hf i hi)⟩

/-! ### Countable saturation -/

section Saturation

variable {γ : ℕ → Type*} [∀ i, Nonempty (γ i)] {V : Ultrafilter ℕ}

/-- **Countable saturation**: over a nonprincipal ultrafilter on `ℕ`, a decreasing sequence of
nonempty internal sets has a common point. -/
theorem nonempty_iInter_internalSet (hV : (V : Filter ℕ) ≤ atTop) (S : ℕ → ∀ i, Set (γ i))
    (hne : ∀ n, (internalSet V (S n)).Nonempty)
    (hanti : ∀ n, internalSet V (S (n + 1)) ⊆ internalSet V (S n)) :
    (⋂ n, internalSet V (S n)).Nonempty := by
  classical
  -- Where the first `n` sets are decreasing and the last is nonempty.
  let good : ℕ → ℕ → Prop := fun i n ↦ (∀ m < n, S (m + 1) i ⊆ S m i) ∧ (S n i).Nonempty
  have hgood : ∀ n, ∀ᶠ i in (V : Filter ℕ), good i n := fun n ↦ by
    refine Eventually.and ?_ (internalSet_nonempty_iff.1 (hne n))
    exact (eventually_all_finite (finite_Iio n)).2 fun m _ ↦ internalSet_subset_iff.1 (hanti m)
  -- At `i`, take a point of the smallest good set among the first `i`.
  let k : ℕ → ℕ := fun i ↦ Nat.findGreatest (good i) i
  have hex : ∀ i, ∃ x : γ i, (S (k i) i).Nonempty → x ∈ S (k i) i := fun i ↦ by
    by_cases hi : (S (k i) i).Nonempty
    · exact hi.imp fun _ hx _ ↦ hx
    · exact ⟨Classical.arbitrary _, fun h ↦ absurd h hi⟩
  choose f hf using hex
  refine ⟨(f : (V : Filter ℕ).Product γ), mem_iInter.2 fun n ↦ mem_internalSet.2 ?_⟩
  filter_upwards [hgood n, hV (eventually_ge_atTop n)] with i hi hni
  have hnk : n ≤ k i := Nat.le_findGreatest hni hi
  have hk : good i (k i) := Nat.findGreatest_spec hni hi
  have hchain : ∀ m, n ≤ m → m ≤ k i → S m i ⊆ S n i := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => exact fun _ ↦ Subset.rfl
    | succ m _ ih => exact fun h ↦ (hk.1 m (by omega)).trans (ih (by omega))
  exact hchain _ hnk le_rfl (hf i hk.2)

/-- A countable internal set is finite. -/
theorem IsInternal.finite_of_countable (hV : (V : Filter ℕ) ≤ atTop)
    {A : Set ((V : Filter ℕ).Product γ)} (hA : IsInternal V A) (hc : A.Countable) : A.Finite := by
  by_contra hinf
  have : Infinite A := Set.Infinite.to_subtype hinf
  have := hc.to_subtype
  obtain ⟨e⟩ : Nonempty (ℕ ≃ A) := nonempty_equiv_of_countable
  -- Remove the points one at a time.
  let B : ℕ → Set ((V : Filter ℕ).Product γ) := fun n ↦
    A \ (fun m ↦ (e m : (V : Filter ℕ).Product γ)) '' Iio n
  have hB : ∀ n, IsInternal V (B n) := fun n ↦
    hA.inter (isInternal_of_finite ((finite_Iio n).image _)).compl
  choose S hS using hB
  have hne : ∀ n, (B n).Nonempty := fun n ↦ by
    refine ⟨e n, (e n).property, ?_⟩
    rintro ⟨m, hm, h⟩
    exact (ne_of_lt hm) (e.injective (Subtype.ext h))
  obtain ⟨x, hx⟩ := nonempty_iInter_internalSet hV S (fun n ↦ hS n ▸ hne n) fun n ↦ by
    rw [← hS, ← hS]
    exact sdiff_subset_sdiff_right (image_mono (Iio_subset_Iio n.le_succ))
  rw [mem_iInter] at hx
  have hxB : ∀ n, x ∈ B n := fun n ↦ (hS n).symm ▸ hx n
  obtain ⟨m, hm⟩ := e.surjective ⟨x, (hxB 0).1⟩
  exact (hxB (m + 1)).2 ⟨m, Nat.lt_succ_self m, congrArg Subtype.val hm⟩

end Saturation

/-! ### Hypernaturals -/

/-- A nonempty internal set of hypernaturals has a least element. -/
theorem IsInternal.exists_isLeast {A : Set ((U : Filter ι).Product fun _ ↦ ℕ)}
    (hA : IsInternal U A) (hne : A.Nonempty) :
    ∃ f : ι → ℕ, (f : (U : Filter ι).Product fun _ ↦ ℕ) ∈ A ∧
      ∀ g : ι → ℕ, (g : (U : Filter ι).Product fun _ ↦ ℕ) ∈ A →
        ∀ᶠ i in (U : Filter ι), f i ≤ g i := by
  obtain ⟨S, rfl⟩ := hA
  have h := internalSet_nonempty_iff.1 hne
  exact ⟨fun i ↦ sInf (S i), mem_internalSet.2 (h.mono fun i hi ↦ Nat.sInf_mem hi),
    fun g hg ↦ (mem_internalSet.1 hg).mono fun i hi ↦ Nat.sInf_le hi⟩

/-- The standard naturals do not form an internal set. -/
theorem not_isInternal_range_const {V : Ultrafilter ℕ} (hV : (V : Filter ℕ) ≤ atTop) :
    ¬IsInternal V (range fun n : ℕ ↦ ((fun _ ↦ n : ℕ → ℕ) : (V : Filter ℕ).Product fun _ ↦ ℕ)) := by
  intro h
  refine (infinite_range_of_injective fun m n hmn ↦ ?_) (h.finite_of_countable hV
    (countable_range _))
  have : ∀ᶠ _ in (V : Filter ℕ), m = n := (Quotient.eq'' (s₁ := productSetoid _ _)).1 hmn
  exact this.exists.elim fun _ h ↦ h

/-! ### Hyperfinite sets -/

/-- A hyperfinite set is in bijection with the hypernaturals below its internal cardinality. -/
theorem exists_bijOn_Iio [∀ i, Nonempty (β i)] (hS : ∀ i, (S i).Finite) :
    ∃ g : (U : Filter ι).Product β → Germ (U : Filter ι) ℕ,
      BijOn g (internalSet U S) (Iio ((fun i ↦ (S i).ncard : ι → ℕ) : Germ (U : Filter ι) ℕ)) := by
  classical
  have e : ∀ i, Nonempty (S i ≃ Fin (S i).ncard) := fun i ↦ by
    have := (hS i).to_subtype
    exact ⟨Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)⟩
  replace e := fun i ↦ Classical.choice (e i)
  let num : ∀ i, β i → ℕ := fun i x ↦ if h : x ∈ S i then e i ⟨x, h⟩ else 0
  have hnum : ∀ i x (h : x ∈ S i), num i x = e i ⟨x, h⟩ := fun i x h ↦ dite_eq_left h
  let g : (U : Filter ι).Product β → Germ (U : Filter ι) ℕ := Quotient.map'
    (fun f i ↦ num i (f i)) fun f f' h ↦ h.mono fun i hi ↦ congrArg (num i) hi
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x hx
    induction x using Quotient.inductionOn with
    | h f =>
      refine Germ.coe_lt.2 ((mem_internalSet.1 hx).mono fun i hi ↦ ?_)
      change num i (f i) < _
      rw [hnum i _ hi]
      exact (e i _).isLt
  · intro x hx y hy hxy
    induction x, y using Quotient.inductionOn₂ with
    | h f f' =>
      have h : ∀ᶠ i in (U : Filter ι), num i (f i) = num i (f' i) := Germ.coe_eq.1 hxy
      refine (Quotient.eq'' (s₁ := productSetoid (U : Filter ι) β)).2 ?_
      filter_upwards [h, mem_internalSet.1 hx, mem_internalSet.1 hy] with i hi h₁ h₂
      rw [hnum i _ h₁, hnum i _ h₂] at hi
      exact congrArg Subtype.val ((e i).injective (Fin.ext hi))
  · intro k hk
    induction k using Germ.inductionOn with
    | _ k =>
      have hk' : ∀ᶠ i in (U : Filter ι), k i < (S i).ncard := Germ.coe_lt.1 hk
      -- Points are only needed where the index is in range; elsewhere keep any point.
      have hex : ∀ i, ∃ x : β i, k i < (S i).ncard → x ∈ S i ∧ num i x = k i := fun i ↦ by
        by_cases h : k i < (S i).ncard
        · refine ⟨(e i).symm ⟨k i, h⟩, fun _ ↦ ⟨((e i).symm ⟨k i, h⟩).property, ?_⟩⟩
          rw [hnum i _ ((e i).symm ⟨k i, h⟩).property]
          simp
        · exact ⟨Classical.arbitrary _, fun h' ↦ absurd h' h⟩
      choose f hf using hex
      exact ⟨(f : (U : Filter ι).Product β), mem_internalSet.2 (hk'.mono fun i hi ↦ (hf i hi).1),
        Germ.coe_eq.2 (hk'.mono fun i hi ↦ (hf i hi).2)⟩

end LeanLab
