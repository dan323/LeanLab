/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Anti.Property

/-!
# Anti-normal spaces

A space is *anti-normal* if it is anti-`P` for `P` normality, where normality is Mathlib's
`NormalSpace` and assumes no separation axiom. Every topology on at most two points is normal, so
all spaces with at most two points are anti-normal. There is exactly one more anti-normal space up
to homeomorphism: `VSpace`, three points whose nonempty open sets are those containing a given one.

## Main results

* `inSpectrum_normalSpace_iff`: the spectrum of normality is the types with at most two points.
* `antiNormalSpace_and_not_inSpectrum_iff`: `VSpace` is the only anti-normal space which is not
  in the spectrum.
* `antiNormalSpace_iff`: a space is anti-normal if and only if it has at most two points or it is
  homeomorphic to `VSpace`.
-/

open Set Topology

namespace TopologicalAlgebra

universe u

variable {X : Type u}

/-- A space is anti-normal if it is anti-`P` for `P` normality. -/
def AntiNormalSpace (X : Type u) [TopologicalSpace X] : Prop :=
  Anti (fun Y [TopologicalSpace Y] ↦ NormalSpace Y) X

theorem isHomeoInvariant_normalSpace :
    IsHomeoInvariant.{u} fun X [TopologicalSpace X] ↦ NormalSpace X :=
  fun _ _ _ _ e _ ↦ e.normalSpace

/-! ### The particular point topology -/

/-- The topology whose nonempty open sets are those containing `a`. -/
@[reducible] def particularPoint (a : X) : TopologicalSpace X where
  IsOpen s := s.Nonempty → a ∈ s
  isOpen_univ _ := mem_univ a
  isOpen_inter _ _ hs ht := fun ⟨x, hx⟩ ↦ ⟨hs ⟨x, hx.1⟩, ht ⟨x, hx.2⟩⟩
  isOpen_sUnion _ hS := fun ⟨x, s, hs, hx⟩ ↦ ⟨s, hs, hS s hs ⟨x, hx⟩⟩

/-- With two points besides the particular one, the particular point topology is not normal. -/
theorem not_normalSpace_particularPoint {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ @NormalSpace X (particularPoint a) := by
  intro _
  let _ := particularPoint a
  have closed : ∀ d, a ≠ d → IsClosed ({d} : Set X) :=
    fun d hd ↦ ⟨fun _ ↦ show a ∈ ({d}ᶜ : Set X) from hd⟩
  obtain ⟨U, V, hU, hV, hbU, hcV, hUV⟩ :=
    normal_separation (closed b hab) (closed c hac) (disjoint_singleton.2 hbc)
  -- Both neighbourhoods contain `a`.
  exact disjoint_left.1 hUV (hU ⟨b, hbU rfl⟩) (hV ⟨c, hcV rfl⟩)

/-! ### The spectrum of normality -/

/-- Every topology on `X` is normal if and only if `X` has at most two points. -/
theorem inSpectrum_normalSpace_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ NormalSpace Y) X ↔
      ∀ x y z : X, x = y ∨ x = z ∨ y = z := by
  constructor
  · intro h x y z
    by_contra hne
    simp only [not_or] at hne
    exact not_normalSpace_particularPoint hne.1 hne.2.1 hne.2.2 (h (particularPoint x))
  · intro h t
    refine ⟨fun s u hs hu hsu ↦ ?_⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨∅, univ, isOpen_empty, isOpen_univ, subset_rfl, subset_univ _, empty_disjoint _⟩
    rcases u.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, subset_rfl, disjoint_empty _⟩
    -- Two disjoint nonempty sets fill a space with two points, so both are clopen.
    have hxy : x ≠ y := fun e ↦ disjoint_left.1 hsu hx (e ▸ hy)
    have cover : ∀ z, z ∈ s ∨ z ∈ u := by
      intro z
      rcases h x y z with e | e | e
      · exact (hxy e).elim
      · exact Or.inl (e ▸ hx)
      · exact Or.inr (e ▸ hy)
    have hs' : s = uᶜ := Subset.antisymm (fun z hz ↦ disjoint_left.1 hsu hz)
      fun z hz ↦ (cover z).resolve_right hz
    have hu' : u = sᶜ := Subset.antisymm (fun z hz ↦ disjoint_right.1 hsu hz)
      fun z hz ↦ (cover z).resolve_left hz
    exact ⟨s, u, hs' ▸ hu.isOpen_compl, hu' ▸ hs.isOpen_compl, subset_rfl, subset_rfl, hsu⟩

/-! ### The three-point space -/

/-- Three points, whose nonempty open sets are those containing `VSpace.apex`. -/
def VSpace : Type u := ULift (Option Bool)

namespace VSpace

/-- The point contained in every nonempty open set. -/
def apex : VSpace.{u} := ULift.up none

/-- The two closed points. -/
def leaf (i : Bool) : VSpace.{u} := ULift.up (some i)

instance : TopologicalSpace VSpace.{u} := particularPoint apex

theorem eq_apex_or_leaf (x : VSpace.{u}) : x = apex ∨ x = leaf false ∨ x = leaf true := by
  rcases x with ⟨_ | _ | _⟩
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

theorem apex_ne_leaf (i : Bool) : apex.{u} ≠ leaf i :=
  fun h ↦ Option.some_ne_none i (ULift.up_injective h).symm

theorem leaf_false_ne_leaf_true : leaf.{u} false ≠ leaf true :=
  fun h ↦ Bool.false_ne_true (Option.some_injective _ (ULift.up_injective h))

theorem not_normalSpace : ¬ NormalSpace VSpace.{u} :=
  not_normalSpace_particularPoint (apex_ne_leaf false) (apex_ne_leaf true)
    leaf_false_ne_leaf_true

theorem antiNormalSpace : AntiNormalSpace VSpace.{u} := by
  intro s hs
  refine inSpectrum_normalSpace_iff.2 fun x y z ↦ ?_
  by_contra hne
  simp only [not_or, ← Subtype.val_inj] at hne
  -- A subspace with three points is the whole space, which is not normal.
  have huniv : s = univ := by
    refine eq_univ_of_forall fun w ↦ ?_
    have : w = x.val ∨ w = y.val ∨ w = z.val := by
      have hx := eq_apex_or_leaf x.val
      have hy := eq_apex_or_leaf y.val
      have hz := eq_apex_or_leaf z.val
      have hw := eq_apex_or_leaf w
      grind
    rcases this with rfl | rfl | rfl
    exacts [x.property, y.property, z.property]
  have : NormalSpace s := hs
  exact not_normalSpace ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ _)).normalSpace

end VSpace

/-! ### Classification -/

variable [TopologicalSpace X]

/-- `a` specializes to the two points `b` and `c`, which specialize to no other of the three. -/
private def IsFork (a b c : X) : Prop :=
  a ⤳ b ∧ a ⤳ c ∧ ¬ b ⤳ a ∧ ¬ b ⤳ c ∧ ¬ c ⤳ a ∧ ¬ c ⤳ b

private lemma IsFork.swap {a b c : X} (h : IsFork a b c) : IsFork a c b :=
  ⟨h.2.1, h.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.1, h.2.2.2.1⟩

/-- In an anti-normal space, one of any three points is the apex of a fork. -/
private lemma isFork_of_antiNormalSpace (h : AntiNormalSpace X) {x y z : X} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : IsFork x y z ∨ IsFork y x z ∨ IsFork z x y := by
  let S : Set X := {x, y, z}
  -- The subspace on the three points is not normal.
  have hS : ¬ NormalSpace S := by
    intro hN
    have := inSpectrum_normalSpace_iff.1 (h S hN) ⟨x, by simp [S]⟩ ⟨y, by simp [S]⟩
      ⟨z, by simp [S]⟩
    simp only [Subtype.mk.injEq] at this
    tauto
  obtain ⟨s, t, hs, ht, hst, hsep⟩ : ∃ s t : Set S, IsClosed s ∧ IsClosed t ∧ Disjoint s t ∧
      ¬ SeparatedNhds s t := by
    by_contra hcon
    exact hS ⟨fun s t hs ht hst ↦ by_contra fun hn ↦ hcon ⟨s, t, hs, ht, hst, hn⟩⟩
  obtain ⟨b, hb⟩ : s.Nonempty := ne_empty_iff_nonempty.1 fun e ↦ hsep <| e ▸
    ⟨∅, univ, isOpen_empty, isOpen_univ, subset_rfl, subset_univ _, empty_disjoint _⟩
  obtain ⟨c, hc⟩ : t.Nonempty := ne_empty_iff_nonempty.1 fun e ↦ hsep <| e ▸
    ⟨univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, subset_rfl, disjoint_empty _⟩
  have hbc : b ≠ c := fun e ↦ disjoint_left.1 hst hb (e ▸ hc)
  -- `a` is the third point of `S`.
  obtain ⟨a, hab, hac, hall⟩ : ∃ a : S, a ≠ b ∧ a ≠ c ∧ ∀ w : S, w = a ∨ w = b ∨ w = c := by
    have mem : ∀ w : S, w.val = x ∨ w.val = y ∨ w.val = z := fun w ↦ w.property
    obtain ⟨a, hab, hac⟩ : ∃ a : S, a ≠ b ∧ a ≠ c := by
      have hb' := mem b
      have hc' := mem c
      by_contra hcon
      have h1 : ∀ w ∈ S, w = b.val ∨ w = c.val := by
        intro w hw
        by_contra hw'
        exact hcon ⟨⟨w, hw⟩, fun e ↦ hw' (Or.inl (congrArg Subtype.val e)),
          fun e ↦ hw' (Or.inr (congrArg Subtype.val e))⟩
      have h2 := h1 x (by simp [S])
      have h3 := h1 y (by simp [S])
      have h4 := h1 z (by simp [S])
      grind
    refine ⟨a, hab, hac, fun w ↦ ?_⟩
    have := mem a
    have := mem b
    have := mem c
    have := mem w
    simp only [← Subtype.val_inj] at hab hac hbc ⊢
    grind
  have has : a ∉ s := fun ha ↦ hsep <| by
    have e : s = tᶜ := Subset.antisymm (fun w hw ↦ disjoint_left.1 hst hw) fun w hw ↦ by
      rcases hall w with rfl | rfl | rfl
      exacts [ha, hb, (hw hc).elim]
    exact ⟨s, t, e ▸ ht.isOpen_compl,
      (show t = sᶜ by rw [e, compl_compl]) ▸ hs.isOpen_compl, subset_rfl, subset_rfl, hst⟩
  have hat : a ∉ t := fun ha ↦ hsep <| by
    have e : t = sᶜ := Subset.antisymm (fun w hw ↦ disjoint_right.1 hst hw) fun w hw ↦ by
      rcases hall w with rfl | rfl | rfl
      exacts [ha, (hw hb).elim, hc]
    exact ⟨s, t, (show s = tᶜ by rw [e, compl_compl]) ▸ ht.isOpen_compl,
      e ▸ hs.isOpen_compl, subset_rfl, subset_rfl, hst⟩
  have es : s = {b} := by
    refine Subset.antisymm (fun w hw ↦ ?_) (singleton_subset_iff.2 hb)
    rcases hall w with rfl | rfl | rfl
    exacts [(has hw).elim, rfl, (disjoint_left.1 hst hw hc).elim]
  have et : t = {c} := by
    refine Subset.antisymm (fun w hw ↦ ?_) (singleton_subset_iff.2 hc)
    rcases hall w with rfl | rfl | rfl
    exacts [(hat hw).elim, (disjoint_left.1 hst hb hw).elim, rfl]
  subst es et
  -- Otherwise `b`, or `c`, would be clopen, separating the two closed sets.
  have hspecb : a ⤳ b := by
    refine specializes_iff_forall_open.2 fun U hU hbU ↦ by_contra fun haU ↦ hsep ?_
    have e : {b} = U ∩ {c}ᶜ := by
      refine Subset.antisymm (singleton_subset_iff.2 ⟨hbU, hbc⟩) fun w hw ↦ ?_
      rcases hall w with rfl | rfl | rfl
      exacts [(haU hw.1).elim, rfl, (hw.2 rfl).elim]
    have ho : IsOpen ({b} : Set S) := e ▸ hU.inter ht.isOpen_compl
    exact ⟨{b}, {b}ᶜ, ho, hs.isOpen_compl, subset_rfl,
      singleton_subset_iff.2 hbc.symm, disjoint_compl_right⟩
  have hspecc : a ⤳ c := by
    refine specializes_iff_forall_open.2 fun U hU hcU ↦ by_contra fun haU ↦ hsep ?_
    have e : {c} = U ∩ {b}ᶜ := by
      refine Subset.antisymm (singleton_subset_iff.2 ⟨hcU, hbc.symm⟩) fun w hw ↦ ?_
      rcases hall w with rfl | rfl | rfl
      exacts [(haU hw.1).elim, (hw.2 rfl).elim, rfl]
    have ho : IsOpen ({c} : Set S) := e ▸ hU.inter hs.isOpen_compl
    exact ⟨{c}ᶜ, {c}, ht.isOpen_compl, ho, singleton_subset_iff.2 hbc, subset_rfl,
      disjoint_compl_left⟩
  -- `b` and `c` are closed points, so they specialize only to themselves.
  have closed : ∀ d w : S, IsClosed ({d} : Set S) → w ≠ d → ¬ (d : X) ⤳ w :=
    fun d w hd hw hsp ↦ hw (((subtype_specializes_iff d w).2 hsp).mem_closed hd rfl)
  have fork : IsFork (a : X) b c :=
    ⟨(subtype_specializes_iff a b).1 hspecb, (subtype_specializes_iff a c).1 hspecc,
      closed b a hs hab, closed b c hs hbc.symm, closed c a ht hac, closed c b ht hbc⟩
  have key : ∀ p q r : X, p ∈ S → q ∈ S → r ∈ S → p ≠ q → p ≠ r → q ≠ r → IsFork p q r →
      IsFork x y z ∨ IsFork y x z ∨ IsFork z x y := by
    intro p q r hp hq hr hpq hpr hqr f
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hpq
        | exact absurd rfl hpr
        | exact absurd rfl hqr
        | exact Or.inl f
        | exact Or.inl f.swap
        | exact Or.inr (Or.inl f)
        | exact Or.inr (Or.inl f.swap)
        | exact Or.inr (Or.inr f)
        | exact Or.inr (Or.inr f.swap)
  exact key a b c a.property b.property c.property (Subtype.val_injective.ne hab)
    (Subtype.val_injective.ne hac) (Subtype.val_injective.ne hbc) fork

/-- An anti-normal space with at least three points is homeomorphic to `VSpace`. -/
theorem AntiNormalSpace.nonempty_homeomorph_vSpace (h : AntiNormalSpace X) {x y z : X}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : Nonempty (X ≃ₜ VSpace.{u}) := by
  obtain ⟨a, b, c, f⟩ : ∃ a b c : X, IsFork a b c := by
    rcases isFork_of_antiNormalSpace h hxy hxz hyz with f | f | f <;> exact ⟨_, _, _, f⟩
  have hab : a ≠ b := fun e ↦ f.2.2.1 (e ▸ specializes_rfl)
  have hac : a ≠ c := fun e ↦ f.2.2.2.2.1 (e ▸ specializes_rfl)
  have hbc : b ≠ c := fun e ↦ f.2.2.2.1 (e ▸ specializes_rfl)
  -- There is no fourth point.
  have three : ∀ d, d = a ∨ d = b ∨ d = c := by
    intro d
    by_contra hd
    simp only [not_or] at hd
    obtain ⟨hda, hdb, hdc⟩ := hd
    have hd' : d ⤳ b := by
      rcases isFork_of_antiNormalSpace h hbc (Ne.symm hdb) (Ne.symm hdc) with g | g | g
      exacts [(f.2.2.2.1 g.1).elim, (f.2.2.2.2.2 g.1).elim, g.1]
    rcases isFork_of_antiNormalSpace h hab (Ne.symm hda) (Ne.symm hdb) with g | g | g
    exacts [g.2.2.2.2.2 hd', f.2.2.1 g.1, g.2.2.2.1 f.1]
  -- So `X` is the fork itself.
  let g : VSpace.{u} → X := fun v ↦ v.down.elim a fun i ↦ cond i c b
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨_ | _ | _⟩ ⟨_ | _ | _⟩ e <;> first
        | rfl
        | exact (hab e).elim
        | exact (hab e.symm).elim
        | exact (hac e).elim
        | exact (hac e.symm).elim
        | exact (hbc e).elim
        | exact (hbc e.symm).elim
    · intro d
      rcases three d with rfl | rfl | rfl
      exacts [⟨VSpace.apex, rfl⟩, ⟨VSpace.leaf false, rfl⟩, ⟨VSpace.leaf true, rfl⟩]
  have closed : ∀ d, d = b ∨ d = c → IsClosed ({d} : Set X) := by
    refine fun d hd ↦ isClosed_of_closure_subset fun w hw ↦ ?_
    have hsp : d ⤳ w := specializes_iff_mem_closure.2 hw
    rcases hd with rfl | rfl <;> rcases three w with rfl | rfl | rfl
    exacts [(f.2.2.1 hsp).elim, rfl, (f.2.2.2.1 hsp).elim, (f.2.2.2.2.1 hsp).elim,
      (f.2.2.2.2.2 hsp).elim, rfl]
  have isOpen_iff : ∀ U : Set X, IsOpen U ↔ (U.Nonempty → a ∈ U) := by
    intro U
    constructor
    · rintro hU ⟨w, hw⟩
      have haw : a ⤳ w := by
        rcases three w with rfl | rfl | rfl
        exacts [specializes_rfl, f.1, f.2.1]
      exact haw.mem_open hU hw
    · intro ha
      rcases U.eq_empty_or_nonempty with rfl | hne
      · exact isOpen_empty
      have hsub : Uᶜ ⊆ {b, c} := by
        intro w hw
        rcases three w with rfl | rfl | rfl
        exacts [(hw (ha hne)).elim, Or.inl rfl, Or.inr rfl]
      have hfin : (Uᶜ).Finite := (toFinite {b, c}).subset hsub
      have := hfin.isClosed_biUnion fun w hw ↦ closed w (hsub hw)
      rw [biUnion_of_singleton] at this
      exact isClosed_compl_iff.1 this
  refine ⟨((Equiv.ofBijective g hg).toHomeomorph fun U ↦ ?_).symm⟩
  rw [isOpen_iff U]
  change ((g ⁻¹' U).Nonempty → VSpace.apex ∈ g ⁻¹' U) ↔ _
  refine imp_congr_left ⟨fun ⟨v, hv⟩ ↦ ⟨g v, hv⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  obtain ⟨v, rfl⟩ := hg.2 w
  exact ⟨v, hw⟩

/-- A space is anti-normal if and only if it has at most two points or it is homeomorphic to
`VSpace`. -/
theorem antiNormalSpace_iff :
    AntiNormalSpace X ↔
      (∀ x y z : X, x = y ∨ x = z ∨ y = z) ∨ Nonempty (X ≃ₜ VSpace.{u}) := by
  constructor
  · intro h
    refine or_iff_not_imp_left.2 fun hsmall ↦ ?_
    simp only [not_forall, not_or] at hsmall
    obtain ⟨x, y, z, hxy, hxz, hyz⟩ := hsmall
    exact h.nonempty_homeomorph_vSpace hxy hxz hyz
  · rintro (hsmall | ⟨⟨e⟩⟩)
    · intro s _
      refine inSpectrum_normalSpace_iff.2 fun x y z ↦ ?_
      simpa only [Subtype.val_inj] using hsmall x y z
    · exact isHomeoInvariant_anti isHomeoInvariant_normalSpace _ _ e.symm VSpace.antiNormalSpace

/-- Up to homeomorphism, `VSpace` is the only anti-normal space which is not in the spectrum of
normality. -/
theorem antiNormalSpace_and_not_inSpectrum_iff :
    (AntiNormalSpace X ∧ ¬ InSpectrum (fun Y [TopologicalSpace Y] ↦ NormalSpace Y) X) ↔
      Nonempty (X ≃ₜ VSpace.{u}) := by
  constructor
  · rintro ⟨h, hspec⟩
    rw [inSpectrum_normalSpace_iff] at hspec
    simp only [not_forall, not_or] at hspec
    obtain ⟨x, y, z, hxy, hxz, hyz⟩ := hspec
    exact h.nonempty_homeomorph_vSpace hxy hxz hyz
  · rintro ⟨e⟩
    refine ⟨antiNormalSpace_iff.2 (Or.inr ⟨e⟩), fun hspec ↦ VSpace.not_normalSpace ?_⟩
    have : NormalSpace X := hspec _
    exact e.normalSpace

end TopologicalAlgebra
