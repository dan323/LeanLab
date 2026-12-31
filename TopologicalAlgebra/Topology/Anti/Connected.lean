/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Anti.Property

/-!
# Anti-ultraconnected and anti-sober spaces

A space is *ultraconnected* if any two nonempty closed sets meet, and *sober* if it is T₀ and
every irreducible closed set has a generic point.

## Main results

* `antiUltraconnectedSpace_iff_t1Space`: anti-ultraconnected spaces are exactly the T₁ spaces.
* `antiSoberSpace_iff_indiscreteTopology`: anti-sober spaces are exactly the indiscrete spaces.
* `quasiSober_of_finite`: finite spaces are quasi-sober.
-/

open Set Topology

namespace TopologicalAlgebra

universe u

/-- A space is ultraconnected if any two nonempty closed sets meet. -/
class UltraconnectedSpace (X : Type*) [TopologicalSpace X] : Prop where
  nonempty_inter : ∀ s t : Set X, IsClosed s → IsClosed t → s.Nonempty → t.Nonempty →
    (s ∩ t).Nonempty

/-- Ultraconnected spaces are normal: of two disjoint closed sets one is empty. -/
instance (priority := 100) {X : Type*} [TopologicalSpace X] [UltraconnectedSpace X] :
    NormalSpace X := by
  refine ⟨fun s t hs ht hst ↦ ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hs'
  · exact ⟨∅, univ, isOpen_empty, isOpen_univ, Subset.rfl, subset_univ _, empty_disjoint _⟩
  rcases t.eq_empty_or_nonempty with rfl | ht'
  · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, Subset.rfl, disjoint_empty _⟩
  obtain ⟨x, hxs, hxt⟩ := UltraconnectedSpace.nonempty_inter s t hs ht hs' ht'
  exact (disjoint_left.1 hst hxs hxt).elim

/-- A space is anti-ultraconnected if it is anti-`P` for `P` ultraconnectedness. -/
def AntiUltraconnectedSpace (X : Type u) [TopologicalSpace X] : Prop :=
  Anti (fun Y [TopologicalSpace Y] ↦ UltraconnectedSpace Y) X

/-- A space is anti-sober if it is anti-`P` for `P` sobriety. -/
def AntiSoberSpace (X : Type u) [TopologicalSpace X] : Prop :=
  Anti (fun Y [TopologicalSpace Y] ↦ T0Space Y ∧ QuasiSober Y) X

/-- Finite spaces are quasi-sober. -/
theorem quasiSober_of_finite {X : Type*} [TopologicalSpace X] [Finite X] : QuasiSober X := by
  classical
  refine ⟨fun {S} hS hclosed ↦ ?_⟩
  -- `S` is covered by the closures of its points, so it lies in one of them.
  obtain ⟨Z, hZ, hSZ⟩ := isIrreducible_iff_sUnion_isClosed.1 hS
    ((toFinite S).toFinset.image fun x ↦ closure {x})
    (fun Z hZ ↦ by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hZ
      exact isClosed_closure)
    (fun x hx ↦ mem_sUnion.2 ⟨closure {x},
      Finset.mem_image_of_mem _ ((toFinite S).mem_toFinset.2 hx),
      subset_closure (mem_singleton x)⟩)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hZ
  have hxS : x ∈ S := (toFinite S).mem_toFinset.1 hx
  exact ⟨x, (closure_minimal (singleton_subset_iff.2 hxS) hclosed).antisymm hSZ⟩

/-! ### Spectra -/

/-- Every topology on `X` is ultraconnected if and only if `X` has at most one point. -/
theorem inSpectrum_ultraconnectedSpace_iff {X : Type u} :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ UltraconnectedSpace Y) X ↔ Subsingleton X := by
  constructor
  · intro h
    -- In the discrete topology two different points are disjoint closed sets.
    let _ : TopologicalSpace X := ⊥
    have : DiscreteTopology X := ⟨rfl⟩
    have : UltraconnectedSpace X := h ⊥
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨z, hzx, hzy⟩ := UltraconnectedSpace.nonempty_inter {x} {y} (isClosed_discrete _)
      (isClosed_discrete _) (singleton_nonempty x) (singleton_nonempty y)
    exact hzx.symm.trans hzy
  · intro _ t
    refine ⟨fun a b _ _ ⟨x, hx⟩ ⟨y, hy⟩ ↦ ⟨x, hx, ?_⟩⟩
    exact Subsingleton.elim y x ▸ hy

/-- Every topology on `X` is sober if and only if `X` has at most one point. -/
theorem inSpectrum_sober_iff {X : Type u} :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ T0Space Y ∧ QuasiSober Y) X ↔ Subsingleton X := by
  constructor
  · intro h
    -- The indiscrete topology is T₀ only if there is at most one point.
    let _ : TopologicalSpace X := ⊤
    have : T0Space X := (h ⊤).1
    refine ⟨fun x y ↦ (show Inseparable x y from ?_).eq⟩
    refine inseparable_iff_forall_isOpen.2 fun U hU ↦ ?_
    rcases (TopologicalSpace.isOpen_top_iff U).1 hU with rfl | rfl <;> simp
  · intro _ t
    exact ⟨inferInstance, quasiSober_of_finite⟩

variable {X : Type u} [TopologicalSpace X]

/-! ### Anti-ultraconnected spaces -/

/-- Anti-ultraconnected spaces are exactly the T₁ spaces. -/
theorem antiUltraconnectedSpace_iff_t1Space : AntiUltraconnectedSpace X ↔ T1Space X := by
  constructor
  · intro h
    refine t1Space_iff_specializes_imp_eq.2 fun x y hxy ↦ ?_
    -- If `x ⤳ y`, then `y` lies in every nonempty closed subset of `{x, y}`.
    let x' : ({x, y} : Set X) := ⟨x, mem_insert x _⟩
    let y' : ({x, y} : Set X) := ⟨y, mem_insert_of_mem x rfl⟩
    have hxy' : x' ⤳ y' := (subtype_specializes_iff _ _).2 hxy
    have key : ∀ c : Set ({x, y} : Set X), IsClosed c → c.Nonempty → y' ∈ c := by
      rintro c hc ⟨⟨z, hz⟩, hzc⟩
      rcases hz with rfl | rfl
      · exact hxy'.mem_closed hc hzc
      · exact hzc
    have hU : UltraconnectedSpace ({x, y} : Set X) :=
      ⟨fun a b ha hb hna hnb ↦ ⟨y', key a ha hna, key b hb hnb⟩⟩
    have := inSpectrum_ultraconnectedSpace_iff.1 (h _ hU)
    exact congrArg Subtype.val (Subsingleton.elim x' y')
  · intro _ s hs
    -- Points are closed, so an ultraconnected subspace has only one of them.
    refine inSpectrum_ultraconnectedSpace_iff.2 ⟨fun a b ↦ ?_⟩
    obtain ⟨z, hza, hzb⟩ := UltraconnectedSpace.nonempty_inter {a} {b} isClosed_singleton
      isClosed_singleton (singleton_nonempty a) (singleton_nonempty b)
    exact hza.symm.trans hzb

/-! ### Anti-sober spaces -/

/-- Anti-sober spaces are exactly the indiscrete spaces. -/
theorem antiSoberSpace_iff_indiscreteTopology :
    AntiSoberSpace X ↔ IndiscreteTopology X := by
  constructor
  · intro h
    refine ⟨TopologicalSpace.ext (funext fun U ↦ propext ?_)⟩
    rw [TopologicalSpace.isOpen_top_iff]
    refine ⟨fun hU ↦ ?_, fun hU ↦ by rcases hU with rfl | rfl <;> simp⟩
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 hcon.1
    obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem U).1 hcon.2
    -- `U` separates `x` and `y`, so `{x, y}` is a sober subspace with two points.
    let x' : ({x, y} : Set X) := ⟨x, mem_insert x _⟩
    let y' : ({x, y} : Set X) := ⟨y, mem_insert_of_mem x rfl⟩
    have hT0 : T0Space ({x, y} : Set X) := by
      refine ⟨fun a b hab ↦ Subtype.ext ?_⟩
      have hiff : (a : X) ∈ U ↔ (b : X) ∈ U :=
        (subtype_inseparable_iff a b).1 hab |>.mem_open_iff hU
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> tauto
    have := inSpectrum_sober_iff.1 (h _ ⟨hT0, quasiSober_of_finite⟩)
    have hxy : x = y := congrArg Subtype.val (Subsingleton.elim x' y')
    exact hy (hxy ▸ hx)
  · intro _ s hs
    have := hs.1
    refine inSpectrum_sober_iff.2 ⟨fun a b ↦ ?_⟩
    refine ((subtype_inseparable_iff a b).2 ?_).eq
    refine inseparable_iff_forall_isOpen.2 fun U hU ↦ ?_
    rcases (IndiscreteTopology.isOpen_iff U).1 hU with rfl | rfl <;> simp

end TopologicalAlgebra
