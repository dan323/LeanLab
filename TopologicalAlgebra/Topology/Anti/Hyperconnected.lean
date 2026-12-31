/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Anti.Property

/-!
# Anti-hyperconnected spaces

A space is *hyperconnected* if any two nonempty open sets meet. This is Mathlib's
`PreirreducibleSpace`, which allows the empty space. A space is *anti-hyperconnected* if it is
anti-`P` for this property.

## Main definitions

* `AntiHyperconnectedSpace X`: every hyperconnected subspace of `X` is in the spectrum.
* `LocallyT2Space X`: every point has a Hausdorff open neighbourhood.

## Main results

* `antiHyperconnectedSpace_iff`: the only hyperconnected subsets are those with at most one point.
* `antiHyperconnectedSpace_iff_t1Space_and_quasiSober`
* T₂ ⇒ locally T₂ ⇒ anti-hyperconnected.
* Products of anti-hyperconnected spaces are anti-hyperconnected.
-/

open Set Topology Function

namespace TopologicalAlgebra

universe u

/-- A space is anti-hyperconnected if it is anti-`P` for `P` hyperconnectedness. -/
def AntiHyperconnectedSpace (X : Type u) [TopologicalSpace X] : Prop :=
  Anti (fun Y [TopologicalSpace Y] ↦ PreirreducibleSpace Y) X

/-- A space is locally T₂ if every point has a Hausdorff open neighbourhood. -/
class LocallyT2Space (X : Type*) [TopologicalSpace X] : Prop where
  exists_isOpen_t2Space : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ T2Space U

/-- Every topology on `X` is hyperconnected if and only if `X` has at most one point. -/
theorem inSpectrum_preirreducibleSpace_iff {X : Type u} :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ PreirreducibleSpace Y) X ↔ Subsingleton X := by
  constructor
  · intro h
    -- In the discrete topology two different points are disjoint open sets.
    let _ : TopologicalSpace X := ⊥
    have : DiscreteTopology X := ⟨rfl⟩
    have : PreirreducibleSpace X := h ⊥
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨z, hzx, hzy⟩ := nonempty_preirreducible_inter (isOpen_discrete {x})
      (isOpen_discrete {y}) (singleton_nonempty x) (singleton_nonempty y)
    exact hzx.symm.trans hzy
  · intro _ t
    exact ⟨fun _ _ _ _ ⟨x, _, hx⟩ ⟨y, _, hy⟩ ↦
      ⟨x, mem_univ x, hx, Subsingleton.elim y x ▸ hy⟩⟩

variable {X : Type u} [TopologicalSpace X]

/-- A space is anti-hyperconnected if and only if its hyperconnected subsets have at most one
point. -/
theorem antiHyperconnectedSpace_iff :
    AntiHyperconnectedSpace X ↔ ∀ s : Set X, IsPreirreducible s → s.Subsingleton := by
  refine forall_congr' fun s ↦ ?_
  rw [isPreirreducible_iff_preirreducibleSpace, inSpectrum_preirreducibleSpace_iff,
    subsingleton_coe]

/-- Anti-hyperconnected spaces are T₁. -/
theorem AntiHyperconnectedSpace.t1Space (h : AntiHyperconnectedSpace X) : T1Space X := by
  refine t1Space_iff_specializes_imp_eq.2 fun x y hxy ↦ ?_
  -- If `x ⤳ y`, then `{x, y}` is hyperconnected: every open set meeting it contains `x`.
  have key : ∀ v : Set X, IsOpen v → (({x, y} : Set X) ∩ v).Nonempty → x ∈ v := by
    rintro v hv ⟨z, rfl | rfl, hz⟩
    · exact hz
    · exact hxy.mem_open hv hz
  have hpre : IsPreirreducible ({x, y} : Set X) := fun v w hv hw hsv hsw ↦
    ⟨x, mem_insert x _, key v hv hsv, key w hw hsw⟩
  exact antiHyperconnectedSpace_iff.1 h _ hpre (mem_insert x _)
    (mem_insert_of_mem x rfl)

/-- A space is anti-hyperconnected if and only if it is T₁ and quasi-sober. -/
theorem antiHyperconnectedSpace_iff_t1Space_and_quasiSober :
    AntiHyperconnectedSpace X ↔ T1Space X ∧ QuasiSober X := by
  constructor
  · intro h
    refine ⟨h.t1Space, ⟨fun {s} hs hclosed ↦ ?_⟩⟩
    -- An irreducible closed set is a single point, which is its generic point.
    obtain ⟨x, hx⟩ := hs.nonempty
    have hsx : s = {x} :=
      (antiHyperconnectedSpace_iff.1 h s hs.isPreirreducible).eq_singleton_of_mem hx
    exact ⟨x, show closure {x} = s by rw [← hsx, hclosed.closure_eq]⟩
  · rintro ⟨_, _⟩
    refine antiHyperconnectedSpace_iff.2 fun s hs ↦ ?_
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact subsingleton_empty
    -- The closure of `s` has a generic point, whose closure is just that point.
    have hirr : IsIrreducible (closure s) := IsIrreducible.closure ⟨hne, hs⟩
    obtain ⟨x, hx⟩ := QuasiSober.sober hirr isClosed_closure
    have h : closure s = {x} := hx.def.symm.trans closure_singleton
    exact subsingleton_singleton.anti (subset_closure.trans h.subset)

/-- T₂ spaces are locally T₂. -/
instance (priority := 100) [T2Space X] : LocallyT2Space X :=
  ⟨fun x ↦ ⟨univ, isOpen_univ, mem_univ x, inferInstance⟩⟩

/-- Locally T₂ spaces are T₁. -/
instance (priority := 100) [LocallyT2Space X] : T1Space X := by
  refine t1Space_iff_specializes_imp_eq.2 fun x y hxy ↦ ?_
  obtain ⟨U, hU, hyU, _⟩ := LocallyT2Space.exists_isOpen_t2Space y
  have hxU : x ∈ U := hxy.mem_open hU hyU
  have : (⟨x, hxU⟩ : U) ⤳ ⟨y, hyU⟩ := (subtype_specializes_iff _ _).2 hxy
  exact congrArg Subtype.val this.eq

/-- Locally T₂ spaces are anti-hyperconnected. -/
theorem antiHyperconnectedSpace_of_locallyT2Space [LocallyT2Space X] :
    AntiHyperconnectedSpace X := by
  refine antiHyperconnectedSpace_iff.2 fun s hs x hx y hy ↦ by_contra fun hxy ↦ ?_
  obtain ⟨U, hU, hxU, _⟩ := LocallyT2Space.exists_isOpen_t2Space x
  -- `s` has a second point `z` in the Hausdorff neighbourhood `U` of `x`.
  obtain ⟨z, hzs, hzU, hzx⟩ := hs U {x}ᶜ hU isOpen_compl_singleton ⟨x, hx, hxU⟩
    ⟨y, hy, Ne.symm hxy⟩
  -- Separate `x` and `z` inside `U`; both of these open sets meet `s`.
  have hne : (⟨x, hxU⟩ : U) ≠ ⟨z, hzU⟩ := fun h ↦ hzx (congrArg Subtype.val h).symm
  obtain ⟨V, W, hV, hW, hxV, hzW, hVW⟩ := t2_separation hne
  obtain ⟨w, -, ⟨a, haV, haw⟩, b, hbW, hbw⟩ :=
    hs _ _ (hU.isOpenMap_subtypeVal V hV) (hU.isOpenMap_subtypeVal W hW)
      ⟨x, hx, _, hxV, rfl⟩ ⟨z, hzs, _, hzW, rfl⟩
  have hab : a = b := Subtype.val_injective (haw.trans hbw.symm)
  exact Set.disjoint_left.1 hVW haV (hab ▸ hbW)

/-- A product of anti-hyperconnected spaces is anti-hyperconnected. -/
theorem antiHyperconnectedSpace_pi {ι : Type u} {Y : ι → Type u} [∀ i, TopologicalSpace (Y i)]
    (h : ∀ i, AntiHyperconnectedSpace (Y i)) : AntiHyperconnectedSpace (∀ i, Y i) := by
  refine antiHyperconnectedSpace_iff.2 fun s hs x hx y hy ↦ funext fun i ↦ ?_
  exact antiHyperconnectedSpace_iff.1 (h i) _ (hs.image _ (continuous_apply i).continuousOn)
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

end TopologicalAlgebra
