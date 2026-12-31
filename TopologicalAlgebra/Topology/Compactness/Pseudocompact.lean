/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Anti.Compact

/-!
# Pseudocompact spaces

A space is *pseudocompact* if every continuous real function on it has bounded range.

## Main results

* Countably compact spaces, and hence compact ones, are pseudocompact; so are preirreducible ones.
* Continuous images of pseudocompact spaces are pseudocompact.
* The spectrum of pseudocompactness consists of the finite types.
* Anti-pseudocompact spaces are anti-compact.
-/

open Set Topology Bornology

namespace TopologicalAlgebra

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A space is pseudocompact if every continuous real function on it is bounded. -/
class PseudocompactSpace (X : Type u) [TopologicalSpace X] : Prop where
  isBounded_range : ∀ f : X → ℝ, Continuous f → IsBounded (range f)

instance (priority := 100) [CountablyCompactSpace X] : PseudocompactSpace X := by
  refine ⟨fun f hf ↦ ?_⟩
  -- The sets where `|f| < n` form a countable directed open cover.
  obtain ⟨n, hn⟩ := CountablyCompactSpace.isCountablyCompact_univ.elim_directed_cover
    (fun n : ℕ ↦ {x : X | |f x| < n}) (fun n ↦ isOpen_lt hf.abs continuous_const)
    (fun x _ ↦ mem_iUnion.2 (exists_nat_gt |f x|))
    (Monotone.directed_le fun a b h x (hx : |f x| < a) ↦ hx.trans_le (Nat.cast_le.2 h))
  refine isBounded_iff_forall_norm_le.2 ⟨n, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (hn (mem_univ x)).le

/-- On a preirreducible space every continuous real function is constant. -/
instance (priority := 100) [PreirreducibleSpace X] : PseudocompactSpace X := by
  refine ⟨fun f hf ↦ (Set.Subsingleton.finite ?_).isBounded⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  by_contra hne
  obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation hne
  obtain ⟨z, hzU, hzV⟩ := nonempty_preirreducible_inter (hU.preimage hf) (hV.preimage hf)
    ⟨x, hx⟩ ⟨y, hy⟩
  exact disjoint_left.1 hUV hzU hzV

theorem PseudocompactSpace.of_surjective [PseudocompactSpace X] {f : X → Y} (hf : Continuous f)
    (hs : Function.Surjective f) : PseudocompactSpace Y := by
  refine ⟨fun g hg ↦ ?_⟩
  have := PseudocompactSpace.isBounded_range (g ∘ f) (hg.comp hf)
  rwa [hs.range_comp] at this

theorem isHomeoInvariant_pseudocompactSpace :
    IsHomeoInvariant.{u} fun Z [TopologicalSpace Z] ↦ PseudocompactSpace Z :=
  fun _ _ _ _ e _ ↦ PseudocompactSpace.of_surjective e.continuous e.surjective

omit [TopologicalSpace X] in
/-- Every topology on `X` is pseudocompact if and only if `X` is finite. -/
theorem inSpectrum_pseudocompactSpace_iff :
    InSpectrum (fun Z [TopologicalSpace Z] ↦ PseudocompactSpace Z) X ↔ Finite X := by
  constructor
  · intro h
    by_contra hfin
    have : Infinite X := not_finite_iff_infinite.1 hfin
    let _ : TopologicalSpace X := ⊥
    have : DiscreteTopology X := ⟨rfl⟩
    have : PseudocompactSpace X := h ⊥
    -- On a discrete space every function is continuous, also an unbounded one.
    let e := Infinite.natEmbedding X
    let f : X → ℝ := Function.extend e (fun n ↦ (n : ℝ)) 0
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
      (PseudocompactSpace.isBounded_range f continuous_of_discreteTopology)
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have := hC _ (mem_range_self (e n))
    rw [show f (e n) = n from e.injective.extend_apply _ _ n, RCLike.norm_natCast] at this
    exact this.not_gt hn
  · intro _ t
    exact ⟨fun f _ ↦ (finite_range f).isBounded⟩

/-- A space is anti-pseudocompact if it is anti-`P` for `P` pseudocompactness. -/
def AntiPseudocompactSpace (X : Type u) [TopologicalSpace X] : Prop :=
  Anti (fun Z [TopologicalSpace Z] ↦ PseudocompactSpace Z) X

theorem AntiPseudocompactSpace.antiCompactSpace (h : AntiPseudocompactSpace X) :
    AntiCompactSpace X :=
  antiCompactSpace_iff.2 fun s hs ↦ by
    have := isCompact_iff_compactSpace.1 hs
    exact finite_coe_iff.1 (inSpectrum_pseudocompactSpace_iff.1 (h s inferInstance))

end TopologicalAlgebra
