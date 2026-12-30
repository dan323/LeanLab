/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import Mathlib

/-!
# Closed subalgebras of continuous functions

Two facts about subalgebras of `C(X, ℝ)` with `X` compact: a consequence of the Stone–Weierstrass
theorem, and the functions continuous at a point after composing with a map.
-/

open Topology

namespace TopologicalAlgebra

variable {X Z : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Z]

/-- A closed subalgebra of `C(X, ℝ)`, with `X` compact, contains every function which takes equal
values at any two points that the subalgebra does not separate. -/
theorem mem_of_isClosed_subalgebra {A : Subalgebra ℝ C(X, ℝ)}
    (hA : IsClosed (A : Set C(X, ℝ))) (f : C(X, ℝ))
    (hf : ∀ y z, (∀ g ∈ A, g y = g z) → f y = f z) : f ∈ A := by
  -- Apply Stone–Weierstrass on the quotient that identifies points not separated by `A`.
  let Φ : X → (A → ℝ) := fun y g ↦ g.val y
  have hΦ : Continuous Φ := continuous_pi fun g ↦ g.val.continuous
  have : CompactSpace (Set.range Φ) := isCompact_iff_compactSpace.1 (isCompact_range hΦ)
  let π : C(X, Set.range Φ) := ⟨Set.rangeFactorization Φ, hΦ.rangeFactorization⟩
  have hπ : Topology.IsQuotientMap π :=
    IsClosedMap.isQuotientMap π.continuous.isClosedMap π.continuous
      Set.rangeFactorization_surjective
  let B : Subalgebra ℝ C(Set.range Φ, ℝ) := A.comap (ContinuousMap.compRightAlgHom ℝ ℝ π)
  have hBsep : B.SeparatesPoints := by
    rintro ⟨_, y, rfl⟩ ⟨_, z, rfl⟩ hne
    obtain ⟨g, hg⟩ := Function.ne_iff.1 (fun h ↦ hne (Subtype.ext h))
    let ev : C(Set.range Φ, ℝ) :=
      ⟨fun w ↦ w.val g, (continuous_apply g).comp continuous_subtypeVal⟩
    have hev : ev.comp π = g.val := rfl
    exact ⟨_, ⟨ev, show ev.comp π ∈ A from hev ▸ g.property, rfl⟩, hg⟩
  have hBclosed : IsClosed (B : Set C(Set.range Φ, ℝ)) :=
    hA.preimage (ContinuousMap.continuous_precomp π)
  have hfactor : Function.FactorsThrough f π := fun y z hyz ↦
    hf y z fun g hg ↦ congrFun (congrArg Subtype.val hyz) ⟨g, hg⟩
  let F := hπ.lift f hfactor
  have hFB : F ∈ B := by
    have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints B hBsep
    have : F ∈ B.topologicalClosure := htop ▸ Algebra.mem_top
    rwa [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe, hBclosed.closure_eq] at this
  have : F.comp π = f := hπ.lift_comp f hfactor
  exact this ▸ (show F.comp π ∈ A from hFB)

/-- The functions `f` such that `f ∘ φ` is continuous at `z`. -/
def continuousAtSubalgebra (φ : Z → X) (z : Z) : Subalgebra ℝ C(X, ℝ) where
  carrier := {f | ContinuousAt (fun w ↦ f (φ w)) z}
  mul_mem' {f g} hf hg := by
    change ContinuousAt (fun w ↦ f (φ w) * g (φ w)) z
    exact Filter.Tendsto.mul hf hg
  add_mem' {f g} hf hg := by
    change ContinuousAt (fun w ↦ f (φ w) + g (φ w)) z
    exact Filter.Tendsto.add hf hg
  algebraMap_mem' _ := continuousAt_const

theorem isClosed_continuousAtSubalgebra (φ : Z → X) (z : Z) :
    IsClosed (continuousAtSubalgebra φ z : Set C(X, ℝ)) := by
  refine isClosed_of_closure_subset fun f hf ↦ ?_
  change ContinuousAt (fun w ↦ f (φ w)) z
  refine continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu ↦ ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf ε hε
  have hg' : ContinuousAt (fun w ↦ g (φ w)) z := hg
  exact ⟨Set.univ, Filter.univ_mem, _, hg', fun w _ ↦
    hεu ((ContinuousMap.dist_apply_le_dist _).trans_lt hfg)⟩

end TopologicalAlgebra
