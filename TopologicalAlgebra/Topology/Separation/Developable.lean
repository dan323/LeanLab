/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Anti.Normal

/-!
# Developable spaces and Moore spaces

A *development* is a sequence of open covers such that the stars of a point form a base of its
neighbourhoods. A *Moore space* is a regular developable Hausdorff space.

## Main results

* Pseudometrizable spaces are developable.
* Developable spaces are first countable, and their closed sets are Gδ.
* Subspaces of developable spaces are developable.
* The spectrum of developability consists of the types with at most one point.
-/

open Set Topology

namespace TopologicalAlgebra

universe u

variable {X : Type u}

/-- The union of the members of `𝒱` which contain `x`. -/
def star (x : X) (𝒱 : Set (Set X)) : Set X := ⋃₀ {V ∈ 𝒱 | x ∈ V}

/-- A space is developable if it has a sequence of open covers whose stars at each point form a
base of neighbourhoods. -/
class DevelopableSpace (X : Type u) [TopologicalSpace X] : Prop where
  exists_development : ∃ G : ℕ → Set (Set X), (∀ n, ∀ V ∈ G n, IsOpen V) ∧ (∀ n, ⋃₀ G n = univ) ∧
    ∀ (x : X) (U : Set X), IsOpen U → x ∈ U → ∃ n, star x (G n) ⊆ U

/-- A Moore space is a regular Hausdorff developable space. -/
class MooreSpace (X : Type u) [TopologicalSpace X] : Prop extends
  T3Space X, DevelopableSpace X

variable [TopologicalSpace X]

instance (priority := 100) [TopologicalSpace.PseudoMetrizableSpace X] : DevelopableSpace X := by
  let _ := TopologicalSpace.pseudoMetrizableSpaceUniformity X
  have := TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated X
  let _ : PseudoMetricSpace X := UniformSpace.pseudoMetricSpace X
  -- The `n`-th cover consists of the balls of radius `1 / (n + 1)`.
  refine ⟨fun n ↦ range fun y : X ↦ Metric.ball y (1 / (n + 1)), ?_, fun n ↦ ?_,
    fun x U hU hx ↦ ?_⟩
  · rintro n _ ⟨y, rfl⟩
    exact Metric.isOpen_ball
  · exact eq_univ_of_forall fun x ↦
      mem_sUnion.2 ⟨_, mem_range_self x, Metric.mem_ball_self Nat.one_div_pos_of_nat⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨n, fun z ⟨V, ⟨⟨y, hy⟩, hxV⟩, hzV⟩ ↦ hball ?_⟩
  subst hy
  rw [Metric.mem_ball] at hxV hzV ⊢
  calc dist z x ≤ dist z y + dist x y := dist_triangle_right z x y
    _ < ε := by linarith

instance (priority := 100) [DevelopableSpace X] : FirstCountableTopology X := by
  obtain ⟨G, hG, hcover, hbase⟩ := DevelopableSpace.exists_development (X := X)
  refine ⟨fun x ↦ ?_⟩
  have hbasis : (𝓝 x).HasBasis (fun _ : ℕ ↦ True) fun n ↦ star x (G n) := by
    refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨n, _, hn⟩ ↦ Filter.mem_of_superset ?_ hn⟩⟩
    · obtain ⟨W, hWU, hW, hxW⟩ := mem_nhds_iff.1 hU
      obtain ⟨n, hn⟩ := hbase x W hW hxW
      exact ⟨n, trivial, hn.trans hWU⟩
    · obtain ⟨V, hV, hxV⟩ := mem_sUnion.1 (hcover n ▸ mem_univ x)
      exact Filter.mem_of_superset ((hG n V hV).mem_nhds hxV)
        (subset_sUnion_of_mem (show V ∈ {V ∈ G n | x ∈ V} from ⟨hV, hxV⟩))
  exact hbasis.isCountablyGenerated

/-- In a developable space closed sets are Gδ. -/
theorem IsClosed.isGδ_of_developableSpace [DevelopableSpace X] {C : Set X} (hC : IsClosed C) :
    IsGδ C := by
  obtain ⟨G, hG, hcover, hbase⟩ := DevelopableSpace.exists_development (X := X)
  -- `C` is the intersection of the unions of the members of the covers which meet it.
  have hC' : C = ⋂ n, ⋃₀ {V ∈ G n | (V ∩ C).Nonempty} := by
    refine Subset.antisymm (fun x hx ↦ mem_iInter.2 fun n ↦ ?_) fun x hx ↦ by_contra fun hxC ↦ ?_
    · obtain ⟨V, hV, hxV⟩ := mem_sUnion.1 (hcover n ▸ mem_univ x)
      exact mem_sUnion.2 ⟨V, ⟨hV, x, hxV, hx⟩, hxV⟩
    obtain ⟨n, hn⟩ := hbase x Cᶜ hC.isOpen_compl hxC
    obtain ⟨V, ⟨hV, y, hyV, hyC⟩, hxV⟩ := mem_sUnion.1 (mem_iInter.1 hx n)
    exact hn (mem_sUnion.2 ⟨V, ⟨hV, hxV⟩, hyV⟩) hyC
  rw [hC']
  exact .iInter_of_isOpen fun n ↦ isOpen_sUnion fun V hV ↦ hG n V hV.1

instance [DevelopableSpace X] (s : Set X) : DevelopableSpace s := by
  obtain ⟨G, hG, hcover, hbase⟩ := DevelopableSpace.exists_development (X := X)
  refine ⟨fun n ↦ (fun V ↦ (↑) ⁻¹' V) '' G n, ?_, fun n ↦ ?_, fun x U hU hx ↦ ?_⟩
  · rintro n _ ⟨V, hV, rfl⟩
    exact (hG n V hV).preimage continuous_subtypeVal
  · refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.1 (hcover n ▸ mem_univ x.val)
    exact mem_sUnion.2 ⟨_, mem_image_of_mem _ hV, hxV⟩
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨n, hn⟩ := hbase x.val W hW hx
  refine ⟨n, fun y ⟨_, ⟨⟨V, hV, rfl⟩, hxV⟩, hyV⟩ ↦ hn ?_⟩
  exact mem_sUnion.2 ⟨V, ⟨hV, hxV⟩, hyV⟩

omit [TopologicalSpace X] in
/-- Every topology on `X` is developable iff `X` has at most one point. -/
theorem inSpectrum_developableSpace_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ DevelopableSpace Y) X ↔ Subsingleton X := by
  constructor
  · intro h
    refine ⟨fun a b ↦ by_contra fun hab ↦ ?_⟩
    -- In the particular point topology at `a`, the closed set `{a}ᶜ` is not a Gδ.
    let _ := particularPoint a
    have : DevelopableSpace X := h _
    have hclosed : IsClosed ({a}ᶜ : Set X) :=
      isOpen_compl_iff.1 ((compl_compl ({a} : Set X)).symm ▸ fun _ ↦ rfl)
    obtain ⟨T, hTo, -, hT⟩ := IsClosed.isGδ_of_developableSpace hclosed
    have haT : a ∈ ⋂₀ T := mem_sInter.2 fun U hU ↦
      hTo U hU ⟨b, mem_sInter.1 (hT ▸ Ne.symm hab : b ∈ ⋂₀ T) U hU⟩
    exact (hT.symm ▸ haT : a ∈ ({a}ᶜ : Set X)) rfl
  · intro _ t
    refine ⟨fun _ ↦ {univ}, fun _ V hV ↦ hV ▸ isOpen_univ, fun _ ↦ sUnion_singleton _,
      fun x U _ hx ↦ ⟨0, fun y _ ↦ Subsingleton.elim x y ▸ hx⟩⟩

end TopologicalAlgebra
