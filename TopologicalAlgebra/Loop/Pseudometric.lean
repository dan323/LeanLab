/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Loop.Ordered
import Mathlib.Topology.UniformSpace.Separation

/-!
# Pseudometrics valued in ordered loops

A distance can take values in a linearly ordered loop, with `1` playing the role of zero and the
loop operation the role of addition. Neither associativity nor commutativity is needed.

## Main definitions

* `LoopPseudometric X α`: a symmetric distance with `d x x = 1` and the triangle inequality.
* `LoopPseudometric.uniformSpace`: the uniformity with basis `{d x y < ε}` for `1 < ε`.

## Main results

* `LoopPseudometric.one_le`: distances are at least `1`.
* `exists_forall_mul_lt`: in a linearly ordered loop, for `1 < ε` there is `1 < δ` such that the
  product of two elements below `δ` is below `ε`.
* Open balls are open and form neighbourhood bases.
* The space is T₀ if and only if distinct points are at distance greater than `1`.
-/

open Filter Set Topology Uniformity
open scoped SetRel

namespace TopologicalAlgebra

variable {α X : Type*} [UnitalQuasigroup α] [LinearOrder α] [IsOrderedLoop α]

/-- In a linearly ordered loop every element above `1` has a "half". -/
theorem exists_forall_mul_lt {ε : α} (hε : 1 < ε) :
    ∃ δ : α, 1 < δ ∧ ∀ a b : α, a < δ → b < δ → a * b < ε := by
  by_cases h : ∃ c : α, 1 < c ∧ c < ε
  · obtain ⟨c, hc, hcε⟩ := h
    refine ⟨min c (Quasigroup.leftDiv c ε), lt_min hc (one_lt_leftDiv_iff.2 hcε),
      fun a b ha hb ↦ ?_⟩
    calc a * b < c * Quasigroup.leftDiv c ε :=
          mul_lt_mul_of_lt_of_lt (ha.trans_le (min_le_left _ _)) (hb.trans_le (min_le_right _ _))
      _ = ε := Quasigroup.mul_leftDiv c ε
  · -- `ε` is the least element above `1`.
    push Not at h
    refine ⟨ε, hε, fun a b ha hb ↦ ?_⟩
    have le_one : ∀ c : α, c < ε → c ≤ 1 := fun c hc ↦
      not_lt.1 fun h1 ↦ (h c h1).not_gt hc
    calc a * b ≤ 1 * 1 := mul_le_mul' (le_one a ha) (le_one b hb)
      _ = 1 := one_mul 1
      _ < ε := hε

/-- A pseudometric with values in an ordered loop. -/
structure LoopPseudometric (X α : Type*) [UnitalQuasigroup α] [LE α] where
  /-- The distance. -/
  dist : X → X → α
  dist_self : ∀ x, dist x x = 1
  dist_comm : ∀ x y, dist x y = dist y x
  dist_triangle : ∀ x y z, dist x z ≤ dist x y * dist y z

namespace LoopPseudometric

variable (d : LoopPseudometric X α)

theorem one_le (x y : X) : 1 ≤ d.dist x y := by
  by_contra! h
  have h1 : 1 ≤ d.dist x y * d.dist x y := by
    simpa only [d.dist_self, d.dist_comm y x] using d.dist_triangle x y x
  have h2 : d.dist x y * d.dist x y < 1 * 1 := mul_lt_mul_of_lt_of_lt h h
  rw [one_mul] at h2
  exact h1.not_gt h2

/-- The open ball. -/
def ball (x : X) (ε : α) : Set X := {y | d.dist x y < ε}

omit [IsOrderedLoop α] in
theorem mem_ball_self (x : X) {ε : α} (hε : 1 < ε) : x ∈ d.ball x ε := by
  change d.dist x x < ε
  rwa [d.dist_self]

/-- A point of a ball is the centre of a ball inside it. -/
theorem exists_ball_subset_ball {x y : X} {ε : α} (hy : y ∈ d.ball x ε) :
    ∃ δ : α, 1 < δ ∧ d.ball y δ ⊆ d.ball x ε := by
  refine ⟨Quasigroup.leftDiv (d.dist x y) ε, one_lt_leftDiv_iff.2 hy, fun z hz ↦ ?_⟩
  calc d.dist x z ≤ d.dist x y * d.dist y z := d.dist_triangle x y z
    _ < d.dist x y * Quasigroup.leftDiv (d.dist x y) ε :=
      (loopMulLeft (d.dist x y)).lt_iff_lt.2 hz
    _ = ε := Quasigroup.mul_leftDiv _ _

variable [Nontrivial α]

omit d in
/-- A nontrivial ordered loop has an element above `1`. -/
theorem _root_.TopologicalAlgebra.exists_one_lt_loop : ∃ ε : α, 1 < ε := by
  obtain ⟨a, ha⟩ := exists_ne (1 : α)
  rcases ha.lt_or_gt with h | h
  · exact ⟨_, one_lt_leftDiv_iff.2 h⟩
  · exact ⟨a, h⟩

omit d [IsOrderedLoop α] [Nontrivial α] in
private theorem directed_entourages (d : LoopPseudometric X α) :
    DirectedOn ((fun ε : α ↦ {p : X × X | d.dist p.1 p.2 < ε}) ⁻¹'o (· ≥ ·)) (Ioi 1) :=
  fun a ha b hb ↦ ⟨min a b, lt_min ha hb,
    fun _ h ↦ h.trans_le (min_le_left _ _), fun _ h ↦ h.trans_le (min_le_right _ _)⟩

/-- The uniform structure of a loop-valued pseudometric. -/
@[reducible] def uniformSpace : UniformSpace X :=
  .ofCore
    { uniformity := ⨅ ε ∈ Ioi (1 : α), 𝓟 {p : X × X | d.dist p.1 p.2 < ε}
      refl := le_iInf₂ fun ε hε ↦ principal_mono.2 <| by
        rintro ⟨x, y⟩ (rfl : x = y)
        exact d.mem_ball_self x hε
      symm := tendsto_iInf_iInf fun ε ↦ tendsto_iInf_iInf fun _ ↦
        tendsto_principal_principal.2 fun p hp ↦ by
          change d.dist p.2 p.1 < ε
          rwa [d.dist_comm]
      comp := le_iInf₂ fun ε hε ↦ by
        obtain ⟨δ, hδ, h⟩ := exists_forall_mul_lt (α := α) hε
        refine (lift'_le (mem_iInf_of_mem δ (mem_iInf_of_mem hδ (mem_principal_self _)))
          (principal_mono.2 ?_))
        rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
        exact (d.dist_triangle x y z).trans_lt (h _ _ hxy hyz) }

theorem hasBasis_uniformity :
    (𝓤[d.uniformSpace]).HasBasis (fun ε : α ↦ 1 < ε) fun ε ↦ {p | d.dist p.1 p.2 < ε} :=
  hasBasis_biInf_principal (directed_entourages d) exists_one_lt_loop

theorem hasBasis_nhds (x : X) :
    (@nhds X d.uniformSpace.toTopologicalSpace x).HasBasis (fun ε : α ↦ 1 < ε) (d.ball x) := by
  let _ := d.uniformSpace
  exact nhds_basis_uniformity' d.hasBasis_uniformity

theorem isOpen_ball (x : X) (ε : α) : IsOpen[d.uniformSpace.toTopologicalSpace] (d.ball x ε) := by
  let _ := d.uniformSpace
  refine isOpen_iff_mem_nhds.2 fun y hy ↦ ?_
  obtain ⟨δ, hδ, h⟩ := d.exists_ball_subset_ball hy
  exact (d.hasBasis_nhds y).mem_iff.2 ⟨δ, hδ, h⟩

/-- The space is T₀ exactly when the pseudometric separates points. -/
theorem t0Space_iff :
    @T0Space X d.uniformSpace.toTopologicalSpace ↔ ∀ x y, d.dist x y = 1 → x = y := by
  let _ := d.uniformSpace
  have key : ∀ x y : X, Inseparable x y ↔ d.dist x y = 1 := by
    intro x y
    rw [← specializes_iff_inseparable, specializes_iff_pure, (d.hasBasis_nhds y).ge_iff,
      d.dist_comm]
    refine ⟨fun h ↦ le_antisymm (not_lt.1 fun hlt ↦ ?_) (d.one_le y x), fun h ε hε ↦ ?_⟩
    · exact lt_irrefl _ (show d.dist y x < d.dist y x from h _ hlt)
    · change d.dist y x < ε
      rwa [h]
  rw [t0Space_iff_inseparable]
  simp only [key]

end LoopPseudometric

end TopologicalAlgebra
