/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import LeanLab.TopologicalAlgebra.Loop.Pseudometric
import LeanLab.Topology.Countability.PSpace
import Mathlib.Analysis.Real.Hyperreal

/-!
# When are loop-valued pseudometric spaces pseudometrizable?

It depends on the loop only: whether countably many elements above `1` come arbitrarily close to it.
If they do, the space is pseudometrizable. If not, it is far from metrizable: a countable
intersection of entourages is an entourage.

* `LoopPseudometric.continuous_dist`: the distance is continuous.
* `LoopPseudometric.pseudoMetrizableSpace`: with a countable scale, the space is pseudometrizable.
* `LoopPseudometric.iInter_mem_uniformity`, `LoopPseudometric.pSpace`: without one, countably many
  entourages have an entourage in common, so the space is a P-space.
* `LoopPseudometric.exists_equivalence_subset`: and the uniformity has a base of equivalence
  relations.
* `LoopPseudometric.metrizableSpace_of_compactSpace`: in every case a compact space whose points are
  separated is metrizable.
* `LoopPseudometric.isCountablyGenerated_iInf`, `LoopPseudometric.t0Space_iInf_iff`: families of
  pseudometrics.
* `not_hasCountableScale_hyperreal`: the hyperreals have no countable scale.
-/

open Filter Set Topology Uniformity

namespace LeanLab

variable {α X : Type*} [UnitalQuasigroup α] [LinearOrder α] [IsOrderedLoop α]

/-- Countably many elements above `1` come arbitrarily close to `1`. -/
def HasCountableScale (α : Type*) [One α] [Preorder α] : Prop :=
  ∃ u : ℕ → α, (∀ n, 1 < u n) ∧ ∀ ε, 1 < ε → ∃ n, u n ≤ ε

/-- Multiplying `z < b` on both sides by elements close to `1` keeps it below `b`. -/
theorem exists_forall_mul_mul_lt {z b : α} (h : z < b) :
    ∃ δ : α, 1 < δ ∧ ∀ u v : α, u < δ → v < δ → u * (z * v) < b := by
  by_cases hc : ∃ c, z < c ∧ c < b
  · obtain ⟨c, hzc, hcb⟩ := hc
    refine ⟨min (Quasigroup.leftDiv z c) (Quasigroup.rightDiv b c),
      lt_min (one_lt_leftDiv_iff.2 hzc) (one_lt_rightDiv_iff.2 hcb), fun u v hu hv ↦ ?_⟩
    have hzv : z * v < c := by
      have := (loopMulLeft z).lt_iff_lt.2 (hv.trans_le (min_le_left _ _))
      exact this.trans_eq (Quasigroup.mul_leftDiv z c)
    have := mul_lt_mul_of_lt_of_lt (hu.trans_le (min_le_right _ _)) hzv
    exact this.trans_eq (Quasigroup.rightDiv_mul b c)
  · -- `b` is the next element after `z`, so there is a least element above `1`.
    push Not at hc
    refine ⟨Quasigroup.leftDiv z b, one_lt_leftDiv_iff.2 h, fun u v hu hv ↦ ?_⟩
    have le_one : ∀ w : α, w < Quasigroup.leftDiv z b → w ≤ 1 := fun w hw ↦ by
      by_contra! h1
      have h₁ : z < z * w := lt_mul_of_one_lt_right_loop z h1
      have h₂ : z * w < b :=
        ((loopMulLeft z).lt_iff_lt.2 hw).trans_eq (Quasigroup.mul_leftDiv z b)
      exact (hc _ h₁).not_gt h₂
    calc u * (z * v) ≤ 1 * (z * 1) :=
          mul_le_mul' (le_one u hu) (mul_le_mul' le_rfl (le_one v hv))
      _ = z := by rw [mul_one, one_mul]
      _ < b := h

namespace LoopPseudometric

variable (d : LoopPseudometric X α) [Nontrivial α]

/-- The distance is continuous for the order topology of the loop. -/
theorem continuous_dist [TopologicalSpace α] [OrderTopology α] :
    let _ := d.uniformSpace
    Continuous fun p : X × X ↦ d.dist p.1 p.2 := by
  intro _
  refine continuous_iff_continuousAt.2 fun ⟨x, y⟩ ↦ tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨δ, hδ, h⟩ := exists_forall_mul_mul_lt ha
    rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod ((d.hasBasis_nhds x).mem_of_mem hδ)
      ((d.hasBasis_nhds y).mem_of_mem hδ)] with ⟨x', y'⟩ ⟨hx, hy⟩
    by_contra! hle
    refine lt_irrefl (d.dist x y) ?_
    calc d.dist x y ≤ d.dist x x' * d.dist x' y := d.dist_triangle _ _ _
      _ ≤ d.dist x x' * (d.dist x' y' * d.dist y' y) :=
        mul_le_mul' le_rfl (d.dist_triangle _ _ _)
      _ ≤ d.dist x x' * (a * d.dist y y') := by
        rw [d.dist_comm y']
        exact mul_le_mul' le_rfl (mul_le_mul' hle le_rfl)
      _ < d.dist x y := h _ _ hx hy
  · obtain ⟨δ, hδ, h⟩ := exists_forall_mul_mul_lt hb
    rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod ((d.hasBasis_nhds x).mem_of_mem hδ)
      ((d.hasBasis_nhds y).mem_of_mem hδ)] with ⟨x', y'⟩ ⟨hx, hy⟩
    calc d.dist x' y' ≤ d.dist x' x * d.dist x y' := d.dist_triangle _ _ _
      _ ≤ d.dist x x' * (d.dist x y * d.dist y y') := by
        rw [d.dist_comm x']
        exact mul_le_mul' le_rfl (d.dist_triangle _ _ _)
      _ < b := h _ _ hx hy

/-- A countable scale gives a countable base of the uniformity. -/
theorem isCountablyGenerated (h : HasCountableScale α) :
    (𝓤[d.uniformSpace]).IsCountablyGenerated := by
  obtain ⟨u, hu, h⟩ := h
  have : (𝓤[d.uniformSpace]).HasBasis (fun _ : ℕ ↦ True) fun n ↦ {p | d.dist p.1 p.2 < u n} :=
    d.hasBasis_uniformity.to_hasBasis
      (fun ε hε ↦ (h ε hε).imp fun n hn ↦ ⟨trivial, fun _ hp ↦ hp.trans_le hn⟩)
      (fun n _ ↦ ⟨u n, hu n, Subset.rfl⟩)
  exact this.isCountablyGenerated

theorem pseudoMetrizableSpace (h : HasCountableScale α) :
    @TopologicalSpace.PseudoMetrizableSpace X d.uniformSpace.toTopologicalSpace := by
  let _ := d.uniformSpace
  have := d.isCountablyGenerated h
  exact UniformSpace.pseudoMetrizableSpace

omit d [IsOrderedLoop α] [Nontrivial α] in
private theorem exists_lt_all (h : ¬HasCountableScale α) {δ : ℕ → α} (hδ : ∀ n, 1 < δ n) :
    ∃ ε : α, 1 < ε ∧ ∀ n, ε < δ n := by
  by_contra! hc
  exact h ⟨δ, hδ, hc⟩

/-- Without a countable scale, countably many entourages have an entourage in common. -/
theorem iInter_mem_uniformity (h : ¬HasCountableScale α) {V : ℕ → Set (X × X)}
    (hV : ∀ n, V n ∈ 𝓤[d.uniformSpace]) : (⋂ n, V n) ∈ 𝓤[d.uniformSpace] := by
  choose δ hδ hsub using fun n ↦ d.hasBasis_uniformity.mem_iff.1 (hV n)
  obtain ⟨ε, hε, hlt⟩ := exists_lt_all h hδ
  exact d.hasBasis_uniformity.mem_iff.2
    ⟨ε, hε, subset_iInter fun n p hp ↦ hsub n (lt_trans hp (hlt n))⟩

/-- Without a countable scale the space is a P-space. -/
theorem pSpace (h : ¬HasCountableScale α) :
    @PSpace X d.uniformSpace.toTopologicalSpace := by
  let _ := d.uniformSpace
  refine ⟨fun U hU ↦ isOpen_iff_mem_nhds.2 fun x hx ↦ ?_⟩
  choose δ hδ hsub using fun n ↦
    (d.hasBasis_nhds x).mem_iff.1 ((hU n).mem_nhds (mem_iInter.1 hx n))
  obtain ⟨ε, hε, hlt⟩ := exists_lt_all h hδ
  exact (d.hasBasis_nhds x).mem_iff.2
    ⟨ε, hε, subset_iInter fun n y hy ↦ hsub n (lt_trans hy (hlt n))⟩

/-- Without a countable scale, the equivalence relations form a base of the uniformity. -/
theorem exists_equivalence_subset (h : ¬HasCountableScale α) {V : Set (X × X)}
    (hV : V ∈ 𝓤[d.uniformSpace]) :
    ∃ E ∈ 𝓤[d.uniformSpace], Equivalence (fun x y ↦ (x, y) ∈ E) ∧ E ⊆ V := by
  obtain ⟨ε, hε, hsub⟩ := d.hasBasis_uniformity.mem_iff.1 hV
  -- halve `ε` again and again
  have half : ∀ e : {e : α // 1 < e}, ∃ e' : {e : α // 1 < e},
      ∀ a b : α, a < e'.val → b < e'.val → a * b < e.val := fun e ↦
    let ⟨δ, hδ, h⟩ := exists_forall_mul_lt e.property
    ⟨⟨δ, hδ⟩, h⟩
  choose next hnext using half
  let e : ℕ → {e : α // 1 < e} := fun n ↦ next^[n] ⟨ε, hε⟩
  have he : ∀ n (a b : α), a < (e (n + 1)).val → b < (e (n + 1)).val → a * b < (e n).val :=
    fun n a b ha hb ↦ by
      simp only [e, Function.iterate_succ_apply'] at ha hb
      exact hnext _ a b ha hb
  refine ⟨⋂ n, {p | d.dist p.1 p.2 < (e n).val},
    d.iInter_mem_uniformity h fun n ↦ d.hasBasis_uniformity.mem_of_mem (e n).property,
    ⟨fun x ↦ mem_iInter.2 fun n ↦ d.mem_ball_self x (e n).property, fun hxy ↦ ?_,
      fun hxy hyz ↦ ?_⟩, fun p hp ↦ hsub (mem_iInter.1 hp 0)⟩
  · refine mem_iInter.2 fun n ↦ ?_
    change d.dist _ _ < _
    rw [d.dist_comm]
    exact mem_iInter.1 hxy n
  · exact mem_iInter.2 fun n ↦ (d.dist_triangle _ _ _).trans_lt
      (he n _ _ (mem_iInter.1 hxy (n + 1)) (mem_iInter.1 hyz (n + 1)))

/-- A compact space whose points are separated by a loop-valued pseudometric is metrizable,
whatever the loop. -/
theorem metrizableSpace_of_compactSpace (hsep : ∀ x y, d.dist x y = 1 → x = y)
    (hc : @CompactSpace X d.uniformSpace.toTopologicalSpace) :
    @TopologicalSpace.MetrizableSpace X d.uniformSpace.toTopologicalSpace := by
  let _ := d.uniformSpace
  have := d.t0Space_iff.2 hsep
  by_cases h : HasCountableScale α
  · have := d.pseudoMetrizableSpace h
    infer_instance
  · have := d.pSpace h
    have : Finite X := finite_univ_iff.1 (finite_of_isCompact_of_pSpace isCompact_univ)
    infer_instance

/-! ### Families of pseudometrics -/

variable {ι : Type*} (D : ι → LoopPseudometric X α)

/-- Countably many pseudometrics into a loop with a countable scale generate a uniformity with a
countable base. -/
theorem isCountablyGenerated_iInf [Countable ι] (h : HasCountableScale α) :
    (𝓤[⨅ i, (D i).uniformSpace]).IsCountablyGenerated := by
  have := fun i ↦ (D i).isCountablyGenerated h
  rw [iInf_uniformity]
  infer_instance

/-- The uniformity of a family is T₀ exactly when the family separates points. -/
theorem t0Space_iInf_iff :
    @T0Space X (⨅ i, (D i).uniformSpace).toTopologicalSpace ↔
      ∀ x y, (∀ i, (D i).dist x y = 1) → x = y := by
  have key : ∀ (i : ι) (x y : X),
      (∀ V ∈ 𝓤[(D i).uniformSpace], (x, y) ∈ V) ↔ (D i).dist x y = 1 := by
    intro i x y
    constructor
    · intro h
      refine le_antisymm (not_lt.1 fun hlt ↦ ?_) ((D i).one_le x y)
      exact lt_irrefl _ (show (D i).dist x y < (D i).dist x y from
        h _ ((D i).hasBasis_uniformity.mem_of_mem hlt))
    · intro h V hV
      obtain ⟨ε, hε, hsub⟩ := (D i).hasBasis_uniformity.mem_iff.1 hV
      exact hsub (show (D i).dist x y < ε from h ▸ hε)
  have ker : ∀ x y : X, (∀ V ∈ 𝓤[⨅ i, (D i).uniformSpace], (x, y) ∈ V) ↔
      ∀ i, (D i).dist x y = 1 := fun x y ↦ by
    simp only [← key]
    rw [← Filter.mem_ker, iInf_uniformity, Filter.ker_iInf, mem_iInter]
    simp only [Filter.mem_ker]
  let _ : UniformSpace X := ⨅ i, (D i).uniformSpace
  rw [t0Space_iff_uniformity]
  simp only [ker]

end LoopPseudometric

/-- The hyperreals have no countable scale, so the case without one does occur: given countably many
positive hyperreals, there is a smaller one. -/
theorem not_hasCountableScale_hyperreal :
    ¬HasCountableScale (Multiplicative (Germ (hyperfilter ℕ : Filter ℕ) ℝ)) := by
  rintro ⟨u, hu, h⟩
  have rep : ∀ n, ∃ f : ℕ → ℝ,
      (f : Germ (hyperfilter ℕ : Filter ℕ) ℝ) = (u n).toAdd := fun n ↦
    Quot.exists_rep (u n).toAdd
  choose f hf using rep
  have hpos : ∀ n, ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), 0 < f n k := fun n ↦ by
    have : (0 : Germ (hyperfilter ℕ : Filter ℕ) ℝ) < (f n : Germ _ ℝ) := by
      rw [hf]
      exact hu n
    exact Germ.coe_pos.1 this
  -- at `k`, half of the least positive value among the first `k` sequences
  let g : ℕ → ℝ := fun k ↦
    ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
      fun n ↦ if 0 < f n k then f n k else 1) / 2
  have gpos : ∀ k, 0 < g k := fun k ↦ by
    refine half_pos ((Finset.lt_inf'_iff _).2 fun n _ ↦ ?_)
    split_ifs with h
    exacts [h, one_pos]
  have hg : (1 : Multiplicative (Germ (hyperfilter ℕ : Filter ℕ) ℝ)) <
      Multiplicative.ofAdd (g : Germ _ ℝ) :=
    Germ.coe_pos.2 (Eventually.of_forall gpos)
  obtain ⟨n, hn⟩ := h _ hg
  have hle : (f n : Germ (hyperfilter ℕ : Filter ℕ) ℝ) ≤ (g : Germ _ ℝ) := by
    rw [hf]
    exact hn
  have hlarge : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), n ≤ k :=
    Nat.hyperfilter_le_atTop (eventually_ge_atTop n)
  obtain ⟨k, ⟨hk, hp⟩, hnk⟩ := ((Germ.coe_le.1 hle).and (hpos n) |>.and hlarge).exists
  have : g k ≤ f n k / 2 := by
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    refine (Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hnk))).trans_eq ?_
    exact ite_eq_left hp
  linarith

end LeanLab
