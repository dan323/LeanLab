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

* Countably compact ⇒ feebly compact ⇒ pseudocompact, where a space is *feebly compact* if it has
  no infinite locally finite sequence of nonempty open sets.
* For completely regular spaces, feebly compact and pseudocompact are the same.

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

/-- A space is feebly compact if no sequence of nonempty open sets is locally finite. -/
class FeeblyCompactSpace (X : Type u) [TopologicalSpace X] : Prop where
  not_locallyFinite : ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ n, (U n).Nonempty) →
    ¬ LocallyFinite U

instance (priority := 100) [CountablyCompactSpace X] : FeeblyCompactSpace X := by
  refine ⟨fun U _ hne hlf ↦ ?_⟩
  choose x hx using hne
  -- A cluster point of the chosen points has no neighbourhood meeting only finitely many sets.
  obtain ⟨a, -, ha⟩ := isCountablyCompact_iff_seq_clusterPt.1
    CountablyCompactSpace.isCountablyCompact_univ x (Filter.Eventually.of_forall fun _ ↦ mem_univ _)
  obtain ⟨V, hV, hfin⟩ := hlf a
  obtain ⟨N, hN⟩ := hfin.bddAbove
  obtain ⟨n, hn, hxn⟩ := Filter.frequently_atTop.1 (mapClusterPt_iff_frequently.1 ha V hV) (N + 1)
  exact Nat.not_succ_le_self N (hn.trans (hN ⟨x n, hx n, hxn⟩))

instance (priority := 100) [FeeblyCompactSpace X] : PseudocompactSpace X := by
  refine ⟨fun f hf ↦ isBounded_iff_forall_norm_le.2 (by_contra fun h ↦ ?_)⟩
  push Not at h
  -- Otherwise the sets where `n < |f|` are nonempty, open and locally finite.
  refine FeeblyCompactSpace.not_locallyFinite (fun n : ℕ ↦ {x : X | (n : ℝ) < |f x|})
    (fun n ↦ isOpen_lt continuous_const hf.abs) (fun n ↦ ?_) fun a ↦ ?_
  · obtain ⟨_, ⟨x, rfl⟩, hx⟩ := h n
    exact ⟨x, hx⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (|f a| + 1)
  refine ⟨{x | |f x| < |f a| + 1}, (isOpen_lt hf.abs continuous_const).mem_nhds
    (lt_add_one |f a|), (finite_Iio N).subset fun n ⟨x, hnx, hxa⟩ ↦ ?_⟩
  have hlt : (n : ℝ) < N := (show (n : ℝ) < |f x| from hnx).trans
    ((show |f x| < |f a| + 1 from hxa).trans hN)
  exact Nat.cast_lt.1 hlt

/-- On a preirreducible space every continuous real function is constant. -/
instance (priority := 100) [PreirreducibleSpace X] : PseudocompactSpace X := by
  refine ⟨fun f hf ↦ (Set.Subsingleton.finite ?_).isBounded⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  by_contra hne
  obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation hne
  obtain ⟨z, hzU, hzV⟩ := nonempty_preirreducible_inter (hU.preimage hf) (hV.preimage hf)
    ⟨x, hx⟩ ⟨y, hy⟩
  exact disjoint_left.1 hUV hzU hzV

/-- A completely regular pseudocompact space is feebly compact. -/
instance (priority := 100) [CompletelyRegularSpace X] [PseudocompactSpace X] :
    FeeblyCompactSpace X := by
  refine ⟨fun U hU hne hlf ↦ ?_⟩
  choose x hx using hne
  -- A bump function of height `n` at `x n`, supported in `U n`.
  have bump : ∀ n : ℕ, ∃ g : X → ℝ, Continuous g ∧ g (x n) = n ∧ (∀ y, 0 ≤ g y) ∧
      Function.support g ⊆ U n := by
    intro n
    obtain ⟨f, hf, hfx, hf1⟩ := CompletelyRegularSpace.completely_regular (x n) (U n)ᶜ
      (hU n).isClosed_compl (fun h ↦ h (hx n))
    refine ⟨fun y ↦ n * (1 - (f y : ℝ)),
      continuous_const.mul (continuous_const.sub (continuous_subtypeVal.comp hf)),
      by simp [hfx], fun y ↦ mul_nonneg n.cast_nonneg (sub_nonneg.2 (f y).property.2),
      fun y hy ↦ by_contra fun hyU ↦ hy ?_⟩
    simp [hf1 hyU]
  choose g hg hgx hg0 hsupp using bump
  -- Their locally finite sum is continuous and unbounded.
  have hlfs : LocallyFinite fun n ↦ Function.support (g n) := hlf.subset hsupp
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    (PseudocompactSpace.isBounded_range _ (continuous_finsum hg hlfs))
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hle : (n : ℝ) ≤ ∑ᶠ m, g m (x n) :=
    (hgx n).symm.le.trans (single_le_finsum n (hlfs.point_finite (x n)) fun m ↦ hg0 m (x n))
  exact (hn.trans_le hle).not_ge ((le_abs_self _).trans (hC _ (mem_range_self (x n))))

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
