/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.CardinalFunctions

/-!
# Network weight and character

A *network* is a family of sets, not necessarily open, such that every neighbourhood of a point
contains a member of the family which contains the point.

## Main results

* `density X ≤ netWeight X ≤ weight X` and `netWeight X ≤ #X`; T₀ spaces have at most
  `2 ^ netWeight X` points.
* Arhangel'skii's theorem: a compact Hausdorff space has weight equal to its network weight. Hence
  its weight is at most its cardinality, and continuous Hausdorff images do not raise the weight.
* `character X ≤ weight X ≤ #X * character X`, and `character X ≤ ℵ₀` means first countable.
-/

open Set Topology TopologicalSpace Cardinal

namespace TopologicalAlgebra

universe u

variable (X : Type u) [TopologicalSpace X]

/-- A family such that every open set is a union of members of it. -/
def IsNetwork (N : Set (Set X)) : Prop :=
  ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U → ∃ s ∈ N, x ∈ s ∧ s ⊆ U

/-- The least cardinality of a network. -/
noncomputable def netWeight : Cardinal.{u} :=
  sInf ((fun N : Set (Set X) ↦ #N) '' {N : Set (Set X) | IsNetwork X N})

/-- The least cardinality of a base of neighbourhoods of `x`. -/
noncomputable def characterAt (x : X) : Cardinal.{u} :=
  sInf ((fun B : Set (Set X) ↦ #B) '' {B : Set (Set X) | (𝓝 x).HasBasis (· ∈ B) id})

/-- The supremum of the characters of the points. -/
noncomputable def character : Cardinal.{u} :=
  ⨆ x : X, characterAt X x

variable {X}

theorem _root_.TopologicalSpace.IsTopologicalBasis.isNetwork {B : Set (Set X)}
    (hB : IsTopologicalBasis B) : IsNetwork X B := fun _ _ hU hx ↦
  hB.exists_subset_of_mem_open hx hU

theorem isNetwork_range_singleton : IsNetwork X (range fun x : X ↦ ({x} : Set X)) :=
  fun x _ _ hx ↦ ⟨{x}, mem_range_self x, rfl, singleton_subset_iff.2 hx⟩

theorem netWeight_le_of_isNetwork {N : Set (Set X)} (hN : IsNetwork X N) : netWeight X ≤ #N :=
  csInf_le' (mem_image_of_mem (fun N : Set (Set X) ↦ #N) hN)

variable (X)

theorem exists_isNetwork_mk_eq_netWeight : ∃ N : Set (Set X), IsNetwork X N ∧ #N = netWeight X :=
  csInf_mem (s := (fun N : Set (Set X) ↦ #N) '' {N : Set (Set X) | IsNetwork X N})
    ⟨_, mem_image_of_mem _ (isNetwork_range_singleton (X := X))⟩

theorem netWeight_le_mk : netWeight X ≤ #X :=
  (netWeight_le_of_isNetwork isNetwork_range_singleton).trans mk_range_le

theorem netWeight_le_weight : netWeight X ≤ weight X := by
  obtain ⟨B, hB, hcard⟩ := exists_isTopologicalBasis_mk_eq_weight X
  exact (netWeight_le_of_isNetwork hB.isNetwork).trans_eq hcard

theorem density_le_netWeight : density X ≤ netWeight X := by
  obtain ⟨N, hN, hcard⟩ := exists_isNetwork_mk_eq_netWeight X
  -- Choose a point in every nonempty member of a network.
  have hne : ∀ s : {s : Set X // s ∈ N ∧ s.Nonempty}, ∃ x, x ∈ s.val := fun s ↦ s.property.2
  choose f hf using hne
  have hdense : Dense (range f) := dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ ↦ by
    obtain ⟨s, hs, hxs, hsU⟩ := hN x U hU hx
    exact ⟨f ⟨s, hs, x, hxs⟩, hsU (hf ⟨s, hs, x, hxs⟩), mem_range_self _⟩
  exact (density_le_of_dense hdense).trans (mk_range_le.trans
    (hcard ▸ mk_le_mk_of_subset (s := {s | s ∈ N ∧ s.Nonempty}) fun _ h ↦ h.1))

/-- A T₀ space has at most `2 ^ netWeight` points. -/
theorem mk_le_two_power_netWeight [T0Space X] : #X ≤ 2 ^ netWeight X := by
  obtain ⟨N, hN, hcard⟩ := exists_isNetwork_mk_eq_netWeight X
  have hinj : Function.Injective fun x : X ↦ {s : N | x ∈ (s : Set X)} := by
    intro x y h
    refine (inseparable_iff_forall_isOpen.2 fun U hU ↦ ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩).eq
    · obtain ⟨s, hs, hxs, hsU⟩ := hN x U hU hx
      exact hsU ((Set.ext_iff.1 h ⟨s, hs⟩).1 hxs)
    · obtain ⟨s, hs, hys, hsU⟩ := hN y U hU hy
      exact hsU ((Set.ext_iff.1 h ⟨s, hs⟩).2 hys)
  exact (mk_le_of_injective hinj).trans_eq (by rw [mk_set, hcard])

theorem netWeight_le_of_surjective {Y : Type u} [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    (hs : Function.Surjective f) : netWeight Y ≤ netWeight X := by
  obtain ⟨N, hN, hcard⟩ := exists_isNetwork_mk_eq_netWeight X
  have himage : IsNetwork Y (image f '' N) := fun y U hU hy ↦ by
    obtain ⟨x, rfl⟩ := hs y
    obtain ⟨s, hsN, hxs, hsU⟩ := hN x _ (hU.preimage hf) hy
    exact ⟨f '' s, mem_image_of_mem _ hsN, mem_image_of_mem f hxs, image_subset_iff.2 hsU⟩
  exact (netWeight_le_of_isNetwork himage).trans (hcard ▸ mk_image_le)

/-! ### Compact Hausdorff spaces -/

/-- **Arhangel'skii**: the weight of a compact Hausdorff space is its network weight. -/
theorem weight_eq_netWeight [CompactSpace X] [T2Space X] : weight X = netWeight X := by
  refine le_antisymm ?_ (netWeight_le_weight X)
  rcases lt_or_ge (netWeight X) ℵ₀ with hfin | hinf
  · -- A finite dense set is closed, so the space is finite and discrete.
    obtain ⟨s, hs, hcard⟩ := exists_dense_mk_eq_density X
    have hsf : s.Finite :=
      mk_set_lt_aleph0_iff.1 (hcard ▸ (density_le_netWeight X).trans_lt hfin)
    have : Finite X := finite_univ_iff.1 (by
      rwa [← hs.closure_eq, hsf.isClosed.closure_eq])
    rw [weight_eq_mk_of_discreteTopology, ← density_eq_mk_of_discreteTopology]
    exact density_le_netWeight X
  obtain ⟨N, hN, hcard⟩ := exists_isNetwork_mk_eq_netWeight X
  -- For each pair of members of the network with disjoint neighbourhoods, choose a pair of them.
  let P := {p : N × N // ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ (p.1 : Set X) ⊆ U ∧
    (p.2 : Set X) ⊆ V ∧ Disjoint U V}
  have sep : ∀ p : P, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ (p.val.1 : Set X) ⊆ U ∧
      (p.val.2 : Set X) ⊆ V ∧ Disjoint U V := fun p ↦ p.property
  choose U V hU hV haU hbV hUV using sep
  set S : Set (Set X) := range U ∪ range V with hS
  have hSo : ∀ W ∈ S, IsOpen W := by
    rintro W (⟨p, rfl⟩ | ⟨p, rfl⟩)
    exacts [hU p, hV p]
  have hPcard : #P ≤ netWeight X :=
    (mk_subtype_le _).trans_eq (by rw [mk_prod, lift_id, hcard, mul_eq_self hinf])
  have hScard : #S ≤ netWeight X :=
    (mk_union_le _ _).trans (add_le_of_le hinf (mk_range_le.trans hPcard)
      (mk_range_le.trans hPcard))
  -- The chosen sets generate a Hausdorff topology, which therefore is the original one.
  have hT2 : @T2Space X (generateFrom S) := by
    refine @T2Space.mk X (generateFrom S) fun x y hxy ↦ ?_
    obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation hxy
    obtain ⟨a, ha, hxa, haA⟩ := hN x A hA hxA
    obtain ⟨b, hb, hyb, hbB⟩ := hN y B hB hyB
    let p : P := ⟨(⟨a, ha⟩, ⟨b, hb⟩), A, B, hA, hB, haA, hbB, hAB⟩
    exact ⟨U p, V p, isOpen_generateFrom_of_mem (Or.inl (mem_range_self p)),
      isOpen_generateFrom_of_mem (Or.inr (mem_range_self p)), haU p hxa, hbV p hyb, hUV p⟩
  have heq : ‹TopologicalSpace X› = generateFrom S := by
    refine le_antisymm (le_generateFrom hSo) fun W hW ↦ ?_
    have hid : @Continuous X X _ (generateFrom S) id := continuous_id_of_le (le_generateFrom hSo)
    have hc : IsCompact Wᶜ := hW.isClosed_compl.isCompact
    have hc' := @IsCompact.image X X _ (generateFrom S) _ _ hc hid
    rw [image_id] at hc'
    exact (@isClosed_compl_iff X (generateFrom S) W).1
      (@IsCompact.isClosed X (generateFrom S) hT2 _ hc')
  -- Finite intersections of the chosen sets form a base.
  have hB := isTopologicalBasis_of_subbasis heq
  refine (weight_le_of_isTopologicalBasis hB).trans (mk_image_le.trans ?_)
  have hsub : {f : Set (Set X) | f.Finite ∧ f ⊆ S} ⊆
      range fun F : Finset S ↦ (↑) '' (F : Set S) := by
    rintro f ⟨hf, hfS⟩
    have hpre : (((↑) : S → Set X) ⁻¹' f).Finite := hf.preimage Subtype.val_injective.injOn
    refine ⟨hpre.toFinset, ?_⟩
    simp only [hpre.coe_toFinset]
    exact image_preimage_eq_of_subset (by rwa [Subtype.range_coe])
  refine (mk_le_mk_of_subset hsub).trans (mk_range_le.trans ?_)
  rcases finite_or_infinite S with _ | _
  · exact (mk_lt_aleph0 (α := Finset S)).le.trans hinf
  · exact (mk_finset_of_infinite S).trans_le hScard

theorem weight_le_mk_of_compactSpace [CompactSpace X] [T2Space X] : weight X ≤ #X :=
  (weight_eq_netWeight X).trans_le (netWeight_le_mk X)

/-- A Hausdorff continuous image of a compact Hausdorff space has no larger weight. -/
theorem weight_le_of_surjective_of_compactSpace [CompactSpace X] [T2Space X] {Y : Type u}
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f)
    (hs : Function.Surjective f) : weight Y ≤ weight X := by
  have : CompactSpace Y := hs.compactSpace hf
  rw [weight_eq_netWeight, weight_eq_netWeight]
  exact netWeight_le_of_surjective X hf hs

/-! ### Character -/

variable {X}

theorem characterAt_le_of_hasBasis {x : X} {B : Set (Set X)} (hB : (𝓝 x).HasBasis (· ∈ B) id) :
    characterAt X x ≤ #B :=
  csInf_le' (mem_image_of_mem (fun B : Set (Set X) ↦ #B) hB)

theorem exists_hasBasis_mk_eq_characterAt (x : X) :
    ∃ B : Set (Set X), (𝓝 x).HasBasis (· ∈ B) id ∧ #B = characterAt X x :=
  csInf_mem (s := (fun B : Set (Set X) ↦ #B) '' {B : Set (Set X) | (𝓝 x).HasBasis (· ∈ B) id})
    ⟨_, mem_image_of_mem _ (show (𝓝 x).HasBasis (· ∈ (𝓝 x).sets) id from (𝓝 x).basis_sets)⟩

theorem characterAt_le_character (x : X) : characterAt X x ≤ character X :=
  le_ciSup bddAbove_of_small x

variable (X)

theorem character_le_weight : character X ≤ weight X := by
  obtain ⟨B, hB, hcard⟩ := exists_isTopologicalBasis_mk_eq_weight X
  refine ciSup_le' fun x ↦ ?_
  have h : (𝓝 x).HasBasis (· ∈ {U | U ∈ B ∧ x ∈ U}) id := hB.nhds_hasBasis
  exact (characterAt_le_of_hasBasis h).trans (hcard ▸ mk_le_mk_of_subset fun _ h ↦ h.1)

theorem weight_le_mk_mul_character : weight X ≤ #X * character X := by
  choose B hB hcard using exists_hasBasis_mk_eq_characterAt (X := X)
  -- The interiors of the members of local bases form a base.
  have hbasis : IsTopologicalBasis (⋃ x, interior '' B x) := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun U hU ↦ ?_) fun x U hx hU ↦ ?_
    · obtain ⟨y, V, -, rfl⟩ := mem_iUnion.1 hU
      exact isOpen_interior
    · obtain ⟨V, hV, hVU⟩ := (hB x).mem_iff.1 (hU.mem_nhds hx)
      exact ⟨interior V, mem_iUnion.2 ⟨x, mem_image_of_mem _ hV⟩,
        mem_interior_iff_mem_nhds.2 ((hB x).mem_of_mem hV), interior_subset.trans hVU⟩
  refine (weight_le_of_isTopologicalBasis hbasis).trans ((mk_iUnion_le _).trans ?_)
  refine mul_le_mul_right (ciSup_le' fun x ↦ ?_) _
  exact mk_image_le.trans ((hcard x).trans_le (characterAt_le_character x))

theorem character_le_aleph0_iff : character X ≤ ℵ₀ ↔ FirstCountableTopology X := by
  constructor
  · refine fun h ↦ ⟨fun x ↦ ?_⟩
    obtain ⟨B, hB, hcard⟩ := exists_hasBasis_mk_eq_characterAt x
    have : B.Countable :=
      le_aleph0_iff_set_countable.1 (hcard ▸ (characterAt_le_character x).trans h)
    exact (Filter.HasCountableBasis.mk hB this).isCountablyGenerated
  · refine fun _ ↦ ciSup_le' fun x ↦ ?_
    obtain ⟨s, hs⟩ := (𝓝 x).exists_antitone_basis
    have h : (𝓝 x).HasBasis (· ∈ range s) id :=
      hs.toHasBasis.to_hasBasis (fun n _ ↦ ⟨s n, mem_range_self n, Subset.rfl⟩) fun _ ⟨n, hn⟩ ↦
        ⟨n, trivial, hn.subset⟩
    exact (characterAt_le_of_hasBasis h).trans
      (le_aleph0_iff_set_countable.2 (countable_range s))

end TopologicalAlgebra
