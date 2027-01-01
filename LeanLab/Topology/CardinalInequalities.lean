/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import LeanLab.Topology.CardinalNetwork

/-!
# Cardinal inequalities

The Lindelöf number, spread, extent and tightness of a space, and the two classical bounds on the
size of a Hausdorff space.

## Main results

* `lindelofNumber X ≤ weight X`.
* `cellularity X ≤ spread X ≤ netWeight X`, `extent X ≤ spread X` and
  `extent X ≤ lindelofNumber X`.
* `tightness X ≤ character X` and `tightness X ≤ #X`.
* Pospíšil: `mk_le_two_power_two_power_density`, a Hausdorff space has at most `2 ^ 2 ^ density X`
  points.
* Arhangel'skii: `mk_le_two_power_lindelofNumber_mul_character`, a Hausdorff space has at most
  `2 ^ (L * χ)` points. Hence a first countable compact (or Lindelöf) Hausdorff space has at most
  continuum many points.
-/

open Set Topology TopologicalSpace Cardinal

namespace LeanLab

universe u

variable (X : Type u) [TopologicalSpace X]

/-! ### Definitions -/

/-- Every open cover has a subcover of cardinality at most `κ`. -/
def HasLindelofDegree (κ : Cardinal.{u}) : Prop :=
  ∀ C : Set (Set X), (∀ U ∈ C, IsOpen U) → ⋃₀ C = Set.univ →
    ∃ D ⊆ C, #D ≤ κ ∧ ⋃₀ D = Set.univ

/-- The least `κ` such that every open cover has a subcover of cardinality at most `κ`. -/
noncomputable def lindelofNumber : Cardinal.{u} :=
  sInf {κ | HasLindelofDegree X κ}

/-- The supremum of the cardinalities of the discrete subspaces. -/
noncomputable def spread : Cardinal.{u} :=
  sSup ((fun s : Set X ↦ #s) '' {s : Set X | DiscreteTopology s})

/-- The supremum of the cardinalities of the closed discrete subspaces. -/
noncomputable def extent : Cardinal.{u} :=
  sSup ((fun s : Set X ↦ #s) '' {s : Set X | IsClosed s ∧ DiscreteTopology s})

/-- Each point of the closure of a set is in the closure of a subset of cardinality at most `κ`. -/
def HasTightness (κ : Cardinal.{u}) : Prop :=
  ∀ (s : Set X), ∀ x ∈ closure s, ∃ t ⊆ s, #t ≤ κ ∧ x ∈ closure t

/-- The least `κ` such that the space has tightness `κ`. -/
noncomputable def tightness : Cardinal.{u} :=
  sInf {κ | HasTightness X κ}

variable {X}

/-! ### Lindelöf number -/

variable (X) in
theorem hasLindelofDegree_lindelofNumber : HasLindelofDegree X (lindelofNumber X) :=
  csInf_mem (s := {κ | HasLindelofDegree X κ})
    ⟨#(Set X), fun C _ hC ↦ ⟨C, Subset.rfl, mk_set_le C, hC⟩⟩

theorem HasLindelofDegree.mono {κ μ : Cardinal.{u}} (h : HasLindelofDegree X κ) (hle : κ ≤ μ) :
    HasLindelofDegree X μ := fun C hC hcov ↦
  let ⟨D, hD, hcard, hDcov⟩ := h C hC hcov
  ⟨D, hD, hcard.trans hle, hDcov⟩

/-- A closed set inherits the Lindelöf degree. -/
theorem HasLindelofDegree.exists_subcover_of_isClosed {κ : Cardinal.{u}}
    (h : HasLindelofDegree X κ) {F : Set X} (hF : IsClosed F) {C : Set (Set X)}
    (hC : ∀ U ∈ C, IsOpen U) (hcov : F ⊆ ⋃₀ C) : ∃ D ⊆ C, #D ≤ κ ∧ F ⊆ ⋃₀ D := by
  obtain ⟨D, hD, hcard, hDcov⟩ := h (insert Fᶜ C)
    (forall_mem_insert.2 ⟨hF.isOpen_compl, hC⟩) (by
      refine eq_univ_of_forall fun x ↦ ?_
      by_cases hx : x ∈ F
      · exact sUnion_mono (subset_insert _ _) (hcov hx)
      · exact ⟨Fᶜ, mem_insert _ _, hx⟩)
  refine ⟨D ∩ C, inter_subset_right, (mk_le_mk_of_subset inter_subset_left).trans hcard,
    fun x hx ↦ ?_⟩
  obtain ⟨U, hUD, hxU⟩ := hDcov.symm.subset (mem_univ x)
  refine ⟨U, ⟨hUD, ?_⟩, hxU⟩
  rcases hD hUD with rfl | hUC
  exacts [absurd hx hxU, hUC]

theorem lindelofNumber_le_weight : lindelofNumber X ≤ weight X := by
  refine csInf_le' fun C hC hcov ↦ ?_
  obtain ⟨B, hB, hcard⟩ := exists_isTopologicalBasis_mk_eq_weight X
  -- For each basic open set inside a member of the cover, keep one such member.
  have hex : ∀ V : {V : Set X // V ∈ B ∧ ∃ U ∈ C, V ⊆ U}, ∃ U ∈ C, V.val ⊆ U :=
    fun V ↦ V.property.2
  choose f hfC hf using hex
  refine ⟨range f, range_subset_iff.2 hfC, mk_range_le.trans (hcard ▸ ?_),
    eq_univ_of_forall fun x ↦ ?_⟩
  · exact mk_le_mk_of_subset (s := {V | V ∈ B ∧ ∃ U ∈ C, V ⊆ U}) fun _ h ↦ h.1
  obtain ⟨U, hU, hxU⟩ := hcov.symm.subset (mem_univ x)
  obtain ⟨V, hV, hxV, hVU⟩ := hB.exists_subset_of_mem_open hxU (hC U hU)
  exact ⟨f ⟨V, hV, U, hU, hVU⟩, mem_range_self _, hf _ hxV⟩

/-! ### Spread and extent -/

theorem mk_le_spread {s : Set X} (hs : DiscreteTopology s) : #s ≤ spread X :=
  le_csSup bddAbove_of_small (mem_image_of_mem (fun s : Set X ↦ #s) hs)

theorem cellularity_le_spread : cellularity X ≤ spread X := by
  refine csSup_le' ?_
  rintro _ ⟨C, ⟨hdisj, hC⟩, rfl⟩
  -- A choice of one point in each member of the family is a discrete set.
  have hne : ∀ U : C, ∃ x, x ∈ (U : Set X) := fun U ↦ (hC U U.property).2
  choose f hf using hne
  have huniq : ∀ U V : C, f U ∈ (V : Set X) → U = V := fun U V h ↦ Subtype.ext <|
    hdisj.elim U.property V.property fun hd ↦ disjoint_left.1 hd (hf U) h
  have hdisc : DiscreteTopology (range f) := by
    refine discreteTopology_iff_isOpen_singleton.2 fun ⟨_, U, rfl⟩ ↦ ?_
    refine isOpen_induced_iff.2 ⟨U, (hC U U.property).1, ?_⟩
    ext ⟨_, V, rfl⟩
    exact ⟨fun h ↦ Subtype.ext (congrArg f (huniq V U h)),
      fun h ↦ by
      change f V ∈ (U : Set X)
      rw [show f V = f U from congrArg Subtype.val h]
      exact hf U⟩
  refine (mk_range_eq f fun U V h ↦ huniq U V ?_).symm.le.trans (mk_le_spread hdisc)
  exact h ▸ hf V

theorem spread_le_netWeight : spread X ≤ netWeight X := by
  refine csSup_le' ?_
  rintro _ ⟨s, hs, rfl⟩
  have : DiscreteTopology s := hs
  obtain ⟨N, hN, hcard⟩ := exists_isNetwork_mk_eq_netWeight X
  -- Each point of a discrete set has a member of the network meeting the set only there.
  have hsep : ∀ x : s, ∃ n : N, (x : X) ∈ (n : Set X) ∧ ∀ y : s, (y : X) ∈ (n : Set X) → y = x := by
    intro x
    obtain ⟨U, hU, hUx⟩ := isOpen_induced_iff.1 (isOpen_discrete ({x} : Set s))
    have hxU : (x : X) ∈ U := hUx.symm.subset rfl
    obtain ⟨n, hn, hxn, hnU⟩ := hN x U hU hxU
    exact ⟨⟨n, hn⟩, hxn, fun y hy ↦ hUx.subset (hnU hy)⟩
  choose f hf huniq using hsep
  exact hcard ▸ mk_le_of_injective (f := f) fun x y h ↦ huniq y x (h ▸ hf x)

theorem extent_le_spread : extent X ≤ spread X := by
  refine csSup_le' ?_
  rintro _ ⟨s, ⟨_, hs⟩, rfl⟩
  exact mk_le_spread hs

theorem extent_le_lindelofNumber : extent X ≤ lindelofNumber X := by
  refine csSup_le' ?_
  rintro _ ⟨s, ⟨hsc, hs⟩, rfl⟩
  have : DiscreteTopology s := hs
  -- Cover the set by open sets meeting it in one point each.
  have hsep : ∀ x : s, ∃ U : Set X, IsOpen U ∧ (x : X) ∈ U ∧ ∀ y : s, (y : X) ∈ U → y = x := by
    intro x
    obtain ⟨U, hU, hUx⟩ := isOpen_induced_iff.1 (isOpen_discrete ({x} : Set s))
    exact ⟨U, hU, hUx.symm.subset rfl, fun y hy ↦ hUx.subset hy⟩
  choose U hU hxU huniq using hsep
  obtain ⟨D, hD, hcard, hcov⟩ := (hasLindelofDegree_lindelofNumber X).exists_subcover_of_isClosed
    hsc (C := range U) (forall_mem_range.2 hU) fun x hx ↦
      ⟨U ⟨x, hx⟩, mem_range_self _, hxU _⟩
  have hmem : ∀ x : s, ∃ V : D, (x : X) ∈ (V : Set X) := fun x ↦ by
    obtain ⟨V, hV, hxV⟩ := hcov x.property
    exact ⟨⟨V, hV⟩, hxV⟩
  choose g hg using hmem
  refine (mk_le_of_injective (f := g) fun x y h ↦ ?_).trans hcard
  obtain ⟨z, hz⟩ := hD (g x).property
  have hx : x = z := huniq z x (hz ▸ hg x)
  have hy : y = z := huniq z y (hz ▸ h ▸ hg y)
  rw [hx, hy]

/-! ### Tightness -/

variable (X) in
theorem hasTightness_tightness : HasTightness X (tightness X) :=
  csInf_mem (s := {κ | HasTightness X κ})
    ⟨#X, fun s _ hx ↦ ⟨s, Subset.rfl, mk_set_le s, hx⟩⟩

theorem tightness_le_mk : tightness X ≤ #X :=
  csInf_le' fun s _ hx ↦ ⟨s, Subset.rfl, mk_set_le s, hx⟩

/-- Neighbourhood bases of cardinality at most `κ` at all points bound the tightness. -/
theorem hasTightness_of_hasBasis {κ : Cardinal.{u}} {B : X → Set (Set X)}
    (hB : ∀ x, (𝓝 x).HasBasis (· ∈ B x) id) (hcard : ∀ x, #(B x) ≤ κ) : HasTightness X κ := by
  intro s x hx
  have hne : ∀ V : B x, ∃ y, y ∈ (V : Set X) ∩ s := fun V ↦ by
    obtain ⟨y, hys, hyV⟩ := (mem_closure_iff_nhds_basis (hB x)).1 hx V V.property
    exact ⟨y, hyV, hys⟩
  choose f hf using hne
  exact ⟨range f, range_subset_iff.2 fun V ↦ (hf V).2, mk_range_le.trans (hcard x),
    (mem_closure_iff_nhds_basis (hB x)).2 fun V hV ↦
      ⟨f ⟨V, hV⟩, mem_range_self _, (hf ⟨V, hV⟩).1⟩⟩

variable (X) in
/-- At every point there is a neighbourhood base of cardinality at most `character X`. -/
theorem exists_hasBasis_mk_le_character (x : X) :
    ∃ B : Set (Set X), (𝓝 x).HasBasis (· ∈ B) id ∧ #B ≤ character X := by
  obtain ⟨B, hB, hcard⟩ : ∃ B : Set (Set X), (𝓝 x).HasBasis (· ∈ B) id ∧ #B = characterAt X x :=
    csInf_mem (s := (fun B : Set (Set X) ↦ #B) '' {B : Set (Set X) | (𝓝 x).HasBasis (· ∈ B) id})
      ⟨_, mem_image_of_mem _ (show (𝓝 x).HasBasis (· ∈ (𝓝 x).sets) id from (𝓝 x).basis_sets)⟩
  exact ⟨B, hB, hcard.le.trans (le_ciSup bddAbove_of_small x)⟩

theorem tightness_le_character : tightness X ≤ character X := by
  choose B hB hcard using exists_hasBasis_mk_le_character X
  exact csInf_le' (hasTightness_of_hasBasis hB hcard)

/-! ### Pospíšil's bound -/

/-- **Pospíšil**: a Hausdorff space has at most `2 ^ 2 ^ density` points. -/
theorem mk_le_two_power_two_power_density [T2Space X] : #X ≤ 2 ^ (2 ^ density X : Cardinal.{u})
  := by
  obtain ⟨s, hs, hcard⟩ := exists_dense_mk_eq_density X
  -- A point is determined by the traces of its neighbourhoods on the dense set.
  have hinj : Function.Injective fun x : X ↦ {t : Set s | t ∈ Filter.comap Subtype.val (𝓝 x)} := by
    intro x y h
    by_contra hxy
    have hne : (Filter.comap ((↑) : s → X) (𝓝 x)).NeBot :=
      mem_closure_iff_comap_neBot.1 (hs x)
    have heq : Filter.comap ((↑) : s → X) (𝓝 x) = Filter.comap (↑) (𝓝 y) :=
      Filter.ext fun t ↦ Set.ext_iff.1 h t
    have hdisj : Disjoint (Filter.comap ((↑) : s → X) (𝓝 x)) (Filter.comap (↑) (𝓝 y)) :=
      Filter.disjoint_comap (disjoint_nhds_nhds.2 hxy)
    rw [← heq, disjoint_self] at hdisj
    exact hne.ne hdisj
  exact (mk_le_of_injective hinj).trans_eq (by rw [mk_set, mk_set, hcard])

/-! ### Arhangel'skii's inequality -/

section Arhangelskii

variable {κ : Cardinal.{u}}

private theorem two_power_power (hκ : ℵ₀ ≤ κ) : (2 ^ κ : Cardinal.{u}) ^ κ = 2 ^ κ := by
  rw [← power_mul, mul_eq_self hκ]

private theorem le_two_power (hκ : ℵ₀ ≤ κ) : ℵ₀ ≤ (2 ^ κ : Cardinal.{u}) :=
  hκ.trans (cantor κ).le

/-- The closure of a set of size at most `κ` has size at most `2 ^ κ`, in a Hausdorff space with
neighbourhood bases of size at most `κ`. -/
private theorem mk_closure_le [T2Space X] (hκ : ℵ₀ ≤ κ) {B : X → Set (Set X)}
    (hB : ∀ x, (𝓝 x).HasBasis (· ∈ B x) id) (hcard : ∀ x, #(B x) ≤ κ) {A : Set X}
    (hA : #A ≤ 2 ^ κ) : #(closure A) ≤ 2 ^ κ := by
  -- Each point of the closure is in the closure of a subset of `A` of size at most `κ`.
  have hpick : ∀ x ∈ closure A, ∃ t ⊆ A, #t ≤ κ ∧ ∀ b ∈ B x, x ∈ closure (b ∩ t) := by
    intro x hx
    have hne : ∀ b : B x, ∃ z, z ∈ (b : Set X) ∩ A := fun b ↦ by
      obtain ⟨z, hzA, hzb⟩ := (mem_closure_iff_nhds_basis (hB x)).1 hx b b.property
      exact ⟨z, hzb, hzA⟩
    choose f hf using hne
    refine ⟨range f, range_subset_iff.2 fun b ↦ (hf b).2, mk_range_le.trans (hcard x),
      fun b hb ↦ (mem_closure_iff_nhds_basis (hB x)).2 fun c hc ↦ ?_⟩
    obtain ⟨d, hd, hdsub⟩ := (hB x).mem_iff.1
      (Filter.inter_mem ((hB x).mem_of_mem hb) ((hB x).mem_of_mem hc))
    have hz := (hf ⟨d, hd⟩).1
    exact ⟨f ⟨d, hd⟩, ⟨(hdsub hz).1, mem_range_self _⟩, (hdsub hz).2⟩
  choose! t htA htc htcl using hpick
  -- That point is then determined by the traces of its basic neighbourhoods on this subset.
  let T : X → Set (Set X) := fun x ↦ (· ∩ t x) '' B x
  let S : Set (Set X) := {s | s ⊆ A ∧ #s ≤ κ}
  have hinj : InjOn T (closure A) := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
    obtain ⟨b, hb, hbU⟩ := (hB x).mem_iff.1 (hU.mem_nhds hxU)
    obtain ⟨c, hc, hcb⟩ : b ∩ t x ∈ T y := hxy ▸ mem_image_of_mem _ hb
    obtain ⟨z, hzV, hz⟩ := mem_closure_iff.1 (htcl y hy c hc) V hV hyV
    have hzb : z ∈ b ∩ t x := hcb ▸ hz
    exact disjoint_left.1 hUV (hbU hzb.1) hzV
  have bound : ∀ {α : Type u} (s : Set α), #s ≤ 2 ^ κ →
      #{r : Set α | r ⊆ s ∧ #r ≤ κ} ≤ 2 ^ κ := fun s hs ↦
    (mk_bounded_subset_le s κ).trans
      ((power_le_power_right (max_le hs (le_two_power hκ))).trans_eq (two_power_power hκ))
  have hmaps : ∀ x ∈ closure A, T x ∈ {r : Set (Set X) | r ⊆ S ∧ #r ≤ κ} := fun x hx ↦ by
    refine ⟨?_, mk_image_le.trans (hcard x)⟩
    rintro _ ⟨b, _, rfl⟩
    exact ⟨inter_subset_right.trans (htA x hx),
      (mk_le_mk_of_subset inter_subset_right).trans (htc x hx)⟩
  refine (mk_le_of_injective (f := fun x : closure A ↦
    (⟨T x, hmaps x x.property⟩ : {r : Set (Set X) | r ⊆ S ∧ #r ≤ κ}))
    fun x y h ↦ ?_).trans (bound S (bound A hA))
  exact Subtype.ext (hinj x.property y.property (congrArg Subtype.val h))

/-- **Arhangel'skii**, with explicit bounds: a Hausdorff space of Lindelöf degree `κ` with
neighbourhood bases of size at most `κ` has at most `2 ^ κ` points. -/
theorem mk_le_two_power_of_hasLindelofDegree [T2Space X] (hκ : ℵ₀ ≤ κ)
    (hL : HasLindelofDegree X κ) (hχ : ∀ x : X, ∃ B : Set (Set X),
      (𝓝 x).HasBasis (· ∈ B) id ∧ #B ≤ κ) : #X ≤ 2 ^ κ := by
  rcases isEmpty_or_nonempty X with _ | _
  · simp
  -- Use bases of open sets.
  have hopen : ∀ x : X, ∃ B : Set (Set X), (𝓝 x).HasBasis (· ∈ B) id ∧ #B ≤ κ ∧
      ∀ b ∈ B, IsOpen b ∧ x ∈ b := fun x ↦ by
    obtain ⟨B, hB, hcard⟩ := hχ x
    refine ⟨interior '' B, ⟨fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩, mk_image_le.trans hcard, ?_⟩
    · obtain ⟨b, hb, hbs⟩ := hB.mem_iff.1 hs
      exact ⟨_, mem_image_of_mem _ hb, interior_subset.trans hbs⟩
    · rintro ⟨_, ⟨b, hb, rfl⟩, hs⟩
      exact Filter.mem_of_superset (interior_mem_nhds.2 (hB.mem_of_mem hb)) hs
    · rintro _ ⟨b, hb, rfl⟩
      exact ⟨isOpen_interior, mem_interior_iff_mem_nhds.2 (hB.mem_of_mem hb)⟩
  choose B hB hcard hBo using hopen
  have htight : HasTightness X κ := hasTightness_of_hasBasis hB hcard
  have bound : ∀ {α : Type u} (s : Set α), #s ≤ 2 ^ κ →
      #{r : Set α | r ⊆ s ∧ #r ≤ κ} ≤ 2 ^ κ := fun s hs ↦
    (mk_bounded_subset_le s κ).trans
      ((power_le_power_right (max_le hs (le_two_power hκ))).trans_eq (two_power_power hκ))
  have hκ2 : κ ≤ 2 ^ κ := (cantor κ).le
  -- The closing-off step: for each small family of basic sets around points of `A` which does not
  -- cover the space, add a point outside it, then close.
  let 𝒰 : Set X → Set (Set (Set X)) := fun A ↦
    {C | (C ⊆ ⋃ x ∈ A, B x ∧ #C ≤ κ) ∧ ∃ y, y ∉ ⋃₀ C}
  have hout : ∀ C : Set (Set X), (∃ y, y ∉ ⋃₀ C) → ∃ y, y ∉ ⋃₀ C := fun _ h ↦ h
  choose! p hp using hout
  let G : Set X → Set X := fun A ↦ closure (A ∪ p '' 𝒰 A)
  have hG : ∀ A : Set X, #A ≤ 2 ^ κ → #(G A) ≤ 2 ^ κ := fun A hA ↦ by
    refine mk_closure_le hκ hB hcard ((mk_union_le _ _).trans
      (add_le_of_le (le_two_power hκ) hA (mk_image_le.trans ?_)))
    have hU : #(⋃ x ∈ A, B x) ≤ 2 ^ κ :=
      (mk_biUnion_le _ _).trans ((mul_le_mul' hA (ciSup_le' fun x : A ↦
        (hcard x.val).trans hκ2)).trans_eq
        (mul_eq_self (le_two_power hκ)))
    exact (mk_le_mk_of_subset (show 𝒰 A ⊆ {C | C ⊆ ⋃ x ∈ A, B x ∧ #C ≤ κ} from
      fun _ h ↦ h.1)).trans (bound _ hU)
  -- Iterate it along the successor cardinal of `κ`.
  let ι := (Order.succ κ).ord.ToType
  have hι : #ι = Order.succ κ := mk_ord_toType _
  have hIio : ∀ i : ι, #(Iio i) ≤ κ := fun i ↦
    Order.lt_succ_iff.1 ((mk_Iio_lt i (by simp [ι])).trans_eq hι)
  have hκι : κ < #ι := hι ▸ Order.lt_succ κ
  have hbdd : ∀ s : Set ι, #s ≤ κ → ∃ j, ∀ i ∈ s, i < j := fun s hs ↦ by
    by_contra! h
    have hcov : (Set.univ : Set ι) ⊆ ⋃ i ∈ s, insert i (Iio i) := fun j _ ↦ by
      obtain ⟨i, hi, hji⟩ := h j
      exact mem_biUnion hi (hji.eq_or_lt.imp id id)
    have : #ι ≤ κ := mk_univ.symm.le.trans <| (mk_le_mk_of_subset hcov).trans <|
      (mk_biUnion_le _ _).trans <| (mul_le_mul' hs (ciSup_le' fun i ↦ mk_insert_le.trans
        (add_le_of_le hκ (hIio _) (one_le_aleph0.trans hκ)))).trans_eq (mul_eq_self hκ)
    exact this.not_gt hκι
  let F : ι → Set X := wellFounded_lt.fix fun i F ↦ G (⋃ (j) (h : j < i), F j h)
  have hF : ∀ i, F i = G (⋃ j < i, F j) := fun i ↦ wellFounded_lt.fix_eq _ i
  have hFcard : ∀ i, #(F i) ≤ 2 ^ κ := fun i ↦ by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [hF]
      refine hG _ ?_
      change #(⋃ j ∈ Iio i, F j) ≤ 2 ^ κ
      exact (mk_biUnion_le _ _).trans ((mul_le_mul' ((hIio i).trans hκ2)
        (ciSup_le' fun j : Iio i ↦ ih j.val j.property)).trans_eq (mul_eq_self (le_two_power hκ)))
  have hmono : ∀ {i j}, i < j → F i ⊆ F j := fun {i j} h x hx ↦ by
    rw [hF j]
    exact subset_closure (Or.inl (mem_iUnion₂.2 ⟨i, h, hx⟩))
  -- A small subset of the union of the stages lies in one stage.
  have hstage : ∀ s ⊆ ⋃ i, F i, #s ≤ κ → ∃ j, s ⊆ ⋃ i < j, F i := fun s hs hsc ↦ by
    have hmem : ∀ x : s, ∃ i, (x : X) ∈ F i := fun x ↦ mem_iUnion.1 (hs x.property)
    choose g hg using hmem
    obtain ⟨j, hj⟩ := hbdd (range g) (mk_range_le.trans hsc)
    exact ⟨j, fun x hx ↦ mem_iUnion₂.2 ⟨_, hj _ (mem_range_self ⟨x, hx⟩), hg ⟨x, hx⟩⟩⟩
  have hclosed : IsClosed (⋃ i, F i) := isClosed_of_closure_subset fun x hx ↦ by
    obtain ⟨s, hs, hsc, hxs⟩ := htight _ x hx
    obtain ⟨j, hj⟩ := hstage s hs hsc
    refine mem_iUnion.2 ⟨j, ?_⟩
    rw [hF]
    exact closure_mono (hj.trans subset_union_left) hxs
  -- The union of the stages is the whole space.
  have huniv : (⋃ i, F i) = Set.univ := by
    refine eq_univ_of_forall fun y ↦ by_contra fun hy ↦ ?_
    have hsep : ∀ x ∈ ⋃ i, F i, ∃ b ∈ B x, y ∉ b := fun x hx ↦ by
      have hne : x ≠ y := fun h ↦ hy (h ▸ hx)
      exact (hB x).mem_iff.1 (isOpen_compl_singleton.mem_nhds hne) |>.imp
        fun b h ↦ ⟨h.1, fun hyb ↦ h.2 hyb rfl⟩
    choose! b hbB hby using hsep
    obtain ⟨D, hD, hDc, hDcov⟩ := hL.exists_subcover_of_isClosed hclosed (C := b '' ⋃ i, F i)
      (forall_mem_image.2 fun x hx ↦ (hBo x _ (hbB x hx)).1)
      fun x hx ↦ ⟨b x, mem_image_of_mem _ hx, (hBo x _ (hbB x hx)).2⟩
    -- The points whose basic sets are in the subcover all lie in one stage.
    have hpre : ∀ U : D, ∃ x ∈ ⋃ i, F i, b x = U := fun U ↦ hD U.property
    choose g hg hgU using hpre
    obtain ⟨j, hj⟩ := hstage (range g) (range_subset_iff.2 hg) (mk_range_le.trans hDc)
    have hyD : y ∉ ⋃₀ D := by
      rintro ⟨U, hU, hyU⟩
      exact hby _ (hg ⟨U, hU⟩) (by rwa [hgU])
    have hDU : D ∈ 𝒰 (⋃ i < j, F i) := by
      refine ⟨⟨fun U hU ↦ ?_, hDc⟩, y, hyD⟩
      refine mem_biUnion (hj (mem_range_self ⟨U, hU⟩)) ?_
      exact (hgU ⟨U, hU⟩).subst (motive := (· ∈ B (g ⟨U, hU⟩))) (hbB _ (hg ⟨U, hU⟩))
    have hpF : p D ∈ F j := by
      rw [hF]
      exact subset_closure (Or.inr (mem_image_of_mem _ hDU))
    exact hp D ⟨y, hyD⟩ (hDcov (mem_iUnion.2 ⟨j, hpF⟩))
  refine mk_univ.symm.le.trans (huniv ▸ (mk_iUnion_le _).trans ?_)
  exact (mul_le_mul' (hι.le.trans (Order.succ_le_of_lt (cantor κ)))
    (ciSup_le' hFcard)).trans_eq (mul_eq_self (le_two_power hκ))

end Arhangelskii

/-- **Arhangel'skii's inequality**: a Hausdorff space has at most `2 ^ (L * χ)` points, where `L`
is the Lindelöf number and `χ` the character, both taken to be at least `ℵ₀`. -/
theorem mk_le_two_power_lindelofNumber_mul_character [T2Space X] :
    #X ≤ 2 ^ (max ℵ₀ (lindelofNumber X) * max ℵ₀ (character X)) := by
  have h₁ : max ℵ₀ (lindelofNumber X) ≤
      max ℵ₀ (lindelofNumber X) * max ℵ₀ (character X) :=
    le_mul_right (aleph0_pos.trans_le (le_max_left _ _)).ne'
  have h₂ : max ℵ₀ (character X) ≤
      max ℵ₀ (lindelofNumber X) * max ℵ₀ (character X) :=
    le_mul_left (aleph0_pos.trans_le (le_max_left _ _)).ne'
  refine mk_le_two_power_of_hasLindelofDegree ((le_max_left _ _).trans h₁)
    ((hasLindelofDegree_lindelofNumber X).mono ((le_max_right _ _).trans h₁)) fun x ↦ ?_
  obtain ⟨B, hB, hcard⟩ := exists_hasBasis_mk_le_character X x
  exact ⟨B, hB, hcard.trans ((le_max_right _ _).trans h₂)⟩

/-- A first countable Lindelöf Hausdorff space, in particular a first countable compact one, has at
most continuum many points. -/
theorem mk_le_continuum [T2Space X] [LindelofSpace X] [FirstCountableTopology X] :
    #X ≤ 𝔠 := by
  rw [← two_power_aleph0]
  refine mk_le_two_power_of_hasLindelofDegree le_rfl (fun C hC hcov ↦ ?_) fun x ↦ ?_
  · obtain ⟨D, hD, hDc, hDcov⟩ := isLindelof_univ.elim_countable_subcover_image
      (b := C) (c := id) hC (by simp [← sUnion_eq_biUnion, hcov])
    exact ⟨D, hD, le_aleph0_iff_set_countable.2 hDc,
      univ_subset_iff.1 (by rwa [sUnion_eq_biUnion])⟩
  · obtain ⟨f, hf⟩ := (𝓝 x).exists_antitone_basis
    refine ⟨range f, ⟨fun s ↦ ?_⟩, le_aleph0_iff_set_countable.2 (countable_range f)⟩
    rw [hf.toHasBasis.mem_iff, exists_range_iff]
    simp

end LeanLab
