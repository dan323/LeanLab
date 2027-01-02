/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import LeanLab.Topology.CardinalFunctions

/-!
# Connectedness and density of order topologies

## Main results

* `preconnectedSpace_iff_denselyOrdered_and_isLUB`: an order topology is preconnected exactly when
  the order is dense and every nonempty set bounded above has a least upper bound.
* `dense_iff_isWeaklyOrderDense`: a set is dense exactly when it meets every nonempty open interval
  and contains the isolated end points.
* `density_le_iff_exists_isWeaklyOrderDense`, `separableSpace_iff_exists_isWeaklyOrderDense`: hence
  the density, and separability, can be read from the order.
-/

open Set Topology TopologicalSpace Cardinal

namespace LeanLab

universe u

variable {X : Type u} [LinearOrder X] [TopologicalSpace X] [OrderTopology X]

/-! ### Connectedness -/

/-- In a preconnected order topology every nonempty set bounded above has a least upper bound. -/
theorem exists_isLUB_of_preconnectedSpace [PreconnectedSpace X] {s : Set X} (hne : s.Nonempty)
    (hbdd : BddAbove s) : ∃ c, IsLUB s c := by
  by_contra! h
  -- Without a least one, the set of upper bounds is clopen.
  have hopen : IsOpen (upperBounds s) := isOpen_iff_mem_nhds.2 fun u hu ↦ by
    obtain ⟨v, hv, hvu⟩ : ∃ v ∈ upperBounds s, v < u := by
      by_contra! hc
      exact h u ⟨hu, hc⟩
    exact Filter.mem_of_superset (Ioi_mem_nhds hvu) fun w hw a ha ↦ (hv ha).trans (le_of_lt hw)
  have hclosed : IsClosed (upperBounds s) := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx ↦ ?_)
    obtain ⟨a, ha, hxa⟩ : ∃ a ∈ s, x < a := by
      simpa [upperBounds] using hx
    exact Filter.mem_of_superset (Iio_mem_nhds hxa) fun y hy hyu ↦ (hyu ha).not_gt hy
  rcases isClopen_iff.1 ⟨hclosed, hopen⟩ with he | he
  · exact hbdd.ne_empty he
  · obtain ⟨a, ha⟩ := hne
    exact h a ⟨he ▸ mem_univ a, fun u hu ↦ hu ha⟩

private theorem mem_of_isClopen_of_lt [DenselyOrdered X]
    (hlub : ∀ s : Set X, s.Nonempty → BddAbove s → ∃ c, IsLUB s c) {U : Set X} (hU : IsClopen U)
    {a b : X} (ha : a ∈ U) (hab : a < b) : b ∈ U := by
  by_contra hb
  let s : Set X := {x | x ∈ Icc a b ∧ Icc a x ⊆ U}
  have has : a ∈ s := ⟨left_mem_Icc.2 hab.le, by simpa using ha⟩
  obtain ⟨c, hc⟩ := hlub s ⟨a, has⟩ ⟨b, fun x hx ↦ hx.1.2⟩
  have hac : a ≤ c := hc.1 has
  have hcb : c ≤ b := hc.2 fun x hx ↦ hx.1.2
  have hbelow : ∀ x, a ≤ x → x < c → x ∈ U := fun x hax hxc ↦ by
    obtain ⟨y, hy, hxy⟩ := (lt_isLUB_iff hc).1 hxc
    exact hy.2 ⟨hax, hxy.le⟩
  have hcU : c ∈ U := by
    by_contra hcU
    have hac' : a < c := hac.lt_of_ne fun h ↦ hcU (h ▸ ha)
    obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds
      (hU.isClosed.isOpen_compl.mem_nhds hcU) ⟨a, hac'⟩
    obtain ⟨x, hx, hlx⟩ := (lt_isLUB_iff hc).1 hl
    exact hsub ⟨hlx, hc.1 hx⟩ (hx.2 (right_mem_Icc.2 hx.1.1))
  have hcb' : c < b := hcb.lt_of_ne fun h ↦ hb (h ▸ hcU)
  obtain ⟨v, hv, hsub⟩ := exists_Ico_subset_of_mem_nhds (hU.isOpen.mem_nhds hcU) ⟨b, hcb'⟩
  obtain ⟨d, hcd, hd⟩ := exists_between (lt_min hv hcb')
  have hds : d ∈ s := by
    refine ⟨⟨hac.trans hcd.le, hd.le.trans (min_le_right _ _)⟩, fun x hx ↦ ?_⟩
    rcases lt_or_ge x c with h | h
    · exact hbelow x hx.1 h
    · exact hsub ⟨h, hx.2.trans_lt (hd.trans_le (min_le_left _ _))⟩
  exact (hc.1 hds).not_gt hcd

/-- A dense order with least upper bounds has a preconnected order topology. -/
theorem preconnectedSpace_of_denselyOrdered [DenselyOrdered X]
    (hlub : ∀ s : Set X, s.Nonempty → BddAbove s → ∃ c, IsLUB s c) : PreconnectedSpace X := by
  refine preconnectedSpace_iff_clopen.2 fun U hU ↦ ?_
  rcases U.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · exact Or.inl h
  refine Or.inr (eq_univ_of_forall fun b ↦ ?_)
  rcases lt_trichotomy a b with h | rfl | h
  · exact mem_of_isClopen_of_lt hlub hU ha h
  · exact ha
  · by_contra hb
    exact mem_of_isClopen_of_lt hlub hU.compl hb h ha

/-- An order topology is preconnected exactly when the order is dense and complete. -/
theorem preconnectedSpace_iff_denselyOrdered_and_isLUB :
    PreconnectedSpace X ↔
      DenselyOrdered X ∧ ∀ s : Set X, s.Nonempty → BddAbove s → ∃ c, IsLUB s c :=
  ⟨fun _ ↦ ⟨denselyOrdered_of_preconnectedSpace, fun _ ↦ exists_isLUB_of_preconnectedSpace⟩,
    fun ⟨_, h⟩ ↦ preconnectedSpace_of_denselyOrdered h⟩

/-! ### Density -/

/-- A set which meets every nonempty open interval. -/
def IsWeaklyOrderDense (D : Set X) : Prop :=
  ∀ a b : X, (Ioo a b).Nonempty → (Ioo a b ∩ D).Nonempty

theorem _root_.Dense.isWeaklyOrderDense {D : Set X} (hD : Dense D) : IsWeaklyOrderDense D :=
  fun _ _ h ↦ hD.inter_open_nonempty _ isOpen_Ioo h

/-- A set is dense exactly when it is weakly order dense and contains the isolated end points. -/
theorem dense_iff_isWeaklyOrderDense {D : Set X} :
    Dense D ↔ IsWeaklyOrderDense D ∧
      ∀ x : X, IsBot x ∨ IsTop x → IsOpen ({x} : Set X) → x ∈ D := by
  refine ⟨fun hD ↦ ⟨hD.isWeaklyOrderDense, fun x _ hx ↦ ?_⟩, fun ⟨hw, hend⟩ ↦ ?_⟩
  · obtain ⟨y, rfl, hy⟩ := hD.inter_open_nonempty _ hx (singleton_nonempty x)
    exact hy
  refine dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ ↦ ?_
  have hUx : U ∈ 𝓝 x := hU.mem_nhds hx
  have meets : ∀ a b : X, Ioo a b ⊆ U → (Ioo a b).Nonempty → (U ∩ D).Nonempty :=
    fun a b hsub hne ↦ (hw a b hne).mono (inter_subset_inter_left D hsub)
  have point : (IsBot x ∨ IsTop x) → IsOpen ({x} : Set X) → (U ∩ D).Nonempty :=
    fun h ho ↦ ⟨x, hx, hend x h ho⟩
  by_cases hl : ∃ l, l < x <;> by_cases hr : ∃ r, x < r
  · obtain ⟨a, b, hxab, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' hl hr).1 hUx
    exact meets a b hsub ⟨x, hxab⟩
  · have htop : IsTop x := fun y ↦ not_lt.1 fun h ↦ hr ⟨y, h⟩
    obtain ⟨l, hlx, hsub⟩ := exists_Ioc_subset_of_mem_nhds hUx hl
    by_cases hne : (Ioo l x).Nonempty
    · exact meets l x (Ioo_subset_Ioc_self.trans hsub) hne
    refine point (Or.inr htop) ?_
    have : ({x} : Set X) = Ioi l := by
      ext y
      refine ⟨fun h ↦ h ▸ hlx, fun h ↦ (htop y).antisymm (not_lt.1 fun hyx ↦ ?_)⟩
      exact hne ⟨y, h, hyx⟩
    exact this ▸ isOpen_Ioi
  · have hbot : IsBot x := fun y ↦ not_lt.1 fun h ↦ hl ⟨y, h⟩
    obtain ⟨r, hxr, hsub⟩ := exists_Ico_subset_of_mem_nhds hUx hr
    by_cases hne : (Ioo x r).Nonempty
    · exact meets x r (Ioo_subset_Ico_self.trans hsub) hne
    refine point (Or.inl hbot) ?_
    have : ({x} : Set X) = Iio r := by
      ext y
      refine ⟨fun h ↦ h ▸ hxr, fun h ↦ le_antisymm (not_lt.1 fun hxy ↦ ?_) (hbot y)⟩
      exact hne ⟨y, hxy, h⟩
    exact this ▸ isOpen_Iio
  · refine point (Or.inl fun y ↦ not_lt.1 fun h ↦ hl ⟨y, h⟩) ?_
    have : ({x} : Set X) = Set.univ := eq_univ_of_forall fun y ↦
      le_antisymm (not_lt.1 fun h ↦ hr ⟨y, h⟩) (not_lt.1 fun h ↦ hl ⟨y, h⟩)
    exact this ▸ isOpen_univ

/-- Adding the end points to a weakly order dense set gives a dense set. -/
theorem IsWeaklyOrderDense.dense_union {D : Set X} (hD : IsWeaklyOrderDense D) :
    Dense (D ∪ ({x | IsBot x} ∪ {x | IsTop x})) :=
  dense_iff_isWeaklyOrderDense.2
    ⟨fun a b h ↦ (hD a b h).mono (inter_subset_inter_right _ subset_union_left),
      fun _ hx _ ↦ Or.inr hx⟩

omit [TopologicalSpace X] [OrderTopology X] in
private theorem subsingleton_isBot : {x : X | IsBot x}.Subsingleton :=
  fun _ hx _ hy ↦ le_antisymm (hx _) (hy _)

omit [TopologicalSpace X] [OrderTopology X] in
private theorem subsingleton_isTop : {x : X | IsTop x}.Subsingleton :=
  fun _ hx _ hy ↦ le_antisymm (hy _) (hx _)

/-- For infinite `κ`, the density is at most `κ` exactly when some weakly order dense set has at
most `κ` points. -/
theorem density_le_iff_exists_isWeaklyOrderDense {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    density X ≤ κ ↔ ∃ D : Set X, IsWeaklyOrderDense D ∧ #D ≤ κ := by
  constructor
  · intro h
    obtain ⟨D, hD, hcard⟩ := exists_dense_mk_eq_density X
    exact ⟨D, hD.isWeaklyOrderDense, hcard.le.trans h⟩
  · rintro ⟨D, hD, hcard⟩
    have one : ∀ {s : Set X}, s.Subsingleton → #s ≤ κ := fun h ↦
      (mk_le_one_iff_set_subsingleton.2 h).trans (one_le_aleph0.trans hκ)
    exact (density_le_of_dense hD.dense_union).trans ((mk_union_le _ _).trans
      (add_le_of_le hκ hcard ((mk_union_le _ _).trans
        (add_le_of_le hκ (one subsingleton_isBot) (one subsingleton_isTop)))))

/-- An order topology is separable exactly when some countable set is weakly order dense. -/
theorem separableSpace_iff_exists_isWeaklyOrderDense :
    SeparableSpace X ↔ ∃ D : Set X, D.Countable ∧ IsWeaklyOrderDense D := by
  rw [← density_le_aleph0_iff, density_le_iff_exists_isWeaklyOrderDense le_rfl]
  exact exists_congr fun D ↦ by rw [le_aleph0_iff_set_countable, and_comm]

end LeanLab
