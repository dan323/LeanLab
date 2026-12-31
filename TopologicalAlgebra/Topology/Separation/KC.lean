/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Anti.Compact

/-!
# KC spaces and US spaces

Two separation properties between T₂ and T₁.

## Main definitions

* `KCSpace X`: every compact set is closed (**K**ompact sets are **C**losed).
* `USSpace X`: a sequence has at most one limit (**U**nique **S**equential limits).

## Main results

* T₂ ⇒ KC ⇒ US ⇒ T₁, as instances.
* `AntiCompactSpace.kcSpace_iff_t1Space`: for anti-compact spaces, KC and T₁ are equivalent.
* The one-point compactification of a KC space is US. It is not KC if the space is anti-compact
  and not discrete.
-/

open Set Filter Topology

namespace TopologicalAlgebra

universe u

/-- A space is KC if its compact sets are closed. -/
class KCSpace (X : Type*) [TopologicalSpace X] : Prop where
  isClosed_of_isCompact : ∀ s : Set X, IsCompact s → IsClosed s

/-- A space is US if no sequence has two different limits. -/
class USSpace (X : Type*) [TopologicalSpace X] : Prop where
  eq_of_tendsto : ∀ (f : ℕ → X) (x y : X),
    Tendsto f atTop (𝓝 x) → Tendsto f atTop (𝓝 y) → x = y

variable {X : Type*} [TopologicalSpace X]

/-- T₂ spaces are KC. -/
instance (priority := 100) [T2Space X] : KCSpace X :=
  ⟨fun _ hs ↦ hs.isClosed⟩

/-- US spaces are T₁: a constant sequence has only one limit. -/
instance (priority := 100) [USSpace X] : T1Space X :=
  t1Space_iff_specializes_imp_eq.2 fun x y h ↦
    USSpace.eq_of_tendsto (fun _ ↦ x) x y tendsto_const_nhds
      (tendsto_const_nhds.mono_right h)

/-- KC spaces are US. -/
instance (priority := 100) [KCSpace X] : USSpace X := by
  -- Points are compact, so a KC space is T₁.
  have : T1Space X := ⟨fun x ↦ KCSpace.isClosed_of_isCompact _ isCompact_singleton⟩
  refine ⟨fun f x y hx hy ↦ by_contra fun hxy ↦ ?_⟩
  -- From some point on the sequence avoids `y`.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.eventually_ne hxy)
  have htail := tendsto_add_atTop_nat N
  -- The tail together with `x` is compact, hence closed, so it contains the limit `y`.
  have hK : IsClosed (insert x (range fun n ↦ f (n + N))) :=
    KCSpace.isClosed_of_isCompact _ (hx.comp htail).isCompact_insert_range
  have hmem : y ∈ insert x (range fun n ↦ f (n + N)) :=
    hK.mem_of_tendsto (hy.comp htail)
      (Eventually.of_forall fun n ↦ mem_insert_of_mem _ (mem_range_self n))
  rcases mem_insert_iff.1 hmem with h | ⟨n, hn⟩
  · exact hxy h.symm
  · exact hN (n + N) (Nat.le_add_left N n) hn

/-- For anti-compact spaces, KC and T₁ are equivalent. -/
theorem AntiCompactSpace.kcSpace_iff_t1Space {X : Type u} [TopologicalSpace X]
    (h : AntiCompactSpace X) : KCSpace X ↔ T1Space X :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ ⟨fun _ hs ↦ (h.finite_of_isCompact hs).isClosed⟩⟩

/-! ### One-point compactifications -/

/-- The one-point compactification of a KC space is US. -/
theorem usSpace_onePoint {Y : Type*} [TopologicalSpace Y] [KCSpace Y] :
    USSpace (OnePoint Y) := by
  -- A sequence cannot converge both to a point of `Y` and to `∞`.
  have key : ∀ (f : ℕ → OnePoint Y) (a : Y),
      Tendsto f atTop (𝓝 (a : OnePoint Y)) → ¬ Tendsto f atTop (𝓝 OnePoint.infty) := by
    intro f a ha hinf
    have hrange : ∀ᶠ n in atTop, f n ∈ range ((↑) : Y → OnePoint Y) :=
      ha (OnePoint.isOpen_range_coe.mem_nhds (mem_range_self a))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hrange
    choose g hg using fun n ↦ hN (n + N) (Nat.le_add_left N n)
    have hga : Tendsto g atTop (𝓝 a) := by
      refine (OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff).2 ?_
      exact (ha.comp (tendsto_add_atTop_nat N)).congr fun n ↦ (hg n).symm
    have hK : IsCompact (insert a (range g)) := hga.isCompact_insert_range
    have hmem : ((↑) '' insert a (range g) : Set (OnePoint Y))ᶜ ∈ 𝓝 OnePoint.infty :=
      (OnePoint.isOpen_compl_image_coe.2 ⟨KCSpace.isClosed_of_isCompact _ hK, hK⟩).mem_nhds
        OnePoint.infty_notMem_image_coe
    obtain ⟨n, hn⟩ := ((hinf.comp (tendsto_add_atTop_nat N)).eventually hmem).exists
    exact hn ⟨g n, mem_insert_of_mem _ (mem_range_self n), hg n⟩
  refine ⟨fun f x y hx hy ↦ ?_⟩
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe b => exact (key f b hy hx).elim
  | coe a =>
    induction y using OnePoint.rec with
    | infty => exact (key f a hx hy).elim
    | coe b =>
      -- Pull a tail of the sequence back to `Y`, which is US.
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (hx (OnePoint.isOpen_range_coe.mem_nhds (mem_range_self a)))
      choose g hg using fun n ↦ hN (n + N) (Nat.le_add_left N n)
      have pull : ∀ c : Y, Tendsto f atTop (𝓝 (c : OnePoint Y)) → Tendsto g atTop (𝓝 c) := by
        intro c hc
        refine (OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff).2 ?_
        exact (hc.comp (tendsto_add_atTop_nat N)).congr fun n ↦ (hg n).symm
      exact congrArg _ (USSpace.eq_of_tendsto g a b (pull a hx) (pull b hy))

instance {Y : Type*} [TopologicalSpace Y] [KCSpace Y] : USSpace (OnePoint Y) := usSpace_onePoint

/-- The one-point compactification of an anti-compact space which is not discrete is not KC. -/
theorem not_kcSpace_onePoint {Y : Type u} [TopologicalSpace Y] (h : AntiCompactSpace Y)
    (hd : ¬ DiscreteTopology Y) : ¬ KCSpace (OnePoint Y) := by
  intro _
  obtain ⟨q, hq⟩ : ∃ q : Y, ¬ IsOpen ({q} : Set Y) := by
    by_contra hcon
    exact hd (discreteTopology_iff_isOpen_singleton.2 fun q ↦
      by_contra fun hq ↦ hcon ⟨q, hq⟩)
  -- Removing one point of `Y` leaves a compact set, as neighbourhoods of `∞` are cofinite.
  have hcompact : IsCompact ({(q : OnePoint Y)}ᶜ) := by
    refine isCompact_of_finite_subcover fun U hUo hcover ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover (OnePoint.infty_ne_coe q))
    have hfin : (U i)ᶜ.Finite := by
      have hK := ((OnePoint.isOpen_iff_of_mem hi).1 (hUo i)).2
      refine ((h.finite_of_isCompact hK).image ((↑) : Y → OnePoint Y)).subset fun z hz ↦ ?_
      induction z using OnePoint.rec with
      | infty => exact (hz hi).elim
      | coe b => exact mem_image_of_mem _ hz
    obtain ⟨t, ht⟩ := (hfin.inter_of_right {(q : OnePoint Y)}ᶜ).isCompact.elim_finite_subcover U
      hUo (inter_subset_left.trans hcover)
    classical
    refine ⟨insert i t, fun z hz ↦ ?_⟩
    rw [Finset.set_biUnion_insert]
    by_cases hzi : z ∈ U i
    · exact Or.inl hzi
    · exact Or.inr (ht ⟨hz, hzi⟩)
  have hopen := (KCSpace.isClosed_of_isCompact _ hcompact).isOpen_compl
  rw [compl_compl] at hopen
  refine hq ?_
  have := hopen.preimage OnePoint.continuous_coe
  rwa [← image_singleton, OnePoint.coe_injective.preimage_image] at this

end TopologicalAlgebra
