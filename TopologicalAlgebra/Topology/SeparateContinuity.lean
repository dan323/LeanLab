/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import Mathlib

/-!
# From separate to joint continuity

A separately continuous real function on `M × X`, with `M` locally compact Hausdorff and `X`
compact, is jointly continuous at `(m, x)` for densely many `m` (`dense_continuousAt`).
-/

open Topology

namespace TopologicalAlgebra

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] [CompactSpace X]

/-- The limit argument behind `exists_open_near`: there are no sequences `a n` in a compact set and
`y n` with `h (a n) (y n)` far from `h (a n) x`, such that later terms almost preserve the values
of `h` at earlier ones. -/
private lemma false_of_sequences {h : M → X → ℝ} (hl : ∀ y, Continuous fun a ↦ h a y)
    (hr : ∀ a, Continuous (h a)) (x : X) {K : Set M} (hK : IsCompact K) {a : ℕ → M} {y : ℕ → X}
    (haK : ∀ n, a n ∈ K) {ε : ℝ} (hε : 0 < ε)
    (hay : ∀ i m, i < m → |h (a m) (y i) - h (a i) (y i)| < 1 / (i + 1))
    (hya : ∀ i n m, i ≤ n → n < m → |h (a i) (y m) - h (a i) x| < 1 / (n + 1))
    (hgap : ∀ i, ε < |h (a i) (y i) - h (a i) x|) : False := by
  -- Take limits of `a n` and `y n` along an ultrafilter.
  let F : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  have hF : (F : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le _
  obtain ⟨b, -, hb⟩ := hK.ultrafilter_le_nhds (F.map a)
    (Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' haK)))
  obtain ⟨z, -, hz⟩ := isCompact_univ.ultrafilter_le_nhds (F.map y) (by simp)
  have ha : Filter.Tendsto a F (𝓝 b) := hb
  have hy : Filter.Tendsto y F (𝓝 z) := hz
  have later : ∀ i, ∀ᶠ m in (F : Filter ℕ), i < m := fun i ↦ hF (Filter.eventually_gt_atTop i)
  have herr : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) F (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hF
  have h1 : ∀ i, h (a i) z = h (a i) x := by
    intro i
    refine tendsto_nhds_unique (((hr (a i)).tendsto z).comp hy) (Metric.tendsto_nhds.2 ?_)
    intro δ hδ
    obtain ⟨n, hn, hin⟩ := ((herr.eventually_lt_const hδ).and
      (hF (Filter.eventually_ge_atTop i))).exists
    filter_upwards [later n] with m hm
    exact (hya i n m hin hm).trans hn
  have h2 : h b z = h b x :=
    tendsto_nhds_unique_of_eventuallyEq (((hl z).tendsto b).comp ha)
      (((hl x).tendsto b).comp ha) (Filter.Eventually.of_forall h1)
  have h3 : ∀ i, |h b (y i) - h (a i) (y i)| ≤ 1 / (i + 1) := by
    intro i
    refine le_of_tendsto ((((hl (y i)).tendsto b).comp ha).sub_const _).abs ?_
    filter_upwards [later i] with m hm
    exact (hay i m hm).le
  have h4 : Filter.Tendsto (fun i ↦ h (a i) (y i)) F (𝓝 (h b z)) := by
    have hdiff : Filter.Tendsto (fun i ↦ h b (y i) - h (a i) (y i)) F (𝓝 0) :=
      squeeze_zero_norm h3 herr
    simpa using (((hr b).tendsto z).comp hy).sub hdiff
  have h5 : Filter.Tendsto (fun i ↦ h (a i) (y i) - h (a i) x) F (𝓝 0) := by
    have := h4.sub (((hl x).tendsto b).comp ha)
    rwa [h2, sub_self] at this
  have h6 : ε ≤ |(0 : ℝ)| :=
    ge_of_tendsto h5.abs (Filter.Eventually.of_forall fun i ↦ (hgap i).le)
  rw [abs_zero] at h6
  exact absurd h6 (not_le.2 hε)

/-- Let `h` be separately continuous on `M × X`, with `X` compact. Every nonempty open subset of a
compact set of `M` contains a smaller one on which `h a y` stays close to `h a x` for all `y`
near `x`. -/
private lemma exists_open_near {h : M → X → ℝ} (hl : ∀ y, Continuous fun a ↦ h a y)
    (hr : ∀ a, Continuous (h a)) (x : X) {K O : Set M} (hK : IsCompact K) (hOo : IsOpen O)
    (hOne : O.Nonempty) (hOK : O ⊆ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ O' ⊆ O, IsOpen O' ∧ O'.Nonempty ∧
      ∃ V ∈ 𝓝 x, ∀ a ∈ O', ∀ y ∈ V, |h a y - h a x| ≤ ε := by
  by_contra hcon
  -- A state: an open set of values, a neighbourhood of `x`, and the points chosen so far.
  let S := {s : Set M × Set X × List M //
    s.1 ⊆ O ∧ IsOpen s.1 ∧ s.1.Nonempty ∧ s.2.1 ∈ 𝓝 x}
  have bad : ∀ s : S, ∃ p : M × X,
      p.1 ∈ s.val.1 ∧ p.2 ∈ s.val.2.1 ∧ ε < |h p.1 p.2 - h p.1 x| := by
    rintro ⟨⟨U, V, l⟩, hUO, hUo, hUne, hV⟩
    by_contra hb
    exact hcon ⟨U, hUO, hUo, hUne, V, hV, fun a ha y hy ↦
      not_lt.1 fun hlt ↦ hb ⟨(a, y), ha, hy, hlt⟩⟩
  choose p hp1 hp2 hp3 using bad
  -- Shrink the state so that `h` at all chosen points is almost preserved.
  have step : ∀ (n : ℕ) (s : S), ∃ t : S,
      t.val.2.2 = (p s).1 :: s.val.2.2 ∧
      (∀ a ∈ t.val.1, a ∈ s.val.1 ∧ |h a (p s).2 - h (p s).1 (p s).2| < 1 / (n + 1)) ∧
      (∀ y ∈ t.val.2.1, y ∈ s.val.2.1 ∧ ∀ c ∈ t.val.2.2, |h c y - h c x| < 1 / (n + 1)) := by
    intro n s
    have hn : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
    let l := (p s).1 :: s.val.2.2
    refine ⟨⟨(s.val.1 ∩ {a | |h a (p s).2 - h (p s).1 (p s).2| < 1 / (n + 1)},
      s.val.2.1 ∩ {y | ∀ c ∈ l, |h c y - h c x| < 1 / (n + 1)}, l),
      Set.inter_subset_left.trans s.property.1,
      s.property.2.1.inter (isOpen_lt ((hl _).sub continuous_const).abs continuous_const),
      ⟨(p s).1, hp1 s, by simpa using hn⟩,
      Filter.inter_mem s.property.2.2.2 ?_⟩, rfl, fun a ha ↦ ha, fun y hy ↦ hy⟩
    exact (Filter.eventually_all_finite l.finite_toSet).2 fun c _ ↦
      (isOpen_lt ((hr c).sub continuous_const).abs continuous_const).mem_nhds (by simpa using hn)
  choose next hlist hnextU hnextV using step
  let s : ℕ → S := fun n ↦
    Nat.rec ⟨(O, Set.univ, []), subset_rfl, hOo, hOne, Filter.univ_mem⟩ (fun k t ↦ next k t) n
  let a : ℕ → M := fun n ↦ (p (s n)).1
  let y : ℕ → X := fun n ↦ (p (s n)).2
  have hU : Antitone fun n ↦ (s n).val.1 :=
    antitone_nat_of_succ_le fun n b hb ↦ (hnextU n (s n) b hb).1
  have hV : Antitone fun n ↦ (s n).val.2.1 :=
    antitone_nat_of_succ_le fun n w hw ↦ (hnextV n (s n) w hw).1
  have hmem : ∀ i n, i ≤ n → a i ∈ (s (n + 1)).val.2.2 := by
    intro i n hin
    induction n, hin using Nat.le_induction with
    | base =>
      change a i ∈ (next i (s i)).val.2.2
      rw [hlist]
      exact List.mem_cons_self
    | succ n _ ih =>
      change a i ∈ (next (n + 1) (s (n + 1))).val.2.2
      rw [hlist]
      exact List.mem_cons_of_mem _ ih
  have hay : ∀ i m, i < m → |h (a m) (y i) - h (a i) (y i)| < 1 / (i + 1) := fun i m him ↦
    (hnextU i (s i) _ (hU (Nat.succ_le_of_lt him) (hp1 (s m)))).2
  have hya : ∀ i n m, i ≤ n → n < m → |h (a i) (y m) - h (a i) x| < 1 / (n + 1) :=
    fun i n m hin hnm ↦
      (hnextV n (s n) _ (hV (Nat.succ_le_of_lt hnm) (hp2 (s m)))).2 _ (hmem i n hin)
  exact false_of_sequences hl hr x hK (a := a) (y := y)
    (fun n ↦ hOK ((s n).property.1 (hp1 (s n)))) hε hay hya fun i ↦ hp3 (s i)

/-- A separately continuous function on `M × X`, with `M` locally compact Hausdorff and `X`
compact, is jointly continuous at `(m, x)` for densely many `m`. -/
theorem dense_continuousAt [LocallyCompactSpace M] [T2Space M] {h : M → X → ℝ}
    (hl : ∀ y, Continuous fun a ↦ h a y) (hr : ∀ a, Continuous (h a)) (x : X) :
    Dense {m | ContinuousAt (fun q : M × X ↦ h q.1 q.2) (m, x)} := by
  -- `W n` is the set of points near which `h` varies by less than `1 / (n + 1)`.
  let W : ℕ → Set M := fun n ↦ ⋃₀ {O | IsOpen O ∧
    ∃ V ∈ 𝓝 x, ∃ c : ℝ, ∀ a ∈ O, ∀ y ∈ V, |h a y - c| < 1 / (n + 1)}
  have hWo : ∀ n, IsOpen (W n) := fun n ↦ isOpen_sUnion fun O hO ↦ hO.1
  have hWd : ∀ n, Dense (W n) := by
    intro n
    rw [dense_iff_inter_open]
    rintro U hU ⟨m, hm⟩
    have hn : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
    obtain ⟨K, hK, hmK⟩ := exists_compact_mem_nhds m
    obtain ⟨O', hO', hO'o, ⟨m', hm'⟩, V, hV, hclose⟩ :=
      exists_open_near hl hr x hK (hU.inter isOpen_interior)
        ⟨m, hm, mem_interior_iff_mem_nhds.2 hmK⟩
        (Set.inter_subset_right.trans interior_subset) (half_pos (half_pos hn))
    let O'' := O' ∩ {a | |h a x - h m' x| < 1 / (n + 1) / 2}
    have hm'' : m' ∈ O'' := ⟨hm', by simpa using half_pos hn⟩
    refine ⟨m', (hO' hm').1, O'', ⟨hO'o.inter
      (isOpen_lt ((hl x).sub continuous_const).abs continuous_const),
      V, hV, h m' x, fun a ha y hy ↦ ?_⟩, hm''⟩
    calc |h a y - h m' x| ≤ |h a y - h a x| + |h a x - h m' x| := abs_sub_le _ _ _
      _ < 1 / (n + 1) := by
        have h1 := hclose a ha.1 y hy
        have h2 : |h a x - h m' x| < 1 / (n + 1) / 2 := ha.2
        linarith
  refine (dense_iInter_of_isOpen_nat hWo hWd).mono fun m hm ↦ ?_
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨O, ⟨hOo, V, hV, c, hc⟩, hmO⟩ := Set.mem_iInter.1 hm n
  filter_upwards [prod_mem_nhds (hOo.mem_nhds hmO) hV] with q hq
  have h1 := hc q.1 hq.1 q.2 hq.2
  have h2 := hc m hmO x (mem_of_mem_nhds hV)
  rw [Real.dist_eq]
  calc |h q.1 q.2 - h m x| ≤ |h q.1 q.2 - c| + |c - h m x| := abs_sub_le _ _ _
    _ < ε := by rw [abs_sub_comm c]; linarith

end TopologicalAlgebra
