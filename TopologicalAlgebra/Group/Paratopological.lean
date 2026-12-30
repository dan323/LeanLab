/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.FunctionAlgebra
import TopologicalAlgebra.Topology.SeparateContinuity

/-!
# Towards Ellis's theorem

A *paratopological group* has jointly continuous multiplication: `[ContinuousMul G]`.
A *semitopological group* has separately continuous multiplication:
`[SeparatelyContinuousMul G]`. Neither assumes that inversion is continuous.
-/

open scoped Pointwise
open Topology

namespace TopologicalAlgebra

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Step 1. A compact T₁ paratopological group is a topological group (hence Hausdorff).

The graph of inversion is `{(x, y) | x * y = 1}`, which is closed, and projecting along a compact
factor is a closed map. -/
theorem isTopologicalGroup_of_compactSpace [CompactSpace G] [T1Space G] [ContinuousMul G] :
    IsTopologicalGroup G := by
  have : ContinuousInv G := by
    refine ⟨continuous_iff_isClosed.2 fun s hs ↦ ?_⟩
    have h : (fun x : G ↦ x⁻¹) ⁻¹' s =
        Prod.fst '' ((fun p : G × G ↦ p.1 * p.2) ⁻¹' {1} ∩ Prod.snd ⁻¹' s) := by
      ext x
      constructor
      · exact fun hx ↦ ⟨(x, x⁻¹), ⟨mul_inv_cancel x, hx⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨hab, hb⟩, rfl⟩
        rw [Set.mem_preimage, inv_eq_of_mul_eq_one_right hab]
        exact hb
    rw [h]
    exact isClosedMap_fst_of_compactSpace _
      ((isClosed_singleton.preimage continuous_mul).inter (hs.preimage continuous_snd))
  exact {}

/-- A group with separately continuous multiplication has continuous inversion as soon as
inversion is continuous at `1`. -/
theorem continuousInv_of_tendsto_inv_one [SeparatelyContinuousMul G]
    (h : Filter.Tendsto (fun x : G ↦ x⁻¹) (𝓝 1) (𝓝 1)) : ContinuousInv G := by
  refine ⟨continuous_iff_continuousAt.2 fun a ↦ ?_⟩
  have h1 : Filter.Tendsto (fun b : G ↦ a⁻¹ * b) (𝓝 a) (𝓝 1) := by
    simpa using (continuous_const_mul a⁻¹).tendsto a
  have h2 := ((continuous_mul_const a⁻¹).tendsto 1).comp (h.comp h1)
  simpa [ContinuousAt, Function.comp_def, mul_inv_rev] using h2

/-- Every open neighbourhood `V₀` of `1` starts a sequence of open neighbourhoods of `1` with
`V (n + 1) * V (n + 1) ⊆ V n`. -/
theorem exists_shrinking_nhds_one [ContinuousMul G] {V₀ : Set G} (hVo : IsOpen V₀)
    (hV1 : (1 : G) ∈ V₀) :
    ∃ V : ℕ → Set G, V 0 = V₀ ∧ (∀ n, IsOpen (V n)) ∧ (∀ n, (1 : G) ∈ V n) ∧
      ∀ n, V (n + 1) * V (n + 1) ⊆ V n := by
  have half : ∀ s : {s : Set G // IsOpen s ∧ (1 : G) ∈ s},
      ∃ t : {t : Set G // IsOpen t ∧ (1 : G) ∈ t}, t.val * t.val ⊆ s.val := by
    rintro ⟨s, hso, hs1⟩
    obtain ⟨t, hto, ht1, ht⟩ := exists_open_nhds_one_mul_subset (hso.mem_nhds hs1)
    exact ⟨⟨t, hto, ht1⟩, ht⟩
  choose next hnext using half
  let V : ℕ → {s : Set G // IsOpen s ∧ (1 : G) ∈ s} :=
    fun n ↦ Nat.rec ⟨V₀, hVo, hV1⟩ (fun _ s ↦ next s) n
  exact ⟨fun n ↦ (V n).val, rfl, fun n ↦ (V n).property.1, fun n ↦ (V n).property.2,
    fun n ↦ hnext (V n)⟩

omit [TopologicalSpace G] in
/-- If `x n` lies in the shrinking neighbourhoods `V n`, then the products
`y n = x 1 * ⋯ * x n` satisfy `y (m + d) ∈ y m * V m`. -/
private lemma exists_eq_mul_of_shrinking {V : ℕ → Set G} {x y : ℕ → G} (h1 : ∀ n, (1 : G) ∈ V n)
    (hmul : ∀ n, V (n + 1) * V (n + 1) ⊆ V n) (hx : ∀ n, x n ∈ V n)
    (hy : ∀ n, y (n + 1) = y n * x (n + 1)) (d m : ℕ) : ∃ v ∈ V m, y (m + d) = y m * v := by
  induction d generalizing m with
  | zero => exact ⟨1, h1 m, (mul_one _).symm⟩
  | succ d ih =>
    obtain ⟨v, hv, h⟩ := ih (m + 1)
    refine ⟨x (m + 1) * v, hmul m (Set.mul_mem_mul (hx (m + 1)) hv), ?_⟩
    rw [← Nat.add_assoc, Nat.add_right_comm, h, hy, mul_assoc]

/-- In a locally compact R₁ paratopological group, inversion is continuous at `1`.

Suppose there are points arbitrarily close to `1` whose inverses avoid a neighbourhood `U` of `1`.
Choose such points `x n` in quickly shrinking neighbourhoods `V n` of `1`. The products
`y n = x 1 * ⋯ * x n` stay in a compact set, so they have a cluster point `z`. Then
`(x (n + 1))⁻¹ = ((y (n + 1))⁻¹ * z) * (z⁻¹ * y n)` lies in `U` for suitable `n`. -/
theorem tendsto_inv_nhds_one [LocallyCompactSpace G] [R1Space G] [ContinuousMul G] :
    Filter.Tendsto (fun x : G ↦ x⁻¹) (𝓝 1) (𝓝 1) := by
  intro U hU
  rw [Filter.mem_map]
  by_contra hcon
  -- Every open neighbourhood of `1` has a point whose inverse is not in `U`.
  have bad : ∀ V : Set G, IsOpen V → (1 : G) ∈ V → ∃ x ∈ V, x⁻¹ ∉ U := by
    intro V hV h1
    by_contra h
    push Not at h
    exact hcon (Filter.mem_of_superset (hV.mem_nhds h1) h)
  -- `W * W ⊆ U`, and `V₀` has its closure inside `W` and inside a compact set `K`.
  obtain ⟨W, hWo, hW1, hWU⟩ : ∃ W : Set G, IsOpen W ∧ (1 : G) ∈ W ∧ W * W ⊆ U := by
    obtain ⟨U', hU'U, hU'o, hU'1⟩ := mem_nhds_iff.1 hU
    obtain ⟨W, hWo, hW1, hW⟩ := exists_open_nhds_one_mul_subset (hU'o.mem_nhds hU'1)
    exact ⟨W, hWo, hW1, hW.trans hU'U⟩
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨C, hC, hCc, hCsub⟩ :=
    exists_mem_nhds_isClosed_subset (Filter.inter_mem (hWo.mem_nhds hW1) hK1)
  obtain ⟨V₀, hV₀C, hV₀o, hV₀1⟩ := mem_nhds_iff.1 hC
  -- The shrinking neighbourhoods, the bad points `x n` and their products `y n`.
  obtain ⟨V, hV0, hVo, hV1, hVmul⟩ := exists_shrinking_nhds_one hV₀o hV₀1
  have hVanti : Antitone V := antitone_nat_of_succ_le fun n a ha ↦
    hVmul n (by simpa using Set.mul_mem_mul ha (hV1 (n + 1)))
  have hVC : ∀ n, V n ⊆ C := fun n ↦ (hVanti (Nat.zero_le n)).trans (hV0 ▸ hV₀C)
  choose x hxV hxU using fun n ↦ bad (V n) (hVo n) (hV1 n)
  let y : ℕ → G := fun n ↦ Nat.rec 1 (fun k p ↦ p * x (k + 1)) n
  have hy : ∀ n, y (n + 1) = y n * x (n + 1) := fun _ ↦ rfl
  have tail := exists_eq_mul_of_shrinking hV1 hVmul hxV hy
  -- The products stay in `K`, so they have a cluster point `z`.
  have hyK : ∀ n, y n ∈ K := by
    intro n
    obtain ⟨v, hv, h⟩ := tail n 0
    rw [Nat.zero_add, show y 0 = 1 from rfl, one_mul] at h
    exact h ▸ (hCsub (hVC 0 hv)).2
  obtain ⟨z, -, hz⟩ := hK.exists_mapClusterPt (f := Filter.atTop) (u := y)
    (Filter.tendsto_principal.2 (Filter.Eventually.of_forall hyK))
  have hzclosure : ∀ m, (y m)⁻¹ * z ∈ closure (V m) := by
    intro m
    refine map_mem_closure (continuous_const_mul (y m)⁻¹) (s := (y m * ·) '' V m) ?_ ?_
    · refine isClosed_closure.mem_of_mapClusterPt hz ?_
      filter_upwards [Filter.eventually_ge_atTop m] with n hn
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      obtain ⟨v, hv, h⟩ := tail d m
      exact subset_closure ⟨v, hv, h.symm⟩
    · rintro _ ⟨v, hv, rfl⟩
      simpa using hv
  -- Some `y n` is close to `z`, which makes `(x (n + 1))⁻¹` belong to `U`.
  have hnear : (z * ·) '' W ∈ 𝓝 z := by
    have hopen : IsOpen ((z * ·) '' W) := (Homeomorph.mulLeft z).isOpenMap W hWo
    exact hopen.mem_nhds ⟨1, hW1, mul_one z⟩
  obtain ⟨n, w, hw, hzw⟩ := (hz.frequently hnear).exists
  have hfirst : (y (n + 1))⁻¹ * z ∈ W :=
    (hCsub (closure_minimal (hVC (n + 1)) hCc (hzclosure (n + 1)))).1
  have hsecond : z⁻¹ * y n ∈ W := by
    rw [← hzw]
    simpa using hw
  apply hxU (n + 1)
  have h := hWU (Set.mul_mem_mul hfirst hsecond)
  rwa [mul_assoc, mul_inv_cancel_left, hy, mul_inv_rev, inv_mul_cancel_right] at h

/-- Step 2. A locally compact R₁ paratopological group is a topological group. In particular,
this holds for locally compact Hausdorff groups. -/
theorem isTopologicalGroup_of_locallyCompactSpace
    [LocallyCompactSpace G] [R1Space G] [ContinuousMul G] :
    IsTopologicalGroup G := by
  have : ContinuousInv G := continuousInv_of_tendsto_inv_one tendsto_inv_nhds_one
  exact {}

section Action

variable [SeparatelyContinuousMul G]

/-- Left translation by `g`, extended to the one-point compactification. -/
private def act (g : G) (y : OnePoint G) : OnePoint G := OnePoint.map (g * ·) y

private lemma continuous_act_right (g : G) : Continuous (act g) :=
  (Homeomorph.mulLeft g).onePointCongr.continuous

private lemma continuous_act_left (y : OnePoint G) : Continuous fun g : G ↦ act g y := by
  induction y using OnePoint.rec with
  | infty => exact continuous_const
  | coe b => exact OnePoint.continuous_coe.comp (continuous_mul_const b)

omit [SeparatelyContinuousMul G] [TopologicalSpace G] in
private lemma act_mul (s g : G) (y : OnePoint G) : act s (act g y) = act (s * g) y := by
  induction y using OnePoint.rec with
  | infty => rfl
  | coe b => exact congrArg _ (mul_assoc s g b).symm

omit [SeparatelyContinuousMul G] [TopologicalSpace G] in
private lemma act_one (y : OnePoint G) : act (1 : G) y = y := by
  induction y using OnePoint.rec with
  | infty => rfl
  | coe b => exact congrArg _ (one_mul b)

/-- The action of a locally compact Hausdorff semitopological group on its one-point
compactification is jointly continuous at `(1, x)`, tested against a function `f`.

The functions for which this holds form a closed subalgebra containing `f (s • ·)` for densely
many `s`, so by Stone–Weierstrass every continuous function is one of them. -/
private lemma continuousAt_act [LocallyCompactSpace G] [T2Space G] (x : OnePoint G)
    (f : C(OnePoint G, ℝ)) :
    ContinuousAt (fun q : G × OnePoint G ↦ f (act q.1 q.2)) (1, x) := by
  let A := continuousAtSubalgebra (fun q : G × OnePoint G ↦ act q.1 q.2) (1, x)
  change f ∈ A
  refine mem_of_isClosed_subalgebra (isClosed_continuousAtSubalgebra _ _) f fun y z hyz ↦ ?_
  let D := {s : G | ContinuousAt (fun q : G × OnePoint G ↦ f (act q.1 q.2)) (s, x)}
  have hD : Dense D := dense_continuousAt (h := fun g w ↦ f (act g w))
    (fun w ↦ f.continuous.comp (continuous_act_left w))
    (fun g ↦ f.continuous.comp (continuous_act_right g)) x
  have heq : Set.EqOn (fun s ↦ f (act s y)) (fun s ↦ f (act s z)) D := by
    intro s hs
    refine hyz (f.comp ⟨act s, continuous_act_right s⟩) ?_
    have hmove : Filter.Tendsto (fun q : G × OnePoint G ↦ (s * q.1, q.2))
        (𝓝 (1, x)) (𝓝 (s, x)) := by
      have : Continuous fun q : G × OnePoint G ↦ (s * q.1, q.2) :=
        ((continuous_const_mul s).comp continuous_fst).prodMk continuous_snd
      simpa using this.tendsto (1, x)
    have hs' : ContinuousAt (fun q : G × OnePoint G ↦ f (act q.1 q.2)) (s, x) := hs
    change ContinuousAt (fun q : G × OnePoint G ↦ f (act s (act q.1 q.2))) (1, x)
    simpa [ContinuousAt, Function.comp_def, act_mul] using hs'.tendsto.comp hmove
  have := Continuous.ext_on hD (f.continuous.comp (continuous_act_left y))
    (f.continuous.comp (continuous_act_left z)) heq
  simpa [act_one] using congrFun this 1

end Action

/-- In a locally compact Hausdorff semitopological group, multiplication is jointly continuous
at `(1, 1)`. -/
theorem tendsto_mul_nhds_one [LocallyCompactSpace G] [T2Space G] [SeparatelyContinuousMul G] :
    Filter.Tendsto (fun q : G × G ↦ q.1 * q.2) (𝓝 (1, 1)) (𝓝 1) := by
  intro N hN
  obtain ⟨U, hUN, hUo, hU1⟩ := mem_nhds_iff.1 hN
  have hopen : IsOpen (((↑) : G → OnePoint G) '' U) := OnePoint.isOpen_image_coe.2 hUo
  -- A function which is `0` at `1` and `1` outside `U`.
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := ((1 : G) : OnePoint G))) hopen.isClosed_compl
    (Set.disjoint_singleton_left.2 fun h ↦ h ⟨1, hU1, rfl⟩)
  have hval : f (act (1 : G) ((1 : G) : OnePoint G)) = 0 := by
    rw [act_one]
    exact hf0 rfl
  have hcoe : Filter.Tendsto (fun q : G × G ↦ (q.1, (q.2 : OnePoint G)))
      (𝓝 (1, 1)) (𝓝 (1, ((1 : G) : OnePoint G))) :=
    (continuous_fst.prodMk (OnePoint.continuous_coe.comp continuous_snd)).tendsto _
  have h := (continuousAt_act ((1 : G) : OnePoint G) f).tendsto.comp hcoe
  rw [hval] at h
  rw [Filter.mem_map]
  filter_upwards [h.eventually_lt_const zero_lt_one] with q hq
  refine hUN (by_contra fun hq' ↦ ?_)
  have : f ((q.1 * q.2 : G) : OnePoint G) = 1 :=
    hf1 fun ⟨u, hu, he⟩ ↦ hq' (by
      obtain rfl := OnePoint.coe_injective he
      exact hu)
  exact absurd (this ▸ hq : (1 : ℝ) < 1) (lt_irrefl _)

/-- A group with separately continuous multiplication has jointly continuous multiplication as
soon as it is jointly continuous at `(1, 1)`. -/
theorem continuousMul_of_tendsto_mul_one [SeparatelyContinuousMul G]
    (h : Filter.Tendsto (fun q : G × G ↦ q.1 * q.2) (𝓝 (1, 1)) (𝓝 1)) : ContinuousMul G := by
  refine ⟨continuous_iff_continuousAt.2 fun ⟨a, b⟩ ↦ ?_⟩
  have h1 : Filter.Tendsto (fun q : G × G ↦ (a⁻¹ * q.1, q.2 * b⁻¹)) (𝓝 (a, b)) (𝓝 (1, 1)) := by
    have : Continuous fun q : G × G ↦ (a⁻¹ * q.1, q.2 * b⁻¹) :=
      ((continuous_const_mul a⁻¹).comp continuous_fst).prodMk
        ((continuous_mul_const b⁻¹).comp continuous_snd)
    simpa using this.tendsto (a, b)
  have h2 := ((continuous_mul_const b).tendsto _).comp
    (((continuous_const_mul a).tendsto _).comp (h.comp h1))
  simpa [ContinuousAt, Function.comp_def, mul_assoc] using h2

/-- Step 3 (Ellis, 1957). A locally compact Hausdorff semitopological group is a
topological group. -/
theorem ellis [LocallyCompactSpace G] [T2Space G] [SeparatelyContinuousMul G] :
    IsTopologicalGroup G := by
  have : ContinuousMul G := continuousMul_of_tendsto_mul_one tendsto_mul_nhds_one
  exact isTopologicalGroup_of_locallyCompactSpace

end TopologicalAlgebra
