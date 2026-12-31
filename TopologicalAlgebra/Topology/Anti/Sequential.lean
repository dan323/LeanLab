/-
Copyright (c) 2026 dan323. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dan323
-/
import TopologicalAlgebra.Topology.Anti.Property

/-!
# Spectra of sequential and Fréchet-Urysohn spaces

Both spectra consist of the finite types. On an infinite type, take a point `p` and a free
ultrafilter `F`, and let the neighbourhoods of `p` be given by `F`: no sequence of other points
converges to `p`.
-/

open Set Topology Filter

namespace TopologicalAlgebra

universe u

variable {X : Type u}

/-- The topology in which every point but `p` is isolated, and the open sets containing `p` are
those belonging to `F`. -/
@[reducible] private def pointFilter (p : X) (F : Filter X) : TopologicalSpace X where
  IsOpen s := p ∈ s → s ∈ F
  isOpen_univ _ := univ_mem
  isOpen_inter _ _ hs ht h := inter_mem (hs h.1) (ht h.2)
  isOpen_sUnion _ hS := fun ⟨s, hs, hp⟩ ↦ mem_of_superset (hS s hs hp) (subset_sUnion_of_mem hs)

/-- On an infinite type there is a topology which is not sequential. -/
private theorem exists_not_sequentialSpace [Infinite X] :
    ∃ t : TopologicalSpace X, ¬ @SequentialSpace X t := by
  let e := Infinite.natEmbedding X
  let F : Ultrafilter X := (hyperfilter ℕ).map e
  have hfree : ∀ s : Set X, s.Finite → sᶜ ∈ F := fun s hs ↦
    mem_hyperfilter_of_finite_compl (by
      rw [preimage_compl, compl_compl]
      exact hs.preimage e.injective.injOn)
  let p : X := e 0
  let _ := pointFilter p (F : Filter X)
  refine ⟨pointFilter p F, fun _ ↦ ?_⟩
  -- A sequence converging to `p` cannot avoid `p`.
  have hseq : IsSeqClosed ({p}ᶜ : Set X) := by
    intro x a hx ha
    rcases eq_or_ne a p with rfl | hap
    swap
    · exact hap
    have nbhd : ∀ s : Set X, sᶜ ∈ F → p ∉ s → ∀ᶠ n in atTop, x n ∉ s := by
      intro s hs hps
      have hopen : IsOpen sᶜ := fun _ ↦ hs
      exact ha (hopen.mem_nhds hps)
    -- No value is taken infinitely often.
    have hfin : ∀ v : X, ∀ᶠ n in atTop, x n ≠ v := by
      intro v
      by_cases hv : v = p
      · exact Eventually.of_forall fun n ↦ hv ▸ hx n
      · exact nbhd {v} (hfree _ (finite_singleton v)) (Ne.symm hv)
    have hinf : (range x).Infinite := by
      intro h
      have : ∀ᶠ n in atTop, ∀ v ∈ range x, x n ≠ v := h.eventually_all.2 fun v _ ↦ hfin v
      obtain ⟨n, hn⟩ := this.exists
      exact hn _ (mem_range_self n) rfl
    -- Split the range in two infinite halves; `F` contains the complement of one of them.
    let g := hinf.natEmbedding (range x)
    have hg : Function.Injective fun n ↦ (g n).val := Subtype.val_injective.comp g.injective
    have key : ∀ k : ℕ → ℕ, Function.Injective k →
        (range fun n ↦ (g (k n)).val)ᶜ ∈ F → False := by
      intro k hk hmem
      have hsub : (range fun n ↦ (g (k n)).val) ⊆ range x :=
        range_subset_iff.2 fun n ↦ (g (k n)).property
      have hp : p ∉ range fun n ↦ (g (k n)).val := fun h ↦ by
        obtain ⟨n, hn⟩ := hsub h
        exact hx n hn
      obtain ⟨N, hN⟩ := eventually_atTop.1 (nbhd _ hmem hp)
      -- Only finitely many values are taken before `N`.
      obtain ⟨y, hy, hyN⟩ := ((infinite_range_of_injective (hg.comp hk)).sdiff
        ((finite_Iio N).image x)).nonempty
      obtain ⟨n, rfl⟩ := hsub hy
      exact hN n (not_lt.1 fun h ↦ hyN ⟨n, h, rfl⟩) hy
    have h2 : Function.Injective fun n : ℕ ↦ 2 * n := fun a b h ↦ by
      simp only at h; omega
    have h21 : Function.Injective fun n : ℕ ↦ 2 * n + 1 := fun a b h ↦ by
      simp only at h; omega
    by_cases hA : (range fun n ↦ (g (2 * n)).val) ∈ F
    · refine (key _ h21 (mem_of_superset hA fun y ⟨n, hn⟩ ⟨m, hm⟩ ↦ ?_)).elim
      have := hg (hm.trans hn.symm)
      omega
    · exact (key _ h2 (Ultrafilter.compl_mem_iff_notMem.2 hA)).elim
  have hclosed := hseq.isClosed
  have hopen : IsOpen ({p} : Set X) := isClosed_compl_iff.1 hclosed
  have hmem : ({p} : Set X) ∈ F := hopen rfl
  exact Ultrafilter.compl_mem_iff_notMem.1 (hfree _ (finite_singleton p)) hmem

/-- Every topology on `X` is sequential iff `X` is finite. -/
theorem inSpectrum_sequentialSpace_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ SequentialSpace Y) X ↔ Finite X := by
  constructor
  · intro h
    by_contra hfin
    have : Infinite X := not_finite_iff_infinite.1 hfin
    obtain ⟨t, ht⟩ := exists_not_sequentialSpace (X := X)
    exact ht (h t)
  · intro _ t
    infer_instance

/-- Every topology on `X` is Fréchet-Urysohn iff `X` is finite. -/
theorem inSpectrum_frechetUrysohnSpace_iff :
    InSpectrum (fun Y [TopologicalSpace Y] ↦ FrechetUrysohnSpace Y) X ↔ Finite X := by
  constructor
  · intro h
    exact inSpectrum_sequentialSpace_iff.1 (h.mono (by intro Y _ _; infer_instance))
  · intro _ t
    infer_instance

end TopologicalAlgebra
