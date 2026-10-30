module

public import SFLean.W.WRX005.BlockBasics

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped BigOperators
namespace SFLean.Full.W.WRX005
open SFLean.Full.Response SFLean.Full.Operators

variable {N : ℕ} {L : Length} {a : ℝ}

def blockPairLM (B : EnergyBlocks N L a) (hB : SpectralBlocks B) (ϑ : R3) (k : ℕ) :
    (Fin (B.size k) → ℂ) →ₗ[ℂ] (torusSpace N L a × torusSpace N L a) :=
  (blockPhysicalLM B hB k).prod
    ((blockPhysicalLM B hB k).comp (Matrix.mulVecLin (blockHamiltonian B k ϑ)))

theorem finiteBlockGraph_iff_sum (B : EnergyBlocks N L a) (hB : SpectralBlocks B)
    (ϑ : R3) (fg : torusSpace N L a × torusSpace N L a) :
    fg ∈ finiteBlockGraph B ϑ ↔ ∃ s : Finset ℕ, ∃ c : (k : ℕ) → Fin (B.size k) → ℂ,
      fg = ∑ k ∈ s, blockPairLM B hB ϑ k (c k) := by
  constructor
  · rintro ⟨s, c, hf, hg⟩
    refine ⟨s, c, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · simpa [Prod.fst_sum, blockPairLM] using hf
    · simpa [Prod.snd_sum, blockPairLM] using hg
  · rintro ⟨s, c, rfl⟩
    exact ⟨s, c, by simp [Prod.fst_sum, blockPairLM], by simp [Prod.snd_sum, blockPairLM]⟩

theorem sum_block_mask (B : EnergyBlocks N L a) (hB : SpectralBlocks B)
    (ϑ : R3) (s t : Finset ℕ) (hst : s ⊆ t) (c : (k : ℕ) → Fin (B.size k) → ℂ) :
    (∑ k ∈ t, blockPairLM B hB ϑ k (if k ∈ s then c k else 0)) =
      ∑ k ∈ s, blockPairLM B hB ϑ k (c k) := by
  classical
  calc
    _ = ∑ k ∈ s, blockPairLM B hB ϑ k (if k ∈ s then c k else 0) :=
      (Finset.sum_subset hst (fun k _ hk => by simp [hk])).symm
    _ = _ := Finset.sum_congr rfl (fun k hk => by simp [hk])

def finiteBlockSubmodule (B : EnergyBlocks N L a) (hB : SpectralBlocks B) (ϑ : R3) :
    Submodule ℂ (torusSpace N L a × torusSpace N L a) where
  carrier := finiteBlockGraph B ϑ
  zero_mem' := (finiteBlockGraph_iff_sum B hB ϑ 0).2 ⟨∅, 0, by simp⟩
  add_mem' := by
    classical
    intro x y hx hy
    obtain ⟨s, c, rfl⟩ := (finiteBlockGraph_iff_sum B hB ϑ x).1 hx
    obtain ⟨t, d, rfl⟩ := (finiteBlockGraph_iff_sum B hB ϑ y).1 hy
    apply (finiteBlockGraph_iff_sum B hB ϑ _).2
    refine ⟨s ∪ t, fun k => (if k ∈ s then c k else 0) +
      (if k ∈ t then d k else 0), ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [sum_block_mask B hB ϑ s (s ∪ t) Finset.subset_union_left,
      sum_block_mask B hB ϑ t (s ∪ t) Finset.subset_union_right]
  smul_mem' := by
    intro z x hx
    obtain ⟨s, c, rfl⟩ := (finiteBlockGraph_iff_sum B hB ϑ x).1 hx
    apply (finiteBlockGraph_iff_sum B hB ϑ _).2
    exact ⟨s, fun k => z • c k, by simp only [map_smul, Finset.smul_sum]⟩

theorem block_pair_mem (B : EnergyBlocks N L a) (hB : SpectralBlocks B)
    (ϑ : R3) (k c) : blockPairLM B hB ϑ k c ∈ finiteBlockGraph B ϑ := by
  classical
  exact (finiteBlockGraph_iff_sum B hB ϑ _).2 ⟨{k}, fun l =>
    if h : l = k then h.symm ▸ c else 0, by simp⟩

theorem finiteBlockGraph_dense (B : EnergyBlocks N L a) (hB : SpectralBlocks B)
    (ϑ : R3) : Dense (Prod.fst '' finiteBlockGraph B ϑ) := by
  let S := (finiteBlockSubmodule B hB ϑ).map
    (LinearMap.fst ℂ (torusSpace N L a) (torusSpace N L a))
  have hS : (S : Set _) = Prod.fst '' finiteBlockGraph B ϑ := by
    ext x
    rfl
  rw [← hS]
  apply IsInducing.subtypeVal.dense_iff.mpr
  intro x
  have hspan : Submodule.span ℂ (Set.range (fun i : Σ k, Fin (B.size k) =>
      scalar (B.vector i.1 i.2))) ≤ S.map (torusSpace N L a).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨k, i⟩, rfl⟩
    refine ⟨blockPhysicalLM B hB k (Pi.single i 1), ?_, blockScalar_single B k i⟩
    exact ⟨blockPairLM B hB ϑ k (Pi.single i 1), block_pair_mem B hB ϑ k _, rfl⟩
  have hx : (x : TorusL2 N L) ∈
      (Submodule.span ℂ (Set.range (fun i : Σ k, Fin (B.size k) =>
        scalar (B.vector i.1 i.2)))).topologicalClosure := by
    rw [hB.2.2.2.2.1]
    exact x.property
  exact closure_mono hspan hx

end SFLean.Full.W.WRX005
