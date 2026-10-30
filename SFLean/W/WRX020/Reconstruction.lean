module

public import SFLean.W.WRX020.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.W.WRX020

open SFLean.Full.Operators SFLean.Full.Response

theorem scalar_mem_physical {N : ℕ} {L : Length} {a : ℝ}
    (u : TorusJet N L) (hu : u ∈ torusFormDomain N L a) :
    scalar u ∈ physicalSpace (torusFormDomain N L a) := by
  exact subset_closure (Submodule.subset_span ⟨u, hu, rfl⟩)

theorem energyVectors_translation {N : ℕ} {L : Length} {a e : ℝ}
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L)
    (hUC : TranslationCommutes a U) (z : R3) (f : TorusL2 N L)
    (hf : f ∈ energyVectors N L a e) : U z f ∈ energyVectors N L a e := by
  obtain ⟨u, hu, hs, he⟩ := hf
  have hphys : f ∈ physicalSpace (torusFormDomain N L a) := by
    rw [← hs]
    exact scalar_mem_physical u hu
  let f₀ : torusSpace N L a := ⟨f, hphys⟩
  let g₀ : torusSpace N L a := (e : ℂ) • f₀
  have hgraph : (f₀, g₀) ∈ weakGraph (torusFormDomain N L a) kineticPair := by
    refine ⟨u, hu, hs, ?_⟩
    intro v hv
    simpa only [g₀, Submodule.coe_smul, f₀, inner_smul_right] using he v hv
  obtain ⟨f', g', hf', hg', hgraph'⟩ := hUC z f₀ g₀ hgraph
  obtain ⟨u', hu', hs', he'⟩ := hgraph'
  refine ⟨u', hu', hs'.trans hf', ?_⟩
  intro v hv
  rw [he' v hv, hg']
  change inner ℂ (scalar v) (U z ((e : ℂ) • f)) = _
  rw [map_smul, inner_smul_right]

theorem blockScalar_coefficient {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (hB : SpectralBlocks B) (k : ℕ)
    (c : Fin (B.size k) → ℂ) (i : Fin (B.size k)) :
    inner ℂ (scalar (B.vector k i)) (blockScalar B k c) = c i := by
  rw [scalar_blockJet]
  exact (block_orthonormal B hB k).inner_right_fintype c i

theorem translation_block_coefficients {N : ℕ} {L : Length} {a : ℝ}
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L)
    (B : EnergyBlocks N L a) (k : ℕ) (z : R3)
    (c : Fin (B.size k) → ℂ) (i : Fin (B.size k)) :
    inner ℂ (scalar (B.vector k i)) (U z (blockScalar B k c)) =
      (translationMatrix U B k z).mulVec c i := by
  rw [scalar_blockJet, map_sum]
  simp only [map_smul, inner_sum, inner_smul_right, translationMatrix,
    Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem translated_block_reconstruction {N : ℕ} {L : Length} {a : ℝ}
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L)
    (B : EnergyBlocks N L a) (hUC : TranslationCommutes a U)
    (hB : SpectralBlocks B) (k : ℕ) (z : R3) (c : Fin (B.size k) → ℂ) :
    U z (blockScalar B k c) =
      blockScalar B k ((translationMatrix U B k z).mulVec c) := by
  have he : blockScalar B k c ∈ energyVectors N L a (B.energy k) :=
    (hB.2.2.2.2.2.1 k).le ⟨c, rfl⟩
  have ht := energyVectors_translation U hUC z _ he
  rw [← hB.2.2.2.2.2.1 k] at ht
  obtain ⟨d, hd⟩ := ht
  have hc : d = (translationMatrix U B k z).mulVec c := by
    funext i
    rw [← blockScalar_coefficient B hB k d i, hd]
    exact translation_block_coefficients U B k z c i
  rw [← hd, hc]

theorem GeneratorBlockReconstructionStatement_holds :
    SFLean.Full.Response.GeneratorBlockReconstructionStatement := by
  intro N L a U B _hU hUC hB hexp k z c
  change U z (blockScalar B k c) =
    blockScalar B k ((NormedSpace.exp
      (-Complex.I • ∑ b : Fin 3, (z b : ℂ) • physicalMomentum B k b)).mulVec c)
  rw [← hexp k z]
  exact translated_block_reconstruction U B hUC hB k z c

end SFLean.Full.W.WRX020
