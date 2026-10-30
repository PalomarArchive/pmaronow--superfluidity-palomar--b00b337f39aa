module

public import SFLean.Full.Response.MomentumNodes
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.W.WRX015
open SFLean.Full.Response SFLean.Full.Operators SFLean.Full.Defs

theorem blockScalar_sum {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (k : ℕ) (c : Fin (B.size k) → ℂ) :
    blockScalar B k c = ∑ i, c i • scalar (B.vector k i) := by
  simp [blockScalar, blockJet, scalar, WithLp.ofLp_sum]

theorem block_orthonormal {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (hB : SpectralBlocks B) (k : ℕ) :
    Orthonormal ℂ (fun i => scalar (B.vector k i)) := by
  exact hB.2.2.2.1.comp (fun i => ⟨k, i⟩) (by intro i j h; simpa using h)

theorem blockScalar_coefficient {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (hB : SpectralBlocks B) (k : ℕ)
    (c : Fin (B.size k) → ℂ) (i : Fin (B.size k)) :
    inner ℂ (scalar (B.vector k i)) (blockScalar B k c) = c i := by
  rw [blockScalar_sum]
  exact (block_orthonormal B hB k).inner_right_fintype c i

theorem energyVectors_translate {N : ℕ} {L : Length} {a e : ℝ}
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L)
    (hUC : TranslationCommutes a U) (z : R3) {f : TorusL2 N L}
    (hf : f ∈ energyVectors N L a e) :
    U z f ∈ energyVectors N L a e := by
  rcases hf with ⟨u, hu, hscalar, he⟩
  have hphys : f ∈ physicalSpace (torusFormDomain N L a) :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, hscalar⟩)
  let f₀ : torusSpace N L a := ⟨f, hphys⟩
  let g₀ : torusSpace N L a := (e : ℂ) • f₀
  have hgraph : (f₀, g₀) ∈ weakGraph (torusFormDomain N L a) kineticPair := by
    refine ⟨u, hu, hscalar, ?_⟩
    intro v hv
    change kineticPair v u = inner ℂ (scalar v) ((e : ℂ) • f)
    rw [inner_smul_right]
    exact he v hv
  obtain ⟨f', g', hf', hg', u', hu', hs', he'⟩ := hUC z f₀ g₀ hgraph
  refine ⟨u', hu', hs'.trans hf', ?_⟩
  intro v hv
  rw [he' v hv, hg']
  change inner ℂ (scalar v) ((U z) ((e : ℂ) • f)) = _
  rw [map_smul, inner_smul_right]

theorem blockScalar_single {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (k : ℕ) (j : Fin (B.size k)) :
    blockScalar B k (Pi.single j 1) = scalar (B.vector k j) := by
  classical
  rw [blockScalar_sum]
  simp [Pi.single_apply]

theorem blockScalar_reconstruct {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (hB : SpectralBlocks B) (k : ℕ)
    {f : TorusL2 N L} (hf : f ∈ Set.range (blockScalar B k)) :
    blockScalar B k (fun i => inner ℂ (scalar (B.vector k i)) f) = f := by
  obtain ⟨c, rfl⟩ := hf
  congr 1
  funext i
  exact blockScalar_coefficient B hB k c i

theorem translation_block_mem {N : ℕ} {L : Length} {a : ℝ}
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L)
    (B : EnergyBlocks N L a) (hUC : TranslationCommutes a U)
    (hB : SpectralBlocks B) (k : ℕ) (z : R3) {f : TorusL2 N L}
    (hf : f ∈ Set.range (blockScalar B k)) :
    U z f ∈ Set.range (blockScalar B k) := by
  rw [hB.2.2.2.2.2.1 k] at hf ⊢
  exact energyVectors_translate U hUC z hf

theorem translation_column {N : ℕ} {L : Length} {a : ℝ}
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L)
    (B : EnergyBlocks N L a) (hUC : TranslationCommutes a U)
    (hB : SpectralBlocks B) (k : ℕ) (z : R3) (j : Fin (B.size k)) :
    U z (scalar (B.vector k j)) =
      ∑ i, translationMatrix U B k z i j • scalar (B.vector k i) := by
  have hf := translation_block_mem U B hUC hB k z
    (Set.mem_range.mpr ⟨Pi.single j 1, blockScalar_single B k j⟩)
  exact ((blockScalar_sum B k _).symm.trans (blockScalar_reconstruct B hB k hf)).symm

theorem RestrictedTranslationMatrixStatement_holds :
    SFLean.Full.Response.RestrictedTranslationMatrixStatement := by
  intro N L a U B hU hUC hB k
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    change inner ℂ (scalar (B.vector k i)) (U 0 (scalar (B.vector k j))) = _
    rw [hU.2.1]
    simpa only [Matrix.one_apply] using (orthonormal_iff_ite.mp (block_orthonormal B hB k) i j)
  · intro z w
    ext i j
    change inner ℂ (scalar (B.vector k i)) (U (z + w) (scalar (B.vector k j))) = _
    rw [hU.2.2.1, translation_column U B hUC hB k w j, map_sum]
    simp only [map_smul, inner_sum, inner_smul_right, Matrix.mul_apply, translationMatrix]
    apply Finset.sum_congr rfl
    intro l hl
    exact mul_comm _ _
  · intro z
    ext i j
    have h := (U z).inner_map_map (scalar (B.vector k i)) (scalar (B.vector k j))
    rw [translation_column U B hUC hB k z i, sum_inner] at h
    simpa only [inner_smul_left, Matrix.mul_apply, Matrix.conjTranspose_apply,
      translationMatrix, starRingEnd_apply, Matrix.one_apply,
      orthonormal_iff_ite.mp (block_orthonormal B hB k) i j] using h
  · intro i j
    exact continuous_const.inner (hU.2.2.2 (scalar (B.vector k j)))

end SFLean.Full.W.WRX015
