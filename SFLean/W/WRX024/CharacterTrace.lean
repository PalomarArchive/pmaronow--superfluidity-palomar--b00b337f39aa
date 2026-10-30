module

public import SFLean.Full.Response.PathTraceNodes

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.WRX024
open SFLean.Full.Response SFLean.Full.Operators SFLean.Full.Defs

theorem blockScalar_sum {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (k : ℕ) (c : Fin (B.size k) → ℂ) :
    blockScalar B k c = ∑ i, c i • scalar (B.vector k i) := by
  simp [blockScalar, blockJet, scalar]

theorem blockScalar_single {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (k : ℕ) (i : Fin (B.size k)) :
    blockScalar B k (Pi.single i 1) = scalar (B.vector k i) := by
  classical
  simp [blockScalar_sum, Pi.single_apply]

theorem inner_blockScalar {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (hB : SpectralBlocks B) (k : ℕ) (i : Fin (B.size k)) (c : Fin (B.size k) → ℂ) :
    inner ℂ (scalar (B.vector k i)) (blockScalar B k c) = c i := by
  classical
  have ho := orthonormal_iff_ite.mp hB.2.2.2.1
  have hi (j : Fin (B.size k)) :
      inner ℂ (scalar (B.vector k i)) (scalar (B.vector k j)) =
        if i = j then 1 else 0 := by
    simpa using ho ⟨k, i⟩ ⟨k, j⟩
  simp [blockScalar_sum, inner_sum, inner_smul_right, hi]

theorem translation_diagonal {N : ℕ} {L : Length} {a : ℝ}
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L) (B : EnergyBlocks N L a)
    (hB : SpectralBlocks B) (hT : TranslationBlocks U B)
    (k : ℕ) (i : Fin (B.size k)) (v : R3) :
    inner ℂ (scalar (B.vector k i)) (U (-v) (scalar (B.vector k i))) =
      NormedSpace.exp (Complex.I • blockMomentum B k v) i i := by
  classical
  rw [← blockScalar_single B k i, hT, blockScalar_single, inner_blockScalar B hB]
  have hn : blockMomentum B k (-v) = -blockMomentum B k v := by
    simp [blockMomentum, Finset.sum_neg_distrib]
  simp [hn, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem TranslationCharacterTraceStatement_holds :
    SFLean.Full.Response.TranslationCharacterTraceStatement := by
  intro N L a U B β hB hT hflat v
  obtain ⟨hfinite, hsum⟩ := hflat v
  have hgroup : HasSum (overlapTraceTerm B β v)
      ((Paths.overlap N L a β v).toReal : ℂ) := by
    apply hsum.sigma
    intro k
    convert hasSum_fintype (fun i : Fin (B.size k) =>
      (Real.exp (-β.val * B.energy k) : ℂ) *
        inner ℂ (scalar (B.vector k i)) (U (-v) (scalar (B.vector k i)))) using 1
    simp only [overlapTraceTerm, Matrix.trace, Matrix.diag, ← Finset.mul_sum,
      translation_diagonal U B hB hT]
  exact ⟨hfinite, hgroup.summable, hgroup.tsum_eq.symm⟩

end SFLean.Full.W.WRX024
