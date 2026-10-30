module

public import SFLean.Full.Normal.BridgeNodes
public import SFLean.Full.Winding.KernelNodes
public import SFLean.W.CYW004.Partition
public import SFLean.W.PATH009.GaussianLattice
public import SFLean.W.PATH013.Domains
public import SFLean.W.PATH020.HeadTail
public import SFLean.W.PATH021.SeriesSmallBall
public import SFLean.W.PATH022.Head
public import SFLean.W.PATH022.Tail
public import SFLean.W.PATH023.NormalizerPositive
public import SFLean.W.PATH024.Normalizer
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace SFLean.Full.W.NIX001
open SFLean.Full.Defs.Paths

theorem bridge_small_ball : BridgeSmallBallStatement :=
  assemble_small_ball OAIBridge.gaussian_series
    PATH022.SeriesTailControlStatement_holds
    PATH022.SeriesHeadSmallStatement_holds
    PATH020.SeriesHeadTailIndependentStatement_holds
    PATH021.SeriesSmallBallStatement_holds

theorem partition_regular (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (ha : 0 < a) (hne : (allowed N L a).Nonempty) :
    partition N L a β ≠ 0 ∧ partition N L a β ≠ ⊤ := by
  by_cases hN : N = 0
  · subst N
    rw [CYW004.ZeroParticlePartitionStatement_holds L a β]
    exact ⟨one_ne_zero, ENNReal.one_ne_top⟩
  · have hstd : SFLean.Full.Winding.Std N L a := ⟨Nat.one_le_iff_ne_zero.mpr hN, ha, hne⟩
    exact ⟨PATH023.NormalizerPositiveStatement_holds
        PATH013.DomainMeasurableStatement_holds bridge_small_ball N L a β hstd,
      PATH024.NormalizerFiniteStatement_holds
        PATH009.GaussianLatticeBoundStatement_holds OAIBridge.euclidean_endpoint N L a β hstd⟩

theorem PathProbabilityStatement_holds : SFLean.Full.Normal.PathProbabilityStatement := by
  intro N L a β ha hne
  obtain ⟨hz, hf⟩ := partition_regular N L a β ha hne
  exact SFLean.Full.Winding.bose_probability N L a β hz hf

theorem path_trace_zero (L : Length) (a : ℝ) (β : Duration) :
    SFLean.Full.Normal.canonicalHeat 0 L a β.val = partition 0 L a β := by
  rw [CYW004.ZeroParticlePartitionStatement_holds L a β]
  simp [SFLean.Full.Normal.canonicalHeat]

end SFLean.Full.W.NIX001
