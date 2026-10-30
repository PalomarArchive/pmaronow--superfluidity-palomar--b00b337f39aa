module

public import SFLean.Full.Contrib.ACAL.Dict

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.ACAL
open SFLean.Full.Thermal.Energy

/-- Existing spectral and insertion contracts, reused without changing their guards. -/
def WeakBasisStatement : Prop := ∀ p, SFLean.Full.Fix2.THM1.WeakEigenbasisStatementV2 p
def MinmaxIdentificationStatement : Prop :=
  ∀ p e, SFLean.Full.Thermal.Energy.MinmaxIdentificationStatement p e
def HeatComparisonStatement : Prop := SFLean.Full.Fix2.THM1.HeatComparisonStatementV2
def GibbsStateStatement : Prop := ∀ p d, SFLean.Full.Fix2.THM1.GibbsStateStatementV2 p d
def GibbsEqualityStatement : Prop := ∀ p d, SFLean.Full.Fix2.THM1.GibbsEqualityStatementV2 p d
def NormalizedInsertionStatement : Prop := SFLean.Full.Fix2.THM1.NormalizedInsertionStatementV2
def FourierFramesStatement : Prop :=
  NormalizedInsertionStatement → SFLean.Full.Fix2.THM1.FourierFrameStatementV2
def NonzeroSectorsStatement : Prop :=
  ∀ p c, SFLean.Full.Fix2.THM1.NonzeroSectorsStatementV2 p c
def InsertionTraceStatement : Prop :=
  WeakBasisStatement →
  ∀ p, SFLean.Full.Fix2.THM1.InsertionFrameTraceStatementV2 p
def PositivePermutationStatement : Prop :=
  WeakBasisStatement →
  SUPT.ScalarFKStatement → SUPT.ProductTraceStatement →
    ∀ p, SFLean.Full.Fix2.THM1.PositivePermutationStatementV2 p
def KineticEntropyStatement : Prop := SFLean.Full.Fix2.THM1.KineticEntropyStatementV2
def OneParticleHeatStatement : Prop := SFLean.Full.Fix2.THM1.OneParticleHeatStatementV2
def IdealGrandStatement : Prop :=
  OneParticleHeatStatement → SFLean.Full.Fix2.THM1.IdealGrandTraceStatementV2
def EntropyFromGrandStatement : Prop :=
  SFLean.Full.Fix2.THM1.IdealGrandTraceStatementV2 → KineticEntropyStatement
def CoordinateMarginalsStatement : Prop :=
  ∀ p, geometryValid p.geometry → RetainedMarginalStatement p
def CoordinateSSAStatement : Prop :=
  SUPT.EntropySSAStatement → ∀ p, geometryValid p.geometry → SSAStatement p
def MarginalEntropyStatement : Prop :=
  KineticEntropyStatement → CoordinateMarginalsStatement →
    (∀ p, geometryValid p.geometry → SSAStatement p) →
      ∀ p, SFLean.Full.Fix2.THM1.EntropyPerParticleStatementV2 p
def GlobalKineticStatement : Prop :=
  ∀ p, SFLean.Full.Fix2.THM1.TorusGlobalKineticStatementV2 p

end SFLean.Full.Contrib.ACAL
