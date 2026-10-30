module

public import SFLean.Full.Contrib.ACAL.LowReduction
public import SFLean.Full.Contrib.SUPC.Residuals

@[expose] public section

namespace SFLean.Full.Contrib.CCAL

/-- These existing contracts already quantify over both physical geometries. -/
def TiltPositionStatement : Prop := ACAL.TiltPositionStatement
def WeakBasisStatement : Prop := ACAL.WeakBasisStatement
def MinmaxIdentificationStatement : Prop := ACAL.MinmaxIdentificationStatement
def HeatComparisonStatement : Prop := ACAL.HeatComparisonStatement
def GibbsStateStatement : Prop := ACAL.GibbsStateStatement
def GibbsEqualityStatement : Prop := ACAL.GibbsEqualityStatement
def NormalizedInsertionStatement : Prop := ACAL.NormalizedInsertionStatement
def FourierFramesStatement : Prop := ACAL.FourierFramesStatement
def NonzeroSectorsStatement : Prop := ACAL.NonzeroSectorsStatement
def InsertionTraceStatement : Prop := ACAL.InsertionTraceStatement
def OneParticleHeatStatement : Prop := ACAL.OneParticleHeatStatement
def IdealGrandStatement : Prop := ACAL.IdealGrandStatement
def EntropyFromGrandStatement : Prop := ACAL.EntropyFromGrandStatement
def CoordinateMarginalsStatement : Prop := ACAL.CoordinateMarginalsStatement
def CoordinateSSAStatement : Prop := ACAL.CoordinateSSAStatement
def MarginalEntropyStatement : Prop := ACAL.MarginalEntropyStatement
def CentralBumpStatement : Prop := ACAL.CentralBumpStatement
def RemovalProfilesStatement : Prop := ACAL.RemovalProfilesStatement
def FillingOrbitalsStatement : Prop := ACAL.FillingOrbitalsStatement
def FillingVectorsStatement : Prop := ACAL.FillingVectorsStatement
def FillingMapStatement : Prop := ACAL.FillingMapStatement
def FillingSpectrumStatement : Prop := ACAL.FillingSpectrumStatement
def ColorSpectralizationStatement : Prop := ACAL.ColorSpectralizationStatement
def ColorMarginalDomainsStatement : Prop := ACAL.ColorMarginalDomainsStatement
def ColorEnergyStatement : Prop := ACAL.ColorEnergyStatement
def ColorEntropyStatement : Prop := ACAL.ColorEntropyStatement
def TwoColorStatement : Prop := ACAL.TwoColorStatement
def ShortageLocalizationStatement : Prop := ACAL.ShortageLocalizationStatement
def HalfKernelStatement : Prop := ACAL.HalfKernelStatement
def MultiplierDomainStatement : Prop := ACAL.MultiplierDomainStatement
def TiltStatesStatement : Prop := ACAL.TiltStatesStatement
def TiltFiniteEnergyStatement : Prop := ACAL.TiltFiniteEnergyStatement
def SquareRootSpectrumStatement : Prop := ACAL.SquareRootSpectrumStatement
def WeakProductStatement : Prop := ACAL.WeakProductStatement
def TiltEnergyStatement : Prop := ACAL.TiltEnergyStatement
def SimpleMixtureStatement : Prop := ACAL.SimpleMixtureStatement
def CompanionSimpleStatesStatement : Prop := ACAL.CompanionSimpleStatesStatement
def CompanionLowerSemicontinuityStatement : Prop := ACAL.CompanionLowerSemicontinuityStatement
def SimpleApproximationStatement : Prop := ACAL.SimpleApproximationStatement
def ShortageDifferentialStatement : Prop := ACAL.ShortageDifferentialStatement
def ShellMasksStatement : Prop := ACAL.ShellMasksStatement
def LatticeWeightsStatement : Prop := ACAL.LatticeWeightsStatement
def ShellPenaltyStatement : Prop := ACAL.ShellPenaltyStatement
def ShellAverageStatement : Prop := ACAL.ShellAverageStatement
def SquareCompletionStatement : Prop := ACAL.SquareCompletionStatement
def SpatialObservablesStatement : Prop := ACAL.SpatialObservablesStatement
def CloseComparisonStatement : Prop := ACAL.CloseComparisonStatement
def CloseGradientStatement : Prop := ACAL.CloseGradientStatement
def CloseTiltStatement : Prop := ACAL.CloseTiltStatement
def CloseMomentStatement : Prop := ACAL.CloseMomentStatement

end SFLean.Full.Contrib.CCAL
