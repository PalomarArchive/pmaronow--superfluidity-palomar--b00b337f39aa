module

public import SFLean.Full.Contrib.CCAL.Shared
public import SFLean.W.ACAL.Assemblies
public import SFLean.W.ACAL.SimpleLimit
public import SFLean.W.ACAL.Numerics
public import SFLean.W.ACAL.Bump

@[expose] public section

namespace SFLean.Full.W.CCAL
open SFLean.Full.Contrib

theorem TiltPositionStatement_of_torus (h : ACAL.TiltPositionStatement) : CCAL.TiltPositionStatement := h

theorem WeakBasisStatement_of_torus (h : ACAL.WeakBasisStatement) : CCAL.WeakBasisStatement := h

theorem MinmaxIdentificationStatement_of_torus (h : ACAL.MinmaxIdentificationStatement) : CCAL.MinmaxIdentificationStatement := h

theorem HeatComparisonStatement_of_torus (h : ACAL.HeatComparisonStatement) : CCAL.HeatComparisonStatement := h

theorem GibbsStateStatement_of_torus (h : ACAL.GibbsStateStatement) : CCAL.GibbsStateStatement := h

theorem GibbsEqualityStatement_of_torus (h : ACAL.GibbsEqualityStatement) : CCAL.GibbsEqualityStatement := h

theorem NormalizedInsertionStatement_of_torus (h : ACAL.NormalizedInsertionStatement) : CCAL.NormalizedInsertionStatement := h

theorem FourierFramesStatement_of_torus (h : ACAL.FourierFramesStatement) : CCAL.FourierFramesStatement := h

theorem NonzeroSectorsStatement_of_torus (h : ACAL.NonzeroSectorsStatement) : CCAL.NonzeroSectorsStatement := h

theorem InsertionTraceStatement_of_torus (h : ACAL.InsertionTraceStatement) : CCAL.InsertionTraceStatement := h


theorem OneParticleHeatStatement_of_torus (h : ACAL.OneParticleHeatStatement) : CCAL.OneParticleHeatStatement := h

theorem IdealGrandStatement_of_torus (h : ACAL.IdealGrandStatement) : CCAL.IdealGrandStatement := h

theorem EntropyFromGrandStatement_of_torus (h : ACAL.EntropyFromGrandStatement) : CCAL.EntropyFromGrandStatement := h

theorem CoordinateMarginalsStatement_of_torus (h : ACAL.CoordinateMarginalsStatement) : CCAL.CoordinateMarginalsStatement := h

theorem CoordinateSSAStatement_of_torus (h : ACAL.CoordinateSSAStatement) : CCAL.CoordinateSSAStatement := h

theorem MarginalEntropyStatement_of_torus (h : ACAL.MarginalEntropyStatement) : CCAL.MarginalEntropyStatement := h

theorem CentralBumpStatement_of_torus (h : ACAL.CentralBumpStatement) : CCAL.CentralBumpStatement := h

theorem RemovalProfilesStatement_of_torus (h : ACAL.RemovalProfilesStatement) : CCAL.RemovalProfilesStatement := h

theorem FillingOrbitalsStatement_of_torus (h : ACAL.FillingOrbitalsStatement) : CCAL.FillingOrbitalsStatement := h

theorem FillingVectorsStatement_of_torus (h : ACAL.FillingVectorsStatement) : CCAL.FillingVectorsStatement := h

theorem FillingMapStatement_of_torus (h : ACAL.FillingMapStatement) : CCAL.FillingMapStatement := h

theorem FillingSpectrumStatement_of_torus (h : ACAL.FillingSpectrumStatement) : CCAL.FillingSpectrumStatement := h

theorem ColorSpectralizationStatement_of_torus (h : ACAL.ColorSpectralizationStatement) : CCAL.ColorSpectralizationStatement := h

theorem ColorMarginalDomainsStatement_of_torus (h : ACAL.ColorMarginalDomainsStatement) : CCAL.ColorMarginalDomainsStatement := h

theorem ColorEnergyStatement_of_torus (h : ACAL.ColorEnergyStatement) : CCAL.ColorEnergyStatement := h

theorem ColorEntropyStatement_of_torus (h : ACAL.ColorEntropyStatement) : CCAL.ColorEntropyStatement := h

theorem TwoColorStatement_of_torus (h : ACAL.TwoColorStatement) : CCAL.TwoColorStatement := h

theorem ShortageLocalizationStatement_of_torus (h : ACAL.ShortageLocalizationStatement) : CCAL.ShortageLocalizationStatement := h

theorem HalfKernelStatement_of_torus (h : ACAL.HalfKernelStatement) : CCAL.HalfKernelStatement := h


theorem MultiplierDomainStatement_of_torus (h : ACAL.MultiplierDomainStatement) : CCAL.MultiplierDomainStatement := h

theorem TiltStatesStatement_of_torus (h : ACAL.TiltStatesStatement) : CCAL.TiltStatesStatement := h

theorem TiltFiniteEnergyStatement_of_torus (h : ACAL.TiltFiniteEnergyStatement) : CCAL.TiltFiniteEnergyStatement := h

theorem SquareRootSpectrumStatement_of_torus (h : ACAL.SquareRootSpectrumStatement) : CCAL.SquareRootSpectrumStatement := h

theorem WeakProductStatement_of_torus (h : ACAL.WeakProductStatement) : CCAL.WeakProductStatement := h

theorem TiltEnergyStatement_of_torus (h : ACAL.TiltEnergyStatement) : CCAL.TiltEnergyStatement := h

theorem SimpleMixtureStatement_of_torus (h : ACAL.SimpleMixtureStatement) : CCAL.SimpleMixtureStatement := h

theorem CompanionSimpleStatesStatement_of_torus (h : ACAL.CompanionSimpleStatesStatement) : CCAL.CompanionSimpleStatesStatement := h

theorem CompanionLowerSemicontinuityStatement_of_torus (h : ACAL.CompanionLowerSemicontinuityStatement) : CCAL.CompanionLowerSemicontinuityStatement := h

theorem SimpleApproximationStatement_of_torus (h : ACAL.SimpleApproximationStatement) : CCAL.SimpleApproximationStatement := h

theorem ShortageDifferentialStatement_of_torus (h : ACAL.ShortageDifferentialStatement) : CCAL.ShortageDifferentialStatement := h

theorem ShellMasksStatement_of_torus (h : ACAL.ShellMasksStatement) : CCAL.ShellMasksStatement := h

theorem LatticeWeightsStatement_of_torus (h : ACAL.LatticeWeightsStatement) : CCAL.LatticeWeightsStatement := h

theorem ShellPenaltyStatement_of_torus (h : ACAL.ShellPenaltyStatement) : CCAL.ShellPenaltyStatement := h

theorem ShellAverageStatement_of_torus (h : ACAL.ShellAverageStatement) : CCAL.ShellAverageStatement := h

theorem SquareCompletionStatement_of_torus (h : ACAL.SquareCompletionStatement) : CCAL.SquareCompletionStatement := h

theorem SpatialObservablesStatement_of_torus (h : ACAL.SpatialObservablesStatement) : CCAL.SpatialObservablesStatement := h

theorem CloseComparisonStatement_of_torus (h : ACAL.CloseComparisonStatement) : CCAL.CloseComparisonStatement := h

theorem CloseGradientStatement_of_torus (h : ACAL.CloseGradientStatement) : CCAL.CloseGradientStatement := h

theorem CloseTiltStatement_of_torus (h : ACAL.CloseTiltStatement) : CCAL.CloseTiltStatement := h

theorem CloseMomentStatement_of_torus (h : ACAL.CloseMomentStatement) : CCAL.CloseMomentStatement := h

theorem MinmaxIdentificationStatement_holds : CCAL.MinmaxIdentificationStatement :=
  SFLean.Full.W.ACAL.MinmaxIdentificationStatement_holds

theorem CentralBumpStatement_holds : CCAL.CentralBumpStatement :=
  SFLean.Full.W.ACAL.CentralBumpStatement_holds

theorem FillingSpectrumStatement_holds : CCAL.FillingSpectrumStatement :=
  SFLean.Full.W.ACAL.FillingSpectrumStatement_holds

theorem TwoColorStatement_holds : CCAL.TwoColorStatement :=
  SFLean.Full.W.ACAL.TwoColorStatement_holds

theorem WeakProductStatement_holds : CCAL.WeakProductStatement :=
  SFLean.Full.W.ACAL.WeakProductStatement_holds

theorem SimpleApproximationStatement_holds : CCAL.SimpleApproximationStatement :=
  SFLean.Full.W.ACAL.SimpleApproximationStatement_holds

theorem CloseComparisonStatement_holds : CCAL.CloseComparisonStatement :=
  SFLean.Full.W.ACAL.CloseComparisonStatement_holds

theorem CloseMomentStatement_holds : CCAL.CloseMomentStatement :=
  SFLean.Full.W.ACAL.CloseMomentStatement_holds

end SFLean.Full.W.CCAL
