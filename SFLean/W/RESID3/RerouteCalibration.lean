module

public import SFLean.Full.Contrib.ACAL.Reduction
public import SFLean.W.ACAL02.Equilibrium
public import SFLean.W.ACAL06.TiltPosition
public import SFLean.W.ACAL17.OneParticleHeat
public import SFLean.W.ACAL18.IdealGrand
public import SFLean.W.ACAL19.EntropyFromGrand
public import SFLean.W.ACAL20.CoordinateMarginals
public import SFLean.W.ACAL21.CoordinateSSA
public import SFLean.W.ACAL22.MarginalEntropy
public import SFLean.W.ACAL23.GlobalKinetic
public import SFLean.W.ACAL25.RemovalProfiles
public import SFLean.W.ACAL26.FillingOrbitals
public import SFLean.W.ACAL27.FillingVectors
public import SFLean.W.ACAL28.FillingMap
public import SFLean.W.ACAL35.Result
public import SFLean.W.ACAL36.HalfKernel
public import SFLean.W.ACAL37.Close
public import SFLean.W.ACAL38.FiniteEnergy
public import SFLean.W.ACAL39.Reduction
public import SFLean.W.ACAL40.Domain
public import SFLean.W.ACAL42.TiltEnergy
public import SFLean.W.ACAL43.SimpleMixture
public import SFLean.W.ACAL45.LowerSemicontinuity
public import SFLean.W.ACAL47.ShortageDifferential
public import SFLean.W.ACAL50.ShellPenalty
public import SFLean.W.ACAL55.CloseGradient
public import SFLean.W.ACAL56.CloseTilt
public import SFLean.W.AFD04.Cell
public import SFLean.W.AFD35.ShellMasks
public import SFLean.W.AFD38.ShellAveraging
public import SFLean.W.AFD39.Weights
public import SFLean.W.AFD41.ExpectedSquare
public import SFLean.W.CLOSET.Adapters
public import SFLean.W.DEDUP.Basic
public import SFLean.W.DEDUP.Fourier
public import SFLean.W.DEDUP.Insertion
public import SFLean.W.DEDUP.Spatial
public import SFLean.W.DEDUP01.Basis
public import SFLean.W.DEDUP02.Comparison
public import SFLean.W.DEDUP03.CutoffMass
public import SFLean.W.DEDUP05.Insertion
public import SFLean.W.DEDUP06.Insertion
public import SFLean.W.DEDUP08.LowModes
public import SFLean.W.DEDUP09.PlaneWaveMaps
public import SFLean.W.DEDUP10.PlaneWaveBound
public import SFLean.W.DEDUP11.InsertionTrace
public import SFLean.W.DEDUP12.PositivePermutation
public import SFLean.W.DEDUP13.GibbsState
public import SFLean.W.DEDUP14.GibbsEquality
public import SFLean.W.DEDUP15.ColorSpectral
public import SFLean.W.DEDUP16.Assembly
public import SFLean.W.DEDUP17.ColorEnergy
public import SFLean.W.DEDUP18.ColorEntropy
public import SFLean.W.DEDUP19.Observables
public import SFLean.W.RESID.ConsumerAdapters
public import SFLean.W.RESID3.Reroute

@[expose] public section

namespace SFLean.Full.W.RESID3
open SFLean.Full.W.CLOSET

open SFLean.Full.Contrib

theorem SpatialCalibrationStatement_of_open
    (h03 : SFLean.Full.Contrib.ACAL17.OneParticleFiniteBridgeTraceStatement)
    (h04 : SFLean.Full.Contrib.DEDUP02.ContainerTensorHeatStatement)
    (h06 : SFLean.Full.Contrib.DEDUP.NormalizationGradientStatement)
    (h07 : SFLean.Full.Contrib.DEDUP06.InsertionProductRuleStatement)
    (h08 : SFLean.Full.Contrib.DEDUP06.NormalizationOrthogonalityStatement)
    (h01 : SFLean.Full.Contrib.DEDUP.FrameEnergyStatement)
    (h09 : SFLean.Full.Contrib.DEDUP12.LabelledKernelStatement)
    (h10 : SFLean.Full.Contrib.DEDUP12.SymmetricMinmaxTraceStatement)
    (h11 : SFLean.Full.Contrib.DEDUP12.DistinguishedMinmaxTraceStatement)
    (h05 : SFLean.Full.Contrib.ACAL19.BosonicHeatCompressionStatement)
    (h19 : SFLean.Full.Contrib.ACAL20.SliceKernelIdentificationStatement)
    (h20 : SFLean.Full.Contrib.ACAL21.TensorBasesStatement)
    (h21 : SFLean.Full.Contrib.ACAL21.MarginalCompositionStatement)
    (h22 : SFLean.Full.Contrib.ACAL21.ProductKernelTraceStatement)
    (h23 : SFLean.Full.Contrib.ACAL28.SeparatedTensorDomainStatement)
    (h12 : SFLean.Full.Contrib.DEDUP16.InsideSliceDomainStatement)
    (h13 : SFLean.Full.Contrib.DEDUP16.OutsideSliceDomainStatement)
    (h14 : SFLean.Full.Contrib.DEDUP16.ColorSlicePairingStatement)
    (h15 : SFLean.Full.Contrib.DEDUP17.SectorKineticReadoutStatement)
    (h16 : SFLean.Full.Contrib.AFD28.KernelPositionMarginalStatement)
    (h17 : SFLean.Full.Contrib.DEDUP18.ColorRegisterDilationStatement)
    (h18 : SFLean.Full.Contrib.DEDUP18.ColorPartialTraceStatement)
    (h24 : SFLean.Full.Contrib.ACAL37.CovarianceKernelStatement)
    (h25 : SFLean.Full.Contrib.RESID05.GibbsRootJetSummabilityStatement)
    (h26 : SFLean.Full.Contrib.ACAL38.MultiplierKernelTraceBoundStatement)
    (h27 : SFLean.Full.Contrib.ACAL38.HalfKernelSandwichTraceBoundStatement)
    (h28 : SFLean.Full.Contrib.ACAL39.SandwichIntegralStatement)
    (h29 : SFLean.Full.Contrib.ACAL42.KernelEnsembleEnergyStatement)
    (h30 : SFLean.Full.Contrib.ACAL42.KernelEnsemblePositionStatement)
    (h31 : SFLean.Full.Contrib.ACAL42.CompanionEnergyStatement)
    (h32 : SFLean.Full.Contrib.ACAL43.PositionCellOperatorsStatement)
    (h33 : SFLean.Full.Contrib.ACAL43.CoordinateThermodynamicsStatement)
    (h34 : SFLean.Full.Contrib.ACAL44.HalfKernelColumnsStatement)
    (h35 : SFLean.Full.Contrib.ACAL44.CovarianceKernelStatement)
    (h36 : SFLean.Full.Contrib.ACAL45.KernelTraceConvergenceStatement)
    (h37 : SFLean.Full.Contrib.ACAL45.PhysicalGibbsRelativeIdentityStatement)
    (h38 : SFLean.Full.Contrib.ACAL50.ColorCellRetentionStatement)
    (h39 : SFLean.Full.Contrib.ACAL50.ColorCloseRetentionStatement)
    (h40 : SFLean.Full.Contrib.ACAL02.HalfKernelExpansionStatement)
    : SFLean.Full.Contrib.SUPT.SpatialCalibrationStatement := by
  have v0 : SFLean.Full.Contrib.ACAL.WeakBasisStatement := SFLean.Full.W.DEDUP01.WeakBasisStatement_holds
  have v2 : SFLean.Full.Contrib.ACAL.OneParticleHeatStatement := SFLean.Full.W.ACAL17.OneParticleHeatStatement_of_finiteBridgeTrace h03
  have v3 : SFLean.Full.Contrib.DEDUP02.ContainerOneParticleHeatStatement := SFLean.Full.W.DEDUP02.ContainerOneParticleHeatStatement_of_oneParticle v2
  have v5 : SFLean.Full.Contrib.AFD.HeatComparisonStatement := SFLean.Full.W.DEDUP02.HeatComparisonStatement_of_residuals v3 h04
  have v6 : SFLean.Full.Contrib.ACAL.HeatComparisonStatement := SFLean.Full.W.DEDUP.HeatComparisonStatement_of_afd v5
  have v7 : SFLean.Full.Contrib.ACAL.GibbsStateStatement := SFLean.Full.W.DEDUP13.GibbsStateStatement_holds
  have v8 : SFLean.Full.Contrib.ACAL.GibbsEqualityStatement := SFLean.Full.W.DEDUP14.GibbsEqualityStatement_holds
  have v9 : SFLean.Full.Contrib.DEDUP.CutoffMassStatement := SFLean.Full.W.DEDUP03.CutoffMassStatement_holds
  have v11 : SFLean.Full.Contrib.DEDUP.InsertionDomainStatement := SFLean.Full.W.DEDUP05.InsertionDomainStatement_holds
  have v14 : SFLean.Full.Contrib.DEDUP.NormalizedInsertionAssemblyStatement := SFLean.Full.W.DEDUP06.NormalizedInsertionAssemblyStatement_of_differential h07 h08
  have v15 : SFLean.Full.Contrib.AFD.NormalizedInsertionStatement := SFLean.Full.W.DEDUP.afd_NormalizedInsertionStatement_of_common v9 h06 v11 v14
  have v16 : SFLean.Full.Contrib.ACAL.NormalizedInsertionStatement := SFLean.Full.W.DEDUP.NormalizedInsertionStatement_of_afd v15
  have v17 : SFLean.Full.Contrib.DEDUP.LowModesStatement := SFLean.Full.W.DEDUP08.LowModesStatement_holds
  have v18 : SFLean.Full.Contrib.DEDUP.PlaneWaveMapsStatement := SFLean.Full.W.DEDUP09.PlaneWaveMapsStatement_holds
  have v19 : SFLean.Full.Contrib.DEDUP.PlaneWaveBoundStatement := SFLean.Full.W.DEDUP10.PlaneWaveBoundStatement_holds
  have v20 : SFLean.Full.Contrib.AFD.FourierFrameStatement := SFLean.Full.W.DEDUP.FourierFrameStatement_of_common v17 v18 v19
  have v22 : SFLean.Full.Contrib.AFD.FrameEnergyStatement := SFLean.Full.W.DEDUP.FrameEnergyStatement_of_common h01
  have v23 : SFLean.Full.Contrib.ACAL.FourierFramesStatement := SFLean.Full.W.DEDUP.FourierFramesStatement_of_afd v20 v22
  have v24 : SFLean.Full.Contrib.ACAL.NonzeroSectorsStatement := SFLean.Full.W.DEDUP.NonzeroSectorsStatement_holds
  have v25 : SFLean.Full.Contrib.ACAL.InsertionTraceStatement := SFLean.Full.W.DEDUP11.InsertionTraceStatement_holds
  have v29 : SFLean.Full.Contrib.ACAL.PositivePermutationStatement := SFLean.Full.W.DEDUP12.PositivePermutationStatement_of_residuals h09 h10 h11
  have v30 : SFLean.Full.Contrib.ACAL.IdealGrandStatement := SFLean.Full.W.ACAL18.IdealGrandStatement_holds
  have v32 : SFLean.Full.Contrib.ACAL.EntropyFromGrandStatement := SFLean.Full.W.ACAL19.EntropyFromGrandStatement_of_heatCompression h05
  have v34 : SFLean.Full.Contrib.ACAL.CoordinateMarginalsStatement := SFLean.Full.W.ACAL20.CoordinateMarginalsStatement_of_kernelIdentification h19
  have v38 : SFLean.Full.Contrib.ACAL.CoordinateSSAStatement := SFLean.Full.W.ACAL21.CoordinateSSAStatement_of_residuals h20 h21 h22
  have v39 : SFLean.Full.Contrib.ACAL.MarginalEntropyStatement := SFLean.Full.W.ACAL22.MarginalEntropyStatement_holds
  have v40 : SFLean.Full.Contrib.ACAL.GlobalKineticStatement := SFLean.Full.W.ACAL23.GlobalKineticStatement_holds
  have v41 : SFLean.Full.Contrib.ACAL.RemovalProfilesStatement := SFLean.Full.W.ACAL25.RemovalProfilesStatement_holds
  have v42 : SFLean.Full.Contrib.ACAL.FillingOrbitalsStatement := SFLean.Full.W.ACAL26.FillingOrbitalsStatement_holds
  have v43 : SFLean.Full.Contrib.ACAL.FillingVectorsStatement := SFLean.Full.W.ACAL27.FillingVectorsStatement_holds
  have v45 : SFLean.Full.Contrib.ACAL.FillingMapStatement := SFLean.Full.W.ACAL28.FillingMapStatement_of_tensorDomain h23
  have v46 : SFLean.Full.Contrib.ACAL.ColorSpectralizationStatement := SFLean.Full.W.DEDUP15.ColorSpectralizationStatement_holds
  have v50 : SFLean.Full.Contrib.DEDUP.ColorMarginalDomainsStatement := SFLean.Full.W.DEDUP16.ColorMarginalDomainsStatement_of_residuals h12 h13 h14
  have v51 : SFLean.Full.Contrib.ACAL.ColorMarginalDomainsStatement := SFLean.Full.W.DEDUP.ColorMarginalDomainsStatement_of_common v50
  have v54 : SFLean.Full.Contrib.ACAL.ColorEnergyStatement := SFLean.Full.W.DEDUP17.ColorEnergyStatement_of_readout_and_kernel_position h15 h16
  have v57 : SFLean.Full.Contrib.ACAL.ColorEntropyStatement := SFLean.Full.W.DEDUP18.ColorEntropyStatement_of_residuals h17 h18
  have v58 : SFLean.Full.Contrib.ACAL.ShortageLocalizationStatement := SFLean.Full.W.ACAL35.ShortageLocalizationStatement_of_deps v41
  have v59 : SFLean.Full.Contrib.ACAL36.DoubledTemperatureTraceStatement := SFLean.Full.W.CLOSET.DoubledTemperatureTraceStatement_of_heat v6
  have v60 : SFLean.Full.Contrib.ACAL.HalfKernelStatement := SFLean.Full.W.ACAL36.HalfKernelStatement_of_trace v59
  have v63 : SFLean.Full.Contrib.ACAL.TiltStatesStatement := SFLean.Full.W.RESID3.TiltStatesStatement_of_GibbsRootJetSummabilityStatement h24 h25
  have v66 : SFLean.Full.Contrib.ACAL.TiltFiniteEnergyStatement := SFLean.Full.W.ACAL38.TiltFiniteEnergyStatement_of_residuals h26 h27
  have v67 : SFLean.Full.Contrib.ACAL.MultiplierDomainStatement := SFLean.Full.W.ACAL40.MultiplierDomainStatement_holds
  have v69 : SFLean.Full.Contrib.ACAL.SquareRootSpectrumStatement := SFLean.Full.W.ACAL39.SquareRootSpectrumStatement_of_sandwichIntegral h28
  have v73 : SFLean.Full.Contrib.ACAL.TiltEnergyStatement := SFLean.Full.W.ACAL42.TiltEnergyStatement_of_residuals h29 h30 h31
  have v76 : SFLean.Full.Contrib.ACAL.SimpleMixtureStatement := SFLean.Full.W.ACAL43.SimpleMixtureStatement_of_residuals h32 h33
  have v79 : SFLean.Full.Contrib.ACAL.CompanionSimpleStatesStatement := SFLean.Full.W.RESID.CompanionSimpleStatesStatement_of_columns_and_kernel h34 h35
  have v82 : SFLean.Full.Contrib.ACAL.CompanionLowerSemicontinuityStatement := SFLean.Full.W.ACAL45.CompanionLowerSemicontinuityStatement_of_residuals h36 h37
  have v83 : SFLean.Full.Contrib.ACAL.TiltPositionStatement := SFLean.Full.W.ACAL06.TiltPositionStatement_holds
  have v84 : SFLean.Full.Contrib.ACAL.ShortageDifferentialStatement := SFLean.Full.W.ACAL47.ShortageDifferentialStatement_holds
  have v85 : SFLean.Full.Contrib.AFD.ShellMasksStatement := SFLean.Full.W.AFD35.ShellMasksStatement_holds
  have v86 : SFLean.Full.Contrib.ACAL.ShellMasksStatement := SFLean.Full.W.DEDUP.ShellMasksStatement_of_afd v85
  have v87 : SFLean.Full.Contrib.AFD.LatticeWeightsStatement := SFLean.Full.W.AFD39.LatticeWeightsStatement_holds
  have v88 : SFLean.Full.Contrib.ACAL.LatticeWeightsStatement := SFLean.Full.W.DEDUP.LatticeWeightsStatement_of_afd v87
  have v91 : SFLean.Full.Contrib.ACAL.ShellPenaltyStatement := SFLean.Full.W.ACAL50.ShellPenaltyStatement_of_retention h38 h39
  have v92 : SFLean.Full.Contrib.AFD.ShellAveragingStatement := SFLean.Full.W.AFD38.ShellAveragingStatement_holds
  have v93 : SFLean.Full.Contrib.ACAL.ShellAverageStatement := SFLean.Full.W.DEDUP.ShellAverageStatement_of_afd v92
  have v94 : SFLean.Full.Contrib.AFD.ExpectedSquareStatement := SFLean.Full.W.AFD41.ExpectedSquareStatement_holds
  have v95 : SFLean.Full.Contrib.ACAL.SquareCompletionStatement := SFLean.Full.W.DEDUP.SquareCompletionStatement_of_afd v94
  have v96 : SFLean.Full.Contrib.DEDUP.SpatialObservablesStatement := SFLean.Full.W.DEDUP19.SpatialObservablesStatement_holds
  have v97 : SFLean.Full.Contrib.ACAL.SpatialObservablesStatement := SFLean.Full.W.DEDUP.SpatialObservablesStatement_of_common v96
  have v98 : SFLean.Full.Contrib.ACAL.CloseGradientStatement := SFLean.Full.W.ACAL55.CloseGradientStatement_holds
  have v99 : SFLean.Full.Contrib.ACAL.CloseTiltStatement := SFLean.Full.W.ACAL56.CloseTiltStatement_holds
  have v101 : SFLean.Full.Contrib.ACAL.EquilibriumDictionaryStatement := SFLean.Full.W.ACAL02.EquilibriumDictionaryStatement_of_halfKernelExpansion h40
  have v102 : SFLean.Full.Contrib.AFD.CellDictionaryStatement := SFLean.Full.W.AFD04.CellDictionaryStatement_holds
  have v103 : SFLean.Full.Contrib.ACAL.CellDictionaryStatement := SFLean.Full.W.DEDUP.CellDictionaryStatement_of_afd v102
  exact SFLean.Full.Contrib.ACAL.spatialCalibration_of_leaves v0 v6 v7 v8 v16 v23 v24 v25 v29 v2 v30 v32 v34 v38 v39 v40 v41 v42 v43 v45 v46 v51 v54 v57 v58 v60 v63 v66 v67 v69 v73 v76 v79 v82 v83 v84 v86 v88 v91 v93 v95 v97 v98 v99 v101 v103

end SFLean.Full.W.RESID3
