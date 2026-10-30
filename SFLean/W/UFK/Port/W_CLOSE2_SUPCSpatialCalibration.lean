module

public import SFLean.W.CLOSE2.SUPCSpatialCalibration
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CFIX_Model
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_SUPC_Residuals
public import SFLean.W.UFK.Port.W_CFIX_Assembly
public import SFLean.W.UFK.Port.W_CFIX01_Equilibrium
public import SFLean.W.UFK.Port.W_CFIX02_Kernel

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CLOSE2


theorem P_W_CLOSE2_ContainerSpatialCalibrationStatement_of_open
    (O01 : _root_.SFLean.Full.Contrib.CCAL68.LabelledHalfRowsStatement)
    (O02 : _root_.SFLean.Full.Contrib.CCAL68.ProjectedHalfRowActionStatement)
    (O03 : _root_.SFLean.Full.Contrib.CCAL68.SymmetricSpectralRestrictionStatement)
    (O04 : _root_.SFLean.Full.Contrib.CCAL69.HalfKernelRowsStatement)
    (O05 : _root_.SFLean.Full.Contrib.CCAL69.OldLabelSpectrumStatement)
    (O06 : _root_.SFLean.Full.Contrib.CCAL69.ProjectedRowActionStatement)
    (O14 : _root_.SFLean.Full.Contrib.RESID407.LocalTensorCoreTestingStatement)
    (O15 : _root_.SFLean.Full.Contrib.RESID407.LocalTensorTotalStatement)
    (O16 : _root_.SFLean.Full.Contrib.RESID407.ZeroLocalTensorCoreStatement)
    (O17 : _root_.SFLean.Full.Contrib.RESID408.SelectedEvaluationStatement)
    (O21 : _root_.SFLean.Full.Contrib.RESID413.LocalBridgeEnergyRepresentationStatement)
    (O24 : _root_.SFLean.Full.Contrib.RESID5.KilledBridgeCompositionStatement)
    : SFLean.Full.Contrib.UFK.P_Contrib_SUPC_SpatialCalibrationStatement := by
  have r12 : _root_.SFLean.Full.Contrib.ACAL.WeakBasisStatement := _root_.SFLean.Full.W.DEDUP01.WeakBasisStatement_holds
  have r13 : _root_.SFLean.Full.Contrib.CCAL.WeakBasisStatement := _root_.SFLean.Full.W.CCAL.WeakBasisStatement_of_torus r12
  have r14 : _root_.SFLean.Full.Contrib.RESID202.OneParticleModeExistenceStatement := _root_.SFLean.Full.W.RESID320.OneParticleModeExistenceStatement_holds
  have r15 : _root_.SFLean.Full.Contrib.RESID4.LocalBridgeConvolutionStatement := _root_.SFLean.Full.W.RESID5.RESID4_LocalBridgeConvolutionStatement_of_KilledBridgeCompositionStatement O24
  have r16 : _root_.SFLean.Full.Contrib.RESID4.LocalBridgeWeakActionStatement := _root_.SFLean.Full.W.RESID5.RESID4_LocalBridgeWeakActionStatement_of_LocalBridgeEnergyRepresentationStatement O21
  have r17 : _root_.SFLean.Full.Contrib.RESID202.OneParticleModeDiagonalStatement := _root_.SFLean.Full.W.RESID4.OneParticleModeDiagonalStatement_of_localBridgeHubs r15 r16
  have r18 : _root_.SFLean.Full.Contrib.ACAL17.OneParticleFiniteBridgeTraceStatement := _root_.SFLean.Full.W.RESID202.OneParticleFiniteBridgeTraceStatement_of_modes r14 r17
  have r19 : _root_.SFLean.Full.Contrib.DEDUP02.ContainerOneParticleHeatStatement := _root_.SFLean.Full.W.RESID2.ContainerOneParticleHeatStatement_of_OneParticleFiniteBridgeTraceStatement r18
  have r20 : _root_.SFLean.Full.Contrib.DEDUP02.ContainerTensorHeatStatement := _root_.SFLean.Full.W.RESID4.ContainerTensorHeatStatement_holds
  have r21 : _root_.SFLean.Full.Contrib.AFD.HeatComparisonStatement := _root_.SFLean.Full.W.DEDUP02.HeatComparisonStatement_of_residuals r19 r20
  have r22 : _root_.SFLean.Full.Contrib.ACAL.HeatComparisonStatement := _root_.SFLean.Full.W.DEDUP.HeatComparisonStatement_of_afd r21
  have r23 : _root_.SFLean.Full.Contrib.CCAL.HeatComparisonStatement := _root_.SFLean.Full.W.CCAL.HeatComparisonStatement_of_torus r22
  have r24 : _root_.SFLean.Full.Contrib.ACAL.GibbsStateStatement := _root_.SFLean.Full.W.DEDUP13.GibbsStateStatement_holds
  have r25 : _root_.SFLean.Full.Contrib.CCAL.GibbsStateStatement := _root_.SFLean.Full.W.CCAL.GibbsStateStatement_of_torus r24
  have r26 : _root_.SFLean.Full.Contrib.ACAL.GibbsEqualityStatement := _root_.SFLean.Full.W.DEDUP14.GibbsEqualityStatement_holds
  have r27 : _root_.SFLean.Full.Contrib.CCAL.GibbsEqualityStatement := _root_.SFLean.Full.W.CCAL.GibbsEqualityStatement_of_torus r26
  have r28 : _root_.SFLean.Full.Contrib.DEDUP.CutoffMassStatement := _root_.SFLean.Full.W.DEDUP03.CutoffMassStatement_holds
  have r29 : _root_.SFLean.Full.Contrib.DEDUP.NormalizationGradientStatement := _root_.SFLean.Full.W.DEDUP04.NormalizationGradientStatement_holds
  have r30 : _root_.SFLean.Full.Contrib.DEDUP.InsertionDomainStatement := _root_.SFLean.Full.W.DEDUP05.InsertionDomainStatement_holds
  have r31 : _root_.SFLean.Full.Contrib.RESID2.ContainerInsertionProductRuleStatement := _root_.SFLean.Full.W.RESID3.RESID2_ContainerInsertionProductRuleStatement_holds
  have r32 : _root_.SFLean.Full.Contrib.DEDUP06.InsertionProductRuleStatement := _root_.SFLean.Full.W.RESID2.InsertionProductRuleStatement_of_ContainerInsertionProductRuleStatement r31
  have r33 : _root_.SFLean.Full.Contrib.RESID2.ContainerNormalizationOrthogonalityStatement := _root_.SFLean.Full.W.RESID3.RESID2_ContainerNormalizationOrthogonalityStatement_holds
  have r34 : _root_.SFLean.Full.Contrib.DEDUP06.NormalizationOrthogonalityStatement := _root_.SFLean.Full.W.RESID2.NormalizationOrthogonalityStatement_of_ContainerNormalizationOrthogonalityStatement r33
  have r35 : _root_.SFLean.Full.Contrib.DEDUP.NormalizedInsertionAssemblyStatement := _root_.SFLean.Full.W.DEDUP06.NormalizedInsertionAssemblyStatement_of_differential r32 r34
  have r36 : _root_.SFLean.Full.Contrib.AFD.NormalizedInsertionStatement := _root_.SFLean.Full.W.DEDUP.afd_NormalizedInsertionStatement_of_common r28 r29 r30 r35
  have r37 : _root_.SFLean.Full.Contrib.ACAL.NormalizedInsertionStatement := _root_.SFLean.Full.W.DEDUP.NormalizedInsertionStatement_of_afd r36
  have r38 : _root_.SFLean.Full.Contrib.CCAL.NormalizedInsertionStatement := _root_.SFLean.Full.W.CCAL.NormalizedInsertionStatement_of_torus r37
  have r39 : _root_.SFLean.Full.Contrib.DEDUP.LowModesStatement := _root_.SFLean.Full.W.DEDUP08.LowModesStatement_holds
  have r40 : _root_.SFLean.Full.Contrib.DEDUP.PlaneWaveMapsStatement := _root_.SFLean.Full.W.DEDUP09.PlaneWaveMapsStatement_holds
  have r41 : _root_.SFLean.Full.Contrib.DEDUP.PlaneWaveBoundStatement := _root_.SFLean.Full.W.DEDUP10.PlaneWaveBoundStatement_holds
  have r42 : _root_.SFLean.Full.Contrib.AFD.FourierFrameStatement := _root_.SFLean.Full.W.DEDUP.FourierFrameStatement_of_common r39 r40 r41
  have r43 : _root_.SFLean.Full.Contrib.DEDUP.FrameEnergyStatement := _root_.SFLean.Full.W.DEDUP07.FrameEnergyStatement_holds
  have r44 : _root_.SFLean.Full.Contrib.AFD.FrameEnergyStatement := _root_.SFLean.Full.W.DEDUP.FrameEnergyStatement_of_common r43
  have r45 : _root_.SFLean.Full.Contrib.ACAL.FourierFramesStatement := _root_.SFLean.Full.W.DEDUP.FourierFramesStatement_of_afd r42 r44
  have r46 : _root_.SFLean.Full.Contrib.CCAL.FourierFramesStatement := _root_.SFLean.Full.W.CCAL.FourierFramesStatement_of_torus r45
  have r47 : _root_.SFLean.Full.Contrib.ACAL.NonzeroSectorsStatement := _root_.SFLean.Full.W.DEDUP.NonzeroSectorsStatement_holds
  have r48 : _root_.SFLean.Full.Contrib.CCAL.NonzeroSectorsStatement := _root_.SFLean.Full.W.CCAL.NonzeroSectorsStatement_of_torus r47
  have r49 : _root_.SFLean.Full.Contrib.ACAL.InsertionTraceStatement := _root_.SFLean.Full.W.DEDUP11.InsertionTraceStatement_holds
  have r50 : _root_.SFLean.Full.Contrib.CCAL.InsertionTraceStatement := _root_.SFLean.Full.W.CCAL.InsertionTraceStatement_of_torus r49
  have r51 : SFLean.Full.Contrib.UFK.P_Contrib_CFIX_ContainerKernelStatementV3 := SFLean.Full.W.UFK.P_W_CFIX02_ContainerKernelStatementV3_holds
  have r52 : _root_.SFLean.Full.Contrib.CCAL.SymmetricTraceStatement := _root_.SFLean.Full.W.CFIX.SymmetricTraceStatement_of_residuals O03 O01 O02
  have r53 : _root_.SFLean.Full.Contrib.CCAL.DistinguishedTraceStatement := _root_.SFLean.Full.W.CFIX.DistinguishedTraceStatement_of_residuals O05 O04 O06
  have r54 : _root_.SFLean.Full.Contrib.ACAL.OneParticleHeatStatement := _root_.SFLean.Full.W.ACAL17.OneParticleHeatStatement_of_finiteBridgeTrace r18
  have r55 : _root_.SFLean.Full.Contrib.CCAL.OneParticleHeatStatement := _root_.SFLean.Full.W.CCAL.OneParticleHeatStatement_of_torus r54
  have r56 : _root_.SFLean.Full.Contrib.ACAL.IdealGrandStatement := _root_.SFLean.Full.W.ACAL18.IdealGrandStatement_holds
  have r57 : _root_.SFLean.Full.Contrib.CCAL.IdealGrandStatement := _root_.SFLean.Full.W.CCAL.IdealGrandStatement_of_torus r56
  have r58 : _root_.SFLean.Full.Contrib.RESID4.FreeTensorModesStatement := _root_.SFLean.Full.W.RESID5.RESID4_FreeTensorModesStatement_of_LocalTensorCoreTestingStatement_and_LocalTensorTotalStatement_and_ZeroLocalTensorCoreStatement O14 O15 O16
  have r59 : _root_.SFLean.Full.Contrib.RESID01.BoseSpectralExpansionStatement := _root_.SFLean.Full.W.RESID4.BoseSpectralExpansionStatement_of_FreeTensorModesStatement r58
  have r60 : _root_.SFLean.Full.Contrib.ACAL19.BosonicHeatCompressionStatement := _root_.SFLean.Full.W.RESID01.BosonicHeatCompressionStatement_of_spectralExpansion r59
  have r61 : _root_.SFLean.Full.Contrib.ACAL.EntropyFromGrandStatement := _root_.SFLean.Full.W.ACAL19.EntropyFromGrandStatement_of_heatCompression r60
  have r62 : _root_.SFLean.Full.Contrib.CCAL.EntropyFromGrandStatement := _root_.SFLean.Full.W.CCAL.EntropyFromGrandStatement_of_torus r61
  have r63 : _root_.SFLean.Full.Contrib.ACAL20.SliceKernelIdentificationStatement := _root_.SFLean.Full.W.RESID203.SliceKernelIdentificationStatement_holds
  have r64 : _root_.SFLean.Full.Contrib.ACAL.CoordinateMarginalsStatement := _root_.SFLean.Full.W.ACAL20.CoordinateMarginalsStatement_of_kernelIdentification r63
  have r65 : _root_.SFLean.Full.Contrib.CCAL.CoordinateMarginalsStatement := _root_.SFLean.Full.W.CCAL.CoordinateMarginalsStatement_of_torus r64
  have r66 : _root_.SFLean.Full.Contrib.ACAL21.TensorBasesStatement := _root_.SFLean.Full.W.RESID204.TensorBasesStatement_holds
  have r67 : _root_.SFLean.Full.Contrib.ACAL21.MarginalCompositionStatement := _root_.SFLean.Full.W.RESID205.MarginalCompositionStatement_holds
  have r68 : _root_.SFLean.Full.Contrib.ACAL21.ProductKernelTraceStatement := _root_.SFLean.Full.W.RESID206.ProductKernelTraceStatement_holds
  have r69 : _root_.SFLean.Full.Contrib.ACAL.CoordinateSSAStatement := _root_.SFLean.Full.W.ACAL21.CoordinateSSAStatement_of_residuals r66 r67 r68
  have r70 : _root_.SFLean.Full.Contrib.CCAL.CoordinateSSAStatement := _root_.SFLean.Full.W.CCAL.CoordinateSSAStatement_of_torus r69
  have r71 : _root_.SFLean.Full.Contrib.ACAL.MarginalEntropyStatement := _root_.SFLean.Full.W.ACAL22.MarginalEntropyStatement_holds
  have r72 : _root_.SFLean.Full.Contrib.CCAL.MarginalEntropyStatement := _root_.SFLean.Full.W.CCAL.MarginalEntropyStatement_of_torus r71
  have r73 : _root_.SFLean.Full.Contrib.ACAL.RemovalProfilesStatement := _root_.SFLean.Full.W.ACAL25.RemovalProfilesStatement_holds
  have r74 : _root_.SFLean.Full.Contrib.CCAL.RemovalProfilesStatement := _root_.SFLean.Full.W.CCAL.RemovalProfilesStatement_of_torus r73
  have r75 : _root_.SFLean.Full.Contrib.ACAL.FillingOrbitalsStatement := _root_.SFLean.Full.W.ACAL26.FillingOrbitalsStatement_holds
  have r76 : _root_.SFLean.Full.Contrib.CCAL.FillingOrbitalsStatement := _root_.SFLean.Full.W.CCAL.FillingOrbitalsStatement_of_torus r75
  have r77 : _root_.SFLean.Full.Contrib.ACAL.FillingVectorsStatement := _root_.SFLean.Full.W.ACAL27.FillingVectorsStatement_holds
  have r78 : _root_.SFLean.Full.Contrib.CCAL.FillingVectorsStatement := _root_.SFLean.Full.W.CCAL.FillingVectorsStatement_of_torus r77
  have r79 : _root_.SFLean.Full.Contrib.ACAL28.SeparatedTensorDomainStatement := _root_.SFLean.Full.W.RESID207.SeparatedTensorDomainStatement_holds
  have r80 : _root_.SFLean.Full.Contrib.ACAL.FillingMapStatement := _root_.SFLean.Full.W.ACAL28.FillingMapStatement_of_tensorDomain r79
  have r81 : _root_.SFLean.Full.Contrib.CCAL.FillingMapStatement := _root_.SFLean.Full.W.CCAL.FillingMapStatement_of_torus r80
  have r82 : _root_.SFLean.Full.Contrib.ACAL.ColorSpectralizationStatement := _root_.SFLean.Full.W.DEDUP15.ColorSpectralizationStatement_holds
  have r83 : _root_.SFLean.Full.Contrib.CCAL.ColorSpectralizationStatement := _root_.SFLean.Full.W.CCAL.ColorSpectralizationStatement_of_torus r82
  have r84 : _root_.SFLean.Full.Contrib.RESID223.InsideMaskCoreApproximationStatement := _root_.SFLean.Full.W.RESID329.InsideMaskCoreApproximationStatement_holds
  have r85 : _root_.SFLean.Full.Contrib.CFD30.InsideCoreSlicesStatement := _root_.SFLean.Full.W.RESID3.InsideCoreSlicesStatement_of_InsideMaskCoreApproximationStatement r84
  have r86 : _root_.SFLean.Full.Contrib.CFD30.OutsideCoreSlicesStatement := _root_.SFLean.Full.W.RESID3.OutsideCoreSlicesStatement_holds
  have r87 : _root_.SFLean.Full.Contrib.DEDUP.ColorMarginalDomainsStatement := _root_.SFLean.Full.W.CFD30.ColorMarginalDomainsStatement_of_core_slices r85 r86
  have r88 : _root_.SFLean.Full.Contrib.ACAL.ColorMarginalDomainsStatement := _root_.SFLean.Full.W.DEDUP.ColorMarginalDomainsStatement_of_common r87
  have r89 : _root_.SFLean.Full.Contrib.CCAL.ColorMarginalDomainsStatement := _root_.SFLean.Full.W.CCAL.ColorMarginalDomainsStatement_of_torus r88
  have r90 : _root_.SFLean.Full.Contrib.AFD27.SectorKineticReadoutStatement := _root_.SFLean.Full.W.RESID3.SectorKineticReadoutStatement_holds
  have r91 : _root_.SFLean.Full.Contrib.RESID2.ContainerSectorKineticReadoutStatement := _root_.SFLean.Full.W.RESID3.RESID2_ContainerSectorKineticReadoutStatement_holds
  have r92 : _root_.SFLean.Full.Contrib.DEDUP17.SectorKineticReadoutStatement := _root_.SFLean.Full.W.RESID2.SectorKineticReadoutStatement_of_ContainerSectorKineticReadoutStatement r90 r91
  have r93 : _root_.SFLean.Full.Contrib.AFD28.KernelPositionMarginalStatement := _root_.SFLean.Full.W.RESID13.KernelPositionMarginalStatement_holds
  have r94 : _root_.SFLean.Full.Contrib.ACAL.ColorEnergyStatement := _root_.SFLean.Full.W.DEDUP17.ColorEnergyStatement_of_readout_and_kernel_position r92 r93
  have r95 : _root_.SFLean.Full.Contrib.CCAL.ColorEnergyStatement := _root_.SFLean.Full.W.CCAL.ColorEnergyStatement_of_torus r94
  have r96 : _root_.SFLean.Full.Contrib.AFD29.ColorDilationStatement := _root_.SFLean.Full.W.RESID14.ColorDilationStatement_holds
  have r97 : _root_.SFLean.Full.Contrib.RESID2.ContainerColorRegisterDilationStatement := _root_.SFLean.Full.W.RESID3.RESID2_ContainerColorRegisterDilationStatement_holds
  have r98 : _root_.SFLean.Full.Contrib.DEDUP18.ColorRegisterDilationStatement := _root_.SFLean.Full.W.RESID2.ColorRegisterDilationStatement_of_ContainerColorRegisterDilationStatement r96 r97
  have r99 : _root_.SFLean.Full.Contrib.AFD29.ColorPartialTraceStatement := _root_.SFLean.Full.W.RESID15.ColorPartialTraceStatement_holds
  have r100 : _root_.SFLean.Full.Contrib.RESID2.ContainerColorPartialTraceStatement := _root_.SFLean.Full.W.RESID3.RESID2_ContainerColorPartialTraceStatement_holds
  have r101 : _root_.SFLean.Full.Contrib.DEDUP18.ColorPartialTraceStatement := _root_.SFLean.Full.W.RESID2.ColorPartialTraceStatement_of_ContainerColorPartialTraceStatement r99 r100
  have r102 : _root_.SFLean.Full.Contrib.ACAL.ColorEntropyStatement := _root_.SFLean.Full.W.DEDUP18.ColorEntropyStatement_of_residuals r98 r101
  have r103 : _root_.SFLean.Full.Contrib.CCAL.ColorEntropyStatement := _root_.SFLean.Full.W.CCAL.ColorEntropyStatement_of_torus r102
  have r104 : _root_.SFLean.Full.Contrib.ACAL.ShortageLocalizationStatement := _root_.SFLean.Full.W.ACAL35.ShortageLocalizationStatement_of_deps r73
  have r105 : _root_.SFLean.Full.Contrib.CCAL.ShortageLocalizationStatement := _root_.SFLean.Full.W.CCAL.ShortageLocalizationStatement_of_torus r104
  have r106 : _root_.SFLean.Full.Contrib.ACAL36.DoubledTemperatureTraceStatement := _root_.SFLean.Full.W.RESID2.DoubledTemperatureTraceStatement_of_OneParticleFiniteBridgeTraceStatement_and_ContainerTensorHeatStatement r18 r20
  have r107 : _root_.SFLean.Full.Contrib.ACAL.HalfKernelStatement := _root_.SFLean.Full.W.ACAL36.HalfKernelStatement_of_trace r106
  have r108 : _root_.SFLean.Full.Contrib.CCAL.HalfKernelStatement := _root_.SFLean.Full.W.CCAL.HalfKernelStatement_of_torus r107
  have r109 : _root_.SFLean.Full.Contrib.ACAL.TiltStatesStatement := _root_.SFLean.Full.W.RESID5.TiltStatesStatement_holds
  have r110 : _root_.SFLean.Full.Contrib.CCAL.TiltStatesStatement := _root_.SFLean.Full.W.CCAL.TiltStatesStatement_of_torus r109
  have r111 : _root_.SFLean.Full.Contrib.ACAL38.MultiplierKernelTraceBoundStatement := _root_.SFLean.Full.W.RESID03.MultiplierKernelTraceBoundStatement_holds
  have r112 : _root_.SFLean.Full.Contrib.ACAL38.HalfKernelSandwichTraceBoundStatement := _root_.SFLean.Full.W.RESID02.HalfKernelSandwichTraceBoundStatement_holds
  have r113 : _root_.SFLean.Full.Contrib.ACAL.TiltFiniteEnergyStatement := _root_.SFLean.Full.W.ACAL38.TiltFiniteEnergyStatement_of_residuals r111 r112
  have r114 : _root_.SFLean.Full.Contrib.CCAL.TiltFiniteEnergyStatement := _root_.SFLean.Full.W.CCAL.TiltFiniteEnergyStatement_of_torus r113
  have r115 : _root_.SFLean.Full.Contrib.ACAL.MultiplierDomainStatement := _root_.SFLean.Full.W.ACAL40.MultiplierDomainStatement_holds
  have r116 : _root_.SFLean.Full.Contrib.CCAL.MultiplierDomainStatement := _root_.SFLean.Full.W.CCAL.MultiplierDomainStatement_of_torus r115
  have r117 : _root_.SFLean.Full.Contrib.ACAL.SquareRootSpectrumStatement := _root_.SFLean.Full.W.RESID210.SquareRootSpectrumStatement_holds
  have r118 : _root_.SFLean.Full.Contrib.CCAL.SquareRootSpectrumStatement := _root_.SFLean.Full.W.CCAL.SquareRootSpectrumStatement_of_torus r117
  have r119 : _root_.SFLean.Full.Contrib.ACAL42.KernelEnsembleEnergyStatement := _root_.SFLean.Full.W.RESID211.KernelEnsembleEnergyStatement_holds
  have r120 : _root_.SFLean.Full.Contrib.ACAL42.KernelEnsemblePositionStatement := _root_.SFLean.Full.W.RESID212.KernelEnsemblePositionStatement_holds
  have r121 : _root_.SFLean.Full.Contrib.ACAL42.CompanionEnergyStatement := _root_.SFLean.Full.W.RESID3.CompanionEnergyStatement_holds
  have r122 : _root_.SFLean.Full.Contrib.ACAL.TiltEnergyStatement := _root_.SFLean.Full.W.ACAL42.TiltEnergyStatement_of_residuals r119 r120 r121
  have r123 : _root_.SFLean.Full.Contrib.CCAL.TiltEnergyStatement := _root_.SFLean.Full.W.CCAL.TiltEnergyStatement_of_torus r122
  have r124 : _root_.SFLean.Full.Contrib.ACAL43.PositionCellOperatorsStatement := _root_.SFLean.Full.W.RESID214.PositionCellOperatorsStatement_holds
  have r125 : _root_.SFLean.Full.Contrib.ACAL43.CoordinateThermodynamicsStatement := _root_.SFLean.Full.W.RESID215.CoordinateThermodynamicsStatement_holds
  have r126 : _root_.SFLean.Full.Contrib.ACAL.SimpleMixtureStatement := _root_.SFLean.Full.W.ACAL43.SimpleMixtureStatement_of_residuals r124 r125
  have r127 : _root_.SFLean.Full.Contrib.CCAL.SimpleMixtureStatement := _root_.SFLean.Full.W.CCAL.SimpleMixtureStatement_of_torus r126
  have r128 : _root_.SFLean.Full.Contrib.RESID05.GibbsRootJetSummabilityStatement := _root_.SFLean.Full.W.RESID317.GibbsRootJetSummabilityStatement_holds
  have r129 : _root_.SFLean.Full.Contrib.RESID4.SelectedSeriesRegularityStatement := _root_.SFLean.Full.W.RESID5.RESID4_SelectedSeriesRegularityStatement_of_SelectedEvaluationStatement O17
  have r130 : _root_.SFLean.Full.Contrib.RESID05.NormalizedColumnMeasurabilityStatement := _root_.SFLean.Full.W.RESID4.NormalizedColumnMeasurabilityStatement_of_SelectedSeriesRegularityStatement r129
  have r131 : _root_.SFLean.Full.Contrib.ACAL44.HalfKernelColumnsStatement := _root_.SFLean.Full.W.RESID05.HalfKernelColumnsStatement_of_residuals r128 r130
  have r132 : _root_.SFLean.Full.Contrib.ACAL44.CovarianceKernelStatement := _root_.SFLean.Full.W.RESID04.CovarianceKernelStatement_holds
  have r133 : _root_.SFLean.Full.Contrib.ACAL.CompanionSimpleStatesStatement := _root_.SFLean.Full.W.RESID.CompanionSimpleStatesStatement_of_columns_and_kernel r131 r132
  have r134 : _root_.SFLean.Full.Contrib.CCAL.CompanionSimpleStatesStatement := _root_.SFLean.Full.W.CCAL.CompanionSimpleStatesStatement_of_torus r133
  have r135 : _root_.SFLean.Full.Contrib.ACAL45.KernelTraceConvergenceStatement := _root_.SFLean.Full.W.RESID216.KernelTraceConvergenceStatement_holds
  have r136 : _root_.SFLean.Full.Contrib.ACAL45.PhysicalGibbsRelativeIdentityStatement := _root_.SFLean.Full.W.RESID217.PhysicalGibbsRelativeIdentityStatement_holds
  have r137 : _root_.SFLean.Full.Contrib.ACAL.CompanionLowerSemicontinuityStatement := _root_.SFLean.Full.W.ACAL45.CompanionLowerSemicontinuityStatement_of_residuals r135 r136
  have r138 : _root_.SFLean.Full.Contrib.CCAL.CompanionLowerSemicontinuityStatement := _root_.SFLean.Full.W.CCAL.CompanionLowerSemicontinuityStatement_of_torus r137
  have r139 : _root_.SFLean.Full.Contrib.ACAL.TiltPositionStatement := _root_.SFLean.Full.W.ACAL06.TiltPositionStatement_holds
  have r140 : _root_.SFLean.Full.Contrib.CCAL.TiltPositionStatement := _root_.SFLean.Full.W.CCAL.TiltPositionStatement_of_torus r139
  have r141 : _root_.SFLean.Full.Contrib.ACAL.ShortageDifferentialStatement := _root_.SFLean.Full.W.ACAL47.ShortageDifferentialStatement_holds
  have r142 : _root_.SFLean.Full.Contrib.CCAL.ShortageDifferentialStatement := _root_.SFLean.Full.W.CCAL.ShortageDifferentialStatement_of_torus r141
  have r143 : _root_.SFLean.Full.Contrib.AFD.ShellMasksStatement := _root_.SFLean.Full.W.AFD35.ShellMasksStatement_holds
  have r144 : _root_.SFLean.Full.Contrib.ACAL.ShellMasksStatement := _root_.SFLean.Full.W.DEDUP.ShellMasksStatement_of_afd r143
  have r145 : _root_.SFLean.Full.Contrib.CCAL.ShellMasksStatement := _root_.SFLean.Full.W.CCAL.ShellMasksStatement_of_torus r144
  have r146 : _root_.SFLean.Full.Contrib.AFD.LatticeWeightsStatement := _root_.SFLean.Full.W.AFD39.LatticeWeightsStatement_holds
  have r147 : _root_.SFLean.Full.Contrib.ACAL.LatticeWeightsStatement := _root_.SFLean.Full.W.DEDUP.LatticeWeightsStatement_of_afd r146
  have r148 : _root_.SFLean.Full.Contrib.CCAL.LatticeWeightsStatement := _root_.SFLean.Full.W.CCAL.LatticeWeightsStatement_of_torus r147
  have r149 : _root_.SFLean.Full.Contrib.ACAL50.ColorCellRetentionStatement := _root_.SFLean.Full.W.RESID2.ColorCellRetentionStatement_holds
  have r150 : _root_.SFLean.Full.Contrib.ACAL50.ColorCloseRetentionStatement := _root_.SFLean.Full.W.RESID2.ColorCloseRetentionStatement_holds
  have r151 : _root_.SFLean.Full.Contrib.ACAL.ShellPenaltyStatement := _root_.SFLean.Full.W.ACAL50.ShellPenaltyStatement_of_retention r149 r150
  have r152 : _root_.SFLean.Full.Contrib.CCAL.ShellPenaltyStatement := _root_.SFLean.Full.W.CCAL.ShellPenaltyStatement_of_torus r151
  have r153 : _root_.SFLean.Full.Contrib.AFD.ShellAveragingStatement := _root_.SFLean.Full.W.AFD38.ShellAveragingStatement_holds
  have r154 : _root_.SFLean.Full.Contrib.ACAL.ShellAverageStatement := _root_.SFLean.Full.W.DEDUP.ShellAverageStatement_of_afd r153
  have r155 : _root_.SFLean.Full.Contrib.CCAL.ShellAverageStatement := _root_.SFLean.Full.W.CCAL.ShellAverageStatement_of_torus r154
  have r156 : _root_.SFLean.Full.Contrib.AFD.ExpectedSquareStatement := _root_.SFLean.Full.W.AFD41.ExpectedSquareStatement_holds
  have r157 : _root_.SFLean.Full.Contrib.ACAL.SquareCompletionStatement := _root_.SFLean.Full.W.DEDUP.SquareCompletionStatement_of_afd r156
  have r158 : _root_.SFLean.Full.Contrib.CCAL.SquareCompletionStatement := _root_.SFLean.Full.W.CCAL.SquareCompletionStatement_of_torus r157
  have r159 : _root_.SFLean.Full.Contrib.DEDUP.SpatialObservablesStatement := _root_.SFLean.Full.W.DEDUP19.SpatialObservablesStatement_holds
  have r160 : _root_.SFLean.Full.Contrib.ACAL.SpatialObservablesStatement := _root_.SFLean.Full.W.DEDUP.SpatialObservablesStatement_of_common r159
  have r161 : _root_.SFLean.Full.Contrib.CCAL.SpatialObservablesStatement := _root_.SFLean.Full.W.CCAL.SpatialObservablesStatement_of_torus r160
  have r162 : _root_.SFLean.Full.Contrib.ACAL.CloseGradientStatement := _root_.SFLean.Full.W.ACAL55.CloseGradientStatement_holds
  have r163 : _root_.SFLean.Full.Contrib.CCAL.CloseGradientStatement := _root_.SFLean.Full.W.CCAL.CloseGradientStatement_of_torus r162
  have r164 : _root_.SFLean.Full.Contrib.ACAL.CloseTiltStatement := _root_.SFLean.Full.W.ACAL56.CloseTiltStatement_holds
  have r165 : _root_.SFLean.Full.Contrib.CCAL.CloseTiltStatement := _root_.SFLean.Full.W.CCAL.CloseTiltStatement_of_torus r164
  have r166 : SFLean.Full.Contrib.UFK.P_Contrib_CFIX_EquilibriumDictionaryStatementV3 := SFLean.Full.W.UFK.P_W_CFIX01_EquilibriumDictionaryStatementV3_holds
  have r167 : SFLean.Full.Contrib.UFK.P_Contrib_SUPC_SpatialCalibrationStatement := SFLean.Full.W.UFK.P_W_CFIX_spatialCalibration_of_remaining_leaves_v3 r13 r23 r25 r27 r38 r46 r48 r50 r51 r52 r53 r55 r57 r62 r65 r70 r72 r74 r76 r78 r81 r83 r89 r95 r103 r105 r108 r110 r114 r116 r118 r123 r127 r134 r138 r140 r142 r145 r148 r152 r155 r158 r161 r163 r165 r166
  exact r167

end SFLean.Full.W.UFK
