module

public import SFLean.W.CLOSE2.Imports

@[expose] public section

namespace SFLean.Full.W.CLOSE2

theorem ContainerSpatialCalibrationStatement_of_open
    (O01 : SFLean.Full.Contrib.CCAL68.LabelledHalfRowsStatement)
    (O02 : SFLean.Full.Contrib.CCAL68.ProjectedHalfRowActionStatement)
    (O03 : SFLean.Full.Contrib.CCAL68.SymmetricSpectralRestrictionStatement)
    (O04 : SFLean.Full.Contrib.CCAL69.HalfKernelRowsStatement)
    (O05 : SFLean.Full.Contrib.CCAL69.OldLabelSpectrumStatement)
    (O06 : SFLean.Full.Contrib.CCAL69.ProjectedRowActionStatement)
    (O14 : SFLean.Full.Contrib.RESID407.LocalTensorCoreTestingStatement)
    (O15 : SFLean.Full.Contrib.RESID407.LocalTensorTotalStatement)
    (O16 : SFLean.Full.Contrib.RESID407.ZeroLocalTensorCoreStatement)
    (O17 : SFLean.Full.Contrib.RESID408.SelectedEvaluationStatement)
    (O21 : SFLean.Full.Contrib.RESID413.LocalBridgeEnergyRepresentationStatement)
    (O24 : SFLean.Full.Contrib.RESID5.KilledBridgeCompositionStatement)
    : SFLean.Full.Contrib.SUPC.SpatialCalibrationStatement := by
  have r12 : SFLean.Full.Contrib.ACAL.WeakBasisStatement := SFLean.Full.W.DEDUP01.WeakBasisStatement_holds
  have r13 : SFLean.Full.Contrib.CCAL.WeakBasisStatement := SFLean.Full.W.CCAL.WeakBasisStatement_of_torus r12
  have r14 : SFLean.Full.Contrib.RESID202.OneParticleModeExistenceStatement := SFLean.Full.W.RESID320.OneParticleModeExistenceStatement_holds
  have r15 : SFLean.Full.Contrib.RESID4.LocalBridgeConvolutionStatement := SFLean.Full.W.RESID5.RESID4_LocalBridgeConvolutionStatement_of_KilledBridgeCompositionStatement O24
  have r16 : SFLean.Full.Contrib.RESID4.LocalBridgeWeakActionStatement := SFLean.Full.W.RESID5.RESID4_LocalBridgeWeakActionStatement_of_LocalBridgeEnergyRepresentationStatement O21
  have r17 : SFLean.Full.Contrib.RESID202.OneParticleModeDiagonalStatement := SFLean.Full.W.RESID4.OneParticleModeDiagonalStatement_of_localBridgeHubs r15 r16
  have r18 : SFLean.Full.Contrib.ACAL17.OneParticleFiniteBridgeTraceStatement := SFLean.Full.W.RESID202.OneParticleFiniteBridgeTraceStatement_of_modes r14 r17
  have r19 : SFLean.Full.Contrib.DEDUP02.ContainerOneParticleHeatStatement := SFLean.Full.W.RESID2.ContainerOneParticleHeatStatement_of_OneParticleFiniteBridgeTraceStatement r18
  have r20 : SFLean.Full.Contrib.DEDUP02.ContainerTensorHeatStatement := SFLean.Full.W.RESID4.ContainerTensorHeatStatement_holds
  have r21 : SFLean.Full.Contrib.AFD.HeatComparisonStatement := SFLean.Full.W.DEDUP02.HeatComparisonStatement_of_residuals r19 r20
  have r22 : SFLean.Full.Contrib.ACAL.HeatComparisonStatement := SFLean.Full.W.DEDUP.HeatComparisonStatement_of_afd r21
  have r23 : SFLean.Full.Contrib.CCAL.HeatComparisonStatement := SFLean.Full.W.CCAL.HeatComparisonStatement_of_torus r22
  have r24 : SFLean.Full.Contrib.ACAL.GibbsStateStatement := SFLean.Full.W.DEDUP13.GibbsStateStatement_holds
  have r25 : SFLean.Full.Contrib.CCAL.GibbsStateStatement := SFLean.Full.W.CCAL.GibbsStateStatement_of_torus r24
  have r26 : SFLean.Full.Contrib.ACAL.GibbsEqualityStatement := SFLean.Full.W.DEDUP14.GibbsEqualityStatement_holds
  have r27 : SFLean.Full.Contrib.CCAL.GibbsEqualityStatement := SFLean.Full.W.CCAL.GibbsEqualityStatement_of_torus r26
  have r28 : SFLean.Full.Contrib.DEDUP.CutoffMassStatement := SFLean.Full.W.DEDUP03.CutoffMassStatement_holds
  have r29 : SFLean.Full.Contrib.DEDUP.NormalizationGradientStatement := SFLean.Full.W.DEDUP04.NormalizationGradientStatement_holds
  have r30 : SFLean.Full.Contrib.DEDUP.InsertionDomainStatement := SFLean.Full.W.DEDUP05.InsertionDomainStatement_holds
  have r31 : SFLean.Full.Contrib.RESID2.ContainerInsertionProductRuleStatement := SFLean.Full.W.RESID3.RESID2_ContainerInsertionProductRuleStatement_holds
  have r32 : SFLean.Full.Contrib.DEDUP06.InsertionProductRuleStatement := SFLean.Full.W.RESID2.InsertionProductRuleStatement_of_ContainerInsertionProductRuleStatement r31
  have r33 : SFLean.Full.Contrib.RESID2.ContainerNormalizationOrthogonalityStatement := SFLean.Full.W.RESID3.RESID2_ContainerNormalizationOrthogonalityStatement_holds
  have r34 : SFLean.Full.Contrib.DEDUP06.NormalizationOrthogonalityStatement := SFLean.Full.W.RESID2.NormalizationOrthogonalityStatement_of_ContainerNormalizationOrthogonalityStatement r33
  have r35 : SFLean.Full.Contrib.DEDUP.NormalizedInsertionAssemblyStatement := SFLean.Full.W.DEDUP06.NormalizedInsertionAssemblyStatement_of_differential r32 r34
  have r36 : SFLean.Full.Contrib.AFD.NormalizedInsertionStatement := SFLean.Full.W.DEDUP.afd_NormalizedInsertionStatement_of_common r28 r29 r30 r35
  have r37 : SFLean.Full.Contrib.ACAL.NormalizedInsertionStatement := SFLean.Full.W.DEDUP.NormalizedInsertionStatement_of_afd r36
  have r38 : SFLean.Full.Contrib.CCAL.NormalizedInsertionStatement := SFLean.Full.W.CCAL.NormalizedInsertionStatement_of_torus r37
  have r39 : SFLean.Full.Contrib.DEDUP.LowModesStatement := SFLean.Full.W.DEDUP08.LowModesStatement_holds
  have r40 : SFLean.Full.Contrib.DEDUP.PlaneWaveMapsStatement := SFLean.Full.W.DEDUP09.PlaneWaveMapsStatement_holds
  have r41 : SFLean.Full.Contrib.DEDUP.PlaneWaveBoundStatement := SFLean.Full.W.DEDUP10.PlaneWaveBoundStatement_holds
  have r42 : SFLean.Full.Contrib.AFD.FourierFrameStatement := SFLean.Full.W.DEDUP.FourierFrameStatement_of_common r39 r40 r41
  have r43 : SFLean.Full.Contrib.DEDUP.FrameEnergyStatement := SFLean.Full.W.DEDUP07.FrameEnergyStatement_holds
  have r44 : SFLean.Full.Contrib.AFD.FrameEnergyStatement := SFLean.Full.W.DEDUP.FrameEnergyStatement_of_common r43
  have r45 : SFLean.Full.Contrib.ACAL.FourierFramesStatement := SFLean.Full.W.DEDUP.FourierFramesStatement_of_afd r42 r44
  have r46 : SFLean.Full.Contrib.CCAL.FourierFramesStatement := SFLean.Full.W.CCAL.FourierFramesStatement_of_torus r45
  have r47 : SFLean.Full.Contrib.ACAL.NonzeroSectorsStatement := SFLean.Full.W.DEDUP.NonzeroSectorsStatement_holds
  have r48 : SFLean.Full.Contrib.CCAL.NonzeroSectorsStatement := SFLean.Full.W.CCAL.NonzeroSectorsStatement_of_torus r47
  have r49 : SFLean.Full.Contrib.ACAL.InsertionTraceStatement := SFLean.Full.W.DEDUP11.InsertionTraceStatement_holds
  have r50 : SFLean.Full.Contrib.CCAL.InsertionTraceStatement := SFLean.Full.W.CCAL.InsertionTraceStatement_of_torus r49
  have r51 : SFLean.Full.Contrib.CFIX.ContainerKernelStatementV3 := SFLean.Full.W.CFIX02.ContainerKernelStatementV3_holds
  have r52 : SFLean.Full.Contrib.CCAL.SymmetricTraceStatement := SFLean.Full.W.CFIX.SymmetricTraceStatement_of_residuals O03 O01 O02
  have r53 : SFLean.Full.Contrib.CCAL.DistinguishedTraceStatement := SFLean.Full.W.CFIX.DistinguishedTraceStatement_of_residuals O05 O04 O06
  have r54 : SFLean.Full.Contrib.ACAL.OneParticleHeatStatement := SFLean.Full.W.ACAL17.OneParticleHeatStatement_of_finiteBridgeTrace r18
  have r55 : SFLean.Full.Contrib.CCAL.OneParticleHeatStatement := SFLean.Full.W.CCAL.OneParticleHeatStatement_of_torus r54
  have r56 : SFLean.Full.Contrib.ACAL.IdealGrandStatement := SFLean.Full.W.ACAL18.IdealGrandStatement_holds
  have r57 : SFLean.Full.Contrib.CCAL.IdealGrandStatement := SFLean.Full.W.CCAL.IdealGrandStatement_of_torus r56
  have r58 : SFLean.Full.Contrib.RESID4.FreeTensorModesStatement := SFLean.Full.W.RESID5.RESID4_FreeTensorModesStatement_of_LocalTensorCoreTestingStatement_and_LocalTensorTotalStatement_and_ZeroLocalTensorCoreStatement O14 O15 O16
  have r59 : SFLean.Full.Contrib.RESID01.BoseSpectralExpansionStatement := SFLean.Full.W.RESID4.BoseSpectralExpansionStatement_of_FreeTensorModesStatement r58
  have r60 : SFLean.Full.Contrib.ACAL19.BosonicHeatCompressionStatement := SFLean.Full.W.RESID01.BosonicHeatCompressionStatement_of_spectralExpansion r59
  have r61 : SFLean.Full.Contrib.ACAL.EntropyFromGrandStatement := SFLean.Full.W.ACAL19.EntropyFromGrandStatement_of_heatCompression r60
  have r62 : SFLean.Full.Contrib.CCAL.EntropyFromGrandStatement := SFLean.Full.W.CCAL.EntropyFromGrandStatement_of_torus r61
  have r63 : SFLean.Full.Contrib.ACAL20.SliceKernelIdentificationStatement := SFLean.Full.W.RESID203.SliceKernelIdentificationStatement_holds
  have r64 : SFLean.Full.Contrib.ACAL.CoordinateMarginalsStatement := SFLean.Full.W.ACAL20.CoordinateMarginalsStatement_of_kernelIdentification r63
  have r65 : SFLean.Full.Contrib.CCAL.CoordinateMarginalsStatement := SFLean.Full.W.CCAL.CoordinateMarginalsStatement_of_torus r64
  have r66 : SFLean.Full.Contrib.ACAL21.TensorBasesStatement := SFLean.Full.W.RESID204.TensorBasesStatement_holds
  have r67 : SFLean.Full.Contrib.ACAL21.MarginalCompositionStatement := SFLean.Full.W.RESID205.MarginalCompositionStatement_holds
  have r68 : SFLean.Full.Contrib.ACAL21.ProductKernelTraceStatement := SFLean.Full.W.RESID206.ProductKernelTraceStatement_holds
  have r69 : SFLean.Full.Contrib.ACAL.CoordinateSSAStatement := SFLean.Full.W.ACAL21.CoordinateSSAStatement_of_residuals r66 r67 r68
  have r70 : SFLean.Full.Contrib.CCAL.CoordinateSSAStatement := SFLean.Full.W.CCAL.CoordinateSSAStatement_of_torus r69
  have r71 : SFLean.Full.Contrib.ACAL.MarginalEntropyStatement := SFLean.Full.W.ACAL22.MarginalEntropyStatement_holds
  have r72 : SFLean.Full.Contrib.CCAL.MarginalEntropyStatement := SFLean.Full.W.CCAL.MarginalEntropyStatement_of_torus r71
  have r73 : SFLean.Full.Contrib.ACAL.RemovalProfilesStatement := SFLean.Full.W.ACAL25.RemovalProfilesStatement_holds
  have r74 : SFLean.Full.Contrib.CCAL.RemovalProfilesStatement := SFLean.Full.W.CCAL.RemovalProfilesStatement_of_torus r73
  have r75 : SFLean.Full.Contrib.ACAL.FillingOrbitalsStatement := SFLean.Full.W.ACAL26.FillingOrbitalsStatement_holds
  have r76 : SFLean.Full.Contrib.CCAL.FillingOrbitalsStatement := SFLean.Full.W.CCAL.FillingOrbitalsStatement_of_torus r75
  have r77 : SFLean.Full.Contrib.ACAL.FillingVectorsStatement := SFLean.Full.W.ACAL27.FillingVectorsStatement_holds
  have r78 : SFLean.Full.Contrib.CCAL.FillingVectorsStatement := SFLean.Full.W.CCAL.FillingVectorsStatement_of_torus r77
  have r79 : SFLean.Full.Contrib.ACAL28.SeparatedTensorDomainStatement := SFLean.Full.W.RESID207.SeparatedTensorDomainStatement_holds
  have r80 : SFLean.Full.Contrib.ACAL.FillingMapStatement := SFLean.Full.W.ACAL28.FillingMapStatement_of_tensorDomain r79
  have r81 : SFLean.Full.Contrib.CCAL.FillingMapStatement := SFLean.Full.W.CCAL.FillingMapStatement_of_torus r80
  have r82 : SFLean.Full.Contrib.ACAL.ColorSpectralizationStatement := SFLean.Full.W.DEDUP15.ColorSpectralizationStatement_holds
  have r83 : SFLean.Full.Contrib.CCAL.ColorSpectralizationStatement := SFLean.Full.W.CCAL.ColorSpectralizationStatement_of_torus r82
  have r84 : SFLean.Full.Contrib.RESID223.InsideMaskCoreApproximationStatement := SFLean.Full.W.RESID329.InsideMaskCoreApproximationStatement_holds
  have r85 : SFLean.Full.Contrib.CFD30.InsideCoreSlicesStatement := SFLean.Full.W.RESID3.InsideCoreSlicesStatement_of_InsideMaskCoreApproximationStatement r84
  have r86 : SFLean.Full.Contrib.CFD30.OutsideCoreSlicesStatement := SFLean.Full.W.RESID3.OutsideCoreSlicesStatement_holds
  have r87 : SFLean.Full.Contrib.DEDUP.ColorMarginalDomainsStatement := SFLean.Full.W.CFD30.ColorMarginalDomainsStatement_of_core_slices r85 r86
  have r88 : SFLean.Full.Contrib.ACAL.ColorMarginalDomainsStatement := SFLean.Full.W.DEDUP.ColorMarginalDomainsStatement_of_common r87
  have r89 : SFLean.Full.Contrib.CCAL.ColorMarginalDomainsStatement := SFLean.Full.W.CCAL.ColorMarginalDomainsStatement_of_torus r88
  have r90 : SFLean.Full.Contrib.AFD27.SectorKineticReadoutStatement := SFLean.Full.W.RESID3.SectorKineticReadoutStatement_holds
  have r91 : SFLean.Full.Contrib.RESID2.ContainerSectorKineticReadoutStatement := SFLean.Full.W.RESID3.RESID2_ContainerSectorKineticReadoutStatement_holds
  have r92 : SFLean.Full.Contrib.DEDUP17.SectorKineticReadoutStatement := SFLean.Full.W.RESID2.SectorKineticReadoutStatement_of_ContainerSectorKineticReadoutStatement r90 r91
  have r93 : SFLean.Full.Contrib.AFD28.KernelPositionMarginalStatement := SFLean.Full.W.RESID13.KernelPositionMarginalStatement_holds
  have r94 : SFLean.Full.Contrib.ACAL.ColorEnergyStatement := SFLean.Full.W.DEDUP17.ColorEnergyStatement_of_readout_and_kernel_position r92 r93
  have r95 : SFLean.Full.Contrib.CCAL.ColorEnergyStatement := SFLean.Full.W.CCAL.ColorEnergyStatement_of_torus r94
  have r96 : SFLean.Full.Contrib.AFD29.ColorDilationStatement := SFLean.Full.W.RESID14.ColorDilationStatement_holds
  have r97 : SFLean.Full.Contrib.RESID2.ContainerColorRegisterDilationStatement := SFLean.Full.W.RESID3.RESID2_ContainerColorRegisterDilationStatement_holds
  have r98 : SFLean.Full.Contrib.DEDUP18.ColorRegisterDilationStatement := SFLean.Full.W.RESID2.ColorRegisterDilationStatement_of_ContainerColorRegisterDilationStatement r96 r97
  have r99 : SFLean.Full.Contrib.AFD29.ColorPartialTraceStatement := SFLean.Full.W.RESID15.ColorPartialTraceStatement_holds
  have r100 : SFLean.Full.Contrib.RESID2.ContainerColorPartialTraceStatement := SFLean.Full.W.RESID3.RESID2_ContainerColorPartialTraceStatement_holds
  have r101 : SFLean.Full.Contrib.DEDUP18.ColorPartialTraceStatement := SFLean.Full.W.RESID2.ColorPartialTraceStatement_of_ContainerColorPartialTraceStatement r99 r100
  have r102 : SFLean.Full.Contrib.ACAL.ColorEntropyStatement := SFLean.Full.W.DEDUP18.ColorEntropyStatement_of_residuals r98 r101
  have r103 : SFLean.Full.Contrib.CCAL.ColorEntropyStatement := SFLean.Full.W.CCAL.ColorEntropyStatement_of_torus r102
  have r104 : SFLean.Full.Contrib.ACAL.ShortageLocalizationStatement := SFLean.Full.W.ACAL35.ShortageLocalizationStatement_of_deps r73
  have r105 : SFLean.Full.Contrib.CCAL.ShortageLocalizationStatement := SFLean.Full.W.CCAL.ShortageLocalizationStatement_of_torus r104
  have r106 : SFLean.Full.Contrib.ACAL36.DoubledTemperatureTraceStatement := SFLean.Full.W.RESID2.DoubledTemperatureTraceStatement_of_OneParticleFiniteBridgeTraceStatement_and_ContainerTensorHeatStatement r18 r20
  have r107 : SFLean.Full.Contrib.ACAL.HalfKernelStatement := SFLean.Full.W.ACAL36.HalfKernelStatement_of_trace r106
  have r108 : SFLean.Full.Contrib.CCAL.HalfKernelStatement := SFLean.Full.W.CCAL.HalfKernelStatement_of_torus r107
  have r109 : SFLean.Full.Contrib.ACAL.TiltStatesStatement := SFLean.Full.W.RESID5.TiltStatesStatement_holds
  have r110 : SFLean.Full.Contrib.CCAL.TiltStatesStatement := SFLean.Full.W.CCAL.TiltStatesStatement_of_torus r109
  have r111 : SFLean.Full.Contrib.ACAL38.MultiplierKernelTraceBoundStatement := SFLean.Full.W.RESID03.MultiplierKernelTraceBoundStatement_holds
  have r112 : SFLean.Full.Contrib.ACAL38.HalfKernelSandwichTraceBoundStatement := SFLean.Full.W.RESID02.HalfKernelSandwichTraceBoundStatement_holds
  have r113 : SFLean.Full.Contrib.ACAL.TiltFiniteEnergyStatement := SFLean.Full.W.ACAL38.TiltFiniteEnergyStatement_of_residuals r111 r112
  have r114 : SFLean.Full.Contrib.CCAL.TiltFiniteEnergyStatement := SFLean.Full.W.CCAL.TiltFiniteEnergyStatement_of_torus r113
  have r115 : SFLean.Full.Contrib.ACAL.MultiplierDomainStatement := SFLean.Full.W.ACAL40.MultiplierDomainStatement_holds
  have r116 : SFLean.Full.Contrib.CCAL.MultiplierDomainStatement := SFLean.Full.W.CCAL.MultiplierDomainStatement_of_torus r115
  have r117 : SFLean.Full.Contrib.ACAL.SquareRootSpectrumStatement := SFLean.Full.W.RESID210.SquareRootSpectrumStatement_holds
  have r118 : SFLean.Full.Contrib.CCAL.SquareRootSpectrumStatement := SFLean.Full.W.CCAL.SquareRootSpectrumStatement_of_torus r117
  have r119 : SFLean.Full.Contrib.ACAL42.KernelEnsembleEnergyStatement := SFLean.Full.W.RESID211.KernelEnsembleEnergyStatement_holds
  have r120 : SFLean.Full.Contrib.ACAL42.KernelEnsemblePositionStatement := SFLean.Full.W.RESID212.KernelEnsemblePositionStatement_holds
  have r121 : SFLean.Full.Contrib.ACAL42.CompanionEnergyStatement := SFLean.Full.W.RESID3.CompanionEnergyStatement_holds
  have r122 : SFLean.Full.Contrib.ACAL.TiltEnergyStatement := SFLean.Full.W.ACAL42.TiltEnergyStatement_of_residuals r119 r120 r121
  have r123 : SFLean.Full.Contrib.CCAL.TiltEnergyStatement := SFLean.Full.W.CCAL.TiltEnergyStatement_of_torus r122
  have r124 : SFLean.Full.Contrib.ACAL43.PositionCellOperatorsStatement := SFLean.Full.W.RESID214.PositionCellOperatorsStatement_holds
  have r125 : SFLean.Full.Contrib.ACAL43.CoordinateThermodynamicsStatement := SFLean.Full.W.RESID215.CoordinateThermodynamicsStatement_holds
  have r126 : SFLean.Full.Contrib.ACAL.SimpleMixtureStatement := SFLean.Full.W.ACAL43.SimpleMixtureStatement_of_residuals r124 r125
  have r127 : SFLean.Full.Contrib.CCAL.SimpleMixtureStatement := SFLean.Full.W.CCAL.SimpleMixtureStatement_of_torus r126
  have r128 : SFLean.Full.Contrib.RESID05.GibbsRootJetSummabilityStatement := SFLean.Full.W.RESID317.GibbsRootJetSummabilityStatement_holds
  have r129 : SFLean.Full.Contrib.RESID4.SelectedSeriesRegularityStatement := SFLean.Full.W.RESID5.RESID4_SelectedSeriesRegularityStatement_of_SelectedEvaluationStatement O17
  have r130 : SFLean.Full.Contrib.RESID05.NormalizedColumnMeasurabilityStatement := SFLean.Full.W.RESID4.NormalizedColumnMeasurabilityStatement_of_SelectedSeriesRegularityStatement r129
  have r131 : SFLean.Full.Contrib.ACAL44.HalfKernelColumnsStatement := SFLean.Full.W.RESID05.HalfKernelColumnsStatement_of_residuals r128 r130
  have r132 : SFLean.Full.Contrib.ACAL44.CovarianceKernelStatement := SFLean.Full.W.RESID04.CovarianceKernelStatement_holds
  have r133 : SFLean.Full.Contrib.ACAL.CompanionSimpleStatesStatement := SFLean.Full.W.RESID.CompanionSimpleStatesStatement_of_columns_and_kernel r131 r132
  have r134 : SFLean.Full.Contrib.CCAL.CompanionSimpleStatesStatement := SFLean.Full.W.CCAL.CompanionSimpleStatesStatement_of_torus r133
  have r135 : SFLean.Full.Contrib.ACAL45.KernelTraceConvergenceStatement := SFLean.Full.W.RESID216.KernelTraceConvergenceStatement_holds
  have r136 : SFLean.Full.Contrib.ACAL45.PhysicalGibbsRelativeIdentityStatement := SFLean.Full.W.RESID217.PhysicalGibbsRelativeIdentityStatement_holds
  have r137 : SFLean.Full.Contrib.ACAL.CompanionLowerSemicontinuityStatement := SFLean.Full.W.ACAL45.CompanionLowerSemicontinuityStatement_of_residuals r135 r136
  have r138 : SFLean.Full.Contrib.CCAL.CompanionLowerSemicontinuityStatement := SFLean.Full.W.CCAL.CompanionLowerSemicontinuityStatement_of_torus r137
  have r139 : SFLean.Full.Contrib.ACAL.TiltPositionStatement := SFLean.Full.W.ACAL06.TiltPositionStatement_holds
  have r140 : SFLean.Full.Contrib.CCAL.TiltPositionStatement := SFLean.Full.W.CCAL.TiltPositionStatement_of_torus r139
  have r141 : SFLean.Full.Contrib.ACAL.ShortageDifferentialStatement := SFLean.Full.W.ACAL47.ShortageDifferentialStatement_holds
  have r142 : SFLean.Full.Contrib.CCAL.ShortageDifferentialStatement := SFLean.Full.W.CCAL.ShortageDifferentialStatement_of_torus r141
  have r143 : SFLean.Full.Contrib.AFD.ShellMasksStatement := SFLean.Full.W.AFD35.ShellMasksStatement_holds
  have r144 : SFLean.Full.Contrib.ACAL.ShellMasksStatement := SFLean.Full.W.DEDUP.ShellMasksStatement_of_afd r143
  have r145 : SFLean.Full.Contrib.CCAL.ShellMasksStatement := SFLean.Full.W.CCAL.ShellMasksStatement_of_torus r144
  have r146 : SFLean.Full.Contrib.AFD.LatticeWeightsStatement := SFLean.Full.W.AFD39.LatticeWeightsStatement_holds
  have r147 : SFLean.Full.Contrib.ACAL.LatticeWeightsStatement := SFLean.Full.W.DEDUP.LatticeWeightsStatement_of_afd r146
  have r148 : SFLean.Full.Contrib.CCAL.LatticeWeightsStatement := SFLean.Full.W.CCAL.LatticeWeightsStatement_of_torus r147
  have r149 : SFLean.Full.Contrib.ACAL50.ColorCellRetentionStatement := SFLean.Full.W.RESID2.ColorCellRetentionStatement_holds
  have r150 : SFLean.Full.Contrib.ACAL50.ColorCloseRetentionStatement := SFLean.Full.W.RESID2.ColorCloseRetentionStatement_holds
  have r151 : SFLean.Full.Contrib.ACAL.ShellPenaltyStatement := SFLean.Full.W.ACAL50.ShellPenaltyStatement_of_retention r149 r150
  have r152 : SFLean.Full.Contrib.CCAL.ShellPenaltyStatement := SFLean.Full.W.CCAL.ShellPenaltyStatement_of_torus r151
  have r153 : SFLean.Full.Contrib.AFD.ShellAveragingStatement := SFLean.Full.W.AFD38.ShellAveragingStatement_holds
  have r154 : SFLean.Full.Contrib.ACAL.ShellAverageStatement := SFLean.Full.W.DEDUP.ShellAverageStatement_of_afd r153
  have r155 : SFLean.Full.Contrib.CCAL.ShellAverageStatement := SFLean.Full.W.CCAL.ShellAverageStatement_of_torus r154
  have r156 : SFLean.Full.Contrib.AFD.ExpectedSquareStatement := SFLean.Full.W.AFD41.ExpectedSquareStatement_holds
  have r157 : SFLean.Full.Contrib.ACAL.SquareCompletionStatement := SFLean.Full.W.DEDUP.SquareCompletionStatement_of_afd r156
  have r158 : SFLean.Full.Contrib.CCAL.SquareCompletionStatement := SFLean.Full.W.CCAL.SquareCompletionStatement_of_torus r157
  have r159 : SFLean.Full.Contrib.DEDUP.SpatialObservablesStatement := SFLean.Full.W.DEDUP19.SpatialObservablesStatement_holds
  have r160 : SFLean.Full.Contrib.ACAL.SpatialObservablesStatement := SFLean.Full.W.DEDUP.SpatialObservablesStatement_of_common r159
  have r161 : SFLean.Full.Contrib.CCAL.SpatialObservablesStatement := SFLean.Full.W.CCAL.SpatialObservablesStatement_of_torus r160
  have r162 : SFLean.Full.Contrib.ACAL.CloseGradientStatement := SFLean.Full.W.ACAL55.CloseGradientStatement_holds
  have r163 : SFLean.Full.Contrib.CCAL.CloseGradientStatement := SFLean.Full.W.CCAL.CloseGradientStatement_of_torus r162
  have r164 : SFLean.Full.Contrib.ACAL.CloseTiltStatement := SFLean.Full.W.ACAL56.CloseTiltStatement_holds
  have r165 : SFLean.Full.Contrib.CCAL.CloseTiltStatement := SFLean.Full.W.CCAL.CloseTiltStatement_of_torus r164
  have r166 : SFLean.Full.Contrib.CFIX.EquilibriumDictionaryStatementV3 := SFLean.Full.W.CFIX01.EquilibriumDictionaryStatementV3_holds
  have r167 : SFLean.Full.Contrib.SUPC.SpatialCalibrationStatement := SFLean.Full.W.CFIX.spatialCalibration_of_remaining_leaves_v3 r13 r23 r25 r27 r38 r46 r48 r50 r51 r52 r53 r55 r57 r62 r65 r70 r72 r74 r76 r78 r81 r83 r89 r95 r103 r105 r108 r110 r114 r116 r118 r123 r127 r134 r138 r140 r142 r145 r148 r152 r155 r158 r161 r163 r165 r166
  exact r167

end SFLean.Full.W.CLOSE2
