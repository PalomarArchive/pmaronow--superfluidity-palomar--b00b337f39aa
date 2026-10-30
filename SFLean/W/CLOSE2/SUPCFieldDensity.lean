module

public import SFLean.W.CLOSE2.Imports

@[expose] public section

namespace SFLean.Full.W.CLOSE2

theorem ContainerFieldDensityStatement_of_open
    (O07 : SFLean.Full.Contrib.RESID401.NativeFamilyStatement)
    (O08 : SFLean.Full.Contrib.RESID401.NativeRowActionStatement)
    (O09 : SFLean.Full.Contrib.RESID402.ProjectedFormConstructionStatement)
    (O10 : SFLean.Full.Contrib.RESID402.ProjectedWeakKernelStatement)
    (O14 : SFLean.Full.Contrib.RESID407.LocalTensorCoreTestingStatement)
    (O15 : SFLean.Full.Contrib.RESID407.LocalTensorTotalStatement)
    (O16 : SFLean.Full.Contrib.RESID407.ZeroLocalTensorCoreStatement)
    (O21 : SFLean.Full.Contrib.RESID413.LocalBridgeEnergyRepresentationStatement)
    (O24 : SFLean.Full.Contrib.RESID5.KilledBridgeCompositionStatement)
    : SFLean.Full.Contrib.SUPC.FieldDensityStatement := by
  have r9 : SFLean.Full.Contrib.CFD.ContainerCoreStatement := SFLean.Full.W.CFIX.ContainerCoreStatement_holds
  have r10 : SFLean.Full.Contrib.CFD.WeakBasisStatement := SFLean.Full.W.CFD05.WeakBasisStatement_holds
  have r11 : SFLean.Full.Contrib.RESID301.NativeFieldFormTransportStatement := SFLean.Full.W.RESID5.RESID301_NativeFieldFormTransportStatement_of_NativeFamilyStatement_and_NativeRowActionStatement O07 O08
  have r12 : SFLean.Full.Contrib.CFD.FieldRowsStatement := SFLean.Full.W.RESID301.FieldRowsStatement_of_residual r11
  have r13 : SFLean.Full.Contrib.CFD.FieldConvolutionStatement := SFLean.Full.W.CFD09.FieldConvolutionStatement_holds
  have r14 : SFLean.Full.Contrib.CFD.FieldGibbsLawStatement := SFLean.Full.W.CFD10.FieldGibbsLawStatement_holds
  have r15 : SFLean.Full.Contrib.RESID202.OneParticleModeExistenceStatement := SFLean.Full.W.RESID320.OneParticleModeExistenceStatement_holds
  have r16 : SFLean.Full.Contrib.RESID4.LocalBridgeConvolutionStatement := SFLean.Full.W.RESID5.RESID4_LocalBridgeConvolutionStatement_of_KilledBridgeCompositionStatement O24
  have r17 : SFLean.Full.Contrib.RESID4.LocalBridgeWeakActionStatement := SFLean.Full.W.RESID5.RESID4_LocalBridgeWeakActionStatement_of_LocalBridgeEnergyRepresentationStatement O21
  have r18 : SFLean.Full.Contrib.RESID202.OneParticleModeDiagonalStatement := SFLean.Full.W.RESID4.OneParticleModeDiagonalStatement_of_localBridgeHubs r16 r17
  have r19 : SFLean.Full.Contrib.ACAL17.OneParticleFiniteBridgeTraceStatement := SFLean.Full.W.RESID202.OneParticleFiniteBridgeTraceStatement_of_modes r15 r18
  have r20 : SFLean.Full.Contrib.DEDUP02.ContainerOneParticleHeatStatement := SFLean.Full.W.RESID2.ContainerOneParticleHeatStatement_of_OneParticleFiniteBridgeTraceStatement r19
  have r21 : SFLean.Full.Contrib.DEDUP02.ContainerTensorHeatStatement := SFLean.Full.W.RESID4.ContainerTensorHeatStatement_holds
  have r22 : SFLean.Full.Contrib.AFD.HeatComparisonStatement := SFLean.Full.W.DEDUP02.HeatComparisonStatement_of_residuals r20 r21
  have r23 : SFLean.Full.Contrib.CFD.HeatComparisonStatement := SFLean.Full.W.CFD.HeatComparisonStatement_of_torus r22
  have r24 : SFLean.Full.Contrib.ACAL.OneParticleHeatStatement := SFLean.Full.W.ACAL17.OneParticleHeatStatement_of_finiteBridgeTrace r19
  have r25 : SFLean.Full.Contrib.AFD12.LocalHeatStatement := SFLean.Full.W.CLOSET.LocalHeatStatement_of_oneParticle r24
  have r26 : SFLean.Full.Contrib.RESID4.FreeTensorModesStatement := SFLean.Full.W.RESID5.RESID4_FreeTensorModesStatement_of_LocalTensorCoreTestingStatement_and_LocalTensorTotalStatement_and_ZeroLocalTensorCoreStatement O14 O15 O16
  have r27 : SFLean.Full.Contrib.RESID01.BoseSpectralExpansionStatement := SFLean.Full.W.RESID4.BoseSpectralExpansionStatement_of_FreeTensorModesStatement r26
  have r28 : SFLean.Full.Contrib.ACAL19.BosonicHeatCompressionStatement := SFLean.Full.W.RESID01.BosonicHeatCompressionStatement_of_spectralExpansion r27
  have r29 : SFLean.Full.Contrib.AFD.KineticEntropyStatement := SFLean.Full.W.RESID.KineticEntropyStatement_of_heat_and_compression r25 r28
  have r30 : SFLean.Full.Contrib.CFD.KineticEntropyStatement := SFLean.Full.W.CFD.KineticEntropyStatement_of_torus r29
  have r31 : SFLean.Full.Contrib.CFD.GibbsStateStatement := SFLean.Full.W.CFD13.GibbsStateStatement_holds
  have r32 : SFLean.Full.Contrib.CFD.GibbsEqualityStatement := SFLean.Full.W.CFD14.GibbsEqualityStatement_holds
  have r33 : SFLean.Full.Contrib.CFD.GibbsVariationStatement := SFLean.Full.W.CFD15.GibbsVariationStatement_holds
  have r34 : SFLean.Full.Contrib.DEDUP.CutoffMassStatement := SFLean.Full.W.DEDUP03.CutoffMassStatement_holds
  have r35 : SFLean.Full.Contrib.DEDUP.NormalizationGradientStatement := SFLean.Full.W.DEDUP04.NormalizationGradientStatement_holds
  have r36 : SFLean.Full.Contrib.DEDUP.InsertionDomainStatement := SFLean.Full.W.DEDUP05.InsertionDomainStatement_holds
  have r37 : SFLean.Full.Contrib.RESID2.ContainerInsertionProductRuleStatement := SFLean.Full.W.RESID3.RESID2_ContainerInsertionProductRuleStatement_holds
  have r38 : SFLean.Full.Contrib.DEDUP06.InsertionProductRuleStatement := SFLean.Full.W.RESID2.InsertionProductRuleStatement_of_ContainerInsertionProductRuleStatement r37
  have r39 : SFLean.Full.Contrib.RESID2.ContainerNormalizationOrthogonalityStatement := SFLean.Full.W.RESID3.RESID2_ContainerNormalizationOrthogonalityStatement_holds
  have r40 : SFLean.Full.Contrib.DEDUP06.NormalizationOrthogonalityStatement := SFLean.Full.W.RESID2.NormalizationOrthogonalityStatement_of_ContainerNormalizationOrthogonalityStatement r39
  have r41 : SFLean.Full.Contrib.DEDUP.NormalizedInsertionAssemblyStatement := SFLean.Full.W.DEDUP06.NormalizedInsertionAssemblyStatement_of_differential r38 r40
  have r42 : SFLean.Full.Contrib.AFD.NormalizedInsertionStatement := SFLean.Full.W.DEDUP.afd_NormalizedInsertionStatement_of_common r34 r35 r36 r41
  have r43 : SFLean.Full.Contrib.CFD.NormalizedInsertionStatement := SFLean.Full.W.CFD.NormalizedInsertionStatement_of_torus r42
  have r44 : SFLean.Full.Contrib.DEDUP.FrameEnergyStatement := SFLean.Full.W.DEDUP07.FrameEnergyStatement_holds
  have r45 : SFLean.Full.Contrib.AFD.FrameEnergyStatement := SFLean.Full.W.DEDUP.FrameEnergyStatement_of_common r44
  have r46 : SFLean.Full.Contrib.CFD.FrameEnergyStatement := SFLean.Full.W.CFD.FrameEnergyStatement_of_torus r45
  have r47 : SFLean.Full.Contrib.DEDUP.LowModesStatement := SFLean.Full.W.DEDUP08.LowModesStatement_holds
  have r48 : SFLean.Full.Contrib.DEDUP.PlaneWaveMapsStatement := SFLean.Full.W.DEDUP09.PlaneWaveMapsStatement_holds
  have r49 : SFLean.Full.Contrib.DEDUP.PlaneWaveBoundStatement := SFLean.Full.W.DEDUP10.PlaneWaveBoundStatement_holds
  have r50 : SFLean.Full.Contrib.AFD.FourierFrameStatement := SFLean.Full.W.DEDUP.FourierFrameStatement_of_common r47 r48 r49
  have r51 : SFLean.Full.Contrib.CFD.FourierFrameStatement := SFLean.Full.W.CFD.FourierFrameStatement_of_torus r50
  have r52 : SFLean.Full.Contrib.CFD.FrameTraceStatement := SFLean.Full.W.CFD22.FrameTraceStatement_of_deps r10
  have r53 : SFLean.Full.Contrib.CFD23.ProjectedRowsStatement := SFLean.Full.W.RESID302.ProjectedRowsStatement_holds
  have r54 : SFLean.Full.Contrib.CFD23.ProjectedCoefficientsStatement := SFLean.Full.W.RESID402.ProjectedCoefficientsStatement_of_residuals O09 O10
  have r55 : SFLean.Full.Contrib.CFD23.ProjectedConvolutionStatement := SFLean.Full.W.RESID304.ProjectedConvolutionStatement_holds
  have r56 : SFLean.Full.Contrib.CFD.PositivePermutationStatement := SFLean.Full.W.CFD23.PositivePermutationStatement_of_residuals r53 r54 r55
  have r57 : SFLean.Full.Contrib.CFD.ColorSpectralStatement := SFLean.Full.W.CFD29.ColorSpectralStatement_holds
  have r58 : SFLean.Full.Contrib.RESID223.InsideMaskCoreApproximationStatement := SFLean.Full.W.RESID329.InsideMaskCoreApproximationStatement_holds
  have r59 : SFLean.Full.Contrib.CFD30.InsideCoreSlicesStatement := SFLean.Full.W.RESID3.InsideCoreSlicesStatement_of_InsideMaskCoreApproximationStatement r58
  have r60 : SFLean.Full.Contrib.CFD30.OutsideCoreSlicesStatement := SFLean.Full.W.RESID3.OutsideCoreSlicesStatement_holds
  have r61 : SFLean.Full.Contrib.CFD.ColorDomainStatement := SFLean.Full.W.CFD30.ColorDomainStatement_of_core_slices r59 r60
  have r62 : SFLean.Full.Contrib.CFD.ColorKineticStatement := SFLean.Full.W.CFD31.ColorKineticStatement_holds
  have r63 : SFLean.Full.Contrib.CFD.ColorFieldStatement := SFLean.Full.W.CFD32.ColorFieldStatement_holds
  have r64 : SFLean.Full.Contrib.CFD33.ColorTensorMarginalsStatement := SFLean.Full.W.RESID305.ColorTensorMarginalsStatement_holds
  have r65 : SFLean.Full.Contrib.CFD.ColorEntropyStatement := SFLean.Full.W.CFD33.ColorEntropyStatement_of_residuals r64
  have r66 : SFLean.Full.Contrib.AFD.ShellMasksStatement := SFLean.Full.W.AFD35.ShellMasksStatement_holds
  have r67 : SFLean.Full.Contrib.CFD.ShellMasksStatement := SFLean.Full.W.CFD.ShellMasksStatement_of_torus r66
  have r68 : SFLean.Full.Contrib.CFD.ColorCellRetentionStatement := SFLean.Full.W.CLOSE2.CFD_ColorCellRetentionStatement_holds
  have r69 : SFLean.Full.Contrib.CFD.ColorCloseRetentionStatement := SFLean.Full.W.CLOSE2.CFD_ColorCloseRetentionStatement_holds
  have r70 : SFLean.Full.Contrib.CFD.SpatialObservablesStatement := SFLean.Full.W.CFD37.SpatialObservablesStatement_holds
  have r71 : SFLean.Full.Contrib.CFD.ShellEstimateStatement := SFLean.Full.W.CFD38.ShellEstimateStatement_holds
  have r72 : SFLean.Full.Contrib.AFD.ShellAveragingStatement := SFLean.Full.W.AFD38.ShellAveragingStatement_holds
  have r73 : SFLean.Full.Contrib.CFD.ShellAveragingStatement := SFLean.Full.W.CFD.ShellAveragingStatement_of_torus r72
  have r74 : SFLean.Full.Contrib.AFD.LatticeWeightsStatement := SFLean.Full.W.AFD39.LatticeWeightsStatement_holds
  have r75 : SFLean.Full.Contrib.CFD.LatticeWeightsStatement := SFLean.Full.W.CFD.LatticeWeightsStatement_of_torus r74
  have r76 : SFLean.Full.Contrib.AFD.ExpectedSquareStatement := SFLean.Full.W.AFD41.ExpectedSquareStatement_holds
  have r77 : SFLean.Full.Contrib.CFD.ExpectedSquareStatement := SFLean.Full.W.CFD.ExpectedSquareStatement_of_torus r76
  have r78 : SFLean.Full.Contrib.SUPC.FieldDensityStatement := SFLean.Full.Contrib.CFD.fieldDensity_of_leaves r9 r10 r12 r13 r14 r23 r30 r31 r32 r33 r43 r46 r51 r52 r56 r57 r61 r62 r63 r65 r67 r68 r69 r70 r71 r73 r75 r77
  exact r78

end SFLean.Full.W.CLOSE2
