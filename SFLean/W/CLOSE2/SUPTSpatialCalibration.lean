module

public import SFLean.W.CLOSE2.Imports

@[expose] public section

namespace SFLean.Full.W.CLOSE2

theorem SpatialCalibrationStatement_of_open
    (O14 : SFLean.Full.Contrib.RESID407.LocalTensorCoreTestingStatement)
    (O15 : SFLean.Full.Contrib.RESID407.LocalTensorTotalStatement)
    (O16 : SFLean.Full.Contrib.RESID407.ZeroLocalTensorCoreStatement)
    (O17 : SFLean.Full.Contrib.RESID408.SelectedEvaluationStatement)
    (O21 : SFLean.Full.Contrib.RESID413.LocalBridgeEnergyRepresentationStatement)
    (O23 : SFLean.Full.Contrib.RESID415.NativeBridgeSpectralRepresentationStatement)
    (O24 : SFLean.Full.Contrib.RESID5.KilledBridgeCompositionStatement)
    : SFLean.Full.Contrib.SUPT.SpatialCalibrationStatement := by
  have r7 : SFLean.Full.Contrib.RESID202.OneParticleModeExistenceStatement := SFLean.Full.W.RESID320.OneParticleModeExistenceStatement_holds
  have r8 : SFLean.Full.Contrib.RESID4.LocalBridgeConvolutionStatement := SFLean.Full.W.RESID5.RESID4_LocalBridgeConvolutionStatement_of_KilledBridgeCompositionStatement O24
  have r9 : SFLean.Full.Contrib.RESID4.LocalBridgeWeakActionStatement := SFLean.Full.W.RESID5.RESID4_LocalBridgeWeakActionStatement_of_LocalBridgeEnergyRepresentationStatement O21
  have r10 : SFLean.Full.Contrib.RESID202.OneParticleModeDiagonalStatement := SFLean.Full.W.RESID4.OneParticleModeDiagonalStatement_of_localBridgeHubs r8 r9
  have r11 : SFLean.Full.Contrib.ACAL17.OneParticleFiniteBridgeTraceStatement := SFLean.Full.W.RESID202.OneParticleFiniteBridgeTraceStatement_of_modes r7 r10
  have r12 : SFLean.Full.Contrib.DEDUP02.ContainerTensorHeatStatement := SFLean.Full.W.RESID4.ContainerTensorHeatStatement_holds
  have r13 : SFLean.Full.Contrib.DEDUP.NormalizationGradientStatement := SFLean.Full.W.DEDUP04.NormalizationGradientStatement_holds
  have r14 : SFLean.Full.Contrib.RESID2.ContainerInsertionProductRuleStatement := SFLean.Full.W.RESID3.RESID2_ContainerInsertionProductRuleStatement_holds
  have r15 : SFLean.Full.Contrib.DEDUP06.InsertionProductRuleStatement := SFLean.Full.W.RESID2.InsertionProductRuleStatement_of_ContainerInsertionProductRuleStatement r14
  have r16 : SFLean.Full.Contrib.RESID2.ContainerNormalizationOrthogonalityStatement := SFLean.Full.W.RESID3.RESID2_ContainerNormalizationOrthogonalityStatement_holds
  have r17 : SFLean.Full.Contrib.DEDUP06.NormalizationOrthogonalityStatement := SFLean.Full.W.RESID2.NormalizationOrthogonalityStatement_of_ContainerNormalizationOrthogonalityStatement r16
  have r18 : SFLean.Full.Contrib.DEDUP.FrameEnergyStatement := SFLean.Full.W.DEDUP07.FrameEnergyStatement_holds
  have r19 : SFLean.Full.Contrib.RESID330.SpectralHeatKernelOrderStatement := SFLean.Full.W.RESID5.RESID330_SpectralHeatKernelOrderStatement_of_NativeBridgeSpectralRepresentationStatement O23
  have r20 : SFLean.Full.Contrib.RESID220.TorusPositiveHeatKernelStatement := SFLean.Full.W.RESID330.TorusPositiveHeatKernelStatement_of_order r19
  have r21 : SFLean.Full.Contrib.RESID4.SpectralKernelOrderStatement := SFLean.Full.W.RESID5.RESID4_SpectralKernelOrderStatement_of_NativeBridgeSpectralRepresentationStatement O23
  have r22 : SFLean.Full.Contrib.RESID3.PositiveHeatKernelStatement := SFLean.Full.W.RESID4.PositiveHeatKernelStatement_of_SpectralKernelOrderStatement r21
  have r23 : SFLean.Full.Contrib.RESID220.ContainerPositiveHeatKernelStatement := SFLean.Full.W.RESID3.ContainerPositiveHeatKernelStatement_of_PositiveHeatKernelStatement r22
  have r24 : SFLean.Full.Contrib.DEDUP12.LabelledKernelStatement := SFLean.Full.W.RESID220.LabelledKernelStatement_of_residuals r20 r23
  have r25 : SFLean.Full.Contrib.RESID221.BoseRowRegularityStatement := SFLean.Full.W.RESID4.BoseRowRegularityStatement_holds
  have r26 : SFLean.Full.Contrib.RESID221.BoseRowEigenvectorStatement := SFLean.Full.W.RESID325.BoseRowEigenvectorStatement_holds
  have r27 : SFLean.Full.Contrib.RESID221.PermutationHalfSquareStatement := SFLean.Full.W.RESID4.PermutationHalfSquareStatement_holds
  have r28 : SFLean.Full.Contrib.DEDUP12.SymmetricMinmaxTraceStatement := SFLean.Full.W.RESID221.SymmetricMinmaxTraceStatement_of_residuals r25 r26 r27
  have r29 : SFLean.Full.Contrib.RESID222.DistinguishedBasisStatement := SFLean.Full.W.RESID3.DistinguishedBasisStatement_holds
  have r30 : SFLean.Full.Contrib.RESID222.DistinguishedHalfRowActionStatement := SFLean.Full.W.RESID4.DistinguishedHalfRowActionStatement_holds
  have r31 : SFLean.Full.Contrib.RESID222.DistinguishedHalfConvolutionStatement := SFLean.Full.W.RESID4.DistinguishedHalfConvolutionStatement_holds
  have r32 : SFLean.Full.Contrib.DEDUP12.DistinguishedMinmaxTraceStatement := SFLean.Full.W.RESID222.DistinguishedMinmaxTraceStatement_of_convolution r29 r30 r31
  have r33 : SFLean.Full.Contrib.RESID4.FreeTensorModesStatement := SFLean.Full.W.RESID5.RESID4_FreeTensorModesStatement_of_LocalTensorCoreTestingStatement_and_LocalTensorTotalStatement_and_ZeroLocalTensorCoreStatement O14 O15 O16
  have r34 : SFLean.Full.Contrib.RESID01.BoseSpectralExpansionStatement := SFLean.Full.W.RESID4.BoseSpectralExpansionStatement_of_FreeTensorModesStatement r33
  have r35 : SFLean.Full.Contrib.ACAL19.BosonicHeatCompressionStatement := SFLean.Full.W.RESID01.BosonicHeatCompressionStatement_of_spectralExpansion r34
  have r36 : SFLean.Full.Contrib.ACAL20.SliceKernelIdentificationStatement := SFLean.Full.W.RESID203.SliceKernelIdentificationStatement_holds
  have r37 : SFLean.Full.Contrib.ACAL21.TensorBasesStatement := SFLean.Full.W.RESID204.TensorBasesStatement_holds
  have r38 : SFLean.Full.Contrib.ACAL21.MarginalCompositionStatement := SFLean.Full.W.RESID205.MarginalCompositionStatement_holds
  have r39 : SFLean.Full.Contrib.ACAL21.ProductKernelTraceStatement := SFLean.Full.W.RESID206.ProductKernelTraceStatement_holds
  have r40 : SFLean.Full.Contrib.ACAL28.SeparatedTensorDomainStatement := SFLean.Full.W.RESID207.SeparatedTensorDomainStatement_holds
  have r41 : SFLean.Full.Contrib.RESID223.InsideMaskCoreApproximationStatement := SFLean.Full.W.RESID329.InsideMaskCoreApproximationStatement_holds
  have r42 : SFLean.Full.Contrib.DEDUP16.InsideSliceDomainStatement := SFLean.Full.W.RESID223.InsideSliceDomainStatement_of_residuals r41
  have r43 : SFLean.Full.Contrib.DEDUP16.OutsideSliceDomainStatement := SFLean.Full.W.RESID224.OutsideSliceDomainStatement_holds
  have r44 : SFLean.Full.Contrib.DEDUP16.ColorSlicePairingStatement := SFLean.Full.W.RESID225.ColorSlicePairingStatement_holds
  have r45 : SFLean.Full.Contrib.AFD27.SectorKineticReadoutStatement := SFLean.Full.W.RESID3.SectorKineticReadoutStatement_holds
  have r46 : SFLean.Full.Contrib.RESID2.ContainerSectorKineticReadoutStatement := SFLean.Full.W.RESID3.RESID2_ContainerSectorKineticReadoutStatement_holds
  have r47 : SFLean.Full.Contrib.DEDUP17.SectorKineticReadoutStatement := SFLean.Full.W.RESID2.SectorKineticReadoutStatement_of_ContainerSectorKineticReadoutStatement r45 r46
  have r48 : SFLean.Full.Contrib.AFD28.KernelPositionMarginalStatement := SFLean.Full.W.RESID13.KernelPositionMarginalStatement_holds
  have r49 : SFLean.Full.Contrib.AFD29.ColorDilationStatement := SFLean.Full.W.RESID14.ColorDilationStatement_holds
  have r50 : SFLean.Full.Contrib.RESID2.ContainerColorRegisterDilationStatement := SFLean.Full.W.RESID3.RESID2_ContainerColorRegisterDilationStatement_holds
  have r51 : SFLean.Full.Contrib.DEDUP18.ColorRegisterDilationStatement := SFLean.Full.W.RESID2.ColorRegisterDilationStatement_of_ContainerColorRegisterDilationStatement r49 r50
  have r52 : SFLean.Full.Contrib.AFD29.ColorPartialTraceStatement := SFLean.Full.W.RESID15.ColorPartialTraceStatement_holds
  have r53 : SFLean.Full.Contrib.RESID2.ContainerColorPartialTraceStatement := SFLean.Full.W.RESID3.RESID2_ContainerColorPartialTraceStatement_holds
  have r54 : SFLean.Full.Contrib.DEDUP18.ColorPartialTraceStatement := SFLean.Full.W.RESID2.ColorPartialTraceStatement_of_ContainerColorPartialTraceStatement r52 r53
  have r55 : SFLean.Full.Contrib.ACAL37.CovarianceKernelStatement := SFLean.Full.W.RESID208.CovarianceKernelStatement_holds
  have r56 : SFLean.Full.Contrib.ACAL38.MultiplierKernelTraceBoundStatement := SFLean.Full.W.RESID03.MultiplierKernelTraceBoundStatement_holds
  have r57 : SFLean.Full.Contrib.ACAL38.HalfKernelSandwichTraceBoundStatement := SFLean.Full.W.RESID02.HalfKernelSandwichTraceBoundStatement_holds
  have r58 : SFLean.Full.Contrib.ACAL39.SandwichIntegralStatement := SFLean.Full.W.RESID210.SandwichIntegralStatement_holds
  have r59 : SFLean.Full.Contrib.ACAL42.KernelEnsembleEnergyStatement := SFLean.Full.W.RESID211.KernelEnsembleEnergyStatement_holds
  have r60 : SFLean.Full.Contrib.ACAL42.KernelEnsemblePositionStatement := SFLean.Full.W.RESID212.KernelEnsemblePositionStatement_holds
  have r61 : SFLean.Full.Contrib.ACAL42.CompanionEnergyStatement := SFLean.Full.W.RESID3.CompanionEnergyStatement_holds
  have r62 : SFLean.Full.Contrib.ACAL43.PositionCellOperatorsStatement := SFLean.Full.W.RESID214.PositionCellOperatorsStatement_holds
  have r63 : SFLean.Full.Contrib.ACAL43.CoordinateThermodynamicsStatement := SFLean.Full.W.RESID215.CoordinateThermodynamicsStatement_holds
  have r64 : SFLean.Full.Contrib.RESID05.GibbsRootJetSummabilityStatement := SFLean.Full.W.RESID317.GibbsRootJetSummabilityStatement_holds
  have r65 : SFLean.Full.Contrib.RESID4.SelectedSeriesRegularityStatement := SFLean.Full.W.RESID5.RESID4_SelectedSeriesRegularityStatement_of_SelectedEvaluationStatement O17
  have r66 : SFLean.Full.Contrib.RESID05.NormalizedColumnMeasurabilityStatement := SFLean.Full.W.RESID4.NormalizedColumnMeasurabilityStatement_of_SelectedSeriesRegularityStatement r65
  have r67 : SFLean.Full.Contrib.ACAL44.HalfKernelColumnsStatement := SFLean.Full.W.RESID05.HalfKernelColumnsStatement_of_residuals r64 r66
  have r68 : SFLean.Full.Contrib.ACAL44.CovarianceKernelStatement := SFLean.Full.W.RESID04.CovarianceKernelStatement_holds
  have r69 : SFLean.Full.Contrib.ACAL45.KernelTraceConvergenceStatement := SFLean.Full.W.RESID216.KernelTraceConvergenceStatement_holds
  have r70 : SFLean.Full.Contrib.ACAL45.PhysicalGibbsRelativeIdentityStatement := SFLean.Full.W.RESID217.PhysicalGibbsRelativeIdentityStatement_holds
  have r71 : SFLean.Full.Contrib.ACAL50.ColorCellRetentionStatement := SFLean.Full.W.RESID2.ColorCellRetentionStatement_holds
  have r72 : SFLean.Full.Contrib.ACAL50.ColorCloseRetentionStatement := SFLean.Full.W.RESID2.ColorCloseRetentionStatement_holds
  have r73 : SFLean.Full.Contrib.ACAL02.HalfKernelExpansionStatement := SFLean.Full.W.RESID201.HalfKernelExpansionStatement_holds
  have r74 : SFLean.Full.Contrib.SUPT.SpatialCalibrationStatement := SFLean.Full.W.RESID5.SpatialCalibrationStatement_of_open r11 r12 r13 r15 r17 r18 r24 r28 r32 r35 r36 r37 r38 r39 r40 r42 r43 r44 r47 r48 r51 r54 r55 r56 r57 r58 r59 r60 r61 r62 r63 r67 r68 r69 r70 r71 r72 r73
  exact r74

end SFLean.Full.W.CLOSE2
