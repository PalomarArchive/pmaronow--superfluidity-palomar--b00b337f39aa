module

public import SFLean.W.CLOSE2.Imports

@[expose] public section

namespace SFLean.Full.W.CLOSE2

theorem FieldDensityStatement_of_open
    (O14 : SFLean.Full.Contrib.RESID407.LocalTensorCoreTestingStatement)
    (O15 : SFLean.Full.Contrib.RESID407.LocalTensorTotalStatement)
    (O16 : SFLean.Full.Contrib.RESID407.ZeroLocalTensorCoreStatement)
    (O18 : SFLean.Full.Contrib.RESID409.LabelledDirichletStatement)
    (O19 : SFLean.Full.Contrib.RESID410.LabelledDomainTransportStatement)
    (O20 : SFLean.Full.Contrib.RESID410.LabelledKineticTransportStatement)
    (O21 : SFLean.Full.Contrib.RESID413.LocalBridgeEnergyRepresentationStatement)
    (O23 : SFLean.Full.Contrib.RESID415.NativeBridgeSpectralRepresentationStatement)
    (O24 : SFLean.Full.Contrib.RESID5.KilledBridgeCompositionStatement)
    : SFLean.Full.Contrib.SUPT.FieldDensityStatement := by
  have r9 : SFLean.Full.Contrib.RESID4.LabelledFieldRealizationStatement := SFLean.Full.W.RESID5.RESID4_LabelledFieldRealizationStatement_of_LabelledDirichletStatement O18
  have r10 : SFLean.Full.Contrib.RESID4.LabelledWeakExtensionStatement := SFLean.Full.W.RESID5.RESID4_LabelledWeakExtensionStatement_of_LabelledDomainTransportStatement_and_LabelledKineticTransportStatement O19 O20
  have r11 : SFLean.Full.Contrib.RESID4.TorusPathPairingStatement := SFLean.Full.W.RESID5.RESID4_TorusPathPairingStatement_holds
  have r12 : SFLean.Full.Contrib.RESID06.NativeFieldHeatPairingStatement := SFLean.Full.W.RESID4.NativeFieldHeatPairingStatement_of_nativeTorusHubs r9 r10 r11
  have r13 : SFLean.Full.Contrib.AFD08.WeakFieldHeatActionStatement := SFLean.Full.W.RESID06.WeakFieldHeatActionStatement_of_residual r12
  have r14 : SFLean.Full.Contrib.RESID202.OneParticleModeExistenceStatement := SFLean.Full.W.RESID320.OneParticleModeExistenceStatement_holds
  have r15 : SFLean.Full.Contrib.RESID4.LocalBridgeConvolutionStatement := SFLean.Full.W.RESID5.RESID4_LocalBridgeConvolutionStatement_of_KilledBridgeCompositionStatement O24
  have r16 : SFLean.Full.Contrib.RESID4.LocalBridgeWeakActionStatement := SFLean.Full.W.RESID5.RESID4_LocalBridgeWeakActionStatement_of_LocalBridgeEnergyRepresentationStatement O21
  have r17 : SFLean.Full.Contrib.RESID202.OneParticleModeDiagonalStatement := SFLean.Full.W.RESID4.OneParticleModeDiagonalStatement_of_localBridgeHubs r15 r16
  have r18 : SFLean.Full.Contrib.ACAL17.OneParticleFiniteBridgeTraceStatement := SFLean.Full.W.RESID202.OneParticleFiniteBridgeTraceStatement_of_modes r14 r17
  have r19 : SFLean.Full.Contrib.DEDUP02.ContainerTensorHeatStatement := SFLean.Full.W.RESID4.ContainerTensorHeatStatement_holds
  have r20 : SFLean.Full.Contrib.RESID4.FreeTensorModesStatement := SFLean.Full.W.RESID5.RESID4_FreeTensorModesStatement_of_LocalTensorCoreTestingStatement_and_LocalTensorTotalStatement_and_ZeroLocalTensorCoreStatement O14 O15 O16
  have r21 : SFLean.Full.Contrib.RESID01.BoseSpectralExpansionStatement := SFLean.Full.W.RESID4.BoseSpectralExpansionStatement_of_FreeTensorModesStatement r20
  have r22 : SFLean.Full.Contrib.ACAL19.BosonicHeatCompressionStatement := SFLean.Full.W.RESID01.BosonicHeatCompressionStatement_of_spectralExpansion r21
  have r23 : SFLean.Full.Contrib.DEDUP.NormalizationGradientStatement := SFLean.Full.W.DEDUP04.NormalizationGradientStatement_holds
  have r24 : SFLean.Full.Contrib.RESID2.ContainerInsertionProductRuleStatement := SFLean.Full.W.RESID3.RESID2_ContainerInsertionProductRuleStatement_holds
  have r25 : SFLean.Full.Contrib.DEDUP06.InsertionProductRuleStatement := SFLean.Full.W.RESID2.InsertionProductRuleStatement_of_ContainerInsertionProductRuleStatement r24
  have r26 : SFLean.Full.Contrib.RESID2.ContainerNormalizationOrthogonalityStatement := SFLean.Full.W.RESID3.RESID2_ContainerNormalizationOrthogonalityStatement_holds
  have r27 : SFLean.Full.Contrib.DEDUP06.NormalizationOrthogonalityStatement := SFLean.Full.W.RESID2.NormalizationOrthogonalityStatement_of_ContainerNormalizationOrthogonalityStatement r26
  have r28 : SFLean.Full.Contrib.DEDUP.FrameEnergyStatement := SFLean.Full.W.DEDUP07.FrameEnergyStatement_holds
  have r29 : SFLean.Full.Contrib.RESID330.SpectralHeatKernelOrderStatement := SFLean.Full.W.RESID5.RESID330_SpectralHeatKernelOrderStatement_of_NativeBridgeSpectralRepresentationStatement O23
  have r30 : SFLean.Full.Contrib.RESID220.TorusPositiveHeatKernelStatement := SFLean.Full.W.RESID330.TorusPositiveHeatKernelStatement_of_order r29
  have r31 : SFLean.Full.Contrib.RESID4.SpectralKernelOrderStatement := SFLean.Full.W.RESID5.RESID4_SpectralKernelOrderStatement_of_NativeBridgeSpectralRepresentationStatement O23
  have r32 : SFLean.Full.Contrib.RESID3.PositiveHeatKernelStatement := SFLean.Full.W.RESID4.PositiveHeatKernelStatement_of_SpectralKernelOrderStatement r31
  have r33 : SFLean.Full.Contrib.RESID220.ContainerPositiveHeatKernelStatement := SFLean.Full.W.RESID3.ContainerPositiveHeatKernelStatement_of_PositiveHeatKernelStatement r32
  have r34 : SFLean.Full.Contrib.DEDUP12.LabelledKernelStatement := SFLean.Full.W.RESID220.LabelledKernelStatement_of_residuals r30 r33
  have r35 : SFLean.Full.Contrib.RESID221.BoseRowRegularityStatement := SFLean.Full.W.RESID4.BoseRowRegularityStatement_holds
  have r36 : SFLean.Full.Contrib.RESID221.BoseRowEigenvectorStatement := SFLean.Full.W.RESID325.BoseRowEigenvectorStatement_holds
  have r37 : SFLean.Full.Contrib.RESID221.PermutationHalfSquareStatement := SFLean.Full.W.RESID4.PermutationHalfSquareStatement_holds
  have r38 : SFLean.Full.Contrib.DEDUP12.SymmetricMinmaxTraceStatement := SFLean.Full.W.RESID221.SymmetricMinmaxTraceStatement_of_residuals r35 r36 r37
  have r39 : SFLean.Full.Contrib.RESID222.DistinguishedBasisStatement := SFLean.Full.W.RESID3.DistinguishedBasisStatement_holds
  have r40 : SFLean.Full.Contrib.RESID222.DistinguishedHalfRowActionStatement := SFLean.Full.W.RESID4.DistinguishedHalfRowActionStatement_holds
  have r41 : SFLean.Full.Contrib.RESID222.DistinguishedHalfConvolutionStatement := SFLean.Full.W.RESID4.DistinguishedHalfConvolutionStatement_holds
  have r42 : SFLean.Full.Contrib.DEDUP12.DistinguishedMinmaxTraceStatement := SFLean.Full.W.RESID222.DistinguishedMinmaxTraceStatement_of_convolution r39 r40 r41
  have r43 : SFLean.Full.Contrib.RESID223.InsideMaskCoreApproximationStatement := SFLean.Full.W.RESID329.InsideMaskCoreApproximationStatement_holds
  have r44 : SFLean.Full.Contrib.DEDUP16.InsideSliceDomainStatement := SFLean.Full.W.RESID223.InsideSliceDomainStatement_of_residuals r43
  have r45 : SFLean.Full.Contrib.DEDUP16.OutsideSliceDomainStatement := SFLean.Full.W.RESID224.OutsideSliceDomainStatement_holds
  have r46 : SFLean.Full.Contrib.DEDUP16.ColorSlicePairingStatement := SFLean.Full.W.RESID225.ColorSlicePairingStatement_holds
  have r47 : SFLean.Full.Contrib.AFD27.SectorKineticReadoutStatement := SFLean.Full.W.RESID3.SectorKineticReadoutStatement_holds
  have r48 : SFLean.Full.Contrib.RESID2.ContainerSectorKineticReadoutStatement := SFLean.Full.W.RESID3.RESID2_ContainerSectorKineticReadoutStatement_holds
  have r49 : SFLean.Full.Contrib.DEDUP17.SectorKineticReadoutStatement := SFLean.Full.W.RESID2.SectorKineticReadoutStatement_of_ContainerSectorKineticReadoutStatement r47 r48
  have r50 : SFLean.Full.Contrib.AFD28.KernelPositionMarginalStatement := SFLean.Full.W.RESID13.KernelPositionMarginalStatement_holds
  have r51 : SFLean.Full.Contrib.AFD29.ColorDilationStatement := SFLean.Full.W.RESID14.ColorDilationStatement_holds
  have r52 : SFLean.Full.Contrib.RESID2.ContainerColorRegisterDilationStatement := SFLean.Full.W.RESID3.RESID2_ContainerColorRegisterDilationStatement_holds
  have r53 : SFLean.Full.Contrib.DEDUP18.ColorRegisterDilationStatement := SFLean.Full.W.RESID2.ColorRegisterDilationStatement_of_ContainerColorRegisterDilationStatement r51 r52
  have r54 : SFLean.Full.Contrib.AFD29.ColorPartialTraceStatement := SFLean.Full.W.RESID15.ColorPartialTraceStatement_holds
  have r55 : SFLean.Full.Contrib.RESID2.ContainerColorPartialTraceStatement := SFLean.Full.W.RESID3.RESID2_ContainerColorPartialTraceStatement_holds
  have r56 : SFLean.Full.Contrib.DEDUP18.ColorPartialTraceStatement := SFLean.Full.W.RESID2.ColorPartialTraceStatement_of_ContainerColorPartialTraceStatement r54 r55
  have r57 : SFLean.Full.Contrib.SUPT.FieldDensityStatement := SFLean.Full.W.CLOSET.FieldDensityStatement_of_open r13 r18 r19 r22 r23 r25 r27 r28 r34 r38 r42 r44 r45 r46 r49 r50 r53 r56
  exact r57

end SFLean.Full.W.CLOSE2
