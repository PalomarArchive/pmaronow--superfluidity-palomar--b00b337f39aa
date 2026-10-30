module

public import SFLean.W.CLOSE2.SUPCFieldDensity
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CFD_Close
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CFD_Dict
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CFD_Thermal
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CFD23_Residuals
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_SUPC_Residuals
public import SFLean.W.UFK.Port.W_CFD09_Convolution
public import SFLean.W.UFK.Port.W_CFD23_Trace
public import SFLean.W.UFK.Port.W_RESID301_HeatAction
public import SFLean.W.UFK.Port.W_RESID402_Transport

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CLOSE2


theorem P_W_CLOSE2_ContainerFieldDensityStatement_of_open
    (O07 : _root_.SFLean.Full.Contrib.RESID401.NativeFamilyStatement)
    (O08 : _root_.SFLean.Full.Contrib.RESID401.NativeRowActionStatement)
    (O09 : _root_.SFLean.Full.Contrib.RESID402.ProjectedFormConstructionStatement)
    (O10 : _root_.SFLean.Full.Contrib.RESID402.ProjectedWeakKernelStatement)
    (O14 : _root_.SFLean.Full.Contrib.RESID407.LocalTensorCoreTestingStatement)
    (O15 : _root_.SFLean.Full.Contrib.RESID407.LocalTensorTotalStatement)
    (O16 : _root_.SFLean.Full.Contrib.RESID407.ZeroLocalTensorCoreStatement)
    (O21 : _root_.SFLean.Full.Contrib.RESID413.LocalBridgeEnergyRepresentationStatement)
    (O24 : _root_.SFLean.Full.Contrib.RESID5.KilledBridgeCompositionStatement)
    : SFLean.Full.Contrib.UFK.P_Contrib_SUPC_FieldDensityStatement := by
  have r9 : _root_.SFLean.Full.Contrib.CFD.ContainerCoreStatement := _root_.SFLean.Full.W.CFIX.ContainerCoreStatement_holds
  have r10 : _root_.SFLean.Full.Contrib.CFD.WeakBasisStatement := _root_.SFLean.Full.W.CFD05.WeakBasisStatement_holds
  have r11 : _root_.SFLean.Full.Contrib.RESID301.NativeFieldFormTransportStatement := _root_.SFLean.Full.W.RESID5.RESID301_NativeFieldFormTransportStatement_of_NativeFamilyStatement_and_NativeRowActionStatement O07 O08
  have r12 : SFLean.Full.Contrib.UFK.P_Contrib_CFD_FieldRowsStatement := SFLean.Full.W.UFK.P_W_RESID301_FieldRowsStatement_of_residual r11
  have r13 : SFLean.Full.Contrib.UFK.P_Contrib_CFD_FieldConvolutionStatement := SFLean.Full.W.UFK.P_W_CFD09_FieldConvolutionStatement_holds
  have r14 : _root_.SFLean.Full.Contrib.CFD.FieldGibbsLawStatement := _root_.SFLean.Full.W.CFD10.FieldGibbsLawStatement_holds
  have r15 : _root_.SFLean.Full.Contrib.RESID202.OneParticleModeExistenceStatement := _root_.SFLean.Full.W.RESID320.OneParticleModeExistenceStatement_holds
  have r16 : _root_.SFLean.Full.Contrib.RESID4.LocalBridgeConvolutionStatement := _root_.SFLean.Full.W.RESID5.RESID4_LocalBridgeConvolutionStatement_of_KilledBridgeCompositionStatement O24
  have r17 : _root_.SFLean.Full.Contrib.RESID4.LocalBridgeWeakActionStatement := _root_.SFLean.Full.W.RESID5.RESID4_LocalBridgeWeakActionStatement_of_LocalBridgeEnergyRepresentationStatement O21
  have r18 : _root_.SFLean.Full.Contrib.RESID202.OneParticleModeDiagonalStatement := _root_.SFLean.Full.W.RESID4.OneParticleModeDiagonalStatement_of_localBridgeHubs r16 r17
  have r19 : _root_.SFLean.Full.Contrib.ACAL17.OneParticleFiniteBridgeTraceStatement := _root_.SFLean.Full.W.RESID202.OneParticleFiniteBridgeTraceStatement_of_modes r15 r18
  have r20 : _root_.SFLean.Full.Contrib.DEDUP02.ContainerOneParticleHeatStatement := _root_.SFLean.Full.W.RESID2.ContainerOneParticleHeatStatement_of_OneParticleFiniteBridgeTraceStatement r19
  have r21 : _root_.SFLean.Full.Contrib.DEDUP02.ContainerTensorHeatStatement := _root_.SFLean.Full.W.RESID4.ContainerTensorHeatStatement_holds
  have r22 : _root_.SFLean.Full.Contrib.AFD.HeatComparisonStatement := _root_.SFLean.Full.W.DEDUP02.HeatComparisonStatement_of_residuals r20 r21
  have r23 : _root_.SFLean.Full.Contrib.CFD.HeatComparisonStatement := _root_.SFLean.Full.W.CFD.HeatComparisonStatement_of_torus r22
  have r24 : _root_.SFLean.Full.Contrib.ACAL.OneParticleHeatStatement := _root_.SFLean.Full.W.ACAL17.OneParticleHeatStatement_of_finiteBridgeTrace r19
  have r25 : _root_.SFLean.Full.Contrib.AFD12.LocalHeatStatement := _root_.SFLean.Full.W.CLOSET.LocalHeatStatement_of_oneParticle r24
  have r26 : _root_.SFLean.Full.Contrib.RESID4.FreeTensorModesStatement := _root_.SFLean.Full.W.RESID5.RESID4_FreeTensorModesStatement_of_LocalTensorCoreTestingStatement_and_LocalTensorTotalStatement_and_ZeroLocalTensorCoreStatement O14 O15 O16
  have r27 : _root_.SFLean.Full.Contrib.RESID01.BoseSpectralExpansionStatement := _root_.SFLean.Full.W.RESID4.BoseSpectralExpansionStatement_of_FreeTensorModesStatement r26
  have r28 : _root_.SFLean.Full.Contrib.ACAL19.BosonicHeatCompressionStatement := _root_.SFLean.Full.W.RESID01.BosonicHeatCompressionStatement_of_spectralExpansion r27
  have r29 : _root_.SFLean.Full.Contrib.AFD.KineticEntropyStatement := _root_.SFLean.Full.W.RESID.KineticEntropyStatement_of_heat_and_compression r25 r28
  have r30 : _root_.SFLean.Full.Contrib.CFD.KineticEntropyStatement := _root_.SFLean.Full.W.CFD.KineticEntropyStatement_of_torus r29
  have r31 : _root_.SFLean.Full.Contrib.CFD.GibbsStateStatement := _root_.SFLean.Full.W.CFD13.GibbsStateStatement_holds
  have r32 : _root_.SFLean.Full.Contrib.CFD.GibbsEqualityStatement := _root_.SFLean.Full.W.CFD14.GibbsEqualityStatement_holds
  have r33 : _root_.SFLean.Full.Contrib.CFD.GibbsVariationStatement := _root_.SFLean.Full.W.CFD15.GibbsVariationStatement_holds
  have r34 : _root_.SFLean.Full.Contrib.DEDUP.CutoffMassStatement := _root_.SFLean.Full.W.DEDUP03.CutoffMassStatement_holds
  have r35 : _root_.SFLean.Full.Contrib.DEDUP.NormalizationGradientStatement := _root_.SFLean.Full.W.DEDUP04.NormalizationGradientStatement_holds
  have r36 : _root_.SFLean.Full.Contrib.DEDUP.InsertionDomainStatement := _root_.SFLean.Full.W.DEDUP05.InsertionDomainStatement_holds
  have r37 : _root_.SFLean.Full.Contrib.RESID2.ContainerInsertionProductRuleStatement := _root_.SFLean.Full.W.RESID3.RESID2_ContainerInsertionProductRuleStatement_holds
  have r38 : _root_.SFLean.Full.Contrib.DEDUP06.InsertionProductRuleStatement := _root_.SFLean.Full.W.RESID2.InsertionProductRuleStatement_of_ContainerInsertionProductRuleStatement r37
  have r39 : _root_.SFLean.Full.Contrib.RESID2.ContainerNormalizationOrthogonalityStatement := _root_.SFLean.Full.W.RESID3.RESID2_ContainerNormalizationOrthogonalityStatement_holds
  have r40 : _root_.SFLean.Full.Contrib.DEDUP06.NormalizationOrthogonalityStatement := _root_.SFLean.Full.W.RESID2.NormalizationOrthogonalityStatement_of_ContainerNormalizationOrthogonalityStatement r39
  have r41 : _root_.SFLean.Full.Contrib.DEDUP.NormalizedInsertionAssemblyStatement := _root_.SFLean.Full.W.DEDUP06.NormalizedInsertionAssemblyStatement_of_differential r38 r40
  have r42 : _root_.SFLean.Full.Contrib.AFD.NormalizedInsertionStatement := _root_.SFLean.Full.W.DEDUP.afd_NormalizedInsertionStatement_of_common r34 r35 r36 r41
  have r43 : _root_.SFLean.Full.Contrib.CFD.NormalizedInsertionStatement := _root_.SFLean.Full.W.CFD.NormalizedInsertionStatement_of_torus r42
  have r44 : _root_.SFLean.Full.Contrib.DEDUP.FrameEnergyStatement := _root_.SFLean.Full.W.DEDUP07.FrameEnergyStatement_holds
  have r45 : _root_.SFLean.Full.Contrib.AFD.FrameEnergyStatement := _root_.SFLean.Full.W.DEDUP.FrameEnergyStatement_of_common r44
  have r46 : _root_.SFLean.Full.Contrib.CFD.FrameEnergyStatement := _root_.SFLean.Full.W.CFD.FrameEnergyStatement_of_torus r45
  have r47 : _root_.SFLean.Full.Contrib.DEDUP.LowModesStatement := _root_.SFLean.Full.W.DEDUP08.LowModesStatement_holds
  have r48 : _root_.SFLean.Full.Contrib.DEDUP.PlaneWaveMapsStatement := _root_.SFLean.Full.W.DEDUP09.PlaneWaveMapsStatement_holds
  have r49 : _root_.SFLean.Full.Contrib.DEDUP.PlaneWaveBoundStatement := _root_.SFLean.Full.W.DEDUP10.PlaneWaveBoundStatement_holds
  have r50 : _root_.SFLean.Full.Contrib.AFD.FourierFrameStatement := _root_.SFLean.Full.W.DEDUP.FourierFrameStatement_of_common r47 r48 r49
  have r51 : _root_.SFLean.Full.Contrib.CFD.FourierFrameStatement := _root_.SFLean.Full.W.CFD.FourierFrameStatement_of_torus r50
  have r52 : _root_.SFLean.Full.Contrib.CFD.FrameTraceStatement := _root_.SFLean.Full.W.CFD22.FrameTraceStatement_of_deps r10
  have r53 : _root_.SFLean.Full.Contrib.CFD23.ProjectedRowsStatement := _root_.SFLean.Full.W.RESID302.ProjectedRowsStatement_holds
  have r54 : SFLean.Full.Contrib.UFK.P_Contrib_CFD23_ProjectedCoefficientsStatement := SFLean.Full.W.UFK.P_W_RESID402_ProjectedCoefficientsStatement_of_residuals O09 O10
  have r55 : _root_.SFLean.Full.Contrib.CFD23.ProjectedConvolutionStatement := _root_.SFLean.Full.W.RESID304.ProjectedConvolutionStatement_holds
  have r56 : SFLean.Full.Contrib.UFK.P_Contrib_CFD_PositivePermutationStatement := SFLean.Full.W.UFK.P_W_CFD23_PositivePermutationStatement_of_residuals r53 r54 r55
  have r57 : _root_.SFLean.Full.Contrib.CFD.ColorSpectralStatement := _root_.SFLean.Full.W.CFD29.ColorSpectralStatement_holds
  have r58 : _root_.SFLean.Full.Contrib.RESID223.InsideMaskCoreApproximationStatement := _root_.SFLean.Full.W.RESID329.InsideMaskCoreApproximationStatement_holds
  have r59 : _root_.SFLean.Full.Contrib.CFD30.InsideCoreSlicesStatement := _root_.SFLean.Full.W.RESID3.InsideCoreSlicesStatement_of_InsideMaskCoreApproximationStatement r58
  have r60 : _root_.SFLean.Full.Contrib.CFD30.OutsideCoreSlicesStatement := _root_.SFLean.Full.W.RESID3.OutsideCoreSlicesStatement_holds
  have r61 : _root_.SFLean.Full.Contrib.CFD.ColorDomainStatement := _root_.SFLean.Full.W.CFD30.ColorDomainStatement_of_core_slices r59 r60
  have r62 : _root_.SFLean.Full.Contrib.CFD.ColorKineticStatement := _root_.SFLean.Full.W.CFD31.ColorKineticStatement_holds
  have r63 : _root_.SFLean.Full.Contrib.CFD.ColorFieldStatement := _root_.SFLean.Full.W.CFD32.ColorFieldStatement_holds
  have r64 : _root_.SFLean.Full.Contrib.CFD33.ColorTensorMarginalsStatement := _root_.SFLean.Full.W.RESID305.ColorTensorMarginalsStatement_holds
  have r65 : _root_.SFLean.Full.Contrib.CFD.ColorEntropyStatement := _root_.SFLean.Full.W.CFD33.ColorEntropyStatement_of_residuals r64
  have r66 : _root_.SFLean.Full.Contrib.AFD.ShellMasksStatement := _root_.SFLean.Full.W.AFD35.ShellMasksStatement_holds
  have r67 : _root_.SFLean.Full.Contrib.CFD.ShellMasksStatement := _root_.SFLean.Full.W.CFD.ShellMasksStatement_of_torus r66
  have r68 : _root_.SFLean.Full.Contrib.CFD.ColorCellRetentionStatement := _root_.SFLean.Full.W.CLOSE2.CFD_ColorCellRetentionStatement_holds
  have r69 : _root_.SFLean.Full.Contrib.CFD.ColorCloseRetentionStatement := _root_.SFLean.Full.W.CLOSE2.CFD_ColorCloseRetentionStatement_holds
  have r70 : _root_.SFLean.Full.Contrib.CFD.SpatialObservablesStatement := _root_.SFLean.Full.W.CFD37.SpatialObservablesStatement_holds
  have r71 : _root_.SFLean.Full.Contrib.CFD.ShellEstimateStatement := _root_.SFLean.Full.W.CFD38.ShellEstimateStatement_holds
  have r72 : _root_.SFLean.Full.Contrib.AFD.ShellAveragingStatement := _root_.SFLean.Full.W.AFD38.ShellAveragingStatement_holds
  have r73 : _root_.SFLean.Full.Contrib.CFD.ShellAveragingStatement := _root_.SFLean.Full.W.CFD.ShellAveragingStatement_of_torus r72
  have r74 : _root_.SFLean.Full.Contrib.AFD.LatticeWeightsStatement := _root_.SFLean.Full.W.AFD39.LatticeWeightsStatement_holds
  have r75 : _root_.SFLean.Full.Contrib.CFD.LatticeWeightsStatement := _root_.SFLean.Full.W.CFD.LatticeWeightsStatement_of_torus r74
  have r76 : _root_.SFLean.Full.Contrib.AFD.ExpectedSquareStatement := _root_.SFLean.Full.W.AFD41.ExpectedSquareStatement_holds
  have r77 : _root_.SFLean.Full.Contrib.CFD.ExpectedSquareStatement := _root_.SFLean.Full.W.CFD.ExpectedSquareStatement_of_torus r76
  have r78 : SFLean.Full.Contrib.UFK.P_Contrib_SUPC_FieldDensityStatement := SFLean.Full.Contrib.UFK.P_Contrib_CFD_fieldDensity_of_leaves r9 r10 r12 r13 r14 r23 r30 r31 r32 r33 r43 r46 r51 r52 r56 r57 r61 r62 r63 r65 r67 r68 r69 r70 r71 r73 r75 r77
  exact r78

end SFLean.Full.W.UFK
