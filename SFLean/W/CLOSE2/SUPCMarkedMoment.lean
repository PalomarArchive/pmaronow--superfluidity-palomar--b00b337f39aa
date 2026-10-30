module

public import SFLean.W.CLOSE2.Imports

@[expose] public section

namespace SFLean.Full.W.CLOSE2

theorem ContainerMarkedMomentStatement_of_open
    (O11 : SFLean.Full.Contrib.RESID403.NativeEuclideanExtensionStatement)
    (O12 : SFLean.Full.Contrib.RESID406.EuclideanWeightedKernelStatement)
    (O13 : SFLean.Full.Contrib.RESID406.PeriodicWeightedKernelStatement)
    : SFLean.Full.Contrib.SUPC.MarkedMomentStatement := by
  have r3 : SFLean.Full.Contrib.CMM.CommonSlabDictionaryStatement := SFLean.Full.W.CMM01.CommonSlabDictionaryStatement_holds
  have r4 : SFLean.Full.Thermal.Slab.GaussianMaximumStatement := SFLean.Full.W.AFC.GaussianMaximumStatement_holds
  have r5 : SFLean.Full.Thermal.Slab.ExitCountFiniteStatement := SFLean.Full.W.AMM44.ExitCountFiniteStatement_holds
  have r6 : SFLean.Full.Thermal.Slab.DeterministicMarkovStatement := SFLean.Full.W.AMM45.DeterministicMarkovStatement_holds
  have r7 : SFLean.Full.Thermal.Slab.ExitStopAdaptedStatement := SFLean.Full.W.AMM46.ExitStopAdaptedStatement_holds
  have r8 : SFLean.Full.Thermal.Slab.GridMarkovFromDeterministicStatement := SFLean.Full.W.AMM47.GridMarkovFromDeterministicStatement_holds
  have r9 : SFLean.Full.Thermal.Slab.ExitMarkovFromGridStatement := SFLean.Full.W.AMM48.ExitMarkovFromGridStatement_holds
  have r10 : SFLean.Full.Contrib.AMM.ExitLaplaceReductionStatement := SFLean.Full.W.AMM10.ExitLaplaceReductionStatement_holds
  have r11 : SFLean.Full.Contrib.CMM.ExitLaplaceReductionStatement := SFLean.Full.W.CMM.ExitLaplaceReductionStatement_of_torus r10
  have r12 : SFLean.Full.Contrib.AMM.BinGeometryReductionStatement := SFLean.Full.W.AMM11.BinGeometryReductionStatement_holds
  have r13 : SFLean.Full.Contrib.CMM.BinGeometryReductionStatement := SFLean.Full.W.CMM.BinGeometryReductionStatement_of_torus r12
  have r14 : SFLean.Full.Contrib.AMM12.FirstHalfBridgeDominationStatement := SFLean.Full.W.RESID17.FirstHalfBridgeDominationStatement_holds
  have r15 : SFLean.Full.Contrib.AMM12.ExitLaplaceExtensionStatement := SFLean.Full.W.RESID16.ExitLaplaceExtensionStatement_holds
  have r16 : SFLean.Full.Contrib.AMM.ExitKernelSelectionStatement := SFLean.Full.W.AMM12.ExitKernelSelectionStatement_of_residuals r14 r15
  have r17 : SFLean.Full.Contrib.CMM.ExitKernelSelectionStatement := SFLean.Full.W.CMM.ExitKernelSelectionStatement_of_torus r16
  have r18 : SFLean.Full.Contrib.AMM.RareKernelSelectionStatement := SFLean.Full.W.AMM13.RareKernelSelectionStatement_holds
  have r19 : SFLean.Full.Contrib.CMM.RareKernelSelectionStatement := SFLean.Full.W.CMM.RareKernelSelectionStatement_of_torus r18
  have r20 : SFLean.Full.Contrib.AMM.TubeSelectionStatement := SFLean.Full.W.AMM14.TubeSelectionStatement_holds
  have r21 : SFLean.Full.Contrib.CMM.TubeSelectionStatement := SFLean.Full.W.CMM.TubeSelectionStatement_of_torus r20
  have r22 : SFLean.Full.Contrib.AMM.InterpolationReductionStatement := SFLean.Full.W.AMM15.InterpolationReductionStatement_holds
  have r23 : SFLean.Full.Contrib.CMM.InterpolationReductionStatement := SFLean.Full.W.CMM.InterpolationReductionStatement_of_torus r22
  have r24 : SFLean.Full.Contrib.AMM.NeighborhoodCoverSupplyStatement := SFLean.Full.W.AMM16.NeighborhoodCoverSupplyStatement_holds
  have r25 : SFLean.Full.Contrib.CMM.NeighborhoodCoverSupplyStatement := SFLean.Full.W.CMM.NeighborhoodCoverSupplyStatement_of_torus r24
  have r26 : SFLean.Full.Contrib.CMM.OriginalSpectrumStatement := SFLean.Full.W.CMM06.OriginalSpectrumStatement_holds
  have r27 : SFLean.Full.Contrib.CMM07.NativeCoreDensityStatement := SFLean.Full.W.RESID306.NativeCoreDensityStatement_holds
  have r28 : SFLean.Full.Contrib.CMM07.NativeCoreCompactEmbeddingStatement := SFLean.Full.W.RESID307.NativeCoreCompactEmbeddingStatement_holds
  have r29 : SFLean.Full.Contrib.CMM07.WeakEigenbasisFormExpansionStatement := SFLean.Full.W.RESID308.WeakEigenbasisFormExpansionStatement_holds
  have r30 : SFLean.Full.Contrib.RESID4.NativeCellEstimateStatement := SFLean.Full.W.RESID5.RESID4_NativeCellEstimateStatement_of_NativeEuclideanExtensionStatement O11
  have r31 : SFLean.Full.Contrib.CMM07.NativeWeakHeatSummabilityStatement := SFLean.Full.W.RESID4.NativeWeakHeatSummabilityStatement_of_NativeCellEstimateStatement r30
  have r32 : SFLean.Full.Contrib.CMM.SectorSpectrumStatement := SFLean.Full.W.CMM07.SectorSpectrumStatement_of_native_residuals r27 r28 r29 r31
  have r33 : SFLean.Full.Contrib.CMM08.EuclideanSectorEnergyTransportStatement := SFLean.Full.W.RESID310.EuclideanSectorEnergyTransportStatement_holds
  have r34 : SFLean.Full.Contrib.RESID4.PeriodicCoreChartStatement := SFLean.Full.W.RESID5.RESID4_PeriodicCoreChartStatement_holds
  have r35 : SFLean.Full.Contrib.RESID4.PeriodicLiftMassStatement := SFLean.Full.W.RESID5.RESID4_PeriodicLiftMassStatement_holds
  have r36 : SFLean.Full.Contrib.CMM08.PeriodicSectorEnergyTransportStatement := SFLean.Full.W.RESID4.PeriodicSectorEnergyTransportStatement_of_periodicHubs r34 r35
  have r37 : SFLean.Full.Contrib.CMM.SectorFKDictionaryStatement := SFLean.Full.W.CMM08.SectorFKDictionaryStatement_of_residuals r33 r36
  have r38 : SFLean.Full.Contrib.CMM.OriginalTraceDictionaryStatement := SFLean.Full.W.CMM09.OriginalTraceDictionaryStatement_holds
  have r39 : SFLean.Full.Contrib.CMM.ColorMapsStatement := SFLean.Full.W.CMM17.ColorMapsStatement_holds
  have r40 : SFLean.Full.Contrib.CMM.ColorSpectrumStatement := SFLean.Full.W.CMM18.ColorSpectrumStatement_holds
  have r41 : SFLean.Full.Contrib.CMM.GradientOperatorStatement := SFLean.Full.W.CMM19.GradientOperatorStatement_holds
  have r42 : SFLean.Full.Contrib.CMM.WeakProductStatement := SFLean.Full.W.CMM20.WeakProductStatement_holds
  have r43 : SFLean.Full.Contrib.CMM.TiltedSpectrumStatement := SFLean.Full.W.CMM21.TiltedSpectrumStatement_holds
  have r44 : SFLean.Full.Contrib.CMM.ProductRealizationStatement := SFLean.Full.W.CMM22.ProductRealizationStatement_holds
  have r45 : SFLean.Full.Contrib.RESID4.ColoredFieldEnergyStatement := SFLean.Full.W.RESID5.RESID4_ColoredFieldEnergyStatement_of_EuclideanWeightedKernelStatement_and_PeriodicWeightedKernelStatement O12 O13
  have r46 : SFLean.Full.Contrib.CMM24.NativeTiltedHeatActionStatement := SFLean.Full.W.RESID4.CMM_NativeTiltedHeatActionStatement_of_ColoredFieldEnergyStatement r45
  have r47 : SFLean.Full.Contrib.CMM24.MixedHalfConvolutionStatement := SFLean.Full.W.RESID312.MixedHalfConvolutionStatement_holds
  have r48 : SFLean.Full.Contrib.CMM.TiltedLoopTraceStatement := SFLean.Full.W.CMM24.TiltedLoopTraceStatement_of_residuals r46 r47
  have r49 : SFLean.Full.Fix2.THM2.ColorFieldBoundStatementV2 := SFLean.Full.W.AMM49.ColorFieldBoundStatementV2_holds
  have r50 : SFLean.Full.Contrib.CMM.FieldEnvelopeStatement := SFLean.Full.W.CMM26.FieldEnvelopeStatement_holds
  have r51 : SFLean.Full.Contrib.CMM.FieldExpectationStatement := SFLean.Full.W.CMM27.FieldExpectationStatement_holds
  have r52 : SFLean.Full.Contrib.CMM25.LoopCutMarginalStatement := SFLean.Full.W.RESID314.LoopCutMarginalStatement_holds
  have r53 : SFLean.Full.Contrib.CMM.FieldDerivativeSupplyStatement := SFLean.Full.W.CMM25.FieldDerivativeSupplyStatement_of_cutMarginal r52
  have r54 : SFLean.Full.Contrib.CMM.OccupationEnumerationStatement := SFLean.Full.W.CMM29.OccupationEnumerationStatement_holds
  have r55 : SFLean.Full.Contrib.CMM.OccupationFactorizationStatement := SFLean.Full.W.CMM30.OccupationFactorizationStatement_holds
  have r56 : SFLean.Full.Contrib.CMM.AuxiliaryHeatTraceStatement := SFLean.Full.W.CMM33.AuxiliaryHeatTraceStatement_holds
  have r57 : SFLean.Full.Contrib.CMM.CanonicalCycleStatement := SFLean.Full.W.CMM34.CanonicalCycleStatement_holds
  have r58 : SFLean.Full.Contrib.CMM.CycleIndexStatement := SFLean.Full.W.CMM35.CycleIndexStatement_holds
  have r59 : SFLean.Full.Contrib.CMM.GrandExponentialStatement := SFLean.Full.W.CMM36.GrandExponentialStatement_holds
  have r60 : SFLean.Full.Contrib.CMM.CycleSeriesBoundStatement := SFLean.Full.W.CMM37.CycleSeriesBoundStatement_holds
  have r61 : SFLean.Full.Contrib.SUPC.MarkedMomentStatement := SFLean.Full.Contrib.CMM.markedMoment_of_leaves r3 r4 r5 r6 r7 r8 r9 r11 r13 r17 r19 r21 r23 r25 r26 r32 r37 r38 r39 r40 r41 r42 r43 r44 r48 r49 r50 r51 r53 r54 r55 r56 r57 r58 r59 r60
  exact r61

end SFLean.Full.W.CLOSE2
