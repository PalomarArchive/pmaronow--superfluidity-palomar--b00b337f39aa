module

public import SFLean.W.CLOSE2.Imports

@[expose] public section

namespace SFLean.Full.W.CLOSE2

theorem MarkedMomentStatement_of_open
    (hFK : SFLean.Full.Contrib.BHYP.FeynmanKacStatement)
    (O11 : SFLean.Full.Contrib.RESID403.NativeEuclideanExtensionStatement)
    (O22 : SFLean.Full.Contrib.RESID414.SectorPairingStatement)
    : SFLean.Full.Contrib.SUPT.MarkedMomentStatement := by
  have r3 : SFLean.Full.Contrib.AMM.CommonSlabDictionaryStatement := SFLean.Full.W.DEDUP201.CommonSlabDictionaryStatement_holds
  have r4 : SFLean.Full.Contrib.AMM.DiameterDictionaryStatement := SFLean.Full.W.DEDUP2.DiameterDictionaryStatement_holds
  have r5 : SFLean.Full.Contrib.AMM.RegularDictionaryStatement := SFLean.Full.W.DEDUP2.RegularDictionaryStatement_holds
  have r6 : SFLean.Full.Contrib.AMM.FrozenStatisticMeasurabilityStatement := SFLean.Full.W.DEDUP2.FrozenStatisticMeasurabilityStatement_holds
  have r7 : SFLean.Full.Thermal.Slab.GaussianMaximumStatement := SFLean.Full.W.AFC.GaussianMaximumStatement_holds
  have r8 : SFLean.Full.Thermal.Slab.ExitCountFiniteStatement := SFLean.Full.W.AMM44.ExitCountFiniteStatement_holds
  have r9 : SFLean.Full.Thermal.Slab.DeterministicMarkovStatement := SFLean.Full.W.AMM45.DeterministicMarkovStatement_holds
  have r10 : SFLean.Full.Thermal.Slab.ExitStopAdaptedStatement := SFLean.Full.W.AMM46.ExitStopAdaptedStatement_holds
  have r11 : SFLean.Full.Thermal.Slab.GridMarkovFromDeterministicStatement := SFLean.Full.W.AMM47.GridMarkovFromDeterministicStatement_holds
  have r12 : SFLean.Full.Thermal.Slab.ExitMarkovFromGridStatement := SFLean.Full.W.AMM48.ExitMarkovFromGridStatement_holds
  have r13 : SFLean.Full.Contrib.AMM.ExitLaplaceReductionStatement := SFLean.Full.W.AMM10.ExitLaplaceReductionStatement_holds
  have r14 : SFLean.Full.Contrib.AMM.BinGeometryReductionStatement := SFLean.Full.W.AMM11.BinGeometryReductionStatement_holds
  have r15 : SFLean.Full.Contrib.AMM12.FirstHalfBridgeDominationStatement := SFLean.Full.W.RESID17.FirstHalfBridgeDominationStatement_holds
  have r16 : SFLean.Full.Contrib.AMM12.ExitLaplaceExtensionStatement := SFLean.Full.W.RESID16.ExitLaplaceExtensionStatement_holds
  have r17 : SFLean.Full.Contrib.AMM.ExitKernelSelectionStatement := SFLean.Full.W.AMM12.ExitKernelSelectionStatement_of_residuals r15 r16
  have r18 : SFLean.Full.Contrib.AMM.RareKernelSelectionStatement := SFLean.Full.W.AMM13.RareKernelSelectionStatement_holds
  have r19 : SFLean.Full.Contrib.AMM.TubeSelectionStatement := SFLean.Full.W.AMM14.TubeSelectionStatement_holds
  have r20 : SFLean.Full.Contrib.AMM.InterpolationReductionStatement := SFLean.Full.W.AMM15.InterpolationReductionStatement_holds
  have r21 : SFLean.Full.Contrib.AMM.NeighborhoodCoverSupplyStatement := SFLean.Full.W.AMM16.NeighborhoodCoverSupplyStatement_holds
  have r22 : SFLean.Full.Contrib.AMM.OriginalSpectrumStatement := SFLean.Full.W.DEDUP202.OriginalSpectrumStatement_holds
  have r23 : SFLean.Full.Contrib.CMM07.NativeCoreDensityStatement := SFLean.Full.W.RESID306.NativeCoreDensityStatement_holds
  have r24 : SFLean.Full.Contrib.CMM07.NativeCoreCompactEmbeddingStatement := SFLean.Full.W.RESID307.NativeCoreCompactEmbeddingStatement_holds
  have r25 : SFLean.Full.Contrib.CMM07.WeakEigenbasisFormExpansionStatement := SFLean.Full.W.RESID308.WeakEigenbasisFormExpansionStatement_holds
  have r26 : SFLean.Full.Contrib.RESID4.NativeCellEstimateStatement := SFLean.Full.W.RESID5.RESID4_NativeCellEstimateStatement_of_NativeEuclideanExtensionStatement O11
  have r27 : SFLean.Full.Contrib.CMM07.NativeWeakHeatSummabilityStatement := SFLean.Full.W.RESID4.NativeWeakHeatSummabilityStatement_of_NativeCellEstimateStatement r26
  have r28 : SFLean.Full.Contrib.CMM.SectorSpectrumStatement := SFLean.Full.W.CMM07.SectorSpectrumStatement_of_native_residuals r23 r24 r25 r27
  have r29 : SFLean.Full.Contrib.AMM.SectorSpectrumStatement := SFLean.Full.W.CMM.SectorSpectrumStatement_to_torus r28
  have r30 : SFLean.Full.Contrib.CMM08.EuclideanSectorEnergyTransportStatement := SFLean.Full.W.RESID310.EuclideanSectorEnergyTransportStatement_holds
  have r31 : SFLean.Full.Contrib.RESID4.PeriodicCoreChartStatement := SFLean.Full.W.RESID5.RESID4_PeriodicCoreChartStatement_holds
  have r32 : SFLean.Full.Contrib.RESID4.PeriodicLiftMassStatement := SFLean.Full.W.RESID5.RESID4_PeriodicLiftMassStatement_holds
  have r33 : SFLean.Full.Contrib.CMM08.PeriodicSectorEnergyTransportStatement := SFLean.Full.W.RESID4.PeriodicSectorEnergyTransportStatement_of_periodicHubs r31 r32
  have r34 : SFLean.Full.Contrib.CMM.SectorFKDictionaryStatement := SFLean.Full.W.CMM08.SectorFKDictionaryStatement_of_residuals r30 r33
  have r35 : SFLean.Full.Contrib.AMM.SectorFKDictionaryStatement := SFLean.Full.W.CMM.SectorFKDictionaryStatement_to_torus hFK r34
  have r36 : SFLean.Full.Contrib.AMM.OriginalTraceDictionaryStatement := SFLean.Full.W.DEDUP203.OriginalTraceDictionaryStatement_holds
  have r37 : SFLean.Full.Contrib.AMM.ColorMapsStatement := SFLean.Full.W.AMM17.ColorMapsStatement_holds
  have r38 : SFLean.Full.Contrib.AMM.ColorSpectrumStatement := SFLean.Full.W.AMM18.ColorSpectrumStatement_holds
  have r39 : SFLean.Full.Contrib.AMM.GradientOperatorStatement := SFLean.Full.W.AMM19.GradientOperatorStatement_holds
  have r40 : SFLean.Full.Contrib.CMM.WeakProductStatement := SFLean.Full.W.CMM20.WeakProductStatement_holds
  have r41 : SFLean.Full.Contrib.AMM.WeakProductStatement := SFLean.Full.W.CMM.WeakProductStatement_to_torus r40
  have r42 : SFLean.Full.Contrib.AMM.TiltedSpectrumStatement := SFLean.Full.W.AMM21.TiltedSpectrumStatement_holds
  have r43 : SFLean.Full.Contrib.AMM.ProductRealizationStatement := SFLean.Full.W.AMM22.ProductRealizationStatement_holds
  have r44 : SFLean.Full.Contrib.RESID4.TorusSectorFieldStatement := SFLean.Full.W.RESID5.RESID4_TorusSectorFieldStatement_of_SectorPairingStatement O22
  have r45 : SFLean.Full.Contrib.RESID21.NativeTiltedHeatActionStatement := SFLean.Full.W.RESID4.AMM_NativeTiltedHeatActionStatement_of_TorusSectorFieldStatement r44
  have r46 : SFLean.Full.Contrib.AMM24.TiltedHalfKernelStatement := SFLean.Full.W.RESID21.TiltedHalfKernelStatement_of_residuals r45
  have r47 : SFLean.Full.Contrib.AMM24.MixedHalfConvolutionStatement := SFLean.Full.W.RESID20.MixedHalfConvolutionStatement_holds
  have r48 : SFLean.Full.Contrib.AMM.TiltedLoopTraceStatement := SFLean.Full.W.AMM24.TiltedLoopTraceStatement_of_residuals r46 r47
  have r49 : SFLean.Full.Fix2.THM2.ColorFieldBoundStatementV2 := SFLean.Full.W.AMM49.ColorFieldBoundStatementV2_holds
  have r50 : SFLean.Full.Contrib.AMM.FieldEnvelopeStatement := SFLean.Full.W.AMM26.FieldEnvelopeStatement_holds
  have r51 : SFLean.Full.Contrib.AMM.FieldExpectationStatement := SFLean.Full.W.AMM27.FieldExpectationStatement_holds
  have r52 : SFLean.Full.Contrib.AMM25.LoopInsertionStatement := SFLean.Full.W.RESID218.LoopInsertionStatement_holds
  have r53 : SFLean.Full.Contrib.AMM.FieldDerivativeSupplyStatement := SFLean.Full.W.AMM25.FieldDerivativeSupplyStatement_of_loopInsertion r52
  have r54 : SFLean.Full.Contrib.AMM.OccupationEnumerationStatement := SFLean.Full.W.AMM29.OccupationEnumerationStatement_holds
  have r55 : SFLean.Full.Contrib.AMM.OccupationFactorizationStatement := SFLean.Full.W.AMM30.OccupationFactorizationStatement_holds
  have r56 : SFLean.Full.Contrib.AMM.AuxiliaryHeatTraceStatement := SFLean.Full.W.AMM33.AuxiliaryHeatTraceStatement_holds
  have r57 : SFLean.Full.Contrib.AMM.CanonicalCycleStatement := SFLean.Full.W.AMM34.CanonicalCycleStatement_holds
  have r58 : SFLean.Full.Contrib.AMM.CycleIndexStatement := SFLean.Full.W.AMM35.CycleIndexStatement_holds
  have r59 : SFLean.Full.Contrib.AMM.GrandExponentialStatement := SFLean.Full.W.AMM36.GrandExponentialStatement_holds
  have r60 : SFLean.Full.Contrib.AMM.CycleSeriesBoundStatement := SFLean.Full.W.AMM37.CycleSeriesBoundStatement_holds
  have r61 : SFLean.Full.Contrib.SUPT.MarkedMomentStatement := SFLean.Full.Contrib.AMM.markedMoment_of_leaves r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r17 r18 r19 r20 r21 r22 r29 r35 r36 r37 r38 r39 r41 r42 r43 r48 r49 r50 r51 r53 r54 r55 r56 r57 r58 r59 r60
  exact r61

end SFLean.Full.W.CLOSE2
