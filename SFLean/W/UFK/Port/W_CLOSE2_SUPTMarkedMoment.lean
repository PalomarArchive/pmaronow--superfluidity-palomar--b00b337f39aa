module

public import SFLean.W.CLOSE2.SUPTMarkedMoment
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CMM_Dict
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CMM08_Energy
public import SFLean.W.UFK.Port.W_CMM_TorusAdapters
public import SFLean.W.UFK.Port.W_CMM08_Close
public import SFLean.W.UFK.Port.W_RESID310_Close
public import SFLean.W.UFK.Port.W_RESID4_Parents

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CLOSE2


theorem P_W_CLOSE2_MarkedMomentStatement_of_open
    (hFK : SFLean.Full.Contrib.UFK.BasisStatement)
    (O11 : _root_.SFLean.Full.Contrib.RESID403.NativeEuclideanExtensionStatement)
    (O22 : _root_.SFLean.Full.Contrib.RESID414.SectorPairingStatement)
    : _root_.SFLean.Full.Contrib.SUPT.MarkedMomentStatement := by
  have r3 : _root_.SFLean.Full.Contrib.AMM.CommonSlabDictionaryStatement := _root_.SFLean.Full.W.DEDUP201.CommonSlabDictionaryStatement_holds
  have r4 : _root_.SFLean.Full.Contrib.AMM.DiameterDictionaryStatement := _root_.SFLean.Full.W.DEDUP2.DiameterDictionaryStatement_holds
  have r5 : _root_.SFLean.Full.Contrib.AMM.RegularDictionaryStatement := _root_.SFLean.Full.W.DEDUP2.RegularDictionaryStatement_holds
  have r6 : _root_.SFLean.Full.Contrib.AMM.FrozenStatisticMeasurabilityStatement := _root_.SFLean.Full.W.DEDUP2.FrozenStatisticMeasurabilityStatement_holds
  have r7 : _root_.SFLean.Full.Thermal.Slab.GaussianMaximumStatement := _root_.SFLean.Full.W.AFC.GaussianMaximumStatement_holds
  have r8 : _root_.SFLean.Full.Thermal.Slab.ExitCountFiniteStatement := _root_.SFLean.Full.W.AMM44.ExitCountFiniteStatement_holds
  have r9 : _root_.SFLean.Full.Thermal.Slab.DeterministicMarkovStatement := _root_.SFLean.Full.W.AMM45.DeterministicMarkovStatement_holds
  have r10 : _root_.SFLean.Full.Thermal.Slab.ExitStopAdaptedStatement := _root_.SFLean.Full.W.AMM46.ExitStopAdaptedStatement_holds
  have r11 : _root_.SFLean.Full.Thermal.Slab.GridMarkovFromDeterministicStatement := _root_.SFLean.Full.W.AMM47.GridMarkovFromDeterministicStatement_holds
  have r12 : _root_.SFLean.Full.Thermal.Slab.ExitMarkovFromGridStatement := _root_.SFLean.Full.W.AMM48.ExitMarkovFromGridStatement_holds
  have r13 : _root_.SFLean.Full.Contrib.AMM.ExitLaplaceReductionStatement := _root_.SFLean.Full.W.AMM10.ExitLaplaceReductionStatement_holds
  have r14 : _root_.SFLean.Full.Contrib.AMM.BinGeometryReductionStatement := _root_.SFLean.Full.W.AMM11.BinGeometryReductionStatement_holds
  have r15 : _root_.SFLean.Full.Contrib.AMM12.FirstHalfBridgeDominationStatement := _root_.SFLean.Full.W.RESID17.FirstHalfBridgeDominationStatement_holds
  have r16 : _root_.SFLean.Full.Contrib.AMM12.ExitLaplaceExtensionStatement := _root_.SFLean.Full.W.RESID16.ExitLaplaceExtensionStatement_holds
  have r17 : _root_.SFLean.Full.Contrib.AMM.ExitKernelSelectionStatement := _root_.SFLean.Full.W.AMM12.ExitKernelSelectionStatement_of_residuals r15 r16
  have r18 : _root_.SFLean.Full.Contrib.AMM.RareKernelSelectionStatement := _root_.SFLean.Full.W.AMM13.RareKernelSelectionStatement_holds
  have r19 : _root_.SFLean.Full.Contrib.AMM.TubeSelectionStatement := _root_.SFLean.Full.W.AMM14.TubeSelectionStatement_holds
  have r20 : _root_.SFLean.Full.Contrib.AMM.InterpolationReductionStatement := _root_.SFLean.Full.W.AMM15.InterpolationReductionStatement_holds
  have r21 : _root_.SFLean.Full.Contrib.AMM.NeighborhoodCoverSupplyStatement := _root_.SFLean.Full.W.AMM16.NeighborhoodCoverSupplyStatement_holds
  have r22 : _root_.SFLean.Full.Contrib.AMM.OriginalSpectrumStatement := _root_.SFLean.Full.W.DEDUP202.OriginalSpectrumStatement_holds
  have r23 : _root_.SFLean.Full.Contrib.CMM07.NativeCoreDensityStatement := _root_.SFLean.Full.W.RESID306.NativeCoreDensityStatement_holds
  have r24 : _root_.SFLean.Full.Contrib.CMM07.NativeCoreCompactEmbeddingStatement := _root_.SFLean.Full.W.RESID307.NativeCoreCompactEmbeddingStatement_holds
  have r25 : _root_.SFLean.Full.Contrib.CMM07.WeakEigenbasisFormExpansionStatement := _root_.SFLean.Full.W.RESID308.WeakEigenbasisFormExpansionStatement_holds
  have r26 : _root_.SFLean.Full.Contrib.RESID4.NativeCellEstimateStatement := _root_.SFLean.Full.W.RESID5.RESID4_NativeCellEstimateStatement_of_NativeEuclideanExtensionStatement O11
  have r27 : _root_.SFLean.Full.Contrib.CMM07.NativeWeakHeatSummabilityStatement := _root_.SFLean.Full.W.RESID4.NativeWeakHeatSummabilityStatement_of_NativeCellEstimateStatement r26
  have r28 : _root_.SFLean.Full.Contrib.CMM.SectorSpectrumStatement := _root_.SFLean.Full.W.CMM07.SectorSpectrumStatement_of_native_residuals r23 r24 r25 r27
  have r29 : _root_.SFLean.Full.Contrib.AMM.SectorSpectrumStatement := _root_.SFLean.Full.W.CMM.SectorSpectrumStatement_to_torus r28
  have r30 : SFLean.Full.Contrib.UFK.P_Contrib_CMM08_EuclideanSectorEnergyTransportStatement := SFLean.Full.W.UFK.P_W_RESID310_EuclideanSectorEnergyTransportStatement_holds
  have r31 : _root_.SFLean.Full.Contrib.RESID4.PeriodicCoreChartStatement := _root_.SFLean.Full.W.RESID5.RESID4_PeriodicCoreChartStatement_holds
  have r32 : _root_.SFLean.Full.Contrib.RESID4.PeriodicLiftMassStatement := _root_.SFLean.Full.W.RESID5.RESID4_PeriodicLiftMassStatement_holds
  have r33 : SFLean.Full.Contrib.UFK.P_Contrib_CMM08_PeriodicSectorEnergyTransportStatement := SFLean.Full.W.UFK.P_W_RESID4_PeriodicSectorEnergyTransportStatement_of_periodicHubs r31 r32
  have r34 : SFLean.Full.Contrib.UFK.P_Contrib_CMM_SectorFKDictionaryStatement := SFLean.Full.W.UFK.P_W_CMM08_SectorFKDictionaryStatement_of_residuals r30 r33
  have r35 : _root_.SFLean.Full.Contrib.AMM.SectorFKDictionaryStatement := SFLean.Full.W.UFK.P_W_CMM_SectorFKDictionaryStatement_to_torus hFK r34
  have r36 : _root_.SFLean.Full.Contrib.AMM.OriginalTraceDictionaryStatement := _root_.SFLean.Full.W.DEDUP203.OriginalTraceDictionaryStatement_holds
  have r37 : _root_.SFLean.Full.Contrib.AMM.ColorMapsStatement := _root_.SFLean.Full.W.AMM17.ColorMapsStatement_holds
  have r38 : _root_.SFLean.Full.Contrib.AMM.ColorSpectrumStatement := _root_.SFLean.Full.W.AMM18.ColorSpectrumStatement_holds
  have r39 : _root_.SFLean.Full.Contrib.AMM.GradientOperatorStatement := _root_.SFLean.Full.W.AMM19.GradientOperatorStatement_holds
  have r40 : _root_.SFLean.Full.Contrib.CMM.WeakProductStatement := _root_.SFLean.Full.W.CMM20.WeakProductStatement_holds
  have r41 : _root_.SFLean.Full.Contrib.AMM.WeakProductStatement := _root_.SFLean.Full.W.CMM.WeakProductStatement_to_torus r40
  have r42 : _root_.SFLean.Full.Contrib.AMM.TiltedSpectrumStatement := _root_.SFLean.Full.W.AMM21.TiltedSpectrumStatement_holds
  have r43 : _root_.SFLean.Full.Contrib.AMM.ProductRealizationStatement := _root_.SFLean.Full.W.AMM22.ProductRealizationStatement_holds
  have r44 : _root_.SFLean.Full.Contrib.RESID4.TorusSectorFieldStatement := _root_.SFLean.Full.W.RESID5.RESID4_TorusSectorFieldStatement_of_SectorPairingStatement O22
  have r45 : _root_.SFLean.Full.Contrib.RESID21.NativeTiltedHeatActionStatement := _root_.SFLean.Full.W.RESID4.AMM_NativeTiltedHeatActionStatement_of_TorusSectorFieldStatement r44
  have r46 : _root_.SFLean.Full.Contrib.AMM24.TiltedHalfKernelStatement := _root_.SFLean.Full.W.RESID21.TiltedHalfKernelStatement_of_residuals r45
  have r47 : _root_.SFLean.Full.Contrib.AMM24.MixedHalfConvolutionStatement := _root_.SFLean.Full.W.RESID20.MixedHalfConvolutionStatement_holds
  have r48 : _root_.SFLean.Full.Contrib.AMM.TiltedLoopTraceStatement := _root_.SFLean.Full.W.AMM24.TiltedLoopTraceStatement_of_residuals r46 r47
  have r49 : _root_.SFLean.Full.Fix2.THM2.ColorFieldBoundStatementV2 := _root_.SFLean.Full.W.AMM49.ColorFieldBoundStatementV2_holds
  have r50 : _root_.SFLean.Full.Contrib.AMM.FieldEnvelopeStatement := _root_.SFLean.Full.W.AMM26.FieldEnvelopeStatement_holds
  have r51 : _root_.SFLean.Full.Contrib.AMM.FieldExpectationStatement := _root_.SFLean.Full.W.AMM27.FieldExpectationStatement_holds
  have r52 : _root_.SFLean.Full.Contrib.AMM25.LoopInsertionStatement := _root_.SFLean.Full.W.RESID218.LoopInsertionStatement_holds
  have r53 : _root_.SFLean.Full.Contrib.AMM.FieldDerivativeSupplyStatement := _root_.SFLean.Full.W.AMM25.FieldDerivativeSupplyStatement_of_loopInsertion r52
  have r54 : _root_.SFLean.Full.Contrib.AMM.OccupationEnumerationStatement := _root_.SFLean.Full.W.AMM29.OccupationEnumerationStatement_holds
  have r55 : _root_.SFLean.Full.Contrib.AMM.OccupationFactorizationStatement := _root_.SFLean.Full.W.AMM30.OccupationFactorizationStatement_holds
  have r56 : _root_.SFLean.Full.Contrib.AMM.AuxiliaryHeatTraceStatement := _root_.SFLean.Full.W.AMM33.AuxiliaryHeatTraceStatement_holds
  have r57 : _root_.SFLean.Full.Contrib.AMM.CanonicalCycleStatement := _root_.SFLean.Full.W.AMM34.CanonicalCycleStatement_holds
  have r58 : _root_.SFLean.Full.Contrib.AMM.CycleIndexStatement := _root_.SFLean.Full.W.AMM35.CycleIndexStatement_holds
  have r59 : _root_.SFLean.Full.Contrib.AMM.GrandExponentialStatement := _root_.SFLean.Full.W.AMM36.GrandExponentialStatement_holds
  have r60 : _root_.SFLean.Full.Contrib.AMM.CycleSeriesBoundStatement := _root_.SFLean.Full.W.AMM37.CycleSeriesBoundStatement_holds
  have r61 : _root_.SFLean.Full.Contrib.SUPT.MarkedMomentStatement := _root_.SFLean.Full.Contrib.AMM.markedMoment_of_leaves r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r17 r18 r19 r20 r21 r22 r29 r35 r36 r37 r38 r39 r41 r42 r43 r48 r49 r50 r51 r53 r54 r55 r56 r57 r58 r59 r60
  exact r61

end SFLean.Full.W.UFK
