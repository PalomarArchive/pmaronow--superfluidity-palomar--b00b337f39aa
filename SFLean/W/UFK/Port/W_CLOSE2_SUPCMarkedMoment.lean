module

public import SFLean.W.CLOSE2.SUPCMarkedMoment
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CMM_Close
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CMM_Dict
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CMM_OperatorLeaves
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CMM08_Energy
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CMM24_NativeHeat
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_RESID4_Native
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_SUPC_Residuals
public import SFLean.W.UFK.Port.W_CMM06_Original
public import SFLean.W.UFK.Port.W_CMM08_Close
public import SFLean.W.UFK.Port.W_CMM24_Close
public import SFLean.W.UFK.Port.W_RESID310_Close
public import SFLean.W.UFK.Port.W_RESID4_Parents
public import SFLean.W.UFK.Port.W_RESID5_Adapters

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CLOSE2


theorem P_W_CLOSE2_ContainerMarkedMomentStatement_of_open
    (O11 : _root_.SFLean.Full.Contrib.RESID403.NativeEuclideanExtensionStatement)
    (O12 : _root_.SFLean.Full.Contrib.RESID406.EuclideanWeightedKernelStatement)
    (O13 : _root_.SFLean.Full.Contrib.RESID406.PeriodicWeightedKernelStatement)
    : SFLean.Full.Contrib.UFK.P_Contrib_SUPC_MarkedMomentStatement := by
  have r3 : _root_.SFLean.Full.Contrib.CMM.CommonSlabDictionaryStatement := _root_.SFLean.Full.W.CMM01.CommonSlabDictionaryStatement_holds
  have r4 : _root_.SFLean.Full.Thermal.Slab.GaussianMaximumStatement := _root_.SFLean.Full.W.AFC.GaussianMaximumStatement_holds
  have r5 : _root_.SFLean.Full.Thermal.Slab.ExitCountFiniteStatement := _root_.SFLean.Full.W.AMM44.ExitCountFiniteStatement_holds
  have r6 : _root_.SFLean.Full.Thermal.Slab.DeterministicMarkovStatement := _root_.SFLean.Full.W.AMM45.DeterministicMarkovStatement_holds
  have r7 : _root_.SFLean.Full.Thermal.Slab.ExitStopAdaptedStatement := _root_.SFLean.Full.W.AMM46.ExitStopAdaptedStatement_holds
  have r8 : _root_.SFLean.Full.Thermal.Slab.GridMarkovFromDeterministicStatement := _root_.SFLean.Full.W.AMM47.GridMarkovFromDeterministicStatement_holds
  have r9 : _root_.SFLean.Full.Thermal.Slab.ExitMarkovFromGridStatement := _root_.SFLean.Full.W.AMM48.ExitMarkovFromGridStatement_holds
  have r10 : _root_.SFLean.Full.Contrib.AMM.ExitLaplaceReductionStatement := _root_.SFLean.Full.W.AMM10.ExitLaplaceReductionStatement_holds
  have r11 : _root_.SFLean.Full.Contrib.CMM.ExitLaplaceReductionStatement := _root_.SFLean.Full.W.CMM.ExitLaplaceReductionStatement_of_torus r10
  have r12 : _root_.SFLean.Full.Contrib.AMM.BinGeometryReductionStatement := _root_.SFLean.Full.W.AMM11.BinGeometryReductionStatement_holds
  have r13 : _root_.SFLean.Full.Contrib.CMM.BinGeometryReductionStatement := _root_.SFLean.Full.W.CMM.BinGeometryReductionStatement_of_torus r12
  have r14 : _root_.SFLean.Full.Contrib.AMM12.FirstHalfBridgeDominationStatement := _root_.SFLean.Full.W.RESID17.FirstHalfBridgeDominationStatement_holds
  have r15 : _root_.SFLean.Full.Contrib.AMM12.ExitLaplaceExtensionStatement := _root_.SFLean.Full.W.RESID16.ExitLaplaceExtensionStatement_holds
  have r16 : _root_.SFLean.Full.Contrib.AMM.ExitKernelSelectionStatement := _root_.SFLean.Full.W.AMM12.ExitKernelSelectionStatement_of_residuals r14 r15
  have r17 : _root_.SFLean.Full.Contrib.CMM.ExitKernelSelectionStatement := _root_.SFLean.Full.W.CMM.ExitKernelSelectionStatement_of_torus r16
  have r18 : _root_.SFLean.Full.Contrib.AMM.RareKernelSelectionStatement := _root_.SFLean.Full.W.AMM13.RareKernelSelectionStatement_holds
  have r19 : _root_.SFLean.Full.Contrib.CMM.RareKernelSelectionStatement := _root_.SFLean.Full.W.CMM.RareKernelSelectionStatement_of_torus r18
  have r20 : _root_.SFLean.Full.Contrib.AMM.TubeSelectionStatement := _root_.SFLean.Full.W.AMM14.TubeSelectionStatement_holds
  have r21 : _root_.SFLean.Full.Contrib.CMM.TubeSelectionStatement := _root_.SFLean.Full.W.CMM.TubeSelectionStatement_of_torus r20
  have r22 : _root_.SFLean.Full.Contrib.AMM.InterpolationReductionStatement := _root_.SFLean.Full.W.AMM15.InterpolationReductionStatement_holds
  have r23 : _root_.SFLean.Full.Contrib.CMM.InterpolationReductionStatement := _root_.SFLean.Full.W.CMM.InterpolationReductionStatement_of_torus r22
  have r24 : _root_.SFLean.Full.Contrib.AMM.NeighborhoodCoverSupplyStatement := _root_.SFLean.Full.W.AMM16.NeighborhoodCoverSupplyStatement_holds
  have r25 : _root_.SFLean.Full.Contrib.CMM.NeighborhoodCoverSupplyStatement := _root_.SFLean.Full.W.CMM.NeighborhoodCoverSupplyStatement_of_torus r24
  have r26 : SFLean.Full.Contrib.UFK.P_Contrib_CMM_OriginalSpectrumStatement := SFLean.Full.W.UFK.P_W_CMM06_OriginalSpectrumStatement_holds
  have r27 : _root_.SFLean.Full.Contrib.CMM07.NativeCoreDensityStatement := _root_.SFLean.Full.W.RESID306.NativeCoreDensityStatement_holds
  have r28 : _root_.SFLean.Full.Contrib.CMM07.NativeCoreCompactEmbeddingStatement := _root_.SFLean.Full.W.RESID307.NativeCoreCompactEmbeddingStatement_holds
  have r29 : _root_.SFLean.Full.Contrib.CMM07.WeakEigenbasisFormExpansionStatement := _root_.SFLean.Full.W.RESID308.WeakEigenbasisFormExpansionStatement_holds
  have r30 : _root_.SFLean.Full.Contrib.RESID4.NativeCellEstimateStatement := _root_.SFLean.Full.W.RESID5.RESID4_NativeCellEstimateStatement_of_NativeEuclideanExtensionStatement O11
  have r31 : _root_.SFLean.Full.Contrib.CMM07.NativeWeakHeatSummabilityStatement := _root_.SFLean.Full.W.RESID4.NativeWeakHeatSummabilityStatement_of_NativeCellEstimateStatement r30
  have r32 : _root_.SFLean.Full.Contrib.CMM.SectorSpectrumStatement := _root_.SFLean.Full.W.CMM07.SectorSpectrumStatement_of_native_residuals r27 r28 r29 r31
  have r33 : SFLean.Full.Contrib.UFK.P_Contrib_CMM08_EuclideanSectorEnergyTransportStatement := SFLean.Full.W.UFK.P_W_RESID310_EuclideanSectorEnergyTransportStatement_holds
  have r34 : _root_.SFLean.Full.Contrib.RESID4.PeriodicCoreChartStatement := _root_.SFLean.Full.W.RESID5.RESID4_PeriodicCoreChartStatement_holds
  have r35 : _root_.SFLean.Full.Contrib.RESID4.PeriodicLiftMassStatement := _root_.SFLean.Full.W.RESID5.RESID4_PeriodicLiftMassStatement_holds
  have r36 : SFLean.Full.Contrib.UFK.P_Contrib_CMM08_PeriodicSectorEnergyTransportStatement := SFLean.Full.W.UFK.P_W_RESID4_PeriodicSectorEnergyTransportStatement_of_periodicHubs r34 r35
  have r37 : SFLean.Full.Contrib.UFK.P_Contrib_CMM_SectorFKDictionaryStatement := SFLean.Full.W.UFK.P_W_CMM08_SectorFKDictionaryStatement_of_residuals r33 r36
  have r38 : _root_.SFLean.Full.Contrib.CMM.OriginalTraceDictionaryStatement := _root_.SFLean.Full.W.CMM09.OriginalTraceDictionaryStatement_holds
  have r39 : _root_.SFLean.Full.Contrib.CMM.ColorMapsStatement := _root_.SFLean.Full.W.CMM17.ColorMapsStatement_holds
  have r40 : _root_.SFLean.Full.Contrib.CMM.ColorSpectrumStatement := _root_.SFLean.Full.W.CMM18.ColorSpectrumStatement_holds
  have r41 : _root_.SFLean.Full.Contrib.CMM.GradientOperatorStatement := _root_.SFLean.Full.W.CMM19.GradientOperatorStatement_holds
  have r42 : _root_.SFLean.Full.Contrib.CMM.WeakProductStatement := _root_.SFLean.Full.W.CMM20.WeakProductStatement_holds
  have r43 : _root_.SFLean.Full.Contrib.CMM.TiltedSpectrumStatement := _root_.SFLean.Full.W.CMM21.TiltedSpectrumStatement_holds
  have r44 : _root_.SFLean.Full.Contrib.CMM.ProductRealizationStatement := _root_.SFLean.Full.W.CMM22.ProductRealizationStatement_holds
  have r45 : SFLean.Full.Contrib.UFK.P_Contrib_RESID4_ColoredFieldEnergyStatement := SFLean.Full.W.UFK.P_W_RESID5_RESID4_ColoredFieldEnergyStatement_of_EuclideanWeightedKernelStatement_and_PeriodicWeightedKernelStatement O12 O13
  have r46 : SFLean.Full.Contrib.UFK.P_Contrib_CMM24_NativeTiltedHeatActionStatement := SFLean.Full.W.UFK.P_W_RESID4_CMM_NativeTiltedHeatActionStatement_of_ColoredFieldEnergyStatement r45
  have r47 : _root_.SFLean.Full.Contrib.CMM24.MixedHalfConvolutionStatement := _root_.SFLean.Full.W.RESID312.MixedHalfConvolutionStatement_holds
  have r48 : SFLean.Full.Contrib.UFK.P_Contrib_CMM_TiltedLoopTraceStatement := SFLean.Full.W.UFK.P_W_CMM24_TiltedLoopTraceStatement_of_residuals r46 r47
  have r49 : _root_.SFLean.Full.Fix2.THM2.ColorFieldBoundStatementV2 := _root_.SFLean.Full.W.AMM49.ColorFieldBoundStatementV2_holds
  have r50 : _root_.SFLean.Full.Contrib.CMM.FieldEnvelopeStatement := _root_.SFLean.Full.W.CMM26.FieldEnvelopeStatement_holds
  have r51 : _root_.SFLean.Full.Contrib.CMM.FieldExpectationStatement := _root_.SFLean.Full.W.CMM27.FieldExpectationStatement_holds
  have r52 : _root_.SFLean.Full.Contrib.CMM25.LoopCutMarginalStatement := _root_.SFLean.Full.W.RESID314.LoopCutMarginalStatement_holds
  have r53 : _root_.SFLean.Full.Contrib.CMM.FieldDerivativeSupplyStatement := _root_.SFLean.Full.W.CMM25.FieldDerivativeSupplyStatement_of_cutMarginal r52
  have r54 : _root_.SFLean.Full.Contrib.CMM.OccupationEnumerationStatement := _root_.SFLean.Full.W.CMM29.OccupationEnumerationStatement_holds
  have r55 : _root_.SFLean.Full.Contrib.CMM.OccupationFactorizationStatement := _root_.SFLean.Full.W.CMM30.OccupationFactorizationStatement_holds
  have r56 : _root_.SFLean.Full.Contrib.CMM.AuxiliaryHeatTraceStatement := _root_.SFLean.Full.W.CMM33.AuxiliaryHeatTraceStatement_holds
  have r57 : _root_.SFLean.Full.Contrib.CMM.CanonicalCycleStatement := _root_.SFLean.Full.W.CMM34.CanonicalCycleStatement_holds
  have r58 : _root_.SFLean.Full.Contrib.CMM.CycleIndexStatement := _root_.SFLean.Full.W.CMM35.CycleIndexStatement_holds
  have r59 : _root_.SFLean.Full.Contrib.CMM.GrandExponentialStatement := _root_.SFLean.Full.W.CMM36.GrandExponentialStatement_holds
  have r60 : _root_.SFLean.Full.Contrib.CMM.CycleSeriesBoundStatement := _root_.SFLean.Full.W.CMM37.CycleSeriesBoundStatement_holds
  have r61 : SFLean.Full.Contrib.UFK.P_Contrib_SUPC_MarkedMomentStatement := SFLean.Full.Contrib.UFK.P_Contrib_CMM_markedMoment_of_leaves r3 r4 r5 r6 r7 r8 r9 r11 r13 r17 r19 r21 r23 r25 r26 r32 r37 r38 r39 r40 r41 r42 r43 r44 r48 r49 r50 r51 r53 r54 r55 r56 r57 r58 r59 r60
  exact r61

end SFLean.Full.W.UFK
