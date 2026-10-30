module

public import SFLean.Full.Contrib.AMM.Close
public import SFLean.W.AMM10.Close
public import SFLean.W.AMM11.BinGeometry
public import SFLean.W.AMM12.Selection
public import SFLean.W.AMM13.RareKernel
public import SFLean.W.AMM14.TubeSelection
public import SFLean.W.AMM15.Main
public import SFLean.W.AMM16.NeighborhoodCover
public import SFLean.W.AMM17.ColorMaps
public import SFLean.W.AMM18.ColorSpectrum
public import SFLean.W.AMM19.GradientOperator
public import SFLean.W.AMM20.WeakProduct
public import SFLean.W.AMM21.TiltedSpectrum
public import SFLean.W.AMM22.ProductRealization
public import SFLean.W.AMM24.Close
public import SFLean.W.AMM25.Response
public import SFLean.W.AMM26.FieldEnvelope
public import SFLean.W.AMM27.Expectation
public import SFLean.W.AMM29.Enumeration
public import SFLean.W.AMM30.Factorization
public import SFLean.W.AMM33.Trace
public import SFLean.W.AMM34.Cycle
public import SFLean.W.AMM35.CycleIndex
public import SFLean.W.AMM36.Grand
public import SFLean.W.AMM37.CycleSeries
public import SFLean.W.AMM44.ExitCountFinite
public import SFLean.W.AMM45.DeterministicMarkov
public import SFLean.W.AMM46.ExitStopAdapted
public import SFLean.W.AMM47.GridMarkov
public import SFLean.W.AMM48.ExitMarkov
public import SFLean.W.AMM49.Field
public import SFLean.W.CLOSET.Adapters
public import SFLean.W.DEDUP2.Dictionary
public import SFLean.W.DEDUP2.Regular
public import SFLean.W.DEDUP2.Sectors
public import SFLean.W.DEDUP201.CommonSlab
public import SFLean.W.DEDUP202.Original
public import SFLean.W.DEDUP203.OriginalTrace

@[expose] public section

namespace SFLean.Full.W.CLOSET

open SFLean.Full.Contrib

theorem MarkedMomentStatement_of_open
    (h41 : SFLean.Full.Contrib.AMM12.FirstHalfBridgeDominationStatement)
    (h42 : SFLean.Full.Contrib.AMM12.ExitLaplaceExtensionStatement)
    (h43 : ∀ P : SFLean.Full.Fix2.SAND.PathJob, SFLean.Full.Fix2.SAND.PathSectorConstructionStatementV2 P)
    (h44 : ∀ (P : SFLean.Full.Fix2.SAND.PathJob) (D : SFLean.Full.Fix2.SAND.SectorData (d := 3) P.geometry), SFLean.Full.Fix2.SAND.CanonicalSectorHeatBindingStatementV2 P D.K)
    (h45 : SFLean.Full.Contrib.AMM20.NativeCoreStabilityStatement)
    (h46 : SFLean.Full.Contrib.AMM24.TiltedHalfKernelStatement)
    (h47 : SFLean.Full.Contrib.AMM24.MixedHalfConvolutionStatement)
    (h48 : SFLean.Full.Contrib.AMM25.LoopInsertionStatement)
    : SFLean.Full.Contrib.SUPT.MarkedMomentStatement := by
  have v0 : SFLean.Full.Contrib.AMM.CommonSlabDictionaryStatement := SFLean.Full.W.DEDUP201.CommonSlabDictionaryStatement_holds
  have v1 : SFLean.Full.Contrib.AMM.DiameterDictionaryStatement := SFLean.Full.W.DEDUP2.DiameterDictionaryStatement_holds
  have v2 : SFLean.Full.Contrib.AMM.RegularDictionaryStatement := SFLean.Full.W.DEDUP2.RegularDictionaryStatement_holds
  have v3 : SFLean.Full.Contrib.AMM.FrozenStatisticMeasurabilityStatement := SFLean.Full.W.DEDUP2.FrozenStatisticMeasurabilityStatement_holds
  have v4 : SFLean.Full.Thermal.Slab.GaussianMaximumStatement := SFLean.Full.W.DEDUP2.GaussianMaximumStatement_holds
  have v5 : SFLean.Full.Thermal.Slab.ExitCountFiniteStatement := SFLean.Full.W.AMM44.ExitCountFiniteStatement_holds
  have v6 : SFLean.Full.Thermal.Slab.DeterministicMarkovStatement := SFLean.Full.W.AMM45.DeterministicMarkovStatement_holds
  have v7 : SFLean.Full.Thermal.Slab.ExitStopAdaptedStatement := SFLean.Full.W.AMM46.ExitStopAdaptedStatement_holds
  have v8 : SFLean.Full.Thermal.Slab.GridMarkovFromDeterministicStatement := SFLean.Full.W.AMM47.GridMarkovFromDeterministicStatement_holds
  have v9 : SFLean.Full.Thermal.Slab.ExitMarkovFromGridStatement := SFLean.Full.W.AMM48.ExitMarkovFromGridStatement_holds
  have v10 : SFLean.Full.Contrib.AMM.ExitLaplaceReductionStatement := SFLean.Full.W.AMM10.ExitLaplaceReductionStatement_holds
  have v11 : SFLean.Full.Contrib.AMM.BinGeometryReductionStatement := SFLean.Full.W.AMM11.BinGeometryReductionStatement_holds
  have v14 : SFLean.Full.Contrib.AMM.ExitKernelSelectionStatement := SFLean.Full.W.AMM12.ExitKernelSelectionStatement_of_residuals h41 h42
  have v15 : SFLean.Full.Contrib.AMM.RareKernelSelectionStatement := SFLean.Full.W.AMM13.RareKernelSelectionStatement_holds
  have v16 : SFLean.Full.Contrib.AMM.TubeSelectionStatement := SFLean.Full.W.AMM14.TubeSelectionStatement_holds
  have v17 : SFLean.Full.Contrib.AMM.InterpolationReductionStatement := SFLean.Full.W.AMM15.InterpolationReductionStatement_holds
  have v18 : SFLean.Full.Contrib.AMM.NeighborhoodCoverSupplyStatement := SFLean.Full.W.AMM16.NeighborhoodCoverSupplyStatement_holds
  have v19 : SFLean.Full.Contrib.AMM.OriginalSpectrumStatement := SFLean.Full.W.DEDUP202.OriginalSpectrumStatement_holds
  have v21 : SFLean.Full.Contrib.AMM.SectorSpectrumStatement := SFLean.Full.W.DEDUP2.SectorSpectrumStatement_of_PathSectorConstructionStatementV2 h43
  have v23 : SFLean.Full.Contrib.AMM.SectorFKDictionaryStatement := SFLean.Full.W.DEDUP2.SectorFKDictionaryStatement_of_CanonicalSectorHeatBindingStatementV2 h44
  have v24 : SFLean.Full.Contrib.AMM.OriginalTraceDictionaryStatement := SFLean.Full.W.DEDUP203.OriginalTraceDictionaryStatement_holds
  have v25 : SFLean.Full.Contrib.AMM.ColorMapsStatement := SFLean.Full.W.AMM17.ColorMapsStatement_holds
  have v26 : SFLean.Full.Contrib.AMM.ColorSpectrumStatement := SFLean.Full.W.AMM18.ColorSpectrumStatement_holds
  have v27 : SFLean.Full.Contrib.AMM.GradientOperatorStatement := SFLean.Full.W.AMM19.GradientOperatorStatement_holds
  have v28 : SFLean.Full.Contrib.AMM20.NativeCoreInjectivityStatement := SFLean.Full.W.CLOSET.NativeCoreInjectivityStatement_holds
  have v30 : SFLean.Full.Contrib.AMM.WeakProductStatement := SFLean.Full.W.AMM20.WeakProductStatement_of_nativeCore v28 h45
  have v31 : SFLean.Full.Contrib.AMM.TiltedSpectrumStatement := SFLean.Full.W.AMM21.TiltedSpectrumStatement_holds
  have v32 : SFLean.Full.Contrib.AMM.ProductRealizationStatement := SFLean.Full.W.AMM22.ProductRealizationStatement_holds
  have v35 : SFLean.Full.Contrib.AMM.TiltedLoopTraceStatement := SFLean.Full.W.AMM24.TiltedLoopTraceStatement_of_residuals h46 h47
  have v36 : SFLean.Full.Fix2.THM2.ColorFieldBoundStatementV2 := SFLean.Full.W.AMM49.ColorFieldBoundStatementV2_holds
  have v37 : SFLean.Full.Contrib.AMM.FieldEnvelopeStatement := SFLean.Full.W.AMM26.FieldEnvelopeStatement_holds
  have v38 : SFLean.Full.Contrib.AMM.FieldExpectationStatement := SFLean.Full.W.AMM27.FieldExpectationStatement_holds
  have v40 : SFLean.Full.Contrib.AMM.FieldDerivativeSupplyStatement := SFLean.Full.W.AMM25.FieldDerivativeSupplyStatement_of_loopInsertion h48
  have v41 : SFLean.Full.Contrib.AMM.OccupationEnumerationStatement := SFLean.Full.W.AMM29.OccupationEnumerationStatement_holds
  have v42 : SFLean.Full.Contrib.AMM.OccupationFactorizationStatement := SFLean.Full.W.AMM30.OccupationFactorizationStatement_holds
  have v43 : SFLean.Full.Contrib.AMM.AuxiliaryHeatTraceStatement := SFLean.Full.W.AMM33.AuxiliaryHeatTraceStatement_holds
  have v44 : SFLean.Full.Contrib.AMM.CanonicalCycleStatement := SFLean.Full.W.AMM34.CanonicalCycleStatement_holds
  have v45 : SFLean.Full.Contrib.AMM.CycleIndexStatement := SFLean.Full.W.AMM35.CycleIndexStatement_holds
  have v46 : SFLean.Full.Contrib.AMM.GrandExponentialStatement := SFLean.Full.W.AMM36.GrandExponentialStatement_holds
  have v47 : SFLean.Full.Contrib.AMM.CycleSeriesBoundStatement := SFLean.Full.W.AMM37.CycleSeriesBoundStatement_holds
  exact SFLean.Full.Contrib.AMM.markedMoment_of_leaves v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v14 v15 v16 v17 v18 v19 v21 v23 v24 v25 v26 v27 v30 v31 v32 v35 v36 v37 v38 v40 v41 v42 v43 v44 v45 v46 v47

end SFLean.Full.W.CLOSET
