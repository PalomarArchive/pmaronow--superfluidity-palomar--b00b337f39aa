module

public import SFLean.Full.Contrib.AFD.Close
public import SFLean.W.ACAL17.OneParticleHeat
public import SFLean.W.AFD04.Cell
public import SFLean.W.AFD08.FieldRows
public import SFLean.W.AFD09.Convolution
public import SFLean.W.AFD10.FieldGibbsLaw
public import SFLean.W.AFD15.GibbsVariation
public import SFLean.W.AFD33.Retention
public import SFLean.W.AFD3301.PairMoment
public import SFLean.W.AFD34.Retention
public import SFLean.W.AFD35.ShellMasks
public import SFLean.W.AFD36.Observables
public import SFLean.W.AFD37.ShellEstimate
public import SFLean.W.AFD38.ShellAveraging
public import SFLean.W.AFD39.Weights
public import SFLean.W.AFD41.ExpectedSquare
public import SFLean.W.CLOSET.Adapters
public import SFLean.W.DEDUP.Basic
public import SFLean.W.DEDUP.Fourier
public import SFLean.W.DEDUP.Insertion
public import SFLean.W.DEDUP.Spatial
public import SFLean.W.DEDUP01.Basis
public import SFLean.W.DEDUP02.Comparison
public import SFLean.W.DEDUP03.CutoffMass
public import SFLean.W.DEDUP05.Insertion
public import SFLean.W.DEDUP06.Insertion
public import SFLean.W.DEDUP08.LowModes
public import SFLean.W.DEDUP09.PlaneWaveMaps
public import SFLean.W.DEDUP10.PlaneWaveBound
public import SFLean.W.DEDUP11.InsertionTrace
public import SFLean.W.DEDUP12.PositivePermutation
public import SFLean.W.DEDUP13.GibbsState
public import SFLean.W.DEDUP14.GibbsEquality
public import SFLean.W.DEDUP15.ColorSpectral
public import SFLean.W.DEDUP16.Assembly
public import SFLean.W.DEDUP17.ColorEnergy
public import SFLean.W.DEDUP18.ColorEntropy
public import SFLean.W.RESID.ConsumerAdapters

@[expose] public section

namespace SFLean.Full.W.CLOSET

open SFLean.Full.Contrib

theorem FieldDensityStatement_of_open
    (h02 : SFLean.Full.Contrib.AFD08.WeakFieldHeatActionStatement)
    (h03 : SFLean.Full.Contrib.ACAL17.OneParticleFiniteBridgeTraceStatement)
    (h04 : SFLean.Full.Contrib.DEDUP02.ContainerTensorHeatStatement)
    (h05 : SFLean.Full.Contrib.ACAL19.BosonicHeatCompressionStatement)
    (h06 : SFLean.Full.Contrib.DEDUP.NormalizationGradientStatement)
    (h07 : SFLean.Full.Contrib.DEDUP06.InsertionProductRuleStatement)
    (h08 : SFLean.Full.Contrib.DEDUP06.NormalizationOrthogonalityStatement)
    (h01 : SFLean.Full.Contrib.DEDUP.FrameEnergyStatement)
    (h09 : SFLean.Full.Contrib.DEDUP12.LabelledKernelStatement)
    (h10 : SFLean.Full.Contrib.DEDUP12.SymmetricMinmaxTraceStatement)
    (h11 : SFLean.Full.Contrib.DEDUP12.DistinguishedMinmaxTraceStatement)
    (h12 : SFLean.Full.Contrib.DEDUP16.InsideSliceDomainStatement)
    (h13 : SFLean.Full.Contrib.DEDUP16.OutsideSliceDomainStatement)
    (h14 : SFLean.Full.Contrib.DEDUP16.ColorSlicePairingStatement)
    (h15 : SFLean.Full.Contrib.DEDUP17.SectorKineticReadoutStatement)
    (h16 : SFLean.Full.Contrib.AFD28.KernelPositionMarginalStatement)
    (h17 : SFLean.Full.Contrib.DEDUP18.ColorRegisterDilationStatement)
    (h18 : SFLean.Full.Contrib.DEDUP18.ColorPartialTraceStatement)
    : SFLean.Full.Contrib.SUPT.FieldDensityStatement := by
  have v0 : SFLean.Full.Contrib.AFD.CellDictionaryStatement := SFLean.Full.W.AFD04.CellDictionaryStatement_holds
  have v1 : SFLean.Full.Contrib.ACAL.WeakBasisStatement := SFLean.Full.W.DEDUP01.WeakBasisStatement_holds
  have v2 : SFLean.Full.Contrib.AFD.WeakBasisStatement := SFLean.Full.W.DEDUP.WeakBasisStatement_of_acal v1
  have v3 : SFLean.Full.Contrib.AFD.MinmaxIdentificationStatement := SFLean.Full.W.DEDUP.MinmaxIdentificationStatement_holds
  have v5 : SFLean.Full.Contrib.AFD.FieldRowsStatement := SFLean.Full.W.AFD08.FieldRowsStatement_of_residual h02
  have v6 : SFLean.Full.Contrib.AFD.FieldConvolutionStatement := SFLean.Full.W.AFD09.FieldConvolutionStatement_holds
  have v7 : SFLean.Full.Contrib.AFD.FieldGibbsLawStatement := SFLean.Full.W.AFD10.FieldGibbsLawStatement_holds
  have v9 : SFLean.Full.Contrib.ACAL.OneParticleHeatStatement := SFLean.Full.W.ACAL17.OneParticleHeatStatement_of_finiteBridgeTrace h03
  have v10 : SFLean.Full.Contrib.DEDUP02.ContainerOneParticleHeatStatement := SFLean.Full.W.DEDUP02.ContainerOneParticleHeatStatement_of_oneParticle v9
  have v12 : SFLean.Full.Contrib.AFD.HeatComparisonStatement := SFLean.Full.W.DEDUP02.HeatComparisonStatement_of_residuals v10 h04
  have v13 : SFLean.Full.Contrib.AFD12.LocalHeatStatement := SFLean.Full.W.CLOSET.LocalHeatStatement_of_oneParticle v9
  have v15 : SFLean.Full.Contrib.AFD.KineticEntropyStatement := SFLean.Full.W.RESID.KineticEntropyStatement_of_heat_and_compression v13 h05
  have v16 : SFLean.Full.Contrib.ACAL.GibbsStateStatement := SFLean.Full.W.DEDUP13.GibbsStateStatement_holds
  have v17 : SFLean.Full.Contrib.AFD.GibbsStateStatement := SFLean.Full.W.DEDUP.GibbsStateStatement_of_acal v16
  have v18 : SFLean.Full.Contrib.ACAL.GibbsEqualityStatement := SFLean.Full.W.DEDUP14.GibbsEqualityStatement_holds
  have v19 : SFLean.Full.Contrib.AFD.GibbsEqualityStatement := SFLean.Full.W.DEDUP.GibbsEqualityStatement_of_acal v18
  have v20 : SFLean.Full.Contrib.AFD.GibbsVariationStatement := SFLean.Full.W.AFD15.GibbsVariationStatement_holds
  have v21 : SFLean.Full.Contrib.DEDUP.CutoffMassStatement := SFLean.Full.W.DEDUP03.CutoffMassStatement_holds
  have v23 : SFLean.Full.Contrib.DEDUP.InsertionDomainStatement := SFLean.Full.W.DEDUP05.InsertionDomainStatement_holds
  have v26 : SFLean.Full.Contrib.DEDUP.NormalizedInsertionAssemblyStatement := SFLean.Full.W.DEDUP06.NormalizedInsertionAssemblyStatement_of_differential h07 h08
  have v27 : SFLean.Full.Contrib.AFD.NormalizedInsertionStatement := SFLean.Full.W.DEDUP.afd_NormalizedInsertionStatement_of_common v21 h06 v23 v26
  have v29 : SFLean.Full.Contrib.AFD.FrameEnergyStatement := SFLean.Full.W.DEDUP.FrameEnergyStatement_of_common h01
  have v30 : SFLean.Full.Contrib.DEDUP.LowModesStatement := SFLean.Full.W.DEDUP08.LowModesStatement_holds
  have v31 : SFLean.Full.Contrib.DEDUP.PlaneWaveMapsStatement := SFLean.Full.W.DEDUP09.PlaneWaveMapsStatement_holds
  have v32 : SFLean.Full.Contrib.DEDUP.PlaneWaveBoundStatement := SFLean.Full.W.DEDUP10.PlaneWaveBoundStatement_holds
  have v33 : SFLean.Full.Contrib.AFD.FourierFrameStatement := SFLean.Full.W.DEDUP.FourierFrameStatement_of_common v30 v31 v32
  have v34 : SFLean.Full.Contrib.ACAL.InsertionTraceStatement := SFLean.Full.W.DEDUP11.InsertionTraceStatement_holds
  have v35 : SFLean.Full.Contrib.AFD.FrameTraceStatement := SFLean.Full.W.DEDUP.FrameTraceStatement_of_acal v34 v1
  have v39 : SFLean.Full.Contrib.ACAL.PositivePermutationStatement := SFLean.Full.W.DEDUP12.PositivePermutationStatement_of_residuals h09 h10 h11
  have v40 : SFLean.Full.Contrib.AFD.PositivePermutationStatement := SFLean.Full.W.DEDUP.PositivePermutationStatement_of_acal v39 v1
  have v41 : SFLean.Full.Contrib.ACAL.ColorSpectralizationStatement := SFLean.Full.W.DEDUP15.ColorSpectralizationStatement_holds
  have v42 : SFLean.Full.Contrib.AFD.ColorSpectralStatement := SFLean.Full.W.DEDUP.ColorSpectralStatement_of_acal v41
  have v46 : SFLean.Full.Contrib.DEDUP.ColorMarginalDomainsStatement := SFLean.Full.W.DEDUP16.ColorMarginalDomainsStatement_of_residuals h12 h13 h14
  have v47 : SFLean.Full.Contrib.AFD.ColorDomainStatement := SFLean.Full.W.DEDUP.ColorDomainStatement_of_common v46
  have v50 : SFLean.Full.Contrib.ACAL.ColorEnergyStatement := SFLean.Full.W.DEDUP17.ColorEnergyStatement_of_readout_and_kernel_position h15 h16
  have v51 : SFLean.Full.Contrib.AFD.ColorKineticStatement := SFLean.Full.W.DEDUP.ColorKineticStatement_of_acal v50
  have v52 : SFLean.Full.Contrib.AFD.ColorFieldStatement := SFLean.Full.W.DEDUP.ColorFieldStatement_of_acal v50
  have v55 : SFLean.Full.Contrib.ACAL.ColorEntropyStatement := SFLean.Full.W.DEDUP18.ColorEntropyStatement_of_residuals h17 h18
  have v56 : SFLean.Full.Contrib.AFD.ColorEntropyStatement := SFLean.Full.W.DEDUP.ColorEntropyStatement_of_acal v55
  have v57 : SFLean.Full.Contrib.AFD.ShellMasksStatement := SFLean.Full.W.AFD35.ShellMasksStatement_holds
  have v58 : SFLean.Full.Contrib.AFD33.ColorOrderedPairMomentStatement := SFLean.Full.W.AFD3301.ColorOrderedPairMomentStatement_holds
  have v59 : SFLean.Full.Contrib.AFD.ColorCellRetentionStatement := SFLean.Full.W.AFD33.ColorCellRetentionStatement_of_pairMoment v58
  have v60 : SFLean.Full.Contrib.AFD34.InsideObservableStatement := SFLean.Full.W.CLOSET.InsideObservableStatement_holds
  have v61 : SFLean.Full.Contrib.AFD.ColorCloseRetentionStatement := SFLean.Full.W.AFD34.ColorCloseRetentionStatement_of_observables v60
  have v62 : SFLean.Full.Contrib.AFD.SpatialObservablesStatement := SFLean.Full.W.AFD36.SpatialObservablesStatement_holds
  have v63 : SFLean.Full.Contrib.AFD.ShellEstimateStatement := SFLean.Full.W.AFD37.ShellEstimateStatement_holds
  have v64 : SFLean.Full.Contrib.AFD.ShellAveragingStatement := SFLean.Full.W.AFD38.ShellAveragingStatement_holds
  have v65 : SFLean.Full.Contrib.AFD.LatticeWeightsStatement := SFLean.Full.W.AFD39.LatticeWeightsStatement_holds
  have v66 : SFLean.Full.Contrib.AFD.ExpectedSquareStatement := SFLean.Full.W.AFD41.ExpectedSquareStatement_holds
  exact SFLean.Full.Contrib.AFD.fieldDensity_of_leaves v0 v2 v3 v5 v6 v7 v12 v15 v17 v19 v20 v27 v29 v33 v35 v40 v42 v47 v51 v52 v56 v57 v59 v61 v62 v63 v64 v65 v66

end SFLean.Full.W.CLOSET
