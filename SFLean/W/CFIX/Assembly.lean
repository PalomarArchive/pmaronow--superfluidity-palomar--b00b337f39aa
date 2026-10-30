module

public import SFLean.W.CFIX.Reduction
public import SFLean.W.CFIX.TraceReuse

@[expose] public section

noncomputable section
namespace SFLean.Full.W.CFIX
open SFLean.Full.Contrib SFLean.Full.Contrib.CCAL SFLean.Full.Contrib.CFIX

/-- Discharge the corrected dictionaries and all five proved container estimates. -/
theorem spatialCalibration_of_remaining_leaves_v3
    (hweak : WeakBasisStatement)
    (hheat : CCAL.HeatComparisonStatement)
    (hstate : CCAL.GibbsStateStatement)
    (heq : CCAL.GibbsEqualityStatement)
    (hinsertion : CCAL.NormalizedInsertionStatement)
    (hframes : FourierFramesStatement)
    (hnonzero : CCAL.NonzeroSectorsStatement)
    (htrace : InsertionTraceStatement)
    (hkernel : ContainerKernelStatementV3)
    (hsymmetricTrace : SymmetricTraceStatement)
    (hdistinguishedTrace : DistinguishedTraceStatement)
    (hone : CCAL.OneParticleHeatStatement)
    (hgrand : IdealGrandStatement)
    (hentropy : EntropyFromGrandStatement)
    (hmarginals : CoordinateMarginalsStatement)
    (hssaCoordinate : CoordinateSSAStatement)
    (hent : MarginalEntropyStatement)
    (hprofiles : RemovalProfilesStatement)
    (horbitals : FillingOrbitalsStatement)
    (hfill : FillingVectorsStatement)
    (hmap : CCAL.FillingMapStatement)
    (hcolorSpectral : CCAL.ColorSpectralizationStatement)
    (hcolorDomain : ColorMarginalDomainsStatement)
    (hcolorEnergy : CCAL.ColorEnergyStatement)
    (hcolorEntropy : CCAL.ColorEntropyStatement)
    (hshort : ShortageLocalizationStatement)
    (hhalf : HalfKernelStatement)
    (hstates : TiltStatesStatement)
    (hdomains : TiltFiniteEnergyStatement)
    (hmultiplier : MultiplierDomainStatement)
    (hspectrum : CCAL.SquareRootSpectrumStatement)
    (htiltEnergy : CCAL.TiltEnergyStatement)
    (hsimple : CCAL.SimpleMixtureStatement)
    (happroxStates : CompanionSimpleStatesStatement)
    (happroxLower : CompanionLowerSemicontinuityStatement)
    (hposition : TiltPositionStatement)
    (hdiff : CCAL.ShortageDifferentialStatement)
    (hmasks : CCAL.ShellMasksStatement)
    (hlattice : CCAL.LatticeWeightsStatement)
    (hshell : CCAL.ShellPenaltyStatement)
    (haverage : ShellAverageStatement)
    (hsquare : SquareCompletionStatement)
    (hobs : CCAL.SpatialObservablesStatement)
    (hgradient : CCAL.CloseGradientStatement)
    (hcloseTilt : CloseTiltStatement)
    (hlaw : EquilibriumDictionaryStatementV3) :
    SUPC.SpatialCalibrationStatement :=
  spatialCalibration_of_leaves_v3
    hweak hheat hstate heq
    hinsertion hframes hnonzero htrace
    hkernel hsymmetricTrace hdistinguishedTrace hone
    hgrand hentropy hmarginals hssaCoordinate
    hent DenseCellCountStatement_holds GridCellEnergyStatement_holds SparseMassStatement_holds
    DenseEnergyStatement_holds BulkOrbitalNormalizationStatement_holds ContainerJetDictionaryStatementV3_holds LabelledContainerJetDictionaryStatementV3_holds
    hprofiles horbitals hfill hmap
    hcolorSpectral hcolorDomain hcolorEnergy hcolorEntropy
    hshort hhalf hstates hdomains
    hmultiplier hspectrum htiltEnergy hsimple
    happroxStates happroxLower hposition hdiff
    hmasks hlattice hshell haverage
    hsquare hobs hgradient hcloseTilt
    hlaw

end SFLean.Full.W.CFIX
