module

public import SFLean.W.CFIX.Assembly
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CFIX_Model
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_SUPC_Residuals
public import SFLean.W.UFK.Port.W_CFIX_Reduction

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CFIX


open SFLean.Full.Contrib SFLean.Full.Contrib.CCAL SFLean.Full.Contrib.CFIX

/-- Discharge the corrected dictionaries and all five proved container estimates. -/
theorem P_W_CFIX_spatialCalibration_of_remaining_leaves_v3
    (hweak : _root_.SFLean.Full.Contrib.CCAL.WeakBasisStatement)
    (hheat : _root_.SFLean.Full.Contrib.CCAL.HeatComparisonStatement)
    (hstate : _root_.SFLean.Full.Contrib.CCAL.GibbsStateStatement)
    (heq : _root_.SFLean.Full.Contrib.CCAL.GibbsEqualityStatement)
    (hinsertion : _root_.SFLean.Full.Contrib.CCAL.NormalizedInsertionStatement)
    (hframes : _root_.SFLean.Full.Contrib.CCAL.FourierFramesStatement)
    (hnonzero : _root_.SFLean.Full.Contrib.CCAL.NonzeroSectorsStatement)
    (htrace : _root_.SFLean.Full.Contrib.CCAL.InsertionTraceStatement)
    (hkernel : SFLean.Full.Contrib.UFK.P_Contrib_CFIX_ContainerKernelStatementV3)
    (hsymmetricTrace : _root_.SFLean.Full.Contrib.CCAL.SymmetricTraceStatement)
    (hdistinguishedTrace : _root_.SFLean.Full.Contrib.CCAL.DistinguishedTraceStatement)
    (hone : _root_.SFLean.Full.Contrib.CCAL.OneParticleHeatStatement)
    (hgrand : _root_.SFLean.Full.Contrib.CCAL.IdealGrandStatement)
    (hentropy : _root_.SFLean.Full.Contrib.CCAL.EntropyFromGrandStatement)
    (hmarginals : _root_.SFLean.Full.Contrib.CCAL.CoordinateMarginalsStatement)
    (hssaCoordinate : _root_.SFLean.Full.Contrib.CCAL.CoordinateSSAStatement)
    (hent : _root_.SFLean.Full.Contrib.CCAL.MarginalEntropyStatement)
    (hprofiles : _root_.SFLean.Full.Contrib.CCAL.RemovalProfilesStatement)
    (horbitals : _root_.SFLean.Full.Contrib.CCAL.FillingOrbitalsStatement)
    (hfill : _root_.SFLean.Full.Contrib.CCAL.FillingVectorsStatement)
    (hmap : _root_.SFLean.Full.Contrib.CCAL.FillingMapStatement)
    (hcolorSpectral : _root_.SFLean.Full.Contrib.CCAL.ColorSpectralizationStatement)
    (hcolorDomain : _root_.SFLean.Full.Contrib.CCAL.ColorMarginalDomainsStatement)
    (hcolorEnergy : _root_.SFLean.Full.Contrib.CCAL.ColorEnergyStatement)
    (hcolorEntropy : _root_.SFLean.Full.Contrib.CCAL.ColorEntropyStatement)
    (hshort : _root_.SFLean.Full.Contrib.CCAL.ShortageLocalizationStatement)
    (hhalf : _root_.SFLean.Full.Contrib.CCAL.HalfKernelStatement)
    (hstates : _root_.SFLean.Full.Contrib.CCAL.TiltStatesStatement)
    (hdomains : _root_.SFLean.Full.Contrib.CCAL.TiltFiniteEnergyStatement)
    (hmultiplier : _root_.SFLean.Full.Contrib.CCAL.MultiplierDomainStatement)
    (hspectrum : _root_.SFLean.Full.Contrib.CCAL.SquareRootSpectrumStatement)
    (htiltEnergy : _root_.SFLean.Full.Contrib.CCAL.TiltEnergyStatement)
    (hsimple : _root_.SFLean.Full.Contrib.CCAL.SimpleMixtureStatement)
    (happroxStates : _root_.SFLean.Full.Contrib.CCAL.CompanionSimpleStatesStatement)
    (happroxLower : _root_.SFLean.Full.Contrib.CCAL.CompanionLowerSemicontinuityStatement)
    (hposition : _root_.SFLean.Full.Contrib.CCAL.TiltPositionStatement)
    (hdiff : _root_.SFLean.Full.Contrib.CCAL.ShortageDifferentialStatement)
    (hmasks : _root_.SFLean.Full.Contrib.CCAL.ShellMasksStatement)
    (hlattice : _root_.SFLean.Full.Contrib.CCAL.LatticeWeightsStatement)
    (hshell : _root_.SFLean.Full.Contrib.CCAL.ShellPenaltyStatement)
    (haverage : _root_.SFLean.Full.Contrib.CCAL.ShellAverageStatement)
    (hsquare : _root_.SFLean.Full.Contrib.CCAL.SquareCompletionStatement)
    (hobs : _root_.SFLean.Full.Contrib.CCAL.SpatialObservablesStatement)
    (hgradient : _root_.SFLean.Full.Contrib.CCAL.CloseGradientStatement)
    (hcloseTilt : _root_.SFLean.Full.Contrib.CCAL.CloseTiltStatement)
    (hlaw : SFLean.Full.Contrib.UFK.P_Contrib_CFIX_EquilibriumDictionaryStatementV3) :
    SFLean.Full.Contrib.UFK.P_Contrib_SUPC_SpatialCalibrationStatement :=
  SFLean.Full.W.UFK.P_W_CFIX_spatialCalibration_of_leaves_v3
    hweak hheat hstate heq
    hinsertion hframes hnonzero htrace
    hkernel hsymmetricTrace hdistinguishedTrace hone
    hgrand hentropy hmarginals hssaCoordinate
    hent _root_.SFLean.Full.W.CFIX.DenseCellCountStatement_holds _root_.SFLean.Full.W.CFIX.GridCellEnergyStatement_holds _root_.SFLean.Full.W.CFIX.SparseMassStatement_holds
    _root_.SFLean.Full.W.CFIX.DenseEnergyStatement_holds _root_.SFLean.Full.W.CFIX.BulkOrbitalNormalizationStatement_holds _root_.SFLean.Full.W.CFIX.ContainerJetDictionaryStatementV3_holds _root_.SFLean.Full.W.CFIX.LabelledContainerJetDictionaryStatementV3_holds
    hprofiles horbitals hfill hmap
    hcolorSpectral hcolorDomain hcolorEnergy hcolorEntropy
    hshort hhalf hstates hdomains
    hmultiplier hspectrum htiltEnergy hsimple
    happroxStates happroxLower hposition hdiff
    hmasks hlattice hshell haverage
    hsquare hobs hgradient hcloseTilt
    hlaw

end SFLean.Full.W.UFK
