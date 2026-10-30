module

public import SFLean.Full.Contrib.CC01.NormalCloseResponse
public import SFLean.Full.Normal.Assembly
public import SFLean.W.NIX001.TraceBridge
public import SFLean.W.NIX020.KernelAverage
public import SFLean.W.NIX007.CenteredCube
public import SFLean.W.NIX009.Geometry
public import SFLean.W.NIX008.EuclideanVolumeTransfer
public import SFLean.W.NIX010.Normalization
public import SFLean.W.NIX010.Insertion
public import SFLean.W.NIX029.CoordinateSlice
public import SFLean.W.NIX035.Proofs
public import SFLean.W.NIX030.CoordinateIntegrationByParts
public import SFLean.W.NIX031.TorusLevelSet
public import SFLean.W.NIX032.FiniteMinimum
public import SFLean.W.NIX036.WeakGradientUnique
public import SFLean.W.NIX033.CutoffShell
public import SFLean.W.NIX034.CutoffAssembly
public import SFLean.W.NIX037.FiberDifferentiation
public import SFLean.W.NIX038.WeakExistence
public import SFLean.W.NIX039.NormalizationFormula
public import SFLean.W.NIX042.WeakGradient
public import SFLean.W.NIX040.Projection
public import SFLean.W.NIX041.OrbitalEnergy
public import SFLean.W.NIX023.SmoothClearance
public import SFLean.W.NIX028.Characters
public import SFLean.W.NIX025.TrialDomain
public import SFLean.W.NIX028.Energy
public import SFLean.W.NIX003.FiberCoefficient
public import SFLean.W.NIX006.CoefficientParseval
public import SFLean.W.NIX004.Parseval
public import SFLean.W.NIX005.Frame
public import SFLean.W.NIX006.FrameBound
public import SFLean.W.NIX011.DistinguishedClosedForm
public import SFLean.W.NIX012.DistinguishedCompact
public import SFLean.W.NIX013.DistinguishedCarrier
public import SFLean.W.NIX022.MinmaxBridge
public import SFLean.W.NIX014.FreeHeat
public import SFLean.W.OPW035.GaussianLatticeHeat
public import SFLean.W.NIX016.HeatExpansion
public import SFLean.W.NIX017.HeatFrameTonelli
public import SFLean.W.NIX018.PoissonHeat
public import SFLean.W.NIX022.OneParticleHeat
public import SFLean.W.NIX019.ThermalInsertion

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.CC01
open SFLean.Full.Normal

/-- Transport the fixed diagonal input to the positive-particle permutation sum. -/
theorem normal_bose_permutation (htrace : SFLean.Full.Fix2.OP.TorusDiagonalTraceStatementV2) :
    BosePermutationTraceStatement := by
  apply SFLean.Full.W.NIX020.bosePermutationTrace_of_diagonalTrace
  exact htrace

/-- This includes the proved zero-particle bridge. -/
theorem normal_path_trace (htrace : SFLean.Full.Fix2.OP.TorusDiagonalTraceStatementV2) :
    PathTraceStatement :=
  SFLean.Full.W.NIX001.path_trace_from_permutation (normal_bose_permutation htrace)

theorem normal_insertion
    (htrace : SFLean.Full.Fix2.OP.TorusDiagonalTraceStatementV2)
    (hmultiplier : H1MultiplierStatement)
    (hproduct : TrialProductRuleStatement)
    (hexpansion : TrialEnergyExpansionStatement)
    (hjensen : SpectralJensenStatement)
    (hdistinguished : DistinguishedPermutationTraceStatement) : InsertionRatioStatement :=
  insertion_from_leaves
    SFLean.Full.W.NIX007.CenteredCubeStatement_holds
    SFLean.Full.W.NIX009.TorusVolumeStatement_holds
    SFLean.Full.W.NIX008.EuclideanVolumeTransferStatement_holds
    SFLean.Full.W.NIX009.OrbitalMassAssemblyStatement_holds
    SFLean.Full.W.NIX010.OrbitalNormalizationAssemblyStatement_holds
    SFLean.Full.W.NIX009.OrbitalClearanceStatement_holds
    SFLean.Full.W.NIX010.InsertionDomainAssemblyStatement_holds
    SFLean.Full.W.NIX029.CoordinateSliceStatement_holds
    SFLean.Full.W.NIX035.CoordinateMemLpAssemblyStatement_holds
    SFLean.Full.W.NIX030.CoordinateIntegrationByPartsStatement_holds
    SFLean.Full.W.NIX035.ScalarLevelSetStatement_holds
    SFLean.Full.W.NIX031.TorusLevelSetAssemblyStatement_holds
    SFLean.Full.W.NIX035.LocalMinimumDerivativeStatement_holds
    SFLean.Full.W.NIX032.FiniteMinimumAssemblyStatement_holds
    SFLean.Full.W.NIX036.WeakGradientUniqueStatement_holds
    SFLean.Full.W.NIX033.CutoffShellGradientStatement_holds
    SFLean.Full.W.NIX034.CutoffAssemblyStatement_holds
    SFLean.Full.W.NIX037.FiberDifferentiationStatement_holds
    SFLean.Full.W.NIX038.NormalizationChainStatement_holds
    SFLean.Full.W.NIX039.NormalizationFormulaAssemblyStatement_holds
    SFLean.Full.W.NIX042.RealWeakGradientStatement_holds
    SFLean.Full.W.NIX040.NormalizationProjectionStatement_holds
    SFLean.Full.W.NIX041.OrbitalEnergyAssemblyStatement_holds
    SFLean.Full.W.NIX023.SmoothClearanceStatement_holds
    hmultiplier
    SFLean.Full.W.NIX028.CharacterRegularityStatement_holds
    normal_spectrum
    SFLean.Full.W.NIX025.TrialDomainAssemblyStatement_holds
    hproduct
    hexpansion
    SFLean.Full.W.NIX028.TrialEnergyAssemblyStatement_holds
    SFLean.Full.W.NIX003.FiberCoefficientStatement_holds
    SFLean.Full.W.NIX006.CoefficientParsevalStatement_holds
    SFLean.Full.W.NIX004.FourierParsevalStatement_holds
    SFLean.Full.W.NIX005.FrameIdentityAssemblyStatement_holds
    SFLean.Full.W.NIX006.FrameBoundAssemblyStatement_holds
    SFLean.Full.W.NIX011.DistinguishedClosedFormStatement_holds
    SFLean.Full.W.NIX012.DistinguishedCompactStatement_holds
    SFLean.Full.W.NIX013.DistinguishedCarrierStatement_holds
    SFLean.Full.W.NIX022.DistinguishedMinmaxBridgeStatement_holds
    SFLean.Full.W.NIX014.DistinguishedFreeHeatStatement_holds
    SFLean.Full.W.OPW035.GaussianLatticeHeatStatement_holds
    hjensen
    SFLean.Full.W.NIX016.DistinguishedHeatExpansionStatement_holds
    SFLean.Full.W.NIX017.HeatFrameTonelliStatement_holds
    SFLean.Full.W.NIX018.PoissonHeatIdentityStatement_holds
    SFLean.Full.W.NIX022.OneParticleHeatStatement_holds
    SFLean.Full.W.NIX019.ThermalInsertionAssemblyStatement_holds
    (normal_bose_permutation htrace)
    hdistinguished
    normal_heat

end SFLean.Full.Contrib.CC01
