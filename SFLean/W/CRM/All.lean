module

public import SFLean.Full.Contrib.CRM.Close
public import SFLean.Full.Contrib.CRM.TorusAdapters
public import SFLean.W.CRM.Geometry
public import SFLean.W.CRM.FlatLaw
public import SFLean.W.CRM.Permutation
public import SFLean.W.CRM.Field
public import SFLean.W.CRM.Cube
public import SFLean.W.CRM.Orbital

@[expose] public section

noncomputable section
namespace SFLean.Full.W.CRM
open SFLean.Full.Contrib.CRM

theorem removal_of_open_leaves
    (hbasis : WeakBasisStatement)
    (hheat : HeatComparisonStatement)
    (hbounds : NativeKernelBoundsStatement)
    (hjet : EuclideanJetTransportStatement)
    (hbridge : BridgeKernelTransportStatement)
    (htransport : LabelledFKTransportStatement)
    (hsplit : NativePartitionSplitStatement)
    (hsymmetric : SymmetricTraceStatement)
    (hdistBasis : DistinguishedBasisStatement)
    (hdistMinmax : DistinguishedMinmaxStatement)
    (hdistExpansion : DistinguishedExpansionStatement)
    (hdistTrace : DistinguishedTraceStatement)
    (hmass : CutoffMassStatement)
    (hgradient : NormalizationGradientStatement)
    (hdomain : InsertionDomainStatement)
    (hinsertion : NormalizedInsertionStatement)
    (hnonzero : NonzeroSectorsStatement)
    (hlow : SFLean.Full.Contrib.ARM.LowModesStatement)
    (hmaps : PlaneWaveMapsStatement)
    (hbound : CubeFrameBoundStatement)
    (henergy : FrameEnergyStatement)
    (hframeTrace : FrameTraceStatement) : SFLean.Full.Contrib.SUPC.RemovalStatement :=
  SFLean.Full.Contrib.CRM.removal_of_leaves ConfigurationLawStatement_holds hbasis hheat hbounds
    FlatLawStatement_holds hjet hbridge htransport hsplit hsymmetric hdistBasis hdistMinmax
    hdistExpansion hdistTrace PermutationSubsumStatement_holds FieldWeightComparisonStatement_holds
    hmass hgradient hdomain hinsertion hnonzero BulkOrbitalStatement_holds
    (ContainerModesStatement_of_torus hlow) hmaps hbound henergy hframeTrace

end SFLean.Full.W.CRM
