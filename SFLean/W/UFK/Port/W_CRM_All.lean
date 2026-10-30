module

public import SFLean.W.CRM.All
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CRM_Close
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CRM_Kernel
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CRM_OpenDomain
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_SUPC_Residuals

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CRM


open SFLean.Full.Contrib.CRM

theorem P_W_CRM_removal_of_open_leaves
    (hbasis : _root_.SFLean.Full.Contrib.CRM.WeakBasisStatement)
    (hheat : _root_.SFLean.Full.Contrib.CRM.HeatComparisonStatement)
    (hbounds : _root_.SFLean.Full.Contrib.CRM.NativeKernelBoundsStatement)
    (hjet : _root_.SFLean.Full.Contrib.CRM.EuclideanJetTransportStatement)
    (hbridge : _root_.SFLean.Full.Contrib.CRM.BridgeKernelTransportStatement)
    (htransport : SFLean.Full.Contrib.UFK.P_Contrib_CRM_LabelledFKTransportStatement)
    (hsplit : _root_.SFLean.Full.Contrib.CRM.NativePartitionSplitStatement)
    (hsymmetric : SFLean.Full.Contrib.UFK.P_Contrib_CRM_SymmetricTraceStatement)
    (hdistBasis : _root_.SFLean.Full.Contrib.CRM.DistinguishedBasisStatement)
    (hdistMinmax : _root_.SFLean.Full.Contrib.CRM.DistinguishedMinmaxStatement)
    (hdistExpansion : _root_.SFLean.Full.Contrib.CRM.DistinguishedExpansionStatement)
    (hdistTrace : SFLean.Full.Contrib.UFK.P_Contrib_CRM_DistinguishedTraceStatement)
    (hmass : _root_.SFLean.Full.Contrib.CRM.CutoffMassStatement)
    (hgradient : _root_.SFLean.Full.Contrib.CRM.NormalizationGradientStatement)
    (hdomain : _root_.SFLean.Full.Contrib.CRM.InsertionDomainStatement)
    (hinsertion : _root_.SFLean.Full.Contrib.CRM.NormalizedInsertionStatement)
    (hnonzero : _root_.SFLean.Full.Contrib.CRM.NonzeroSectorsStatement)
    (hlow : _root_.SFLean.Full.Contrib.ARM.LowModesStatement)
    (hmaps : _root_.SFLean.Full.Contrib.CRM.PlaneWaveMapsStatement)
    (hbound : _root_.SFLean.Full.Contrib.CRM.CubeFrameBoundStatement)
    (henergy : _root_.SFLean.Full.Contrib.CRM.FrameEnergyStatement)
    (hframeTrace : _root_.SFLean.Full.Contrib.CRM.FrameTraceStatement) : SFLean.Full.Contrib.UFK.P_Contrib_SUPC_RemovalStatement :=
  SFLean.Full.Contrib.UFK.P_Contrib_CRM_removal_of_leaves _root_.SFLean.Full.W.CRM.ConfigurationLawStatement_holds hbasis hheat hbounds
    _root_.SFLean.Full.W.CRM.FlatLawStatement_holds hjet hbridge htransport hsplit hsymmetric hdistBasis hdistMinmax
    hdistExpansion hdistTrace _root_.SFLean.Full.W.CRM.PermutationSubsumStatement_holds _root_.SFLean.Full.W.CRM.FieldWeightComparisonStatement_holds
    hmass hgradient hdomain hinsertion hnonzero _root_.SFLean.Full.W.CRM.BulkOrbitalStatement_holds
    (_root_.SFLean.Full.W.CRM.ContainerModesStatement_of_torus hlow) hmaps hbound henergy hframeTrace

end SFLean.Full.W.UFK
