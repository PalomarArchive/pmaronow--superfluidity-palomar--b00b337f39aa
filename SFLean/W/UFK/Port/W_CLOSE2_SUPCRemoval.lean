module

public import SFLean.W.CLOSE2.SUPCRemoval
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CRM_Kernel
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CRM_OpenDomain
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CRM14_HeatAction
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_SUPC_Residuals
public import SFLean.W.UFK.Port.W_CRM_All
public import SFLean.W.UFK.Port.W_CRM08_LabelledFK
public import SFLean.W.UFK.Port.W_CRM10_SymmetricTrace
public import SFLean.W.UFK.Port.W_CRM14_Trace
public import SFLean.W.UFK.Port.W_RESID315_HeatAction

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CLOSE2


theorem P_W_CLOSE2_ContainerRemovalStatement_of_open
    (O21 : _root_.SFLean.Full.Contrib.RESID413.LocalBridgeEnergyRepresentationStatement)
    (O24 : _root_.SFLean.Full.Contrib.RESID5.KilledBridgeCompositionStatement)
    : SFLean.Full.Contrib.UFK.P_Contrib_SUPC_RemovalStatement := by
  have r2 : _root_.SFLean.Full.Contrib.CRM.WeakBasisStatement := _root_.SFLean.Full.W.CRM03.WeakBasisStatement_holds
  have r3 : _root_.SFLean.Full.Contrib.RESID202.OneParticleModeExistenceStatement := _root_.SFLean.Full.W.RESID320.OneParticleModeExistenceStatement_holds
  have r4 : _root_.SFLean.Full.Contrib.RESID4.LocalBridgeConvolutionStatement := _root_.SFLean.Full.W.RESID5.RESID4_LocalBridgeConvolutionStatement_of_KilledBridgeCompositionStatement O24
  have r5 : _root_.SFLean.Full.Contrib.RESID4.LocalBridgeWeakActionStatement := _root_.SFLean.Full.W.RESID5.RESID4_LocalBridgeWeakActionStatement_of_LocalBridgeEnergyRepresentationStatement O21
  have r6 : _root_.SFLean.Full.Contrib.RESID202.OneParticleModeDiagonalStatement := _root_.SFLean.Full.W.RESID4.OneParticleModeDiagonalStatement_of_localBridgeHubs r4 r5
  have r7 : _root_.SFLean.Full.Contrib.ACAL17.OneParticleFiniteBridgeTraceStatement := _root_.SFLean.Full.W.RESID202.OneParticleFiniteBridgeTraceStatement_of_modes r3 r6
  have r8 : _root_.SFLean.Full.Contrib.DEDUP02.ContainerOneParticleHeatStatement := _root_.SFLean.Full.W.RESID2.ContainerOneParticleHeatStatement_of_OneParticleFiniteBridgeTraceStatement r7
  have r9 : _root_.SFLean.Full.Contrib.DEDUP02.ContainerTensorHeatStatement := _root_.SFLean.Full.W.RESID4.ContainerTensorHeatStatement_holds
  have r10 : _root_.SFLean.Full.Contrib.AFD.HeatComparisonStatement := _root_.SFLean.Full.W.DEDUP02.HeatComparisonStatement_of_residuals r8 r9
  have r11 : _root_.SFLean.Full.Contrib.CRM.HeatComparisonStatement := _root_.SFLean.Full.W.CRM04.HeatComparisonStatement_of_deps r10
  have r12 : _root_.SFLean.Full.Contrib.CRM.NativeKernelBoundsStatement := _root_.SFLean.Full.W.CRM05.NativeKernelBoundsStatement_holds
  have r13 : _root_.SFLean.Full.Contrib.CRM.EuclideanJetTransportStatement := _root_.SFLean.Full.W.CRM06.EuclideanJetTransportStatement_holds
  have r14 : _root_.SFLean.Full.Contrib.CRM.BridgeKernelTransportStatement := _root_.SFLean.Full.W.CRM07.BridgeKernelTransportStatement_holds
  have r15 : SFLean.Full.Contrib.UFK.P_Contrib_CRM_LabelledFKTransportStatement := SFLean.Full.W.UFK.P_W_CRM08_LabelledFKTransportStatement_holds
  have r16 : _root_.SFLean.Full.Contrib.CRM.NativePartitionSplitStatement := _root_.SFLean.Full.W.CRM09.NativePartitionSplitStatement_holds
  have r17 : SFLean.Full.Contrib.UFK.P_Contrib_CRM_SymmetricTraceStatement := SFLean.Full.W.UFK.P_W_CRM10_SymmetricTraceStatement_holds
  have r18 : _root_.SFLean.Full.Contrib.CRM.DistinguishedBasisStatement := _root_.SFLean.Full.W.CRM11.DistinguishedBasisStatement_holds
  have r19 : _root_.SFLean.Full.Contrib.CRM.DistinguishedMinmaxStatement := _root_.SFLean.Full.W.CRM12.DistinguishedMinmaxStatement_holds
  have r20 : _root_.SFLean.Full.Contrib.CRM.DistinguishedExpansionStatement := _root_.SFLean.Full.W.CRM13.DistinguishedExpansionStatement_holds
  have r21 : SFLean.Full.Contrib.UFK.P_Contrib_CRM14_DistinguishedHeatActionStatement := SFLean.Full.W.UFK.P_W_RESID315_DistinguishedHeatActionStatement_holds
  have r22 : SFLean.Full.Contrib.UFK.P_Contrib_CRM_DistinguishedTraceStatement := SFLean.Full.W.UFK.P_W_CRM14_DistinguishedTraceStatement_of_heatAction r21
  have r23 : _root_.SFLean.Full.Contrib.CRM.CutoffMassStatement := _root_.SFLean.Full.W.CRM17.CutoffMassStatement_holds
  have r24 : _root_.SFLean.Full.Contrib.CRM.NormalizationGradientStatement := _root_.SFLean.Full.W.CRM18.NormalizationGradientStatement_holds
  have r25 : _root_.SFLean.Full.Contrib.CRM.InsertionDomainStatement := _root_.SFLean.Full.W.CRM19.InsertionDomainStatement_holds
  have r26 : _root_.SFLean.Full.Contrib.CRM.NormalizedInsertionStatement := _root_.SFLean.Full.W.CRM20.NormalizedInsertionStatement_holds
  have r27 : _root_.SFLean.Full.Contrib.CRM.NonzeroSectorsStatement := _root_.SFLean.Full.W.CRM21.NonzeroSectorsStatement_holds
  have r28 : _root_.SFLean.Full.Contrib.ARM.LowModesStatement := _root_.SFLean.Full.W.ARM20.LowModesStatement_holds
  have r29 : _root_.SFLean.Full.Contrib.CRM.PlaneWaveMapsStatement := _root_.SFLean.Full.W.CRM25.PlaneWaveMapsStatement_holds
  have r30 : _root_.SFLean.Full.Contrib.CRM.CubeFrameBoundStatement := _root_.SFLean.Full.W.CRM26.CubeFrameBoundStatement_holds
  have r31 : _root_.SFLean.Full.Contrib.CRM.FrameEnergyStatement := _root_.SFLean.Full.W.CRM27.FrameEnergyStatement_holds
  have r32 : _root_.SFLean.Full.Contrib.CRM.FrameTraceStatement := _root_.SFLean.Full.W.CRM28.FrameTraceStatement_holds
  have r33 : SFLean.Full.Contrib.UFK.P_Contrib_SUPC_RemovalStatement := SFLean.Full.W.UFK.P_W_CRM_removal_of_open_leaves r2 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31 r32
  exact r33

end SFLean.Full.W.UFK
