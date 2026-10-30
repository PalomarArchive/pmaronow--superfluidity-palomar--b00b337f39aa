module

public import SFLean.W.CLOSE2.Imports

@[expose] public section

namespace SFLean.Full.W.CLOSE2

theorem ContainerRemovalStatement_of_open
    (O21 : SFLean.Full.Contrib.RESID413.LocalBridgeEnergyRepresentationStatement)
    (O24 : SFLean.Full.Contrib.RESID5.KilledBridgeCompositionStatement)
    : SFLean.Full.Contrib.SUPC.RemovalStatement := by
  have r2 : SFLean.Full.Contrib.CRM.WeakBasisStatement := SFLean.Full.W.CRM03.WeakBasisStatement_holds
  have r3 : SFLean.Full.Contrib.RESID202.OneParticleModeExistenceStatement := SFLean.Full.W.RESID320.OneParticleModeExistenceStatement_holds
  have r4 : SFLean.Full.Contrib.RESID4.LocalBridgeConvolutionStatement := SFLean.Full.W.RESID5.RESID4_LocalBridgeConvolutionStatement_of_KilledBridgeCompositionStatement O24
  have r5 : SFLean.Full.Contrib.RESID4.LocalBridgeWeakActionStatement := SFLean.Full.W.RESID5.RESID4_LocalBridgeWeakActionStatement_of_LocalBridgeEnergyRepresentationStatement O21
  have r6 : SFLean.Full.Contrib.RESID202.OneParticleModeDiagonalStatement := SFLean.Full.W.RESID4.OneParticleModeDiagonalStatement_of_localBridgeHubs r4 r5
  have r7 : SFLean.Full.Contrib.ACAL17.OneParticleFiniteBridgeTraceStatement := SFLean.Full.W.RESID202.OneParticleFiniteBridgeTraceStatement_of_modes r3 r6
  have r8 : SFLean.Full.Contrib.DEDUP02.ContainerOneParticleHeatStatement := SFLean.Full.W.RESID2.ContainerOneParticleHeatStatement_of_OneParticleFiniteBridgeTraceStatement r7
  have r9 : SFLean.Full.Contrib.DEDUP02.ContainerTensorHeatStatement := SFLean.Full.W.RESID4.ContainerTensorHeatStatement_holds
  have r10 : SFLean.Full.Contrib.AFD.HeatComparisonStatement := SFLean.Full.W.DEDUP02.HeatComparisonStatement_of_residuals r8 r9
  have r11 : SFLean.Full.Contrib.CRM.HeatComparisonStatement := SFLean.Full.W.CRM04.HeatComparisonStatement_of_deps r10
  have r12 : SFLean.Full.Contrib.CRM.NativeKernelBoundsStatement := SFLean.Full.W.CRM05.NativeKernelBoundsStatement_holds
  have r13 : SFLean.Full.Contrib.CRM.EuclideanJetTransportStatement := SFLean.Full.W.CRM06.EuclideanJetTransportStatement_holds
  have r14 : SFLean.Full.Contrib.CRM.BridgeKernelTransportStatement := SFLean.Full.W.CRM07.BridgeKernelTransportStatement_holds
  have r15 : SFLean.Full.Contrib.CRM.LabelledFKTransportStatement := SFLean.Full.W.CRM08.LabelledFKTransportStatement_holds
  have r16 : SFLean.Full.Contrib.CRM.NativePartitionSplitStatement := SFLean.Full.W.CRM09.NativePartitionSplitStatement_holds
  have r17 : SFLean.Full.Contrib.CRM.SymmetricTraceStatement := SFLean.Full.W.CRM10.SymmetricTraceStatement_holds
  have r18 : SFLean.Full.Contrib.CRM.DistinguishedBasisStatement := SFLean.Full.W.CRM11.DistinguishedBasisStatement_holds
  have r19 : SFLean.Full.Contrib.CRM.DistinguishedMinmaxStatement := SFLean.Full.W.CRM12.DistinguishedMinmaxStatement_holds
  have r20 : SFLean.Full.Contrib.CRM.DistinguishedExpansionStatement := SFLean.Full.W.CRM13.DistinguishedExpansionStatement_holds
  have r21 : SFLean.Full.Contrib.CRM14.DistinguishedHeatActionStatement := SFLean.Full.W.RESID315.DistinguishedHeatActionStatement_holds
  have r22 : SFLean.Full.Contrib.CRM.DistinguishedTraceStatement := SFLean.Full.W.CRM14.DistinguishedTraceStatement_of_heatAction r21
  have r23 : SFLean.Full.Contrib.CRM.CutoffMassStatement := SFLean.Full.W.CRM17.CutoffMassStatement_holds
  have r24 : SFLean.Full.Contrib.CRM.NormalizationGradientStatement := SFLean.Full.W.CRM18.NormalizationGradientStatement_holds
  have r25 : SFLean.Full.Contrib.CRM.InsertionDomainStatement := SFLean.Full.W.CRM19.InsertionDomainStatement_holds
  have r26 : SFLean.Full.Contrib.CRM.NormalizedInsertionStatement := SFLean.Full.W.CRM20.NormalizedInsertionStatement_holds
  have r27 : SFLean.Full.Contrib.CRM.NonzeroSectorsStatement := SFLean.Full.W.CRM21.NonzeroSectorsStatement_holds
  have r28 : SFLean.Full.Contrib.ARM.LowModesStatement := SFLean.Full.W.ARM20.LowModesStatement_holds
  have r29 : SFLean.Full.Contrib.CRM.PlaneWaveMapsStatement := SFLean.Full.W.CRM25.PlaneWaveMapsStatement_holds
  have r30 : SFLean.Full.Contrib.CRM.CubeFrameBoundStatement := SFLean.Full.W.CRM26.CubeFrameBoundStatement_holds
  have r31 : SFLean.Full.Contrib.CRM.FrameEnergyStatement := SFLean.Full.W.CRM27.FrameEnergyStatement_holds
  have r32 : SFLean.Full.Contrib.CRM.FrameTraceStatement := SFLean.Full.W.CRM28.FrameTraceStatement_holds
  have r33 : SFLean.Full.Contrib.SUPC.RemovalStatement := SFLean.Full.W.CRM.removal_of_open_leaves r2 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31 r32
  exact r33

end SFLean.Full.W.CLOSE2
