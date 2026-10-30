module

public import SFLean.W.CSLB.Close
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CSLB_Close
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_SUPC_Residuals

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CSLB

open SFLean.Full.Contrib.CSLB

theorem P_W_CSLB_SlabLawStatement_holds : SFLean.Full.Contrib.UFK.P_Contrib_SUPC_SlabLawStatement :=
  SFLean.Full.Contrib.UFK.P_Contrib_CSLB_slabLaw_of_leaves _root_.SFLean.Full.W.CSLB.EndpointIntegrationStatement_holds
    _root_.SFLean.Full.W.CSLB.BridgeMeasurableStatement_holds _root_.SFLean.Full.W.CSLB.BridgeEndpointStatement_holds _root_.SFLean.Full.W.CSLB.KernelMeasurableStatement_holds
    _root_.SFLean.Full.W.CSLB.KernelSymmetryStatement_holds _root_.SFLean.Full.W.CSLB.MixedConvolutionStatement_holds _root_.SFLean.Full.W.CSLB.LoopEndpointStatement_holds
    _root_.SFLean.Full.W.CSLB.PartitionBoundsStatement_holds _root_.SFLean.Full.W.CSLB.PackingStatement_holds _root_.SFLean.Full.W.CSLB.SlabDictionaryStatement_holds

end SFLean.Full.W.UFK
