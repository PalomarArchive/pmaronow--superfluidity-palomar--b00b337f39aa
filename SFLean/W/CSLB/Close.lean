module

public import SFLean.Full.Contrib.CSLB.Close
public import SFLean.W.CSLB.Integration
public import SFLean.W.CSLB.Loop
public import SFLean.W.CSLB.Packing

@[expose] public section

namespace SFLean.Full.W.CSLB
open SFLean.Full.Contrib.CSLB

theorem SlabLawStatement_holds : SFLean.Full.Contrib.SUPC.SlabLawStatement :=
  slabLaw_of_leaves EndpointIntegrationStatement_holds
    BridgeMeasurableStatement_holds BridgeEndpointStatement_holds KernelMeasurableStatement_holds
    KernelSymmetryStatement_holds MixedConvolutionStatement_holds LoopEndpointStatement_holds
    PartitionBoundsStatement_holds PackingStatement_holds SlabDictionaryStatement_holds

end SFLean.Full.W.CSLB
