module

public import SFLean.Full.Contrib.ASLB.Close
public import SFLean.W.ASLB.Kernels
public import SFLean.W.ASLB.Loop
public import SFLean.W.ASLB.Packing

@[expose] public section

namespace SFLean.Full.W.ASLB
open SFLean.Full.Contrib.ASLB

theorem SlabLawStatement_holds : SFLean.Full.Contrib.SUPT.SlabLawStatement :=
  slabLaw_of_leaves BridgeMeasurableStatement_holds BridgeEndpointStatement_holds
    KernelMeasurableStatement_holds KernelSymmetryStatement_holds MixedConvolutionStatement_holds
    LoopEndpointStatement_holds PartitionBoundsStatement_holds PackingStatement_holds
    SlabDictionaryStatement_holds

end SFLean.Full.W.ASLB
