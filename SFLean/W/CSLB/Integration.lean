module

public import SFLean.Full.Contrib.CSLB.Integration
public import SFLean.W.CSLB.Common
public import SFLean.W.CSLB.Kernels

@[expose] public section

namespace SFLean.Full.W.CSLB
open SFLean.Full.Contrib.CSLB

theorem MixedConvolutionStatement_holds : MixedConvolutionStatement :=
  mixedConvolution_of_common PermutationConvolutionStatement_holds
    KernelMeasurableStatement_holds LabelledConvolutionStatement_holds

end SFLean.Full.W.CSLB
