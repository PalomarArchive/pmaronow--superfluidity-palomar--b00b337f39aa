module

public import SFLean.W.CLOSE2.Imports

@[expose] public section

namespace SFLean.Full.W.CLOSE2

theorem ContainerSlabLawStatement_holds
    : SFLean.Full.Contrib.SUPC.SlabLawStatement := by
  have r0 : SFLean.Full.Contrib.SUPC.SlabLawStatement := SFLean.Full.W.CSLB.SlabLawStatement_holds
  exact r0

end SFLean.Full.W.CLOSE2
