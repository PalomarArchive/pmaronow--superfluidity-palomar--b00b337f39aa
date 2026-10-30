module

public import SFLean.W.CLOSE2.Imports

@[expose] public section

namespace SFLean.Full.W.CLOSE2

theorem SlabLawStatement_holds
    : SFLean.Full.Contrib.SUPT.SlabLawStatement := by
  have r0 : SFLean.Full.Contrib.SUPT.SlabLawStatement := SFLean.Full.W.ASLB.SlabLawStatement_holds
  exact r0

end SFLean.Full.W.CLOSE2
