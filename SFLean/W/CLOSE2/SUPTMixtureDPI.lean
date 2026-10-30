module

public import SFLean.W.CLOSE2.Imports

@[expose] public section

namespace SFLean.Full.W.CLOSE2

theorem MixtureDPIStatement_holds
    : SFLean.Full.Contrib.SUPT.MixtureDPIStatement := by
  have r0 : SFLean.Full.Contrib.SUPT.MixtureDPIStatement := SFLean.Full.W.WDPI.MixtureDPIStatement_holds
  exact r0

end SFLean.Full.W.CLOSE2
