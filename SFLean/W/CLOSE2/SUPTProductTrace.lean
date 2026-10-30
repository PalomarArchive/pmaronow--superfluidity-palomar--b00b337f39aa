module

public import SFLean.W.CLOSE2.Imports

@[expose] public section

namespace SFLean.Full.W.CLOSE2

theorem ProductTraceStatement_holds
    : SFLean.Full.Contrib.SUPT.ProductTraceStatement := by
  have r0 : SFLean.Full.Contrib.SUPT.ProductTraceStatement := SFLean.Full.W.WTR.ProductTraceStatement_holds
  exact r0

end SFLean.Full.W.CLOSE2
