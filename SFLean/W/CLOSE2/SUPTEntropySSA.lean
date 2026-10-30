module

public import SFLean.W.CLOSE2.Imports

@[expose] public section

namespace SFLean.Full.W.CLOSE2

theorem EntropySSAStatement_holds
    : SFLean.Full.Contrib.SUPT.EntropySSAStatement := by
  have r0 : SFLean.Full.Contrib.SUPT.EntropySSAStatement := SFLean.Full.W.WSSA.EntropySSAStatement_holds
  exact r0

end SFLean.Full.W.CLOSE2
