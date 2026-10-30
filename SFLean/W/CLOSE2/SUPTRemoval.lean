module

public import SFLean.W.CLOSE2.Imports

@[expose] public section

namespace SFLean.Full.W.CLOSE2

theorem RemovalStatement_holds
    : SFLean.Full.Contrib.SUPT.RemovalStatement := by
  have r0 : SFLean.Full.Contrib.DEDUP.FrameEnergyStatement := SFLean.Full.W.DEDUP07.FrameEnergyStatement_holds
  have r1 : SFLean.Full.Contrib.SUPT.RemovalStatement := SFLean.Full.W.CLOSET.RemovalStatement_of_open r0
  exact r1

end SFLean.Full.W.CLOSE2
