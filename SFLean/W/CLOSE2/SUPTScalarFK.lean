module

public import SFLean.W.CLOSE2.Imports

@[expose] public section

namespace SFLean.Full.W.CLOSE2

theorem ScalarFKStatement_of_open
    (hFK : SFLean.Full.Contrib.BHYP.FeynmanKacStatement)
    : SFLean.Full.Contrib.SUPT.ScalarFKStatement := by
  have r1 : SFLean.Full.Contrib.SUPT.ScalarFKStatement := SFLean.Full.W.CLOSET.ScalarFKStatement_of_open hFK
  exact r1

end SFLean.Full.W.CLOSE2
