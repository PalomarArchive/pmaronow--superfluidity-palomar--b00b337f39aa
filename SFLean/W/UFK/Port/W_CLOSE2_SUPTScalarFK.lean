module

public import SFLean.W.CLOSE2.SUPTScalarFK
public import SFLean.W.UFK.Base
public import SFLean.W.UFK.Port.W_CLOSET_Closed

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CLOSE2


theorem P_W_CLOSE2_ScalarFKStatement_of_open
    (hFK : SFLean.Full.Contrib.UFK.BasisStatement)
    : _root_.SFLean.Full.Contrib.SUPT.ScalarFKStatement := by
  have r1 : _root_.SFLean.Full.Contrib.SUPT.ScalarFKStatement := SFLean.Full.W.UFK.P_W_CLOSET_ScalarFKStatement_of_open hFK
  exact r1

end SFLean.Full.W.UFK
