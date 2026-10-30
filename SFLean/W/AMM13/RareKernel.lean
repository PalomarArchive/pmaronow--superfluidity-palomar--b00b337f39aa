module

public import SFLean.W.AMM13.Selection
public import SFLean.W.AMM13.Domination

@[expose] public section

namespace SFLean.Full.W.AMM13

theorem RareKernelSelectionStatement_holds :
    SFLean.Full.Contrib.AMM.RareKernelSelectionStatement :=
  RareKernelSelectionStatement_of_halfBridge HalfBridgeDominationStatement_holds

end SFLean.Full.W.AMM13
