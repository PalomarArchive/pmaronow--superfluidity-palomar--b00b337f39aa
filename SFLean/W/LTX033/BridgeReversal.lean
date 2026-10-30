module

public import SFLean.W.LTX033.MeasureReversal
public import SFLean.W.LTX033.HalfReversal

@[expose] public section

namespace SFLean.Full.W.LTX033

theorem BridgeReversalStatement_holds : SFLean.Full.Torus.BridgeReversalStatement := by
  intro p _ E i j
  exact ⟨singleBridge_reversal p E i j, halfMinus_reverse p (E.1.1 i)⟩

end SFLean.Full.W.LTX033
