module

public import SFLean.W.F2LTO020.AcceptedSupport

@[expose] public section

noncomputable section

namespace SFLean.Full.W.F2LTO020
open MeasureTheory SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem WindingGainBridgeStatementV2_holds :
    SFLean.Full.Fix2.LTOR.WindingGainBridgeStatementV2 := by
  intro hcycle hprob c hc p hp A h hmove hconstruct hpart
  haveI : IsProbabilityMeasure (ordinarySlab p) := (hprob p hp.1).1
  exact winding_gain_of_accepted_increment hprob c hc p hp A h hmove hpart
    (phi_memLp p) (accepted_increment hcycle hprob c hc p hp A h hmove hconstruct)

end SFLean.Full.W.F2LTO020
