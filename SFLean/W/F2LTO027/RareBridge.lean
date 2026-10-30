module

public import SFLean.W.F2LTO027.CountBridge
public import SFLean.W.F2LTO027.SlabSupport

@[expose] public section

noncomputable section

namespace SFLean.Full.W.F2LTO027
open SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem RareModelBridgeStatementV2_holds :
    SFLean.Full.Fix2.LTOR.RareModelBridgeStatementV2 := by
  intro c _hc p hp hv A hA
  exact rare_bounds_of_selected_ae c p hp hv (markedSlab_selected p) A hA

end SFLean.Full.W.F2LTO027
