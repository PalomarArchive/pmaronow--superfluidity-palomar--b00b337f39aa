module

public import SFLean.W.CLOSE3.Imports

@[expose] public section

namespace SFLean.Full.W.CLOSE3

theorem ContainerRemovalStatement_of_open
    (hbridge : SFLean.Full.Contrib.FRONT08S.SmoothCoreBridgeActionStatement) :
    SFLean.Full.Contrib.SUPC.RemovalStatement :=
  CLOSE2.ContainerRemovalStatement_of_open
    (FRONT08S.LocalBridgeEnergyRepresentationStatement_of_smooth_core hbridge)
    FRONT09.KilledBridgeCompositionStatement_holds

end SFLean.Full.W.CLOSE3
