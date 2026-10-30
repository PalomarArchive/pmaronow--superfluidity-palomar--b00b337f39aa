module

public import SFLean.Full.Normal.TraceNodes
public import SFLean.Full.Operators.Fix.Generic

@[expose] public section

namespace SFLean.Full.W.NIX022

theorem DistinguishedMinmaxBridgeStatement_holds :
    SFLean.Full.Normal.DistinguishedMinmaxBridgeStatement := by
  intro n L
  exact SFLean.Full.Operators.Fix.minmaxSpectrum_v2 inferInstance

end SFLean.Full.W.NIX022
