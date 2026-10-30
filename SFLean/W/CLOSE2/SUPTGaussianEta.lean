module

public import SFLean.W.CLOSE2.Imports

@[expose] public section

namespace SFLean.Full.W.CLOSE2

theorem GaussianEtaStatement_holds
    : SFLean.Full.Contrib.SUPT.GaussianEtaStatement := by
  have r0 : SFLean.Full.Contrib.SUPT.GaussianEtaStatement := SFLean.Full.W.WETA.GaussianEtaStatement_holds
  exact r0

end SFLean.Full.W.CLOSE2
