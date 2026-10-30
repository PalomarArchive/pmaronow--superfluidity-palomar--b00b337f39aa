module

public import SFLean.W.CLOSE2.Imports

@[expose] public section

namespace SFLean.Full.W.CLOSE2

theorem GaussianGapStatement_holds
    : SFLean.Full.Contrib.SUPT.GaussianGapStatement := by
  have r0 : SFLean.Full.Contrib.SUPT.GaussianGapStatement := SFLean.Full.W.WGAP.GaussianGapStatement_holds
  exact r0

end SFLean.Full.W.CLOSE2
