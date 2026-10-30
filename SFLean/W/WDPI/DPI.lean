module

public import SFLean.Full.Contrib.SUPT.Foundations
public import SFLean.W.BHYP.DPI

@[expose] public section

namespace SFLean.Full.W.WDPI

/-- The SUPT register-erasure inequality at the countable coordinate basis. -/
theorem MixtureDPIStatement_holds : SFLean.Full.Contrib.SUPT.MixtureDPIStatement :=
  SFLean.Full.W.BHYP.CommonMixtureDataProcessingStatement_holds _
    (SFLean.Full.Entropy.coordinateBasis ℕ)

end SFLean.Full.W.WDPI
