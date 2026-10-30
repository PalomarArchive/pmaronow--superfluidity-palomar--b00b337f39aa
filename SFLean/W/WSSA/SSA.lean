module

public import SFLean.Full.Contrib.SUPT.Foundations
public import SFLean.W.BHYP.SSA

@[expose] public section

namespace SFLean.Full.W.WSSA

/-- Strong subadditivity specialized to the torus supply's coordinate factors. -/
theorem EntropySSAStatement_holds : SFLean.Full.Contrib.SUPT.EntropySSAStatement :=
  SFLean.Full.W.BHYP.StrongSubadditivityStatement_holds ℕ ℕ ℕ

end SFLean.Full.W.WSSA
