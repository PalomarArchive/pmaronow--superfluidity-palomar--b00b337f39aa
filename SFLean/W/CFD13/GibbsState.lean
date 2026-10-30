module

public import SFLean.Full.Contrib.CFD.Dict
public import SFLean.W.AFD13.State

@[expose] public section

namespace SFLean.Full.W.CFD13

theorem GibbsStateStatement_holds : SFLean.Full.Contrib.CFD.GibbsStateStatement := by
  rintro ⟨C, _, hent⟩ p d
  exact AFD13.gibbsStateV2_of_kineticEntropy C hent p d

end SFLean.Full.W.CFD13
