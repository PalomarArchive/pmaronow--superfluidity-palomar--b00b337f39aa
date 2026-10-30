module

public import SFLean.Full.Contrib.CFD.Dict
public import SFLean.W.DEDUP01.Basis

@[expose] public section

namespace SFLean.Full.W.CFD05

theorem WeakBasisStatement_holds : SFLean.Full.Contrib.CFD.WeakBasisStatement := by
  intro p _
  exact SFLean.Full.W.DEDUP01.WeakBasisStatement_holds p

end SFLean.Full.W.CFD05
