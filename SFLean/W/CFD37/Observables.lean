module

public import SFLean.Full.Contrib.CFD.Penalty
public import SFLean.W.DEDUP19.Observables

@[expose] public section

namespace SFLean.Full.W.CFD37

/-- The common observable theorem covers every valid native geometry. -/
theorem SpatialObservablesStatement_holds :
    SFLean.Full.Contrib.CFD.SpatialObservablesStatement := by
  intro hentropy p _hp
  exact SFLean.Full.W.DEDUP19.SpatialObservablesStatement_holds hentropy p

end SFLean.Full.W.CFD37
