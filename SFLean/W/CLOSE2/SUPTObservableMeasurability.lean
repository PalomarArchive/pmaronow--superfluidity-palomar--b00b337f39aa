module

public import SFLean.W.CLOSE2.Imports

@[expose] public section

namespace SFLean.Full.W.CLOSE2

theorem ObservableMeasurabilityStatement_holds
    : SFLean.Full.Contrib.SUPT.ObservableMeasurabilityStatement := by
  have r0 : SFLean.Full.Contrib.SUPT.ObservableMeasurabilityStatement := SFLean.Full.W.WOBS.ObservableMeasurabilityStatement_holds
  exact r0

end SFLean.Full.W.CLOSE2
