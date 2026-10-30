module

public import SFLean.W.RESID4.Reroute

@[expose] public section

namespace SFLean.Full.W.RESID5

/-- Certified Gibbs smoothing supplies the convergence guard of the corrected
sections theorem in the existing companion-state construction. -/
theorem TiltStatesStatement_holds : SFLean.Full.Contrib.ACAL.TiltStatesStatement :=
  SFLean.Full.W.RESID4.TiltStatesStatement_holds

end SFLean.Full.W.RESID5
