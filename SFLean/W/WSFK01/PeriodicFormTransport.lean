module

public import SFLean.W.WSFK01.Close
public import SFLean.W.WSFK01.SmoothCore

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.WSFK01

theorem PeriodicFormTransportStatement_holds :
    SFLean.Full.Contrib.WSFK.PeriodicFormTransportStatement :=
  PeriodicFormTransportStatement_of_smoothCore PeriodicSmoothJetTransportStatement_holds

end SFLean.Full.W.WSFK01
