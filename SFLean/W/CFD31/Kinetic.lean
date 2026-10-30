module

public import SFLean.W.CFD31.Domain
public import SFLean.W.CFD31.Readout

@[expose] public section

namespace SFLean.Full.W.CFD31

theorem ColorKineticStatement_holds : SFLean.Full.Contrib.CFD.ColorKineticStatement :=
  ColorKineticStatement_of_residuals InsideSliceDomainStatement_holds
    OutsideSliceDomainStatement_holds

end SFLean.Full.W.CFD31
