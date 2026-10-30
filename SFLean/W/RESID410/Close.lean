module

public import SFLean.W.RESID410.Extension
public import SFLean.W.RESID410.Potential

@[expose] public section

noncomputable section

namespace SFLean.Full.W.RESID410
open SFLean.Full.Contrib.RESID410

theorem LabelledWeakExtensionStatement_of_residuals
    (hdom : LabelledDomainTransportStatement)
    (hkin : LabelledKineticTransportStatement) :
    SFLean.Full.Contrib.RESID4.LabelledWeakExtensionStatement :=
  LabelledWeakExtensionStatement_of_transport hdom hkin
    LabelledPotentialTransportStatement_holds

end SFLean.Full.W.RESID410
