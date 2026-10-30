module

public import SFLean.W.RESID310.Energy
public import SFLean.W.RESID310.BridgeKernel

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.RESID310

theorem EuclideanSectorEnergyTransportStatement_holds :
    SFLean.Full.Contrib.CMM08.EuclideanSectorEnergyTransportStatement := by
  intro h a ha U hgeo σ
  exact energy_of_kernel h a ha U hgeo σ (euclideanKernel_eq_sector a ha U hgeo σ)

end SFLean.Full.W.RESID310
