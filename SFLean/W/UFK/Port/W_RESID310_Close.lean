module

public import SFLean.W.RESID310.Close
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CMM08_Energy
public import SFLean.W.UFK.Port.W_RESID310_Energy

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.RESID310


set_option autoImplicit false


theorem P_W_RESID310_EuclideanSectorEnergyTransportStatement_holds :
    SFLean.Full.Contrib.UFK.P_Contrib_CMM08_EuclideanSectorEnergyTransportStatement := by
  intro h a ha U hgeo σ
  exact SFLean.Full.W.UFK.P_W_RESID310_energy_of_kernel h a ha U hgeo σ (_root_.SFLean.Full.W.RESID310.euclideanKernel_eq_sector a ha U hgeo σ)

end SFLean.Full.W.UFK
