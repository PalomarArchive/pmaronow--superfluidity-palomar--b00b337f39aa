module

public import SFLean.Full.Contrib.RESID4.HeatCovariance
public import SFLean.W.RESID4.Permutation

@[expose] public section

namespace SFLean.Full.W.RESID4

theorem UnitaryHeatPairingStatement_holds :
    SFLean.Full.Contrib.RESID4.UnitaryHeatPairingStatement := by
  intro H _ _ _ K hK U hc t ht u w
  exact heat_pairing_unitary K hK U hc t ht u w

end SFLean.Full.W.RESID4
