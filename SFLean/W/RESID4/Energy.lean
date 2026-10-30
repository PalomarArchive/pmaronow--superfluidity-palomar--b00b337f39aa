module

public import SFLean.Full.Contrib.RESID4.Energy
public import SFLean.W.RESID313.EnergyTransport
public import SFLean.W.RESID301.Eigenvector

@[expose] public section

namespace SFLean.Full.W.RESID4
open SFLean.Full.Contrib.RESID4

theorem ScalarEnergyTransportStatement_holds : ScalarEnergyTransportStatement := by
  intro X ι H _ _ _ _ _ μ D q k M E v e hd hv h
  exact SFLean.Full.W.RESID313.kernelEnergy_transport μ D q k M E v e hd hv h

theorem WeakEnergyActionStatement_holds : WeakEnergyActionStatement := by
  intro H ι _ _ _ _ D q b P M hlin hb hP u hu e he f hs t ht
  exact SFLean.Full.W.RESID301.family_weakEigenvector_action hlin hb hP u hu e he f hs t ht

end SFLean.Full.W.RESID4
