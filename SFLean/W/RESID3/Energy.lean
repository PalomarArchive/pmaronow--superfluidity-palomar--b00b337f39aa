module

public import SFLean.W.RESID3.Diagonal
public import SFLean.W.RESID213.CompanionEnergy

@[expose] public section

namespace SFLean.Full.W.RESID3

theorem CompanionEnergyStatement_holds :
    SFLean.Full.Contrib.ACAL42.CompanionEnergyStatement :=
  SFLean.Full.W.RESID213.CompanionEnergyStatement_of_residual
    CompanionDiagonalStatement_holds

end SFLean.Full.W.RESID3
