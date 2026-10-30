module

public import SFLean.W.RESID214.PositionCells
public import SFLean.W.RESID214.CompanionPair

@[expose] public section

namespace SFLean.Full.W.RESID214

theorem PositionCellOperatorsStatement_holds :
    SFLean.Full.Contrib.ACAL43.PositionCellOperatorsStatement :=
  PositionCellOperatorsStatement_of_pair CompanionEigenPairStatement_holds

end SFLean.Full.W.RESID214
