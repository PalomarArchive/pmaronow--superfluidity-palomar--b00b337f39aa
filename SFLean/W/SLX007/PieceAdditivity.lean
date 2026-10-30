module

public import SFLean.W.SLX007.CyclicLaw
public import SFLean.W.SLX007.Transfer

@[expose] public section

namespace SFLean.Full.W.SLX007

theorem PieceAdditivityStatement_holds : SFLean.Full.Slabs.PieceAdditivityStatement :=
  piece_additivity_of_cat_law cat_law

end SFLean.Full.W.SLX007
