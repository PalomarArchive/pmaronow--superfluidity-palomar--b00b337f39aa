module

public import SFLean.W.AMM30.Close
public import SFLean.W.AMM30.MixedField

@[expose] public section

namespace SFLean.Full.W.AMM30

theorem OccupationFactorizationStatement_holds :
    SFLean.Full.Contrib.AMM.OccupationFactorizationStatement :=
  OccupationFactorizationStatement_of_species MixedFieldSpeciesStatement_holds

end SFLean.Full.W.AMM30
