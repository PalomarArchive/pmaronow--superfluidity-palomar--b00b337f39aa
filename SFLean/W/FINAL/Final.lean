module

public import SFLean.W.FINAL.Supply
public import SFLean.Full.Contrib.SPECV4.FinalAssembly

@[expose] public section

namespace SFLean.Full.W.FINAL

theorem final_v4_holds :
    SFLean.Full.Challenge.V4.Final.StiffnessFinalStatement ∧
      SFLean.Full.Challenge.V4.Final.NCRIFinalStatement :=
  SFLean.Full.Contrib.SPECV4.final_v4_of_supply commonThermalSupply_holds

end SFLean.Full.W.FINAL
