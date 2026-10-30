module

public import SFLean.Full.Contrib.SPECV4.FinalAssembly

@[expose] public section

namespace SFLean.Full.Release.NCRIV4.Solution

theorem theorem_1_2_of_supply
    (hSupply : SFLean.Full.Challenge.V2.Stiffness.CommonThermalSupplyStatement) :
    SFLean.Full.Challenge.V4.Final.NCRIFinalStatement :=
  (SFLean.Full.Contrib.SPECV4.final_v4_of_supply hSupply).2

/-- Both packages and both supplies use one spatial witness. -/
theorem common_final_of_supply
    (hSupply : SFLean.Full.Challenge.V2.Stiffness.CommonThermalSupplyStatement) :
    SFLean.Full.Challenge.V4.Final.CommonFinalStatement :=
  SFLean.Full.Contrib.SPECV4.common_final_v4_of_supply hSupply

end SFLean.Full.Release.NCRIV4.Solution
