module

public import SFLean.Full.Challenge.V4.FinalDefinitions
public import SFLean.Full.Contrib.SPECF.FinalAssembly
public import SFLean.W.RELNC.S01

@[expose] public section

namespace SFLean.Full.Contrib.SPECV4

/-- S01 is proved by RELNC; the only input here is the common thermal supply. -/
theorem common_final_v4_of_supply
    (hSupply : Challenge.V2.Stiffness.CommonThermalSupplyStatement) :
    Challenge.V4.Final.CommonFinalStatement :=
  SPECF.common_final_of_S01 W.RELNC.ContainerHeatKernelStatementV2_holds hSupply

/-- Project the Stiffness package without changing the spatial witness. -/
theorem stiffness_v4_of_common (h : Challenge.V4.Final.CommonFinalStatement) :
    Challenge.V4.Final.StiffnessFinalStatement := by
  obtain ⟨s, hnum, htorus, _, hS, _⟩ := h
  exact ⟨s, hnum, htorus, hS⟩

/-- Both headlines follow from a single common-witness conclusion. -/
theorem final_v4_of_supply
    (hSupply : Challenge.V2.Stiffness.CommonThermalSupplyStatement) :
    Challenge.V4.Final.StiffnessFinalStatement ∧ Challenge.V4.Final.NCRIFinalStatement := by
  have h := common_final_v4_of_supply hSupply
  exact ⟨stiffness_v4_of_common h, h⟩

end SFLean.Full.Contrib.SPECV4
