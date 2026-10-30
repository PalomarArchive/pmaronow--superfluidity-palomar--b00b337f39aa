module

public import SFLean.Full.Challenge.V3.FinalDefinitions
public import SFLean.Full.Challenge.V2.CorrespondenceSCStatements
public import SFLean.Full.Release.NCRIV3.Solution
public import SFLean.Full.Contrib.CC01.StiffnessSolution
public import SFLean.Full.Contrib.SPECF.FullFoundationCorrespondence

@[expose] public section

namespace SFLean.Full.Contrib.SPECF

theorem stiffness_final_of_supply
    (hSupply : Challenge.V2.Stiffness.CommonThermalSupplyStatement) :
    Challenge.V3.Final.StiffnessFinalConclusionStatement := by
  obtain ⟨s, hnum, htorus, _⟩ := hSupply
  exact ⟨s, hnum, htorus, CC01.StiffnessSolution.theorem_1_1 s hnum htorus⟩

theorem common_final_of_container
    (hFK : Challenge.V3.Foundation.ContainerFeynmanKacStatement)
    (hSupply : Challenge.V2.Stiffness.CommonThermalSupplyStatement) :
    Challenge.V3.Final.NCRIFinalConclusionStatement :=
  Challenge.V2.CorrespondenceSCStatements.common_checkpoint
    CC01.StiffnessSolution.theorem_1_1 (Release.NCRIV3.Solution.theorem_1_2 hFK) hSupply

theorem common_final_of_S01 (hS01 : Challenge.V3.Foundation.S01Statement)
    (hSupply : Challenge.V2.Stiffness.CommonThermalSupplyStatement) :
    Challenge.V3.Final.NCRIFinalConclusionStatement :=
  Challenge.V2.CorrespondenceSCStatements.common_checkpoint
    CC01.StiffnessSolution.theorem_1_1 (Release.NCRIV3.Solution.theorem_1_2_of_S01 hS01) hSupply

theorem StiffnessFinalStatement_holds
    (hSupply : Challenge.V2.Stiffness.CommonThermalSupplyStatement) :
    Challenge.V3.Final.StiffnessFinalStatement := fun _ => stiffness_final_of_supply hSupply

theorem NCRIFinalStatement_holds
    (hSupply : Challenge.V2.Stiffness.CommonThermalSupplyStatement) :
    Challenge.V3.Final.NCRIFinalStatement := fun hFK => common_final_of_container hFK.2.2 hSupply

theorem final_targets_of_HFK (hFK : BHYP.FeynmanKacStatement)
    (hSupply : Challenge.V2.Stiffness.CommonThermalSupplyStatement) :
    Challenge.V3.Final.StiffnessFinalConclusionStatement ∧
      Challenge.V3.Final.NCRIFinalConclusionStatement :=
  ⟨stiffness_final_of_supply hSupply, common_final_of_container (container_of_HFK hFK) hSupply⟩

/-- A supply proved under full H-FK suffices for the two standalone final targets. -/
theorem final_statements_of_supply_provider
    (hSupply : BHYP.FeynmanKacStatement → Challenge.V2.Stiffness.CommonThermalSupplyStatement) :
    Challenge.V3.Final.StiffnessFinalStatement ∧ Challenge.V3.Final.NCRIFinalStatement :=
  ⟨fun hFK => stiffness_final_of_supply (hSupply hFK),
    fun hFK => common_final_of_container hFK.2.2 (hSupply hFK)⟩

/-- Exact agreement with the conclusion of the frozen Stiffness checkpoint. -/
theorem stiffness_checkpoint_eq :
    Challenge.V2.Stiffness.StiffnessCheckpointStatement =
      (Challenge.V2.Stiffness.TorusThermalSupplyStatement →
        Challenge.V3.Final.StiffnessFinalConclusionStatement) := rfl

/-- The joint target retains the entire frozen NCRI checkpoint conclusion. -/
theorem ncri_checkpoint_conclusion
    (h : Challenge.V3.Final.NCRIFinalConclusionStatement) :
    ∃ s : Challenge.V2.NCRI.SpatialData,
      Challenge.V2.NCRI.NumericalLocalConditions s ∧ Challenge.V2.NCRI.ContainerJointSupply s ∧
        Challenge.V2.NCRI.NCRIPackageStatement s.alpha0 := by
  obtain ⟨s, hnum, _, hcontainer, _, hN⟩ := h
  exact ⟨Challenge.V2.CorrespondenceSCStatements.spatialToNCRI s, hnum, hcontainer, hN⟩

end SFLean.Full.Contrib.SPECF
