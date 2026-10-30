module

public import SFLean.Full.Challenge.V2.StiffnessDefinitions
public import SFLean.Full.Challenge.V2.NCRIDefinitions

@[expose] public section

/-! Unconditional headline propositions using the frozen V2 definition companions. -/
namespace SFLean.Full.Challenge.V4.Final

def StiffnessFinalConclusionStatement : Prop :=
  ∃ s : V2.Stiffness.SpatialData,
    V2.Stiffness.NumericalLocalConditions s ∧ V2.Stiffness.TorusJointSupply s ∧
      V2.Stiffness.StiffnessPackageStatement s.alpha0

/-- Both frozen packages and supplies at one spatial witness. -/
def NCRIFinalConclusionStatement : Prop :=
  ∃ s : V2.Stiffness.SpatialData,
    V2.Stiffness.NumericalLocalConditions s ∧ V2.Stiffness.TorusJointSupply s ∧
      V2.Stiffness.ContainerJointSupply s ∧
      V2.Stiffness.StiffnessPackageStatement s.alpha0 ∧ V2.NCRI.NCRIPackageStatement s.alpha0

def StiffnessFinalStatement : Prop := StiffnessFinalConclusionStatement

def NCRIFinalStatement : Prop := NCRIFinalConclusionStatement

/-- The NCRI headline already includes the Stiffness headline at the same witness. -/
def CommonFinalStatement : Prop := NCRIFinalConclusionStatement

end SFLean.Full.Challenge.V4.Final
