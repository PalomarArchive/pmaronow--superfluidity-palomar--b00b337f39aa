module

public import SFLean.Full.Challenge.V2.StiffnessDefinitions
public import SFLean.Full.Challenge.V3.FullFKDefinitions

@[expose] public section

/-! Final headline targets. The joint conclusion retains one spatial witness. -/
namespace SFLean.Full.Challenge.V3.Final

def StiffnessFinalConclusionStatement : Prop :=
  ∃ s : V2.Stiffness.SpatialData,
    V2.Stiffness.NumericalLocalConditions s ∧ V2.Stiffness.TorusJointSupply s ∧
      V2.Stiffness.StiffnessPackageStatement s.alpha0

/-- Both frozen packages, both supplies, and one temperature-scale witness. -/
def NCRIFinalConclusionStatement : Prop :=
  ∃ s : V2.Stiffness.SpatialData,
    V2.Stiffness.NumericalLocalConditions s ∧ V2.Stiffness.TorusJointSupply s ∧
      V2.Stiffness.ContainerJointSupply s ∧
      V2.Stiffness.StiffnessPackageStatement s.alpha0 ∧ V2.NCRI.NCRIPackageStatement s.alpha0

def StiffnessFinalStatement : Prop :=
  Foundation.FeynmanKacStatement → StiffnessFinalConclusionStatement

def NCRIFinalStatement : Prop :=
  Foundation.FeynmanKacStatement → NCRIFinalConclusionStatement

end SFLean.Full.Challenge.V3.Final
