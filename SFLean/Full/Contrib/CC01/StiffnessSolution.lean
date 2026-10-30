module

public import SFLean.Full.Contrib.CC01.StiffnessClose.Close
public import SFLean.W.CC01.Dens.Solution
public import SFLean.W.CC01.Adapter.Solution

@[expose] public section

/-! Conditional stiffness assembly (Theorem 1.1 with Corollary 1.4 and torus Remark 1.7, from the
torus thermal supply, which is a premise of the public statement itself). The statement type is the
definition-only companion in `SFLean/Full/Challenge/V2/StiffnessDefinitions.lean`. -/
namespace SFLean.Full.Contrib.CC01.StiffnessSolution

theorem theorem_1_1 : SFLean.Full.Challenge.V2.Stiffness.StiffnessChallengeStatement :=
  SFLean.Full.Contrib.CC01.StiffnessClose.stiffness_challenge_two
    SFLean.Full.W.CC01.DensityFactorizationStatement_holds
    SFLean.Full.W.CC01.AdapterConstructionStatementV2_holds

end SFLean.Full.Contrib.CC01.StiffnessSolution
