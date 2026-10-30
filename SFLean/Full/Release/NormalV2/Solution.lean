module

public import SFLean.Full.Challenge.V2.NormalDefinitions
public import SFLean.Full.Contrib.CC01.NormalSolution

@[expose] public section

/-! Closed Normal proofs at the independent V2 comparison types. -/
namespace SFLean.Full.Release.NormalV2.Solution

theorem operator_semantics : SFLean.Full.Challenge.V2.Normal.OperatorSemanticsStatement :=
  SFLean.Full.Contrib.CC01.NormalSolution.operator_semantics

theorem response_regularity : SFLean.Full.Challenge.V2.Normal.ResponseRegularityStatement :=
  SFLean.Full.Contrib.CC01.NormalSolution.response_regularity

theorem theorem_1_5 : SFLean.Full.Challenge.V2.Normal.ThmMainNormalStatement :=
  SFLean.Full.Contrib.CC01.NormalSolution.theorem_1_5

theorem normal_challenge : SFLean.Full.Challenge.V2.Normal.NormalChallengeStatement :=
  SFLean.Full.Contrib.CC01.NormalSolution.normal_challenge

end SFLean.Full.Release.NormalV2.Solution
