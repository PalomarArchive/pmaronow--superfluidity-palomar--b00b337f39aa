module

public import SFLean.Full.Contrib.CC01.NormalClose
public import SFLean.W.CC01.Cyc.Concatenation
public import SFLean.W.CC01.HalfTrace.SpectralTrace
public import SFLean.W.CC01.OldLabel.Solution
public import SFLean.W.CC01.Jensen.Proof
public import SFLean.W.CC01.Mult.Insertion
public import SFLean.W.CC01.Mult.TrialRules
public import SFLean.W.CC01.Energy.Proof

@[expose] public section

/-! Normal-phase assembly from the proved analytic leaves.
The four statements are the definition-only companions in
`SFLean/Full/Challenge/V2/NormalDefinitions.lean`. -/
noncomputable section
namespace SFLean.Full.Contrib.CC01.NormalSolution

theorem operator_semantics :
    SFLean.Full.Challenge.V2.Normal.OperatorSemanticsStatement :=
  SFLean.Full.Contrib.CC01.normal_operator_semantics

theorem response_regularity :
    SFLean.Full.Challenge.V2.Normal.ResponseRegularityStatement :=
  SFLean.Full.Contrib.CC01.normal_response_regularity
    SFLean.Full.W.CC01.TorusDiagonalTraceStatementV2_holds

theorem theorem_1_5 : SFLean.Full.Challenge.V2.Normal.ThmMainNormalStatement :=
  SFLean.Full.Contrib.CC01.normal_theorem_1_5
    SFLean.Full.W.CC01.TorusDiagonalTraceStatementV2_holds
    SFLean.Full.W.CC01.H1MultiplierStatement_holds
    SFLean.Full.W.CC01.TrialProductRuleStatement_holds
    SFLean.Full.W.CC01.TrialEnergyExpansionStatement_holds
    SFLean.Full.W.CC01.SpectralJensenStatement_holds
    SFLean.Full.W.CC01.DistinguishedPermutationTraceStatement_holds
    SFLean.Full.W.CC01.CyclicBridgeConcatenationStatement_holds

theorem normal_challenge : SFLean.Full.Challenge.V2.Normal.NormalChallengeStatement :=
  ⟨operator_semantics, response_regularity, theorem_1_5⟩

end SFLean.Full.Contrib.CC01.NormalSolution
