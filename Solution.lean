module

public import SFLean.Full.Release.NormalV2.Solution
public import SFLean.Full.Release.WindingV2.Solution
public import SFLean.Submission.Tightness
public import SFLean.Full.Release.StiffnessV4.Final
public import SFLean.Full.Release.NCRIV4.Final

public section

namespace SFLean.Submission

theorem theorem_1_1 : SFLean.Full.Challenge.V4.Final.StiffnessFinalStatement :=
  SFLean.Full.Release.StiffnessV4.Solution.theorem_1_1

theorem theorem_1_2 : SFLean.Full.Challenge.V4.Final.NCRIFinalStatement :=
  SFLean.Full.Release.NCRIV4.Solution.theorem_1_2

theorem normal_challenge : SFLean.Full.Challenge.V2.Normal.NormalChallengeStatement :=
  SFLean.Full.Release.NormalV2.Solution.normal_challenge

theorem winding_challenge : SFLean.Full.Challenge.V2.Winding.WindingChallengeStatement :=
  SFLean.Full.Release.WindingV2.Solution.winding_challenge

end SFLean.Submission
