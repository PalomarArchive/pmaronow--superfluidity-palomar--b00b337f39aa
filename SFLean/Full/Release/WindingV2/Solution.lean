module

public import SFLean.Full.Challenge.V2.WindingDefinitions
public import SFLean.Full.Release.Winding.Solution

@[expose] public section

/-! Closed Winding proofs at the independent V2 comparison types. -/
namespace SFLean.Full.Release.WindingV2.Solution

theorem law_regularity : SFLean.Full.Challenge.V2.Winding.LawRegularityStatement :=
  SFLean.Full.Release.Winding.Solution.law_regularity

theorem theorem_1_3 : SFLean.Full.Challenge.V2.Winding.ThmMainWindingStatement :=
  SFLean.Full.Release.Winding.Solution.theorem_1_3

theorem corollary_1_4_mgf : SFLean.Full.Challenge.V2.Winding.CorMainWindingScalingMGFStatement :=
  SFLean.Full.Release.Winding.Solution.corollary_1_4_mgf

theorem corollary_1_4_moments : SFLean.Full.Challenge.V2.Winding.CorMainWindingScalingMomentsStatement :=
  SFLean.Full.Release.Winding.Solution.corollary_1_4_moments

theorem weak_moment_transport : SFLean.Full.Challenge.V2.Winding.WeakMomentTransportStatement :=
  SFLean.Full.Release.Winding.Solution.weak_moment_transport

theorem corollary_1_4_weak_upper : SFLean.Full.Challenge.V2.Winding.CorMainWindingScalingWeakUpperStatement :=
  SFLean.Full.Release.Winding.Solution.corollary_1_4_weak_upper

theorem winding_challenge : SFLean.Full.Challenge.V2.Winding.WindingChallengeStatement :=
  SFLean.Full.Release.Winding.Solution.winding_challenge

end SFLean.Full.Release.WindingV2.Solution
