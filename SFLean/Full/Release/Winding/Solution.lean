module

public import SFLean.Full.Release.Winding.WeakLimits

@[expose] public section

/-! Closed proofs at exactly the independent Winding Challenge statement types. -/
namespace SFLean.Full.Release.Winding.Solution

theorem law_regularity : SFLean.Full.Challenge.Winding.LawRegularityStatement :=
  SFLean.Full.Challenge.Correspondence.Winding.LawRegularityStatement_eq.mpr
    SFLean.Full.Release.Winding.law_regularity

theorem theorem_1_3 : SFLean.Full.Challenge.Winding.ThmMainWindingStatement :=
  SFLean.Full.Challenge.Correspondence.Winding.ThmMainWindingStatement_eq.mpr
    SFLean.Full.Release.Winding.main_mgf

theorem corollary_1_4_mgf :
    SFLean.Full.Challenge.Winding.CorMainWindingScalingMGFStatement :=
  SFLean.Full.Challenge.Correspondence.Winding.CorMainWindingScalingMGFStatement_eq.mpr
    SFLean.Full.Release.Winding.scaling_mgf

theorem corollary_1_4_moments :
    SFLean.Full.Challenge.Winding.CorMainWindingScalingMomentsStatement :=
  SFLean.Full.Challenge.Correspondence.Winding.CorMainWindingScalingMomentsStatement_eq.mpr
    SFLean.Full.Release.Winding.scaling_moments

theorem weak_moment_transport : SFLean.Full.Challenge.Winding.WeakMomentTransportStatement :=
  SFLean.Full.Challenge.Correspondence.Winding.WeakMomentTransportStatement_eq.mpr
    SFLean.Full.Release.Winding.weak_moment_transport

theorem corollary_1_4_weak_upper :
    SFLean.Full.Challenge.Winding.CorMainWindingScalingWeakUpperStatement :=
  SFLean.Full.Challenge.Correspondence.Winding.CorMainWindingScalingWeakUpperStatement_eq.mpr
    SFLean.Full.Release.Winding.scaling_weak_upper

theorem winding_challenge : SFLean.Full.Challenge.Winding.WindingChallengeStatement :=
  SFLean.Full.Challenge.Correspondence.winding_challenge_from_main_and_moments
    SFLean.Full.Release.Winding.law_regularity
    SFLean.Full.Release.Winding.main_mgf
    SFLean.Full.Release.Winding.scaling_moments
    SFLean.Full.Release.Winding.weak_moment_transport
    SFLean.Full.Release.Winding.scaling_weak_upper

end SFLean.Full.Release.Winding.Solution
