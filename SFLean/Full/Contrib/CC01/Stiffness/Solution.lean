module

public import SFLean.Full.Contrib.CC01.Stiffness.Public
public import SFLean.Full.Contrib.CC01.Stiffness.Headline

@[expose] public section

namespace SFLean.Full.Contrib.CC01.Stiffness

/-- Closure at the unchanged, fixed-spatial-witness public target. -/
theorem stiffness_challenge
    (hfactor : SFLean.Full.Torus.DensityFactorizationStatement)
    (hadapter : SFLean.Full.Fix2.LTOR.AdapterConstructionStatementV2)
    (hraw : MatchingRawIdentificationStatement)
    (hlike : SurgeryLikelihoodMeasurableStatement) :
    SFLean.Full.Challenge.V2.Stiffness.StiffnessChallengeStatement :=
  stiffness_challenge_coarse (headline hfactor hadapter hraw hlike)
    SFLean.Full.Contrib.CC01.normal_heat stiffness_pc

end SFLean.Full.Contrib.CC01.Stiffness
