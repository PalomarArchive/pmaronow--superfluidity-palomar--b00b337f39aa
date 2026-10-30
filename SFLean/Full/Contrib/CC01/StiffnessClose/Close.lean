module

public import SFLean.W.CC01.Match.Solution
public import SFLean.W.CC01.Like.Solution
public import SFLean.W.CC01.Dens.StratumAssembly

@[expose] public section

/-! Stiffness Challenge (Theorem 1.1, conditional on its thermal supply): combined closure.
Likelihood measurability and the matching bridge are proved; the raw matching identification follows
from density factorization; density factorization follows from the fixed-stratum leaf. -/
namespace SFLean.Full.Contrib.CC01.StiffnessClose

/-- Two residual nodes: density factorization and adapter construction. -/
theorem stiffness_challenge_two
    (hfactor : SFLean.Full.Torus.DensityFactorizationStatement)
    (hadapter : SFLean.Full.Fix2.LTOR.AdapterConstructionStatementV2) :
    SFLean.Full.Challenge.V2.Stiffness.StiffnessChallengeStatement :=
  SFLean.Full.W.CC01.Match.stiffness_challenge hfactor hadapter
    SFLean.Full.W.CC01.SurgeryLikelihoodMeasurableStatement_holds

/-- The same with density factorization reduced to its fixed-stratum reference-density leaf. -/
theorem stiffness_challenge_leaves
    (hstratum : SFLean.Full.Contrib.CC01.Dens.FrozenStratumRectanglesStatement)
    (hadapter : SFLean.Full.Fix2.LTOR.AdapterConstructionStatementV2) :
    SFLean.Full.Challenge.V2.Stiffness.StiffnessChallengeStatement :=
  stiffness_challenge_two
    (SFLean.Full.W.CC01.Dens.densityFactorization_of_frozenStrata hstratum) hadapter

end SFLean.Full.Contrib.CC01.StiffnessClose
