module

public import SFLean.W.CC01.Match.MatchingSum
public import SFLean.W.CC01.Match.Transport
public import SFLean.Full.Contrib.CC01.Stiffness.Solution

@[expose] public section

noncomputable section
namespace SFLean.Full.W.CC01.Match
open SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem MatchingRawIdentificationStatementV3_holds :
    SFLean.Full.Contrib.CC01.Match.MatchingRawIdentificationStatementV3 :=
  raw_identification_of_coordinates CoordinateMatchingStatement_holds

theorem slab_law_of_factorization (hfactor : DensityFactorizationStatement) :
    SlabLawStatement :=
  assemble_slab_law
    SFLean.Full.W.LTX009.HalfEventsBorelStatement_holds
    SFLean.Full.W.LTX010.EligibilityBorelStatement_holds
    SFLean.Full.W.LTX011.AllocationBorelStatement_holds
    SFLean.Full.W.LTX012.ExposureBorelStatement_holds
    SFLean.Full.W.LTX013.SlabProbabilityStatement_holds
    SFLean.Full.W.LTX014.RetainedEligibilityInvariantStatement_holds
    SFLean.Full.W.LTX015.FrozenEligibilityInvariantStatement_holds
    SFLean.Full.W.LTX016.AllocationWeightInvariantStatement_holds
    SFLean.Full.W.F2LTO024.fiberEncoding
    SFLean.Full.W.LTX018.PermutationExtensionStatement_holds
    (SFLean.Full.W.LTX044.SurvivalFactorizationBridgeStatement_holds
      SFLean.Full.W.LTX043.RangeStatement_holds
      SFLean.Full.W.LTX043.DistantAvoidanceStatement_holds
      half_range SFLean.Full.W.LTX042.LocalChartStatement_holds)
    hfactor
    SFLean.Full.W.LTX021.MatchingKernelBorelStatement_holds
    SFLean.Full.W.LTX023.PositiveNormalizerStatement_holds
    SFLean.Full.W.LTX022.FiniteNormalizerStatement_holds
    SFLean.Full.W.LTX024.ConditionalKernelStatement_holds
    SFLean.Full.W.LTX025.ConditionalDisintegrationStatement_holds

theorem matching_raw_of_factorization (hfactor : DensityFactorizationStatement) :
    SFLean.Full.Contrib.CC01.Stiffness.MatchingRawIdentificationStatement :=
  MatchingRawIdentificationStatementV3_holds (slab_law_of_factorization hfactor)

/-- The public assembly consumes three residuals; matching uses the same factorization. -/
theorem stiffness_challenge
    (hfactor : DensityFactorizationStatement)
    (hadapter : AdapterConstructionStatementV2)
    (hlike : SFLean.Full.Contrib.CC01.Stiffness.SurgeryLikelihoodMeasurableStatement) :
    SFLean.Full.Challenge.V2.Stiffness.StiffnessChallengeStatement :=
  SFLean.Full.Contrib.CC01.Stiffness.stiffness_challenge hfactor hadapter
    (matching_raw_of_factorization hfactor) hlike

end SFLean.Full.W.CC01.Match

namespace SFLean.Full.W.CC01

theorem MatchingModelBridgeStatementV2_holds :
    SFLean.Full.Fix2.LTOR.MatchingModelBridgeStatementV2 :=
  Match.matching_bridge_of_coordinates Match.CoordinateMatchingStatement_holds

end SFLean.Full.W.CC01
