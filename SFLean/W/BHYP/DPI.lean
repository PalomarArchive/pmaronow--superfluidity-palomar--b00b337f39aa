module

public import SFLean.Full.Contrib.BHYP.Entropy
public import SFLean.W.ENW013.RegularizedMixture
public import SFLean.W.ENW014.Distance
public import SFLean.W.ENW015.FlaggedSpectralLift
public import SFLean.W.ENW016.FlaggedIdentification
public import SFLean.W.ENW017.FlaggedMatrixState
public import SFLean.W.ENW018.ScalarRelative
public import SFLean.W.ENW019.ResolventTestUpper
public import SFLean.W.ENW020.ResolventFiniteTest
public import SFLean.W.ENW021.Continuity

@[expose] public section

noncomputable section
set_option autoImplicit false
open SFLean.Full.Entropy

namespace SFLean.Full.W.BHYP

theorem RelativeEntropyLowerSemicontinuityStatement_holds
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (a : HilbertBasis ℕ ℂ E) : RelativeEntropyLowerSemicontinuityStatement a := by
  have hres := resolvent_spectral a (ENW019.ResolventTestUpperStatement_holds a)
    (ENW020.ResolventFiniteTestStatement_holds a)
  exact relative_entropy_lower_semicontinuity a
    (relative_integral_identity a ENW018.ScalarRelativeIntegralStatement_holds hres)
    hres (relative_integrand_lower_limit a (ENW021.FiniteRankTestContinuityStatement_holds a))

/-- The existing finite channel and flagged approximation proofs discharge H-DPI. -/
theorem CommonMixtureDataProcessingStatement_holds :
    Contrib.BHYP.CommonMixtureDataProcessingStatement := by
  intro E _ _ _ a
  have hlift := flagged_lift a (ENW014.FlaggedTraceDistanceStatement_holds a)
    (ENW015.FlaggedSpectralLiftStatement_holds a)
    (ENW016.FlaggedRelativeIdentificationStatement_holds a)
  exact common_mixture a (fun n => finite_mixture _ (ENW013.RegularizedMixtureStatement_holds _))
    (ENW017.FlaggedMatrixStateStatement_holds a) (flagged_mixture_affine a)
    (flagged_relative_approximation a hlift (RelativeEntropyLowerSemicontinuityStatement_holds E a))

/-- The positive-simple limiting step also follows from existing proofs. -/
theorem CommonMixtureLimitStatement_holds
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (a : HilbertBasis ℕ ℂ E) : CommonMixtureLimitStatement a :=
  common_mixture_limit a (RelativeEntropyLowerSemicontinuityStatement_holds E a)

end SFLean.Full.W.BHYP
