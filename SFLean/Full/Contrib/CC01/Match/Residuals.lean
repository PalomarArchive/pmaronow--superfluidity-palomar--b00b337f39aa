module

public import SFLean.W.CC01.Match.Coordinates
public import SFLean.Full.Contrib.CC01.Stiffness.Residuals

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal Classical

namespace SFLean.Full.Contrib.CC01.Match
open SFLean.Full.Torus SFLean.Full.Fix2.LTOR SFLean.Full.Defs.Paths
open SFLean.Full.W.CC01.Match

/-- The remaining calculation is a finite matching sum in retained coordinates. -/
def CoordinateMatchingStatement : Prop :=
  ∀ c, PreparedV2 c → ∀ p, ScaledInput c p → ∀ A : SurgeryAdapter p,
    EncodingAgreementV2 c p A → ∀ E, attained p E →
      (matchingRaw p E).map (physicalReadout p A E) =
        ∑ τ : A.seed.I (A.expEquiv E) ≃ A.seed.J (A.expEquiv E),
          ((A.seed.fiber (A.expEquiv E)).M τ).map (fun ω =>
            fiberReadout A.seed (A.pathEquiv (ContinuousMap.const Time 0))
              (A.expEquiv E) ⟨τ, ω⟩)

/-- The disintegration needed to transport an almost-everywhere encoding is explicit. -/
def MatchingRawIdentificationStatementV3 : Prop :=
  SlabLawStatement → SFLean.Full.Contrib.CC01.Stiffness.MatchingRawIdentificationStatement

end SFLean.Full.Contrib.CC01.Match
