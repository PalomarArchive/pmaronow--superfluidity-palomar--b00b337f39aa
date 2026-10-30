module

public import SFLean.Full.Contrib.AFD.Penalty
public import SFLean.Full.Contrib.ACAL.Close

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.DEDUP
open SFLean.Full.Thermal.Energy

/-- The one entropy coefficient used for marginal reconstruction suffices uniformly. -/
def ColorMarginalDomainsStatement : Prop :=
  AFD.KineticEntropyStatement →
    ∀ p, SFLean.Full.Fix2.THM1.ColorMarginalDomainStatementV2 p

/-- Integrability of the concrete observables on either valid geometry. -/
def SpatialObservablesStatement : Prop :=
  AFD.KineticEntropyStatement →
    ∀ p, SFLean.Full.Fix2.THM1.SpatialObservablesStatementV2 p

end SFLean.Full.Contrib.DEDUP
