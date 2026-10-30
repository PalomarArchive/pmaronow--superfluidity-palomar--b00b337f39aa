module

public import SFLean.Full.Contrib.AMM.OperatorLeaves

@[expose] public section

noncomputable section
set_option autoImplicit false
open SFLean.Full.Thermal.Sandwich

namespace SFLean.Full.Contrib.AMM18

def colorProjection (a : AMM.Application) :
    ColoredLabelled a.pathJob.geometry →L[ℂ] ColoredLabelled a.pathJob.geometry :=
  (AMM.colorInclusion a).toContinuousLinearMap.comp
    (AMM.colorInclusion a).toContinuousLinearMap.adjoint

/-- The native simultaneous-symmetry projection preserves the linked kinetic form domain. -/
def ColorProjectionDomainStatement : Prop :=
  ∀ a : AMM.Application, a.Valid →
    ∀ D : Fix2.SAND.SectorData (d := 3) a.pathJob.geometry,
    Fix2.SAND.PathDirichletLinked a.pathJob D.K →
    ∀ f ∈ formDomain (W.SDX035.finiteSumHamiltonian D.K),
      colorProjection a f ∈ formDomain (W.SDX035.finiteSumHamiltonian D.K)

/-- Polarized form commutation for that fixed native projection. -/
def ColorProjectionPairStatement : Prop :=
  ∀ a : AMM.Application, a.Valid →
    ∀ D : Fix2.SAND.SectorData (d := 3) a.pathJob.geometry,
    Fix2.SAND.PathDirichletLinked a.pathJob D.K →
    ∀ f ∈ formDomain (W.SDX035.finiteSumHamiltonian D.K),
    ∀ g ∈ formDomain (W.SDX035.finiteSumHamiltonian D.K),
      formPair (W.SDX035.finiteSumHamiltonian D.K) (colorProjection a f) g =
        formPair (W.SDX035.finiteSumHamiltonian D.K) f (colorProjection a g)

end SFLean.Full.Contrib.AMM18
