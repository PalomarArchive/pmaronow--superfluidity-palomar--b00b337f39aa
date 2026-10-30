module

public import SFLean.W.RESID311.Windings

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.Contrib.RESID311
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich

/-- Only the compact smooth graph cores, with the fixed representative-law map. -/
def PeriodicSmoothCoreTransportStatement : Prop :=
  ∀ (a : CMM.Application) (ha : a.Valid) (L : Length)
    (hgeo : a.q.geometry = .torus L) (σ : Assignment a.q.N (a.nstar + 1)),
    Fix2.MAG.mapJet (W.RESID311.extendL2 a ha L hgeo σ) ''
      Fix2.SAND.sectorSmoothCore a.geometry (Fix2.SAND.pathCharts a) σ =
      BHYP.periodicSmoothJets (Direction a.q.N) L (allowed a L σ)

/-- Equality of the literal nonnegative masses, before conversion to complex kernels. -/
def PeriodicBridgeMassStatement : Prop :=
  ∀ (a : CMM.Application), a.Valid → ∀ (L : Length),
    a.q.geometry = .torus L → ∀ (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration),
    ∀ᵐ xy ∂(CMM08.sectorLaw a σ).prod (CMM08.sectorLaw a σ),
      mass a L σ t (project a.q.N L xy.1) (project a.q.N L xy.2) =
        a.sectorENN t.val σ xy.1 xy.2

/-- One Euclidean winding term: regroup Gaussian noise and the independent
one-particle bridges, preserving the constant gap and canonical survival. -/
def SingleLiftBridgeMassStatement : Prop :=
  ∀ (a : CMM.Application), a.Valid → ∀ (L : Length),
    a.q.geometry = .torus L → ∀ (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration)
    (X Y : Start a.q.N) (k : Sector a.q.N),
      W.RESID311.scalarLiftMass a L σ t X Y k = W.RESID311.liftedSectorMass a L σ t X Y k

end SFLean.Full.Contrib.RESID311
