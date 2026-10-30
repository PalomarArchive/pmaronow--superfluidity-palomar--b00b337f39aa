module

public import SFLean.Full.Contrib.CMM.Dict

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.Contrib.CMM08
open SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich

abbrev sectorLaw (a : CMM.Application) (σ : Assignment a.q.N (a.nstar + 1)) :=
  a.geometry.law.restrict (colorAllowed a.geometry σ)

def sectorDomain (a : CMM.Application) (σ : Assignment a.q.N (a.nstar + 1)) :
    Set (SectorJet (d := 3) a.geometry σ) :=
  closure (sectorSmoothCore a.geometry (pathCharts a) σ)

def sectorForm (a : CMM.Application) (σ : Assignment a.q.N (a.nstar + 1))
    (z : SectorJet (d := 3) a.geometry σ) : ℝ :=
  (∑ i, kineticCoefficient 3 σ i * ∑ c, ‖z (some (i, c))‖ ^ 2) +
    sectorGap a.geometry σ * ‖z none‖ ^ 2

def sectorKernel (a : CMM.Application) (σ : Assignment a.q.N (a.nstar + 1))
    (t : Defs.Paths.Duration) (X Y : Defs.Paths.Start a.q.N) : ℂ :=
  (a.sector t.val σ X Y : ℂ)

/-- The native scalar energy formulation, before any spectral identification. -/
def NativeSectorEnergyStatement (a : CMM.Application)
    (σ : Assignment a.q.N (a.nstar + 1)) : Prop :=
  BHYP.KernelEnergyStatement (sectorLaw a σ) (sectorDomain a σ)
    (sectorForm a σ) (sectorKernel a σ) |sectorGap a.geometry σ|

/-- Regroup Euclidean coordinates and transport the compact smooth graph core,
the constant gap potential, and the product of the one-particle bridge laws. -/
def EuclideanSectorEnergyTransportStatement : Prop :=
  BHYP.EuclideanFeynmanKacStatement → ∀ a : CMM.Application, a.Valid →
    ∀ U : Set Defs.Paths.R3, a.q.geometry = .container U →
      ∀ σ : Assignment a.q.N (a.nstar + 1), NativeSectorEnergyStatement a σ

/-- Pass through the flat quotient, including every winding lift, then transport
the compact smooth graph core back to the native representative law. -/
def PeriodicSectorEnergyTransportStatement : Prop :=
  BHYP.PeriodicFeynmanKacStatement → ∀ a : CMM.Application, a.Valid →
    ∀ L : Defs.Paths.Length, a.q.geometry = .torus L →
      ∀ σ : Assignment a.q.N (a.nstar + 1), NativeSectorEnergyStatement a σ

end SFLean.Full.Contrib.CMM08
