module

public import SFLean.Full.Contrib.RESID406.Model
public import SFLean.Full.Contrib.RESID311.Transport

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.Contrib.RESID406
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.RESID313

/-- Change of the weighted quadratic form under Euclidean zero extension. -/
def EuclideanWeightedFormStatement : Prop :=
  ∀ (a : CMM.Application) (ha : a.Valid) (U : Set R3)
    (hgeo : a.q.geometry = .container U) (W : R3 → ℝ),
    Thermal.Slab.boundedField a.q.geometry W →
    ∀ (σ : Assignment a.q.N (a.nstar + 1)) (z : SectorJet (d := 3) a.geometry σ),
      BHYP.scalarForm (BHYP.euclideanLaw (Direction a.q.N)) (SFLean.Full.W.WSFK.flatRates σ)
        (euclideanPotential a W σ) (Fix2.MAG.mapJet (SFLean.Full.W.RESID310.extendL2 a ha U hgeo σ) z) =
      weightedSectorForm a W σ z

/-- Equality of the literal weighted Euclidean bridge kernel. -/
def EuclideanWeightedKernelStatement : Prop :=
  ∀ (a : CMM.Application), a.Valid → ∀ (U : Set R3),
    a.q.geometry = .container U → ∀ (W : R3 → ℝ),
    Thermal.Slab.boundedField a.q.geometry W →
    ∀ (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration) (X Y : Start a.q.N),
      BHYP.euclideanKernel (Direction a.q.N) (SFLean.Full.W.WSFK.flatRates σ)
        (SFLean.Full.W.RESID310.flatAllowed a σ) (euclideanPotential a W σ) t
        (SFLean.Full.W.RESID310.flatten a.q.N X) (SFLean.Full.W.RESID310.flatten a.q.N Y) =
      weightedSectorKernel a W σ t X Y

/-- Change of the weighted quadratic form under periodic representative transport. -/
def PeriodicWeightedFormStatement : Prop :=
  ∀ (a : CMM.Application) (ha : a.Valid) (L : Length)
    (hgeo : a.q.geometry = .torus L) (W : R3 → ℝ),
    Thermal.Slab.boundedField a.q.geometry W →
    ∀ (σ : Assignment a.q.N (a.nstar + 1)) (z : SectorJet (d := 3) a.geometry σ),
      BHYP.scalarForm (BHYP.periodicLaw (Direction a.q.N) L) (RESID311.rates σ)
        (periodicPotential a W L σ) (Fix2.MAG.mapJet (SFLean.Full.W.RESID311.extendL2 a ha L hgeo σ) z) =
      weightedSectorForm a W σ z

/-- Equality of periodic weighted kernels on the actual product sector law. -/
def PeriodicWeightedKernelStatement : Prop :=
  ∀ (a : CMM.Application), a.Valid → ∀ (L : Length),
    a.q.geometry = .torus L → ∀ (W : R3 → ℝ),
    Thermal.Slab.boundedField a.q.geometry W →
    ∀ (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration),
    ∀ᵐ xy ∂(CMM08.sectorLaw a σ).prod (CMM08.sectorLaw a σ),
      BHYP.periodicKernel (Direction a.q.N) L (RESID311.rates σ)
        (RESID311.allowed a L σ) (periodicPotential a W L σ) t
        (RESID311.project a.q.N L xy.1) (RESID311.project a.q.N L xy.2) =
      weightedSectorKernel a W σ t xy.1 xy.2

end SFLean.Full.Contrib.RESID406
