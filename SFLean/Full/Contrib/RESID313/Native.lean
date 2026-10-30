module

public import SFLean.Full.Contrib.CMM08.Energy
public import SFLean.Full.Contrib.CMM24.NativeHeat

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.Contrib.RESID313
open SFLean.Full.Contrib.CMM SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths (R3 Start)

def energyBound (a : Application) : ℝ :=
  (∑ σ : Assignment a.q.N (a.nstar + 1), |sectorGap a.geometry σ|) + a.q.N

def weightedSectorForm (a : Application) (W : R3 → ℝ)
    (σ : Assignment a.q.N (a.nstar + 1)) (z : SectorJet (d := 3) a.geometry σ) : ℝ :=
  CMM08.sectorForm a σ z -
    ∫ X, (∑ i, W (X i)) * ‖z none X‖^2 ∂CMM24.sectorLaw a σ

def weightedSectorKernel (a : Application) (W : R3 → ℝ)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Defs.Paths.Duration)
    (X Y : Start a.q.N) : ℂ :=
  ((mixedFieldKernel a W t.val σ X Y).toReal : ℂ)

/-- Weighted scalar FK in the native sector coordinates, before spectral or
simultaneous permutation restriction. The bound is common to all finite sectors. -/
def WeightedSectorEnergyTransportStatement : Prop :=
  BHYP.FeynmanKacStatement → ∀ a : Application, a.Valid →
    ∀ W : R3 → ℝ, Thermal.Slab.boundedField a.q.geometry W →
    ∀ σ : Assignment a.q.N (a.nstar + 1),
      BHYP.KernelEnergyStatement (CMM24.sectorLaw a σ) (CMM08.sectorDomain a σ)
        (weightedSectorForm a W σ) (weightedSectorKernel a W σ) (energyBound a)

/-- Reindexing positions and colors in the labelled weighted path kernel. -/
def WeightedKernelCovarianceStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ W : R3 → ℝ,
    Thermal.Slab.boundedField a.q.geometry W →
    ∀ t : ℝ, 0 < t → ∀ (π : Equiv.Perm (Fin a.q.N))
      (σ : Assignment a.q.N (a.nstar + 1)) (X Y : Start a.q.N),
      mixedFieldKernel a W t (fun i => σ (π i))
        (fun i => X (π i)) (fun i => Y (π i)) = mixedFieldKernel a W t σ X Y

def sectorValue (a : Application) (W : R3 → ℝ)
    (D : Fix2.SAND.SectorData (d := 3) a.geometry)
    (σ : Assignment a.q.N (a.nstar + 1)) (f : SectorSpace a.geometry σ) : ℝ :=
  formValue (D.K σ) f - ∫ X, (∑ i, W (X i)) * ‖f X‖^2 ∂CMM24.sectorLaw a σ

end SFLean.Full.Contrib.RESID313
