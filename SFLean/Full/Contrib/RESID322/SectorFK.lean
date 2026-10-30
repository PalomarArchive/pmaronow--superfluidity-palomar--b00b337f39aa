module

public import SFLean.Full.Contrib.RESID21.NativeHeat

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ENNReal

namespace SFLean.Full.Contrib.RESID322

open SFLean.Full.Contrib.AMM SFLean.Full.Contrib.AMM24
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths (R3 Start)

def sectorPotential (a : Application) (W : R3 → ℝ) (X : Start a.q.N) : ℝ :=
  ∑ i, W (X i)

def SectorFieldFormula (a : Application) (W : R3 → ℝ)
    (σ : Assignment a.q.N (a.nstar + 1))
    (F : SectorSpace a.pathJob.geometry σ →L[ℂ] SectorSpace a.pathJob.geometry σ) :
    Prop :=
  ∀ f, ∀ᵐ X ∂sectorLaw a σ,
    F f X = (sectorPotential a W X : ℂ) * f X

/-- Scalar bounded-field FK transported to the native labelled sector law. -/
def NativeSectorFieldFKStatement : Prop :=
  SFLean.Full.Contrib.SUPT.ScalarFKStatement →
    ∀ a : Application, a.Valid → ∀ W : R3 → ℝ,
    SFLean.Full.Thermal.Slab.boundedField
      (SFLean.Full.Contrib.SUPT.native a.q).geometry W →
    ∀ D : SFLean.Full.Fix2.SAND.SectorData (d := 3) a.pathJob.geometry,
    SFLean.Full.Fix2.SAND.PathDirichletLinked a.pathJob D.K →
    ∀ σ (F : SectorSpace a.pathJob.geometry σ →L[ℂ]
      SectorSpace a.pathJob.geometry σ), SectorFieldFormula a W σ F →
    ∀ H : Hamiltonian (SectorSpace a.pathJob.geometry σ) (D.index σ),
    HeatRegular H → formDomain H = formDomain (D.K σ) →
    (∀ f ∈ formDomain (D.K σ), ∀ g ∈ formDomain (D.K σ),
      formPair H f g = formPair (D.K σ) f g - inner ℂ f (F g)) →
    ∀ u : ℝ, 0 < u →
      RealKernelRepresents (sectorLaw a σ) (heat H u)
        (fun X Y => (mixedFieldKernel a W u σ X Y).toReal)

end SFLean.Full.Contrib.RESID322
