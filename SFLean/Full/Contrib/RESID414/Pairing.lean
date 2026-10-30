module

public import SFLean.Full.Contrib.RESID4.Native
public import SFLean.W.RESID322.Fields

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal

namespace SFLean.Full.Contrib.RESID414

open SFLean.Full.Contrib.AMM SFLean.Full.Contrib.AMM24
open SFLean.Full.Contrib.RESID322
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths (R3 Start)

/-- The remaining scalar FK dictionary, stated as an equality of two-particle
integral pairings. The kernel's integrability and row action are not assumed. -/
def SectorPairingStatement : Prop :=
  SFLean.Full.Contrib.SUPT.ScalarFKStatement →
    ∀ a : Application, a.Valid → ∀ W : R3 → ℝ,
    ∀ hW : SFLean.Full.Thermal.Slab.boundedField
      (SFLean.Full.Contrib.SUPT.native a.q).geometry W,
    ∀ D : SFLean.Full.Fix2.SAND.SectorData (d := 3) a.pathJob.geometry,
    SFLean.Full.Fix2.SAND.PathDirichletLinked a.pathJob D.K →
    ∀ σ,
    ∀ H : Hamiltonian (SectorSpace a.pathJob.geometry σ) (D.index σ),
    HeatRegular H → formDomain H = formDomain (D.K σ) →
    (∀ f ∈ formDomain (D.K σ), ∀ g ∈ formDomain (D.K σ),
      formPair H f g = formPair (D.K σ) f g -
        inner ℂ f (SFLean.Full.W.RESID322.sectorMultiplier a W hW σ g)) →
    ∀ u : ℝ, 0 < u → ∀ f g : SectorSpace a.pathJob.geometry σ,
      inner ℂ g (heat H u f) =
        ∫ z : Start a.q.N × Start a.q.N,
          star (g z.1) * ((mixedFieldKernel a W u σ z.1 z.2).toReal : ℂ) * f z.2
          ∂(sectorLaw a σ).prod (sectorLaw a σ)

end SFLean.Full.Contrib.RESID414
