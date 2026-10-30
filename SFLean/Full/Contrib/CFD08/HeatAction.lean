module

public import SFLean.Full.Contrib.CFD.Dict

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CFD08
open SFLean.Full.Contrib SFLean.Full.Contrib.CFD
open SFLean.Full.Thermal.Energy

/-- Native bounded-field heat evolution of one weak eigenvector. The kernel is
the prescribed bridge representative, with its permutation average. -/
def WeakFieldHeatActionStatement : Prop :=
  BHYP.FeynmanKacStatement → ContainerCoreStatement →
    ∀ q : SUPC.Job, parametersValid (energy q) →
    ∀ J, 0 < J → J ≤ (energy q).N →
    nonzeroSector (energy q).geometry (radius (energy q)) J →
    ∀ W, Thermal.Slab.boundedField (physical (energy q)).geometry W →
    ∀ (e : ℝ) (u : Jet (energy q).geometry J),
      weakEigenvector (energy q).geometry (radius (energy q)) J (fieldOnCell W) e u →
      ∀ᵐ X ∂configLaw (energy q).geometry J,
        (∫ Y, ((halfWeight (energy q) J W X Y).toReal : ℂ) * u.1 Y
          ∂configLaw (energy q).geometry J) =
        (Real.exp (-e / (2 * (energy q).T)) : ℂ) * u.1 X

end SFLean.Full.Contrib.CFD08
