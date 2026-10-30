module

public import SFLean.Full.Contrib.AFD.Dict

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.AFD08
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD
open SFLean.Full.Thermal.Energy

/-- Heat evolution of a single native weak eigenvector, expressed using the
prescribed bridge kernel. This requires the native form and scalar FK dictionary. -/
def WeakFieldHeatActionStatement : Prop :=
  SUPT.ScalarFKStatement → ∀ q : SUPT.Job, parametersValid (energy q) →
    ∀ J, 0 < J → J ≤ q.N →
    nonzeroSector (energy q).geometry (radius (energy q)) J →
    ∀ W, Thermal.Slab.boundedField (SUPT.native q).geometry W →
    ∀ (e : ℝ) (u : Jet (energy q).geometry J),
      weakEigenvector (energy q).geometry (radius (energy q)) J (fieldOnCell W) e u →
      ∀ᵐ X ∂configLaw (energy q).geometry J,
        (∫ Y, ((halfWeight q J W X Y).toReal : ℂ) * u.1 Y
          ∂configLaw (energy q).geometry J) =
        (Real.exp (-e / (2 * q.T.val)) : ℂ) * u.1 X

end SFLean.Full.Contrib.AFD08
