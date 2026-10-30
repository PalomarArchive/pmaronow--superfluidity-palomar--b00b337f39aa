module

public import SFLean.Full.Contrib.RESID415S.Maximum

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.Contrib.RESID415S
open SFLean.Full.Thermal.Energy

/-- Modulus contraction for the native closed labelled Dirichlet domain.
Only the kinetic energy and the graph domain occur here. -/
def NativeModulusStatement : Prop :=
  ∀ g : Geometry, geometryValid g → ∀ (r : ℝ) (j : ℕ), 0 < r → 0 < j →
    ∀ u : Jet g j, u ∈ formDomain g r j univ false →
      ∃ m ∈ formDomain g r j univ false,
        (∀ᵐ X ∂configLaw g j, m.1 X = (‖u.1 X‖ : ℂ)) ∧ kinetic m ≤ kinetic u

end SFLean.Full.Contrib.RESID415S
