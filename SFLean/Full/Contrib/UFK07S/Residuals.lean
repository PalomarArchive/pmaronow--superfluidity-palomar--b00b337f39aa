module

public import SFLean.Full.Contrib.UFK.PeriodicZeroLeaves

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.Contrib.UFK07S
open SFLean.Full.Contrib.BHYP

/-- Scalar mass convolution for the literal sum over all periodic endpoint lifts. -/
def PeriodicZeroMassConvolutionStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L)) (hG : IsOpen G)
    (s t : Defs.Paths.Duration) (x y : Periodic ι L),
    periodicMass ι L κ G (fun _ => 0) ⟨s.val+t.val, add_pos s.property t.property⟩ x y =
      ∫⁻ z, periodicMass ι L κ G (fun _ => 0) s x z *
        periodicMass ι L κ G (fun _ => 0) t z y ∂periodicLaw ι L

end SFLean.Full.Contrib.UFK07S
