module

public import SFLean.Full.NCRI.LocalNodes

@[expose] public section

open MeasureTheory

namespace SFLean.Full.Contrib.CC01.Source
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

/-- The physical mixture identity needed to transfer the proved coordinate law. -/
def MarkedMatchingMixtureStatement : Prop :=
  ∀ p : Parameters, standing p →
    (configuration p.Ω p.N (side p) (r p)).Nonempty →
      markedSlab p = (exposedLaw p).bind (conditionalKernel p)

end SFLean.Full.Contrib.CC01.Source
