module

public import SFLean.W.UFK03S.WienerEndpoints

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.Contrib.UFK03S

open BHYP
open SFLean.Full.W.UFK03S

/-- Endpoint disintegration of the literal bridge pairing against the named Wiener law. -/
def EuclideanZeroWienerPairingStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (G : Set (Euclidean ι)) (_hG : IsOpen G) (_hb : Bornology.IsBounded G)
    (t : ℝ) (ht : 0 < t)
    (f g : Operators.physicalSpace (euclideanFormDomain ι G)),
    Integrable (kernelPair (euclideanLaw ι)
      (euclideanKernel ι (fun _ => 1) G (fun _ => 0) ⟨t, ht⟩) f g)
        ((euclideanLaw ι).prod (euclideanLaw ι)) →
    (∫ z, kernelPair (euclideanLaw ι)
      (euclideanKernel ι (fun _ => 1) G (fun _ => 0) ⟨t, ht⟩) f g z
        ∂((euclideanLaw ι).prod (euclideanLaw ι))) =
      inner ℂ (pullStart (g : EuclideanL2 ι))
        (survivalMultiplier G _hG t (pullEnd t (f : EuclideanL2 ι)))

end SFLean.Full.Contrib.UFK03S
