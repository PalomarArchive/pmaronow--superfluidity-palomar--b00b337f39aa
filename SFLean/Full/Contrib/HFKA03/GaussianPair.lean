module

public import SFLean.Full.Contrib.HFKA.Nodes

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace SFLean.Full.Contrib.HFKA03

open SFLean.Full.Contrib.BHYP

/-- A Gaussian Schur estimate on the named Euclidean law, with L2 continuity. -/
def GaussianKernelPairStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (t : Defs.Paths.Duration)
    (k : Euclidean ι × Euclidean ι → ℂ), Measurable k →
    (∀ z, ‖k z‖ ≤ gaussianDensity ι (fun _ => 1) t z.1 z.2) →
    (∀ f g : EuclideanL2 ι,
      Integrable (kernelPair (euclideanLaw ι) (Function.curry k) f g)
        ((euclideanLaw ι).prod (euclideanLaw ι))) ∧
    Continuous (fun p : EuclideanL2 ι × EuclideanL2 ι =>
      ∫ z, kernelPair (euclideanLaw ι) (Function.curry k) p.1 p.2 z
        ∂((euclideanLaw ι).prod (euclideanLaw ι)))

end SFLean.Full.Contrib.HFKA03
