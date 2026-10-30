module

public import SFLean.Full.Contrib.HFKA03.GaussianPair

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.UFK15

open SFLean.Full.Contrib.BHYP

/-- The endpoint Schur estimate for Gaussian-dominated kernels on Euclidean
space. This is the L2 contraction estimate for the free heat kernel, including
its stability under measurable kernel domination. -/
def EuclideanGaussianSchurStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (κ : ι → ℝ)
    (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration)
    (k : Euclidean ι × Euclidean ι → ℂ), Measurable k →
    (∀ z, ‖k z‖ ≤ gaussianDensity ι κ t z.1 z.2) →
    ∀ (f g : EuclideanL2 ι),
      Integrable (kernelPair (euclideanLaw ι) (Function.curry k) f g)
        ((euclideanLaw ι).prod (euclideanLaw ι)) →
      ‖∫ z, kernelPair (euclideanLaw ι) (Function.curry k) f g z
        ∂((euclideanLaw ι).prod (euclideanLaw ι))‖ ≤ ‖f‖ * ‖g‖

end SFLean.Full.Contrib.UFK15
