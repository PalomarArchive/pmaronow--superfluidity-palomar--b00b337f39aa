module

public import SFLean.Full.Fix2.OP.Paths

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.CDT

/-- The remaining Euclidean FK identification, restricted to the selected eigenvectors. -/
def ContainerEigenfunctionKernelStatement : Prop :=
  ∀ N, 0 < N → ∀ U a, IsOpen U → Bornology.IsBounded U → 0 < a →
    (containerAllowed N U a).Nonempty → ∀ t : ℝ, 0 < t → ∀ j : ℕ,
      ∀ᵐ X ∂ambientLaw N,
        (∫ Y, Fix2.OP.containerKernel N U a t X Y *
          scalar (spectralJets (containerFormDomain N U a) kinetic kineticPair j) Y
            ∂ambientLaw N) =
        (Real.exp (-t * (minmax scalar (containerFormDomain N U a) kinetic j).toReal) : ℂ) *
          scalar (spectralJets (containerFormDomain N U a) kinetic kineticPair j) X

end SFLean.Full.Contrib.CC01.CDT
