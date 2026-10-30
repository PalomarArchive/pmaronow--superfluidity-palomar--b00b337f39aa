module

public import SFLean.Full.Contrib.UFK.PeriodicFieldLeaves

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.UFK18S

open BHYP

/-- Density in L2 of compact smooth tests inside the open periodic domain. -/
def PeriodicSupportedCarrierStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
    (G : Set (Periodic ι L)), IsOpen G → ∀ f : PeriodicL2 ι L,
    (∀ᵐ x ∂periodicLaw ι L, x ∉ G → f x = 0) →
      f ∈ Operators.physicalSpace (periodicFormDomain ι L G)

/-- Scalar Chapman--Kolmogorov identity for the literal weighted lift sum. -/
def PeriodicFieldKernelConvolutionStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
    (κ : ι → ℝ) (_hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (_hG : IsOpen G)
    (V : Periodic ι L → ℝ) (_hV : Measurable V)
    (M : ℝ) (_hM : 0 ≤ M) (_hbound : ∀ x, |V x| ≤ M)
    (s t : Defs.Paths.Duration),
    (∀ x z, Integrable (fun y => periodicKernel ι L κ G V s x y *
      periodicKernel ι L κ G V t y z) (periodicLaw ι L)) →
    (fun p : Periodic ι L × Periodic ι L =>
      ∫ y, periodicKernel ι L κ G V s p.1 y * periodicKernel ι L κ G V t y p.2
        ∂periodicLaw ι L) =ᵐ[(periodicLaw ι L).prod (periodicLaw ι L)]
      (fun p => periodicKernel ι L κ G V (Defs.Paths.addDuration s t) p.1 p.2)

end SFLean.Full.Contrib.UFK18S
