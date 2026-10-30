module

public import SFLean.Full.Contrib.UFK.PeriodicFieldLeaves

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.UFK17

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA05

/-- The integral form of a positive-time periodic bridge kernel is bounded on
the closed scalar carrier. This is the analytic operator-construction step;
it does not assert a semigroup law or an energy characterization. -/
def PeriodicFieldKernelFormStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G)
    (V : Periodic ι L → ℝ) (hV : Measurable V)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, |V x| ≤ M),
    ∀ t (ht : 0 < t),
      ∃ B : Operators.physicalSpace (periodicFormDomain ι L G) →L⋆[ℂ]
          Operators.physicalSpace (periodicFormDomain ι L G) →L[ℂ] ℂ,
        (∀ f g : Operators.physicalSpace (periodicFormDomain ι L G),
          Integrable
            (kernelPair (periodicLaw ι L)
              (periodicKernel ι L κ G V ⟨t, ht⟩) f g)
            ((periodicLaw ι L).prod (periodicLaw ι L))) ∧
        (∀ f g : Operators.physicalSpace (periodicFormDomain ι L G),
          B f g = star (∫ z,
            kernelPair (periodicLaw ι L)
              (periodicKernel ι L κ G V ⟨t, ht⟩) f g z
            ∂(periodicLaw ι L).prod (periodicLaw ι L)))

end SFLean.Full.Contrib.UFK17
