module

public import SFLean.Full.Contrib.UFK.Instances

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace SFLean.Full.Contrib.UFK
open BHYP

/-- The periodic analytic input; endpoint-mass finiteness is already proved. -/
def PeriodicEnergyStatement : Prop :=
  ∀ (N : ℕ) (L : Operators.Length) (κ : Operators.Direction N → ℝ), Rates13 κ →
    ∀ G : Set (Periodic (Operators.Direction N) L), IsOpen G →
    ∀ V : Periodic (Operators.Direction N) L → ℝ, Measurable V →
    ∀ M : ℝ, 0 ≤ M → (∀ x, |V x| ≤ M) →
      KernelEnergyStatement (periodicLaw (Operators.Direction N) L)
        (periodicFormDomain (Operators.Direction N) L G)
        (scalarForm (periodicLaw (Operators.Direction N) L) κ V)
        (periodicKernel (Operators.Direction N) L κ G V) M

end SFLean.Full.Contrib.UFK
