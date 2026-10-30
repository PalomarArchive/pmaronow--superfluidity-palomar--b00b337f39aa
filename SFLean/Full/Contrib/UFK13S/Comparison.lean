module

public import SFLean.Full.Contrib.UFK.EuclideanFieldLeaves

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace SFLean.Full.Contrib.UFK13S

open BHYP HFKA05

/-- The reference family has its identity value at zero and is contractive.
These laws are supplied by the zero-energy premise in the continuity leaf. -/
def EuclideanFieldOperatorComparisonStatementV3 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (κ : ι → ℝ)
    (_hκ : ∀ i, 0 < κ i) (G : Set (Euclidean ι)) (_hG : IsOpen G)
    (V : Euclidean ι → ℝ) (_hV : Measurable V) (M : ℝ) (_hM : 0 ≤ M)
    (_hbound : ∀ x, |V x| ≤ M)
    (P₀ P : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ]
      Operators.physicalSpace (euclideanFormDomain ι G)),
    KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G)
      (euclideanKernel ι κ G (fun _ => 0)) P₀ →
    KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G)
      (euclideanKernel ι κ G V) P →
    P₀ 0 = 1 →
    (∀ t, 0 ≤ t → ∀ f, ‖P₀ t f‖ ≤ ‖f‖) →
    (∀ t, t ≤ 0 → P t = 1) →
    ∀ t, 0 ≤ t → ‖P t - P₀ t‖ ≤ Real.exp (M * t) - 1

end SFLean.Full.Contrib.UFK13S
