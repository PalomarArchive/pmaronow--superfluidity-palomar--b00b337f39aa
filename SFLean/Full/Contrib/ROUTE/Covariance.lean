module

public import SFLean.Full.Contrib.ACAL44.Residuals

@[expose] public section

noncomputable section

open MeasureTheory

namespace SFLean.Full.Contrib.ROUTE

open SFLean.Full.Thermal.Energy

/-- Covariance identification using a named jointly measurable representative.
The identification with the scalar classes is required only on each fibre. -/
def CovarianceKernelStatementV3 : Prop :=
  ∀ (g : Geometry) (r : ℝ) (j : ℕ) (v : Config j → Jet g j),
    MemLp v 2 (configLaw g j) →
    ∀ K : Config j × Config j → ℂ,
    AEStronglyMeasurable K ((configLaw g j).prod (configLaw g j)) →
    (∀ᵐ Z ∂configLaw g j,
      (v Z).1 =ᵐ[configLaw g j] fun X => K (Z, X)) →
    ∀ τ : State g j, stateValid r Set.univ τ →
    (∀ u w : Scalar g j, statePair τ u w =
      ∫ Z, inner ℂ u (v Z).1 * inner ℂ (v Z).1 w ∂configLaw g j) →
    ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      Integrable (fun Z => K (Z, X) * star (K (Z, Y))) (configLaw g j) ∧
      stateKernel τ X Y = ∫ Z, K (Z, X) * star (K (Z, Y)) ∂configLaw g j

end SFLean.Full.Contrib.ROUTE
