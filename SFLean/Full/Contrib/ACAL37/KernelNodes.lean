module

public import SFLean.Full.Contrib.ACAL.Quantum
public import SFLean.W.THX006.FormSpectralization

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.ACAL37

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

/-- Pointwise kernel reconstruction from the covariance pairing of a jet ensemble. -/
def CovarianceKernelStatement : Prop :=
  ∀ (Ω : Type) [_mΩ : MeasurableSpace Ω] (μ : Measure Ω), SigmaFinite μ →
    ∀ (g : Geometry) (j : ℕ) (r : ℝ) (v : Ω → Jet g j)
      (F : Ω → Config j → ℂ),
      MemLp v 2 μ → StronglyMeasurable (Function.uncurry F) →
      (∀ᵐ z ∂μ, (v z).1 =ᵐ[configLaw g j] F z) →
      ∀ ρ : State g j, stateValid r univ ρ →
      (∀ u w : Scalar g j, statePair ρ u w =
        ∫ z, inner ℂ u (v z).1 * inner ℂ (v z).1 w ∂μ) →
      ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
        Integrable (fun z => F z X * star (F z Y)) μ ∧
        stateKernel ρ X Y = ∫ z, F z X * star (F z Y) ∂μ

/-- The Gibbs square-root kernel as form-domain columns, with its weighted Parseval identity. -/
def HalfKernelSectionsStatement : Prop :=
  ∀ (g : Geometry) (j : ℕ) (r : ℝ) (γ : State g j),
    stateValid r univ γ → finiteKinetic γ →
    ∃ v : Config j → Jet g j,
      MemLp v 2 (configLaw g j) ∧
      (∀ᵐ Z ∂configLaw g j, v Z ∈ formDomain g r j univ true) ∧
      (∀ᵐ Z ∂configLaw g j, (v Z).1 =ᵐ[configLaw g j] fun X => halfKernel γ X Z) ∧
      ∀ f : Config j → ℝ, Measurable f → (∃ C : ℝ, ∀ Z, |f Z| ≤ C) →
        (∫ Z, f Z * ‖(v Z).1‖ ^ 2 ∂configLaw g j) = expect γ f

end SFLean.Full.Contrib.ACAL37
