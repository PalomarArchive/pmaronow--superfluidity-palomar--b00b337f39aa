module

public import SFLean.Full.Contrib.RESID408.Selector

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace SFLean.Full.Contrib.RESID408S

open SFLean.Full.Thermal.Energy

/-- The remaining question is stability of selected evaluation under fibrewise
L2 limits of strongly measurable families with countable ranges. -/
def SelectedLimitEvaluationStatement : Prop :=
  ∀ (g : Geometry) (j : ℕ) (f : Config j → Scalar g j)
    (q : ℕ → Config j → Scalar g j),
    (∀ n, StronglyMeasurable (q n)) →
    (∀ n, (range (q n)).Countable) →
    (∀ᵐ Z ∂configLaw g j, Tendsto (fun n => q n Z) atTop (𝓝 (f Z))) →
    AEMeasurable (fun ZX : Config j × Config j => f ZX.1 ZX.2)
      ((configLaw g j).prod (configLaw g j))

/-- Joint measurability of the displayed series and equality of its sections
with the scalar L2 series. This keeps the original coefficient and convergence guards. -/
def SelectedSeriesRegularityStatementV3 : Prop :=
  ∀ (g : Geometry) (j : ℕ) (u : ℕ → Scalar g j)
    (c : ℕ → Config j → ℂ), (∀ k, Measurable (c k)) →
    (∀ᵐ Z ∂configLaw g j, Summable (fun k => ‖c k Z • u k‖)) →
    Measurable (fun ZX : Config j × Config j => ∑' k, c k ZX.1 * u k ZX.2) ∧
      ∀ᵐ Z ∂configLaw g j,
        (∑' k, c k Z • u k) =ᵐ[configLaw g j] fun X => ∑' k, c k Z * u k X

end SFLean.Full.Contrib.RESID408S
