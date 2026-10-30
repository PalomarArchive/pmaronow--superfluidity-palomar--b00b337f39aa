module

public import SFLean.Full.Contrib.FRONT07S.Representatives

@[expose] public section

noncomputable section

open MeasureTheory

namespace SFLean.Full.Contrib.FRONT201S

open SFLean.Full.Thermal.Energy

/-- Universal product regularity of the fixed evaluation on its L2 argument. -/
def UniversalEvaluationMeasurabilityStatement : Prop :=
  ∀ (g : Geometry) (j : ℕ),
    letI : MeasurableSpace (Scalar g j) := borel _
    ∀ ν : Measure (Scalar g j), SFinite ν →
      AEMeasurable (fun p : Scalar g j × Config j => p.1 p.2)
        (ν.prod (configLaw g j))

/-- A uniform Borel representative gives product equality for every fast series. -/
def FastSeriesDisagreementStatementV3 : Prop :=
  ∀ (g : Geometry) (j : ℕ),
    ∃ R : Scalar g j × Config j → ℂ,
      @Measurable _ _ ((borel (Scalar g j)).prod inferInstance) _ R ∧
      (∀ u : Scalar g j, u =ᵐ[configLaw g j] fun X => R (u, X)) ∧
      ∀ a : ℕ → Config j → Scalar g j,
        (∀ n, StronglyMeasurable (a n) ∧ (Set.range (a n)).Countable) →
        (∀ n Z, ‖a (n + 1) Z‖ ≤ 2 * (1 / 2 : ℝ) ^ n) →
        (fun p : Config j × Config j => R ((∑' n, a n p.1), p.2))
          =ᵐ[(configLaw g j).prod (configLaw g j)]
            fun p => ∑' n, a n p.1 p.2

end SFLean.Full.Contrib.FRONT201S
