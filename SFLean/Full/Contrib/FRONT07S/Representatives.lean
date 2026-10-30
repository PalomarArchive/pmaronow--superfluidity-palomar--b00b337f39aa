module

public import SFLean.Full.Contrib.RESID408.Selector

@[expose] public section

noncomputable section

open MeasureTheory

namespace SFLean.Full.Contrib.FRONT07S

open SFLean.Full.Thermal.Energy

/-- The scalar telescoping expression associated with a family of L2 approximations. -/
def telescopingKernel {g : Geometry} {j : ℕ}
    (u : ℕ → Config j → Scalar g j) (p : Config j × Config j) : ℂ :=
  u 0 p.1 p.2 + ∑' n, (u (n + 1) p.1 p.2 - u n p.1 p.2)

/-- A remaining selector obligation, restricted to fast countable-range series. -/
def FastSeriesDisagreementStatement : Prop :=
  ∀ (g : Geometry) (j : ℕ) (a : ℕ → Config j → Scalar g j),
    (∀ n, StronglyMeasurable (a n) ∧ (Set.range (a n)).Countable) →
    (∀ n Z, ‖a (n + 1) Z‖ ≤ 2 * (1 / 2 : ℝ) ^ n) →
    NullMeasurableSet
      {p : Config j × Config j |
        (∑' n, a n p.1) p.2 ≠ ∑' n, a n p.1 p.2}
      ((configLaw g j).prod (configLaw g j))

/-- A representative-based formulation retaining all the original input binders. -/
def SelectedEvaluationStatementV3 : Prop :=
  ∀ (g : Geometry) (j : ℕ) (f : Config j → Scalar g j),
    AEStronglyMeasurable f (configLaw g j) →
    ∃ K : Config j × Config j → ℂ, Measurable K ∧
      ∀ᵐ Z ∂configLaw g j, f Z =ᵐ[configLaw g j] fun X => K (Z, X)

end SFLean.Full.Contrib.FRONT07S
