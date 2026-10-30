module

public import SFLean.Full.Contrib.AFD26.Ensembles
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.RESID11

open SFLean.Full.Thermal.Energy SFLean.Full.W.THX006

/-- A bounded scalar coordinate marginal has the covariance of its weighted slices. -/
def WeightedMarginalCovarianceStatement : Prop :=
  ∀ (g : Geometry) (J n k : ℕ) (F : Config n × Config k → Config J),
    MeasurePreserving F ((configLaw g n).prod (configLaw g k)) (configLaw g J) →
    ∀ (σ : State g J) (ρ : State g n) (B : Config J → ℝ) (c w : ℝ),
    spectralStateValid σ → spectralStateValid ρ →
    Measurable B → (∀ X, |B X| ≤ 1) → 0 < c → 0 < w →
    ∀ v : ℕ × Config k → Scalar g n,
    MemLp v 2 (Measure.count.prod (configLaw g k)) →
    (∀ d, ∀ᵐ Z ∂configLaw g k, ∀ᵐ X ∂configLaw g n,
      v (d,Z) X = (Real.sqrt (c/w) : ℂ) * (B (F (X,Z)) : ℂ) *
        (Real.sqrt (σ.weight d) : ℂ) * (σ.vector d).1 (F (X,Z))) →
    (∀ᵐ X ∂configLaw g n, ∀ᵐ Y ∂configLaw g n,
      Integrable (fun Z => (c : ℂ) * (B (F (X,Z)) : ℂ) *
        stateKernel σ (F (X,Z)) (F (Y,Z)) * (B (F (Y,Z)) : ℂ))
        (configLaw g k) ∧
      stateKernel ρ X Y = (∫ Z, (c : ℂ) * (B (F (X,Z)) : ℂ) *
        stateKernel σ (F (X,Z)) (F (Y,Z)) * (B (F (Y,Z)) : ℂ)
        ∂configLaw g k) / (w : ℂ)) →
    ∀ u z : Scalar g n,
      inner ℂ u (covariance (Measure.count.prod (configLaw g k)) v z) =
        statePair ρ u z

end SFLean.Full.Contrib.RESID11
