module

public import SFLean.Full.Thermal.Spatial.Localization
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.AFD28
open SFLean.Full.Thermal.Energy

/-- A normalized positive kernel marginal determines its position measure.
The coordinate identification and all three configuration laws are explicit. -/
def KernelPositionMarginalStatement : Prop :=
  ∀ (g : Geometry) (J n k : ℕ)
    (e : Config n × Config k ≃ᵐ Config J),
    MeasurePreserving e ((configLaw g n).prod (configLaw g k)) (configLaw g J) →
    ∀ (σ : State g J) (ρ : State g n) (B : Config J → ℝ) (c w : ℝ),
    spectralStateValid σ → spectralStateValid ρ →
    Measurable B → (∃ M : ℝ, ∀ X, |B X| ≤ M) → 0 < c → 0 < w →
    (∀ᵐ X ∂configLaw g n, ∀ᵐ Y ∂configLaw g n,
      Integrable (fun Z => (c : ℂ) * (B (e (X, Z)) : ℂ) *
        stateKernel σ (e (X, Z)) (e (Y, Z)) * (B (e (Y, Z)) : ℂ))
        (configLaw g k) ∧
      stateKernel ρ X Y =
        (∫ Z, (c : ℂ) * (B (e (X, Z)) : ℂ) *
          stateKernel σ (e (X, Z)) (e (Y, Z)) * (B (e (Y, Z)) : ℂ)
          ∂configLaw g k) / (w : ℂ)) →
    ENNReal.ofReal w • positionLaw ρ =
      Measure.map (fun X => (e.symm X).1)
        ((positionLaw σ).withDensity (fun X => ENNReal.ofReal (c * B X ^ 2)))

end SFLean.Full.Contrib.AFD28
