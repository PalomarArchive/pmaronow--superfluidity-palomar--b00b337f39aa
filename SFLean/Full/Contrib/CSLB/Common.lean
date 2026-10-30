module

public import SFLean.Full.Contrib.CSLB.Leaves
public import SFLean.W.SLW028.BridgeFacts

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.CSLB

/-- Tonelli and convolution identify either endpoint of the same weighted segment. -/
def EndpointIntegrationStatement : Prop :=
  ∀ (E P : Type) [MeasurableSpace E] [MeasurableSpace P]
    (μ : Measure E) [SFinite μ] (ev : Bool → P → E)
    (b : E → E → Measure P) (k s : E → E → ℝ≥0∞) (d : E → ℝ≥0∞),
    (∀ i, Measurable (ev i)) →
    Measurable (Function.uncurry b) →
    Measurable (Function.uncurry k) → Measurable (Function.uncurry s) → Measurable d →
    (∀ X Y, ∀ᵐ x ∂b X Y, ev false x = X ∧ ev true x = Y) →
    (∀ X Y, b X Y univ = k X Y) →
    (∀ X Y, k X Y = k Y X) → (∀ X Y, s X Y = s Y X) →
    (∀ X, (∫⁻ Y, k X Y * s Y X ∂μ) = d X) →
    ∀ i, (segment μ b s).map (ev i) = μ.withDensity d

/-- Finite permutation averaging commutes with labelled convolution. -/
def PermutationConvolutionStatement : Prop :=
  ∀ (E : Type) [MeasurableSpace E] (μ : Measure E) (I : Type) [Fintype I]
    (ρ : I → E → E) (c : ℝ≥0∞) (k l m : E → E → ℝ≥0∞),
    Measurable (Function.uncurry k) → Measurable (Function.uncurry l) →
    (∀ X Z, (∫⁻ Y, k X Y * l Y Z ∂μ) = m X Z) →
    ∀ X Z, (∫⁻ Y, k X Y * (c * ∑ i, l Y (ρ i Z)) ∂μ) = c * ∑ i, m X (ρ i Z)

end SFLean.Full.Contrib.CSLB
