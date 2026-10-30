module

public import SFLean.W.RESID05.Weighted

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace SFLean.Full.Contrib.RESID318

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

/-- The remaining product-law regularity question for evaluation of scalar L2 series.
Each coefficient is measurable, and the series converges absolutely in scalar L2
on almost every parameter fibre. The conclusion concerns only its disagreement set. -/
def ScalarSeriesDisagreementMeasurabilityStatement : Prop :=
  ∀ (g : Geometry) (j : ℕ) (u : ℕ → Scalar g j)
    (c : ℕ → Config j → ℂ), (∀ k, Measurable (c k)) →
    (∀ᵐ Z ∂configLaw g j, Summable (fun k => ‖c k Z • u k‖)) →
    NullMeasurableSet
      {ZX : Config j × Config j |
        (∑' k, c k ZX.1 • u k) ZX.2 ≠ ∑' k, c k ZX.1 * u k ZX.2}
      ((configLaw g j).prod (configLaw g j))

/-- A jointly measurable representative of the normalized scalar column classes.
This formulation records equality on almost every fibre. -/
def NormalizedColumnMeasurabilityStatementV3 : Prop :=
  ∀ (p : Parameters) (d : ThermalData p.geometry), parametersValid p →
    SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d →
    SFLean.Full.Fix2.THM1.HalfKernelSquareRootStatementV2 p d →
    Summable (fun k => Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight k) *
      ‖(gibbs p d p.N (fun _ => 0)).vector k‖) →
    ∀ F : Config p.N → ℝ, Measurable F → symmetricReal p.N F →
    (range F).Finite → (∃ M : ℝ, ∀ X, |F X| ≤ M) →
    Integrable (fun X => Real.exp (2 * F X)) (equilibriumLaw p d) →
    ∀ hpos : 0 < tiltMoment p d F,
    ∃ K : Config p.N × Config p.N → ℂ,
      StronglyMeasurable K ∧
      ∀ᵐ Z ∂configLaw p.geometry p.N,
        (SFLean.Full.Contrib.RESID05.normalizedColumn p d F hpos Z).1
          =ᵐ[configLaw p.geometry p.N] fun X => K (Z, X)

end SFLean.Full.Contrib.RESID318
