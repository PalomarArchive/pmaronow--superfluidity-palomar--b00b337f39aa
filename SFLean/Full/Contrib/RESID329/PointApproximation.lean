module

public import SFLean.Full.Contrib.RESID223.CoreApproximation

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace SFLean.Full.Contrib.RESID329

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

/-- Scalar regularization on three-dimensional Euclidean space, preserving
the original closed support and any prescribed lattice periodicity. -/
def PointSupportApproximationStatement : Prop :=
  ∀ (g : Geometry) (f : Point → ℝ),
    (∃ K : NNReal, LipschitzWith K f) →
    (∀ x, |f x| ≤ 1) → periodicReal g 1 (fun X => f (X 0)) →
    ∃ (a : ℕ → Point → ℝ) (K : NNReal),
      (∀ n, ContDiff ℝ ∞ (a n) ∧
        periodicReal g 1 (fun X => a n (X 0)) ∧
        tsupport (a n) ⊆ tsupport f ∧
        (∀ x, |a n x| ≤ 1) ∧ LipschitzWith K (a n)) ∧
      (∀ x, Tendsto (fun n => a n x) atTop (𝓝 (f x))) ∧
      ∀ᵐ x ∂euclideanLaw,
        Tendsto (fun n => fderiv ℝ (a n) x) atTop (𝓝 (fderiv ℝ f x))

end SFLean.Full.Contrib.RESID329
