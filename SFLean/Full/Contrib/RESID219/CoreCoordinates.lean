module

public import SFLean.Full.Contrib.RESID219.Coordinates
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.Contrib.RESID219
open SFLean.Full.Thermal.Energy

/-- A continuous coordinate map, checked only on compact smooth core jets.
The coefficient space and its norm are the usual square-summable sequences. -/
def CoreProductCoordinatesStatement : Prop :=
  ∀ U : Set Point, geometryValid (.container U) →
    ∀ a : ℕ → ℝ,
      (∀ k, minmaxOn (formDomain (.container U) (-1) 1 univ false) kinetic k =
        (a k : EReal)) →
    ∀ j : ℕ, 2 ≤ j →
      ∃ C : Scalar (.container U) j →L[ℂ] lp (fun _ : ProductIndex j => ℂ) 2,
        ∀ u ∈ smoothCore (.container U) (-1) j univ false,
          ‖C u.1‖ = ‖u.1‖ ∧
          ∀ S : Finset (ProductIndex j),
            ∑ m ∈ S, productEnergy a m * ‖C u.1 m‖ ^ 2 ≤ kinetic u

end SFLean.Full.Contrib.RESID219
