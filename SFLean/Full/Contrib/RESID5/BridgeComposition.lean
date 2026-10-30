module

public import SFLean.Full.Contrib.RESID412.Composition

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.Contrib.RESID5
open SFLean.Full.Thermal.Energy SFLean.Full.Defs.Paths
open SFLean.Full.Contrib.RESID321

/-- The killed transition semigroup on an open Euclidean region or an open
lattice-invariant region, with the native point law and endpoint lifts. -/
def KilledBridgeCompositionStatement : Prop :=
  ∀ g : Geometry,
    (match g with | .container U => IsOpen U | .torus _ => True) →
    ∀ R : Set Point, IsOpen R →
    (match g with
      | .container _ => True
      | .torus L => ∀ (k : Fin 3 → ℤ) (x : Point),
          (fun c => x c + L.val * (k c : ℝ)) ∈ R ↔ x ∈ R) →
    ∀ (s t : Duration) (x z : Point),
      (∫⁻ y, killedKernelMass g R s x y * killedKernelMass g R t z y ∂pointLaw g) =
        killedKernelMass g R (addDuration s t) x z

end SFLean.Full.Contrib.RESID5
