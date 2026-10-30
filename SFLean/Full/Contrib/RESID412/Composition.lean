module

public import SFLean.Full.Contrib.RESID321.Bridge
public import SFLean.Full.Defs.Paths.BridgeNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.RESID412
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID321
open SFLean.Full.Contrib.ACAL17 SFLean.Full.Defs.Paths

/-- Composition of Euclidean killed bridges at two arbitrary positive times. -/
def EuclideanBridgeCompositionStatement : Prop :=
  ∀ R : Set Point, IsOpen R → ∀ (s t : Duration) (x z : Point),
    (∫⁻ y, killedPointMass R s x y * killedPointMass R t z y ∂euclideanLaw) =
      killedPointMass R (addDuration s t) x z

/-- Composition of the periodized killed bridge on an open lattice-invariant region. -/
def PeriodicBridgeCompositionStatement : Prop :=
  ∀ (L : OAI.HardSphere.Length) (R : Set Point), IsOpen R →
    (∀ (k : Fin 3 → ℤ) (x : Point),
      (fun c => x c + L.val * (k c : ℝ)) ∈ R ↔ x ∈ R) →
    ∀ (s t : Duration) (x z : Point),
    (∫⁻ y, killedKernelMass (.torus L) R s x y *
      killedKernelMass (.torus L) R t z y ∂pointLaw (.torus L)) =
      killedKernelMass (.torus L) R (addDuration s t) x z

end SFLean.Full.Contrib.RESID412
