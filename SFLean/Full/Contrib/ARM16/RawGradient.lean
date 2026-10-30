module

public import SFLean.Full.Contrib.ARM.Insertion

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.Contrib.ARM16

open SFLean.Full.Thermal.Energy

/-- The unnormalized finite-minimum estimate, before division by fiber mass. -/
def RawGradientEstimateStatement : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧
    ∀ L : OAI.HardSphere.Length, geometryValid (.torus L) → ∀ r w,
      0 < r → orbitalValid (.torus L) w → ∀ (j : ℕ) (k : ℝ),
      ∀ᵐ X ∂configLaw (.torus L) j, localOccupancy (.torus L) r w X ≤ k →
        (∀ p : Direction (j+1), Integrable (fun y =>
          (fderiv ℝ (fun Y : Config (j+1) =>
            rawOrbital (.torus L) r w (Fin.tail Y) (Y 0))
            (Fin.cons y X) (Pi.single p.1 (Pi.single p.2 1)))^2) (pointLaw (.torus L))) ∧
        ∑ p : Direction (j+1), ∫ y,
          (fderiv ℝ (fun Y : Config (j+1) =>
            rawOrbital (.torus L) r w (Fin.tail Y) (Y 0))
            (Fin.cons y X) (Pi.single p.1 (Pi.single p.2 1)))^2
          ∂pointLaw (.torus L) ≤ A*(w.cost+w.bound*k*r)

end SFLean.Full.Contrib.ARM16
