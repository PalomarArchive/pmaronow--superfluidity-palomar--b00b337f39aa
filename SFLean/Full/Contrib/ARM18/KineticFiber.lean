module

public import SFLean.Full.Contrib.ARM.Insertion

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.Contrib.ARM18

open SFLean.Full.Thermal.Energy

def orbitalFiberEnergy {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (X : Config j) : ℝ :=
  ∑ p : Direction (j+1), ∫ y,
    ‖derivative (j+1) (fun Y => (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ))
      p (Fin.cons y X)‖^2 ∂pointLaw g

def pointKinetic {g : Geometry} {j : ℕ} (u : Jet g j) (X : Config j) : ℝ :=
  ∑ p : Direction j, ‖u.2 p X‖^2

def fiberKinetic {g : Geometry} {j : ℕ} (v : Jet g (j+1)) (X : Config j) : ℝ :=
  ∑ p : Direction (j+1), ∫ y, ‖v.2 p (Fin.cons y X)‖^2 ∂pointLaw g

/-- The integrated weak product rule for the normalized real insertion multiplier. -/
def KineticFiberIdentityStatement : Prop :=
  ∀ L : OAI.HardSphere.Length, geometryValid (.torus L) →
  ∀ r w j (u : Jet (.torus L) j) (v : Jet (.torus L) (j+1)),
    0 < r → orbitalValid (.torus L) w →
    u ∈ formDomain (.torus L) r j univ false →
    v ∈ formDomain (.torus L) r (j+1) univ false →
    insertionRelation r w u v →
    (∀ᵐ X ∂configLaw (.torus L) j,
      u.1 X ≠ 0 → 3/4 ≤ fiberMass (.torus L) r w X) →
    (∀ᵐ X ∂configLaw (.torus L) j, u.1 X ≠ 0 →
      (∀ᵐ y ∂pointLaw (.torus L), DifferentiableAt ℝ
        (fun Y : Config (j+1) =>
          (normalizedOrbital (.torus L) r w (Fin.tail Y) (Y 0) : ℂ)) (Fin.cons y X)) ∧
      (∀ p : Direction (j+1), Integrable (fun y =>
        ‖derivative (j+1) (fun Y =>
          (normalizedOrbital (.torus L) r w (Fin.tail Y) (Y 0) : ℂ))
          p (Fin.cons y X)‖^2) (pointLaw (.torus L)))) →
    ∀ᵐ X ∂configLaw (.torus L) j,
      fiberKinetic v X = pointKinetic u X +
        ‖u.1 X‖^2 * orbitalFiberEnergy (.torus L) r w X

end SFLean.Full.Contrib.ARM18
