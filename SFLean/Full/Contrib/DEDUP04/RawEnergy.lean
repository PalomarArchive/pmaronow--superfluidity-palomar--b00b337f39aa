module

public import SFLean.Full.Contrib.DEDUP.Insertion

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.Contrib.DEDUP04
open SFLean.Full.Thermal.Energy

def rawInsertion (g : Geometry) (r : ℝ) (w : Orbital) (j : ℕ)
    (Y : Config (j+1)) : ℝ :=
  rawOrbital g r w (Fin.tail Y) (Y 0)

def rawCoordinate (g : Geometry) (r : ℝ) (w : Orbital) (j : ℕ)
    (p : Direction (j+1)) (Y : Config (j+1)) : ℝ :=
  fderiv ℝ (rawInsertion g r w j) Y (Pi.single p.1 (Pi.single p.2 1))

/-- The unnormalized minimum cutoff: regularity and the localized kinetic estimate.
There is no normalization, mass premise, or smallness premise in this statement. -/
def RawCutoffEnergyStatement : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ g, geometryValid g → ∀ r w,
    0 < r → orbitalValid g w → ∀ j,
    ∀ᵐ X ∂configLaw g j,
      (∀ᵐ y ∂pointLaw g,
        DifferentiableAt ℝ (rawInsertion g r w j) (Fin.cons y X)) ∧
      (∀ p : Direction (j+1), Integrable (fun y =>
        rawCoordinate g r w j p (Fin.cons y X) ^ 2) (pointLaw g)) ∧
      ∑ p : Direction (j+1), ∫ y,
        rawCoordinate g r w j p (Fin.cons y X) ^ 2 ∂pointLaw g ≤
          K * (w.cost + w.bound * localOccupancy g r w X * r)

end SFLean.Full.Contrib.DEDUP04
