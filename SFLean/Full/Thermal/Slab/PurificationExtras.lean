module

public import SFLean.Full.Thermal.Slab.Purification

@[expose] public section

/-! The occupation identity from Proposition 5.1, outside the supply dependency cone. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths

def onePositionLaw (g : Geometry) : Measure R3 := (positionLaw g 1).map (fun X => X 0)
def occupationParameters (q : Parameters) (M : ℕ) : Parameters := {q with N := M+1}
def occupationKernel (q : Parameters) (M : ℕ) : ℝ≥0∞ :=
  let p := occupationParameters q M
  ENNReal.ofReal (physicalVolume p.geometry)⁻¹*(partition p)⁻¹*
    ∫⁻ X, ∫⁻ x, ∫⁻ y,
      symmetricKernel p.geometry (M+1) (radius p) (beta p) (Fin.cons x X) (Fin.cons y X)
      ∂onePositionLaw p.geometry ∂onePositionLaw p.geometry ∂positionLaw p.geometry M
def occupationPurification (q : Parameters) (M : ℕ) : ℝ≥0∞ :=
  let p := occupationParameters q M
  ENNReal.ofReal (physicalVolume p.geometry)⁻¹*
    ∫⁻ X, ∫⁻ W, (∫⁻ x, squareRootKernel p (Fin.cons x X) W ∂onePositionLaw p.geometry)^2
      ∂positionLaw p.geometry (M+1) ∂positionLaw p.geometry M
def SeparateSymmetryStatement (q : Parameters) : Prop :=
  ∀ X W (pi rho : Equiv.Perm (Fin q.N)),
    squareRootKernel q (fun i => X (pi i)) (fun i => W (rho i)) = squareRootKernel q X W
def OccupationIdentityStatement : Prop :=
  ∀ q M L, q.geometry = .torus L → basicRanges (occupationParameters q M) →
    PositivePartitionStatement (occupationParameters q M) →
    occupationKernel q M = occupationPurification q M ∧ occupationKernel q M ≤ 1

end SFLean.Full.Thermal.Slab
