module

public import SFLean.Full.Contrib.RESID4.Native
public import SFLean.W.CFD23.Kernel

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.RESID402
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib
open SFLean.Full.Contrib.CFD23 SFLean.Full.Contrib.RESID303

/-- The labelled Euclidean form, before any permutation restriction. -/
def CoordinateEnergy (q : SUPC.Job) (n : ℕ) (W : Point → ℝ) (M : ℝ) : Prop :=
  BHYP.KernelEnergyStatement
    (BHYP.euclideanLaw (Direction (n+1)))
    (BHYP.euclideanFormDomain (Direction (n+1))
      (SFLean.Full.W.CFD23.coordinateDomain q (radius (CFD.energy q)) (n+1)))
    (BHYP.scalarForm (BHYP.euclideanLaw (Direction (n+1))) (fun _ => 1)
      (SFLean.Full.W.CFD23.coordinateField (n+1) W))
    (BHYP.euclideanKernel (Direction (n+1)) (fun _ => 1)
      (SFLean.Full.W.CFD23.coordinateDomain q (radius (CFD.energy q)) (n+1))
      (SFLean.Full.W.CFD23.coordinateField (n+1) W)) M

/-- Construct the projected native form semigroup from the labelled coordinate
form, including the exact energy-domain criterion. -/
def ProjectedFormConstructionStatement : Prop :=
  CFD.ContainerCoreStatement →
  ∀ q : SUPC.Job, parametersValid (CFD.energy q) → ∀ n, 1 ≤ n →
    nonzeroSector (CFD.energy q).geometry (radius (CFD.energy q)) (n+1) →
    ∀ b W, boundedField W → ∀ M, 0 ≤ M → CoordinateEnergy q n W M →
    ∃ P : ℝ → energyCarrier (projectedForm (CFD.energy q).geometry
        (radius (CFD.energy q)) n b) →L[ℂ]
        energyCarrier (projectedForm (CFD.energy q).geometry
          (radius (CFD.energy q)) n b),
      FormEnergyFamily (projectedForm (CFD.energy q).geometry
        (radius (CFD.energy q)) n b) W P M

/-- Weak kernel identification and carrier membership for the row action.
The row condition is the original all-row guard. -/
def ProjectedWeakKernelStatement : Prop :=
  CFD.ContainerCoreStatement →
  ∀ q : SUPC.Job, parametersValid (CFD.energy q) → ∀ n, 1 ≤ n →
    nonzeroSector (CFD.energy q).geometry (radius (CFD.energy q)) (n+1) →
    ∀ b W, boundedField W → ∀ M, 0 ≤ M → CoordinateEnergy q n W M →
    ∀ P : ℝ → energyCarrier (projectedForm (CFD.energy q).geometry
        (radius (CFD.energy q)) n b) →L[ℂ]
        energyCarrier (projectedForm (CFD.energy q).geometry
          (radius (CFD.energy q)) n b),
    FormEnergyFamily (projectedForm (CFD.energy q).geometry
        (radius (CFD.energy q)) n b) W P M →
    (∀ X, MemLp (projectedHalfKernel (CFD.energy q) (containerFieldKernel q) n W b X)
      2 (configLaw (CFD.energy q).geometry (n+1))) →
    ∀ (f : energyCarrier (projectedForm (CFD.energy q).geometry
        (radius (CFD.energy q)) n b)), ∃ z : energyCarrier (projectedForm (CFD.energy q).geometry
        (radius (CFD.energy q)) n b),
      (∀ᵐ X ∂configLaw (CFD.energy q).geometry (n+1),
        (z : Scalar (CFD.energy q).geometry (n+1)) X =
        ∫ Y, projectedHalfKernel (CFD.energy q) (containerFieldKernel q) n W b X Y *
          (f : Scalar (CFD.energy q).geometry (n+1)) Y
            ∂configLaw (CFD.energy q).geometry (n+1)) ∧
      ∀ (g : energyCarrier (projectedForm (CFD.energy q).geometry
          (radius (CFD.energy q)) n b)), inner ℂ g z = inner ℂ g (P ((CFD.energy q).T⁻¹/2) f)

end SFLean.Full.Contrib.RESID402
