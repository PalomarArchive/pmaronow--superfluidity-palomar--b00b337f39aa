module

public import SFLean.Full.Contrib.CFD23.Model

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CFD23
open SFLean.Full.Thermal.Energy

/-- Regularity and carrier membership of the two finite projection averages. -/
def ProjectedRowsStatement : Prop :=
  ∀ q : SUPC.Job, parametersValid (CFD.energy q) → ∀ n, 1 ≤ n →
    nonzeroSector (CFD.energy q).geometry (radius (CFD.energy q)) (n+1) →
    ∀ b W, boundedField W →
      (∀ X, MemLp (projectedHalfKernel (CFD.energy q) (containerFieldKernel q) n W b X)
        2 (configLaw (CFD.energy q).geometry (n+1))) ∧
      ∀ᵐ X ∂configLaw (CFD.energy q).geometry (n+1),
        projectedRow (CFD.energy q) (containerFieldKernel q) n W b X ∈
          projectedCarrier (CFD.energy q).geometry (radius (CFD.energy q)) n b

/-- The H-FK action on a supplied ordered complete weak eigenfamily. -/
def ProjectedCoefficientsStatement : Prop :=
  BHYP.FeynmanKacStatement → CFD.ContainerCoreStatement →
    ∀ q : SUPC.Job, parametersValid (CFD.energy q) → ∀ n, 1 ≤ n →
      nonzeroSector (CFD.energy q).geometry (radius (CFD.energy q)) (n+1) →
      ∀ b W, boundedField W → ∀ a v,
        projectedSpectrum (CFD.energy q).geometry (radius (CFD.energy q)) n b W a v →
        (∀ X, MemLp (projectedHalfKernel (CFD.energy q) (containerFieldKernel q) n W b X)
          2 (configLaw (CFD.energy q).geometry (n+1))) →
        ∀ k, ∀ᵐ X ∂configLaw (CFD.energy q).geometry (n+1),
          ‖inner ℂ (projectedRow (CFD.energy q) (containerFieldKernel q) n W b X)
            (v k).1‖ ^ 2 =
            Real.exp (-a k/(2*(CFD.energy q).T)) ^ 2 * ‖(v k).1 X‖ ^ 2

/-- Diagonal convolution after the finite group projection, for the fixed
exit-killed kernel. No spectral partition or trace occurs in this node. -/
def ProjectedConvolutionStatement : Prop :=
  ∀ q : SUPC.Job, parametersValid (CFD.energy q) → ∀ n, 1 ≤ n →
    nonzeroSector (CFD.energy q).geometry (radius (CFD.energy q)) (n+1) →
    ∀ b W, boundedField W →
      (∀ X, MemLp (projectedHalfKernel (CFD.energy q) (containerFieldKernel q) n W b X)
        2 (configLaw (CFD.energy q).geometry (n+1))) →
      ∀ᵐ X ∂configLaw (CFD.energy q).geometry (n+1),
        projectedDiagonal (CFD.energy q) (containerFieldKernel q) n W b X =
          ENNReal.ofReal (‖projectedRow (CFD.energy q) (containerFieldKernel q) n W b X‖ ^ 2)

end SFLean.Full.Contrib.CFD23
