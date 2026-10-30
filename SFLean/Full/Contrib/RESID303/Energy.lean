module

public import SFLean.Full.Contrib.CFD23.Residuals

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.RESID303
open SFLean.Full.Thermal.Energy

def energyCarrier {g : Geometry} {j : ℕ} (D : Submodule ℂ (Jet g j)) :
    Submodule ℂ (Scalar g j) :=
  (D.map (LinearMap.fst ℂ (Scalar g j) (Direction j → Scalar g j))).topologicalClosure

/-- The energy characterization, on the native scalar carrier. -/
def FormEnergyFamily {g : Geometry} {j : ℕ} (D : Submodule ℂ (Jet g j))
    (W : Point → ℝ) (P : ℝ → energyCarrier D →L[ℂ] energyCarrier D) (M : ℝ) : Prop :=
  let : CompleteSpace (energyCarrier D) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  P 0 = 1 ∧
    (∀ s t, 0 ≤ s → 0 ≤ t → P (s+t) = (P s).comp (P t)) ∧
    (∀ f, Continuous (fun t : ℝ => P (max 0 t) f)) ∧
    (∀ t, 0 ≤ t → IsSelfAdjoint (P t)) ∧
    (∀ t, 0 ≤ t → ∀ f, ‖P t f‖ ≤ Real.exp (M*t) * ‖f‖) ∧
    (∀ f : energyCarrier D,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖f‖^2 - Real.exp (-M*t) * (inner ℂ f (P t f)).re ≤ C*t) ↔
      ∃ u ∈ D, u.1 = (f : Scalar g j)) ∧
    (∀ u ∈ D, ∀ f : energyCarrier D, u.1 = (f : Scalar g j) →
      Tendsto (fun t : ℝ => t⁻¹ * (‖f‖^2 - (inner ℂ f (P t f)).re))
        (𝓝[>] 0) (𝓝 (fieldEnergy W u)))

/-- The remaining coordinate, form, finite-projection and kernel transport.
This concerns every carrier vector and has no eigenfamily input. -/
def ProjectedEnergyTransportStatement : Prop :=
  BHYP.FeynmanKacStatement → CFD.ContainerCoreStatement →
    ∀ q : SUPC.Job, parametersValid (CFD.energy q) → ∀ n, 1 ≤ n →
      nonzeroSector (CFD.energy q).geometry (radius (CFD.energy q)) (n+1) →
      ∀ b W, boundedField W →
        ∃ (M : ℝ) (P : ℝ →
            energyCarrier (CFD23.projectedForm (CFD.energy q).geometry
              (radius (CFD.energy q)) n b) →L[ℂ]
            energyCarrier (CFD23.projectedForm (CFD.energy q).geometry
              (radius (CFD.energy q)) n b)),
          0 ≤ M ∧
          FormEnergyFamily (CFD23.projectedForm (CFD.energy q).geometry
            (radius (CFD.energy q)) n b) W P M ∧
          ((∀ X, MemLp (CFD23.projectedHalfKernel (CFD.energy q)
              (CFD23.containerFieldKernel q) n W b X)
              2 (configLaw (CFD.energy q).geometry (n+1))) →
            ∀ f, ∀ᵐ X ∂configLaw (CFD.energy q).geometry (n+1),
              ((P ((CFD.energy q).T⁻¹/2) f :
                energyCarrier (CFD23.projectedForm (CFD.energy q).geometry
                  (radius (CFD.energy q)) n b)) :
                Scalar (CFD.energy q).geometry (n+1)) X =
              ∫ Y, CFD23.projectedHalfKernel (CFD.energy q)
                (CFD23.containerFieldKernel q) n W b X Y *
                  (f : Scalar (CFD.energy q).geometry (n+1)) Y
                ∂configLaw (CFD.energy q).geometry (n+1))

end SFLean.Full.Contrib.RESID303
