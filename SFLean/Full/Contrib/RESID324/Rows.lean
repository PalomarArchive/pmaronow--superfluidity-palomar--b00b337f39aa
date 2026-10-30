module

public import SFLean.Full.Contrib.RESID221.HalfRows

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.Contrib.RESID324
open SFLean.Full.Thermal.Energy

/-- Square integrability of labelled rows in a nonempty labelled form sector. -/
def LabelledRowL2Statement : Prop :=
  ∀ (g : Geometry), geometryValid g → ∀ (h : HeatKernelData g),
    SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 g h →
    KernelPositivityStatement g h →
    ∀ (r : ℝ) (j : ℕ) (W : Point → ℝ) (t : ℝ),
      0 < r → 2 ≤ j → boundedField W → 0 < t →
      (∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1) →
      ∀ᵐ X ∂configLaw g j,
        MemLp (fun Y => (h.labelled r j W t X Y : ℂ)) 2 (configLaw g j)

end SFLean.Full.Contrib.RESID324
